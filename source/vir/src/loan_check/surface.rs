//! Span observations refer to a particular reference value at a program point.
//! An uninterpreted SMT function on Verus's value view of `&T` would identify
//! two equal-valued referents in different allocations. Reject residual uses.
use super::*;
use crate::ast_visitor::{expr_visitor_check, function_visitor_check};
use std::sync::LazyLock;

static SPAN: LazyLock<Fun> = LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "span"));
static EXTENT: LazyLock<Fun> = LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "extent"));
static ELEMS: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans", "Span"; "elems"));

static DISJOINT: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "disjoint"));

static READABLE: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "readable"));
static WRITABLE: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "writable"));

static TAG: LazyLock<Fun> = LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "tag"));
static BELOW_TAGS: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "below_tags"));
static SAME_ALLOC: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "same_alloc"));
static BELOW: LazyLock<Fun> = LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "below"));

fn is_pointwise_clause(f: &Fun) -> bool {
    f == &*READABLE || f == &*WRITABLE || f == &*BELOW || f == &*BELOW_TAGS
}

pub(super) fn is_observation(e: &Expr) -> bool {
    if callable::observation(e) {
        return true;
    }
    match &e.x {
        ExprX::Call { target: CallTarget::Fun(_, f, ..), .. } | ExprX::ExecFnByName(f) => {
            f == &*SPAN
                || f == &*EXTENT
                || f == &*ELEMS
                || f == &*DISJOINT
                || f == &*SAME_ALLOC
                || f == &*TAG
                || is_pointwise_clause(f)
        }
        _ => false,
    }
}

fn reject(e: &Expr, why: &str) -> Result<(), VirErr> {
    if callable::observation(e) {
        return Err(error(
            &e.span,
            "callback loan clauses require --check-loans and a direct requires or ensures clause on an executable function",
        ));
    }
    if is_observation(e) {
        return Err(error(&e.span, why));
    }
    Ok(())
}

// Universal quantification commutes with conjunction and a branch whose
// selector is shared by all watches. Check both proof and use positions.
pub(super) fn positive_clauses(e: &Expr) -> Result<(), VirErr> {
    match &e.x {
        ExprX::Logical(LogicalOp::And, left, right)
        | ExprX::Binary(BinaryOp::BoolAndNoSC, left, right) => {
            positive_clauses(left)?;
            positive_clauses(right)
        }
        ExprX::Logical(LogicalOp::Implies, guard, clause) => {
            shared_guard(guard)?;
            positive_clauses(clause)
        }
        ExprX::If(guard, yes, Some(no)) => {
            shared_guard(guard)?;
            positive_clauses(yes)?;
            positive_clauses(no)
        }
        ExprX::Block(stmts, Some(tail)) if stmts.is_empty() => positive_clauses(tail),
        ExprX::Match(place, arms, _) => {
            forbid_nested_permission(&crate::ast_util::place_to_spec_expr(place))?;
            for arm in arms.iter() {
                shared_guard(&arm.x.guard)?;
                positive_clauses(&arm.x.body)?;
            }
            Ok(())
        }
        ExprX::Call { target: CallTarget::Fun(_, f, ..), .. } if f == &*BELOW_TAGS => {
            let Some(Query::Below((child, _), (parent, _))) = query(e) else {
                return Err(error(&e.span, "below_tags expects two direct loans::tag projections"));
            };
            forbid_nested_permission(child)?;
            forbid_nested_permission(parent)
        }
        ExprX::Call { target: CallTarget::Fun(_, f, ..), args, .. } if is_pointwise_clause(f) => {
            for arg in args.iter() {
                forbid_nested_permission(arg)?;
            }
            Ok(())
        }
        _ => forbid_nested_permission(e),
    }
}

fn shared_guard(e: &Expr) -> Result<(), VirErr> {
    forbid_nested_permission(e).map_err(|_| error(&e.span,
        "loan clause guard must be shared by all watches; use an ordinary value or spatial fact"))
}

pub(super) fn forbid_nested_permission(e: &Expr) -> Result<(), VirErr> {
    expr_visitor_check(e, &mut |_, sub| {
        if tag_projection(sub).is_some() {
            return Err(error(&sub.span, "opaque loan tags can only be operands of below_tags"));
        }
        if let ExprX::Call { target: CallTarget::Fun(_, f, ..), .. } = &sub.x
            && is_pointwise_clause(f)
        {
            return Err(error(
                &sub.span,
                "loan clauses require conjunction or a shared guard; a local watch cannot decide negation, disjunction or an existential witness",
            ));
        }
        Ok(())
    })
}

pub(super) fn reject_residual(body: &Expr) -> Result<(), VirErr> {
    expr_visitor_check(body, &mut |_, e| {
        if let ExprX::Call { target: CallTarget::Fun(_, f, ..), .. } = &e.x {
            if is_pointwise_clause(f) {
                return Err(error(
                    &e.span,
                    "loan clauses need a checked assertion, invariant or certified postcondition on named references",
                ));
            }
            if f == &*TAG {
                return Err(error(&e.span, "opaque loan tags can only be operands of below_tags"));
            }
        }
        if element_range(e).is_some() {
            return Err(error(
                &e.span,
                "loan element range needs span(r) on a named array or slice reference with a known tag and element layout",
            ));
        }
        reject(
            e,
            "loan span observation requires a named reference with a known tag in a checked assertion, loop invariant or geometric ghost binding",
        )
    })
}

/// Validate signatures before export. Bind loan postconditions separately
/// from the ordinary source-level value contract.
pub fn check_context(f: &mut Function, enabled: bool) -> Result<(), VirErr> {
    if !enabled || f.x.mode != Mode::Exec {
        let message = if enabled {
            "loan observation requires a checked executable context; expand clause aliases at the use site"
        } else {
            "loan observation requires --check-loans"
        };
        return function_visitor_check(f, &mut |e| reject(e, message));
    }
    callable::extract(f)?;
    public_spans::extract_entry(f)?;
    if let Some(body) = &f.x.body
        && has_observation(body)
    {
        expr_visitor_check(body, &mut |_, e| {
            match &e.x {
                ExprX::AssertAssume { is_assume: false, expr, .. } => positive_clauses(expr)?,
                ExprX::Loop { invs, .. } => {
                    for inv in invs.iter() {
                        positive_clauses(&inv.inv)?;
                    }
                }
                _ => {}
            }
            if matches!(&e.x, ExprX::Closure(..) | ExprX::NonSpecClosure { .. } | ExprX::Old(_))
                && has_observation(e)
            {
                return Err(error(
                    &e.span,
                    "a loan observation inside a closure or old expression needs a tag for that observation point",
                ));
            }
            Ok(())
        })?;
    }
    let mut header = f.clone();
    let clauses = public_spans::take_spatial_ensures(&mut Arc::make_mut(&mut header).x);
    if !clauses.is_empty() {
        if f.x.body.is_none() || f.x.attrs.is_external_body {
            return Err(error(
                &clauses[0].span,
                "a public loan postcondition needs a checked provider body",
            ));
        }
        public_spans::Contract::new(f, &clauses)?;
    }
    Arc::make_mut(&mut header).x.body = None;
    function_visitor_check(&header, &mut |e| {
        reject(
            e,
            "loan observations in signatures require a supported reference-returning postcondition",
        )
    })
}

#[derive(Clone)]
pub(super) enum Observation<T> {
    Span(T),
    Extent(T),
    Permission(T, bool),
    Below(T, T),
    SameAlloc(T, T),
    Disjoint(T, T),
}

pub(super) type Query<'a> = Observation<(&'a Expr, &'a Typ)>;

impl<T> Observation<T> {
    pub(super) fn bind<U, E>(
        self,
        mut resolve: impl FnMut(T) -> Result<U, E>,
    ) -> Result<Observation<U>, E> {
        Ok(match self {
            Self::Span(p) => Observation::Span(resolve(p)?),
            Self::Extent(p) => Observation::Extent(resolve(p)?),
            Self::Permission(p, w) => Observation::Permission(resolve(p)?, w),
            Self::Below(a, b) => Observation::Below(resolve(a)?, resolve(b)?),
            Self::SameAlloc(a, b) => Observation::SameAlloc(resolve(a)?, resolve(b)?),
            Self::Disjoint(a, b) => Observation::Disjoint(resolve(a)?, resolve(b)?),
        })
    }
}

impl Observation<Expr> {
    pub(super) fn lower(self, model: &physical::Model, s: &Span, state: &Expr) -> Expr {
        let span = |p| model.call(s, "span_of_tag", vec![p]);
        match self {
            Self::Span(p) => span(p),
            Self::Extent(p) => model.call(s, "extent_of_tag", vec![p]),
            Self::Permission(p, w) => {
                model.call(s, "access_ok", vec![state.clone(), p, mk_bool(s, w)])
            }
            Self::Below(a, b) => model.call(s, "below_at_watch", vec![a, b]),
            Self::SameAlloc(a, b) => model.call(s, "same_alloc_of", vec![a, b]),
            Self::Disjoint(a, b) => model.call(s, "spans_disjoint", vec![span(a), span(b)]),
        }
    }
}

pub(super) fn tag_projection(e: &Expr) -> Option<(&Expr, &Typ)> {
    if let ExprX::Call {
        target: CallTarget::Fun(CallTargetKind::Static, f, types, ..),
        args,
        post_args: None,
        body: None,
    } = &e.x
        && f == &*TAG
        && let ([p], [ty]) = (args.as_slice(), types.as_slice())
    {
        return Some((p, ty));
    }
    None
}

pub(super) fn query(e: &Expr) -> Option<Query<'_>> {
    let ExprX::Call {
        target: CallTarget::Fun(CallTargetKind::Static, f, types, ..),
        args,
        post_args: None,
        body: None,
    } = &e.x
    else {
        return None;
    };
    match (args.as_slice(), types.as_slice()) {
        ([p, q], []) if f == &*BELOW_TAGS => {
            Some(Query::Below(tag_projection(p)?, tag_projection(q)?))
        }
        ([p, q], [t, u]) if f == &*SAME_ALLOC => Some(Query::SameAlloc((p, t), (q, u))),
        ([p, q], [t, u]) if f == &*BELOW => Some(Query::Below((p, t), (q, u))),
        ([r], [t]) if f == &*READABLE || f == &*WRITABLE => {
            Some(Query::Permission((r, t), f == &*WRITABLE))
        }
        ([r], [t]) if f == &*SPAN => Some(Query::Span((r, t))),
        ([r], [t]) if f == &*EXTENT => Some(Query::Extent((r, t))),
        ([p, q], [t, u]) if f == &*DISJOINT => Some(Query::Disjoint((p, t), (q, u))),
        _ => None,
    }
}

pub(super) fn element_range(e: &Expr) -> Option<(&Expr, &Expr, &Expr)> {
    if let ExprX::Call { target: CallTarget::Fun(_, fun, ..), args, .. } = &e.x
        && fun == &*ELEMS
        && let [base, first, end] = args.as_slice()
    {
        return Some((base, first, end));
    }
    None
}

pub(super) fn has_observation(e: &Expr) -> bool {
    expr_visitor_check(e, &mut |_, x| if is_observation(x) { Err(()) } else { Ok(()) }).is_err()
}
