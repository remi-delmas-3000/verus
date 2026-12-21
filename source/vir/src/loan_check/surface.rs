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

static BELOW: LazyLock<Fun> = LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "below"));

fn is_pointwise_clause(f: &Fun) -> bool {
    f == &*READABLE || f == &*WRITABLE || f == &*BELOW
}

pub(super) fn is_observation(e: &Expr) -> bool {
    if callable::observation(e) { return true; }
    match &e.x {
        ExprX::Call { target: CallTarget::Fun(_, f, ..), .. } | ExprX::ExecFnByName(f) => {
            f == &*SPAN || f == &*EXTENT || f == &*ELEMS || f == &*DISJOINT || is_pointwise_clause(f)
        }
        _ => false,
    }
}

fn reject(e: &Expr, why: &str) -> Result<(), VirErr> {
    if callable::observation(e) {
        return Err(error(&e.span, "callback loan clauses require --check-loans and a direct requires or ensures clause on an executable function"));
    }
    if is_observation(e) {
        return Err(error(&e.span, why));
    }
    Ok(())
}

// The current monitor instantiates one watch. Only a positive conjunct
// lifts from the pointwise assertion to a capability for every watch.
fn positive_clauses(e: &Expr) -> Result<(), VirErr> {
    match &e.x {
        ExprX::Logical(LogicalOp::And, left, right)
        | ExprX::Binary(BinaryOp::BoolAndNoSC, left, right) => {
            positive_clauses(left)?;
            positive_clauses(right)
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

pub(super) fn forbid_nested_permission(e: &Expr) -> Result<(), VirErr> {
    expr_visitor_check(e, &mut |_, sub| {
        if let ExprX::Call { target: CallTarget::Fun(_, f, ..), .. } = &sub.x
            && is_pointwise_clause(f)
        {
            return Err(error(
                &sub.span,
                "readable, writable and below must be positive conjuncts of the checked assertion or invariant",
            ));
        }
        Ok(())
    })
}

pub(super) fn reject_residual(body: &Expr) -> Result<(), VirErr> {
    expr_visitor_check(body, &mut |_, e| {
        if element_range(e).is_some() {
            return Err(error(&e.span,
                "loan element range needs span(r) on a named array or slice reference with a known tag and element layout"));
        }
        reject(
            e,
            "loan span observation requires a named reference with a known tag in a checked assertion, loop invariant or geometric ghost binding",
        )
    })
}

/// Validate signatures before exporting them. A span in a public contract
/// will need an explicit ghost argument across the declaration boundary.
pub fn check_context(f: &mut Function, enabled: bool) -> Result<(), VirErr> {
    if !enabled || f.x.mode != Mode::Exec {
        let message = if enabled {
            "loan span observation currently needs the monitor of an executable function"
        } else {
            "loan span observation requires --check-loans"
        };
        return function_visitor_check(f, &mut |e| reject(e, message));
    }
    callable::extract(f)?;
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
                    "a span inside a closure or old expression needs a tag for that observation point",
                ));
            }
            Ok(())
        })?;
    }
    let mut header = f.clone();
    let clauses = public_spans::take_spatial_ensures(&mut Arc::make_mut(&mut header).x);
    if !clauses.is_empty() {
        if f.x.body.is_none() || f.x.attrs.is_external_body {
            return Err(error(&clauses[0].span, "a public span postcondition needs a checked provider body"));
        }
        public_spans::Contract::new(f, &clauses)?;
    }
    Arc::make_mut(&mut header).x.body = None;
    function_visitor_check(&header, &mut |e| {
        reject(
            e,
            "loan span observation in a public contract requires an exported span binding; this version supports body assertions and loop invariants",
        )
    })
}

pub(super) enum Query<'a> {
    Span(&'a Expr, &'a Typ),
    Extent(&'a Expr, &'a Typ),
    Permission(&'a Expr, &'a Typ, bool),
    Below((&'a Expr, &'a Typ), (&'a Expr, &'a Typ)),
    Disjoint((&'a Expr, &'a Typ), (&'a Expr, &'a Typ)),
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
        ([p, q], [t, u]) if f == &*BELOW => Some(Query::Below((p, t), (q, u))),
        ([r], [t]) if f == &*READABLE || f == &*WRITABLE => {
            Some(Query::Permission(r, t, f == &*WRITABLE))
        }
        ([r], [t]) if f == &*SPAN => Some(Query::Span(r, t)),
        ([r], [t]) if f == &*EXTENT => Some(Query::Extent(r, t)),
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
