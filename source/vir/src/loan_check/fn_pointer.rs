//! Rule FP, checker B (IMPLEMENTATION-DESIGN.md, "Function-pointer coercions").
//! A coercion recorded in `ResolutionInfo::pointer_coercions` dropped an implied
//! bound of its target. rust_verify maps each dropped bound onto the pointer's
//! own regions; the accepted form `'x: 'l` (with `'x` bound at argument `i` and
//! `'l` the result's region) becomes the provenance edge "the result derives
//! from argument i". The target's body is not consulted. A call through the
//! pointer is a use site: its result is either returned (the caller inherits the
//! edge through `LoanDependency::through_pointer`) or borrows a tracked owner,
//! whose generation the retained-borrow analysis checks at every use.
use super::returned_dependency::{coerced_fn_item, dependency, freed, strip_resolve};
use super::*;
use crate::ast_visitor::{VisitorControlFlow, expr_visitor_walk};
use crate::messages::AstId;

/// The target of a call through a pointer: `exec_nonstatic_call(f, (a0, .., an))`.
fn pointer_callee<'a>(e: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
    let ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, fun, ..), args, .. } = &e.x
    else {
        return None;
    };
    if **fun != *crate::def::nonstatic_call_fun(false) {
        return None;
    }
    let [callee, packed] = args.as_slice() else { return None };
    Some((callee, packed))
}

fn owns_tracked_without_reference(t: &Typ, types: &HashMap<Dt, Datatype>) -> bool {
    let mut t = t;
    loop {
        match &**t {
            TypX::Decorate(TypDecoration::Tracked, _, inner) => t = inner,
            _ => break,
        }
    }
    let (TypX::Decorate(TypDecoration::Ref, _, pointee) | TypX::MutRef(pointee)) = &**t else {
        return false;
    };
    let mut refs = false;
    crate::ast_visitor::typ_visitor_check(pointee, &mut |t: &Typ| {
        if matches!(&**t, TypX::Decorate(TypDecoration::Ref, ..) | TypX::MutRef(_)) {
            refs = true;
        }
        Ok::<(), ()>(())
    })
    .ok();
    !refs && super::retained::owns_tracked(pointee, types, &mut HashSet::new())
}

pub(super) struct Context<'a> {
    pub contracts: HashMap<Fun, Arc<LoanSignature>>,
    /// Any contract in scope carries a pending pointer obligation
    /// (`through_pointer` or `freed_lender`). When false and a body has no
    /// recorded coercion, `check` returns without walking the body
    /// (requirement 24: no idle cost on coercion-free code).
    pub obligations: bool,
    pub types: &'a HashMap<Dt, Datatype>,
    pub signatures: &'a HashMap<Fun, LoanDependency>,
    pub transfers: &'a HashMap<Fun, LoanContainerTransfer>,
    pub shared_operands: &'a HashMap<Fun, Vec<usize>>,
    pub model: &'a super::physical::Model,
}

/// The coercions of a body that drop an implied bound, and the calls through them.
pub struct PointerUses {
    pub seen: HashMap<AstId, Span>,
    pub calls: Vec<(Expr, AstId)>,
}

/// Rules FP5 and FP8, checked with and without `--check-loans`: every recorded
/// coercion is present, and its pointer is only called or copied to an immutable
/// local. These are exactly the calls that checker A lowers as direct calls of the
/// target for borrow checking (`fn_pointer_source` in rust_verify).
pub fn check_uses(body: &Expr, info: &ResolutionInfo, fn_span: &Span) -> Result<PointerUses, VirErr> {
    // Requirement 24: a body without a recorded coercion has nothing to find;
    // return without walking it.
    if info.pointer_coercions.is_empty() {
        return Ok(PointerUses { seen: HashMap::new(), calls: vec![] });
    }
    // FP8 and the AstId question of task 1: every table entry must be found.
    let mut seen: HashMap<AstId, Span> = HashMap::new();
    expr_visitor_walk(body, &mut |e| {
        if let ExprX::UnaryOpr(UnaryOpr::ToDyn(..), _) = &e.x
            && info.pointer_coercions.contains_key(&e.span.id)
        {
            seen.insert(e.span.id, e.span.clone());
        }
        VisitorControlFlow::Recurse
    });
    if seen.len() != info.pointer_coercions.len() {
        return Err(error(fn_span, "internal error: a function-pointer coercion that drops an implied bound was not found in the checked body"));
    }
    // FP5: pointer locals are only called or copied to a local.
    let mut pointers: HashMap<VarIdent, AstId> = HashMap::new();
    let mut allowed: HashSet<AstId> = HashSet::new();
    loop {
        let before = pointers.len();
        expr_visitor_walk(body, &mut |e| {
            if let ExprX::Block(stmts, _) = &e.x {
                for s in stmts.iter() {
                    let StmtX::Decl { pattern, init: Some(init), els: None, .. } = &s.x else { continue };
                    let PatternX::Var(b) = &pattern.x else { continue };
                    if b.user_mut == Some(true) || !matches!(b.by_ref, ByRef::No) {
                        continue;
                    }
                    let source = match &init.x {
                        PlaceX::Temporary(i) => coerced_fn_item(i)
                            .filter(|(_, c)| info.pointer_coercions.contains_key(&c.span.id))
                            .map(|(_, c)| (c.span.id, Some(i.span.id))),
                        PlaceX::Local(v) => pointers.get(v).map(|id| (*id, None)),
                        _ => None,
                    };
                    if let Some((id, expr)) = source {
                        pointers.insert(b.name.clone(), id);
                        allowed.extend(expr);
                        if let PlaceX::Temporary(i) = &init.x {
                            expr_visitor_walk(i, &mut |e| { allowed.insert(e.span.id); VisitorControlFlow::Recurse });
                        }
                    }
                }
            }
            VisitorControlFlow::Recurse
        });
        if pointers.len() == before {
            break;
        }
    }
    let mut calls: Vec<(Expr, AstId)> = vec![];
    expr_visitor_walk(body, &mut |e| {
        if let Some((callee, _)) = pointer_callee(e) {
            let id = match &callee.x {
                ExprX::ReadPlace(p, _) => match &p.x {
                    PlaceX::Local(v) => pointers.get(v).copied(),
                    _ => None,
                },
                _ => None,
            }
            .or_else(|| coerced_fn_item(callee).map(|(_, c)| c.span.id).filter(|id| seen.contains_key(id)));
            if let Some(id) = id {
                expr_visitor_walk(callee, &mut |c| { allowed.insert(c.span.id); VisitorControlFlow::Recurse });
                calls.push((e.clone(), id));
            }
        }
        VisitorControlFlow::Recurse
    });
    // Requirement 15: every call the loan pass accepts here was lowered by
    // checker A as a direct call of the known target (`fn_pointer_source` in
    // rust_verify). The accepted-call set and the lowered-call set must
    // coincide; a miss blocks instead of leaving the call unchecked.
    for (call, id) in &calls {
        if !info.direct_calls.contains(&call.span.id) {
            return Err(error(&call.span,
                "internal error: this call through a function pointer carrying a pending obligation was not lowered as a direct call for borrow checking (checker A)")
                .secondary_label(&seen[id], "the coercion drops the bound here"));
        }
    }
    let mut escape = None;
    expr_visitor_walk(body, &mut |e| {
        if allowed.contains(&e.span.id) {
            return VisitorControlFlow::Recurse;
        }
        let id = match &e.x {
            ExprX::ReadPlace(p, _) | ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => match &p.x {
                PlaceX::Local(v) => pointers.get(v).copied(),
                _ => None,
            },
            ExprX::Var(v) | ExprX::VarAt(v, _) => pointers.get(v).copied(),
            ExprX::UnaryOpr(UnaryOpr::ToDyn(..), _) if seen.contains_key(&e.span.id) => Some(e.span.id),
            _ => None,
        };
        if let Some(id) = id {
            escape = Some((e.span.clone(), id));
            return VisitorControlFlow::Stop(());
        }
        VisitorControlFlow::Recurse
    });
    if let Some((span, id)) = escape {
        return Err(error(&seen[&id], format!(
            "the function pointer from this coercion carries the side condition `{}` (rust#25860), which is checked only where the pointer is called; it may only be called or copied to an immutable local binding",
            info.pointer_coercions[&id].conditions.join("`, `")))
            .secondary_label(&span, "used here"));
    }
    Ok(PointerUses { seen, calls })
}

/// The result of checker B's pass over one body.
pub(super) struct Checked {
    /// The provenance edge of each call through a recorded pointer.
    pub edges: HashMap<AstId, LoanDependency>,
    /// Use sites whose lender the tracked layer cannot follow: (call, description,
    /// coercion). The physical layer must instrument the body, or it is rejected.
    pub physical: Vec<(Span, String, Span)>,
    /// The subset of `physical` that are calls through a pointer; they are lowered
    /// to a call with the effect of `Model::pointer_call_effect`.
    pub lowered: HashSet<AstId>,
}

/// Checker B at the coercions and calls of one body: the provenance edge "the
/// result derives from argument i" that each call's mapped condition `'x: 'l`
/// stands for, and the use sites that the tracked layer cannot discharge.
pub(super) fn check(cx: &Context, f: &Function, body: &Expr, info: &ResolutionInfo)
    -> Result<Checked, VirErr>
{
    // Requirement 24: without a recorded coercion in this body and without any
    // imported contract carrying a pointer obligation, there is nothing to
    // check; return without walking the body.
    if info.pointer_coercions.is_empty() && !cx.obligations {
        return Ok(Checked { edges: HashMap::new(), physical: vec![], lowered: HashSet::new() });
    }
    let PointerUses { seen, calls } = check_uses(body, info, &f.span)?;
    // Requirement 8: the origin of a call's result comes from the target's
    // proved contract (derived from its body by `returned_dependency::record`,
    // or author-written and verified), never from the mapped lifetime
    // condition. The condition stays a residual of the coercion, discharged by
    // checker A at each call. A coercion whose target has no proved return
    // origin is rejected at the coercion (requirement 19: an unsupported
    // conversion is detected at the conversion).
    let mut origins: HashMap<AstId, LoanDependency> = HashMap::new();
    for (id, span) in &seen {
        let entry = &info.pointer_coercions[id];
        if entry.edges.len() > 1 {
            return Err(error(span, format!(
                "loan check: the side conditions `{}` of this coercion make the result derive from {} arguments; the loan monitor tracks a result that derives from one argument",
                entry.conditions.join("`, `"), entry.edges.len())));
        }
        let Some(tdep) = cx.contracts.get(&entry.target).and_then(|s| s.retained.clone()) else {
            return Err(error(span, format!(
                "loan check: the coercion target `{}` has no proved return origin; the side condition `{}` (rust#25860) makes each use of a call's result a pending obligation, which the loan monitor discharges only against the target's proved contract",
                crate::ast_util::fun_as_friendly_rust_name(&entry.target),
                entry.conditions.join("`, `"))));
        };
        origins.insert(*id, tdep);
    }
    let mut edges: HashMap<AstId, LoanDependency> = HashMap::new();
    for (call, id) in &calls {
        let tdep = &origins[id];
        edges.insert(call.span.id, LoanDependency {
            parameter: tdep.parameter,
            fields: tdep.fields.clone(),
            trusted: tdep.trusted,
            through_pointer: Some(seen[id].clone()),
        });
    }
    let derived = dependency(f, info, &cx.contracts);
    let mut forwarded: HashSet<AstId> =
        derived.as_ref().map(|(_, calls)| calls.iter().copied().collect()).unwrap_or_default();
    // A returned reference to a local freed at return is forwarded as
    // `freed_lender`; each caller rejects the first use of the result.
    if derived.is_none() && let Some((_, _, calls)) = freed(f, info, &cx.contracts) {
        forwarded.extend(calls);
    }
    use_of_freed(cx, body, &forwarded)?;
    // A forwarded result stays live to the end of the body. rustc ends the reborrow
    // of a `&mut` lender at the call, so any other use of that parameter would
    // create a second live mutable path to the same place.
    if let Some((dep, _)) = &derived
        && dep.through_pointer.is_some()
        && let Some(param) = f.x.params.get(dep.parameter)
        && matches!(&*param.x.typ, TypX::MutRef(_))
    {
        let mut inside: HashSet<AstId> = HashSet::new();
        expr_visitor_walk(body, &mut |e| {
            if forwarded.contains(&e.span.id) {
                expr_visitor_walk(e, &mut |c| { inside.insert(c.span.id); VisitorControlFlow::Recurse });
            }
            VisitorControlFlow::Recurse
        });
        let mut other = None;
        let mut visit_place = |p: &Place, at: &Span| {
            let mut p = p;
            loop {
                match &p.x {
                    PlaceX::Local(v) if *v == param.x.name => { other.get_or_insert(at.clone()); return; }
                    PlaceX::Field(_, b) | PlaceX::DerefMut(b) | PlaceX::DerefValue(_, _, b)
                    | PlaceX::ModeUnwrap(b, _) => p = b,
                    _ => return,
                }
            }
        };
        expr_visitor_walk(body, &mut |e| {
            if inside.contains(&e.span.id) {
                return VisitorControlFlow::Recurse;
            }
            match &e.x {
                ExprX::ReadPlace(p, k) => {
                    let spec = |k: &ReadKind| matches!(k, ReadKind::Spec | ReadKind::SpecAfterBorrow);
                    if !spec(&k.preliminary_kind) && !info.read_kind_finals.get(&k.id).is_some_and(spec) {
                        visit_place(p, &e.span)
                    }
                }
                ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => visit_place(p, &e.span),
                ExprX::Assign { place, .. } => visit_place(place, &e.span),
                _ => {}
            }
            VisitorControlFlow::Recurse
        });
        if let Some(at) = other {
            return Err(error(&at, "loan check: this use of the mutable reference parameter overlaps the result forwarded from a call through a function pointer whose coercion dropped an implied bound"));
        }
    }
    // Every other call whose result derives from an argument through a dropped
    // bound is a use site of the obligation: the tracked layer checks each use
    // of its result against the lender's generation. A lender it cannot track
    // is rejected here (the physical layer cannot discharge a pending
    // obligation; see `physical_pointer_calls`).
    let mut local: Vec<(Expr, String, Option<Expr>, Span)> = vec![];
    for (call, id) in &calls {
        let Some(dep) = edges.get(&call.span.id) else { continue };
        if forwarded.contains(&call.span.id) { continue }
        let (_, packed) = pointer_callee(call).unwrap();
        let arg = super::retained::pointer_operand(packed, dep.parameter).cloned();
        local.push((call.clone(), format!("this call through the pointer (condition `{}`)",
            info.pointer_coercions[id].conditions.join("`, `")), arg, seen[id].clone()));
    }
    expr_visitor_walk(body, &mut |e| {
        if let ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, fun, ..), args, .. } = &e.x
            && let Some(dep) = cx.contracts.get(fun).and_then(|s| s.retained.as_ref())
            && let Some(coercion) = &dep.through_pointer
            && !forwarded.contains(&e.span.id)
        {
            local.push((e.clone(), format!("`{}`", crate::ast_util::fun_as_friendly_rust_name(fun)),
                args.get(dep.parameter).cloned(), coercion.clone()));
        }
        VisitorControlFlow::Recurse
    });
    let mut checked = Checked { edges, physical: vec![], lowered: HashSet::new() };
    if local.is_empty() {
        return Ok(checked);
    }
    let args: Vec<&Expr> = local.iter().filter_map(|(_, _, a, _)| a.as_ref()).collect();
    let tracked = super::retained::borrows_tracked_owner(
        f, body, info, cx.signatures, cx.types, cx.transfers, cx.shared_operands, cx.model, &checked.edges, &args,
    );
    for (i, (call, what, arg, coercion)) in local.iter().enumerate() {
        // The argument can carry an extra reborrow; the returned pointee is the
        // instantiated `T` of the target's `&'out T`.
        let tracked = arg.is_some() && owns_tracked_without_reference(&call.typ, cx.types)
            && args.len() == local.len()
            && tracked[i];
        if tracked { continue }
        if arg.is_none() {
            return Err(error(&call.span, format!(
                "loan check: the result of {what} derives from an argument that this call does not pass (rust#25860)"))
                .secondary_label(coercion, "the coercion drops the bound here"));
        }
        if pointer_callee(call).is_some() {
            checked.lowered.insert(call.span.id);
        }
        checked.physical.push((call.span.clone(), what.clone(), coercion.clone()));
    }
    Ok(checked)
}

/// Checker B at the callers of a function whose result borrows one of its own
/// locals through a dropped bound (`LoanSignature::freed_lender`). The result
/// is bound to a local or used directly; the first use of it is an error.
fn use_of_freed(cx: &Context, body: &Expr, forwarded: &HashSet<AstId>) -> Result<(), VirErr> {
    let mut found: Option<(Span, Fun, Span, Span, Option<VarIdent>)> = None;
    let mut bound: HashSet<AstId> = HashSet::new();
    expr_visitor_walk(body, &mut |e| {
        if let ExprX::Block(stmts, _) = &e.x {
            for st in stmts.iter() {
                if let StmtX::Decl { pattern, init: Some(p), .. } = &st.x
                    && let PatternX::Var(b) = &pattern.x
                    && let PlaceX::Temporary(init) = &p.x
                    && let ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, fun, ..), .. } = &strip_resolve(init).x
                    && let Some(sig) = cx.contracts.get(fun)
                    && let (Some(lender), Some(through)) = (&sig.freed_lender, &sig.freed_through)
                    && !forwarded.contains(&strip_resolve(init).span.id)
                    && found.is_none()
                {
                    bound.insert(strip_resolve(init).span.id);
                    found = Some((init.span.clone(), fun.clone(), lender.clone(), through.clone(), Some(b.name.clone())));
                }
            }
        }
        if let ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, fun, ..), .. } = &e.x
            && let Some(sig) = cx.contracts.get(fun)
            && let (Some(lender), Some(through)) = (&sig.freed_lender, &sig.freed_through)
            && !forwarded.contains(&e.span.id) && !bound.contains(&e.span.id) && found.is_none()
        {
            found = Some((e.span.clone(), fun.clone(), lender.clone(), through.clone(), None));
        }
        VisitorControlFlow::Recurse
    });
    let Some((call, fun, lender, through, local)) = found else { return Ok(()) };
    let mut at = call.clone();
    if let Some(v) = &local {
        let mut first = None;
        expr_visitor_walk(body, &mut |e| {
            let uses = match &e.x {
                ExprX::ReadPlace(p, _) | ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => {
                    let mut p = p;
                    loop {
                        match &p.x {
                            PlaceX::Local(x) => break x == v,
                            PlaceX::Field(_, b) | PlaceX::DerefValue(_, _, b) | PlaceX::DerefMut(b)
                            | PlaceX::ModeUnwrap(b, _) | PlaceX::WithExpr(_, b) => p = b,
                            _ => break false,
                        }
                    }
                }
                ExprX::Var(x) => x == v,
                _ => false,
            };
            if uses && first.is_none() { first = Some(e.span.clone()); return VisitorControlFlow::Stop(()); }
            VisitorControlFlow::Recurse
        });
        match first {
            Some(span) => at = span,
            None => return Ok(()),
        }
    }
    Err(error(&at, format!(
        "loan check: this use reads the result of `{}`, which borrows one of its locals, freed when it returned; the borrow was extended by a function-pointer coercion that dropped an implied bound (rust#25860)",
        crate::ast_util::fun_as_friendly_rust_name(&fun)))
        .secondary_label(&lender, "the freed local is borrowed here")
        .secondary_label(&call, "the result is obtained here")
        .secondary_label(&through, "the coercion drops the bound here"))
}

/// Calls through a pointer that the physical layer checks, lowered to a call of
/// a fresh function with the effect of `Model::pointer_call_effect`, applied to
/// the tuple's fields. `restore` reverses the lowering after instrumentation.
pub(super) struct Lowering {
    originals: HashMap<Fun, (Expr, Expr)>,
    pub effects: Vec<(Fun, ScalarLoanEffect)>,
}

impl Lowering {
    pub(super) fn new() -> Self { Lowering { originals: HashMap::new(), effects: vec![] } }

    pub(super) fn lower(&mut self, body: &Expr, checked: &Checked, model: &super::physical::Model) -> Result<Expr, VirErr> {
        let mut found: Vec<(AstId, Expr)> = vec![];
        expr_visitor_walk(body, &mut |e| {
            if checked.lowered.contains(&e.span.id) { found.push((e.span.id, e.clone())); }
            VisitorControlFlow::Recurse
        });
        // Requirement 19, fail closed per call: a call that reached the physical
        // layer either receives a justified effect here or blocks at this call.
        // No branch may fall through to the enclosing function's coverage status.
        let fail = |call: &Expr, what: &str| {
            error(&call.span, format!(
                "loan check: this call through a function pointer returns a reference with a pending obligation (rust#25860), and the physical layer cannot justify an effect for it: {what}"))
        };
        let mut names: HashMap<AstId, (Fun, Vec<Expr>)> = HashMap::new();
        for (id, call) in found {
            let dep = &checked.edges[&id];
            let (_, packed) = pointer_callee(&call).unwrap();
            let ExprX::Ctor(_, _, binders, None) = &strip_resolve(packed).x else {
                return Err(fail(&call, "the argument tuple is not a constructor"));
            };
            let fields: Vec<Expr> = (0..binders.len()).map(|i| {
                let field = crate::def::positional_field_ident(i);
                binders.iter().find(|b| b.name == field).map(|b| b.a.clone())
            }).collect::<Option<_>>().unwrap_or_default();
            if fields.len() != binders.len() {
                return Err(fail(&call, "the argument tuple has a non-positional field"));
            }
            // The pointer's declared parameter types (`&dyn Fn<(A0, .., An)>` in VIR).
            let (callee, _) = pointer_callee(&call).unwrap();
            let TypX::Decorate(TypDecoration::Ref, _, handle) = &*callee.typ else {
                return Err(fail(&call, "the callee is not a reference to a function handle"));
            };
            let TypX::Dyn(_, dyn_args, ..) = &**handle else {
                return Err(fail(&call, "the callee type is not a function handle"));
            };
            let Some(TypX::Datatype(_, params, _)) = dyn_args.first().map(|t| &**t) else {
                return Err(fail(&call, "the handle's parameter tuple is not a datatype"));
            };
            let Some(param) = params.get(dep.parameter) else {
                return Err(fail(&call, "the proved origin names a parameter the pointer type does not have"));
            };
            // Each operand is a reborrow `&*e` of the argument `e`. The physical
            // layer applies the effect to `e` itself.
            let fields: Vec<Expr> = fields.into_iter().map(|f| match &f.x {
                ExprX::ReadPlace(p, _) if let PlaceX::DerefValue(ValueDeref::Shared, _, q) = &p.x
                    && let PlaceX::Temporary(inner) = &q.x
                    && crate::ast_util::types_equal(&inner.typ, &q.typ) => inner.clone(),
                _ => f,
            }).collect();
            let Some(effect) = model.pointer_call_effect(dep.parameter, &call.typ, param) else {
                return Err(fail(&call, "no supported effect for the result's pointee type (for example, a type parameter)"));
            };
            let segment = crate::ast::Segment::V(Arc::new(format!("loan_pointer_call%{}", self.originals.len())), 0);
            let name = Arc::new(FunX { path: crate::def::nonstatic_call_path(false).push_segment(segment) });
            self.originals.insert(name.clone(), (call.clone(), packed.clone()));
            self.effects.push((name.clone(), effect));
            names.insert(id, (name, fields));
        }
        if names.is_empty() { return Ok(body.clone()); }
        crate::ast_visitor::map_expr_visitor(body, &|e: &Expr| {
            if let Some((name, fields)) = names.get(&e.span.id)
                && let ExprX::Call { target: CallTarget::Fun(kind, _, typs, impls, attrs), post_args, body, .. } = &e.x
            {
                return Ok(e.new_x(ExprX::Call {
                    target: CallTarget::Fun(kind.clone(), name.clone(), typs.clone(), impls.clone(), attrs.clone()),
                    args: Arc::new(fields.clone()), post_args: post_args.clone(), body: body.clone(),
                }));
            }
            Ok(e.clone())
        })
    }

    pub(super) fn restore(&self, body: &Expr) -> Result<Expr, VirErr> {
        if self.originals.is_empty() { return Ok(body.clone()); }
        crate::ast_visitor::map_expr_visitor(body, &|e: &Expr| {
            if let ExprX::Call { target: CallTarget::Fun(kind, fun, typs, impls, attrs), args, post_args, body } = &e.x
                && let Some((call, packed)) = self.originals.get(fun)
            {
                let (callee, _) = pointer_callee(call).unwrap();
                let packed = replace_fields(packed, args);
                return Ok(e.new_x(ExprX::Call {
                    target: CallTarget::Fun(kind.clone(), crate::def::nonstatic_call_fun(false), typs.clone(), impls.clone(), attrs.clone()),
                    args: Arc::new(vec![callee.clone(), packed]), post_args: post_args.clone(), body: body.clone(),
                }));
            }
            Ok(e.clone())
        })
    }
}

fn replace_fields(packed: &Expr, values: &[Expr]) -> Expr {
    match &packed.x {
        ExprX::EvalAndResolve(inner, r) => packed.new_x(ExprX::EvalAndResolve(replace_fields(inner, values), r.clone())),
        ExprX::Ctor(dt, variant, binders, None) => {
            let binders = binders.iter().map(|b| {
                let i = (0..values.len()).find(|i| crate::def::positional_field_ident(*i) == b.name).unwrap();
                Arc::new(air::ast::BinderX { name: b.name.clone(), a: values[i].clone() })
            }).collect();
            packed.new_x(ExprX::Ctor(dt.clone(), variant.clone(), Arc::new(binders), None))
        }
        _ => unreachable!("lower accepted the operand tuple"),
    }
}
