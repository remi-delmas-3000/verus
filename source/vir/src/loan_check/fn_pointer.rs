//! A residual lifetime condition, a proved result dependency and an
//! operational contract are separate facts. Both ordinary and residual
//! pointer calls resolve against the provider's independently checked effect.
//! The erasure of an argument's lifetime never creates a return tag.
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
    /// Calls through obligation-free pointers (no dropped bound), with the
    /// complete recorded coercion set of the callee (requirement 9). A callee
    /// whose sources cannot all be traced to recorded coercions is not listed
    /// and keeps its uncovered coverage status.
    pub plain_calls: Vec<(Expr, Vec<AstId>)>,
    /// Calls whose callee is a function-pointer local with no traced source,
    /// such as a parameter (requirement 10). They take the callback interface
    /// of the pointer type, or stay uncovered.
    pub opaque_calls: Vec<Expr>,
    /// Obligation-free coercions whose value leaves the traced local flow:
    /// every occurrence outside a traced position (passed, returned, stored,
    /// captured, borrowed, matched on, or copied into a binding that is not
    /// traced). Code that receives the value sees only the pointer type, so
    /// the conversion must prove refinement.
    pub escaping: Vec<AstId>,
}

/// Mark the positions of a traced function-pointer value: the value itself and
/// the branches that select it, but not the conditions that choose a branch.
fn mark_handle(e: &Expr, traced: &mut HashSet<AstId>) {
    traced.insert(e.span.id);
    match &e.x {
        ExprX::EvalAndResolve(inner, _) => mark_handle(inner, traced),
        ExprX::If(_, thn, Some(els)) => {
            mark_handle(thn, traced);
            mark_handle(els, traced);
        }
        ExprX::Block(_, Some(tail)) => mark_handle(tail, traced),
        ExprX::Match(_, arms, _) => {
            for arm in arms.iter() { mark_handle(&arm.x.body, traced); }
        }
        ExprX::ReadPlace(p, _) => {
            if let PlaceX::Temporary(t) = &p.x {
                mark_handle(t, traced);
            }
        }
        ExprX::UnaryOpr(UnaryOpr::ToDyn(..), inner) => mark_handle(inner, traced),
        _ => {}
    }
}

/// A read that copies or moves the value, not a borrow or a spec snapshot.
fn copies(info: &ResolutionInfo, k: &UnfinalizedReadKind) -> bool {
    let kind = info.read_kind_finals.get(&k.id).copied().unwrap_or(k.preliminary_kind);
    matches!(kind, ReadKind::Copy | ReadKind::Move(_))
}

/// The local a place is rooted at, through any projection.
fn place_root(p: &Place) -> Option<&VarIdent> {
    match &p.x {
        PlaceX::Local(v) => Some(v),
        PlaceX::Field(_, q)
        | PlaceX::DerefMut(q)
        | PlaceX::DerefValue(_, _, q)
        | PlaceX::ModeUnwrap(q, _)
        | PlaceX::Index(q, ..)
        | PlaceX::WithExpr(_, q)
        | PlaceX::UserDefinedTypInvariantObligation(q, _) => place_root(q),
        PlaceX::Temporary(_) => None,
    }
}

/// The place an expression reads, borrows, matches on or assigns.
fn expr_place(e: &Expr) -> Option<&Place> {
    match &e.x {
        ExprX::ReadPlace(p, _)
        | ExprX::BorrowMut(p)
        | ExprX::TwoPhaseBorrowMut(p)
        | ExprX::BorrowMutTracked(p)
        | ExprX::ImplicitReborrowOrSpecRead(p, ..)
        | ExprX::Match(p, ..)
        | ExprX::MatchGuardFreeze(p, _)
        | ExprX::Assign { place: p, .. } => Some(p),
        _ => None,
    }
}

/// Every occurrence of a local in a body that is not a `Var` node: the places
/// of expressions and of declaration initializers, with the span of the node
/// that holds the place and, for an initializer, its declaration.
fn local_occurrences(body: &Expr, f: &mut dyn FnMut(&VarIdent, &Span, Option<&StmtX>)) {
    expr_visitor_walk(body, &mut |e| {
        match &e.x {
            ExprX::Var(v) | ExprX::VarAt(v, _) => f(v, &e.span, None),
            _ => {
                if let Some(v) = expr_place(e).and_then(place_root) {
                    f(v, &e.span, None);
                }
            }
        }
        if let ExprX::Block(stmts, _) = &e.x {
            for st in stmts.iter() {
                if let StmtX::Decl { init: Some(init), .. } = &st.x
                    && let Some(v) = place_root(init)
                {
                    f(v, &st.span, Some(&st.x));
                }
            }
        }
        VisitorControlFlow::Recurse
    });
}

/// A declaration `let h = g;` that binds an immutable local by value from the
/// local `g` itself: the only initializer that copies a traced pointer
/// without letting it leave the traced flow.
fn copy_decl(st: &StmtX, defines: impl Fn(&VarIdent) -> bool) -> bool {
    matches!(st, StmtX::Decl { pattern, init: Some(init), els: None, .. }
        if matches!(&init.x, PlaceX::Local(_))
            && matches!(&pattern.x, PatternX::Var(b)
                if b.user_mut != Some(true) && matches!(b.by_ref, ByRef::No) && defines(&b.name)))
}

/// The complete set of recorded obligation-free coercions an initializer can
/// evaluate to: a coerced function item, a copy of an already traced local, or
/// a conditional whose branches are themselves traced (a join). Any other
/// shape returns None: the target set would not be complete.
fn plain_sources(
    e: &Expr,
    info: &ResolutionInfo,
    plain: &HashMap<VarIdent, Vec<AstId>>,
) -> Option<Vec<AstId>> {
    let e = strip_resolve(e);
    match &e.x {
        ExprX::If(_, thn, Some(els)) => {
            let mut ids = plain_sources(thn, info, plain)?;
            for id in plain_sources(els, info, plain)? {
                if !ids.contains(&id) {
                    ids.push(id);
                }
            }
            Some(ids)
        }
        ExprX::Block(_, Some(tail)) => plain_sources(tail, info, plain),
        ExprX::Match(_, arms, _) => {
            let mut ids = vec![];
            for arm in arms.iter() {
                for id in plain_sources(&arm.x.body, info, plain)? {
                    if !ids.contains(&id) { ids.push(id); }
                }
            }
            (!ids.is_empty()).then_some(ids)
        }
        // A shared borrow `&g` is not a copy: the pointer stays reachable
        // through the reference (review 2026-12-20, finding 1).
        ExprX::ReadPlace(p, k) if copies(info, k) => match &p.x {
            PlaceX::Local(v) => plain.get(v).cloned(),
            PlaceX::Temporary(value) => plain_sources(value, info, plain),
            _ => None,
        },
        ExprX::ReadPlace(..) => None,
        _ => coerced_fn_item(e)
            .filter(|(_, c)| {
                info.pointer_coercions.get(&c.span.id).is_some_and(|pc| pc.dropped.is_empty())
            })
            .map(|(_, c)| vec![c.span.id]),
    }
}

/// Rules FP5 and FP8, checked with and without `--check-loans`: every recorded
/// coercion is present, and its pointer is only called or copied to an immutable
/// local. These are exactly the calls that checker A lowers as direct calls of the
/// target for borrow checking (`fn_pointer_source` in rust_verify).
pub fn check_uses(body: &Expr, info: &ResolutionInfo, fn_span: &Span) -> Result<PointerUses, VirErr> {
    uses(body, info, fn_span, false)
}

/// A function-pointer parameter: calls through it have no traced target.
fn is_handle(t: &Typ) -> bool {
    matches!(&**t, TypX::Decorate(TypDecoration::Ref, _, d)
        if matches!(&**d, TypX::Dyn(path, ..) if *path == crate::ast::ClosureKind::Fn.trait_path()))
}

/// Trace a mutable handle only if every possible write is a direct
/// selection of known, obligation-free items. A borrow or an unknown
/// assignment removes the local from this rule completely. The physical
/// pass snapshots which item actually ran, including at each copy.
fn mutable_handles(body: &Expr, info: &ResolutionInfo) -> HashMap<VarIdent, Vec<AstId>> {
    let mut initial = HashMap::new();
    let mut writes = Vec::new();
    let mut address_taken = HashSet::new();
    let empty = HashMap::new();
    expr_visitor_walk(body, &mut |e| {
        match &e.x {
            ExprX::Block(stmts, _) => {
                for st in stmts.iter() {
                    if let StmtX::Decl { pattern, init: Some(init), els: None, .. } = &st.x
                        && let PatternX::Var(b) = &pattern.x
                        && b.user_mut == Some(true) && matches!(b.by_ref, ByRef::No)
                        && is_handle(&b.typ) && let PlaceX::Temporary(value) = &init.x
                        && let Some(ids) = plain_sources(value, info, &empty)
                    {
                        initial.insert(b.name.clone(), ids);
                    }
                }
            }
            ExprX::Assign { place, rhs, op: None, .. } if let PlaceX::Local(v) = &place.x => {
                writes.push((v.clone(), rhs.clone()));
            }
            ExprX::ReadPlace(_, k) if copies(info, k) => {}
            _ => {
                if let Some(v) = expr_place(e).and_then(place_root) {
                    address_taken.insert(v.clone());
                }
            }
        }
        VisitorControlFlow::Recurse
    });
    initial.retain(|id, _| !address_taken.contains(id));
    for (id, rhs) in writes {
        if let Some(ids) = initial.get_mut(&id) {
            if let Some(extra) = plain_sources(&rhs, info, &empty) {
                for n in extra {
                    if !ids.contains(&n) { ids.push(n); }
                }
            } else { initial.remove(&id); }
        }
    }
    initial
}

fn uses(body: &Expr, info: &ResolutionInfo, fn_span: &Span, handles: bool) -> Result<PointerUses, VirErr> {
    // Requirement 24: a body without a recorded coercion and without a
    // function-pointer parameter has nothing to find; return without walking it.
    if info.pointer_coercions.is_empty() && !handles {
        return Ok(PointerUses {
            seen: HashMap::new(), calls: vec![], plain_calls: vec![], opaque_calls: vec![], escaping: vec![],
        });
    }
    let obligation = |id: &AstId| !info.pointer_coercions[id].dropped.is_empty();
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
    // An obligation-free entry that is not found only leaves its calls
    // uncovered; an obligation entry that is not found would be unchecked.
    if seen.keys().filter(|id| obligation(id)).count()
        != info.pointer_coercions.values().filter(|c| !c.dropped.is_empty()).count()
    {
        return Err(error(fn_span, "internal error: a function-pointer coercion that drops an implied bound was not found in the checked body"));
    }
    // FP5: pointer locals with a pending obligation are only called or copied
    // to a local. Obligation-free pointer locals (`plain`) carry no residual
    // and may flow freely; they are traced only to supply the complete target
    // set at their calls (requirement 9).
    let mut pointers: HashMap<VarIdent, AstId> = HashMap::new();
    let mut plain = mutable_handles(body, info);
    let mut allowed: HashSet<AstId> = HashSet::new();
    loop {
        let before = pointers.len() + plain.len();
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
                            .filter(|(_, c)| info.pointer_coercions.get(&c.span.id).is_some_and(|pc| !pc.dropped.is_empty()))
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
                    } else if !plain.contains_key(&b.name) {
                        let ids = match &init.x {
                            PlaceX::Temporary(i) => plain_sources(i, info, &plain),
                            PlaceX::Local(v) => plain.get(v).cloned(),
                            _ => None,
                        };
                        if let Some(ids) = ids {
                            plain.insert(b.name.clone(), ids);
                        }
                    }
                }
            }
            VisitorControlFlow::Recurse
        });
        if pointers.len() + plain.len() == before {
            break;
        }
    }
    let mut calls: Vec<(Expr, AstId)> = vec![];
    let mut plain_calls: Vec<(Expr, Vec<AstId>)> = vec![];
    let mut opaque_calls: Vec<Expr> = vec![];
    expr_visitor_walk(body, &mut |e| {
        if let Some((callee, _)) = pointer_callee(e) {
            let id = match &callee.x {
                ExprX::ReadPlace(p, _) => match &p.x {
                    PlaceX::Local(v) => pointers.get(v).copied(),
                    _ => None,
                },
                _ => None,
            }
            .or_else(|| coerced_fn_item(callee).map(|(_, c)| c.span.id)
                .filter(|id| seen.contains_key(id) && obligation(id)));
            if let Some(id) = id {
                expr_visitor_walk(callee, &mut |c| { allowed.insert(c.span.id); VisitorControlFlow::Recurse });
                calls.push((e.clone(), id));
            } else {
                // Keep the callee expression in the lowered tree. This
                // includes any reads or writes in an inline selector.
                let ids = plain_sources(callee, info, &plain);
                if let Some(ids) = ids {
                    plain_calls.push((e.clone(), ids));
                } else if let ExprX::ReadPlace(p, _) = &callee.x
                    && let PlaceX::Local(v) = &p.x
                    && !pointers.contains_key(v)
                {
                    opaque_calls.push(e.clone());
                }
            }
        }
        VisitorControlFlow::Recurse
    });
    let mut traced: HashSet<AstId> = HashSet::new();
    for (call, _) in &plain_calls {
        if let Some((callee, _)) = pointer_callee(call) {
            mark_handle(callee, &mut traced);
        }
    }
    expr_visitor_walk(body, &mut |e| {
        if let ExprX::Assign { place, rhs, op: None, .. } = &e.x
            && matches!(&place.x, PlaceX::Local(v) if plain.contains_key(v))
        {
            traced.insert(e.span.id);
            mark_handle(rhs, &mut traced);
        }
        if let ExprX::Block(stmts, _) = &e.x {
            for st in stmts.iter() {
                if let StmtX::Decl { pattern, init: Some(init), .. } = &st.x
                    && let PatternX::Var(b) = &pattern.x
                    && plain.contains_key(&b.name)
                    && let PlaceX::Temporary(i) = &init.x
                {
                    mark_handle(i, &mut traced);
                }
            }
        }
        VisitorControlFlow::Recurse
    });
    // Every occurrence of a traced local, and every coercion, that is not a
    // traced position (a plain callee, the initializer of a plain local, or
    // `let h = g;` into a plain local) lets the value leave the traced flow.
    // Escapes are the complement of the traced positions, not a list of
    // escaping forms: a borrow `&g`, a `match g`, `let mut h = g` or a spec
    // read all count (review 2026-12-20, finding 1).
    let mut escaping: Vec<AstId> = vec![];
    let escape_ids = |ids: &[AstId], escaping: &mut Vec<AstId>| {
        for id in ids {
            if !escaping.contains(id) {
                escaping.push(*id);
            }
        }
    };
    expr_visitor_walk(body, &mut |e| {
        if !traced.contains(&e.span.id)
            && let ExprX::UnaryOpr(UnaryOpr::ToDyn(..), _) = &e.x
            && info.pointer_coercions.get(&e.span.id).is_some_and(|c| c.dropped.is_empty())
        {
            escape_ids(&[e.span.id], &mut escaping);
        }
        VisitorControlFlow::Recurse
    });
    local_occurrences(body, &mut |v, span, decl| {
        let Some(ids) = plain.get(v) else { return };
        let traced_here = match decl {
            Some(st) => copy_decl(st, |b| plain.contains_key(b)),
            None => traced.contains(&span.id),
        };
        if !traced_here {
            escape_ids(ids, &mut escaping);
        }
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
        if let ExprX::UnaryOpr(UnaryOpr::ToDyn(..), _) = &e.x
            && seen.contains_key(&e.span.id)
            && obligation(&e.span.id)
        {
            escape = Some((e.span.clone(), e.span.id));
            return VisitorControlFlow::Stop(());
        }
        VisitorControlFlow::Recurse
    });
    // A local carrying an obligation may only be called or copied by
    // `let h = g;` into another such local; any other occurrence, including
    // a declaration such as `let mut h = g;`, lets it reach an unchecked call.
    if escape.is_none() {
        local_occurrences(body, &mut |v, span, decl| {
            if escape.is_some() {
                return;
            }
            let Some(id) = pointers.get(v).copied() else { return };
            let allowed_here = match decl {
                Some(st) => copy_decl(st, |b| pointers.get(b) == Some(&id)),
                None => allowed.contains(&span.id),
            };
            if !allowed_here {
                escape = Some((span.clone(), id));
            }
        });
    }
    if let Some((span, id)) = escape {
        return Err(error(&seen[&id], format!(
            "the function pointer from this coercion carries the side condition `{}` (rust#25860), which is checked only where the pointer is called; it may only be called or copied to an immutable local binding",
            info.pointer_coercions[&id].conditions.join("`, `")))
            .secondary_label(&span, "used here"));
    }
    Ok(PointerUses { seen, calls, plain_calls, opaque_calls, escaping })
}

/// Inspect only declared types and argument places. Rust lifetime inference
/// and borrow-check results are deliberately absent from this rule.
fn static_operand(f: &Function, arg: &Expr, info: &ResolutionInfo) -> bool {
    fn local<'a>(e: &'a Expr, info: &ResolutionInfo) -> Option<&'a VarIdent> {
        let ExprX::ReadPlace(p, k) = &strip_resolve(e).x else { return None };
        let p = if copies(info, k) {
            p
        } else {
            // A reborrow of *x can keep x's duration. A borrow of the
            // parameter slot &x is tied to this activation, even when
            // the reference stored in the slot is 'static.
            if !matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)) {
                return None;
            }
            let PlaceX::DerefValue(ValueDeref::Shared, _, base) = &p.x else { return None };
            base
        };
        match &p.x {
            PlaceX::Temporary(t) => local(t, info),
            PlaceX::Local(v) => Some(v),
            _ => None,
        }
    }
    let Some(v) = local(arg, info) else { return false };
    let Some(index) = f.x.params.iter().position(|p| &p.x.name == v && !p.x.user_mut) else { return false };
    matches!(f.x.attrs.loan_signature.as_ref().and_then(|s| s.inputs.get(index)),
        Some(LoanType::Reference(LoanLifetime::Static, false, _)))
}

/// A sufficient, intentionally syntactic nonescape derivation. Each use of an
/// immutable reference binding must be a checked scalar dereference, or a
/// copy to another such binding. Passing it to a function, storing, returning,
/// borrowing the slot and capturing it all require a stronger contract.
fn bounded_result(body: &Expr, call: &Expr, info: &ResolutionInfo) -> Result<(), Span> {
    let mut bindings = HashSet::new();
    let mut allowed = HashSet::new();
    let mut discarded = false;
    loop {
        let before = bindings.len();
        expr_visitor_walk(body, &mut |e| {
            if let ExprX::Block(stmts, _) = &e.x {
                for st in stmts.iter() {
                    match &st.x {
                        StmtX::Expr(value) if strip_resolve(value).span.id == call.span.id => discarded = true,
                        StmtX::Decl { pattern, init: Some(p), els: None, .. } => {
                            let from = match &p.x {
                                PlaceX::Temporary(t) => strip_resolve(t).span.id == call.span.id,
                                PlaceX::Local(v) => bindings.contains(v),
                                _ => false,
                            };
                            if !from { continue; }
                            match &pattern.x {
                                PatternX::Wildcard => discarded = true,
                                PatternX::Var(b) if b.user_mut != Some(true) && matches!(b.by_ref, ByRef::No) => {
                                    bindings.insert(b.name.clone());
                                    allowed.insert(st.span.id);
                                }
                                _ => {}
                            }
                        }
                        _ => {}
                    }
                }
            }
            let scalar = match &e.x {
                ExprX::ReadPlace(p, k) if copies(info, k) => Some(p),
                ExprX::Assign { place, .. } => Some(place),
                _ => None,
            };
            if let Some(base) = scalar.and_then(|p| match &p.x {
                PlaceX::DerefValue(ValueDeref::Shared, ty, q)
                    if matches!(&**ty, TypX::Int(_) | TypX::Bool) => Some(q),
                PlaceX::DerefMut(q) if matches!(&*p.typ, TypX::Int(_) | TypX::Bool) => Some(q),
                _ => None,
            }) {
                match &base.x {
                    PlaceX::Local(_) => { allowed.insert(e.span.id); }
                    PlaceX::Temporary(t) if strip_resolve(t).span.id == call.span.id => discarded = true,
                    _ => {}
                }
            }
            VisitorControlFlow::Recurse
        });
        if bindings.len() == before { break; }
    }
    if !discarded && bindings.is_empty() { return Err(call.span.clone()); }
    let mut failure = None;
    local_occurrences(body, &mut |v, span, _| {
        if bindings.contains(v) && !allowed.contains(&span.id) {
            failure.get_or_insert_with(|| span.clone());
        }
    });
    match failure { Some(at) => Err(at), None => Ok(()) }
}

/// Project the retained edge into the *wrapper's* binder. Both types and
/// the checked edge travel in crate metadata. A region number local to
/// the original pointer type cannot be reused at this call.
fn inherited_requirement(sig: &LoanSignature, index: usize) -> Option<LoanResidual> {
    let (LoanType::Reference(a, _, _), LoanType::Reference(b, _, _)) =
        (sig.inputs.get(index)?, &sig.output) else { return None };
    if matches!(a, LoanLifetime::Unrepresented) || matches!(b, LoanLifetime::Unrepresented) {
        return None;
    }
    Some(LoanResidual {
        provider_longer: a.clone(), provider_shorter: b.clone(),
        longer: LoanOccurrence {
            region: a.clone(), path: vec![LoanProjection::Input(index)],
            variance: LoanVariance::Contravariant, binder_depth: 0,
        },
        shorter: LoanOccurrence {
            region: b.clone(), path: vec![LoanProjection::Output],
            variance: LoanVariance::Covariant, binder_depth: 0,
        },
    })
}

/// The result of checker B's pass over one body.
pub(super) struct Checked {
    /// Inventory before replacing any indirect call by a proof-only alias.
    pub sites: Vec<super::LoanSite>,
    pub bounded: HashSet<AstId>,
    /// The provenance edge of each call through a recorded pointer.
    pub edges: HashMap<AstId, LoanDependency>,
    /// Use sites whose lender the tracked layer cannot follow: (call, description,
    /// coercion). The physical layer must instrument the body, or it is rejected.
    pub physical: Vec<(Span, String, Span)>,
    /// Erasure removes byte accesses through a tracked token, but it
    /// never supplies the provider's non-retention or projection proof.
    pub tracked: Vec<(Span, Fun, usize, Span)>,
    /// Obligated calls mapped to their actual providers. The provider must
    /// independently establish an operational summary for each such call.
    pub lowered: HashMap<AstId, Fun>,
    /// Direct calls inherit the checked edge from the wrapper interface.
    /// Keep these distinct from calls on a packed Fn operand tuple.
    pub inherited: HashMap<AstId, (Fun, usize)>,
    /// Calls through obligation-free pointers: call id to the complete target
    /// set. Lowered to a fresh name aliased to those targets, whose effects
    /// are the targets' own proved effects (requirement 9); nothing is
    /// synthesized, and an unproved target leaves the call uncovered.
    pub plain: HashMap<AstId, Vec<Fun>>,
    /// Calls through a pointer of unknown targets (`PointerUses::opaque_calls`).
    pub opaque: HashSet<AstId>,
    /// Escaping obligation-free coercions: coercion id, target and span.
    pub escaping: Vec<(AstId, Fun, Span, Typ)>,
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
    let handles = f.x.params.iter().any(|p| is_handle(&p.x.typ));
    if info.pointer_coercions.is_empty() && !cx.obligations && !handles {
        return Ok(Checked {
            sites: vec![], bounded: HashSet::new(), edges: HashMap::new(), physical: vec![], tracked: vec![], lowered: HashMap::new(), inherited: HashMap::new(),
            plain: HashMap::new(), opaque: HashSet::new(), escaping: vec![],
        });
    }
    let PointerUses { seen, calls, plain_calls, opaque_calls, escaping } = uses(body, info, &f.span, handles)?;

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
        if entry.dropped.is_empty() {
            // An obligation-free coercion needs no proved return origin here;
            // its calls take the target's whole proved effect in the physical
            // layer, or stay uncovered.
            continue;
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
    let mut inherited = Vec::new();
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
        {
            inherited.push((e.clone(), fun.clone(), dep.parameter, args.get(dep.parameter).cloned(), coercion.clone()));
            if forwarded.contains(&e.span.id) { return VisitorControlFlow::Recurse; }
            local.push((e.clone(), format!("`{}`", crate::ast_util::fun_as_friendly_rust_name(fun)),
                args.get(dep.parameter).cloned(), coercion.clone()));
        }
        VisitorControlFlow::Recurse
    });
    let mut plain: HashMap<AstId, Vec<Fun>> = HashMap::new();
    for (call, ids) in &plain_calls {
        let mut targets: Vec<Fun> = vec![];
        for id in ids {
            let t = info.pointer_coercions[id].target.clone();
            if !targets.contains(&t) {
                targets.push(t);
            }
        }
        plain.insert(call.span.id, targets);
    }
    let opaque = opaque_calls.iter().map(|c| c.span.id).collect();
    let mut escaping_targets = vec![];
    for id in escaping {
        let mut coercion = None;
        expr_visitor_walk(body, &mut |e| {
            if e.span.id == id && coercion.is_none() {
                coercion = Some(e.clone());
            }
            VisitorControlFlow::Recurse
        });
        if let Some(c) = coercion {
            escaping_targets.push((id, info.pointer_coercions[&id].target.clone(), c.span.clone(), c.typ.clone()));
        }
    }
    let mut sites = vec![];
    let mut bounded = HashSet::new();
    let mut ids = HashSet::new();
    for (id, at) in &seen {
        let entry = &info.pointer_coercions[id];
        let targets = vec![crate::ast_util::fun_as_friendly_rust_name(&entry.target)];
        let rule = if !entry.residuals.is_empty() { "carry_residuals" }
            else if escaping_targets.iter().any(|(i,..)| i == id) { "escaping_conversion" }
            else { "local_target" };
        sites.push(super::LoanSite::new("coercion", at, targets, entry.residuals.clone(), rule));
    }
    for (call, id) in &calls {
        if !ids.insert(call.span.id) {
            return Err(error(&call.span, "loan check: duplicate pending invocation identity"));
        }
        let entry = &info.pointer_coercions[id];
        let target = crate::ast_util::fun_as_friendly_rust_name(&entry.target);
        let origin = &edges[&call.span.id];
        let rule = if forwarded.contains(&call.span.id) { "forwarded_dependency" }
            else { "retained_dependency" };
        let mut site = super::LoanSite::new("call", &call.span, vec![target], entry.residuals.clone(), rule);
        site.coercions.push(*id);
        site.origin = Some(origin.parameter);
        site.type_arguments = entry.type_arguments.clone();
        sites.push(site);
    }
    for (call, from) in &plain_calls {
        let mut site = super::LoanSite::new("call", &call.span,
            plain[&call.span.id].iter().map(crate::ast_util::fun_as_friendly_rust_name).collect(),
            vec![], "known_targets");
        site.coercions = from.clone();
        sites.push(site);
    }
    for call in &opaque_calls {
        sites.push(super::LoanSite::new("call", &call.span, vec![], vec![], "callback_interface"));
    }
    sites.sort_by_key(|s| s.id);
    for (call, id) in &calls {
        let entry = &info.pointer_coercions[id];
        let dep = &edges[&call.span.id];
        let (_, packed) = pointer_callee(call).unwrap();
        let mut all_static = true;
        for (residual, display) in entry.residuals.iter().zip(&entry.conditions) {
            let [LoanProjection::Input(i)] = residual.longer.path.as_slice() else {
                return Err(error(&call.span, "loan check: cannot instantiate this input projection"));
            };
            let Some(arg) = super::retained::pointer_operand(packed, *i) else {
                return Err(error(&call.span, "loan check: missing argument for a pending lifetime requirement"));
            };
            if static_operand(f, arg, info) { continue; }
            all_static = false;
            // A one-source projection permits a bounded invocation only
            // with a checked, non-retaining provider and a closed result flow.
            // Multi-source admission requires its own simultaneous proof.
            if *i != dep.parameter || !entry.residuals.iter().all(|r| r.longer.path == residual.longer.path) {
                return Err(error(&call.span, format!(
                    "loan check: argument {i} cannot establish `{display}` at this invocation, even if the result is discarded"))
                    .secondary_label(&arg.span, "supply a reference with the required duration")
                    .secondary_label(&seen[id], "this coercion carries the lifetime requirement"));
            }
        }
        if all_static {
            sites.iter_mut().find(|s| s.id == call.span.id && s.kind == "call").unwrap().rule = "static_input";
        } else if !forwarded.contains(&call.span.id) {
            bounded.insert(call.span.id);
        }
    }
    let mut checked = Checked {
        sites, bounded, edges, physical: vec![], tracked: vec![], lowered: HashMap::new(), inherited: HashMap::new(), plain, opaque, escaping: escaping_targets,
    };
    if derived.is_some() && matches!(&*f.x.outer_ret.x.typ, TypX::Decorate(TypDecoration::Ref, ..) | TypX::MutRef(_)) {
        for (call, id) in &calls {
            if !forwarded.contains(&call.span.id) { continue; }
            let entry = &info.pointer_coercions[id];
            checked.lowered.insert(call.span.id, entry.target.clone());
            checked.bounded.insert(call.span.id);
            checked.physical.push((call.span.clone(), "this forwarded call".into(), seen[id].clone()));
        }
    }
    for (call, fun, index, arg, cause) in inherited {
        let target = crate::ast_util::fun_as_friendly_rust_name(&fun);
        let residual = inherited_requirement(&cx.contracts[&fun], index);
        let rule = if forwarded.contains(&call.span.id) {
            if derived.is_some() && matches!(&*call.typ, TypX::Decorate(TypDecoration::Ref, ..) | TypX::MutRef(_)) {
                checked.physical.push((call.span.clone(), format!("`{target}`"), cause.clone()));
            }
            "forwarded_dependency"
        } else if arg.as_ref().is_some_and(|a| static_operand(f, a, info)) {
            "static_input"
        } else {
            checked.bounded.insert(call.span.id);
            "retained_dependency"
        };
        let mut site = super::LoanSite::new("direct_call", &call.span, vec![target],
            residual.into_iter().collect(), rule);
        site.origin = Some(index);
        site.causes.push(cause.as_string.to_string());
        checked.sites.push(site);
        checked.inherited.insert(call.span.id, (fun, index));
    }
    checked.sites.sort_by_key(|s| s.id);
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
        if tracked {
            let (target, origin) = if let Some((fun, index)) = checked.inherited.get(&call.span.id) {
                (fun.clone(), *index)
            } else if let Some((_, source)) = calls.iter().find(|(c, _)| c.span.id == call.span.id)
                && let Some(edge) = checked.edges.get(&call.span.id)
            {
                (info.pointer_coercions[source].target.clone(), edge.parameter)
            } else {
                return Err(error(&call.span, "loan check: missing provider for a tracked pointer call"));
            };
            checked.tracked.push((call.span.clone(), target, origin, coercion.clone()));
            if let Some(site) = checked.sites.iter_mut().find(|s| s.id == call.span.id) {
                site.rule = "tracked_generation";
            }
            continue;
        }
        if arg.is_none() {
            return Err(error(&call.span, format!(
                "loan check: the result of {what} derives from an argument that this call does not pass (rust#25860)"))
                .secondary_label(coercion, "the coercion drops the bound here"));
        }
        if checked.bounded.contains(&call.span.id) {
            if let Err(at) = bounded_result(body, call, info) {
                return Err(error(&at,
                    "loan check: a locally shortened result can escape or require a longer lifetime. Use the lender's lifetime or keep the result local")
                    .secondary_label(&call.span, "the result borrows its lender only for the checked local use")
                    .secondary_label(coercion, "the pointer promises a longer lifetime here"));
            }
            let site = checked.sites.iter_mut().find(|s| s.id == call.span.id).unwrap();
            if site.residuals.is_empty() {
                return Err(error(&call.span, "loan check: the wrapper does not describe the duration of the forwarded result"));
            }
            site.rule = "bounded_local_use";
        }
        if pointer_callee(call).is_some() {
            let Some((_, source)) = calls.iter().find(|(c, _)| c.span.id == call.span.id) else {
                return Err(error(&call.span, "loan check: missing source for a pending call"));
            };
            checked.lowered.insert(call.span.id, info.pointer_coercions[source].target.clone());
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
/// a fresh alias of the actual provider, applied to
/// the tuple's fields. `restore` reverses the lowering after instrumentation.
pub(super) struct Lowering {
    originals: HashMap<Fun, (Expr, Expr)>,

    /// Obligation-free pointer calls, rewritten to a fresh name aliased to the
    /// complete target set. The alias carries no effect of its own: the
    /// physical layer resolves it to the targets' proved effects, so an
    /// unproved target leaves the call uncovered instead of receiving a
    /// synthesized identity (requirement 9).
    pub aliases: Vec<(Fun, Vec<Fun>)>,
    /// Calls through a pointer of unknown targets, rewritten to a fresh name
    /// that the physical layer gives the pointer type's callback interface.
    pub interfaces: Vec<(Fun, usize)>,
}

/// Each packed operand is a reborrow `&*e` of the argument `e`; the physical
/// layer applies effects to `e` itself.
fn unwrap_operand(f: Expr) -> Expr {
    match &f.x {
        ExprX::ReadPlace(p, _) if let PlaceX::DerefValue(ValueDeref::Shared, _, q) = &p.x
            && let PlaceX::Temporary(inner) = &q.x
            && crate::ast_util::types_equal(&inner.typ, &q.typ) => inner.clone(),
        _ => f,
    }
}

/// The positional fields of the packed operand tuple, in order.
fn tuple_fields(packed: &Expr) -> Option<Vec<Expr>> {
    let ExprX::Ctor(_, _, binders, None) = &strip_resolve(packed).x else { return None };
    let fields: Vec<Expr> = (0..binders.len()).map(|i| {
        let field = crate::def::positional_field_ident(i);
        binders.iter().find(|b| b.name == field).map(|b| b.a.clone())
    }).collect::<Option<_>>().unwrap_or_default();
    (fields.len() == binders.len()).then_some(fields)
}

pub(super) fn callee_local(callee: &Expr) -> Option<&VarIdent> {
    let ExprX::ReadPlace(p, _) = &callee.x else { return None };
    let PlaceX::Local(v) = &p.x else { return None };
    Some(v)
}

pub(super) fn callee_temp(s: &Span) -> VarIdent {
    VarIdent(Arc::new("loan_callee_value%".into()), VarIdentDisambiguate::VirTemp(s.id))
}

impl Lowering {
    pub(super) fn new() -> Self {
        Lowering { originals: HashMap::new(), aliases: vec![], interfaces: vec![] }
    }

    pub(super) fn lower(&mut self, body: &Expr, checked: &Checked, model: &super::physical::Model) -> Result<Expr, VirErr> {
        let mut found: Vec<(AstId, Expr)> = vec![];
        let mut found_plain: Vec<(AstId, Expr)> = vec![];
        let mut found_opaque: Vec<(AstId, Expr)> = vec![];
        expr_visitor_walk(body, &mut |e| {
            if checked.lowered.contains_key(&e.span.id) { found.push((e.span.id, e.clone())); }
            else if checked.plain.contains_key(&e.span.id) { found_plain.push((e.span.id, e.clone())); }
            else if checked.opaque.contains(&e.span.id) { found_opaque.push((e.span.id, e.clone())); }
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
        for id in checked.lowered.keys() {
            if found.iter().filter(|(seen, _)| seen == id).count() != 1 {
                return Err(error(&body.span, "loan check: a pending call must be lowered exactly once"));
            }
        }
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
            if !dep.fields.is_empty() || !crate::ast_util::types_equal(&call.typ, param) {
                return Err(fail(&call, "the provider must prove the projected return place"));
            }
            let segment = crate::ast::Segment::V(Arc::new(format!("loan_pointer_call%{}", self.originals.len())), 0);
            let name = Arc::new(FunX { path: crate::def::nonstatic_call_path(false).push_segment(segment) });
            self.originals.insert(name.clone(), (call.clone(), packed.clone()));
            self.aliases.push((name.clone(), vec![checked.lowered[&id].clone()]));
            names.insert(id, (name, fields));
        }
        // Obligation-free pointer calls: rewrite to an alias of the complete
        // target set. An unsupported shape is skipped, not an error; without
        // a pending obligation the call keeps its uncovered coverage status.
        for (id, call) in found_plain {
            let Some((_, packed)) = pointer_callee(&call) else { continue };
            let Some(fields) = tuple_fields(packed) else { continue };
            let fields: Vec<Expr> = fields.into_iter().map(unwrap_operand).collect();
            let segment = crate::ast::Segment::V(Arc::new(format!("loan_pointer_call%{}", self.originals.len())), 0);
            let name = Arc::new(FunX { path: crate::def::nonstatic_call_path(false).push_segment(segment) });
            self.originals.insert(name.clone(), (call.clone(), packed.clone()));
            self.aliases.push((name.clone(), checked.plain[&id].clone()));
            names.insert(id, (name, fields));
        }
        for (id, call) in found_opaque {
            let Some((callee, packed)) = pointer_callee(&call) else { continue };
            let Some(width) = model.handle_interface(&callee.typ) else { continue };
            let Some(fields) = tuple_fields(packed) else { continue };
            let fields: Vec<Expr> = fields.into_iter().map(unwrap_operand).collect();
            let segment = crate::ast::Segment::V(Arc::new(format!("loan_pointer_call%{}", self.originals.len())), 0);
            let name = Arc::new(FunX { path: crate::def::nonstatic_call_path(false).push_segment(segment) });
            self.originals.insert(name.clone(), (call.clone(), packed.clone()));
            self.interfaces.push((name.clone(), width));
            names.insert(id, (name, fields));
        }
        if names.is_empty() { return Ok(body.clone()); }
        crate::ast_visitor::map_expr_visitor(body, &|e: &Expr| {
            if let Some((name, fields)) = names.get(&e.span.id)
                && let ExprX::Call { target: CallTarget::Fun(kind, _, typs, impls, attrs), post_args, body, .. } = &e.x
            {
                // Map bottom up. Reusing the original fields here would
                // erase the instrumentation of a nested invocation. The
                // last operand is internal to this transform. The physical
                // pass evaluates it *first*, before the actual arguments.
                let (callee, packed) = pointer_callee(e).ok_or_else(||
                    fail(e, "the invocation identity no longer names the original call"))?;
                let operands = tuple_fields(packed).filter(|args| args.len() == fields.len())
                    .ok_or_else(|| fail(e, "the argument list changed during lowering"))?;
                let mut args = operands.into_iter().map(unwrap_operand).collect::<Vec<_>>();
                args.push(callee.clone());
                return Ok(e.new_x(ExprX::Call {
                    target: CallTarget::Fun(kind.clone(), name.clone(), typs.clone(), impls.clone(), attrs.clone()),
                    args: Arc::new(args), post_args: post_args.clone(), body: body.clone(),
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
                let n = tuple_fields(packed).unwrap().len();
                let (callee, values) = if args.len() == n + 1 {
                    // Instrumentation was transactional and this body was
                    // left uncovered. Restore the executable call unchanged.
                    (args[n].clone(), &args[..n])
                } else if args.len() == n {
                    let value = if callee_local(callee).is_some() { callee.clone() }
                        else { callee.new_x(ExprX::Var(callee_temp(&e.span))) };
                    (value, args.as_slice())
                } else {
                    return Err(error(&e.span, "loan check: invalid lowered call operand count"));
                };
                let packed = replace_fields(packed, values);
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
