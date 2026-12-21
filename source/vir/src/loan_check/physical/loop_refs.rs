//! Infer checked loop clauses for reference slots whose referents come from
//! known local places. A slot's tag may change on every visit to a reborrow site.
use super::*;
use std::collections::BTreeMap;

type Uses = BTreeMap<VarIdent, bool>; // true if the referent must allow a write
pub(super) struct Origin {
    pub(super) base: Place,
    pub(super) returned_field: Option<(usize, usize)>,
}

type Origins = BTreeMap<(VarIdent, Vec<Ident>, Option<(usize, usize)>), Origin>;

#[derive(Default)]
pub(super) struct LoopReferences {
    origins: HashMap<VarIdent, Option<Origins>>,
    uses: HashMap<usize, Uses>,
    reborrowed: BTreeSet<VarIdent>,
}

pub(super) fn through(p: &Place) -> Option<&VarIdent> {
    match &p.x {
        PlaceX::Field(_, base) | PlaceX::Index(base, ..) => through(base),
        PlaceX::DerefMut(base) | PlaceX::DerefValue(ValueDeref::Shared, _, base) => {
            if let PlaceX::Local(v) = &base.x {
                Some(v)
            } else {
                None
            }
        }
        _ => None,
    }
}

// Strip the compiler's implicit reborrow of a temporary. Keep the complete
// resolved field path. A reborrow through the very slot preserves its origin.
fn assigned_from<'a>(mut e: &'a Expr, info: &ResolutionInfo) -> Option<&'a Place> {
    loop {
        let p = match &e.x {
            ExprX::EvalAndResolve(v, _) => {
                e = v;
                continue;
            }
            ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => p,
            ExprX::ReadPlace(p, k)
                if matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)) =>
            {
                p
            }
            _ => return None,
        };
        if let PlaceX::DerefValue(ValueDeref::Shared, _, base) | PlaceX::DerefMut(base) = &p.x
            && let PlaceX::Temporary(inner) = &base.x
        {
            e = inner;
        } else {
            return Some(p);
        }
    }
}

fn fixed_path(p: &Place) -> Option<(VarIdent, Vec<Ident>)> {
    let mut path = Vec::new();
    let owner = projected_local(p, &mut path)?;
    Some((owner.clone(), path))
}

// A directly borrowed local or field has an exact origin at this point. A
// later assignment to the slot need not have the same origin.
pub(super) fn direct_origin(e: &Expr, info: &ResolutionInfo) -> Option<Place> {
    let p = assigned_from(e, info)?;
    fixed_path(p)?;
    Some(p.clone())
}

// A returned reference contributes an origin only when a checked effect
// identifies a fixed range in the selected argument. Its lifetime alone
// does not identify that storage.
fn returned_origin(mut e: &Expr, info: &ResolutionInfo, model: &Model) -> Option<Origin> {
    loop {
        match &e.x {
            ExprX::EvalAndResolve(inner, _) => e = inner,
            ExprX::ReadPlace(p, k)
                if matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)) =>
            {
                let PlaceX::DerefValue(ValueDeref::Shared, _, base) = &p.x else { return None };
                let PlaceX::Temporary(inner) = &base.x else { return None };
                e = inner;
            }
            ExprX::Call { target, args, body: None, post_args: None } => {
                let effects = model.call_effects(super::super::retained::resolved_callee(target)?).ok()?;
                let effect = *effects.first()?;
                // Reuse a common footprint only if every possible provider
                // established it independently.
                if effects.iter().any(|e| e.parameter != effect.parameter
                    || e.width != effect.width || e.access != effect.access) { return None; }
                let returned_field = match effect.access {
                    ScalarLoanAccess::SharedReturnField { offset, field_width, .. } |
                    ScalarLoanAccess::MutableReturnField { offset, field_width, .. } => Some((offset, field_width)),
                    ScalarLoanAccess::SharedReturnCopy | ScalarLoanAccess::MutableReturnArgument |
                    ScalarLoanAccess::GenericArgumentReturn { .. } | ScalarLoanAccess::SharedProjection { .. } => None,
                    _ => return None,
                };
                let base = direct_origin(args.get(effect.parameter)?, info)?;
                return Some(Origin { base, returned_field });
            }
            _ => return None,
        }
    }
}

fn source(e: &Expr, info: &ResolutionInfo, model: &Model) -> Option<Origin> {
    assigned_from(e, info)
        .map(|p| Origin { base: p.clone(), returned_field: None })
        .or_else(|| returned_origin(e, info, model))
}

impl LoopReferences {
    fn record_origin(&mut self, id: &VarIdent, origin: Option<Origin>) {
        if origin.as_ref().is_some_and(|o| through(&o.base).is_some()) {
            self.reborrowed.insert(id.clone());
        }
        let entry = self.origins.entry(id.clone()).or_insert_with(|| Some(Origins::new()));
        // Reborrowing the same slot changes its tag but keeps its footprint.
        if origin.as_ref().is_some_and(|o| {
            o.returned_field.is_none()
                && matches!(
                    &o.base.x,
                    PlaceX::DerefMut(_) | PlaceX::DerefValue(ValueDeref::Shared, _, _)
                )
                && through(&o.base) == Some(id)
        }) {
            return;
        }
        if let Some(origin) = origin
            && let Some((root, path)) = fixed_path(&origin.base)
        {
            if let Some(places) = entry {
                places.entry((root, path, origin.returned_field)).or_insert(origin);
            }
        } else {
            // An unresolved origin makes an enumeration of known places incomplete.
            *entry = None;
        }
    }

    pub(super) fn infer(body: &Expr, info: &ResolutionInfo, model: &Model) -> Self {
        let mut refs = Self::default();
        let mut initializers = Vec::new();
        expr_visitor_walk(body, &mut |e| {
            if proof_observation(e) {
                return VisitorControlFlow::Return;
            }
            if let ExprX::Assign { place, rhs, .. } = &e.x
                && let PlaceX::Local(id) = &place.x
                && is_borrowed_resource_type(&place.typ)
            {
                refs.record_origin(id, source(rhs, info, model));
            }
            if let ExprX::Block(stmts, _) = &e.x {
                for st in stmts.iter() {
                    if let StmtX::Decl { pattern, init: Some(p), .. } = &st.x
                        && let PatternX::Var(binding) = &pattern.x
                        && is_borrowed_resource_type(&binding.typ)
                    {
                        initializers.push((binding.name.clone(), p.clone()));
                    }
                }
            }
            VisitorControlFlow::Recurse
        });
        // Zero iterations leave the initializer in the slot. It may designate
        // a different place from every assignment in the body.
        for (slot, init) in initializers {
            let origin = match &init.x {
                PlaceX::Temporary(v) => source(v, info, model),
                _ => None,
            };
            if refs.origins.contains_key(&slot)
                || matches!(&init.x, PlaceX::Temporary(e) if returned_origin(e, info, model).is_some())
                || origin
                    .as_ref()
                    .is_some_and(|o| o.returned_field.is_some() || through(&o.base).is_some())
            {
                refs.record_origin(&slot, origin);
            }
        }
        if !refs.reborrowed.is_empty() || refs.origins.values().any(Option::is_some) {
            refs.before(body, &mut Uses::new());
        }
        refs
    }

    pub(super) fn at(&self, label: usize) -> impl Iterator<Item = (&VarIdent, &Origins, bool)> {
        self.uses.get(&label).into_iter().flatten().filter_map(|(id, write)| {
            let origins = self.origins.get(id)?.as_ref()?;
            (!origins.is_empty()).then_some((id, origins, *write))
        })
    }

    // Some slots hold a borrow through another slot with several reaching
    // values. The actual tag still describes one allocation and one loan.
    pub(super) fn indirect_at(&self, label: usize) -> impl Iterator<Item = (&VarIdent, bool)> {
        self.uses.get(&label).into_iter().flatten().filter_map(|(id, write)| {
            let has_exact_origin = self
                .origins
                .get(id)
                .and_then(Option::as_ref)
                .is_some_and(|origins| !origins.is_empty());
            (self.reborrowed.contains(id) && !has_exact_origin).then_some((id, *write))
        })
    }

    // Backward demand. An assignment kills the old value. At a conditional,
    // only an access needed on both continuations is unconditional. The loop
    // joins demands for exiting and for taking another iteration.
    fn before(&mut self, e: &Expr, uses: &mut Uses) {
        if proof_observation(e) {
            return;
        }
        let (place, write) = match &e.x {
            ExprX::Block(stmts, tail) => {
                if let Some(t) = tail {
                    self.before(t, uses);
                }
                for st in stmts.iter().rev() {
                    match &st.x {
                        StmtX::Expr(x) => self.before(x, uses),
                        StmtX::Decl { init: Some(p), .. } => self.before_place(p, false, uses),
                        _ => {}
                    }
                }
                return;
            }
            ExprX::If(c, yes, no) => {
                let mut other = uses.clone();
                self.before(yes, uses);
                if let Some(no) = no {
                    self.before(no, &mut other);
                }
                uses.retain(|k, w| {
                    let Some(on_other_branch) = other.get(k) else {
                        return false;
                    };
                    *w &= *on_other_branch;
                    true
                });
                self.before(c, uses);
                return;
            }
            ExprX::Loop { cond, body, label, .. } => {
                let exit = uses.clone();
                loop {
                    let last = uses.clone();
                    self.before(body, uses);
                    for (v, w) in &exit {
                        *uses.entry(v.clone()).or_default() |= *w;
                    }
                    if let Some(c) = cond {
                        self.before(c, uses);
                    }
                    if *uses == last {
                        break;
                    }
                }
                self.uses.insert(label.id, uses.clone());
                return;
            }
            ExprX::Return(v) => {
                uses.clear();
                if let Some(v) = v {
                    self.before(v, uses);
                }
                return;
            }
            ExprX::Assign { place, rhs, .. } => {
                if let PlaceX::Local(id) = &place.x {
                    uses.remove(id);
                }
                self.before_place(place, true, uses);
                self.before(rhs, uses);
                return;
            }
            ExprX::ReadPlace(p, _) | ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => {
                (p, false)
            }
            _ => {
                let mut operands = Vec::new();
                expr_visitor_walk(e, &mut |x| {
                    if Arc::ptr_eq(x, e) {
                        return VisitorControlFlow::Recurse;
                    }
                    operands.push(x.clone());
                    VisitorControlFlow::Return
                });
                for x in operands.iter().rev() {
                    self.before(x, uses);
                }
                return;
            }
        };
        self.before_place(place, write, uses);
    }

    fn before_place(&mut self, p: &Place, write: bool, uses: &mut Uses) {
        if let Some(id) = through(p) {
            *uses.entry(id.clone()).or_default() |= write;
        }
        match &p.x {
            PlaceX::Temporary(e) => self.before(e, uses),
            PlaceX::Field(_, q) | PlaceX::DerefMut(q) | PlaceX::DerefValue(_, _, q) => {
                self.before_place(q, false, uses);
            }
            PlaceX::Index(q, i, ..) => {
                self.before(i, uses);
                self.before_place(q, false, uses);
            }
            _ => {}
        }
    }
}

/// Recover a conditional reference operand from a copy-returning call.
/// This is used to *propose* an induction clause. Its truth is checked at
/// entry and on each backedge, including the actual tag produced by a call.
fn choice<'a>(mut e: &'a Expr, info: &ResolutionInfo, model: &Model)
    -> Option<(&'a Expr, Place, Place)> {
    fn peel<'a>(mut e: &'a Expr, info: &ResolutionInfo) -> &'a Expr {
        loop {
            match &e.x {
                ExprX::EvalAndResolve(v, _) => e = v,
                ExprX::Block(stmts, Some(v)) if stmts.is_empty() => e = v,
                ExprX::ReadPlace(p, k)
                    if matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor))
                        && let PlaceX::DerefValue(ValueDeref::Shared, _, b) = &p.x
                        && let PlaceX::Temporary(v) = &b.x => e = v,
                _ => return e,
            }
        }
    }
    loop {
        match &peel(e,info).x {
            ExprX::Call { target, args, post_args: None, body: None } => {
                let fun = super::super::retained::resolved_callee(target)?;
                let effects = model.call_effects(fun).ok()?;
                let index = effects.first()?.parameter;
                if !effects.iter().all(|effect| effect.parameter == index &&
                    matches!(effect.access, ScalarLoanAccess::SharedReturnCopy
                        | ScalarLoanAccess::GenericArgumentReturn { mutable: false, .. }
                        | ScalarLoanAccess::SharedProjection { .. })) { return None; }
                e = args.get(index)?;
            }
            ExprX::If(test, yes, Some(no)) => {
                let yes = direct_origin(peel(yes,info), info)?;
                let no = direct_origin(peel(no,info), info)?;
                return Some((test, yes, no));
            }
            _ => return None,
        }
    }
}

/// For an assignment selected by a counted loop's index, remember the
/// choice at the last completed iteration. A zero-iteration path retains
/// the incoming tag. An imprecise prediction cannot become an assumption.
pub(super) fn last_choice(
    frame: &mut Frame, e: &Expr, prefix: &mut Vec<Stmt>, predicates: &mut Vec<Expr>,
) -> Option<VarIdent> {
    let ExprX::Loop { body, is_for_loop: false, .. } = &e.x else { return None };
    frame.loop_frame.as_ref()?;
    let ExprX::Block(stmts, None) = &body.x else { return None };
    let mut assignments = stmts.iter().enumerate().filter_map(|(n, st)| {
        let StmtX::Expr(e) = &st.x else { return None };
        let ExprX::Assign { place, rhs, op: None, .. } = &e.x else { return None };
        let PlaceX::Local(id) = &place.x else { return None };
        let (test, yes, no) = choice(rhs, frame.info, frame.model)?;
        Some((n, id, test, yes, no))
    });
    let (at, slot, test, yes, no) = assignments.next()?;
    if assignments.next().is_some() || !frame.initialized_refs.contains(slot) { return None; }
    let guard = parameter_loop::guard(frame, test)?;
    let ExprX::Binary(op, lhs, rhs) = &guard.x else { return None };
    let ExprX::Var(index) = &lhs.x else { return None };
    if !matches!(&rhs.x, ExprX::Const(_)) &&
        !matches!(&rhs.x, ExprX::Var(id) if frame.immutable_scalars.contains(id)) { return None; }
    let step = stmts[at+1..].iter().find_map(|st| {
        let StmtX::Expr(e) = &st.x else { return None };
        let ExprX::Assign { place, rhs, op: Some(BinaryOp::Arith(ArithOp::Add(_))), .. } = &e.x
            else { return None };
        if !matches!(&place.x, PlaceX::Local(id) if id == index) { return None; }
        matches!(&rhs.x, ExprX::Const(Constant::Int(_))).then(|| rhs.clone())
    })?;
    let s = &e.span;
    let initial = frame.place_tag(frame.readable_origins.get(slot)?)??;
    let first = frame.place_tag(&yes)??;
    let second = frame.place_tag(&no)??;
    let current = frame.tag(s, slot)?;
    let entry_id = frame.temp("loan_index_on_entry%");
    let entry = var(s, &entry_id, &lhs.typ);
    prefix.push(bind(s, entry_id, lhs.clone(), Mode::Spec));
    predicates.push(crate::ast_util::mk_ineq(s, &entry, lhs, InequalityOp::Le));
    let previous = SpannedTyped::new(s, &crate::ast_util::int_typ(),
        ExprX::Binary(BinaryOp::Arith(ArithOp::Sub(OverflowBehavior::Allow)), lhs.clone(), step));
    let selected = guard.new_x(ExprX::Binary(*op, previous, rhs.clone()));
    let last = first.new_x(ExprX::If(selected, first.clone(), Some(second)));
    let source = initial.new_x(ExprX::If(mk_eq(s,lhs,&entry), initial.clone(), Some(last)));
    predicates.push(frame.model.call(s, "local_loop_reference", vec![
        frame.state(s), source, current, mk_bool(s, false),
    ]));
    Some(slot.clone())
}
