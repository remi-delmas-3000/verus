//! By-value pointer transfer. Pair each reference leaf with its Ptr while
//! pointer kinds and paths are still available. The static path identifies
//! the slot. Borrowing its address needs ordinary place lowering.
use super::*;
use LoanPointerKind as Kind;
use LoanProjection as PathStep;

// Verify the complete model before generating the first transfer.
// An older vstd might have the scalar model without the transfer module.
pub(in crate::loan_check) fn check_model(model: &Model, f: &Function) -> Result<(), VirErr> {
    if signature(f).is_none() && projection::projection_signature(f).is_none() { return Ok(()); }
    for name in [
        "box_pointer", "initial_state", "ln", "mutable_pointer", "owner", "pointer_tag",
        "projection_entry", "projection_frame", "projection_input", "raw_const_pointer",
        "raw_mut_pointer", "shared_pointer", "transfer_begin", "transfer_call",
        "transfer_call_ok", "transfer_child", "transfer_copy", "transfer_copy_ok",
        "transfer_delegate", "transfer_end", "transfer_end_ok", "transfer_enter",
        "transfer_enter_ok", "transfer_finish", "transfer_finish_ok", "transfer_keep",
        "transfer_keep_guard", "transfer_next", "transfer_observe", "transfer_origin",
        "transfer_receive", "transfer_release", "transfer_release_ok", "transfer_result",
        "transfer_state", "transfer_view", "transfer_promoted", "transfer_observe_promoted",
    ] {
        if !model.operations.contains_key(name) {
            return Err(error(&f.span, format!(
                "loan check: missing pointer transfer operation `{name}`. Rebuild vstd with this verifier")));
        }
    }
    Ok(())
}

impl Kind {
    fn raw(self) -> bool { matches!(self, Self::RawMut | Self::RawConst) }
    fn reserve(self) -> bool { matches!(self, Self::Mutable | Self::Boxed) }
    fn constructor(self) -> &'static str {
        match self {
            Self::Shared => "shared_pointer",
            Self::Mutable => "mutable_pointer",
            Self::RawConst => "raw_const_pointer",
            Self::RawMut => "raw_mut_pointer",
            Self::Boxed => "box_pointer",
        }
    }
}

fn raw_type(t: &Typ) -> Option<(&Typ, Kind)> {
    let (ptr, kind) = match &**t {
        TypX::Decorate(TypDecoration::ConstPtr, _, inner) => (inner, Kind::RawConst),
        _ => (t, Kind::RawMut),
    };
    let TypX::Primitive(Primitive::Ptr, args) = &**ptr else { return None };
    Some((args.first()?, kind))
}

fn shape(t: &Typ, path: &mut Vec<PathStep>, leaves: &mut Vec<LoanSlot>) -> Option<()> {
    let (kind, ty) = match &**t {
        TypX::Decorate(TypDecoration::Ref, _, inner) => (Kind::Shared, inner),
        TypX::MutRef(inner) => (Kind::Mutable, inner),
        TypX::Primitive(Primitive::Ptr, _) | TypX::Decorate(TypDecoration::ConstPtr, ..) => {
            let (target, kind) = raw_type(t)?;
            (kind, target)
        }
        TypX::Decorate(TypDecoration::Box, Some(alloc), inner) => {
            let TypX::Datatype(Dt::Path(global), _, _) = &*alloc.allocator_typ else { return None };
            if !super::super::retained::is_std_type(global, CrateId::Alloc, "alloc", "Global") {
                return None;
            }
            (Kind::Boxed, inner)
        }
        TypX::Datatype(Dt::Tuple(n), args, _) if *n == args.len() => {
            for (i, field) in args.iter().enumerate() {
                path.push(PathStep::Field(i));
                shape(field, path, leaves)?;
                path.pop();
            }
            return Some(());
        }
        TypX::Int(_) | TypX::Bool => return Some(()),
        _ => return None,
    };
    // Passing raw pointers by value does not require any dereferenceability
    // premise. References and Box require the frozen, Unpin layout here.
    let width = if matches!(&**ty, TypX::Datatype(Dt::Tuple(0), ..)) { Some(0) } else { size(ty) };
    if !kind.raw() && width.is_none() { return None; }
    leaves.push(LoanSlot { path: path.clone(), kind, width });
    Some(())
}

pub(super) fn signature(f: &Function) -> Option<(Vec<LoanSlot>, Vec<LoanSlot>)> {
    if !matches!(f.x.kind, FunctionKind::Static) || f.x.mode != Mode::Exec
        || f.x.outer_ret.x.mode != Mode::Exec || f.x.attrs.is_external_body { return None; }
    let mut outputs = Vec::new();
    shape(&f.x.outer_ret.x.typ, &mut vec![PathStep::Output], &mut outputs)?;
    if outputs.is_empty() || (outputs.len() == 1
        && matches!(outputs[0].kind, Kind::Shared | Kind::Mutable)
        && outputs[0].path.len() == 1) { return None; }
    let mut inputs = Vec::new();
    for (i, p) in f.x.params.iter().enumerate() {
        if p.x.mode != Mode::Exec { return None; }
        shape(&p.x.typ, &mut vec![PathStep::Input(i)], &mut inputs)?;
    }
    (!inputs.is_empty()).then_some((inputs, outputs))
}

fn source_type<'a>(sig: &'a LoanSignature, slot: &LoanSlot) -> Option<&'a LoanType> {
    let (first, fields) = slot.path.split_first()?;
    let mut t = match first {
        PathStep::Input(i) => sig.inputs.get(*i)?,
        PathStep::Output => &sig.output,
        _ => return None,
    };
    for field in fields {
        let (PathStep::Field(i), LoanType::Tuple(ts)) = (field, t) else { return None };
        t = ts.get(*i)?;
    }
    Some(t)
}

/// Validate the transfer again on import. Reject a dropped Box, a duplicated
/// exclusive result, a mismatched path, or a hidden extension of a lifetime.
pub(super) fn fits(f: &Function, flow: &LoanFlow) -> bool {
    let Some((inputs, results)) = signature(f) else { return false };
    let Some(sig) = f.x.attrs.loan_signature.as_ref() else { return false };
    if (flow.sites == 0 && inputs.iter().any(|i| !i.kind.raw())) || flow.inputs != inputs || flow.results != results
        || results.len() != flow.sources.len() { return false; }
    let mut consumed = HashSet::new();
    for (&i, result) in flow.sources.iter().zip(&results) {
        let Some(input) = inputs.get(i) else { return false };
        if result.width != input.width { return false; }
        let Some(a) = source_type(sig, input) else { return false };
        let Some(b) = source_type(sig, result) else { return false };
        if input.kind != result.kind {
            // Only the raw mutability qualifier can change. Retain the
            // pointee signature, including all nested loan lifetimes.
            if !input.kind.raw() || !result.kind.raw()
                || !matches!((a, b), (LoanType::RawPointer { pointee: x, .. },
                    LoanType::RawPointer { pointee: y, .. }) if x == y)
            { return false; }
            continue;
        }
        if a != b || matches!(a, LoanType::Reference(LoanLifetime::Unrepresented, ..)) {
            return false;
        }
        if input.kind.reserve() && !consumed.insert(i) { return false; }
    }
    inputs.iter().enumerate().all(|(i,p)| p.kind != Kind::Boxed || consumed.contains(&i))
}

#[derive(Clone)]
struct Leaf {
    path: Vec<PathStep>,
    kind: Kind,
    source: usize,
    pointer: Expr,
}

impl Leaf {
    fn tag(&self, frame: &Frame, s: &Span) -> Expr {
        frame.model.call(s, "pointer_tag", vec![self.pointer.clone()])
    }

    /// Project the actual operand once it has been evaluated. A transfer
    /// may reorder tuple fields, so use this binding's path, not its origin.
    fn pack(&mut self, frame: &mut Frame, mut value: Expr, out: &mut Vec<Stmt>) -> Option<Expr> {
        if self.kind == Kind::Boxed { return Some(value); }
        let s = value.span.clone();
        for step in &self.path {
            let PathStep::Field(i) = step else { return None };
            let TypX::Datatype(Dt::Tuple(n), args, _) = &*value.typ else { return None };
            let typ = args.get(*i)?.clone();
            let field = UnaryOpr::Field(crate::ast_util::mk_tuple_field_opr(*n, *i));
            value = SpannedTyped::new(&s, &typ, ExprX::UnaryOpr(field, value));
        }
        let tag = self.tag(frame, &s);
        let (payload, ptr) = reference_value::pack(&s, frame.temp("loan_ref%transfer"), value, tag, out);
        self.pointer = frame.model.call(&s, self.kind.constructor(), vec![ptr]);
        Some(payload)
    }

    fn store(frame: &mut Frame, s: &Span, kind: Kind, tag: Expr, out: &mut Vec<Stmt>) -> Expr {
        let name = frame.temp(kind.constructor());
        let pointer = frame.model.call(s, kind.constructor(), vec![tag]);
        let saved = var(s, &name, &pointer.typ);
        out.push(bind(s, name, pointer, Mode::Spec));
        saved
    }
}

#[derive(Default)]
struct Locals {
    slots: HashMap<VarIdent, Vec<Leaf>>,
}

impl Locals {
    fn load(&mut self, p: &Place, by_move: bool) -> Option<Vec<Leaf>> {
        let mut prefix = Vec::new();
        let mut p = p;
        while let PlaceX::Field(field, base) = &p.x {
            let Dt::Tuple(n) = field.datatype else { return None };
            let i = (0..n).find(|i| crate::def::positional_field_ident(*i) == field.field)?;
            prefix.push(PathStep::Field(i));
            p = base;
        }
        prefix.reverse();
        let PlaceX::Local(v) = &p.x else { return None };
        let slots = self.slots.get_mut(v)?;
        let mut selected = Vec::new();
        for leaf in slots.iter().filter(|l| l.path.starts_with(&prefix)) {
            if leaf.kind.reserve() && !by_move { return None; }
            let mut leaf = leaf.clone();
            leaf.path.drain(..prefix.len());
            selected.push(leaf);
        }
        if by_move { slots.retain(|l| !l.path.starts_with(&prefix)); }
        Some(selected)
    }

    fn value(&mut self, e: &Expr, info: &ResolutionInfo) -> Option<Vec<Leaf>> {
        match &e.x {
            ExprX::EvalAndResolve(value, _) => self.value(value, info),
            ExprX::Const(_) if matches!(&*e.typ, TypX::Int(_) | TypX::Bool) => Some(Vec::new()),
            ExprX::ReadPlace(p, k) => match info.read_kind_finals.get(&k.id)? {
                ReadKind::Move(_) => self.load(p, true),
                ReadKind::Copy => {
                    let mut leaves = self.load(p, false)?;
                    // VIR represents a raw mutability cast as a read whose
                    // result has a different ConstPtr decoration. Preserve
                    // the Ptr while changing the destination kind.
                    if let [leaf] = leaves.as_mut_slice()
                        && leaf.path.is_empty() && leaf.kind.raw()
                    {
                        let (source, _) = raw_type(&p.typ)?;
                        let (target, kind) = raw_type(&e.typ)?;
                        if !crate::ast_util::types_equal(source, target) { return None; }
                        leaf.kind = kind;
                    }
                    Some(leaves)
                }
                ReadKind::ImmutBor => {
                    let PlaceX::DerefValue(ValueDeref::Shared, _, base) = &p.x else { return None };
                    let slots = self.load(base, false)?;
                    matches!(slots.as_slice(), [l] if l.kind == Kind::Shared && l.path.is_empty())
                        .then_some(slots)
                }
                _ => None,
            },
            ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => {
                let PlaceX::DerefMut(base) = &p.x else { return None };
                // This fragment transfers the last use. Reusing the parent
                // after the reborrow needs the general reference monitor.
                let slots = self.load(base, true)?;
                matches!(slots.as_slice(), [l] if l.kind == Kind::Mutable && l.path.is_empty())
                    .then_some(slots)
            }
            ExprX::Ctor(Dt::Tuple(n), _, fields, None) if *n == fields.len() => {
                let mut result = Vec::new();
                for (i, b) in fields.iter().enumerate() {
                    if b.name != crate::def::positional_field_ident(i) { return None; }
                    for mut slot in self.value(&b.a, info)? {
                        slot.path.insert(0, PathStep::Field(i));
                        result.push(slot);
                    }
                }
                Some(result)
            }
            _ => None,
        }
    }
}

/// Verification state for one activation. The cursor counts actual
/// retags, independently of the number of compiler temporaries. Each
/// step keeps the earlier leaves and protectors available to the proof.
struct Run {
    admitted: Expr,
    stage: Expr,
    incoming: Expr,
    parents: Vec<Expr>,
    carried: Vec<(usize, Expr, bool)>,
    guards: Vec<Expr>,
    sites: usize,
    delegated: bool,
}

impl Run {
    fn check(&self, frame: &Frame, s: &Span, ok: Expr, message: &str) -> Stmt {
        frame.check(s, mk_implies(s, &self.admitted, &ok), format!("loan check: {message}"))
    }

    fn advance(
        &mut self, frame: &mut Frame, s: &Span, next: Expr, q: Expr, out: &mut Vec<Stmt>,
    ) {
        let name = frame.temp("loan_transfer%");
        let current = var(s, &name, &next.typ);
        out.push(bind(s, name, next, Mode::Spec));
        let prev = std::mem::replace(&mut self.stage, current);
        for (source, p, reserve) in &self.carried {
            out.push(stmt(frame.model.call(s, "transfer_keep", vec![
                prev.clone(), self.stage.clone(), q.clone(), self.parents[*source].clone(),
                p.clone(), mk_bool(s, *reserve),
            ])));
        }
        for (i, tag) in self.guards.iter().enumerate() {
            out.push(stmt(frame.model.call(s, "transfer_keep_guard", vec![
                prev.clone(), self.stage.clone(), q.clone(), integer(s, i), tag.clone(),
            ])));
        }
    }

    fn retag(
        &mut self, frame: &mut Frame, s: &Span, source: usize, p: Expr, reserve: bool,
        protected: bool, out: &mut Vec<Stmt>,
    ) -> Expr {
        self.retag_from(frame, s, source, p, reserve, protected, protected, out)
    }

    fn retag_from(
        &mut self, frame: &mut Frame, s: &Span, source: usize, p: Expr, reserve: bool,
        enter: bool, protected: bool, out: &mut Vec<Stmt>,
    ) -> Expr {
        let (ok, op, mut args, message) = if enter {
            ("transfer_enter_ok", "transfer_enter", vec![self.stage.clone(), p.clone(), mk_bool(s, protected)],
             "the argument protector must be fresh and its range readable")
        } else {
            ("transfer_copy_ok", "transfer_copy", vec![self.stage.clone(), self.parents[source].clone(), p.clone()],
             "the reference or box must still carry a readable loan from its source")
        };
        if !enter { args.push(mk_bool(s, reserve)); }
        out.push(self.check(frame, s, frame.model.call(s, ok, args.clone()), message));
        if enter { args.push(mk_bool(s, reserve)); }
        let tag = frame.model.call(s, "transfer_child", vec![self.stage.clone(), p.clone()]);
        let next = frame.model.call(s, op, args);
        self.advance(frame, s, next, p, out);
        self.sites += 1;
        self.carried.push((source, tag.clone(), reserve));
        if protected { self.guards.push(tag.clone()); }
        tag
    }

    fn finish(&mut self, frame: &mut Frame, s: &Span, out: &mut Vec<Stmt>) {
        let model = frame.model;
        let guards = self.guards.clone();
        for (i, tag) in guards.iter().enumerate() {
            let args = vec![self.stage.clone(), integer(s, i), tag.clone()];
            out.push(self.check(frame, s, model.call(s, "transfer_end_ok", args.clone()),
                "the end access must be permitted with every argument still protected"));
            self.advance(frame, s, model.call(s, "transfer_end", args), tag.clone(), out);
        }
        self.guards.clear();
        for (i, tag) in guards.iter().enumerate() {
            let mut args = vec![self.stage.clone(), integer(s, i)];
            out.push(self.check(frame, s, model.call(s, "transfer_release_ok", args.clone()),
                "all end accesses must precede protector release"));
            args.push(tag.clone());
            self.advance(frame, s, model.call(s, "transfer_release", args), tag.clone(), out);
        }
        let ok = model.call(s, "transfer_finish_ok", vec![self.stage.clone()]);
        out.push(self.check(frame, s, ok, "the transfer must account for every retag and protector"));
        out.push(stmt(model.call(s, "transfer_finish", vec![self.stage.clone()])));
    }

    fn state(&self, model: &Model, s: &Span) -> Expr {
        model.call(s, "transfer_state", vec![self.stage.clone()])
    }
}


/// Materializing a new value retags reference and Box leaves. Raw pointer
/// copies preserve the *entire* original Ptr, including its dynamic identity.
fn materialize(
    frame: &mut Frame, run: &mut Run, at: &Span, ty: &Typ, value: Vec<Leaf>, out: &mut Vec<Stmt>,
) -> Option<Vec<Leaf>> {
    let mut slots = Vec::new();
    shape(ty, &mut Vec::new(), &mut slots)?;
    move_leaves(frame, run, at, &slots, value, out)
}

fn move_leaves(
    frame: &mut Frame, run: &mut Run, at: &Span, slots: &[LoanSlot], mut value: Vec<Leaf>, out: &mut Vec<Stmt>,
) -> Option<Vec<Leaf>> {
    if slots.len() != value.len() { return None; }
    for (slot, leaf) in slots.iter().zip(&mut value) {
        if slot.path != leaf.path || slot.kind != leaf.kind { return None; }
        let mut tag = leaf.tag(frame, at);
        if !leaf.kind.raw() {
            tag = run.retag(frame, at, leaf.source, tag, leaf.kind.reserve(), false, out);
        }
        leaf.pointer = Leaf::store(frame, at, leaf.kind, tag, out);
    }
    Some(value)
}

fn pre(
    model: &Model, s: &Span, m: Expr, base: Expr, k: Expr, inputs: &[LoanSlot], parents: &[Expr],
) -> Expr {
    if inputs.iter().all(|i| i.kind.raw()) { return mk_bool(s, true); }
    let mut pre = model.call(s, "projection_entry", vec![m.clone(), base, k]);
    for (slot, parent) in inputs.iter().zip(parents) {
        if slot.kind.raw() { continue; }
        let input = model.call(s, "projection_input", vec![m.clone(), parent.clone()]);
        pre = pre.new_x(ExprX::Logical(LogicalOp::And, pre.clone(), input));
    }
    pre
}

fn result(
    model: &Model, s: &Span, m: Expr, base: Expr, k: Expr, kind: Kind, source: Expr, pointer: Expr,
) -> Expr {
    if kind.raw() {
        return mk_eq(s, &pointer, &model.call(s, kind.constructor(), vec![source]));
    }
    let tag = model.call(s, "pointer_tag", vec![pointer.clone()]);
    let correct_kind = mk_eq(s, &pointer, &model.call(s, kind.constructor(), vec![tag.clone()]));
    let origin = model.call(s, "transfer_result", vec![m, base, k, source, tag, mk_bool(s, kind.reserve())]);
    SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, correct_kind, origin))
}

pub(super) fn instrument(
    frame: &mut Frame, f: &Function, body: &Expr, inputs: Vec<LoanSlot>, results: Vec<LoanSlot>,
) -> Option<(Expr, PhysicalCoverage)> {
    instrument_transfer(frame, f, body, inputs, results, None)
}

pub(super) fn instrument_transfer(
    frame: &mut Frame, f: &Function, body: &Expr, inputs: Vec<LoanSlot>, results: Vec<LoanSlot>,
    projection: Option<(&[usize], usize, bool)>,
) -> Option<(Expr, PhysicalCoverage)> {
    let model = frame.model;
    let s = &f.span;
    let promoted = projection.is_some_and(|(_, _, promoted)| promoted);
    let mut header = Vec::new();
    let entry = projection::arbitrary(frame, s, &mut header, "loan_incoming%", "initial_state");
    let base = projection::arbitrary(frame, s, &mut header, "loan_namespace%", "ln");
    let parents: Vec<_> = inputs.iter().map(|_|
        projection::arbitrary(frame, s, &mut header, "loan_parent%", "owner")
    ).collect();
    let domain = frame.temp("loan_admitted%");
    let count = frame.temp("loan_namespace_size%");
    let k = var(s, &count, &crate::ast_util::int_typ());
    let init = model.call(s, "transfer_begin", vec![entry.clone(), base.clone(), k.clone()]);
    let id = frame.temp("loan_transfer%");
    let mut run = Run {
        admitted: var(s, &domain, &bool_typ()), stage: var(s, &id, &init.typ), incoming: entry.clone(), parents: parents.clone(),
        carried: Vec::new(), guards: Vec::new(), sites: 0, delegated: false,
    };
    let mut out = vec![bind(s, id, init, Mode::Spec)];
    let mut locals = Locals::default();
    for (source, (slot, parent)) in inputs.iter().zip(&parents).enumerate() {
        let (PathStep::Input(i), path) = slot.path.split_first()? else { return None };
        let p = f.x.params.get(*i)?;
        let at = &p.span;
        let mut tag = parent.clone();
        if !slot.kind.raw() {
            // Weak and strong protectors have the same read-only behavior.
            // The transfer grammar requires every Box to leave the frame
            // exactly once. It permits no deallocation while protected.
            tag = run.retag(frame, at, source, tag, slot.kind.reserve(), true, &mut out);
        }
        let pointer = Leaf::store(frame, at, slot.kind, tag, &mut out);
        let mut leaf = Leaf { path: path.to_vec(), kind: slot.kind, source, pointer };
        leaf.pack(frame, var(at, &p.x.name, &p.x.typ), &mut out)?;
        locals.slots.entry(p.x.name.clone()).or_default().push(leaf);
    }

    let mut tail = body;
    let mut adjustments = Vec::new();
    while let ExprX::Block(stmts, Some(value)) = &tail.x {
        adjustments.push(shared_return::elided(tail, frame.info)?);
        for st in stmts.iter() {
            if let StmtX::Decl { pattern, init: Some(place), els: None, .. } = &st.x
                && let PatternX::Var(b) = &pattern.x
                && is_function_handle(&b.typ) && b.user_mut != Some(true)
                && matches!(b.by_ref, ByRef::No)
                && match &place.x {
                    PlaceX::Temporary(e) => super::super::returned_dependency::coerced_fn_item(e).is_some(),
                    PlaceX::Local(source) => frame.function_handles.contains(source),
                    _ => false,
                }
            {
                // A noncapturing item contributes no storage. Keep the original
                // conversion so refinement and the value proof still see it.
                frame.function_handles.insert(b.name.clone());
                out.push(st.clone());
                continue;
            }
            match &st.x {
                StmtX::Decl { init: Some(place), pattern, els: None, .. }
                    if let PatternX::Var(b) = &pattern.x
                    && matches!(b.by_ref, ByRef::No) && b.user_mut != Some(true) => {
                    let mut after = Vec::new();
                    let leaves = match &place.x {
                        PlaceX::Temporary(e) => locals.expression(frame, &mut run, e, &mut out, &mut after)?,
                        _ => locals.load(place, true)?,
                    };
                    out.push(st.clone());
                    out.extend(after);
                    let mut saved = materialize(frame, &mut run, &st.span, &b.typ, leaves, &mut out)?;
                    for leaf in &mut saved {
                        leaf.pack(frame, var(&st.span, &b.name, &b.typ), &mut out)?;
                    }
                    if locals.slots.insert(b.name.clone(), saved).is_some() { return None; }
                }
                StmtX::Expr(e) if proof_observation(e) => out.push(st.clone()),
                _ => return None,
            }
        }
        tail = value;
    }
    let s = &tail.span;
    let id = frame.temp("loan_transfer_value%");
    let mut after = Vec::new();
    // Rust can adjust a shared call result to &*temporary at a return.
    // Keep the executable expression intact. For the proof, transfer the
    // callee's tag through delivery and the reborrow before the return slot.
    let call = super::super::returned_dependency::strip_resolve(tail);
    let reborrowed_call = if projection.is_some()
        && let ExprX::ReadPlace(place, kind) = &call.x
        && matches!(frame.info.read_kind_finals.get(&kind.id), Some(ReadKind::ImmutBor))
        && let PlaceX::DerefValue(ValueDeref::Shared, _, base) = &place.x
        && let PlaceX::Temporary(inner) = &base.x
        && matches!(&inner.x, ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, ..), .. })
        && shared_return::elided(inner, frame.info)?.is_empty()
    {
        Some(inner)
    } else { None };
    let mut leaves = locals.expression(frame, &mut run, reborrowed_call.unwrap_or(tail), &mut out, &mut after)?;
    out.push(bind(s, id.clone(), tail.clone(), Mode::Exec));
    out.extend(after);
    let mut result_slots = results.clone();
    for slot in &mut result_slots {
        if slot.path.remove(0) != PathStep::Output { return None; }
    }
    if let Some(source) = reborrowed_call {
        if !matches!(leaves.as_slice(), [leaf] if leaf.kind == Kind::Shared && leaf.path.is_empty()) {
            return None;
        }
        leaves = move_leaves(frame, &mut run, &source.span, &result_slots, leaves, &mut out)?;
        leaves = move_leaves(frame, &mut run, &call.span, &result_slots, leaves, &mut out)?;
    }
    // A cast from const to mut can be represented only on the enclosing
    // block. Use the declared output type for that final coercion.
    if let [leaf] = leaves.as_mut_slice()
        && leaf.path.is_empty() && leaf.kind.raw()
        && let Some((target, kind)) = raw_type(&f.x.outer_ret.x.typ)
    {
        let (actual, _) = raw_type(&tail.typ)?;
        if !crate::ast_util::types_equal(actual, target) { return None; }
        leaf.kind = kind;
    }
    let mut returned = move_leaves(frame, &mut run, s, &result_slots, leaves, &mut out)?;
    // Elided mutable reborrows happen after the operand they adjust.
    for at in shared_return::elided(call, frame.info)?.iter()
        .chain(adjustments.into_iter().rev().flatten())
    {
        if !matches!(returned.as_slice(), [leaf] if leaf.kind == Kind::Mutable && leaf.path.is_empty()) {
            return None;
        }
        returned = move_leaves(frame, &mut run, at, &result_slots, returned, &mut out)?;
    }
    if projection.is_some() && matches!(call.x, ExprX::Call { .. }) {
        // Delivery from the callee and transfer to our return place are
        // different retags. The caller can select either as its watch.
        returned = move_leaves(frame, &mut run, s, &result_slots, returned, &mut out)?;
    }
    let raw = inputs.iter().all(|i| i.kind.raw());
    if !raw { run.finish(frame, s, &mut out); }
    let sites = run.sites;
    let flow = Arc::new(LoanFlow {
        inputs, results, sites, sources: returned.iter().map(|r| r.source).collect(),
    });
    let coverage = if let Some((inputs, parameter, promoted)) = projection {
        let mutable = matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(_));
        let expected = projection::transfer(inputs, parameter, mutable, sites)?;
        if flow.sources != expected.sources { return None; }
        PhysicalCoverage::SharedProjectionInstrumented {
            parameter, inputs: Arc::new(inputs.to_vec()), sites, promoted, mutable,
        }
    } else {
        if !fits(f, &flow) { return None; }
        PhysicalCoverage::PointerFlowInstrumented { flow: flow.clone() }
    };
    header.push(bind(&f.span, count, integer(&f.span, sites), Mode::Spec));
    let mut admissible = pre(model, &f.span, entry.clone(), base.clone(), k.clone(), &flow.inputs, &parents);
    if promoted {
        let world = model.call(s, "promoted_world", vec![entry.clone()]);
        admissible = admissible.new_x(ExprX::Logical(LogicalOp::And, admissible.clone(), world));
    }
    header.push(bind(&f.span, domain, admissible, Mode::Spec));
    let state = run.state(model, s);
    let frame_post = if raw {
        mk_eq(s, &state, &entry)
    } else {
        // Check that the public observation, in the interface's order,
        // is exactly the one accumulated during the execution.
        let mut observed = entry.clone();
        for (p, slot) in parents.iter().zip(&flow.inputs) {
            if !slot.kind.raw() {
                observed = model.call(s, "after_access", vec![observed, p.clone(), mk_bool(s, false)]);
            }
        }
        if promoted {
            let slot = model.call(s, "promoted_slot", vec![entry.clone()]);
            observed = model.call(s, "after_access", vec![observed, slot, mk_bool(s, false)]);
        }
        model.call(s, "projection_frame", vec![observed, state.clone(), base.clone(), k.clone(), mk_bool(s, true)])
    };
    out.push(run.check(frame, s, frame_post, "transferring the pointers must preserve the watch and close all protectors"));
    let mut result_value = var(s, &id, &tail.typ);
    for leaf in &mut returned {
        let payload = leaf.pack(frame, result_value.clone(), &mut out)?;
        if leaf.path.is_empty() { result_value = payload; }
        let source = parents[leaf.source].clone();
        let actual = if model.control && !run.delegated && projection.is_none() {
            projection::arbitrary(frame, s, &mut out, "loan_unconstrained_pointer%", "shared_pointer")
        } else { leaf.pointer.clone() };
        if !leaf.kind.raw() {
            out.push(stmt(model.call(s, "transfer_origin", vec![
                run.stage.clone(), source.clone(), leaf.tag(frame, s), mk_bool(s, leaf.kind.reserve()),
            ])));
        }
        let ok = result(model, s, state.clone(), base.clone(), k.clone(), leaf.kind, source, actual);
        out.push(run.check(frame, s, ok, "a returned pointer must preserve its source, range and ancestry"));
    }
    // transfer_origin establishes the permission of the concrete result.
    // Only then check the author's additional claims against the same exit.
    if let Some(contract) = model.spatial_posts.get(&f.x.name) {
        let [leaf] = returned.as_slice() else { return None };
        if projection.is_none() || !leaf.path.is_empty() { return None; }
        let clauses = contract.instantiate(model, &parents, &leaf.tag(frame, s), &state, |i| {
            f.x.params.get(i).map(|p| var(&p.span, &p.x.name, &p.x.typ))
        }).ok()?;
        for clause in clauses {
            let at = clause.span.clone();
            out.push(run.check(frame, &at, clause, "the returned reference must satisfy its public loan postcondition"));
        }
    }
    header.extend(out);
    Some((mk_block(&body.span, header, Some(result_value)),
        coverage))
}

impl Locals {
    /// A direct call uses only the certified relation from the other
    /// function. Operands in this fragment are side-effect-free place
    /// transfers. Keep the executable call and resolution exactly once,
    /// between the argument obligations and the demonic joint outcome.
    fn expression(
        &mut self, frame: &mut Frame, run: &mut Run, value: &Expr, before: &mut Vec<Stmt>, after: &mut Vec<Stmt>,
    ) -> Option<Vec<Leaf>> {
        let call = super::super::returned_dependency::strip_resolve(value);
        let ExprX::Call {
            target: CallTarget::Fun(CallTargetKind::Static, fun, ..), args,
            post_args, body: None,
        } = &call.x else { return self.value(value, frame.info) };
        // A two-phase argument can resolve its source after argument
        // evaluation. Keep rustc's adjustment and Verus's spec snapshot.
        if let Some(e) = post_args
            && !matches!(&e.x, ExprX::Block(stmts, None) if stmts.iter().all(|st|
                matches!(&st.x, StmtX::Expr(check) if matches!(&check.x,
                    ExprX::AssertAssume { is_assume: true, expr, .. }
                    if matches!(&expr.x, ExprX::UnaryOpr(UnaryOpr::HasResolved(_), _))))))
        { return None; }
        let model = frame.model;
        let s = &call.span;
        let (provider, args) = if let Some(targets) = model.effect_aliases.get(fun) {
            let [provider] = targets.as_slice() else { return None };
            let (callee, args) = args.split_last()?;
            if !super::super::fn_pointer::callee_local(callee)
                .is_some_and(|id| frame.function_handles.contains(id)) { return None; }
            (provider, args)
        } else { (fun, args.as_slice()) };
        let mut promoted = false;
        let projected;
        let flow = if let Some(flow) = model.pointer_flows.get(provider) {
            flow.as_ref()
        } else if let Some(ScalarLoanEffect { parameter, access:
                ScalarLoanAccess::SharedProjection { inputs, sites, promoted: uses_slot, mutable }, .. })
            = model.effects.get(provider)
        {
            promoted = *uses_slot;
            projected = projection::transfer(inputs, *parameter, *mutable, *sites)?;
            &projected
        } else {
            frame.missing_contract = Some((provider.clone(), s.clone()));
            return None;
        };
        let mut sources = Vec::new();
        let mut parents = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            if projection::promoted_unit_slot(arg, frame.info) {
                let slot = flow.inputs.get(parents.len())?;
                if slot.path != [PathStep::Input(i)] || slot.kind != Kind::Shared { return None; }
                let source = run.parents.len();
                let p = model.call(&arg.span, "promoted_slot", vec![run.incoming.clone()]);
                run.parents.push(p.clone());
                let tag = run.retag_from(frame, &arg.span, source, p, false, true, false, before);
                sources.push(source);
                parents.push(tag);
                continue;
            }
            let leaves = self.value(arg, frame.info)?;
            for l in leaves {
                let slot = flow.inputs.get(parents.len())?;
                if slot.kind != l.kind || slot.path.first() != Some(&PathStep::Input(i))
                    || slot.path[1..] != l.path { return None; }
                let mut tag = l.tag(frame, &arg.span);
                if matches!(l.kind, Kind::Shared | Kind::Mutable) {
                    for at in shared_return::elided(arg, frame.info)? {
                        if l.kind != Kind::Mutable || !l.path.is_empty() { return None; }
                        tag = run.retag(frame, at, l.source, tag, true, false, before);
                    }
                    tag = run.retag(frame, &arg.span, l.source, tag, l.kind.reserve(), false, before);
                }
                sources.push(l.source);
                parents.push(tag);
            }
        }
        if flow.inputs.len() != parents.len() { return None; }
        run.delegated = true;
        let start = run.state(model, s);
        let sub = model.call(s, "transfer_next", vec![run.stage.clone()]);
        let count = integer(s, flow.sites);
        let raw = flow.inputs.iter().all(|p| p.kind.raw());
        if !raw {
            let args = vec![run.stage.clone(), count.clone()];
            before.push(run.check(frame, s, model.call(s, "transfer_call_ok", args.clone()),
                "the nested call must have a fresh interval of loan identities"));
            before.push(stmt(model.call(s, "transfer_call", args)));
        }
        for ((slot, p), &i) in flow.inputs.iter().zip(&parents).zip(&sources) {
            if slot.kind.raw() { continue; }
            before.push(stmt(model.call(s, "transfer_origin", vec![
                run.stage.clone(), run.parents[i].clone(), p.clone(), mk_bool(s, slot.kind.reserve()),
            ])));
        }
        let mut allowed = pre(model, s, start.clone(), sub.clone(), count.clone(), &flow.inputs, &parents);
        if promoted {
            before.push(stmt(model.call(s, "transfer_promoted", vec![run.stage.clone()])));
            let world = model.call(s, "promoted_world", vec![start.clone()]);
            allowed = allowed.new_x(ExprX::Logical(LogicalOp::And, allowed.clone(), world));
        }
        before.push(run.check(frame, s, allowed, "the call must admit every input pointer"));
        for ((slot, p), &i) in flow.inputs.iter().zip(&parents).zip(&sources) {
            if slot.kind.raw() { continue; }
            let next = model.call(s, "transfer_observe", vec![
                run.stage.clone(), run.parents[i].clone(), p.clone(), mk_bool(s, slot.kind.reserve()),
            ]);
            run.advance(frame, s, next, p.clone(), after);
        }
        if promoted {
            let slot = model.call(s, "promoted_slot", vec![run.incoming.clone()]);
            let observed = model.call(s, "transfer_observe_promoted", vec![run.stage.clone()]);
            run.advance(frame, s, observed, slot, after);
        }
        let next = if raw { start } else {
            projection::arbitrary(frame, s, after, "loan_transfer_exit%", "initial_state")
        };
        let mut post = if raw { mk_bool(s, true) } else {
            model.call(s, "projection_frame", vec![run.state(model, s), next.clone(), sub.clone(),
                count.clone(), mk_bool(s, true)])
        };
        let mut returned = Vec::new();
        for (slot, &i) in flow.results.iter().zip(&flow.sources) {
            let actual = projection::arbitrary(frame, s, after, "loan_transfer_result%", "shared_pointer");
            let parent = parents.get(i)?.clone();
            if !model.control {
                let ok = result(model, s, next.clone(), sub.clone(), count.clone(), slot.kind,
                    parent, actual.clone());
                post = post.new_x(ExprX::Logical(LogicalOp::And, post.clone(), ok));
            }
            returned.push(Leaf {
                path: slot.path[1..].to_vec(), kind: slot.kind, source: sources[i], pointer: actual,
            });
        }
        after.push(stmt(SpannedTyped::new(s, &unit_typ(), ExprX::AssertAssume {
            is_assume: true, expr: mk_implies(s, &run.admitted, &post), msg: None,
        })));
        if !raw {
            let q = parents.first()?.clone();
            let prev = run.stage.clone();
            let next = model.call(s, "transfer_delegate", vec![prev.clone(), count.clone(), next, q.clone()]);
            run.advance(frame, s, next, q, after);
            run.sites = run.sites.checked_add(flow.sites)?;
            for (leaf, &i) in returned.iter().zip(&flow.sources) {
                if leaf.kind.raw() { continue; }
                let r = leaf.tag(frame, s);
                after.push(stmt(model.call(s, "transfer_receive", vec![
                    prev.clone(), run.stage.clone(), count.clone(), run.parents[leaf.source].clone(),
                    parents[i].clone(), r.clone(), mk_bool(s, leaf.kind.reserve()),
                ])));
                run.carried.push((leaf.source, r, leaf.kind.reserve()));
            }
        }
        Some(returned)
    }
}
