//! Read-only bodies forwarding shared or reserved mutable references. A provider checks its
//! concrete body once. The client consumes one joint outcome, independent
//! of the internal number of reborrows, without replaying the body.
use super::*;

/// A projection may also have shared arguments. A unique mutable input
/// must be the result's lender. Preserve the reservation through return.
/// Every one of those arguments still needs a protector. Their widths are
/// universally quantified by using the full incoming pointer ranges.
pub(in crate::loan_check) fn projection_signature(f: &Function) -> Option<Vec<usize>> {
    if f.x.mode != Mode::Exec || f.x.attrs.is_external_body
        || !matches!(f.x.kind, FunctionKind::Static) || f.x.outer_ret.x.mode != Mode::Exec
        || !matches!(&*f.x.outer_ret.x.typ, TypX::Decorate(TypDecoration::Ref, ..) | TypX::MutRef(_)) {
        return None;
    }
    let mut inputs = Vec::new();
    for (i, p) in f.x.params.iter().enumerate() {
        if p.x.mode != Mode::Exec { return None; }
        match &*p.x.typ {
            TypX::Bool | TypX::Int(_) => {}
            _ if is_function_handle(&p.x.typ) => {}
            TypX::Decorate(TypDecoration::Ref, ..) => inputs.push(i),
            TypX::MutRef(_) if f.x.attrs.loan_signature.as_ref()?.retained.as_ref()?.parameter == i
                && matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(_)) => inputs.push(i),
            _ => return None,
        }
    }
    let forwarded = f.x.attrs.loan_signature.as_ref().and_then(|sig| sig.retained.as_ref())
        .is_some_and(|dep| dep.through_pointer.is_some());
    (inputs.len() >= 2 || (forwarded && !inputs.is_empty())).then_some(inputs)
}

/// This is the *provider*'s own well-formedness premise. It justifies
/// returning the selected input at this duration, never which input is
/// selected. Prove the latter from the actual return expression below.
pub(super) fn valid_origin(f: &Function, index: usize) -> bool {
    let Some(sig) = f.x.attrs.loan_signature.as_ref() else { return false };
    let (Some(LoanType::Reference(from, a, _)), LoanType::Reference(to, b, _)) =
        (sig.inputs.get(index), &sig.output) else { return false };
    a == b && !matches!(from, LoanLifetime::Unrepresented) && !matches!(to, LoanLifetime::Unrepresented)
        && (from == to || matches!(from, LoanLifetime::Static)
            // This is a conditional interface. The caller inherits the
            // dependency even across an imported forwarding function.
            || sig.retained.as_ref().is_some_and(|d| d.through_pointer.is_some())
            || sig.implied_outlives.iter().flatten().any(|(long, short)|
                matches!(long, LoanType::Lifetime(r) if r == from) && short == to)
            || sig.declared_outlives.iter().any(|(_, long, short)|
                matches!(long, LoanType::Lifetime(r) if r == from) && short == to))
        && f.x.params.get(index).is_some_and(|p|
            crate::ast_util::types_equal(&p.x.typ, &f.x.outer_ret.x.typ))
        && sig.retained.as_ref().is_some_and(|d|
            !d.trusted && d.parameter == index && d.fields.is_empty())
}

/// Recognize a pure, immutable promoted slot containing the reference to
/// unit. Its *slot* has pointer width even though its referent has no bytes.
/// No loads of the slot, pointers into it, or arbitrary initializers are
/// handled by this rule. Nonconstant operands use ordinary place lowering.
pub(super) fn promoted_unit_slot(e: &Expr, info: &ResolutionInfo) -> bool {
    let mut value = e;
    for _ in 0..2 {
        let ExprX::ReadPlace(p, k) = &value.x else { return false };
        if !matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)) { return false; }
        let PlaceX::Temporary(inner) = &p.x else { return false };
        value = inner;
    }
    matches!(&value.x, ExprX::Ctor(Dt::Tuple(0), _, fields, None) if fields.is_empty())
}


pub(super) fn arbitrary(frame: &mut Frame, s: &Span, out: &mut Vec<Stmt>, label: &str, op: &str) -> Expr {
    let id = frame.temp(label);
    let ty = &frame.model.operations[op].1;
    out.push(bind(s, id.clone(), SpannedTyped::new(s, ty, ExprX::Nondeterministic), Mode::Spec));
    var(s, &id, ty)
}

struct Interface<'a> {
    entry: Expr,
    base: Expr,
    sites: usize,
    parents: &'a [Expr],
    selected: usize,
    promoted: bool,
}

impl Interface<'_> {
    fn pre(&self, model: &Model, s: &Span) -> Expr {
        let mut ok = model.call(s, "projection_entry", vec![
            self.entry.clone(), self.base.clone(), integer(s, self.sites),
        ]);
        for p in self.parents {
            let input = model.call(s, "projection_input", vec![self.entry.clone(), p.clone()]);
            ok = SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, ok, input));
        }
        if self.promoted {
            let valid = model.call(s, "promoted_world", vec![self.entry.clone()]);
            ok = SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, ok, valid));
        }
        ok
    }

}

/// Turn the proved projection summary into a transfer for the common
/// by-value proof. Width None means the full symbolic range of the parent.
/// The checked argument index selects the required return postcondition.
/// The implementation still has to prove that postcondition at the return.
pub(super) fn transfer(
    inputs: &[usize], parameter: usize, mutable: bool, sites: usize,
) -> Option<LoanFlow> {
    let kind = |i| if mutable && parameter == i { LoanPointerKind::Mutable }
        else { LoanPointerKind::Shared };
    Some(LoanFlow {
        sites,
        sources: vec![inputs.iter().position(|&i| i == parameter)?],
        inputs: inputs.iter().map(|&i| LoanSlot {
            path: vec![LoanProjection::Input(i)], kind: kind(i), width: None,
        }).collect(),
        results: vec![LoanSlot {
            path: vec![LoanProjection::Output], kind: kind(parameter), width: None,
        }],
    })
}

pub(super) fn instrument(
    frame: &mut Frame, f: &Function, body: &Expr, inputs: &[usize],
    parameter: usize, promoted: bool,
) -> Option<(Expr, PhysicalCoverage)> {
    let mutable = matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(_));
    let expected = transfer(inputs, parameter, mutable, 0)?;
    flow::instrument_transfer(frame, f, body, expected.inputs, expected.results,
        Some((inputs, parameter, promoted)))
}

/// Evaluate each operand once, then use the exact same relation that was
/// asserted at the provider. The choice of state and tag is demonic.
pub(super) fn invoke(
    frame: &mut Frame, e: &Expr, target: &CallTarget, args: &Exprs, post_args: &Option<Expr>,
    inputs: &[usize], parameter: usize, sites: usize, promoted: bool,
    delivered_slot: Option<&VarIdent>,
) -> Option<Expr> {
    if frame.nested_names.is_some() { return None; }
    let mutable = matches!(&*e.typ, TypX::MutRef(_));
    let s = &e.span;
    let model = frame.model;
    let mut out = Vec::new();
    let mut saved = Vec::new();
    let mut parents = Vec::new();
    for (i, arg) in args.iter().enumerate() {
        let at = &arg.span;
        let id = frame.temp("loan_call_value%");
        if mutable && i == parameter {
            let TypX::MutRef(t) = &*arg.typ else { return None };
            if !model.plain_value(t) || !borrowable_range(t, &model.unpadded) {
                return None;
            }
            // Keep the reservation at this operand. Later operands must
            // remain inside the call too, after this reservation.
            if i + 1 != args.len() { return None; }
            let ty = &model.operations["owner"].1;
            out.push(uninitialized_spec(at, id.clone(), ty));
            saved.push(frame.capture_mutable_operand(arg, &id)?);
            parents.push(var(at, &id, ty));
            continue;
        }
        let value = if inputs.contains(&i) {
            if promoted_unit_slot(arg, frame.info) {
                let slot = model.call(at, "promoted_slot", vec![frame.state(at)]);
                frame.retag(at, slot, &id, false, &mut out);
            } else {
                let ty = match &arg.x {
                    ExprX::ReadPlace(p, _) if let PlaceX::DerefValue(ValueDeref::Shared, _, base) = &p.x => &base.typ,
                    _ => &arg.typ,
                };
                let TypX::Decorate(TypDecoration::Ref, _, t) = &**ty else { return None };
                if !model.plain_value(t) || !borrowable_range(t, &model.unpadded) {
                    return None;
                }
                out.extend(frame.reference(&PlaceX::spec_temporary(arg.clone()), &id)?);
            }
            parents.push(frame.tag(at, &id)?);
            arg.clone()
        } else {
            frame.expr(arg)?
        };
        saved.push(var(at, &id, &value.typ));
        out.push(bind(at, id, value, Mode::Exec));
    }
    if inputs.len() != parents.len() { return None; }
    let mut before = post_args.iter().cloned().map(stmt).collect::<Vec<_>>();
    let base = frame.reserve_name(s, &mut out, &mut before);
    frame.next_site = frame.next_site.checked_add(sites.checked_sub(1)?)?;
    let interface = Interface {
        entry: frame.state(s), base, sites, parents: &parents,
        selected: inputs.iter().position(|i| *i == parameter)?, promoted,
    };
    before.push(frame.check(s, interface.pre(model, s),
        "loan check: the call must establish the protected arguments and return".into()));
    let post_args = if mutable || post_args.is_some() {
        Some(mk_block(s, before, None))
    } else {
        out.extend(before);
        None
    };
    let id = frame.temp("loan_call_result%");
    let result = var(s, &id, &e.typ);
    out.push(bind(s, id, e.new_x(ExprX::Call {
        target: target.clone(), args: Arc::new(saved.clone()), post_args, body: None,
    }), Mode::Exec));
    let next = arbitrary(frame, s, &mut out, "loan_return_state%", "initial_state");
    let tag = arbitrary(frame, s, &mut out, "loan_transferred_tag%", "owner");
    let clause = {
        // The vstd proof returns exactly after_access. Keep each read in a
        // separate SSA name to avoid a deeply nested monitor expression.
        let mut observed = interface.entry.clone();
        let extra = promoted.then(|| model.call(s, "promoted_slot", vec![interface.entry.clone()]));
        for p in parents.iter().cloned().chain(extra) {
            let result = model.call(s, "checked_frozen_read", vec![observed, p]);
            let name = frame.temp("loan_projection_read%");
            observed = var(s, &name, &result.typ);
            out.push(bind(s, name, result, Mode::Spec));
        }
        let frame_post = model.call(s, "projection_frame", vec![
            observed, next.clone(), interface.base.clone(), integer(s, sites), mk_bool(s, true),
        ]);
        let returned = model.call(s, "transfer_result", vec![
            next.clone(), interface.base.clone(), integer(s, sites),
            parents[interface.selected].clone(), tag.clone(), mk_bool(s, mutable),
        ]);
        SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, frame_post, returned))
    };
    out.push(stmt(SpannedTyped::new(s, &unit_typ(), ExprX::AssertAssume {
        is_assume: true, expr: frame.when_admitted(s, clause), msg: None,
    })));
    out.push(assign_local(s, frame.monitor.clone(), next));
    let fun = super::super::retained::resolved_callee(target)?;
    frame.assume_spatial_return(s, &mut out, fun, &parents, &tag, |i| saved.get(i).cloned())?;
    let transferred = if model.control {
        arbitrary(frame, s, &mut out, "loan_unconstrained_tag%", "owner")
    } else { tag };
    let delivered = frame.temp("loan_delivered_ref%");
    frame.retag(s, transferred, &delivered, mutable, &mut out);
    if let Some(slot) = delivered_slot {
        out.push(assign_local(s, slot.clone(), frame.tag(s, &delivered)?));
    }
    Some(mk_block(s, out, Some(result)))
}

