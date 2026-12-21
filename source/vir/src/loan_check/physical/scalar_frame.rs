//! Scalar consumers whose internal tags cannot escape, including consumers
//! of opaque callbacks. The exported frame has no private event count.
use super::*;

pub(super) fn fits(f: &Function, parameter: usize, width: usize, mutable: bool) -> bool {
    if f.x.mode != Mode::Exec || f.x.attrs.is_external_body || f.x.outer_ret.x.mode != Mode::Exec
        || !matches!(f.x.kind, FunctionKind::Static) || !plain_result_value(&f.x.outer_ret.x.typ)
        || parameter >= f.x.params.len() {
        return false;
    }
    f.x.params.iter().enumerate().all(|(i, p)| {
        if p.x.mode != Mode::Exec { return false; }
        if i != parameter {
            return scalar_or_array(&p.x.typ) || is_function_handle(&p.x.typ);
        }
        let ty = match &*p.x.typ {
            TypX::Decorate(TypDecoration::Ref, _, t) if !mutable => t,
            TypX::MutRef(t) if mutable => t,
            _ => return false,
        };
        matches!(&**ty, TypX::Bool | TypX::Int(_)) && size(ty) == Some(width)
    })
}

pub(super) fn candidate(
    f: &Function, parameter: usize, width: usize, mutable: bool,
    statics: &BTreeSet<Arc<LoanStatic>>, promoted: bool,
) -> Option<ScalarLoanAccess> {
    fits(f, parameter, width, mutable).then(|| ScalarLoanAccess::ScalarFrame {
        mutable, statics: Arc::new(statics.iter().cloned().collect()), promoted,
    })
}

pub(super) fn invoke(
    frame: &mut Frame, e: &Expr, fun: &Fun, target: &CallTarget, args: &Exprs, post_args: &Option<Expr>,
    effect: &ScalarLoanEffect, mutable: bool, statics: &[Arc<LoanStatic>], promoted: bool,
) -> Option<Expr> {
    // The outermost activation owns this key supply. An already private
    // frame needs to divide its namespace before nesting another frame.
    if frame.input.is_some() || frame.shared_group.is_some() || frame.value_entry.is_some() {
        return None;
    }
    let s = &e.span;
    let model = frame.model;
    let slot = frame.temp("loan_activation_parent%");
    let ptr = &model.operations["owner"].1;
    let parent = var(s, &slot, ptr);
    let mut out = vec![uninitialized_spec(s, slot.clone(), ptr)];
    let mut operands = Vec::new();
    for (i, arg) in args.iter().enumerate() {
        operands.push(if i != effect.parameter {
            frame.expr(arg)?
        } else if mutable {
            frame.capture_mutable_operand(arg, &slot)?
        } else {
            let id = frame.temp("loan_activation_operand%");
            let (mut setup, evaluated) =
                frame.reference_initializer(&PlaceX::spec_temporary(arg.clone()), &id)?;
            let PlaceX::Temporary(value) = &evaluated.x else { return None };
            setup.push(assign_local(&arg.span, slot.clone(), frame.tag(&arg.span, &id)?));
            mk_block(&arg.span, setup, Some(value.clone()))
        });
    }
    let mut before = post_args.iter().cloned().map(stmt).collect::<Vec<_>>();
    frame.check_readable_input(s, fun, &parent, &mut before);
    let name = frame.reserve_name(s, &mut out, &mut before);
    let key = model.call(s, "frame_key", vec![name, mk_bool(s, frame.loop_frame.is_some())]);
    let op = if mutable { "mutable_frame_entry" } else { "shared_frame_entry" };
    let mut pre = model.call(s, op, vec![
        frame.state(s), parent.clone(), key.clone(), integer(s, effect.width),
    ]);
    if promoted {
        let world = model.call(s, "promoted_world", vec![frame.state(s)]);
        pre = pre.new_x(ExprX::Logical(LogicalOp::And, pre.clone(), world));
    }
    for global in statics {
        let world = model.call(s, "static_world", vec![
            frame.state(s), model.static_name(s, global), integer(s, global.width),
        ]);
        pre = pre.new_x(ExprX::Logical(LogicalOp::And, pre.clone(), world));
    }
    before.push(frame.check(s, pre,
        "loan check: the call needs a live argument and a fresh activation for its internal loans".into()));
    let result_id = frame.temp("loan_activation_result%");
    let result = var(s, &result_id, &e.typ);
    out.push(bind(s, result_id, e.new_x(ExprX::Call {
        target: target.clone(), args: Arc::new(operands),
        post_args: Some(mk_block(s, before, None)), body: None,
    }), Mode::Exec));
    // This state is universally chosen among all outcomes *proved* by
    // the consumer. The same watch and admitted parent are in the relation.
    let after_id = frame.temp("loan_activation_exit%");
    let ty = &model.operations["initial_state"].1;
    out.push(uninitialized_spec(s, after_id.clone(), ty));
    let after = var(s, &after_id, ty);
    let relation = model.call(s, "scalar_frame_post", vec![
        frame.state(s), after.clone(), key, parent, mk_bool(s, mutable),
    ]);
    out.push(stmt(SpannedTyped::new(s, &unit_typ(), ExprX::AssertAssume {
        is_assume: true, expr: frame.when_admitted(s, relation), msg: None,
    })));
    out.push(assign_local(s, frame.monitor.clone(), after));
    Some(mk_block(s, out, Some(result)))
}

/// One immutable copy or reborrow of an incoming reference. A projection,
/// side effect, slot load or uninitialized local uses the general path.
pub(super) fn single_reborrow(frame: &Frame, arg: &Expr) -> Option<Expr> {
    let ExprX::ReadPlace(place, kind) = &arg.x else { return None };
    let id = match (&place.x, frame.info.read_kind_finals.get(&kind.id)?) {
        (PlaceX::Local(id), ReadKind::Copy) => id,
        (PlaceX::DerefMut(base) | PlaceX::DerefValue(ValueDeref::Shared, _, base), ReadKind::ImmutBor)
            if let PlaceX::Local(id) = &base.x => id,
        _ => return None,
    };
    if id != &frame.input.as_ref()?.param { return None; }
    frame.tag(&arg.span, id)
}

/// Instantiate the checked composition of operand evaluation, invocation
/// and delivery. The same operand, provider witness and watch determine
/// both projections of the result. Mode C uses the individual operations
/// so it can remove just the transfer guarantee before delivery.
pub(super) fn callback_operand(
    frame: &mut Frame, e: &Expr, target: &CallTarget, arg: &Expr, width: usize,
    key: Expr, parent: Expr, delivered_slot: Option<&VarIdent>,
) -> Option<Expr> {
    let s = &e.span;
    let model = frame.model;
    let site = frame.next_site;
    frame.next_site += 6;
    frame.reserved_sites += 6;
    let mut operands = vec![frame.state(s), parent, integer(s, width), key, integer(s, site)];
    let mut out = vec![frame.check(
        s, model.call(s, "callback_operand_entry", operands.clone()),
        "loan check: the call must establish the callback interface of the pointer type".into(),
    )];
    let id = frame.temp("loan_call_result%");
    let result = var(s, &id, &e.typ);
    out.push(bind(s, id, e.new_x(ExprX::Call {
        target: target.clone(), args: Arc::new(vec![arg.clone()]), post_args: None, body: None,
    }), Mode::Exec));
    for (label, ty) in [("loan_callback_returned%", bool_typ()),
                        ("loan_callback_root%", model.operations["ln"].1.clone())] {
        let id = frame.temp(label);
        out.push(uninitialized_spec(s, id.clone(), &ty));
        operands.push(var(s, &id, &ty));
    }
    let choice = model.call(s, "callback_operand_choice", operands.clone());
    out.push(stmt(SpannedTyped::new(s, &unit_typ(), ExprX::AssertAssume {
        is_assume: true, expr: frame.when_admitted(s, choice), msg: None,
    })));
    if let Some(slot) = delivered_slot {
        let tag = model.call(s, "callback_operand_tag", operands.clone());
        out.push(assign_local(s, slot.clone(), tag));
    }
    let after = model.call(s, "check_callback_operand", operands);
    out.push(assign_local(s, frame.monitor.clone(), after));
    Some(mk_block(s, out, Some(result)))
}
