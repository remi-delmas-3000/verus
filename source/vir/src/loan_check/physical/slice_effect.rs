//! Ordered indexed accesses on a mutable slice. Index operands refer to the
//! original scalar arguments, so the same relation can be exported to a caller.
use super::*;

pub(super) fn element_width(ty: &Typ) -> Option<usize> {
    let TypX::MutRef(target) = &**ty else { return None };
    let TypX::Primitive(Primitive::Slice, elems) = &**target else { return None };
    let [element] = elems.as_slice() else { return None };
    size(element)
}

pub(super) fn fits(f: &Function, effect: &ScalarLoanEffect, actions: &[LoanSliceAccess]) -> bool {
    f.x.params.get(effect.parameter).and_then(|p| element_width(&p.x.typ)) == Some(effect.width)
        && actions.iter().all(|a| match a.index {
            LoanSliceIndex::Constant(_) => true,
            LoanSliceIndex::Parameter(i) => f.x.params.get(i).is_some_and(|p| {
                p.x.mode == Mode::Exec && matches!(&*p.x.typ, TypX::Int(IntRange::USize))
            }),
        })
}

pub(super) fn infer(
    f: &Function,
    body: &Expr,
    p: &Param,
    info: &ResolutionInfo,
    model: &Model,
) -> Option<Arc<Vec<LoanSliceAccess>>> {
    let mut actions = Vec::new();
    record_effect::walk_accesses(body, info, model, &mut |place, write| {
        if let PlaceX::Local(id) = &place.x {
            if !scalar_or_array(&place.typ) || (write && f.x.params.iter().any(|p| &p.x.name == id))
            {
                return None;
            }
            return Some(());
        }
        let PlaceX::Index(base, idx, ArrayKind::Slice, BoundsCheck::Error) = &place.x else {
            return None;
        };
        let PlaceX::DerefMut(slot) = &base.x else { return None };
        if !matches!(&slot.x, PlaceX::Local(id) if id == &p.x.name) {
            return None;
        }
        let index = match &idx.x {
            ExprX::Const(Constant::Int(k)) => {
                LoanSliceIndex::Constant(usize::try_from(k.clone()).ok()?)
            }
            ExprX::ReadPlace(place, k)
                if matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::Copy)) =>
            {
                let PlaceX::Local(id) = &place.x else { return None };
                let k = f.x.params.iter().position(|p| {
                    &p.x.name == id && matches!(&*p.x.typ, TypX::Int(IntRange::USize))
                })?;
                LoanSliceIndex::Parameter(k)
            }
            _ => return None,
        };
        actions.push(LoanSliceAccess { index, write });
        Some(())
    })?;
    Some(Arc::new(actions))
}

fn length(s: &Span, slice: Expr) -> Expr {
    SpannedTyped::new(
        s,
        &crate::ast_util::int_typ(),
        ExprX::Unary(UnaryOp::Length(ArrayKind::Slice), slice),
    )
}

pub(super) fn current_length(s: &Span, arg: &Expr) -> Expr {
    let TypX::MutRef(slice) = &*arg.typ else { unreachable!() };
    length(s, SpannedTyped::new(s, slice, ExprX::Unary(UnaryOp::MutRefCurrent, arg.clone())))
}

fn relation(
    model: &Model,
    s: &Span,
    entry: Expr,
    parent: Expr,
    name: Expr,
    count: Expr,
    width: usize,
    actions: &[LoanSliceAccess],
    index_arg: impl Fn(usize) -> Expr,
) -> (Expr, Expr) {
    let width = integer(s, width);
    let mut trace = model.call(s, "record_enter", vec![entry, parent, name.clone()]);
    for action in actions {
        let index = match action.index {
            LoanSliceIndex::Constant(k) => integer(s, k),
            LoanSliceIndex::Parameter(k) => index_arg(k),
        };
        trace = model.call(
            s,
            "slice_step",
            vec![trace, index, count.clone(), width.clone(), mk_bool(s, action.write)],
        );
    }
    let domain = model.call(s, "mut_slice_entry", vec![trace.clone(), name.clone(), count, width]);
    (domain, model.call(s, "record_exit", vec![trace, name]))
}

pub(super) fn for_parameter(
    model: &Model,
    s: &Span,
    m: Expr,
    p: Expr,
    n: Expr,
    inputs: &[Expr],
    effect: &ScalarLoanEffect,
    actions: &[LoanSliceAccess],
) -> (Expr, Expr) {
    relation(
        model,
        s,
        m,
        p,
        n,
        current_length(s, &inputs[effect.parameter]),
        effect.width,
        actions,
        |k| inputs[k].clone(),
    )
}

/// Execute each ordinary argument once, preserving source evaluation order. A
/// ghost binding records each index used by the certified effect when the
/// argument is evaluated. The call still receives the original array coercion.
pub(super) fn call(
    frame: &mut Frame,
    e: &Expr,
    target: &CallTarget,
    args: &Exprs,
    post_args: &Option<Expr>,
    effect: &ScalarLoanEffect,
    actions: &[LoanSliceAccess],
) -> Option<Expr> {
    let s = &e.span;
    let mut out = Vec::new();
    let ptr_ty = &frame.model.operations["owner"].1;
    let tag_slot = frame.temp("loan_slice_parent%");
    let count_slot = frame.temp("loan_slice_count%");
    let int_ty = crate::ast_util::int_typ();
    out.push(uninitialized_spec(s, tag_slot.clone(), ptr_ty));
    out.push(uninitialized_spec(s, count_slot.clone(), &int_ty));
    let mut values = Vec::new();
    let mut indices = HashMap::new();
    for (i, arg) in args.iter().enumerate() {
        if i != effect.parameter {
            let value = frame.expr(arg)?;
            if actions.iter().any(|a| matches!(a.index,LoanSliceIndex::Parameter(j) if j == i)) {
                let (expr, index) = frame.capture_scalar(
                    &arg.span,
                    value,
                    &mut out,
                    "loan_slice_index%",
                    "loan_slice_value%",
                );
                indices.insert(i, index);
                values.push(expr);
            } else {
                values.push(value);
            }
            continue;
        }
        let (inner, coercion) = match &arg.x {
            ExprX::Call {
                target: target @ CallTarget::Fun(CallTargetKind::Static, _, _, _, attrs),
                args,
                post_args: None,
                body: None,
            } if attrs.array_to_slice_coercion && matches!(&*arg.typ, TypX::MutRef(_)) => {
                let [operand] = args.as_slice() else { return None };
                (operand, Some(target))
            }
            _ => (arg, None),
        };
        let (place, two_phase) = match &inner.x {
            ExprX::BorrowMut(p) => (p, false),
            ExprX::TwoPhaseBorrowMut(p) => (p, true),
            _ => return None,
        };
        let count = match (&*place.typ, coercion.is_some()) {
            (TypX::Primitive(Primitive::Array, ts), true) => {
                let [elem, n] = ts.as_slice() else { return None };
                let TypX::ConstInt(n) = &**n else { return None };
                if size(elem) != Some(effect.width) {
                    return None;
                }
                integer(&inner.span, usize::try_from(n.clone()).ok()?)
            }
            (TypX::Primitive(Primitive::Slice, _), false) => {
                length(&inner.span, crate::ast_util::place_to_spec_expr(place))
            }
            _ => return None,
        };
        let tag = frame.temp("loan_slice_operand%");
        let borrow = inner.new_x(ExprX::BorrowMut(place.clone()));
        let mut checks = frame.reference(&PlaceX::spec_temporary(borrow), &tag)?;
        let source_tag = frame.tag(&inner.span, &tag)?;
        let parent = if coercion.is_some() {
            let slice_tag = frame.temp("loan_unsized_slice%");
            frame.retag(&arg.span, source_tag, &slice_tag, true, &mut checks);
            frame.tag(&arg.span, &slice_tag)?
        } else {
            source_tag
        };
        checks.push(assign_local(&inner.span, tag_slot.clone(), parent));
        checks.push(assign_local(&inner.span, count_slot.clone(), count));
        let projected =
            place.new_x(PlaceX::WithExpr(mk_block(&inner.span, checks, None), place.clone()));
        let value = inner.new_x(if two_phase {
            ExprX::TwoPhaseBorrowMut(projected)
        } else {
            ExprX::BorrowMut(projected)
        });
        values.push(if let Some(target) = coercion {
            arg.new_x(ExprX::Call {
                target: target.clone(),
                args: Arc::new(vec![value]),
                post_args: None,
                body: None,
            })
        } else {
            value
        });
    }
    let mut before = post_args.iter().cloned().map(stmt).collect::<Vec<_>>();
    let name = frame.reserve_name(s, &mut out, &mut before);
    let (domain, post) = relation(
        frame.model,
        s,
        frame.state(s),
        var(s, &tag_slot, ptr_ty),
        name,
        var(s, &count_slot, &int_ty),
        effect.width,
        actions,
        |k| indices[&k].clone(),
    );
    before.push(frame.check(
        s,
        domain,
        "loan check: the call must establish the indexed accesses to the mutable slice".into(),
    ));
    let result = frame.temp("loan_slice_result%");
    let read = var(s, &result, &e.typ);
    let call = e.new_x(ExprX::Call {
        target: target.clone(),
        args: Arc::new(values),
        post_args: Some(mk_block(s, before, None)),
        body: None,
    });
    out.push(bind(s, result, call, Mode::Exec));
    out.push(assign_local(s, frame.monitor.clone(), post));
    Some(mk_block(s, out, Some(read)))
}
