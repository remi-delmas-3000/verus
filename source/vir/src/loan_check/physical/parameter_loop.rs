//! Loop induction inside a private activation with previously created reborrows.
use super::*;

/// Retain a more precise constant projection if the loop has a single store.
/// For a varying index, any store hits only within the stable argument range.
fn projection(model: &Model, tag: &Expr, param: &VarIdent) -> Option<bool> {
    match &tag.x {
        ExprX::Var(id) if id == param => Some(true),
        ExprX::Call { target: CallTarget::Fun(_, op, ..), args, .. }
            if args.len() == 3 && (op == &model.operations["element"].0 || op == &model.operations["project"].0) => {
            Some(projection(model, &args[0], param)?
                 && args[1..].iter().all(|v| matches!(v.x, ExprX::Const(Constant::Int(_)))))
        }
        _ => None,
    }
}

pub(super) fn guard(frame: &Frame, e: &Expr) -> Option<Expr> {
    match &e.x {
        ExprX::Binary(op @ (BinaryOp::Inequality(_) | BinaryOp::Eq(_)), a, b) =>
            Some(e.new_x(ExprX::Binary(*op, frame.index_value(a)?, frame.index_value(b)?))),
        ExprX::Const(Constant::Bool(_)) => Some(e.clone()),
        // Resolution inference can leave proof-only statements on the two
        // branches of a while condition. Observe only its scalar comparison.
        ExprX::If(test, yes, Some(no)) => {
            let value = |branch: &Expr, v: bool| matches!(&branch.x,
                ExprX::Block(stmts, Some(result)) if stmts.iter().all(|s|
                    matches!(&s.x, StmtX::Expr(e) if proof_observation(e)))
                    && matches!(result.x, ExprX::Const(Constant::Bool(b)) if b == v));
            (value(yes, true) && value(no, false)).then(|| guard(frame, test))?
        }
        _ => None,
    }
}

pub(super) fn invariants(frame: &mut Frame, s: &Span, cond: &Option<Expr>, body: &Expr,
    original_guard: &Option<Expr>, prefix: &mut Vec<Stmt>) -> Option<Vec<Expr>>
{
    let input = frame.input.as_ref()?;
    let admitted = input.admitted.clone();
    let domain = input.domain.clone();
    let param = tag_name(&input.param);
    let arg = frame.tag(s, &input.param)?;
    let argument_tag = frame.model.call(s, "child",
        vec![input.entry.clone(), input.parent.clone(), input.name.clone()]);
    let tag_identity = mk_eq(s, &arg, &argument_tag);
    let mut writes = Vec::new();
    for e in cond.iter().chain(std::iter::once(body)) {
        crate::ast_visitor::expr_visitor_check(e, &mut |_, expr| {
            if let ExprX::Assign { place, rhs, .. } = &expr.x
                && let PlaceX::Local(id) = &place.x {
                if id == &param { return Err(()); }
                if id == &frame.monitor {
                    let ExprX::Call { target: CallTarget::Fun(_, op, ..), args, .. } = &rhs.x else { return Err(()) };
                    if op != &frame.model.operations["after_access"].0
                        || !matches!(args[2].x, ExprX::Const(Constant::Bool(true))) { return Err(()); }
                    let stable = projection(frame.model, &args[1], &param).ok_or(())?;
                    writes.push(if stable { args[1].clone() } else { arg.clone() });
                }
            }
            Ok(())
        }).ok()?;
    }
    let id = frame.temp("loan_loop_entry%");
    let current = frame.state(s);
    let start = var(s, &id, &current.typ);
    prefix.push(bind(s, id, current.clone(), Mode::Spec));
    let unchanged = mk_eq(s, &current, &start);
    let mut invs = vec![mk_implies(s, &admitted, &domain), mk_implies(s, &admitted, &tag_identity)];
    if writes.is_empty() {
        invs.push(mk_implies(s, &admitted, &unchanged));
    } else {
        let covered = if writes.len() == 1 { writes.pop()? } else { arg };
        let active = original_guard.as_ref().and_then(|test| guard(frame, test)).map(|test| {
            let id = frame.temp("loan_can_enter_loop%");
            let initial = var(s, &id, &bool_typ());
            prefix.push(bind(s, id, test.clone(), Mode::Spec));
            let not = |x: Expr| x.new_x(ExprX::Unary(UnaryOp::Not, x.clone()));
            let stayed = SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, not(test), unchanged));
            invs.push(mk_implies(s, &admitted, &mk_implies(s, &not(initial.clone()), &stayed)));
            initial
        });
        let writable = frame.model.call(s, "access_ok", vec![start.clone(), covered.clone(), mk_bool(s, true)]);
        let writable = active.map_or(writable.clone(), |active| mk_implies(s, &active, &writable));
        let relation = frame.model.call(s, "loop_writes_from", vec![start, current, covered]);
        invs.push(mk_implies(s, &admitted, &writable));
        invs.push(mk_implies(s, &admitted, &relation));
    }
    Some(invs)
}
