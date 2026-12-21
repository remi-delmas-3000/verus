//! An independently checked return-place trace for functions that select a
//! mutable scalar reference from their protected inputs.
use super::*;

pub(super) fn depth(path: &LoanParameterReturn) -> usize {
    match path {
        LoanParameterReturn::Parameter { reborrows, .. } => *reborrows,
        LoanParameterReturn::If { yes, no, .. } => depth(yes).max(depth(no)),
    }
}

pub(super) fn uses_guard(path: &LoanParameterReturn, index: usize) -> bool {
    match path {
        LoanParameterReturn::Parameter { .. } => false,
        LoanParameterReturn::If { parameter, yes, no } =>
            *parameter == index || uses_guard(yes, index) || uses_guard(no, index),
    }
}

fn valid_lender(f: &Function, i: usize) -> bool {
    let Some(sig) = &f.x.attrs.loan_signature else { return false };
    let (Some(LoanType::Reference(from, true, _)), LoanType::Reference(to, true, _)) =
        (sig.inputs.get(i), &sig.output) else { return false };
    from == to && !matches!(from, LoanLifetime::Unrepresented)
        && crate::ast_util::types_equal(&f.x.params[i].x.typ, &f.x.outer_ret.x.typ)
}

pub(super) fn fits(f: &Function, inputs: &[(usize, usize)], path: &LoanParameterReturn) -> bool {
    match path {
        LoanParameterReturn::Parameter { input, reborrows } => *reborrows > 0
            && inputs.get(*input).is_some_and(|(i, _)| valid_lender(f, *i)),
        LoanParameterReturn::If { parameter, yes, no } => f.x.params.get(*parameter)
            .is_some_and(|p| matches!(&*p.x.typ, TypX::Bool))
            && fits(f, inputs, yes) && fits(f, inputs, no),
    }
}

pub(super) fn contract(model: &Model, s: &Span, path: &LoanParameterReturn, entered: &Expr,
                       tags: &[Expr], names: &[Expr], guards: &HashMap<usize, Expr>) -> Expr {
    match path {
        LoanParameterReturn::Parameter { input, reborrows } => {
            let mut r = model.call(s, "group_return_start", vec![entered.clone(), tags[*input].clone()]);
            for name in &names[..*reborrows] {
                r = model.call(s, "group_return_reborrow", vec![r, name.clone()]);
            }
            r
        }
        LoanParameterReturn::If { parameter, yes, no } => {
            let yes = contract(model, s, yes, entered, tags, names, guards);
            let no = contract(model, s, no, entered, tags, names, guards);
            SpannedTyped::new(s, &yes.typ, ExprX::If(guards[parameter].clone(), yes.clone(), Some(no)))
        }
    }
}

pub(super) enum Body {
    Block(Expr, Box<Body>),
    Prefix(Expr, Box<Body>),
    If(Expr, Box<Body>, Box<Body>),
    Return { value: Expr, binding: VarIdent, steps: Vec<Span> },
}

fn resolution(e: &Expr) -> bool {
    matches!(&e.x, ExprX::AssertAssume { is_assume: true, expr, .. }
        if matches!(&expr.x, ExprX::UnaryOpr(UnaryOpr::HasResolved(_), operand)
            if matches!(&operand.x, ExprX::ReadPlace(p, _) if matches!(p.x, PlaceX::Local(_)))))
}

/// A scalar prefix can access any protected argument before returning a
/// reference. Infer exactly those accesses. The executable prefix is also
/// instrumented independently and must prove the resulting trace on exit.
pub(super) fn plan_with_accesses(
    f: &Function, body: &Expr, info: &ResolutionInfo, inputs: &[(usize, usize)], model: &Model,
) -> Option<(Body, LoanParameterReturn, Vec<LoanParameterAccess>)> {
    if let Some((plan, path)) = plan(f, body, info, inputs, &[]) {
        return Some((plan, path, vec![]));
    }
    let ExprX::Block(stmts, Some(tail)) = &body.x else { return None };
    let suffix = if body.span.id == tail.span.id { &[][..] } else { shared_return::elided(body, info)? };
    let (tail, path) = plan(f, tail, info, inputs, suffix)?;
    let prefix = mk_block(&body.span, stmts.as_ref().clone(), None);
    // The trace uses entry values for branches. An early return or a
    // reassignment of a return guard would need a different return trace.
    let mut supported = true;
    expr_visitor_walk(&prefix, &mut |e| {
        match &e.x {
            ExprX::Return(_) => supported = false,
            ExprX::Assign { place, .. } if let PlaceX::Local(v) = &place.x
                && f.x.params.iter().enumerate().any(|(i, p)| &p.x.name == v && uses_guard(&path, i))
                => supported = false,
            _ => {}
        }
        VisitorControlFlow::Recurse
    });
    if !supported { return None; }
    let actions = shared_group::actions(f, &prefix, info, model, inputs)?;
    Some((Body::Prefix(prefix, Box::new(tail)), path, actions))
}

fn plan(f: &Function, e: &Expr, info: &ResolutionInfo, inputs: &[(usize, usize)],
                   after: &[Span]) -> Option<(Body, LoanParameterReturn)> {
    let adjustments = shared_return::elided(e, info)?;
    let suffix = || adjustments.iter().chain(after).cloned().collect::<Vec<_>>();
    match &e.x {
        ExprX::Block(stmts, Some(tail))
            if stmts.iter().all(|s| matches!(&s.x, StmtX::Expr(r) if resolution(r))) => {
            // Resolution inference wraps some arms with a new block bearing
            // the operand's span. Its statements do not create Rust reborrows.
            let suffix = if e.span.id == tail.span.id { after.to_vec() } else { suffix() };
            let (body, path) = plan(f, tail, info, inputs, &suffix)?;
            Some((Body::Block(e.clone(), Box::new(body)), path))
        }
        ExprX::If(test, yes, Some(no)) => {
            let (parameter, positive) = shared_group::boolean_guard(f, test, info)?;
            let suffix = suffix();
            let (a, yes) = plan(f, yes, info, inputs, &suffix)?;
            let (b, no) = plan(f, no, info, inputs, &suffix)?;
            let (yes, no) = if positive { (yes, no) } else { (no, yes) };
            Some((Body::If(test.clone(), Box::new(a), Box::new(b)),
                  LoanParameterReturn::If { parameter, yes: Arc::new(yes), no: Arc::new(no) }))
        }
        _ => {
            let mut borrow = e;
            while let ExprX::EvalAndResolve(value, check) = &borrow.x {
                if !resolution(check) { return None; }
                borrow = value;
            }
            let ExprX::BorrowMut(place) = &borrow.x else { return None };
            let PlaceX::DerefMut(base) = &place.x else { return None };
            let PlaceX::Local(binding) = &base.x else { return None };
            let input = inputs.iter().position(|(i, _)| &f.x.params[*i].x.name == binding)?;
            if !valid_lender(f, inputs[input].0) { return None; }
            let mut steps = vec![borrow.span.clone()];
            steps.extend_from_slice(shared_return::elided(borrow, info)?);
            steps.extend_from_slice(after);
            let path = LoanParameterReturn::Parameter { input, reborrows: steps.len() };
            Some((Body::Return { value: e.clone(), binding: binding.clone(), steps }, path))
        }
    }
}

pub(super) fn finish(frame: &mut Frame, body: Body) -> Option<Expr> {
    match body {
        Body::Prefix(prefix, tail) => {
            // The enclosing block's elided reborrows already belong to
            // the return path, never to these unit-valued statements.
            let ExprX::Block(stmts, None) = &prefix.x else { return None };
            let checked = frame.block(&prefix, stmts, &None)?;
            let ExprX::Block(stmts, None) = &checked.x else { return None };
            Some(mk_block(&prefix.span, stmts.as_ref().clone(), Some(finish(frame, *tail)?)))
        }
        Body::Block(original, tail) => {
            let ExprX::Block(stmts, _) = &original.x else { unreachable!() };
            Some(original.new_x(ExprX::Block(stmts.clone(), Some(finish(frame, *tail)?))))
        }
        Body::If(test, yes, no) => {
            let guard = frame.expr(&test)?;
            let yes = finish(frame, *yes)?;
            let no = finish(frame, *no)?;
            Some(SpannedTyped::new(&test.span, &yes.typ, ExprX::If(guard, yes.clone(), Some(no))))
        }
        Body::Return { value, binding, steps } => {
            let s = &value.span;
            let input = frame.shared_group.as_ref()?;
            let names = input.return_names.clone();
            let expected = input.returned.clone()?;
            let mut tag = frame.tag(s, &binding)?;
            let mut out = vec![];
            for (span, name) in steps.iter().zip(names) {
                let dest = frame.temp("loan_return_operand%");
                frame.retag_named(span, tag, &dest, name, matches!(&*value.typ, TypX::MutRef(_)), &mut out);
                tag = frame.tag(span, &dest)?;
            }
            let id = frame.temp("loan_scope_value%");
            let result = var(s, &id, &value.typ);
            out.push(bind(s, id, value.clone(), Mode::Exec));
            frame.shared_group.as_ref()?.exit(frame, s, &mut out)?;
            out.push(frame.check(s, mk_eq(s, &tag, &expected),
                "loan check: the callee must establish the returned reference tag".into()));
            Some(mk_block(s, out, Some(result)))
        }
    }
}
