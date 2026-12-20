//! Induction for a stable reference whose owner can be accessed inside a loop.
//! All inferred facts are ordinary Verus invariants checked at entry and on backedges.
use super::*;
use crate::ast_util::mk_ineq;

pub(super) struct History {
    entry: Expr,
    no_iteration: Expr,
    competing: HashMap<VarIdent, Expr>,
    pub(super) used_inside: bool,
}

fn logical(op: LogicalOp, a: Expr, b: Expr) -> Expr {
    SpannedTyped::new(&a.span, &bool_typ(), ExprX::Logical(op, a.clone(), b))
}

fn negated(e: Expr) -> Expr {
    e.new_x(ExprX::Unary(UnaryOp::Not, e.clone()))
}

fn stable(frame: &Frame, e: &Expr) -> bool {
    matches!(&e.x, ExprX::Var(id) if frame.immutable_scalars.contains(id))
        || matches!(e.x, ExprX::Const(_))
}

// A nested index need not be in scope on the outer backedge. For an unsigned
// index, "i < n" entails "0 < n" independently of that index's current value.
fn entry_condition(frame: &Frame, test: &Expr) -> Option<Expr> {
    let test = parameter_loop::guard(frame, test)?;
    let ExprX::Binary(BinaryOp::Inequality(op), left, right) = &test.x else {
        return None;
    };
    if stable(frame, left) && stable(frame, right) {
        return Some(test);
    }
    let (index, bound) = match op {
        InequalityOp::Lt => (left, right),
        InequalityOp::Gt => (right, left),
        _ => return None,
    };
    (stable(frame, bound)
        && matches!(&*index.typ, TypX::Int(IntRange::U(_) | IntRange::USize | IntRange::Nat)))
    .then(|| mk_ineq(&test.span, &integer(&test.span, 0), bound, InequalityOp::Lt))
}

fn bare(mut e: &Expr) -> &Expr {
    while let ExprX::Block(stmts, Some(tail)) = &e.x {
        if !stmts.is_empty() {
            break;
        }
        e = tail;
    }
    e
}

// With a measure "bound - i" and an immutable bound, i strictly increases
// across a completed iteration. Keep addition mathematical in the history
// predicate. Executable arithmetic retains its original overflow checks.
fn growing_index(frame: &Frame, rank: &Expr) -> Option<VarIdent> {
    let ExprX::Binary(
        BinaryOp::Arith(ArithOp::Sub(
            OverflowBehavior::Allow | OverflowBehavior::Truncate(IntRange::Int),
        )),
        bound,
        index,
    ) = &bare(rank).x
    else {
        return None;
    };
    // The decreases expression was mode-checked in spec mode. A local read
    // here may be classified as Spec even though its guard reads the same
    // scalar as Copy.
    fn local(e: &Expr) -> Option<&VarIdent> {
        match &bare(e).x {
            ExprX::Var(id) => Some(id),
            ExprX::ReadPlace(p, _) => match &p.x {
                PlaceX::Local(id) => Some(id),
                _ => None,
            },
            _ => None,
        }
    }
    if !matches!(bare(bound).x, ExprX::Const(Constant::Int(_)))
        && !local(bound).is_some_and(|b| frame.immutable_scalars.contains(b))
    {
        return None;
    }
    local(index).cloned()
}

// Isolated queries can retain the caller's scalar restrictions when all
// operands have their entry values. An integer mentioned only in a spec
// expression has no executable read event.
fn stable_fact(frame: &Frame, expr: &Expr) -> bool {
    crate::ast_visitor::expr_visitor_check(expr, &mut |_, e| {
        match &e.x {
            ExprX::Const(_) | ExprX::Logical(..) | ExprX::Binary(..) | ExprX::Unary(..) => Ok(()),
            ExprX::Var(id) if frame.immutable_scalars.contains(id) => Ok(()),
            ExprX::ReadPlace(p, _) if matches!(&p.x, PlaceX::Local(id) if frame.immutable_scalars.contains(id)) => Ok(()),
            _ => Err(()),
        }
    }).is_ok()
}

// Return the expression at the current head and whether it strictly grows
// with the induction variable. Include only arithmetic with no wrapping.
fn linear_value(frame: &Frame, e: &Expr, index: Option<&VarIdent>) -> Option<(Expr, bool)> {
    let e = bare(e);
    if let Some(v) = frame.index_value(e) {
        let grows = matches!(&v.x, ExprX::Var(id) if Some(id) == index);
        return (grows || stable(frame, &v)).then_some((v, grows));
    }
    let ExprX::Binary(
        BinaryOp::Arith(ArithOp::Add(
            OverflowBehavior::Error(_)
            | OverflowBehavior::Allow
            | OverflowBehavior::Truncate(IntRange::Int),
        )),
        a,
        b,
    ) = &e.x
    else {
        return None;
    };
    let (a, left) = linear_value(frame, a, index)?;
    let (b, right) = linear_value(frame, b, index)?;
    let sum = SpannedTyped::new(
        &e.span,
        &crate::ast_util::int_typ(),
        ExprX::Binary(BinaryOp::Arith(ArithOp::Add(OverflowBehavior::Allow)), a, b),
    );
    Some((sum, left || right))
}

// Necessary condition today for a branch to have been taken earlier. For
// example, a prior "i + 1 == end" implies today's "i + 1 > end".
fn earlier_branch(
    frame: &Frame,
    guard: &Expr,
    taken: bool,
    index: Option<&VarIdent>,
) -> Option<Expr> {
    let guard = bare(guard);
    if let Some(v) = frame.index_value(guard)
        && matches!(&*v.typ, TypX::Bool)
        && stable(frame, &v)
    {
        return Some(if taken { v } else { negated(v) });
    }
    if let ExprX::Unary(UnaryOp::Not, test) = &guard.x {
        return earlier_branch(frame, test, !taken, index);
    }
    let ExprX::Binary(op @ (BinaryOp::Eq(_) | BinaryOp::Ne | BinaryOp::Inequality(_)), a, b) =
        &guard.x
    else {
        return None;
    };
    let (a, left) = linear_value(frame, a, index)?;
    let (b, right) = linear_value(frame, b, index)?;
    if !left && !right {
        let test = guard.new_x(ExprX::Binary(*op, a, b));
        return Some(if taken { test } else { negated(test) });
    }
    if left == right {
        return None;
    }
    let possible = match op {
        BinaryOp::Eq(_) => taken,
        BinaryOp::Ne => !taken,
        BinaryOp::Inequality(InequalityOp::Ge | InequalityOp::Gt) => left == taken,
        BinaryOp::Inequality(InequalityOp::Le | InequalityOp::Lt) => right == taken,
        _ => unreachable!(),
    };
    possible.then(|| {
        mk_ineq(&guard.span, &a, &b, if left { InequalityOp::Gt } else { InequalityOp::Lt })
    })
}

fn competing_paths(
    frame: &Frame,
    body: &Expr,
    owner: &VarIdent,
    index: Option<&VarIdent>,
    path: Expr,
    paths: &mut Vec<Expr>,
) {
    expr_visitor_walk(body, &mut |e| {
        if proof_observation(e) {
            return VisitorControlFlow::Return;
        }
        match &e.x {
            ExprX::Loop { cond, body, .. } => {
                // Evaluating the guard is itself an operation on the enclosing path.
                if let Some(guard) = cond {
                    competing_paths(frame, guard, owner, index, path.clone(), paths);
                }
                let inner = cond
                    .as_ref()
                    .and_then(|c| entry_condition(frame, c))
                    .map_or_else(|| path.clone(), |g| logical(LogicalOp::And, path.clone(), g));
                competing_paths(frame, body, owner, index, inner, paths);
                return VisitorControlFlow::Return;
            }
            ExprX::If(test, yes, no) => {
                competing_paths(frame, test, owner, index, path.clone(), paths);
                for (taken, branch) in [(true, Some(yes)), (false, no.as_ref())] {
                    if let Some(branch) = branch {
                        let guarded = earlier_branch(frame, test, taken, index).map_or_else(
                            || path.clone(),
                            |g| logical(LogicalOp::And, path.clone(), g),
                        );
                        competing_paths(frame, branch, owner, index, guarded, paths);
                    }
                }
                return VisitorControlFlow::Return;
            }
            ExprX::Assign { place, .. }
            | ExprX::BorrowMut(place)
            | ExprX::TwoPhaseBorrowMut(place)
                if borrowed_local(place) == Some(owner) =>
            {
                paths.push(path.clone())
            }
            _ => {}
        }
        VisitorControlFlow::Recurse
    });
}

pub(super) fn infer(
    frame: &mut Frame,
    e: &Expr,
    prefix: &mut Vec<Stmt>,
    invs: &mut Vec<Expr>,
) -> Option<History> {
    let ExprX::Loop {
        label,
        cond: Some(test),
        body,
        decrease,
        invs: original,
        is_for_loop: false,
        ..
    } = &e.x
    else {
        return None;
    };
    let [rank] = decrease.as_slice() else { return None };
    if frame.loop_frame.is_none()
        || !matches!(&*rank.typ, TypX::Int(_))
        || frame.loop_refs.at(label.id).next().is_none()
        || original.iter().any(|i| i.kind != LoopInvariantKind::InvariantAndEnsures)
    {
        return None;
    }

    // Keep the user's handling of jumps and complex loop contracts. Updating
    // a reference slot in this loop would require tracking its new origin.
    let mut assigned = HashSet::new();
    crate::ast_visitor::expr_visitor_check(e, &mut |_, expr| {
        match &expr.x {
            ExprX::BreakOrContinue { .. } | ExprX::Return(_) => return Err(()),
            ExprX::Assign { place, .. }
            | ExprX::BorrowMut(place)
            | ExprX::TwoPhaseBorrowMut(place) => {
                if let PlaceX::Local(id) = &place.x {
                    assigned.insert(id.clone());
                }
            }
            _ => {}
        }
        Ok(())
    })
    .ok()?;

    let s = &e.span;
    let outer = entry_condition(frame, test).unwrap_or_else(|| mk_bool(s, true));
    let index = growing_index(frame, rank);
    let mut competing = HashMap::new();
    for (id, origins, _) in frame.loop_refs.at(label.id) {
        if assigned.contains(id) || !frame.initialized_refs.contains(id) || origins.len() != 1 {
            continue;
        }
        let (owner, _, _) = origins.keys().next()?;
        if !frame.active.iter().any(|o| &o.id == owner) {
            continue;
        }
        let mut paths = Vec::new();
        competing_paths(frame, test, owner, index.as_ref(), mk_bool(s, true), &mut paths);
        competing_paths(frame, body, owner, index.as_ref(), outer.clone(), &mut paths);
        if let Some(condition) = paths.into_iter().reduce(|a, b| logical(LogicalOp::Or, a, b)) {
            competing.insert(id.clone(), condition);
        }
    }
    if competing.is_empty() {
        return None;
    }
    let mut used_inside = false;
    expr_visitor_walk(e, &mut |expr| {
        if proof_observation(expr) {
            return VisitorControlFlow::Return;
        }
        if let ExprX::ReadPlace(p, _)
        | ExprX::BorrowMut(p)
        | ExprX::TwoPhaseBorrowMut(p)
        | ExprX::Assign { place: p, .. } = &expr.x
            && loop_refs::through(p).is_some_and(|id| competing.contains_key(id))
        {
            used_inside = true;
        }
        VisitorControlFlow::Recurse
    });

    let snapshot = |frame: &mut Frame, prefix: &mut Vec<Stmt>, label, value: Expr| {
        let id = frame.temp(label);
        let old = var(s, &id, &value.typ);
        prefix.push(bind(s, id, value, Mode::Spec));
        old
    };
    let entry = snapshot(frame, prefix, "loan_history_entry%", frame.state(s));
    let undisturbed = if !used_inside && let Some(guard) = parameter_loop::guard(frame, test) {
        // A reference needed only after the loop does not need continuous
        // permission. Preserve its entry permission if the guard never ran.
        invs.extend(frame.requires.iter().filter(|fact| stable_fact(frame, fact)).cloned());
        let initial = snapshot(frame, prefix, "loan_initial_guard%", guard.clone());
        let skipped = negated(initial);
        invs.push(mk_implies(s, &skipped, &negated(guard)));
        skipped
    } else {
        let first_rank = snapshot(frame, prefix, "loan_initial_decreases%", rank.clone());
        invs.push(mk_ineq(s, rank, &first_rank, InequalityOp::Le));
        mk_eq(s, rank, &first_rank)
    };
    Some(History { entry, no_iteration: undisturbed, competing, used_inside })
}

impl History {
    pub(super) fn preservation(&self, frame: &Frame, id: &VarIdent, write: bool) -> Option<Expr> {
        let may_compete = self.competing.get(id)?;
        let s = &self.entry.span;
        let reference = frame.tag(s, id)?;
        let permitted = |state| {
            frame.model.call(s, "access_ok", vec![state, reference.clone(), mk_bool(s, write)])
        };
        let preserved =
            logical(LogicalOp::Or, self.no_iteration.clone(), negated(may_compete.clone()));
        Some(mk_implies(
            s,
            &preserved,
            &mk_implies(s, &permitted(self.entry.clone()), &permitted(frame.state(s))),
        ))
    }
}
