//! Straight-line calls that reborrow the caller's one mutable scalar. The
//! checked relation retains both operand and protected loans for each call.
use super::*;

struct Scan<'a> {
    param: &'a VarIdent,
    width: usize,
    info: &'a ResolutionInfo,
    model: &'a Model,
    actions: Vec<LoanNestedAction>,
    missing: Option<(Fun, Span)>,
}

impl Scan<'_> {
    fn expr(&mut self, e: &Expr) -> Option<()> {
        if proof_observation(e) {
            return Some(());
        }
        match &e.x {
            ExprX::Block(stmts, tail) => {
                for s in &**stmts {
                    let StmtX::Expr(x) = &s.x else { return None };
                    self.expr(x)?;
                }
                if let Some(tail) = tail {
                    self.expr(tail)?;
                }
                Some(())
            }
            ExprX::EvalAndResolve(x, _) => self.expr(x),
            ExprX::Call { target, args, body: None, .. } => {
                let fun = crate::loan_check::retained::resolved_callee(target)?;
                if self.model.preserving.contains(fun) {
                    for x in &**args {
                        self.expr(x)?;
                    }
                    return Some(());
                }
                let Some(effect) = self.model.effects.get(fun) else {
                    if self.model.scalar_functions.contains(fun) {
                        self.missing = Some((fun.clone(), e.span.clone()));
                    }
                    return None;
                };
                let writes = match effect.access {
                    ScalarLoanAccess::MutableRead => false,
                    ScalarLoanAccess::MutableWrite => true,
                    _ => return None,
                };
                let operand = args.get(effect.parameter)?;
                let (ExprX::BorrowMut(place) | ExprX::TwoPhaseBorrowMut(place)) = &operand.x else {
                    return None;
                };
                let PlaceX::DerefMut(base) = &place.x else { return None };
                if !matches!(&base.x,PlaceX::Local(id) if id==self.param)
                    || effect.width != self.width
                {
                    return None;
                }
                // Only pure scalar operands in addition to the reborrow. A read
                // through a different pointer would require its position in this trace.
                for (i, x) in args.iter().enumerate() {
                    if i != effect.parameter
                        && !matches!(&x.x, ExprX::Const(_))
                        && !matches!(&x.x,ExprX::ReadPlace(p,k) if matches!(&p.x,PlaceX::Local(_))
                            && scalar_or_array(&p.typ) && matches!(self.info.read_kind_finals.get(&k.id),Some(ReadKind::Copy)))
                    {
                        return None;
                    }
                }
                let extra = match self.info.elided_mut_borrows.get(&operand.span.id) {
                    None => 0,
                    Some(crate::resolution_inference::ElidedMutBorrows::SamePlace(spans)) => {
                        spans.len()
                    }
                    Some(_) => return None,
                };
                self.actions.push(LoanNestedAction::Call {
                    callee: fun.clone(),
                    reborrows: 1 + extra,
                    writes,
                });
                Some(())
            }
            _ => {
                record_effect::walk_accesses(e, self.info, self.model, &mut |p, write| match &p.x {
                    PlaceX::Local(_) if scalar_or_array(&p.typ) => Some(()),
                    PlaceX::DerefMut(base) if matches!(&base.x,PlaceX::Local(id) if id==self.param) =>
                    {
                        self.actions.push(LoanNestedAction::Access(write));
                        Some(())
                    }
                    _ => None,
                })
            }
        }
    }
}

pub(super) fn infer(
    p: &Param,
    width: usize,
    body: &Expr,
    info: &ResolutionInfo,
    model: &Model,
) -> Result<Option<Vec<LoanNestedAction>>, PhysicalCoverage> {
    let mut scan =
        Scan { param: &p.x.name, width, info, model, actions: Vec::new(), missing: None };
    if scan.expr(body).is_none() {
        if let Some((fun, span)) = scan.missing {
            return Err(PhysicalCoverage::MissingCallContract {
                callee: crate::ast_util::fun_as_friendly_rust_name(&fun),
                span: span.as_string.to_string(),
            });
        }
        return Ok(None);
    }
    Ok(scan
        .actions
        .iter()
        .any(|a| matches!(a, LoanNestedAction::Call { .. }))
        .then_some(scan.actions))
}

/// Recheck imported effects against the public type before using them in a caller.
/// Each internal call has at least one operand retag and a separate protected tag.
pub(super) fn fits(f: &Function, effect: &ScalarLoanEffect, actions: &[LoanNestedAction]) -> bool {
    let Some(p) = f.x.params.get(effect.parameter) else { return false };
    let TypX::MutRef(target) = &*p.x.typ else { return false };
    if !matches!(&**target, TypX::Bool | TypX::Int(_))
        || size(target) != Some(effect.width)
        || !f.x.params.iter().enumerate().all(|(i, p)| {
            p.x.mode == Mode::Exec && (i == effect.parameter || scalar_or_array(&p.x.typ))
        })
        || !(scalar_or_array(&f.x.outer_ret.x.typ)
            || matches!(&*f.x.outer_ret.x.typ, TypX::Datatype(Dt::Tuple(0), ..)))
    {
        return false;
    }
    let mut count = 0usize;
    for a in actions {
        if let LoanNestedAction::Call { reborrows, .. } = a {
            if *reborrows == 0 {
                return false;
            }
            let Some(n) = count.checked_add(*reborrows).and_then(|n| n.checked_add(1)) else {
                return false;
            };
            count = n;
        }
    }
    count > 0
}

pub(super) fn name_count(actions: &[LoanNestedAction]) -> usize {
    actions
        .iter()
        .map(|a| match a {
            LoanNestedAction::Call { reborrows, .. } => 1 + reborrows,
            _ => 0,
        })
        .sum()
}

/// The list of dynamic names is supplied once and admitted only when it
/// distinguishes all the loans created by this invocation.
pub(super) fn relation(
    model: &Model,
    s: &Span,
    m: Expr,
    parent: Expr,
    outer: Expr,
    width: usize,
    actions: &[LoanNestedAction],
    names: &[Expr],
) -> (Expr, Expr) {
    let root = model.call(s, "child", vec![m.clone(), parent.clone(), outer.clone()]);
    let mut hist = model.call(s, "record_enter", vec![m.clone(), parent, outer.clone()]);
    let mut i = 0;
    for a in actions {
        match a {
            LoanNestedAction::Access(write) => {
                hist = model.call(
                    s,
                    "record_step",
                    vec![hist, integer(s, 0), integer(s, width), mk_bool(s, *write)],
                );
            }
            LoanNestedAction::Call { reborrows, writes, .. } => {
                let mut p = root.clone();
                for name in &names[i..i + reborrows] {
                    hist = model.call(s, "nested_operand", vec![hist, p.clone(), name.clone()]);
                    p = model.call(s, "child", vec![m.clone(), p, name.clone()]);
                }
                i += reborrows;
                hist = model.call(
                    s,
                    "nested_leaf",
                    vec![hist, p, names[i].clone(), integer(s, width), mk_bool(s, *writes)],
                );
                i += 1;
            }
        }
    }
    let mut domain =
        model.call(s, "record_entry", vec![hist.clone(), outer.clone(), integer(s, width)]);
    let mut previous = vec![outer.clone()];
    for n in names {
        for p in &previous {
            let eq = mk_eq(s, p, n);
            let unique = eq.new_x(ExprX::Unary(UnaryOp::Not, eq.clone()));
            domain =
                SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, domain, unique));
        }
        previous.push(n.clone());
    }
    (domain, model.call(s, "record_exit", vec![hist, outer]))
}
