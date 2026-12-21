//! Multiple scalar references can share an allocation. Protect arguments in
//! declaration order and keep every protector active through every end access.
use super::*;

fn scalar_inputs(f: &Function) -> Option<Vec<(usize, usize)>> {
    if f.x.mode != Mode::Exec
        || f.x.attrs.is_external_body
        || !matches!(f.x.kind, FunctionKind::Static)
        || !f.x.typ_params.is_empty()
        || f.x.outer_ret.x.mode != Mode::Exec
        || !matches!(
            &*f.x.outer_ret.x.typ,
            TypX::Bool | TypX::Int(_) | TypX::Datatype(Dt::Tuple(0), ..) | TypX::MutRef(_)
        )
    {
        return None;
    }
    let mut inputs = vec![];
    for (index, p) in f.x.params.iter().enumerate() {
        if p.x.mode != Mode::Exec {
            return None;
        }
        match &*p.x.typ {
            TypX::Bool | TypX::Int(_) => {}
            TypX::Decorate(TypDecoration::Ref, _, t) | TypX::MutRef(t)
                if matches!(&**t, TypX::Int(_) | TypX::Bool) =>
            {
                inputs.push((index, size(t)?));
            }
            _ => return None,
        }
    }
    Some(inputs)
}

pub(in crate::loan_check) fn signature(f: &Function) -> Option<Vec<(usize, usize)>> {
    scalar_inputs(f).filter(|inputs| inputs.len() >= 2)
}

pub(super) fn guarded_single(f: &Function) -> Option<Vec<(usize, usize)>> {
    if matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(_)) { return None; }
    scalar_inputs(f).filter(|inputs| {
        matches!(inputs.as_slice(), [(i,_)] if matches!(&*f.x.params[*i].x.typ, TypX::MutRef(_)))
            && f.x.params.iter().any(|p| matches!(&*p.x.typ, TypX::Bool))
    })
}

pub(super) fn mutable_mask(f: &Function, inputs: &[(usize, usize)]) -> Vec<bool> {
    inputs.iter().map(|(i, _)| matches!(&*f.x.params[*i].x.typ, TypX::MutRef(_))).collect()
}

/// Resolution inference can wrap a test in `if c { ...; true } else { ...; false }`.
/// Keep the resolution statements in the verified body. They only affect
/// which Boolean form the public effect should refer to.
fn resolution_bool(e: &Expr, expected: bool) -> bool {
    let ExprX::Block(stmts, Some(tail)) = &e.x else { return false };
    matches!(&tail.x,ExprX::Const(Constant::Bool(b)) if *b==expected)
        && stmts.iter().all(|s| {
            matches!(&s.x,StmtX::Expr(e)
            if matches!(&e.x,ExprX::AssertAssume{is_assume:true,expr,..}
                if matches!(&expr.x,ExprX::UnaryOpr(UnaryOpr::HasResolved(_),_))))
        })
}

pub(super) fn boolean_guard(f: &Function, e: &Expr, info: &ResolutionInfo) -> Option<(usize, bool)> {
    match &e.x {
        ExprX::If(cond, yes, Some(no))
            if resolution_bool(yes, true) && resolution_bool(no, false) =>
        {
            boolean_guard(f, cond, info)
        }
        ExprX::Unary(UnaryOp::Not, expr) => boolean_guard(f, expr, info).map(|(i, v)| (i, !v)),
        ExprX::ReadPlace(place, k)
            if matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::Copy)) =>
        {
            let PlaceX::Local(id) = &place.x else { return None };
            let arg =
                f.x.params
                    .iter()
                    .position(|p| &p.x.name == id && matches!(&*p.x.typ, TypX::Bool))?;
            Some((arg, true))
        }
        _ => None,
    }
}

/// A guarded effect only refers to a Boolean value supplied at entry. A
/// reassignment of that parameter needs a separate value-flow derivation.
pub(super) fn actions(
    f: &Function,
    body: &Expr,
    info: &ResolutionInfo,
    model: &Model,
    inputs: &[(usize, usize)],
) -> Option<Vec<LoanParameterAccess>> {
    let mut actions = vec![];
    let mut assigned = BTreeSet::new();
    record_effect::walk_paths(
        body,
        info,
        model,
        |e| boolean_guard(f, e, info),
        |place, write, guards| {
            let base = match &place.x {
                PlaceX::Local(id) if scalar_or_array(&place.typ) => {
                    if write && let Some(i) = f.x.params.iter().position(|p| &p.x.name == id) {
                        assigned.insert(i);
                    }
                    return Some(());
                }
                PlaceX::DerefMut(base) => base,
                PlaceX::DerefValue(ValueDeref::Shared, _, base) if !write => base,
                _ => return None,
            };
            let PlaceX::Local(id) = &base.x else { return None };
            let input = inputs.iter().position(|(i, _)| &f.x.params[*i].x.name == id)?;
            actions.push(LoanParameterAccess { input, write, when: guards.to_vec() });
            Some(())
        },
    )?;
    if actions.iter().any(|a| a.when.iter().any(|(i, _)| assigned.contains(i))) {
        return None;
    }
    Some(actions)
}

pub(super) fn valid_actions(f: &Function, mutable: &[bool], actions: &[LoanParameterAccess]) -> bool {
    actions.iter().all(|a| {
        mutable.get(a.input).is_some_and(|m| !a.write || *m)
            && a.when.iter().all(|(i, _)| {
                f.x.params.get(*i).is_some_and(|p| matches!(&*p.x.typ, TypX::Bool))
            })
    })
}

struct Binding {
    parent: Expr,
    name: Expr,
    width: usize,
    mutable: bool,
}

struct Trace {
    history: Expr,
    returned: Option<Expr>,
}

fn trace(
    model: &Model,
    s: &Span,
    m: Expr,
    bindings: &[Binding],
    actions: &[LoanParameterAccess],
    guards: &HashMap<usize, Expr>,
    returned: Option<(&LoanParameterReturn, &[Expr])>,
) -> Trace {
    let mut a = model.call(s, "shared_begin", vec![m.clone()]);
    let mut tags = vec![];
    for b in bindings {
        tags.push(model.call(s, "child", vec![m.clone(), b.parent.clone(), b.name.clone()]));
        a = model.call(
            s,
            if b.mutable { "group_enter_mut" } else { "shared_enter" },
            vec![a, b.parent.clone(), b.name.clone(), integer(s, b.width)],
        );
    }
    for action in actions {
        let tag = tags[action.input].clone();
        let mut predicate = None;
        for (i, positive) in &action.when {
            let x = guards[i].clone();
            let test = if *positive { x } else { x.new_x(ExprX::Unary(UnaryOp::Not, x.clone())) };
            predicate = Some(match predicate {
                None => test,
                Some(prev) => {
                    SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, prev, test))
                }
            });
        }
        a = match predicate {
            Some(test) => {
                model.call(s, "group_access_if", vec![a, tag, mk_bool(s, action.write), test])
            }
            None => model.call(
                s,
                if action.write { "group_write" } else { "shared_read" },
                vec![a, tag],
            ),
        };
    }
    let returned = returned.map(|(path, names)| {
        let r = parameter_return::contract(model, s, path, &a, &tags, names, guards);
        a = model.call(s, "group_return_accesses", vec![r.clone()]);
        model.call(s, "group_return_tag", vec![r])
    });
    for (b, tag) in bindings.iter().zip(tags) {
        a = model.call(s, "shared_end_access", vec![a, b.name.clone(), tag]);
    }
    for b in bindings {
        a = model.call(s, "shared_unprotect", vec![a, b.name.clone()]);
    }
    Trace { history: a, returned }
}

fn allowed(model: &Model, s: &Span, trace: Expr, bindings: &[Binding], return_names: &[Expr]) -> Expr {
    let mut ok = model.call(s, "shared_group_allowed", vec![trace]);
    let names: Vec<_> = bindings.iter().map(|b| &b.name).chain(return_names.iter()).collect();
    for (i, name) in names.iter().enumerate() {
        for earlier in &names[..i] {
            let eq = mk_eq(s, earlier, name);
            let ne = eq.new_x(ExprX::Unary(UnaryOp::Not, eq.clone()));
            ok = SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, ok, ne));
        }
    }
    ok
}

pub(super) struct Input {
    pub(super) admitted: Expr,
    pub(super) returned: Option<Expr>,
    pub(super) return_names: Vec<Expr>,
    args: Vec<(VarIdent, Expr)>,
    post: Expr,
    pub(super) private: Option<(Expr, Expr)>,
}

impl Input {
    pub(super) fn exit(&self, frame: &Frame, s: &Span, out: &mut Vec<Stmt>) -> Option<()> {
        for (id, name) in &self.args {
            let operands = vec![frame.state(s), name.clone(), frame.tag(s, id)?];
            out.extend(frame.transition(
                s,
                frame.model.call(s, "leave_ok", operands.clone()),
                frame.model.call(s, "end_access", operands),
                "ending the argument protector",
            ));
        }
        for (_, name) in &self.args {
            out.push(assign_local(
                s,
                frame.monitor.clone(),
                frame.model.call(s, "unprotect", vec![frame.state(s), name.clone()]),
            ));
        }
        out.push(
            frame.check(
                s,
                match &self.private {
                    Some((entry, key)) => frame.model.call(s, "shared_frame_closed",
                        vec![entry.clone(), frame.state(s), key.clone()]),
                    None => mk_eq(s, &frame.state(s), &self.post),
                },
                "loan check: the callee must establish the reference arguments' monitor postcondition"
                    .into(),
            ),
        );
        Some(())
    }
}

pub(super) fn enter(
    frame: &mut Frame,
    f: &Function,
    inputs: &[(usize, usize)],
    mutable: &[bool],
    actions: &[LoanParameterAccess],
    path: Option<&LoanParameterReturn>,
    private_frame: bool,
    promoted: bool,
) -> Vec<Stmt> {
    let s = &f.span;
    let model = frame.model;
    let mut out = vec![];
    let mut arbitrary = |label: &str, ty: &Typ| {
        let id = frame.temp(label);
        out.push(bind(
            s,
            id.clone(),
            SpannedTyped::new(s, ty, ExprX::Nondeterministic),
            Mode::Spec,
        ));
        var(s, &id, ty)
    };
    let entry = arbitrary("loan_incoming%", &model.operations["initial_state"].1);
    let key = private_frame.then(|| arbitrary("loan_frame_key%", &crate::ast_util::int_typ()));
    let bindings: Vec<_> = inputs
        .iter()
        .zip(mutable)
        .enumerate()
        .map(|(site, ((_, width), mutable))| Binding {
            mutable: *mutable,
            parent: arbitrary("loan_parent%", &model.operations["owner"].1),
            name: match &key {
                Some(key) => model.call(s, "ln", vec![integer(s, site), key.clone(), integer(s, 1)]),
                None => arbitrary("loan_protector%", &model.operations["ln"].1),
            },
            width: *width,
        })
        .collect();
    let return_names = (0..path.map_or(0, parameter_return::depth))
        .map(|_| arbitrary("loan_return_name%", &model.operations["ln"].1))
        .collect::<Vec<_>>();
    let guards = f.x.params.iter().enumerate()
        .filter(|(_, p)| matches!(&*p.x.typ, TypX::Bool))
        .map(|(i, p)| (i, var(s, &p.x.name, &p.x.typ)))
        .collect();
    let trace = trace(model, s, entry.clone(), &bindings, actions, &guards,
                      path.map(|p| (p, return_names.as_slice())));
    let id = frame.temp("loan_admitted%");
    let admitted = var(s, &id, &bool_typ());
    let mut pre = allowed(model, s, trace.history.clone(), &bindings, &return_names);
    if let Some(key) = &key {
        // The private group admits *all* live, readable arguments. In
        // particular it must prove its own exit checks under that premise.
        debug_assert!(actions.is_empty() && path.is_none() && !mutable.iter().any(|m| *m));
        frame.next_site = frame.next_site.max(bindings.len());
        pre = mk_bool(s, true);
        for b in &bindings {
            let fresh = model.call(s, "shared_frame_entry", vec![
                entry.clone(), b.parent.clone(), key.clone(), integer(s, b.width),
            ]);
            pre = pre.new_x(ExprX::Logical(LogicalOp::And, pre.clone(), fresh));
        }
    }
    if promoted {
        let world = model.call(s, "promoted_world", vec![entry.clone()]);
        pre = pre.new_x(ExprX::Logical(LogicalOp::And, pre.clone(), world));
    }
    out.push(bind(s, id, pre, Mode::Spec));
    out.push(bind(s, frame.monitor.clone(), entry.clone(), Mode::Spec));
    frame.shared_group = Some(Input {
        private: key.map(|k| (entry, k)),
        admitted,
        post: model.call(s, "shared_group_state", vec![trace.history]),
        returned: trace.returned,
        return_names,
        args: inputs
            .iter()
            .zip(&bindings)
            .map(|((i, _), b)| (f.x.params[*i].x.name.clone(), b.name.clone()))
            .collect(),
    });
    for ((i, _), b) in inputs.iter().zip(bindings) {
        let p = &f.x.params[*i];
        let s = &p.span;
        let m = frame.state(s);
        out.push(bind(
            s,
            tag_name(&p.x.name),
            model.call(s, "child", vec![m.clone(), b.parent.clone(), b.name.clone()]),
            Mode::Spec,
        ));
        frame.tags.insert(p.x.name.clone());
        if private_frame {
            let mut args = vec![m, b.parent, b.name];
            let ok = model.call(s, "read_borrow_ok", args.clone());
            args.extend([mk_bool(s, true), mk_bool(s, false)]);
            out.extend(frame.transition(s, ok, model.call(s, "checked_shared_step", args),
                "protected shared borrow"));
            continue;
        }
        let perm = model.call(
            s,
            "init_perm",
            vec![
                m.clone(),
                b.parent.clone(),
                model.call(s, "frz", vec![]),
                mk_bool(s, b.mutable),
                mk_bool(s, true),
            ],
        );
        let mut pre = vec![m, b.parent, b.name, perm];
        let ok = model.call(s, "borrow_ok", pre.clone());
        pre.push(mk_bool(s, true));
        out.extend(frame.transition(
            s,
            ok,
            model.call(s, "borrowed", pre),
            if b.mutable { "protected mutable borrow" } else { "protected shared borrow" },
        ));
    }
    out
}

pub(super) fn call(
    frame: &mut Frame,
    e: &Expr,
    target: &CallTarget,
    args: &Exprs,
    post_args: &Option<Expr>,
    inputs: &[(usize, usize)],
    reads: &[usize],
) -> Option<Expr> {
    let s = &e.span;
    let mut out = vec![];
    let mut saved = vec![];
    let mut parents = vec![];
    for (i, arg) in args.iter().enumerate() {
        let id = frame.temp("loan_call_value%");
        let value = if let Some((_, width)) = inputs.iter().find(|(j, _)| *j == i) {
            out.extend(frame.reference(&PlaceX::spec_temporary(arg.clone()), &id)?);
            parents.push((frame.tag(&arg.span, &id)?, *width));
            arg.clone()
        } else {
            frame.expr(arg)?
        };
        saved.push(var(&arg.span, &id, &value.typ));
        out.push(bind(&arg.span, id, value, Mode::Exec));
    }
    let bindings: Vec<_> = parents
        .into_iter()
        .map(|(parent, width)| Binding {
            parent,
            width,
            mutable: false,
            name: frame.name(s, &mut out),
        })
        .collect();
    let actions = reads
        .iter()
        .map(|i| LoanParameterAccess { input: *i, write: false, when: Vec::new() })
        .collect::<Vec<_>>();
    let history = trace(frame.model, s, frame.state(s), &bindings, &actions, &HashMap::new(), None).history;
    let trace_id = frame.temp("loan_group_trace%");
    let saved_trace = var(s, &trace_id, &history.typ);
    out.push(bind(s, trace_id, history, Mode::Spec));
    out.push(frame.check(
        s,
        allowed(frame.model, s, saved_trace.clone(), &bindings, &[]),
        "loan check: the caller must establish the shared argument protections and reads".into(),
    ));
    let value = frame.temp("loan_call_result%");
    let result = var(s, &value, &e.typ);
    out.push(bind(
        s,
        value,
        e.new_x(ExprX::Call {
            target: target.clone(),
            args: Arc::new(saved),
            post_args: post_args.clone(),
            body: None,
        }),
        Mode::Exec,
    ));
    out.push(assign_local(
        s,
        frame.monitor.clone(),
        frame.model.call(s, "shared_group_state", vec![saved_trace]),
    ));
    Some(mk_block(s, out, Some(result)))
}

/// Materialize the ghost parents alongside the original argument evaluation.
/// Mutable operands stay directly under the call for its two-phase machinery.
pub(super) fn call_mixed(
    frame: &mut Frame,
    e: &Expr,
    target: &CallTarget,
    args: &Exprs,
    post_args: &Option<Expr>,
    inputs: &[(usize, usize)],
    mutable: &[bool],
    actions: &[LoanParameterAccess],
    path: Option<&LoanParameterReturn>,
    delivered_slot: Option<&VarIdent>,
) -> Option<Expr> {
    let s = &e.span;
    let mut out = Vec::new();
    let mut values = Vec::new();
    let mut parents = Vec::new();
    let ptr = &frame.model.operations["owner"].1;
    let mut guards = HashMap::new();
    for (i, arg) in args.iter().enumerate() {
        let Some(pos) = inputs.iter().position(|(j, _)| *j == i) else {
            let value = frame.expr(arg)?;
            if actions.iter().any(|a| a.when.iter().any(|(k, _)| *k == i))
                || path.is_some_and(|p| parameter_return::uses_guard(p, i)) {
                let (expr, captured) = frame.capture_scalar(
                    &arg.span,
                    value,
                    &mut out,
                    "loan_guard_operand%",
                    "loan_guard_value%",
                );
                guards.insert(i, captured);
                values.push(expr);
            } else {
                values.push(value);
            }
            continue;
        };
        let slot = frame.temp("loan_group_parent%");
        out.push(uninitialized_spec(&arg.span, slot.clone(), ptr));
        parents.push(var(&arg.span, &slot, ptr));
        let value = if mutable[pos] {
            frame.capture_mutable_operand(arg, &slot)?
        } else {
            let id = frame.temp("loan_group_operand%");
            let mut at_borrow = frame.reference(&PlaceX::spec_temporary(arg.clone()), &id)?;
            at_borrow.push(assign_local(&arg.span, slot, frame.tag(&arg.span, &id)?));
            mk_block(&arg.span, at_borrow, Some(arg.clone()))
        };
        values.push(value);
    }
    let mut before = post_args.iter().cloned().map(stmt).collect::<Vec<_>>();
    let bindings = parents
        .into_iter()
        .enumerate()
        .map(|(i, parent)| Binding {
            parent,
            name: frame.reserve_name(s, &mut out, &mut before),
            width: inputs[i].1,
            mutable: mutable[i],
        })
        .collect::<Vec<_>>();
    let names: Vec<_> = (0..path.map_or(0, parameter_return::depth))
        .map(|_| frame.reserve_name(s, &mut out, &mut before)).collect();
    let trace = trace(frame.model, s, frame.state(s), &bindings, actions, &guards,
                      path.map(|p| (p, names.as_slice())));
    let transferred = trace.returned.map(|tag| {
        let slot = frame.temp("loan_transferred_tag%");
        out.push(uninitialized_spec(s, slot.clone(), &tag.typ));
        let saved = var(s, &slot, &tag.typ);
        before.push(assign_local(s, slot, tag));
        saved
    });
    let history = trace.history;
    let id = frame.temp("loan_group_trace%");
    let saved = var(s, &id, &history.typ);
    out.push(uninitialized_spec(s, id.clone(), &history.typ));
    before.push(assign_local(s, id, history));
    before.push(frame.check(
        s,
        allowed(frame.model, s, saved.clone(), &bindings, &names),
        "loan check: the caller must establish the protected arguments and ordered accesses".into(),
    ));
    let id = frame.temp("loan_call_result%");
    let result = var(s, &id, &e.typ);
    let call = e.new_x(ExprX::Call {
        target: target.clone(),
        args: Arc::new(values),
        post_args: Some(mk_block(s, before, None)),
        body: None,
    });
    out.push(bind(s, id, call, Mode::Exec));
    out.push(assign_local(
        s,
        frame.monitor.clone(),
        frame.model.call(s, "shared_group_state", vec![saved]),
    ));
    if let Some(tag) = transferred {
        let delivered = frame.temp("loan_delivered_ref%");
        frame.retag(s, tag, &delivered, true, &mut out);
        if let Some(slot) = delivered_slot {
            out.push(assign_local(s, slot.clone(), frame.tag(s, &delivered)?));
        }
    }
    Some(mk_block(s, out, Some(result)))
}
