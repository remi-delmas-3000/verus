//! Establish the tracked lender of a returned reference in the provider's VIR.
//! The argument to a forwarding call is interpreted using its callee's contract.
use super::*;

#[derive(Clone)]
enum Value {
    // A reference into a borrowed parameter, or a reference that a call lends
    // against its token. Only the former admits further inline field offsets.
    // `through` is the coercion whose dropped bound a call on this path relied
    // on; `calls` are the ids of those calls (rule FP7: they are forwarded).
    Reference { parameter: usize, fields: Vec<Ident>, inline: bool, through: Option<Span>, calls: Vec<AstId> },
    // Borrowing a local binding or temporary adds a reference level. Only a
    // matching dereference recovers its value. This address cannot escape.
    LocalAddress(Box<Value>),
    // Rule FP, checker B: the result of a call through a dropped bound whose
    // argument borrows a local of this body (`lender`); `through` is the
    // coercion. Returned, it is a reference to freed storage.
    Freed { lender: Span, through: Span, calls: Vec<AstId> },
}

impl Value {
    fn project(mut self, suffix: &[Ident]) -> Option<Self> {
        let Self::Reference { fields, inline, .. } = &mut self else { return None };
        if *inline {
            fields.extend_from_slice(suffix);
        }
        Some(self)
    }
}

type Contracts = HashMap<Fun, Arc<LoanSignature>>;
use crate::messages::{AstId, Span};

/// The result of a call that retains `dep`, as seen from the argument's value.
fn retain(arg: Value, dep: &LoanDependency, call: &Expr, coercion: Option<&Span>) -> Option<Value> {
    let mut lender = arg.project(&dep.fields)?;
    if let Value::Reference { inline, through, calls, .. } = &mut lender {
        *inline = false;
        if let Some(c) = coercion.or(dep.through_pointer.as_ref()) {
            *through = Some(c.clone());
            calls.push(call.span.id);
        }
    }
    Some(lender)
}

struct Forward<'a> {
    info: &'a ResolutionInfo,
    contracts: &'a Contracts,
    locals: HashMap<VarIdent, Option<Value>>,
    // Locals bound to a function pointer coerced from a known function item
    // (`let f: fn(..) = item;`, lowered to `ToDyn(item)`). A call through such a
    // local reaches `item`'s body, so it is interpreted with `item`'s contract.
    // The pointer type's lifetimes are not consulted.
    fn_targets: HashMap<VarIdent, (Fun, Option<Span>)>,
    // Derive `Value::Freed`: admit declarations of owned (non-reference) locals.
    owned: Option<HashSet<VarIdent>>,
}

/// The function item a function-pointer value designates, if it is the coercion
/// of a named item (`ToDyn(ExecFnByName(item))`), and the coercion expression.
pub(super) fn coerced_fn_item(e: &Expr) -> Option<(&Fun, &Expr)> {
    match &e.x {
        ExprX::UnaryOpr(UnaryOpr::ToDyn(..), inner) => match &inner.x {
            ExprX::ExecFnByName(fun) => Some((fun, e)),
            _ => None,
        },
        ExprX::ReadPlace(p, _) => match &p.x {
            PlaceX::Temporary(e) => coerced_fn_item(e),
            _ => None,
        },
        ExprX::Block(stmts, Some(tail)) if stmts.is_empty() => coerced_fn_item(tail),
        _ => None,
    }
}

/// Resolution inference wraps a call operand in `EvalAndResolve`, whose second
/// component only assumes `has_resolved` of a spec snapshot.
pub(super) fn strip_resolve(e: &Expr) -> &Expr {
    match &e.x {
        ExprX::EvalAndResolve(inner, _) => strip_resolve(inner),
        _ => e,
    }
}

/// The coercion span when the table records a dropped bound for it (rule FP1).
fn dropped_at(info: &ResolutionInfo, coercion: &Expr) -> Option<Span> {
    // A coercion that drops no implied bound carries no pending obligation:
    // the pointer call then uses the target's contract as a direct call would
    // (requirement 9), and the dependency is not marked `through_pointer`.
    info.pointer_coercions
        .get(&coercion.span.id)
        .filter(|c| !c.dropped.is_empty())
        .map(|_| coercion.span.clone())
}

impl Forward<'_> {
    /// `arg` borrows storage owned by a local of this body: a place rooted at an
    /// owned local through fields and `Box` dereferences only.
    fn owned_borrow(&self, arg: &Expr) -> bool {
        let Some(owned) = &self.owned else { return false };
        let arg = strip_resolve(arg);
        let p = match &arg.x {
            ExprX::ReadPlace(p, k) if matches!(self.info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)) => p,
            ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => p,
            _ => return false,
        };
        let mut p = p;
        loop {
            match &p.x {
                PlaceX::Local(v) => return owned.contains(v),
                PlaceX::Field(_, b) | PlaceX::DerefValue(ValueDeref::Box, _, b) => p = b,
                // A reborrow `&*t` of a temporary borrow `t` of an owned place.
                PlaceX::DerefValue(ValueDeref::Shared, _, q) | PlaceX::DerefMut(q)
                    if let PlaceX::Temporary(inner) = &q.x => return self.owned_borrow(inner),
                _ => return false,
            }
        }
    }

    fn load(&mut self, p: &Place) -> Option<Value> {
        match &p.x {
            PlaceX::Local(v) => self.locals.get(v)?.clone(),
            PlaceX::Temporary(e) => self.value(e),
            PlaceX::DerefValue(ValueDeref::Shared, _, operand) => match self.load(operand)? {
                Value::LocalAddress(v) => Some(*v),
                // Loading a reference stored inside a pointee can change its lender.
                Value::Reference { .. } | Value::Freed { .. } => None,
            },
            _ => None,
        }
    }

    fn borrow(&mut self, p: &Place) -> Option<Value> {
        match &p.x {
            PlaceX::DerefValue(ValueDeref::Shared, _, operand) => self.load(operand),
            PlaceX::Field(field, base) => {
                self.borrow(base)?.project(std::slice::from_ref(&field.field))
            }
            PlaceX::Local(_) | PlaceX::Temporary(_) => {
                Some(Value::LocalAddress(Box::new(self.load(p)?)))
            }
            _ => None,
        }
    }

    fn value(&mut self, e: &Expr) -> Option<Value> {
        match &e.x {
            ExprX::ReadPlace(p, k) => match self.info.read_kind_finals.get(&k.id)? {
                ReadKind::ImmutBor => self.borrow(p),
                ReadKind::Copy => self.load(p),
                // Moving a mutable reference out of a local keeps its target.
                ReadKind::Move(_) if matches!(&p.x, PlaceX::Local(_)) && matches!(&*p.typ, TypX::MutRef(_)) => {
                    self.load(p)
                }
                _ => None,
            },
            // An implicit reborrow `&mut *r` of a mutable reference local.
            ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => match &p.x {
                PlaceX::DerefMut(operand)
                    if matches!(&operand.x, PlaceX::Local(_)) && matches!(&*operand.typ, TypX::MutRef(_)) =>
                {
                    self.load(operand)
                }
                _ => None,
            },
            ExprX::Block(stmts, Some(tail)) => {
                for stmt in stmts.iter() {
                    self.statement(stmt)?;
                }
                self.value(tail)
            }
            ExprX::Ghost { alloc_wrapper: true, tracked: true, expr } => self.value(expr),
            ExprX::Unary(
                UnaryOp::CoerceMode {
                    from_mode: Mode::Proof,
                    to_mode: Mode::Proof,
                    kind: ModeCoercion::Field,
                    ..
                },
                arg,
            ) if matches!(&*arg.typ, TypX::Decorate(
                TypDecoration::Ref, _, inner) if matches!(&**inner, TypX::Decorate(TypDecoration::Tracked, ..))
            ) =>
            {
                self.value(arg)
            }
            ExprX::Call {
                target: CallTarget::Fun(CallTargetKind::Static, fun, ..), args, ..
            } if **fun == *crate::def::nonstatic_call_fun(false) => {
                // exec_nonstatic_call(f, (a0, .., an)): a call through a function pointer.
                // Only a pointer whose target is a known item has a contract to apply.
                let [callee, packed] = args.as_slice() else { return None };
                let direct = |c: &Expr| {
                    let (fun, coercion) = coerced_fn_item(c)?;
                    Some((fun.clone(), dropped_at(self.info, coercion)))
                };
                let (target, coercion) = match &callee.x {
                    ExprX::ReadPlace(p, _) => match &p.x {
                        PlaceX::Local(v) => self.fn_targets.get(v)?.clone(),
                        _ => direct(callee)?,
                    },
                    _ => direct(callee)?,
                };
                // The result's origin comes from the target's proved contract
                // (requirement 8): the dependency derived from the target's body
                // or written and verified by its author. The mapped lifetime
                // condition stays a residual of the coercion and never supplies
                // the origin. A recorded coercion marks the dependency
                // `through_pointer`, so callers treat it as a pending obligation.
                let edge;
                let tdep = self.contracts.get(&target)?.retained.as_ref()?;
                let dep = match &coercion {
                    Some(at) => {
                        edge = LoanDependency {
                            parameter: tdep.parameter,
                            fields: tdep.fields.clone(),
                            trusted: tdep.trusted,
                            through_pointer: Some(at.clone()),
                        };
                        &edge
                    }
                    None => tdep,
                };
                let ExprX::Ctor(_, _, binders, None) = &strip_resolve(packed).x else { return None };
                let field = crate::def::positional_field_ident(dep.parameter);
                let arg = &binders.iter().find(|b| b.name == field)?.a;
                if let Some(through) = &dep.through_pointer && self.owned_borrow(arg) {
                    return Some(Value::Freed { lender: arg.span.clone(), through: through.clone(), calls: vec![e.span.id] });
                }
                let arg = self.value(arg)?;
                retain(arg, dep, e, coercion.as_ref())
            }
            ExprX::Call {
                target: CallTarget::Fun(CallTargetKind::Static, fun, ..), args, ..
            } => {
                let sig = self.contracts.get(fun)?;
                if sig.container_transfer == Some(LoanContainerTransfer::InitializedPayload) {
                    let [receiver] = args.as_slice() else { return None };
                    // The initialized type has different nominal field paths.
                    // We can forward an already identified token without
                    // interpreting a payload field as a field of MaybeUninit.
                    let reference = self.value(receiver)?;
                    return matches!(reference, Value::Reference { inline: false, .. })
                        .then_some(reference);
                }
                if let (Some(lender), Some(through)) = (&sig.freed_lender, &sig.freed_through) {
                    return Some(Value::Freed { lender: lender.clone(), through: through.clone(), calls: vec![e.span.id] });
                }
                let dep = sig.retained.as_ref()?;
                if let Some(through) = &dep.through_pointer && self.owned_borrow(args.get(dep.parameter)?) {
                    let lender = args[dep.parameter].span.clone();
                    return Some(Value::Freed { lender, through: through.clone(), calls: vec![e.span.id] });
                }
                let arg = self.value(args.get(dep.parameter)?)?;
                retain(arg, dep, e, None)
            }
            _ => None,
        }
    }

    fn statement(&mut self, s: &Stmt) -> Option<()> {
        match &s.x {
            StmtX::Expr(e) => self.effect(e),
            StmtX::Decl { pattern, init, els: None, .. } => {
                let PatternX::Var(b) = &pattern.x else { return None };
                if b.user_mut != Some(true)
                    && matches!(b.by_ref, ByRef::No)
                    && let Some(PlaceX::Temporary(e)) = init.as_ref().map(|p| &p.x)
                    && let Some((fun, coercion)) = coerced_fn_item(e)
                {
                    let dropped = dropped_at(self.info, coercion);
                    self.fn_targets.insert(b.name.clone(), (fun.clone(), dropped));
                    return self.locals.insert(b.name.clone(), None).is_none().then_some(());
                }
                // A copy of a pointer local designates the same item (rule FP5).
                if b.user_mut != Some(true)
                    && matches!(b.by_ref, ByRef::No)
                    && let Some(PlaceX::Local(v)) = init.as_ref().map(|p| &p.x)
                    && let Some(target) = self.fn_targets.get(v).cloned()
                {
                    self.fn_targets.insert(b.name.clone(), target);
                    return self.locals.insert(b.name.clone(), None).is_none().then_some(());
                }
                if let Some(owned) = &mut self.owned
                    && matches!(b.by_ref, ByRef::No)
                    && !is_borrowed_resource_type(&b.typ)
                {
                    // An owned local: its storage is freed at return. Its
                    // initializer cannot produce a reference that escapes.
                    owned.insert(b.name.clone());
                    return self.locals.insert(b.name.clone(), None).is_none().then_some(());
                }
                if b.user_mut == Some(true)
                    || !matches!(b.by_ref, ByRef::No)
                    || !is_borrowed_resource_type(&b.typ)
                {
                    return None;
                }
                let v = match init {
                    Some(p) => Some(self.load(p)?),
                    None => None,
                };
                self.locals.insert(b.name.clone(), v).is_none().then_some(())
            }
            _ => None,
        }
    }

    fn effect(&mut self, e: &Expr) -> Option<()> {
        match &e.x {
            // Resolution inference inserts this spec observation when the
            // local slot is initialized. It does not consume the lender.
            ExprX::AssertAssume { is_assume: true, expr, .. }
                if matches!(&expr.x, ExprX::UnaryOpr(UnaryOpr::HasResolved(_), operand)
                    if matches!(&operand.x, ExprX::ReadPlace(p, k)
                        if matches!(p.x, PlaceX::Local(_)) && matches!(k.preliminary_kind, ReadKind::Spec)))
                => Some(()),
            ExprX::AssertAssumeUserDefinedTypeInvariant { .. } => Some(()),
            ExprX::Ghost { alloc_wrapper: false, expr, .. } => self.effect(expr),
            ExprX::Block(stmts, tail) => {
                for s in stmts.iter() {
                    self.statement(s)?;
                }
                match tail {
                    Some(e) => self.effect(e),
                    None => Some(()),
                }
            }
            ExprX::Assign { place, rhs, op: None, .. } => {
                let PlaceX::Local(name) = &place.x else { return None };
                let value = self.value(rhs)?;
                let slot = self.locals.get_mut(name)?;
                if slot.is_some() {
                    return None;
                }
                *slot = Some(value);
                Some(())
            }
            _ => None,
        }
    }
}

/// The derived dependency and the pointer-dependent calls on the return path.
pub(super) fn dependency(
    f: &Function,
    info: &ResolutionInfo,
    contracts: &Contracts,
) -> Option<(LoanDependency, Vec<AstId>)> {
    let body = f.x.body.as_ref()?;
    // An early return in any operand can bypass the tail contract.
    crate::ast_visitor::expr_visitor_check(body, &mut |_, e| match e.x {
        ExprX::Return(_) => Err(()),
        _ => Ok(()),
    })
    .ok()?;
    let mut fields = vec![];
    if let Some(root) = super::returned_projection(body, &mut fields, info)
        && let Some(parameter) = f.x.params.iter().position(|p| {
            p.x.mode == Mode::Proof && p.x.name == *root && is_borrowed_resource_type(&p.x.typ)
        })
    {
        return Some((LoanDependency { parameter, fields, trusted: false, through_pointer: None }, vec![]));
    }
    let locals = f
        .x
        .params
        .iter()
        .enumerate()
        .filter(|(_, p)| is_borrowed_resource_type(&p.x.typ))
        .map(|(parameter, p)| {
            let v = Value::Reference { parameter, fields: vec![], inline: true, through: None, calls: vec![] };
            (p.x.name.clone(), Some(v))
        })
        .collect();
    let mut forward = Forward { info, contracts, locals, fn_targets: HashMap::new(), owned: None };
    match forward.value(body)? {
        Value::Reference { parameter, fields, inline: false, through, calls } => {
            Some((LoanDependency { parameter, fields, trusted: false, through_pointer: through }, calls))
        }
        // The body returns a reference parameter itself (`fn f<'a>(x: &'a T) -> &'a T { x }`,
        // or `{ val }` in rust#25860's lifetime_translator). The result designates exactly
        // what the argument designates, whatever lifetimes the signature states.
        Value::Reference { parameter, fields, inline: true, through: None, .. } if fields.is_empty() => {
            Some((LoanDependency { parameter, fields, trusted: false, through_pointer: None }, vec![]))
        }
        _ => None,
    }
}

/// Rule FP, checker B: the body returns `Value::Freed` (see there): the borrowed
/// local, the coercion, and the calls on the returned path.
pub(super) fn freed(
    f: &Function,
    info: &ResolutionInfo,
    contracts: &Contracts,
) -> Option<(Span, Span, Vec<AstId>)> {
    let body = f.x.body.as_ref()?;
    crate::ast_visitor::expr_visitor_check(body, &mut |_, e| match e.x {
        ExprX::Return(_) => Err(()),
        _ => Ok(()),
    })
    .ok()?;
    let locals = f.x.params.iter().map(|p| (p.x.name.clone(), None)).collect();
    let mut forward = Forward { info, contracts, locals, fn_targets: HashMap::new(), owned: Some(HashSet::new()) };
    match forward.value(body)? {
        Value::Freed { lender, through, calls } => Some((lender, through, calls)),
        _ => None,
    }
}

/// Publish only chains grounded in a primitive or a checked projection. A
/// recursive cycle without an independently established lender stays unknown.
pub fn record(
    functions: &mut [Function],
    infos: &HashMap<Fun, Arc<ResolutionInfo>>,
    imported: &[Krate],
) {
    let mut contracts: Contracts = imported
        .iter()
        .flat_map(|k| &k.functions)
        .chain(functions.iter())
        .filter_map(|f| Some((f.x.name.clone(), f.x.attrs.loan_signature.clone()?)))
        .collect();
    let mut pending: Vec<_> = functions
        .iter_mut()
        .filter(|f| {
            matches!(&f.x.kind, FunctionKind::Static)
                && f.x.mode != Mode::Spec
                && is_borrowed_resource_type(&f.x.outer_ret.x.typ)
                && f.x.attrs.loan_signature.as_ref().is_some_and(|s| s.retained.is_none())
                && infos.contains_key(&f.x.name)
        })
        .collect();
    loop {
        let count = pending.len();
        pending.retain_mut(|f| {
            let name = f.x.name.clone();
            let derived = dependency(f, &infos[&f.x.name], &contracts);
            let freed = if derived.is_none() { freed(f, &infos[&f.x.name], &contracts) } else { None };
            if derived.is_none() && freed.is_none() { return true }
            let attrs = Arc::make_mut(&mut Arc::make_mut(f).x.attrs);
            let sig = Arc::make_mut(attrs.loan_signature.as_mut().unwrap());
            if let Some((dep, _)) = derived {
                sig.retained = Some(dep);
            } else if let Some((lender, through, _)) = freed {
                sig.freed_lender = Some(lender);
                sig.freed_through = Some(through);
            }
            let sig = attrs.loan_signature.as_mut().unwrap();
            contracts.insert(name, sig.clone());
            false
        });
        if pending.len() == count {
            return;
        }
    }
}
