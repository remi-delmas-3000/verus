//! The ghost component of a returned reference. For a tracked place that can
//! reach a reference, remember its generation when borrowed. Copies preserve
//! that generation. A move, replacement or end of storage invalidates it.
mod map_entries;
use super::{is_borrowed_resource_type, owned_fields, ownership_bindings, projected_local};
use crate::ast::*;
use crate::ast_util::{bool_typ, int_typ, mk_block, mk_eq, mk_int_lit_from_usize, unit_typ};
use crate::ast_visitor::{
    VisitorControlFlow, VisitorScopeMap, expr_visitor_walk, map_expr_visitor_env,
};
use crate::def::Spanned;
use crate::messages::{Span, error};
use crate::resolution_inference::ResolutionInfo;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Owner {
    local: VarIdent,
    fields: Vec<Ident>,
    /// A validity condition for a borrowed map slot, in addition to ownership.
    entry: bool,
}

#[derive(Clone)]
enum Source {
    /// Origin is not specified by the available contract.
    Unknown,
    /// This value has no local tracked lender (an owned exec borrow or None).
    Independent,
    Borrow(Owner),
    Copy(VarIdent),
}

struct Inputs<'a> {
    owners: BTreeMap<VarIdent, Typ>,
    params: &'a [Param],
    temporaries: HashMap<VarIdent, Vec<Ident>>,
    optional_locals: HashSet<VarIdent>,
    signatures: &'a HashMap<Fun, LoanDependency>,
    transfers: &'a HashMap<Fun, LoanContainerTransfer>,
    map_entries: map_entries::MapEntries,
    map_references: HashSet<VarIdent>,
    shared_operands: &'a HashMap<Fun, Vec<usize>>,
    recheck: HashMap<crate::messages::AstId, Vec<(usize, Span, VarIdent)>>,
    /// Rule FP, checker B: a call through a function pointer whose coercion carries the
    /// condition `'u: 'l`, with `'u` at argument `i`, retains its argument `i` (tuple field).
    pointer_calls: &'a HashMap<crate::messages::AstId, LoanDependency>,
    model: &'a super::physical::Model,
    info: &'a ResolutionInfo,
}

/// Operand `i` of `exec_nonstatic_call(f, (a0, .., an))`, below resolution's wrapper.
pub(super) fn pointer_operand(packed: &Expr, i: usize) -> Option<&Expr> {
    let mut packed = packed;
    while let ExprX::EvalAndResolve(inner, _) = &packed.x { packed = inner; }
    let ExprX::Ctor(_, _, binders, None) = &packed.x else { return None };
    let field = crate::def::positional_field_ident(i);
    Some(&binders.iter().find(|b| b.name == field)?.a)
}

fn replace_pointer_operand(packed: &Expr, i: usize, value: Expr) -> Expr {
    match &packed.x {
        ExprX::EvalAndResolve(inner, r) => {
            packed.new_x(ExprX::EvalAndResolve(replace_pointer_operand(inner, i, value), r.clone()))
        }
        ExprX::Ctor(dt, variant, binders, None) => {
            let field = crate::def::positional_field_ident(i);
            let binders = binders.iter().map(|b| if b.name == field {
                Arc::new(air::ast::BinderX { name: b.name.clone(), a: value.clone() })
            } else { b.clone() }).collect();
            packed.new_x(ExprX::Ctor(dt.clone(), variant.clone(), Arc::new(binders), None))
        }
        _ => unreachable!("pointer_operand accepted the operand"),
    }
}

pub(super) fn resolved_callee(target: &CallTarget) -> Option<&Fun> {
    match target {
        CallTarget::Fun(CallTargetKind::Static, fun, ..) => Some(fun),
        CallTarget::Fun(CallTargetKind::DynamicResolved { resolved, .. }, ..) => Some(resolved),
        _ => None,
    }
}

/// A source-level &place can acquire another shared reborrow at a call.
/// Only unwrap that adjustment when its temporary is itself a shared borrow.
fn shared_place<'a>(e: &'a Expr, info: &ResolutionInfo) -> Option<&'a Place> {
    let ExprX::ReadPlace(p, k) = &e.x else { return None };
    if !matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)) {
        return None;
    }
    if let PlaceX::DerefValue(ValueDeref::Shared, _, operand) = &p.x
        && let PlaceX::Temporary(inner) = &operand.x
    {
        return shared_place(inner, info);
    }
    Some(p)
}

/// The trusted Vec operation is available for custom allocators too. Restrict
/// independent ownership here to the standard allocator and plain elements.
fn global_vec_element(typ: &Typ) -> Option<&Typ> {
    let TypX::Datatype(Dt::Path(vec), args, _) = &**typ else { return None };
    let [elem, alloc] = args.as_slice() else { return None };
    let TypX::Datatype(Dt::Path(global), _, _) = &**alloc else { return None };
    (is_std_type(vec, CrateId::Alloc, "vec", "Vec") && is_std_type(global, CrateId::Alloc, "alloc", "Global")).then_some(elem)
}

pub(super) fn is_std_type(path: &Path, krate: CrateId, module: &str, name: &str) -> bool {
    path.krate == krate && matches!(path.segments.as_slice(),
        [Segment::T(m, 0), Segment::T(n, 0)] if m.as_str() == module && n.as_str() == name)
}

pub(super) fn owns_tracked(typ: &Typ, types: &HashMap<Dt, Datatype>, path: &mut HashSet<Dt>) -> bool {
    match &**typ {
        TypX::Decorate(TypDecoration::Tracked, ..) => true,
        TypX::Datatype(Dt::Tuple(_), args, _) => args.iter().any(|a| owns_tracked(a, types, path)),
        TypX::Datatype(dt, args, _) => {
            let Some(decl) = types.get(dt) else { return false };
            if !path.insert(dt.clone()) {
                return false;
            }
            let has_token = decl.x.variants.iter().any(|v| v.fields.iter().any(|field| {
                field.a.1 == Mode::Proof || (field.a.1 == Mode::Exec && owns_tracked(
                    &crate::sst_util::subst_typ_for_datatype(&decl.x.typ_params, args, &field.a.0),
                    types, path))
            }));
            path.remove(dt);
            has_token
        }
        _ => false,
    }
}

impl Inputs<'_> {
    fn fresh(&mut self, projection: Vec<Ident>) -> VarIdent {
        let name = VarIdent(
            Arc::new(format!("loan_result%{}", self.temporaries.len())),
            VarIdentDisambiguate::AirLocal,
        );
        self.temporaries.insert(name.clone(), projection);
        name
    }

    fn source_at_binding(&self, v: &VarIdent, mut source: Option<Source>) -> Option<Source> {
        if let Some(Source::Borrow(ref mut owner)) = source
            && !owner.entry && let Some(fields) = self.temporaries.get(v)
        {
            owner.fields.extend_from_slice(fields);
        }
        source
    }

    fn add_local(&mut self, name: &VarIdent, typ: &Typ, mode: Mode, types: &HashMap<Dt, Datatype>) {
        // A borrow through a strong Arc carrying a tracked resource retains
        // the originating handle. Moving that handle expires this dependency.
        // Clones have separate handle lifetimes; they do not own copies of
        // the resources inside the shared allocation.
        let owner_type = match &**typ {
            TypX::Decorate(TypDecoration::Arc, _, pointee) => pointee,
            _ => typ,
        };
        if mode != Mode::Spec
            && !is_borrowed_resource_type(typ)
            && (mode == Mode::Proof || owns_tracked(owner_type, types, &mut HashSet::new()))
        {
            self.owners.insert(name.clone(), typ.clone());
        }
    }

    fn place(&self, p: &Place) -> Option<Source> {
        match &p.x {
            PlaceX::Temporary(e) => self.expr(e),
            PlaceX::WithExpr(_, p)
            | PlaceX::ModeUnwrap(p, ModeWrapperMode::Proof)
            | PlaceX::DerefValue(ValueDeref::Shared, _, p)
            | PlaceX::DerefMut(p) => self.place(p),
            PlaceX::Local(v) if is_borrowed_resource_type(&p.typ) => Some(Source::Copy(v.clone())),
            _ => {
                let mut fields = vec![];
                let root = projected_local(p, &mut fields)?;
                self.owners.get(root)?;
                Some(Source::Borrow(Owner { local: root.clone(), fields, entry: false }))
            }
        }
    }

    /// Borrowing an inline field through a reference keeps the dependency of
    /// the reference to its containing storage. Loading a reference stored in
    /// that field is a different operation and needs the stored value's tag.
    fn borrow_place(&self, p: &Place) -> Option<Source> {
        if let Some(src) = self.place(p) {
            return Some(src);
        }
        if let PlaceX::Local(v) = &p.x
            && (matches!(&*p.typ, TypX::Bool | TypX::Int(_))
                || global_vec_element(&p.typ).is_some_and(|t| self.model.plain_value(t)))
            && self.info.var_modes.get(v).copied().or_else(|| {
                let p = &self.params.iter().find(|p| p.x.name == *v)?.x;
                Some(p.unwrapped_info.as_ref().map_or(p.mode, |(mode, _)| *mode))
            }) == Some(Mode::Exec)
        {
            return Some(Source::Independent);
        }
        let mut base = p;
        while let PlaceX::Field(_, parent) = &base.x {
            base = parent;
        }
        match &base.x {
            PlaceX::DerefMut(pointer) | PlaceX::DerefValue(ValueDeref::Shared, _, pointer) => {
                self.place(pointer)
            }
            _ => None,
        }
    }

    fn plain_option(&self, typ: &Typ) -> bool {
        let TypX::Datatype(Dt::Path(path), args, _) = &**typ else { return false };
        let [payload] = args.as_slice() else { return false };
        is_std_type(path, CrateId::Core, "option", "Option") && matches!(&**payload,
            TypX::Decorate(TypDecoration::Ref, _, elem) if self.model.plain_value(elem))
    }

    /// Copying an Option carries its payload's lender. Borrowing an Option
    /// borrows the container's storage, handled separately by borrow_place.
    fn value_place(&self, p: &Place) -> Option<Source> {
        if !self.plain_option(&p.typ) {
            return self.place(p);
        }
        match &p.x {
            PlaceX::Local(v) if self.optional_locals.contains(v) => Some(Source::Copy(v.clone())),
            PlaceX::Temporary(e) => self.expr(e),
            PlaceX::WithExpr(_, place) => self.value_place(place),
            _ => None,
        }
    }

    fn may_carry_entry(&self, expr: &Expr) -> bool {
        if self.map_entries.borrows.is_empty() { return false; }
        match self.expr(expr) {
            Some(Source::Borrow(owner)) => owner.entry,
            Some(Source::Copy(local)) => self.map_references.contains(&local),
            _ => match &expr.x {
                ExprX::If(_, a, Some(b)) => self.may_carry_entry(a) || self.may_carry_entry(b),
                ExprX::Match(_, arms, _) => arms.iter().any(|a| self.may_carry_entry(&a.x.body)),
                _ => false,
            }
        }
    }

    fn expr(&self, e: &Expr) -> Option<Source> {
        match &e.x {
            ExprX::Var(v) if is_borrowed_resource_type(&e.typ) || self.optional_locals.contains(v) => Some(Source::Copy(v.clone())),
            ExprX::Ctor(_, variant, fields, None) if self.plain_option(&e.typ) => {
                match (variant.as_str(), fields.as_slice()) {
                    ("None", []) => Some(Source::Independent),
                    ("Some", [value]) => self.expr(&value.a),
                    _ => None,
                }
            }
            ExprX::Ghost { expr, .. }
            | ExprX::EvalAndResolve(expr, _)
            | ExprX::Unary(UnaryOp::CoerceMode { .. }, expr)
            | ExprX::Block(_, Some(expr)) => self.expr(expr),
            ExprX::ReadPlace(p, rk)
                if matches!(self.info.read_kind_finals.get(&rk.id), Some(ReadKind::ImmutBor)) =>
            {
                self.borrow_place(p)
            }
            ExprX::ReadPlace(p, rk)
                if matches!(
                    self.info.read_kind_finals.get(&rk.id),
                    Some(ReadKind::Copy | ReadKind::Move(_))
                ) =>
            {
                self.value_place(p)
            }
            ExprX::BorrowMut(p) | ExprX::BorrowMutTracked(p) | ExprX::TwoPhaseBorrowMut(p) => {
                self.borrow_place(p)
            }
            ExprX::Call { args, .. } if let Some(dep) = self.pointer_calls.get(&e.span.id) => {
                let arg = pointer_operand(args.get(1)?, dep.parameter)?;
                let mut src = self.expr(arg)?;
                if let Source::Borrow(ref mut owner) = src && !owner.entry {
                    owner.fields.extend_from_slice(&dep.fields);
                }
                Some(src)
            }
            ExprX::Call { target, args, .. } => {
                let name = resolved_callee(target)?;
                if let Some(kind) = self.transfers.get(name) {
                    if kind.is_tracked_map() {
                        return self.map_entries.borrows.get(&e.span.id).cloned().map(Source::Borrow);
                    }
                    let [arg] = args.as_slice() else { return None };
                    return match kind {
                        LoanContainerTransfer::TrackedMapBorrow | LoanContainerTransfer::TrackedMapInsert
                        | LoanContainerTransfer::TrackedMapRemove => unreachable!(),
                        LoanContainerTransfer::InitializedPayload => self.expr(arg),
                        LoanContainerTransfer::OptionPayload if self.plain_option(&arg.typ) => self.expr(arg),
                        LoanContainerTransfer::OptionPayload => None,
                        LoanContainerTransfer::VecSlice => {
                            let mut receiver = &arg.typ;
                            while let TypX::Decorate(TypDecoration::Ref, _, inner) = &**receiver {
                                receiver = inner;
                            }
                            let elem = global_vec_element(receiver)?;
                            if self.model.plain_value(elem) { self.expr(arg) } else { None }
                        }
                        // The receiver can have an extra shared decoration at
                        // an implicit reborrow. Inspect the result's payload.
                        LoanContainerTransfer::SliceElement if self.plain_option(&e.typ) => self.expr(arg),
                        LoanContainerTransfer::SliceElement => None,
                    };
                }
                let CallTarget::Fun(CallTargetKind::Static, _, ..) = target else { return None };
                let dep = self.signatures.get(name)?;
                let mut src = self.expr(args.get(dep.parameter)?)?;
                if let Source::Borrow(ref mut owner) = src && !owner.entry {
                    owner.fields.extend_from_slice(&dep.fields);
                }
                Some(src)
            }
            _ => None,
        }
    }
}

fn temp_binding(span: &Span, name: &VarIdent, typ: &Typ, init: Option<Expr>) -> Stmt {
    Spanned::new(
        span.clone(),
        StmtX::Decl {
            pattern: PatternX::simple_var(name.clone(), span, typ),
            mode: None,
            init: init.map(PlaceX::spec_temporary),
            els: None,
            assert_irrefutable: false,
        },
    )
}

fn remember_value(input: &mut Inputs, value: &Expr, fields: Vec<Ident>) -> (Expr, VarIdent) {
    let name = input.fresh(fields);
    let decl = temp_binding(&value.span, &name, &value.typ, Some(value.clone()));
    let value = mk_block(
        &value.span,
        vec![decl],
        Some(SpannedTyped::new(&value.span, &value.typ, ExprX::Var(name.clone()))),
    );
    (value, name)
}

fn assign_result(name: &VarIdent, rhs: &Expr) -> Expr {
    let place = SpannedTyped::new(&rhs.span, &rhs.typ, PlaceX::Local(name.clone()));
    SpannedTyped::new(
        &rhs.span,
        &unit_typ(),
        ExprX::Assign { place, rhs: rhs.clone(), op: None, typ: rhs.typ.clone(), resolve: false },
    )
}

/// Give control-flow joins and call operands their own value and shadow.
/// This executes each condition once and samples a retained argument before
/// evaluation of subsequent call arguments.
fn name_results(body: &Expr, input: &mut Inputs) -> Result<Expr, VirErr> {
    map_expr_visitor_env(
        body,
        &mut VisitorScopeMap::new(),
        input,
        &|input, _, e| {
            let span = &e.span;
            if let ExprX::Call { target, args, post_args, body } = &e.x
                && let Some(dep) = input.pointer_calls.get(&span.id).cloned()
                && let Some(arg) = args.get(1).and_then(|packed| pointer_operand(packed, dep.parameter))
                && input.expr(arg).is_some()
            {
                if matches!(&arg.x, ExprX::TwoPhaseBorrowMut(_)) {
                    return Err(error(span, "loan analysis: a retained two-phase call operand needs a tag at reservation"));
                }
                let at = arg.span.clone();
                let (value, captured) = remember_value(input, arg, dep.fields.clone());
                let mut values = args.clone();
                Arc::make_mut(&mut values)[1] = replace_pointer_operand(&args[1], dep.parameter, value);
                input.recheck.insert(span.id, vec![(dep.parameter, at, captured)]);
                return Ok(e.new_x(ExprX::Call { target: target.clone(), args: values,
                    post_args: post_args.clone(), body: body.clone() }));
            }
            if let ExprX::Call { target, args, post_args, body } = &e.x
                && let Some(fun) = resolved_callee(target)
            {
                let dep = match target {
                    CallTarget::Fun(CallTargetKind::Static, _, ..) => input.signatures.get(fun).cloned(),
                    _ => None,
                };
                let mut values = args.clone();
                let mut checks = vec![];
                for (i, arg) in args.iter().enumerate() {
                    let retained = dep.as_ref().filter(|dep| dep.parameter == i);
                    let entry = input.may_carry_entry(arg)
                        && input.shared_operands.get(fun).is_some_and(|slots| slots.contains(&i));
                    if (retained.is_none() && !entry) || input.expr(arg).is_none() { continue; }
                    // A two-phase borrow is reserved before the other operands are
                    // evaluated and activated at the call. Sampling it early is
                    // the same as sampling it at activation only when no other
                    // operand is evaluated in between.
                    if matches!(&arg.x, ExprX::TwoPhaseBorrowMut(_)) && args.len() != 1 {
                        return Err(error(span, "loan analysis: a retained two-phase call operand needs a tag at reservation"));
                    }
                    let fields = retained.map_or_else(Vec::new, |dep| dep.fields.clone());
                    // Lowering accepts a two-phase borrow only as a call operand.
                    let plain;
                    let arg = match &arg.x {
                        ExprX::TwoPhaseBorrowMut(p) => { plain = arg.new_x(ExprX::BorrowMut(p.clone())); &plain }
                        _ => arg,
                    };
                    let (value, captured) = remember_value(input, arg, fields);
                    if entry { input.map_references.insert(captured.clone()); }
                    checks.push((i, arg.span.clone(), captured));
                    Arc::make_mut(&mut values)[i] = value;
                }
                if !checks.is_empty() {
                    input.recheck.insert(span.id, checks);
                    return Ok(e.new_x(ExprX::Call { target: target.clone(), args: values,
                        post_args: post_args.clone(), body: body.clone() }));
                }
            }
            let optional = input.plain_option(&e.typ);
            if (!optional && !is_borrowed_resource_type(&e.typ))
                || input.info.retained_joins.get(&span.id) != Some(&true)
            {
                return Ok(e.clone());
            }
            let (name, branches) = match &e.x {
                ExprX::If(cond, yes, Some(no))
                    if input.expr(yes).is_some() || input.expr(no).is_some() =>
                {
                    let v = input.fresh(vec![]);
                    let branches = ExprX::If(
                        cond.clone(),
                        assign_result(&v, yes),
                        Some(assign_result(&v, no)),
                    );
                    (v, branches)
                }
                ExprX::Match(scrutinee, arms, irrefutable)
                    if arms.iter().any(|a| input.expr(&a.x.body).is_some()) =>
                {
                    let v = input.fresh(vec![]);
                    let mapped = arms
                        .iter()
                        .map(|arm| {
                            Spanned::new(
                                arm.span.clone(),
                                ArmX { body: assign_result(&v, &arm.x.body), ..arm.x.clone() },
                            )
                        })
                        .collect();
                    (v, ExprX::Match(scrutinee.clone(), Arc::new(mapped), *irrefutable))
                }
                _ => return Ok(e.clone()),
            };
            if input.may_carry_entry(e) { input.map_references.insert(name.clone()); }
            if optional {
                input.optional_locals.insert(name.clone());
            }
            let decl = temp_binding(span, &name, &e.typ, None);
            let choose = Spanned::new(
                span.clone(),
                StmtX::Expr(SpannedTyped::new(span, &unit_typ(), branches)),
            );
            Ok(mk_block(
                span,
                vec![decl, choose],
                Some(SpannedTyped::new(span, &e.typ, ExprX::Var(name))),
            ))
        },
        &|_, _, s| Ok(vec![s.clone()]),
        &|_, t| Ok(t.clone()),
        &|_, _, p| Ok(p.clone()),
        &|_, _, p| Ok(p.clone()),
    )
}

fn number(span: &Span, v: &VarIdent) -> Expr {
    SpannedTyped::new(span, &int_typ(), ExprX::Var(v.clone()))
}

fn write(span: &Span, var: &VarIdent, rhs: Expr) -> Stmt {
    let typ = int_typ();
    let place = SpannedTyped::new(span, &typ, PlaceX::Local(var.clone()));
    let e = ExprX::Assign { place, rhs, op: None, typ, resolve: false };
    Spanned::new(span.clone(), StmtX::Expr(SpannedTyped::new(span, &unit_typ(), e)))
}

fn declare(span: &Span, var: &VarIdent, n: usize) -> Stmt {
    let typ = int_typ();
    let pattern = PatternX::Var(PatternBinding {
        name: var.clone(),
        user_mut: Some(true),
        by_ref: ByRef::No,
        typ: typ.clone(),
        copy: true,
        move_exec_to_proof_okay: MoveExecToProofOkay::Yes,
    });
    Spanned::new(
        span.clone(),
        StmtX::Decl {
            pattern: SpannedTyped::new(span, &typ, pattern),
            mode: Some((Mode::Spec, DeclProph::Default)),
            init: Some(PlaceX::spec_temporary(mk_int_lit_from_usize(span, n))),
            els: None,
            assert_irrefutable: false,
        },
    )
}

struct Shadows {
    generations: BTreeMap<Owner, VarIdent>,
    unknown: BTreeMap<VarIdent, VarIdent>,
    references: BTreeMap<VarIdent, BTreeMap<Owner, VarIdent>>,
    /// A strong handle is a sufficient witness that its allocation still exists.
    /// Function arguments stay in scope for the entire body.
    arc_handles: BTreeMap<VarIdent, bool>,
}

impl Shadows {
    fn build(edges: &[(VarIdent, Source)], input: &Inputs, types: &HashMap<Dt, Datatype>) -> Self {
        let mut dependencies: BTreeMap<VarIdent, BTreeSet<Owner>> = BTreeMap::new();
        for (target, src) in edges {
            if let Source::Borrow(root) = src {
                if root.entry {
                    dependencies.entry(target.clone()).or_default().insert(root.clone());
                }
                let mut leaves = vec![];
                owned_fields(
                    types,
                    &input.owners[&root.local],
                    true,
                    &mut vec![],
                    &mut HashSet::new(),
                    &mut leaves,
                );
                for fields in leaves
                    .into_iter()
                    .filter(|f| f.starts_with(&root.fields) || root.fields.starts_with(f))
                {
                    dependencies
                        .entry(target.clone())
                        .or_default()
                        .insert(Owner { local: root.local.clone(), fields, entry: false });
                }
            }
        }
        let mut unknown = edges
            .iter()
            .filter_map(|(v, src)| matches!(src, Source::Unknown).then_some(v.clone()))
            .collect::<BTreeSet<_>>();
        // Control flow decides which origin is carried at runtime. This set only
        // determines which shadow locals need storage, including at loop backedges.
        loop {
            let mut changed = false;
            for (target, src) in edges {
                if let Source::Copy(source) = src
                    && unknown.contains(source)
                {
                    changed |= unknown.insert(target.clone());
                }
                if let Source::Copy(source) = src
                    && let Some(origins) = dependencies.get(source).cloned()
                {
                    let dst = dependencies.entry(target.clone()).or_default();
                    let size = dst.len();
                    dst.extend(origins);
                    changed |= size != dst.len();
                }
            }
            if !changed {
                break;
            }
        }
        let owners: BTreeSet<_> = dependencies.values().flatten().cloned().collect();
        let mut generations = BTreeMap::new();
        let mut slots = BTreeMap::new();
        for (i, owner) in owners.into_iter().enumerate() {
            let v = VarIdent(Arc::new(format!("loan_generation%{i}")), owner.local.1.clone());
            generations.insert(owner.clone(), v);
            for (r, sources) in &dependencies {
                if sources.contains(&owner) {
                    let slot =
                        VarIdent(Arc::new(format!("loan_snapshot%{i}%{}", r.0)), r.1.clone());
                    slots
                        .entry(r.clone())
                        .or_insert_with(BTreeMap::new)
                        .insert(owner.clone(), slot);
                }
            }
        }
        let unknown = unknown
            .into_iter()
            .map(|v| {
                let flag = VarIdent(Arc::new(format!("loan_unknown%{}", v.0)), v.1.clone());
                (v, flag)
            })
            .collect();
        let arc_handles = input.owners.iter().filter_map(|(v, t)| {
            matches!(&**t, TypX::Decorate(TypDecoration::Arc, ..))
                .then(|| (v.clone(), input.params.iter().any(|p| p.x.name == *v)))
        }).collect();
        Self { generations, references: slots, unknown, arc_handles }
    }

    fn capture(&self, span: &Span, target: &VarIdent, source: Option<Source>) -> Vec<Stmt> {
        let mut updates = vec![];
        if let Some(flag) = self.unknown.get(target) {
            let value = match &source {
                Some(Source::Borrow(_) | Source::Independent) => mk_int_lit_from_usize(span, 0),
                Some(Source::Copy(v)) => self
                    .unknown
                    .get(v)
                    .map_or_else(|| mk_int_lit_from_usize(span, 0), |v| number(span, v)),
                Some(Source::Unknown) | None => mk_int_lit_from_usize(span, 1),
            };
            updates.push(write(span, flag, value));
        }
        let Some(slots) = self.references.get(target) else {
            return updates;
        };
        updates.extend(slots.iter().map(|(leaf, slot)| {
            let incoming = match &source {
                Some(Source::Borrow(root))
                    if (!leaf.entry || root.entry) && root.local == leaf.local
                        && (leaf.fields.starts_with(&root.fields)
                            || root.fields.starts_with(&leaf.fields)) =>
                {
                    self.generations.get(leaf)
                }
                Some(Source::Copy(v)) => self.references.get(v).and_then(|s| s.get(leaf)),
                _ => None,
            };
            write(
                span,
                slot,
                incoming.map_or_else(|| mk_int_lit_from_usize(span, 0), |v| number(span, v)),
            )
        }));
        updates
    }

    fn invalidate(&self, span: &Span, root: &VarIdent, fields: &[Ident]) -> Vec<Stmt> {
        self.generations
            .iter()
            .filter(|(leaf, _)| {
                !leaf.entry && &leaf.local == root
                    && (leaf.fields.starts_with(fields) || fields.starts_with(&leaf.fields))
            })
            .map(|(_, generation)| {
                let add = ExprX::Binary(
                    BinaryOp::Arith(ArithOp::Add(OverflowBehavior::Allow)),
                    number(span, generation),
                    mk_int_lit_from_usize(span, 1),
                );
                write(span, generation, SpannedTyped::new(span, &int_typ(), add))
            })
            .collect()
    }

    fn invalidate_entry(&self, span: &Span, owner: &Owner) -> Option<Stmt> {
        let generation = self.generations.get(owner)?;
        let next = ExprX::Binary(BinaryOp::Arith(ArithOp::Add(OverflowBehavior::Allow)),
                                 number(span, generation), mk_int_lit_from_usize(span, 1));
        Some(write(span, generation, SpannedTyped::new(span, &int_typ(), next)))
    }

    fn invalidate_place(&self, span: &Span, p: &Place) -> Vec<Stmt> {
        let mut fields = vec![];
        projected_local(p, &mut fields).map_or_else(Vec::new, |v| self.invalidate(span, v, &fields))
    }

    fn check(&self, scope: &VisitorScopeMap, span: &Span, p: &Place) -> Vec<Stmt> {
        let pointer = match &p.x {
            PlaceX::DerefValue(ValueDeref::Shared, _, inner) | PlaceX::DerefMut(inner) => inner,
            // `Tracked::borrow_mut(a)` borrows `ModeUnwrap(*a)`.
            PlaceX::Field(_, inner) | PlaceX::Index(inner, ..) | PlaceX::WithExpr(_, inner)
            | PlaceX::ModeUnwrap(inner, _) => {
                return self.check(scope, span, inner);
            }
            _ => return vec![],
        };
        let PlaceX::Local(v) = &pointer.x else { return vec![] };
        self.check_reference(scope, span, v, &format!("the tracked borrow retained by `{}`", v.0))
    }

    fn check_reference(&self, scope: &VisitorScopeMap, span: &Span, v: &VarIdent, description: &str) -> Vec<Stmt> {
        let mut checks = vec![];
        if let Some(flag) = self.unknown.get(v) {
            let known = mk_eq(span, &number(span, flag), &mk_int_lit_from_usize(span, 0));
            let assertion = ExprX::AssertAssume {
                is_assume: false,
                expr: known,
                msg: Some(error(
                    span,
                    format!(
                        "loan analysis: the contract does not establish the tracked dependency of `{}`",
                        v.0
                    ),
                )),
            };
            checks.push(Spanned::new(
                span.clone(),
                StmtX::Expr(SpannedTyped::new(span, &unit_typ(), assertion)),
            ));
        }
        let Some(slots) = self.references.get(v) else {
            return checks;
        };
        checks.extend(slots.iter().map(|(owner, slot)| {
            let snapshot = number(span, slot);
            let absent = mk_eq(span, &snapshot, &mk_int_lit_from_usize(span, 0));
            let live = mk_eq(span, &snapshot, &number(span, &self.generations[owner]));
            let arc = self.arc_handles.get(&owner.local);
            let obligation = if arc == Some(&false) && !scope.contains_key(&owner.local) {
                absent
            } else {
                SpannedTyped::new(span, &bool_typ(), ExprX::Logical(LogicalOp::Or, absent, live))
            };
            let assertion = ExprX::AssertAssume {
                is_assume: false,
                expr: obligation,
                msg: Some(error(span, if owner.entry {
                    format!("loan analysis: the map contract must establish that {description} survived an exclusive map access")
                } else if arc.is_some() {
                    format!("loan analysis: cannot establish that the Arc allocation backing {description} is still live")
                } else {
                    format!("loan check: {description} must still be live")
                })),
            };
            Spanned::new(span.clone(), StmtX::Expr(SpannedTyped::new(span, &unit_typ(), assertion)))
        }));
        checks
    }
}

pub(super) fn instrument(
    f: &Function,
    body: &Expr,
    info: &ResolutionInfo,
    signatures: &HashMap<Fun, LoanDependency>,
    types: &HashMap<Dt, Datatype>,
    transfers: &HashMap<Fun, LoanContainerTransfer>,
    shared_operands: &HashMap<Fun, Vec<usize>>,
    model: &super::physical::Model,
    pointer_calls: &HashMap<crate::messages::AstId, LoanDependency>,
) -> Result<Expr, VirErr> {
    let mut input = Inputs {
        owners: BTreeMap::new(), params: &f.x.params, temporaries: HashMap::new(), optional_locals: HashSet::new(), map_entries: Default::default(), map_references: HashSet::new(), shared_operands, recheck: HashMap::new(), signatures, transfers, model, info, pointer_calls,
    };
    for p in f.x.params.iter() {
        let mode = p.x.unwrapped_info.as_ref().map_or(p.x.mode, |(mode, _)| *mode);
        input.add_local(&p.x.name, &p.x.typ, mode, types);
    }
    expr_visitor_walk(body, &mut |e| {
        if let ExprX::Block(stmts, _) = &e.x {
            for s in stmts.iter() {
                if let StmtX::Decl { pattern, init, els: None, .. } = &s.x {
                    if init.is_some() && let PatternX::Var(b) = &pattern.x
                        && b.user_mut == Some(false) && input.plain_option(&b.typ)
                        && info.var_modes.get(&b.name) == Some(&Mode::Exec)
                    {
                        input.optional_locals.insert(b.name.clone());
                    }
                    ownership_bindings(pattern, info, &mut vec![], &mut |_, b, _| {
                        input.add_local(&b.name, &b.typ, info.var_modes[&b.name], types);
                    });
                }
            }
        }
        VisitorControlFlow::Recurse
    });
    if input.owners.is_empty() {
        return Ok(body.clone());
    }
    input.map_entries = map_entries::analyze(body, &input, types);
    instrument_owned(f, body, info, types, input)
}

/// Rule FP7: does each argument borrow a place of a local tracked owner, so that
/// the generation check of `instrument` applies to the call's result?
pub(super) fn borrows_tracked_owner(
    f: &Function,
    body: &Expr,
    info: &ResolutionInfo,
    signatures: &HashMap<Fun, LoanDependency>,
    types: &HashMap<Dt, Datatype>,
    transfers: &HashMap<Fun, LoanContainerTransfer>,
    shared_operands: &HashMap<Fun, Vec<usize>>,
    model: &super::physical::Model,
    pointer_calls: &HashMap<crate::messages::AstId, LoanDependency>,
    args: &[&Expr],
) -> Vec<bool> {
    let input = owner_inputs(f, body, info, signatures, types, transfers, shared_operands, model, pointer_calls);
    args.iter()
        .map(|a| matches!(input.expr(a), Some(Source::Borrow(Owner { entry: false, .. }))))
        .collect()
}

fn owner_inputs<'a>(
    f: &'a Function,
    body: &Expr,
    info: &'a ResolutionInfo,
    signatures: &'a HashMap<Fun, LoanDependency>,
    types: &HashMap<Dt, Datatype>,
    transfers: &'a HashMap<Fun, LoanContainerTransfer>,
    shared_operands: &'a HashMap<Fun, Vec<usize>>,
    model: &'a super::physical::Model,
    pointer_calls: &'a HashMap<crate::messages::AstId, LoanDependency>,
) -> Inputs<'a> {
    let mut input = Inputs {
        owners: BTreeMap::new(), params: &f.x.params, temporaries: HashMap::new(), optional_locals: HashSet::new(), map_entries: Default::default(), map_references: HashSet::new(), shared_operands, recheck: HashMap::new(), signatures, transfers, model, info, pointer_calls,
    };
    for p in f.x.params.iter() {
        let mode = p.x.unwrapped_info.as_ref().map_or(p.x.mode, |(mode, _)| *mode);
        input.add_local(&p.x.name, &p.x.typ, mode, types);
    }
    expr_visitor_walk(body, &mut |e| {
        if let ExprX::Block(stmts, _) = &e.x {
            for s in stmts.iter() {
                if let StmtX::Decl { pattern, els: None, .. } = &s.x {
                    ownership_bindings(pattern, info, &mut vec![], &mut |_, b, _| {
                        input.add_local(&b.name, &b.typ, info.var_modes[&b.name], types);
                    });
                }
            }
        }
        VisitorControlFlow::Recurse
    });
    input
}

fn instrument_owned(
    _f: &Function,
    body: &Expr,
    info: &ResolutionInfo,
    types: &HashMap<Dt, Datatype>,
    mut input: Inputs,
) -> Result<Expr, VirErr> {
    if !input.map_entries.borrows.is_empty() {
        loop {
            let before = input.map_references.len();
            expr_visitor_walk(body, &mut |e| {
                if let ExprX::Block(stmts, _) = &e.x {
                    for s in stmts.iter() {
                        if let StmtX::Decl { pattern, init: Some(p), .. } = &s.x
                            && let PatternX::Var(v) = &pattern.x && is_borrowed_resource_type(&v.typ)
                            && match &p.x {
                                PlaceX::Temporary(e) => input.may_carry_entry(e),
                                PlaceX::Local(v) => input.map_references.contains(v),
                                _ => false,
                            }
                        { input.map_references.insert(v.name.clone()); }
                    }
                }
                if let ExprX::Assign { place, rhs, .. } = &e.x
                    && let PlaceX::Local(v) = &place.x && is_borrowed_resource_type(&place.typ)
                    && input.may_carry_entry(rhs) { input.map_references.insert(v.clone()); }
                VisitorControlFlow::Recurse
            });
            if input.map_references.len() == before { break; }
        }
    }
    let named = name_results(body, &mut input)?;
    let mut decls = vec![];
    let mut assignments = vec![];
    expr_visitor_walk(&named, &mut |e| {
        match &e.x {
            ExprX::Block(stmts, _) => {
                for s in stmts.iter() {
                    if let StmtX::Decl { pattern, init: Some(p), .. } = &s.x
                        && let PatternX::Var(b) = &pattern.x
                        && (is_borrowed_resource_type(&b.typ) || input.optional_locals.contains(&b.name))
                        && info.var_modes.get(&b.name) != Some(&Mode::Spec)
                    {
                        decls.push((b.name.clone(), Some(p.clone())));
                    } else if let StmtX::Decl { pattern, init: Some(_), els: None, .. } = &s.x {
                        ownership_bindings(pattern, info, &mut vec![], &mut |_, b, fields| {
                            if !fields.is_empty()
                                && (info.var_modes.get(&b.name) == Some(&Mode::Proof)
                                    || matches!(&*b.typ, TypX::Decorate(TypDecoration::Tracked, ..)))
                                && is_borrowed_resource_type(&b.typ) {
                                // Loading a reference from an aggregate needs
                                // the dependency of the stored reference.
                                decls.push((b.name.clone(), None));
                            }
                        });
                    }
                }
            }
            ExprX::Assign { place, rhs, op: None, .. }
                if let PlaceX::Local(v) = &place.x
                    && (is_borrowed_resource_type(&place.typ) || input.optional_locals.contains(v))
                    && info.var_modes.get(v) != Some(&Mode::Spec) =>
            {
                assignments.push((v.clone(), rhs.clone()));
            }
            _ => {}
        }
        VisitorControlFlow::Recurse
    });
    let edges: Vec<_> = decls
        .iter()
        .map(|(v, p)| {
            (
                v.clone(),
                input
                    .source_at_binding(v, p.as_ref().and_then(|p| input.value_place(p)))
                    .unwrap_or(Source::Unknown),
            )
        })
        .chain(
            assignments.iter().map(|(v, e)| (v.clone(), input.expr(e).unwrap_or(Source::Unknown))),
        )
        .collect();
    let shadows = Shadows::build(&edges, &input, types);
    if shadows.generations.is_empty() && shadows.unknown.is_empty() {
        return Ok(body.clone());
    }
    let mut prelude = vec![];
    for v in shadows.unknown.values() {
        prelude.push(declare(&body.span, v, 1));
    }
    for v in shadows.generations.values() {
        prelude.push(declare(&body.span, v, 1));
    }
    for v in shadows.references.values().flat_map(|m| m.values()) {
        prelude.push(declare(&body.span, v, 0));
    }
    let expr = map_expr_visitor_env(
        &named,
        &mut VisitorScopeMap::new(),
        &mut (),
        &|_, scope, e| {
            let span = &e.span;
            match &e.x {
                ExprX::NonSpecClosure { .. } if let Some(captures) = info.closure_moves.get(&span.id) => {
                    let changes = captures.iter().flat_map(|c| shadows.invalidate(span, &c.local, &c.fields)).collect();
                    return Ok(super::after_closure_capture(e, "loan_closure_generation%", changes));
                }
                ExprX::ReadPlace(p, rk)
                    if let Some(
                        kind @ (ReadKind::Move(_) | ReadKind::Copy | ReadKind::ImmutBor),
                    ) = info.read_kind_finals.get(&rk.id) =>
                {
                    let mut checks = shadows.check(scope, span, p);
                    if matches!(kind, ReadKind::Move(_)) {
                        checks.extend(shadows.invalidate_place(span, p));
                    }
                    if !checks.is_empty() {
                        return Ok(mk_block(span, checks, Some(e.clone())));
                    }
                }
                ExprX::Call { target, args, post_args, body } if let Some(captures) = input.recheck.get(&span.id) => {
                    let mut stmts = post_args.iter().cloned().map(|e| {
                        Spanned::new(e.span.clone(),StmtX::Expr(e))
                    }).collect::<Vec<_>>();
                    let before = stmts.len();
                    for (i, at, captured) in captures {
                        let desc = format!("the tracked borrow in argument {}", i + 1);
                        stmts.extend(shadows.check_reference(scope, at, captured, &desc));
                    }
                    if before != stmts.len() {
                        return Ok(e.new_x(ExprX::Call { target: target.clone(), args: args.clone(),
                            post_args: Some(mk_block(span, stmts, None)), body: body.clone() }));
                    }
                }
                ExprX::BorrowMut(p) | ExprX::BorrowMutTracked(p) | ExprX::TwoPhaseBorrowMut(p) => {
                    let mut checks = shadows.check(scope, span, p);
                    if let Some(owner) = input.map_entries.writes.get(&span.id)
                        && let Some(change) = shadows.invalidate_entry(span, owner) {
                        checks.push(change);
                    }
                    if !checks.is_empty() {
                        let p = p.new_x(PlaceX::WithExpr(mk_block(span, checks, None), p.clone()));
                        return Ok(e.new_x(match &e.x {
                            ExprX::BorrowMut(_) => ExprX::BorrowMut(p),
                            ExprX::BorrowMutTracked(_) => ExprX::BorrowMutTracked(p),
                            _ => ExprX::TwoPhaseBorrowMut(p),
                        }));
                    }
                }
                ExprX::Assign { place, rhs, op, typ, resolve } => {
                    // Upstream assigns after RHS evaluation. A stale loan can
                    // first become invalid while computing that RHS.
                    let checks = shadows.check(scope, &place.span, place);
                    let store = if checks.is_empty() {
                        e.clone()
                    } else {
                        let target = place.new_x(PlaceX::WithExpr(
                            mk_block(&place.span, checks, None),
                            place.clone(),
                        ));
                        e.new_x(ExprX::Assign {
                            place: target,
                            rhs: rhs.clone(),
                            op: *op,
                            typ: typ.clone(),
                            resolve: *resolve,
                        })
                    };
                    if op.is_some() {
                        return Ok(store);
                    }
                    let mut after = shadows.invalidate_place(span, place);
                    if let PlaceX::Local(v) = &place.x {
                        after.extend(shadows.capture(span, v, input.expr(rhs)));
                    }
                    if !after.is_empty() {
                        let mut stmts = vec![Spanned::new(span.clone(), StmtX::Expr(store))];
                        stmts.extend(after);
                        return Ok(mk_block(span, stmts, None));
                    }
                    return Ok(store);
                }
                _ => {}
            }
            Ok(e.clone())
        },
        &|_, scope, stmt| {
            let mut stmts = vec![];
            if let StmtX::Decl { pattern, init: Some(p), els: None, .. } = &stmt.x {
                let mut path = Vec::new();
                if let Some(root) = projected_local(p, &mut path) {
                    let depth = path.len();
                    ownership_bindings(pattern, info, &mut vec![], &mut |s, b, fields| {
                        if b.by_ref == ByRef::No && !b.copy {
                            path.extend_from_slice(fields);
                            stmts.extend(shadows.invalidate(s, root, &path));
                            path.truncate(depth);
                        }
                    });
                }
            }
            if let StmtX::Decl { pattern, init: Some(p), .. } = &stmt.x
                && let PatternX::Var(b) = &pattern.x
                && info.var_modes.get(&b.name) != Some(&Mode::Spec)
            {
                stmts.extend(shadows.check(scope, &p.span, p));
                stmts.push(stmt.clone());
                stmts.extend(shadows.invalidate(&pattern.span, &b.name, &[]));
                stmts.extend(shadows.capture(
                    &pattern.span,
                    &b.name,
                    input.source_at_binding(&b.name, input.value_place(p)),
                ));
            } else {
                stmts.push(stmt.clone());
                if let StmtX::Decl { pattern, init: Some(_), els: None, .. } = &stmt.x {
                    ownership_bindings(pattern, info, &mut vec![], &mut |s, b, fields| {
                        if !fields.is_empty() {
                            stmts.extend(shadows.invalidate(s, &b.name, &[]));
                            stmts.extend(shadows.capture(s, &b.name, None));
                        }
                    });
                }
            }
            Ok(stmts)
        },
        &|_, t| Ok(t.clone()),
        &|_, _, p| Ok(p.clone()),
        &|_, _, p| Ok(p.clone()),
    )?;
    Ok(mk_block(&body.span, prelude, Some(expr)))
}
