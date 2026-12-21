//! Executable loans in closed, scalar allocation scopes. Apply the transform
//! transactionally to a body: an unknown call or place cannot use an empty
//! monitor as a summary of its effects.
use super::*;
use crate::ast_util::{mk_eq, mk_implies, mk_int_lit_from_usize as integer};
use crate::ast_visitor::{VisitorControlFlow, expr_visitor_walk};
mod variants;
mod loop_refs;
pub(super) mod reference_value;
mod loop_history;
mod parameter_loop;
mod nested_mut;
mod record_effect;
mod shared_group;
mod projection;
mod flow;
pub(super) use flow::check_model as check_transfer_model;
mod scalar_frame;

pub(super) fn has_projection_signature(f: &Function) -> bool {
    projection::projection_signature(f).is_some() || flow::signature(f).is_some()
}
mod parameter_return;
mod slice_effect;
pub(super) use shared_group::signature as shared_group_signature;
mod shared_return;
mod stored;

/// A function-handle value that designates no storage: a named item, a copy
/// of such a binding, or a conditional or empty block over such values.
fn handle_shape(e: &Expr, handles: &std::collections::BTreeSet<VarIdent>) -> bool {
    match &e.x {
        ExprX::UnaryOpr(UnaryOpr::ToDyn(..), inner) => matches!(&inner.x, ExprX::ExecFnByName(_)),
        ExprX::ReadPlace(p, _) => matches!(&p.x, PlaceX::Local(v) if handles.contains(v))
            || matches!(&p.x, PlaceX::Temporary(t) if handle_shape(t, handles)),
        ExprX::Block(_, Some(tail)) => handle_shape(tail, handles),
        ExprX::Match(p, arms, _) if matches!(&p.x, PlaceX::Local(_))
            && matches!(&*p.typ, TypX::Bool | TypX::Int(_)) =>
            arms.iter().all(|a| matches!(&a.x.pattern.x, PatternX::Wildcard)
                || matches!(&a.x.pattern.x, PatternX::Expr(v) if matches!(v.x, ExprX::Const(_))))
            && arms.iter().all(|a| handle_shape(&a.x.body, handles)) ,
        ExprX::If(_, y, Some(n)) => handle_shape(y, handles) && handle_shape(n, handles),
        _ => false,
    }
}

fn is_function_handle(t: &Typ) -> bool {
    matches!(&**t, TypX::Decorate(TypDecoration::Ref, _, d)
        if matches!(&**d, TypX::Dyn(path, ..) if *path == crate::ast::ClosureKind::Fn.trait_path()))
}

pub(super) const READ_ENTRY: &str =
    "loan check: the caller must establish readable on the incoming argument";

pub(super) struct Model {
    pub(super) readable_inputs: HashMap<Fun, usize>,
    pub(super) spatial_posts: HashMap<Fun, public_spans::Contract>,
    operations: HashMap<String, (Fun, Typ)>,
    pub(super) effects: HashMap<Fun, ScalarLoanEffect>,
    pub(super) pointer_flows: HashMap<Fun, Arc<LoanFlow>>,
    /// A lowered obligation-free pointer call to its complete target set; the
    /// call's effects are the targets' own proved effects (requirement 9).
    pub(super) effect_aliases: HashMap<Fun, Vec<Fun>>,
    /// The removed-guarantee control (requirement 16): keep every obligation of
    /// a lowered pointer call and its monitor outcome, but assume nothing about
    /// the tag of the returned reference, so a use of the result that needs the
    /// callback's loan guarantee must fail.
    pub(super) control: bool,
    /// Lowered calls through a pointer whose targets are not traced in this
    /// body. Each takes the callback interface derived from the pointer type
    /// (`shared_callback_entry`, `shared_callback_choice` and
    /// `shared_callback_result`); every
    /// conversion that lets a value reach such a call proves refinement.
    pub(super) interface_calls: HashMap<Fun, usize>,
    scalar_functions: HashSet<Fun>,
    pub(super) preserving: HashSet<Fun>,
    /// Checked only at scalar or noncapturing function-pointer instantiations.
    pub(super) value_identities: HashSet<Fun>,
    handle_records: HashSet<Dt>,
    pub(super) getters: HashMap<Fun, bool>,
    value_functions: HashSet<Fun>,
    statics: HashMap<Fun, Arc<LoanStatic>>,
    frozen_layouts: HashMap<Dt, Arc<LoanLayout>>,
    public_bool_fields: HashSet<(Dt, Ident)>,
    stored_records: HashMap<Dt, Vec<stored::Slot>>,
    variant_types: HashSet<Dt>,
    layouts: HashMap<Dt, Arc<LoanLayout>>,
    // Every byte of these frozen records belongs to a supported leaf field.
    unpadded: HashSet<Dt>,
}

impl Model {
    pub(super) fn plain_value(&self, typ: &Typ) -> bool {
        plain_storage(typ, &self.layouts)
    }

    pub(super) fn new(krate: &Krate, frozen_layouts: HashMap<Dt, Arc<LoanLayout>>) -> Self {
        let module = model_module();
        let transfer = crate::path!(CrateId::Vstd => "loans", "transfer");
        let operations = krate
            .functions
            .iter()
            .filter_map(|f| {
                if f.x.owning_module.as_ref() != Some(&module) && f.x.owning_module.as_ref() != Some(&transfer) {
                    return None;
                }
                let Segment::V(name, 0) = f.x.name.path.segments.last()? else {
                    return None;
                };
                Some((
                    name.to_string(),
                    (f.x.name.clone(), f.x.outer_ret.x.typ.clone()),
                ))
            })
            .collect();
        let mut effects: HashMap<_, _> = krate
            .functions
            .iter()
            .filter_map(|f| {
                let effect =
                    f.x.attrs
                        .loan_signature
                        .as_ref()?
                        .scalar_loan_effect
                        .as_ref()?;
                if let ScalarLoanAccess::ScalarFrame { mutable, .. } = &effect.access
                    && !scalar_frame::fits(f, effect.parameter, effect.width, *mutable) { return None; }
                if let ScalarLoanAccess::SharedProjection { inputs, sites, mutable, .. } = &effect.access
                    && (*sites == 0 || projection::projection_signature(f).as_ref() != Some(inputs.as_ref())
                        || *mutable != matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(_))
                        || !projection::valid_origin(f, effect.parameter)
                        || effect.width != 0) { return None; }
                if let ScalarLoanAccess::GenericArgumentReturn { type_parameter, mutable } = effect.access
                    && generic_reference_parameter(f) != Some((effect.parameter, type_parameter, mutable)) { return None; }
                if let ScalarLoanAccess::ParameterReturn { inputs, mutable, actions, path } = &effect.access {
                    if shared_group_signature(f).as_deref() != Some(inputs.as_slice())
                        || &shared_group::mutable_mask(f, inputs) != mutable.as_ref()
                        || inputs.first() != Some(&(effect.parameter, effect.width))
                        || !shared_group::valid_actions(f, mutable, actions)
                        || !parameter_return::fits(f, inputs, path) { return None; }
                } else if matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(_))
                    && matches!(effect.access, ScalarLoanAccess::MixedParameters { .. } | ScalarLoanAccess::SharedParameters { .. }) {
                    return None;
                }
                if let ScalarLoanAccess::SharedParameters { inputs, reads } = &effect.access
                    && (shared_group_signature(f).as_deref() != Some(inputs.as_slice()) ||
                        shared_group::mutable_mask(f,inputs).into_iter().any(|m| m) ||
                        reads.iter().any(|i| *i >= inputs.len())) { return None; }
                if let ScalarLoanAccess::MixedParameters { inputs, mutable, actions } = &effect.access
                    && (shared_group_signature(f).or_else(|| shared_group::guarded_single(f)).as_deref() != Some(inputs.as_slice()) ||
                        (inputs.len() == 1 && actions.iter().all(|a| a.when.is_empty())) ||
                        &shared_group::mutable_mask(f,inputs) != mutable.as_ref() ||
                        (!mutable.iter().any(|m| *m) && actions.iter().all(|a|a.when.is_empty())) ||
                        !shared_group::valid_actions(f, mutable, actions)) {
                    return None;
                }
                if !effect.access.return_layouts().is_empty() {
                    let t = &f.x.params.get(effect.parameter)?.x.typ;
                    let ty = match &**t {
                        TypX::Decorate(TypDecoration::Ref, _, ty) if effect.access.is_shared() => ty,
                        TypX::MutRef(ty) if !effect.access.is_shared() => ty,
                        _ => return None,
                    };
                    let TypX::Datatype(dt, _, _) = &**ty else { return None };
                    if let ScalarLoanAccess::StoredRecord { datatype, .. } = &effect.access
                        && datatype != dt { return None; }
                    if frozen_layouts.get(dt)?.size != effect.width as u64
                        || !effect.access.return_layouts().iter().all(|dt| frozen_layouts.contains_key(dt)) {
                        return None;
                    }
                }
                if let ScalarLoanAccess::MutableCalls { actions } = &effect.access
                    && !nested_mut::fits(f, effect, actions) { return None; }
                if let ScalarLoanAccess::MutableReturnChoice { path, field_width, .. } = &effect.access
                    && !shared_return::fits_mutable_choice(f, effect, path, *field_width) { return None; }
                if let ScalarLoanAccess::MutableSlice { actions } = &effect.access
                    && !slice_effect::fits(f, effect, actions) { return None; }
                if let ScalarLoanAccess::MutableRecord { actions, .. } = &effect.access {
                    let TypX::MutRef(ty) = &*f.x.params.get(effect.parameter)?.x.typ else { return None };
                    let TypX::Datatype(root, ..) = &**ty else { return None };
                    if !record_effect::matches_layout(actions, &frozen_layouts, root, effect.width) { return None; }
                }
                Some((f.x.name.clone(), effect.clone()))
            })
            .collect();
        let mut candidates: Vec<_> = krate
            .datatypes
            .iter()
            .filter(|d| {
                frozen_layouts.contains_key(&d.x.name)
            })
            .collect();
        let mut layouts = HashMap::new();
        let mut unpadded = HashSet::new();
        while !candidates.is_empty() {
            let old = candidates.len();
            candidates.retain(|d| {
                if !d.x.variants[0]
                    .fields
                    .iter()
                    .all(|f| plain_storage(&f.a.0, &layouts))
                {
                    return true;
                }
                let layout = d.x.loan_layout.as_ref().unwrap();
                // Non-union Rust struct fields have disjoint storage. Equality
                // excludes gaps between fields and trailing alignment padding.
                let field_bytes = layout
                    .fields
                    .iter()
                    .try_fold(0u64, |n, (_, _, width)| n.checked_add(*width));
                if field_bytes == Some(layout.size)
                    && d.x.variants[0]
                        .fields
                        .iter()
                        .all(|f| borrowable_range(&f.a.0, &unpadded))
                {
                    unpadded.insert(d.x.name.clone());
                }
                layouts.insert(d.x.name.clone(), layout.clone());
                false
            });
            if old == candidates.len() {
                break;
            }
        }
        let mut public_bool_fields = HashSet::new();
        for d in &*krate.datatypes {
            if frozen_layouts.contains_key(&d.x.name) && d.x.visibility.restricted_to.is_none()
                && matches!(&d.x.transparency, DatatypeTransparency::WhenVisible(vis) if vis.restricted_to.is_none()) {
                for f in &*d.x.variants[0].fields {
                    if f.a.1 == Mode::Exec && f.a.2.restricted_to.is_none() && matches!(&*f.a.0, TypX::Bool) {
                        public_bool_fields.insert((d.x.name.clone(), f.name.clone()));
                    }
                }
            }
        }
        let stored_records = stored::shapes(krate, &frozen_layouts, &layouts);
        effects.retain(|_, effect| match &effect.access {
            ScalarLoanAccess::StoredRecord { datatype, actions } => stored_records.get(datatype)
                .zip(frozen_layouts.get(datatype)).is_some_and(|(slots, layout)|
                    stored::fits(datatype, actions, slots, layout)),
            _ => true,
        });
        let statics = krate.functions.iter().filter_map(|f| {
            let (crate_id, item) = f.x.attrs.loan_static_id?;
            let width = size(&f.x.outer_ret.x.typ)?;
            Some((f.x.name.clone(), Arc::new(LoanStatic { promoted: false, crate_id, item, width })))
        }).collect();
        let mut model = Self {
            readable_inputs: krate.functions.iter().filter_map(|f| {
                Some((f.x.name.clone(), f.x.attrs.loan_signature.as_ref()?.readable_input?))
            }).collect(),
            spatial_posts: HashMap::new(),
            statics,
            public_bool_fields,
            stored_records,
            variant_types: krate.datatypes.iter().filter(|d| variants::supported(d))
                .map(|d| d.x.name.clone()).collect(),
            operations,
            pointer_flows: krate.functions.iter().filter_map(|f| {
                let flow = f.x.attrs.loan_signature.as_ref()?.pointer_flow.as_ref()?;
                flow::fits(f, flow).then(|| (f.x.name.clone(), flow.clone()))
            }).collect(),
            effects,
            effect_aliases: HashMap::new(),
            interface_calls: HashMap::new(),
            control: false,
            scalar_functions: HashSet::new(),
            getters: krate.functions.iter().filter(|f| returns_pointer(f) && value_signature(f))
                .map(|f| (f.x.name.clone(), f.x.attrs.is_external_body)).collect(),
            handle_records: krate.datatypes.iter().filter(|d| {
                d.x.proxy.is_none() && d.x.typ_params.is_empty() && !d.x.destructor
                    && d.x.variants.iter().all(|v| v.fields.iter().all(|f|
                        matches!(&*f.a.0, TypX::Int(_) | TypX::Bool) || is_function_handle(&f.a.0)))
            }).map(|d| d.x.name.clone()).collect(),
            value_identities: krate.functions.iter().filter(|f| identity_signature(f)
                && f.x.attrs.loan_signature.as_ref().is_some_and(|s|
                    s.monitor_preservation == LoanMonitorPreservation::ScalarIdentity))
                .map(|f| f.x.name.clone()).collect(),
            preserving: krate.functions.iter().filter(|f| value_signature(f)
                && f.x.attrs.loan_signature.as_ref().is_some_and(|s|
                    matches!(s.monitor_preservation, LoanMonitorPreservation::Checked | LoanMonitorPreservation::TrustedExternal)))
                .map(|f| f.x.name.clone()).collect(),
            value_functions: krate.functions.iter().filter(|f| value_signature(f))
                .map(|f| f.x.name.clone()).collect(),
            layouts,
            unpadded,
            frozen_layouts,
        };
        model.scalar_functions = krate.functions.iter().filter(|f| model.scalar_parameter(f).is_some() || shared_group_signature(f).is_some() || projection::projection_signature(f).is_some())
            .map(|f| f.x.name.clone()).collect();
        model
    }

    /// A whole transfer has no embedded loans, uninitialized padding, or drop glue.
    fn copy_record(&self, typ: &Typ) -> bool {
        match &**typ {
            TypX::Datatype(dt @ Dt::Path(_), args, _) => args.is_empty()
                && self.unpadded.contains(dt) && self.layouts[dt].is_copy,
            TypX::Primitive(Primitive::Array, args) => matches!(args.as_slice(), [elem, _] if self.copy_record(elem)),
            _ => false,
        }
    }

    /// The pointee width of the callback interface of a pointer with the one
    /// parameter type `param` and the result type `result`: both are shared
    /// references to the same frozen plain value (`for<'a> fn(&'a T) -> &'a T`
    /// after region erasure). Other pointer types have no interface.
    pub(super) fn pointer_interface(&self, param: &Typ, result: &Typ) -> Option<usize> {
        let (TypX::Decorate(TypDecoration::Ref, _, a), TypX::Decorate(TypDecoration::Ref, _, b)) =
            (&**param, &**result) else { return None };
        if !crate::ast_util::types_equal(a, b) || !self.plain_value(a) {
            return None;
        }
        self.width(a).filter(|w| *w > 0)
    }

    /// The interface width of a function-pointer handle type
    /// (`&dyn Fn<(A,), Output = R>` in VIR), per `pointer_interface`.
    pub(super) fn handle_interface(&self, handle: &Typ) -> Option<usize> {
        let TypX::Decorate(TypDecoration::Ref, _, d) = &**handle else { return None };
        let TypX::Dyn(path, args, _, bindings) = &**d else { return None };
        if *path != crate::ast::ClosureKind::Fn.trait_path() {
            return None;
        }
        let Some(TypX::Datatype(Dt::Tuple(1), params, _)) = args.first().map(|t| &**t) else { return None };
        let (_, ret) = bindings.iter().find(|(n, _)| n.as_str() == "Output")?;
        self.pointer_interface(&params[0], ret)
    }

    /// Instantiate vstd::loans::shared_callback_refinement_sound. Its
    /// arbitrary watch and argument witnesses are quantified in the model
    /// proof. This conversion must still prove the concrete premises.
    pub(super) fn interface_refinement(
        &self, s: &Span, effect: &ScalarLoanEffect, width: usize,
    ) -> Option<Expr> {
        if effect.parameter != 0 { return None; }
        let (required, root, result_width, returned) = match &effect.access {
            ScalarLoanAccess::SharedReturnStatic(global) => {
                (effect.width, self.static_name(s, global), global.width, false)
            }
            ScalarLoanAccess::SharedReturnCopy | ScalarLoanAccess::GenericArgumentReturn { mutable: false, .. } => {
                let required = if matches!(&effect.access, ScalarLoanAccess::SharedReturnCopy) { effect.width } else { width };
                // An input projection has no static. The root argument of
                // the lemma is unused on this branch.
                let unused = self.call(s, "ln", vec![integer(s, 0), integer(s, 0), integer(s, 0)]);
                (required, unused, required, true)
            }
            _ => return None,
        };
        Some(self.call(s, "shared_callback_refinement", vec![
            integer(s, width), integer(s, required), mk_bool(s, returned), root, integer(s, result_width),
        ]))
    }

    /// The proved effects a call to `fun` can have: its own effect, or, for a
    /// call through an obligation-free pointer, the effect of every target in
    /// its complete target set (requirement 9). `Err` names the first callee
    /// without a proved effect, so that the caller is retried once it is proved.
    pub(super) fn call_effects(&self, fun: &Fun) -> Result<Vec<&ScalarLoanEffect>, Fun> {
        match self.effect_aliases.get(fun) {
            Some(targets) => {
                targets.iter().map(|t| self.effects.get(t).ok_or_else(|| t.clone())).collect()
            }
            None => self.effects.get(fun).map(|e| vec![e]).ok_or_else(|| fun.clone()),
        }
    }

    fn width(&self, typ: &Typ) -> Option<usize> {
        match &**typ {
            TypX::Datatype(Dt::Tuple(0), _, _) => Some(0),
            TypX::Datatype(dt, args, _) if args.is_empty()
                && (self.layouts.contains_key(dt) || self.stored_records.contains_key(dt)) => {
                usize::try_from(self.frozen_layouts.get(dt)?.size).ok()
            }
            TypX::Primitive(Primitive::Array, args)
                if let [element, length] = args.as_slice()
                    && let TypX::ConstInt(n) = &**length =>
            {
                self.width(element)?
                    .checked_mul(usize::try_from(n.clone()).ok()?)
            }
            _ => size(typ),
        }
    }

    pub(super) fn call(&self, span: &Span, name: &str, args: Vec<Expr>) -> Expr {
        let (fun, typ) = &self.operations[name];
        let target = CallTarget::Fun(
            CallTargetKind::Static,
            fun.clone(),
            Arc::new(vec![]),
            Arc::new(vec![]),
            CallTargetAttrs {
                array_to_slice_coercion: false,
                autospec: AutospecUsage::Final,
                const_var: false,
                assume_external_allowed: false,
            },
        );
        SpannedTyped::new(
            span,
            typ,
            ExprX::Call {
                target,
                args: Arc::new(args),
                post_args: None,
                body: None,
            },
        )
    }
}

fn size(typ: &Typ) -> Option<usize> {
    match &**typ {
        TypX::Int(IntRange::U(bits) | IntRange::I(bits)) => Some((*bits / 8) as usize),
        TypX::Int(IntRange::Char) => Some(4),
        TypX::Bool => Some(1),
        TypX::Primitive(Primitive::Array, args)
            if let [element, length] = args.as_slice()
                && let TypX::ConstInt(length) = &**length =>
        {
            size(element)?.checked_mul(usize::try_from(length.clone()).ok()?)
        }
        _ => None,
    }
}

fn scalar_or_array(t: &Typ) -> bool {
    size(t).is_some() || matches!(&**t, TypX::Int(IntRange::USize | IntRange::ISize))
}

/// An evaluated value we can carry past local storage cleanup without a tag
/// or drop effect. Constructing a tuple does not require its byte layout.
fn plain_result_value(t: &Typ) -> bool {
    match &**t {
        TypX::Datatype(Dt::Tuple(_), elements, _) => elements.iter().all(plain_result_value),
        _ => scalar_or_array(t),
    }
}

fn plain_storage(t: &Typ, layouts: &HashMap<Dt, Arc<LoanLayout>>) -> bool {
    match &**t {
        TypX::Datatype(Dt::Tuple(0), _, _) => true,
        TypX::Datatype(dt, args, _) => args.is_empty() && layouts.contains_key(dt),
        TypX::Primitive(Primitive::Array, args) => matches!(args.as_slice(), [e, n]
            if matches!(&**n, TypX::ConstInt(_)) && plain_storage(e, layouts)),
        _ => scalar_or_array(t),
    }
}

fn record_access(t: &Typ) -> bool {
    match &**t {
        TypX::Datatype(Dt::Path(_), _, _) => true,
        TypX::Primitive(Primitive::Array, args) => record_access(&args[0]),
        _ => false,
    }
}

fn borrowable_range(t: &Typ, unpadded: &HashSet<Dt>) -> bool {
    match &**t {
        TypX::Datatype(dt @ Dt::Path(_), ..) => unpadded.contains(dt),
        TypX::Primitive(Primitive::Array, args) => borrowable_range(&args[0], unpadded),
        _ => true,
    }
}

// Mode checking requires this form of proof block to return unit and
// prohibits returning from the enclosing exec function. Its statements
// still go to the retained-resource and tracked-initialization passes.
fn proof_observation(e: &Expr) -> bool {
    matches!(
        &e.x,
        ExprX::Ghost {
            alloc_wrapper: false,
            tracked: false,
            ..
        } | ExprX::AssertAssume { .. }
    )
}

fn borrowed_local(p: &Place) -> Option<&VarIdent> {
    match &p.x {
        PlaceX::Local(v) => Some(v),
        PlaceX::Index(base, ..) | PlaceX::Field(_, base) => borrowed_local(base),
        _ => None,
    }
}

fn tag_name(local: &VarIdent) -> VarIdent {
    VarIdent(Arc::new(format!("loan_tag%{}", local.0)), local.1.clone())
}

fn ready_name(local: &VarIdent) -> VarIdent {
    VarIdent(
        Arc::new(format!("loan_ref_ready%{}", local.0)),
        local.1.clone(),
    )
}

fn var(span: &Span, id: &VarIdent, typ: &Typ) -> Expr {
    SpannedTyped::new(span, typ, ExprX::Var(id.clone()))
}

pub(super) fn bind(span: &Span, id: VarIdent, rhs: Expr, mode: Mode) -> Stmt {
    Spanned::new(
        span.clone(),
        StmtX::Decl {
            pattern: PatternX::simple_var(id, span, &rhs.typ),
            mode: Some((mode, DeclProph::Default)),
            init: Some(PlaceX::spec_temporary(rhs)),
            els: None,
            assert_irrefutable: false,
        },
    )
}

fn uninitialized_spec(s: &Span, id: VarIdent, typ: &Typ) -> Stmt {
    Spanned::new(
        s.clone(),
        StmtX::Decl {
            pattern: PatternX::simple_var(id, s, typ),
            mode: Some((Mode::Spec, DeclProph::Default)),
            init: None,
            els: None,
            assert_irrefutable: false,
        },
    )
}

fn assign_local(s: &Span, id: VarIdent, rhs: Expr) -> Stmt {
    let typ = rhs.typ.clone();
    stmt(SpannedTyped::new(
        s,
        &unit_typ(),
        ExprX::Assign {
            place: SpannedTyped::new(s, &typ, PlaceX::Local(id)),
            rhs,
            typ,
            op: None,
            resolve: false,
        },
    ))
}

fn stmt(e: Expr) -> Stmt {
    Spanned::new(e.span.clone(), StmtX::Expr(e))
}

struct ScalarInput {
    entry: Expr,
    parent: Expr,
    name: Expr,
    admitted: Expr,
    domain: Expr,
    param: VarIdent,
    access: ScalarLoanAccess,
    return_names: Option<shared_return::Names>,
    frame_key: Option<Expr>,
    expected_exit: Option<Expr>,
}

impl Model {
    fn static_name(&self, s: &Span, global: &LoanStatic) -> Expr {
        use crate::ast_util::{const_int_from_i128, const_int_from_u128, int_typ};
        let site = (u128::from(global.crate_id) << 64) | u128::from(global.item);
        let value = |constant| SpannedTyped::new(s, &int_typ(), ExprX::Const(constant));
        let site = value(const_int_from_u128(site));
        // A compiler may share immutable promotion storage. Neither value
        // equality nor a different DefPathHash implies a physical alias fact.
        let site = if global.promoted { self.call(s, "promotion_storage", vec![site]) } else { site };
        self.call(s, "ln", vec![site, value(const_int_from_i128(-1)), integer(s, 2)])
    }

    fn entry_condition(
        &self,
        s: &Span,
        effect: &ScalarLoanEffect,
        m: Expr,
        p: Expr,
        n: Expr,
        arg: &Expr,
        return_names: Option<&shared_return::Names>,
    ) -> Expr {
        if let ScalarLoanAccess::MutableRecord { actions, .. } = &effect.access {
            let trace = record_effect::trace(self, s, m, p, n.clone(), actions);
            return self.call(s, "record_entry", vec![trace, n, integer(s, effect.width)]);
        }
        let mut args = vec![m, p, n, integer(s, effect.width)];
        let op = match &effect.access {
            ScalarLoanAccess::Shared => "shared_scalar_entry",
            access if access.returns_reference() => {
                let names = return_names.expect("return contract needs loan names");
                return names.entry(s, self, args, effect.width);
            }
            ScalarLoanAccess::SharedSlice => {
                args.push(SpannedTyped::new(
                    s,
                    &crate::ast_util::int_typ(),
                    ExprX::Unary(UnaryOp::Length(ArrayKind::Slice), arg.clone()),
                ));
                "shared_slice_entry"
            }
            access => {
                args.push(mk_bool(s, *access != ScalarLoanAccess::MutableRead));
                "mut_scalar_entry"
            }
        };
        self.call(s, op, args)
    }

    fn scalar_exit(
        &self,
        s: &Span,
        access: &ScalarLoanAccess,
        args: Vec<Expr>,
        wrote: Expr,
    ) -> Expr {
        if let ScalarLoanAccess::MutableRecord { actions, .. } = access {
            let [m, p, n] = args.as_slice() else { unreachable!() };
            let trace = record_effect::trace(self, s, m.clone(), p.clone(), n.clone(), actions);
            self.call(s, "record_exit", vec![trace, n.clone()])
        } else if access.is_shared() {
            self.call(s, "shared_scalar_exit", args)
        } else {
            let mut args = args;
            args.push(wrote);
            self.call(s, "mut_scalar_exit", args)
        }
    }
}

struct LocalLoopFrame {
    initial: Expr,
    next: VarIdent,
}

struct LiveOwner {
    id: VarIdent,
    width: Expr,
    allocation_site: usize,
}

struct Frame<'a> {
    info: &'a ResolutionInfo,
    model: &'a Model,
    monitor: VarIdent,
    owners: HashSet<VarIdent>,
    tags: HashSet<VarIdent>,
    stored: HashMap<VarIdent, HashMap<Ident, stored::FieldValue>>,
    variants: HashMap<VarIdent, Expr>,
    active: Vec<LiveOwner>,
    // Immutable shared bindings created directly from an owner still in scope.
    shared_owners: Vec<(VarIdent, VarIdent)>,
    // Declarations with no reference value yet. The source binding's tag
    // becomes available exactly on paths that assign it.
    uninitialized_decls: HashSet<VarIdent>,
    // Reference slots definitely assigned on paths reaching this point.
    initialized_refs: BTreeSet<VarIdent>,
    /// Function-pointer bindings (rule FP); they designate no storage.
    function_handles: BTreeSet<VarIdent>,
    // A unique ghost discriminant per provider, transferred through
    // immutable copies and assigned in the same arm as its handle.
    handle_selectors: HashMap<VarIdent, Expr>,
    handle_holders: HashSet<VarIdent>,
    target_indices: HashMap<Fun, usize>,
    // References obtained from a known, live local place since the last
    // operation that could invalidate one. Used only to propose checked
    // invariants on loops that only read through tags.
    readable_origins: std::collections::BTreeMap<VarIdent, Place>,
    loop_refs: loop_refs::LoopReferences,
    immutable_scalars: HashSet<VarIdent>,
    requires: &'a [Expr],
    first_pending: Option<Span>,
    missing_contract: Option<(Fun, Span)>,
    // Only straight-line nested mutable callers supply their private names in advance.
    nested_names: Option<(Vec<Expr>,usize)>,
    reserved_sites: usize,
    next_site: usize,
    input: Option<ScalarInput>,
    shared_group: Option<shared_group::Input>,
    value_entry: Option<Expr>,
    // An isolated frame containing a loop can revisit a borrow site.
    // Keep the immutable watch choice and the next dynamic serial.
    loop_frame: Option<LocalLoopFrame>,
}

impl Frame<'_> {
    fn remember_borrow(&mut self, id: &VarIdent, value: &Expr) {
        if self.loop_frame.is_none() {
            return;
        }
        if let Some(p) = loop_refs::direct_origin(value, self.info) {
            self.readable_origins.insert(id.clone(), p);
        } else {
            self.readable_origins.remove(id);
        }
    }

    /// Evaluate this scalar operand once. The spec slot remains in scope when
    /// the call establishes the contract after evaluation of its last argument.
    fn capture_scalar(&mut self,s: &Span,value: Expr,scope: &mut Vec<Stmt>,slot_name: &str,value_name: &str) -> (Expr,Expr) {
        let slot=self.temp(slot_name);
        scope.push(uninitialized_spec(s,slot.clone(),&value.typ));
        let captured=var(s,&slot,&value.typ);
        let id=self.temp(value_name);
        let read=var(s,&id,&value.typ);
        let expr=mk_block(s,vec![bind(s,id,value,Mode::Exec),assign_local(s,slot,read.clone())],Some(read));
        (expr,captured)
    }

    fn state(&self, s: &Span) -> Expr {
        var(s, &self.monitor, &self.model.operations["initial_state"].1)
    }

    fn tag(&self, s: &Span, id: &VarIdent) -> Option<Expr> {
        self.tags
            .contains(id)
            .then(|| var(s, &tag_name(id), &self.model.operations["owner"].1))
    }

    fn check_binding(&self, s: &Span, id: &VarIdent, out: &mut Vec<Stmt>) {
        if self.uninitialized_decls.contains(id) {
            out.push(self.check(
                s,
                var(s, &ready_name(id), &bool_typ()),
                "loan check: reference must be initialized at this use".into(),
            ));
        }
    }

    fn check_dereference(&self, p: &Place, out: &mut Vec<Stmt>) {
        match &p.x {
            PlaceX::Field(_, base) | PlaceX::Index(base, ..) => self.check_dereference(base, out),
            PlaceX::DerefMut(base) | PlaceX::DerefValue(ValueDeref::Shared, _, base) => {
                if let PlaceX::Local(id) = &base.x {
                    self.check_binding(&p.span, id, out);
                }
            }
            _ => {}
        }
    }

    fn name(&mut self, s: &Span, out: &mut Vec<Stmt>) -> Expr {
        let mut at_creation = Vec::new();
        let name = self.reserve_name(s, out, &mut at_creation);
        out.extend(at_creation);
        name
    }

    // The snapshot must be visible on return from a call, but its serial is
    // consumed only when the protected loan is created, after operand evaluation.
    fn reserve_name(
        &mut self,
        s: &Span,
        scope: &mut Vec<Stmt>,
        at_creation: &mut Vec<Stmt>,
    ) -> Expr {
        self.reserved_sites += 1;
        if let Some((names,used))=&mut self.nested_names {
            let assigned=names.get(*used);
            *used+=1;
            if let Some(name)=assigned {return name.clone()}
        }
        let site = self.next_site;
        self.next_site += 1;
        if let Some(key) = self.input.as_ref().and_then(|i| i.frame_key.as_ref())
            .or_else(|| self.shared_group.as_ref()?.private.as_ref().map(|(_, key)| key)) {
            return self.model.call(s, "ln", vec![integer(s, site), key.clone(), integer(s, 1)]);
        }
        let serial = if let Some(frame) = &self.loop_frame {
            let slot = frame.next.clone();
            let next = var(s, &slot, &crate::ast_util::int_typ());
            let id = self.temp("loan_reserved_serial%");
            let value = var(s, &id, &next.typ);
            scope.push(uninitialized_spec(s, id.clone(), &next.typ));
            at_creation.push(assign_local(s, id, next.clone()));
            let rhs = next.new_x(ExprX::Binary(
                BinaryOp::Arith(ArithOp::Add(OverflowBehavior::Allow)),
                next.clone(),
                integer(s, 1),
            ));
            at_creation.push(assign_local(s, slot, rhs));
            value
        } else {
            integer(s, 0)
        };
        self.model
            .call(s, "ln", vec![integer(s, site), serial, integer(s, 0)])
    }

    fn when_admitted(&self, s: &Span, obligation: Expr) -> Expr {
        let domain = self.input.as_ref().map(|i| &i.admitted)
            .or_else(|| self.shared_group.as_ref().map(|g| &g.admitted));
        match domain {
            Some(admitted) => mk_implies(s, admitted, &obligation),
            None => obligation,
        }
    }

    fn check(&self, s: &Span, obligation: Expr, message: String) -> Stmt {
        let expr = self.when_admitted(s, obligation);
        stmt(SpannedTyped::new(
            s,
            &unit_typ(),
            ExprX::AssertAssume {
                is_assume: false,
                expr,
                msg: Some(error(s, message)),
            },
        ))
    }

    fn check_readable_input(&self, s: &Span, fun: &Fun, parent: &Expr, out: &mut Vec<Stmt>) {
        if self.model.readable_inputs.contains_key(fun) {
            let query = surface::Observation::Permission(parent.clone(), false);
            out.push(self.check(s, query.lower(self.model, s, &self.state(s)), READ_ENTRY.into()));
        }
    }

    fn transition(&self, s: &Span, pre: Expr, post: Expr, operation: &str) -> Vec<Stmt> {
        let assign = ExprX::Assign {
            place: SpannedTyped::new(s, &post.typ, PlaceX::Local(self.monitor.clone())),
            rhs: post.clone(),
            op: None,
            typ: post.typ.clone(),
            resolve: false,
        };
        vec![
            self.check(s, pre, format!("loan check: {operation} must be permitted")),
            stmt(SpannedTyped::new(s, &unit_typ(), assign)),
        ]
    }

    fn allocate(&mut self, s: &Span, local: &VarIdent, typ: &Typ) -> Option<Vec<Stmt>> {
        let width = if self.function_handles.contains(local) && is_function_handle(typ) {
            self.model.operations.get("thin_pointer_bytes")?;
            self.model.call(s, "thin_pointer_bytes", vec![])
        } else {
            integer(s, self.model.width(typ)?)
        };
        let mut stmts = Vec::new();
        let site = self.next_site;
        let name = self.name(s, &mut stmts);
        let m = self.state(s);
        let tag = self
            .model
            .call(s, "owner", vec![m.clone(), name.clone(), width.clone()]);
        let args = vec![m, name];
        stmts.push(bind(s, tag_name(local), tag, Mode::Spec));
        stmts.extend(self.transition(
            s,
            self.model.call(s, "fresh_ok", args.clone()),
            self.model.call(s, "after_alloc", args),
            "allocation",
        ));
        self.tags.insert(local.clone());
        self.active.push(LiveOwner { id: local.clone(), width, allocation_site: site });
        Some(stmts)
    }

    fn deallocate(&self, s: &Span, id: &VarIdent) -> Option<Vec<Stmt>> {
        let args = vec![self.state(s), self.tag(s, id)?];
        Some(self.transition(
            s,
            self.model.call(s, "dealloc_ok", args.clone()),
            self.model.call(s, "after_dealloc", args),
            "deallocation",
        ))
    }

    /// Scalar locals that never acquire an address need no monitor operations.
    /// A dereference must have a shadow from the very reference being used.
    fn index_value(&self, value: &Expr) -> Option<Expr> {
        match &value.x {
            ExprX::Const(Constant::Int(_)) => Some(value.clone()),
            ExprX::ReadPlace(p, k)
                if let PlaceX::Local(v) = &p.x
                    && !self.owners.contains(v)
                    && matches!(self.info.read_kind_finals.get(&k.id), Some(ReadKind::Copy)) =>
            {
                Some(var(&value.span, v, &p.typ))
            }
            _ => None,
        }
    }

    // For these array and slice places the index is a literal or an unaliased scalar
    // local. It cannot change between the source check and the shadow event.
    fn check_indices(&self, p: &Place) -> Option<Vec<Stmt>> {
        if let PlaceX::Field(_, base) = &p.x {
            return self.check_indices(base);
        }
        let PlaceX::Index(base, i, kind, bounds) = &p.x else {
            return Some(vec![]);
        };
        let mut checks = self.check_indices(base)?;
        let index = self.index_value(i)?;
        if matches!(bounds, BoundsCheck::Error) {
            checks.push(crate::place_preconditions::index_bound(
                &p.span,
                &crate::ast_util::place_to_spec_expr(base),
                &index,
                *kind,
            ));
        }
        Some(checks)
    }

    fn place_tag(&self, p: &Place) -> Option<Option<Expr>> {
        match &p.x {
            PlaceX::Local(v)
                if plain_storage(&p.typ, &self.model.layouts) && !self.owners.contains(v) =>
            {
                Some(None)
            }
            PlaceX::Local(v) if self.owners.contains(v) => Some(Some(self.tag(&p.span, v)?)),
            PlaceX::Index(base, i, _, _) => {
                let tag = self.place_tag(base)?;
                let index = self.index_value(i)?;
                let width = integer(&p.span, self.model.width(&p.typ)?);
                Some(tag.map(|t| self.model.call(&p.span, "element", vec![t, index, width])))
            }
            PlaceX::Field(f, base) => {
                let layout = self.model.frozen_layouts.get(&f.datatype)?;
                let (_, offset, width) =
                    layout.fields.iter().find(|(name, ..)| name == &f.field)?;
                let offset = integer(&p.span, usize::try_from(*offset).ok()?);
                let width = integer(&p.span, usize::try_from(*width).ok()?);
                Some(
                    self.place_tag(base)?
                        .map(|t| self.model.call(&p.span, "project", vec![t, offset, width])),
                )
            }
            PlaceX::DerefMut(base) | PlaceX::DerefValue(ValueDeref::Shared, _, base) => {
                if let Some((holder, field)) = stored::holder_field(base) {
                    return Some(Some(self.field_tag(&p.span, holder, &field.field)?));
                }
                let PlaceX::Local(v) = &base.x else {
                    return None;
                };
                Some(Some(self.tag(&p.span, v)?))
            }
            _ => None,
        }
    }

    fn load_stored_slot(&self, p: &Place) -> Option<Vec<Stmt>> {
        let s = &p.span;
        if let PlaceX::DerefMut(slot) | PlaceX::DerefValue(ValueDeref::Shared, _, slot) = &p.x
            && stored::holder_field(slot).is_some() {
            let load = vec![self.state(s), self.place_tag(slot)??, mk_bool(s, false)];
            return Some(self.transition(s, self.model.call(s, "access_ok", load.clone()),
                self.model.call(s, "after_access", load), "read"));
        }
        Some(vec![])
    }

    fn access(&self, p: &Place, write: bool) -> Option<Vec<Stmt>> {
        // Pointer-field writes must go through replace_field, which updates
        // the slot's provenance on the same control-flow path.
        if is_borrowed_resource_type(&p.typ) && matches!(&p.x, PlaceX::Field(..)) { return None; }
        self.place_access(p, write)
    }

    fn place_access(&self, p: &Place, write: bool) -> Option<Vec<Stmt>> {
        let Some(tag) = self.place_tag(p)? else {
            return Some(vec![]);
        };
        // A copy of a plain, padding-free record touches the entire projected
        // range. Padding and values with embedded references need their own rule.
        if record_access(&p.typ) && !self.model.copy_record(&p.typ) {
            // Replacing a whole record needs no Copy implementation. Require
            // a confirmed layout without padding, embedded loans or Drop.
            if !write || !self.model.plain_value(&p.typ) || !borrowable_range(&p.typ, &self.model.unpadded) {
                return None;
            }
        }
        let s = &p.span;
        let args = vec![self.state(s), tag, mk_bool(s, write)];
        let mut checks = self.check_indices(p)?;
        checks.extend(self.load_stored_slot(p)?);
        self.check_dereference(p, &mut checks);
        let checked_read = !write && (self.shared_group.as_ref().is_some_and(|g| g.private.is_some())
            || self.input.as_ref().is_some_and(|p| p.frame_key.is_some()));
        let post = if checked_read {
            self.model.call(s, "checked_frozen_read", args[..2].to_vec())
        } else {
            self.model.call(s, "after_access", args.clone())
        };
        checks.extend(self.transition(
            s,
            self.model.call(s, "access_ok", args),
            post,
            if write { "write" } else { "read" },
        ));
        Some(checks)
    }

    fn copy_tag(
        &mut self,
        s: &Span,
        src: &VarIdent,
        dest: &VarIdent,
        typ: &Typ,
    ) -> Option<Vec<Stmt>> {
        // Moving a mutable reference also consumes the source place.
        if !matches!(&**typ, TypX::Decorate(TypDecoration::Ref, _, _)) {
            return None;
        }
        let parent = self.tag(s, src)?;
        let mut out = vec![];
        self.check_binding(s, src, &mut out);
        self.retag(s, parent, dest, false, &mut out);
        self.inherit_fields(src, dest);
        Some(out)
    }

    fn reference(&mut self, init: &Place, dest: &VarIdent) -> Option<Vec<Stmt>> {
        let PlaceX::Temporary(mut_expr) = &init.x else {
            let PlaceX::Local(src) = &init.x else {
                return None;
            };
            return self.copy_tag(&init.span, src, dest, &init.typ);
        };
        let mut e = mut_expr;
        while let ExprX::EvalAndResolve(value, _) = &e.x {
            e = value;
        }
        if let ExprX::Call {
            target: CallTarget::Fun(CallTargetKind::Static, _, _, _, attrs),
            args,
            body: None,
            post_args: None,
        } = &e.x
            && attrs.array_to_slice_coercion
        {
            // MIR materializes the unsized reference in a temporary. The
            // allocation and extent stay the same, but the new fat reference
            // has its own tag, even when it is passed directly to a callee.
            let [array_ref] = args.as_slice() else {
                return None;
            };
            let operand = self.temp("loan_array_operand%");
            let mut out = self.reference(&PlaceX::spec_temporary(array_ref.clone()), &operand)?;
            self.retag(&e.span, self.tag(&e.span, &operand)?, dest,
                matches!(&*e.typ, TypX::MutRef(_)), &mut out);
            return Some(out);
        }
        let (p, mutable) = match &e.x {
            ExprX::BorrowMut(p) => (p, true),
            ExprX::ReadPlace(p, k)
                if matches!(
                    self.info.read_kind_finals.get(&k.id),
                    Some(ReadKind::ImmutBor)
                ) =>
            {
                (p, false)
            }
            ExprX::ReadPlace(p, _) if let PlaceX::Local(src) = &p.x => {
                return self.copy_tag(&e.span, src, dest, &p.typ);
            }
            _ => return None,
        };
        // Retagging a frozen shared aggregate covers its sized storage,
        // including padding. Moving or copying its fields is a different
        // operation. A frozen holder's outer retag covers its sized storage.
        // Loading a stored pointer uses its actual field extent.
        let stored_record = matches!(&*p.typ, TypX::Datatype(dt, ..) if self.model.stored_records.contains_key(dt));
        let sized_slice_element = matches!(&*p.typ, TypX::Primitive(Primitive::Slice, elems)
            if matches!(elems.as_slice(), [element] if size(element).is_some()))
            && matches!(&p.x, PlaceX::DerefMut(_) | PlaceX::DerefValue(ValueDeref::Shared, _, _));
        let handle_slot = !mutable && is_function_handle(&p.typ)
            && matches!(&p.x, PlaceX::Local(v) if self.function_handles.contains(v));
        if !sized_slice_element && !handle_slot && !borrowable_range(&p.typ, &self.model.unpadded)
            && !stored_record && (mutable || !plain_storage(&p.typ, &self.model.layouts)) {
            return None;
        }
        let s = &e.span;
        let mut bounds = self.check_indices(p)?;
        bounds.extend(self.load_stored_slot(p)?);
        self.check_dereference(p, &mut bounds);
        let parent = if let Some(Some(parent)) = self.place_tag(p) {
            match &p.x {
                PlaceX::Local(v) => self.inherit_fields(v, dest),
                PlaceX::DerefValue(ValueDeref::Shared, _, base) | PlaceX::DerefMut(base)
                    if let PlaceX::Local(v) = &base.x => self.inherit_fields(v, dest),
                _ => {}
            }
            parent
        } else if let PlaceX::DerefValue(ValueDeref::Shared, _, base) = &p.x
            && matches!(&base.x, PlaceX::Temporary(_))
        {
            // f(&x) can contain an explicit borrow in a temporary followed by
            // the compiler's argument reborrow. Both create distinct loans.
            let id = self.temp("loan_operand_ref%");
            bounds.extend(self.reference(base, &id)?);
            self.inherit_fields(&id, dest);
            self.tag(s, &id)?
        } else {
            return None;
        };
        let mut parent = parent;
        if mutable && let Some(elided) = self.info.elided_mut_borrows.get(&e.span.id) {
            let crate::resolution_inference::ElidedMutBorrows::SamePlace(spans) = elided else {
                return None;
            };
            for inner in spans {
                let id = self.temp("loan_elided_mut%");
                self.retag(inner, parent, &id, true, &mut bounds);
                parent = self.tag(inner, &id)?;
            }
        }
        self.retag(s, parent, dest, mutable, &mut bounds);
        Some(bounds)
    }

    fn retag(&mut self, s: &Span, parent: Expr, dest: &VarIdent, mutable: bool, out: &mut Vec<Stmt>) {
        let name = self.name(s, out);
        self.retag_named(s, parent, dest, name, mutable, out);
    }

    fn retag_named(&mut self, s: &Span, parent: Expr, dest: &VarIdent, name: Expr, mutable: bool, out: &mut Vec<Stmt>) {
        let m = self.state(s);
        if !mutable && (self.shared_group.as_ref().is_some_and(|g| g.private.is_some())
            || self.input.as_ref().is_some_and(|p| p.frame_key.is_some())
            || self.loop_frame.is_some()) {
            let tag = self.model.call(s, "child", vec![m.clone(), parent.clone(), name.clone()]);
            out.push(bind(s, tag_name(dest), tag, Mode::Spec));
            let mut args = vec![m, parent, name];
            let ok = self.model.call(s, "read_borrow_ok", args.clone());
            args.extend([mk_bool(s, false), mk_bool(s, false)]);
            let op = if self.shared_group.as_ref().is_some_and(|g| g.private.is_some()) {
                "checked_shared_step"
            } else { "checked_read_borrow" };
            out.extend(self.transition(s, ok, self.model.call(s, op, args), "shared borrow"));
            self.tags.insert(dest.clone());
            return;
        }
        let perm = self.model.call(
            s,
            "init_perm",
            vec![
                m.clone(),
                parent.clone(),
                self.model.call(s, "frz", vec![]),
                mk_bool(s, mutable),
                mk_bool(s, false),
            ],
        );
        let args = vec![m.clone(), parent.clone(), name.clone(), perm.clone()];
        out.push(bind(
            s,
            tag_name(dest),
            self.model.call(s, "child", vec![m, parent, name]),
            Mode::Spec,
        ));
        let pre = self.model.call(s, "borrow_ok", args.clone());
        let mut args = args;
        args.push(mk_bool(s, false));
        out.extend(self.transition(
            s,
            pre,
            self.model.call(s, "borrowed", args),
            if mutable {
                "mutable borrow"
            } else {
                "shared borrow"
            },
        ));
        self.tags.insert(dest.clone());
    }

    /// Evaluate an expression that chooses a reference. Both the value
    /// and its tag travel through the very same branch. In particular, the
    /// guard is evaluated once, before any borrow in the selected arm.
    fn reference_arm(&mut self, e: &Expr, slot: &VarIdent) -> Option<Expr> {
        match &e.x {
            ExprX::Block(stmts, Some(tail)) if stmts.is_empty() => {
                let value = self.reference_arm(tail, slot)?;
                Some(e.new_x(ExprX::Block(stmts.clone(), Some(value))))
            }
            ExprX::If(test, yes, Some(no)) => {
                let test = self.expr(test)?;
                let initial = self.initialized_refs.clone();
                let origins = self.readable_origins.clone();
                let yes = self.reference_arm(yes, slot)?;
                let yes_init = std::mem::replace(&mut self.initialized_refs, initial);
                let yes_origins = std::mem::replace(&mut self.readable_origins, origins);
                let no = self.reference_arm(no, slot)?;
                self.initialized_refs.retain(|v| yes_init.contains(v));
                self.readable_origins.retain(|v, p| yes_origins.get(v).is_some_and(|q| Arc::ptr_eq(p, q)));
                Some(e.new_x(ExprX::If(test, yes, Some(no))))
            }
            _ => {
                let value = self.temp("loan_arm_result%");
                let (mut setup, init) = self.reference_initializer(&PlaceX::spec_temporary(e.clone()), &value)?;
                let PlaceX::Temporary(rhs) = &init.x else { return None };
                let result = var(&e.span, &value, &rhs.typ);
                setup.push(bind(&e.span, value.clone(), rhs.clone(), Mode::Exec));
                setup.push(assign_local(&e.span, slot.clone(), self.tag(&e.span, &value)?));
                Some(mk_block(&e.span, setup, Some(result)))
            }
        }
    }

    /// A call computes both the actual Rust value and the tag it delivers.
    /// Keep its evaluation in the initializer so the call is executed once.
    fn reference_initializer(&mut self, init: &Place, id: &VarIdent) -> Option<(Vec<Stmt>, Place)> {
        // Rust can insert a reborrow around a block, e.g. the else arm of
        // a reference-valued `if`. A block without statements changes no
        // local scope, so instrument its tail and retain the original node.
        if let PlaceX::Temporary(e) = &init.x
            && let ExprX::Block(stmts, Some(tail)) = &e.x
            && stmts.is_empty() {
            let (setup, place) = self.reference_initializer(&PlaceX::spec_temporary(tail.clone()), id)?;
            let PlaceX::Temporary(tail) = &place.x else { return None; };
            let block = e.new_x(ExprX::Block(stmts.clone(), Some(tail.clone())));
            return Some((setup, init.new_x(PlaceX::Temporary(block))));
        }
        if let PlaceX::Temporary(e) = &init.x
            && matches!(&e.x, ExprX::If(_, _, Some(_)))
            && matches!(&*e.typ, TypX::Decorate(TypDecoration::Ref, ..)) {
            let slot = tag_name(id);
            let decl = uninitialized_spec(&e.span, slot.clone(), &self.model.operations["owner"].1);
            let value = self.reference_arm(e, &slot)?;
            self.tags.insert(id.clone());
            return Some((vec![decl], init.new_x(PlaceX::Temporary(value))));
        }
        if let PlaceX::Temporary(value) = &init.x
            && let ExprX::ReadPlace(place, k) = &value.x
            && matches!(self.info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor))
            && let PlaceX::DerefValue(ValueDeref::Shared, pointee, base) = &place.x
            && let PlaceX::Temporary(inner) = &base.x
            && (matches!(&inner.x, ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, _, _, _, a), .. }
                        if !a.array_to_slice_coercion) || matches!(inner.x, ExprX::If(_, _, Some(_)))
                        || matches!(&inner.x, ExprX::Block(stmts, Some(_)) if stmts.is_empty())) {
            // Assignment can reborrow the delivered value. Preserve the call
            // inside its evaluated operand and derive from that operand's tag.
            let operand = self.temp("loan_ref_operand_value%");
            let (mut steps, evaluated) = self.reference_initializer(base, &operand)?;
            let PlaceX::Temporary(result) = &evaluated.x else { return None };
            let source = base.new_x(PlaceX::Local(operand.clone()));
            steps.push(bind(&inner.span, operand.clone(), result.clone(), Mode::Exec));
            self.retag(&value.span, self.tag(&value.span, &operand)?, id, false, &mut steps);
            let projected = place.new_x(PlaceX::DerefValue(ValueDeref::Shared, pointee.clone(), source));
            let reborrow = value.new_x(ExprX::ReadPlace(projected, k.clone()));
            return Some((steps, init.new_x(PlaceX::Temporary(reborrow))));
        }
        if let PlaceX::Temporary(value) = &init.x
            && let ExprX::Call { target: target @ CallTarget::Fun(CallTargetKind::Static, fun, _, _, attrs),
                                  args, post_args, body: None } = &value.x
            && !attrs.array_to_slice_coercion {
            match self.model.call_effects(fun) {
                _ if self.model.interface_calls.contains_key(fun) => {}
                Ok(effects) if effects.iter().all(|e| e.access.returns_reference()) => {}
                Ok(_) => {
                    self.missing_contract = Some((fun.clone(), value.span.clone()));
                    return None;
                }
                Err(unproved) => {
                    self.missing_contract = Some((unproved, value.span.clone()));
                    return None;
                }
            }
            let adjustments = match self.info.elided_mut_borrows.get(&value.span.id) {
                Some(crate::resolution_inference::ElidedMutBorrows::SamePlace(spans))
                    if matches!(&*value.typ, TypX::MutRef(_)) => spans.as_slice(),
                Some(_) => return None,
                None => &[],
            };
            let delivered = if adjustments.is_empty() { id.clone() } else { self.temp("loan_call_operand%") };
            let slot = tag_name(&delivered);
            let decl = uninitialized_spec(&value.span, slot.clone(), &self.model.operations["owner"].1);
            let call = self.scalar_call(value, target, args, post_args, Some(&slot))?;
            self.tags.insert(delivered.clone());
            if adjustments.is_empty() {
                return Some((vec![decl], init.new_x(PlaceX::Temporary(call))));
            }
            let actual = self.temp("loan_ref_operand_value%");
            let mut setup = vec![decl, bind(&value.span, actual.clone(), call, Mode::Exec)];
            let mut parent = self.tag(&value.span, &delivered)?;
            for (index, s) in adjustments.iter().enumerate() {
                let child = if index + 1 == adjustments.len() { id.clone() } else { self.temp("loan_elided_mut%") };
                self.retag(s, parent, &child, true, &mut setup);
                parent = self.tag(s, &child)?;
            }
            return Some((setup, init.new_x(PlaceX::Temporary(var(&value.span, &actual, &value.typ)))));
        }
        Some((self.reference(init, id)?, init.clone()))
    }

    fn block(&mut self, e: &Expr, stmts: &Stmts, tail: &Option<Expr>) -> Option<Expr> {
        let mut out = Vec::new();
        let first_owner = self.active.len();
        let first_shared = self.shared_owners.len();
        for st in stmts.iter() {
            match &st.x {
                StmtX::Expr(inner) => out.push(stmt(self.expr(inner)?)),
                // Pure ghost bindings can store a geometric observation at this
                // program point. Verus can also emit an uninitialized spec local
                // here and perform its initialization inside a proof block.
                StmtX::Decl { mode: Some((Mode::Spec, _)), init, els: None, .. } => {
                    let mut decl = st.clone();
                    if let Some(place) = init
                        && let PlaceX::Temporary(rhs) = &place.x
                        && super::surface::has_observation(rhs)
                        && let StmtX::Decl { pattern, mode, els, assert_irrefutable, .. } = &st.x
                    {
                        let lowered = self.snapshot_geometry(rhs).ok()?;
                        decl = Spanned::new(st.span.clone(), StmtX::Decl {
                            pattern: pattern.clone(),
                            mode: *mode,
                            init: Some(place.new_x(PlaceX::Temporary(lowered))),
                            els: els.clone(),
                            assert_irrefutable: *assert_irrefutable,
                        });
                    }
                    out.push(decl);
                }
                StmtX::Decl {
                    pattern,
                    mode: Some((Mode::Exec, _)),
                    init: None,
                    els: None,
                    ..
                } if let PatternX::Var(binding) = &pattern.x
                    && is_borrowed_resource_type(&binding.typ)
                    && !self.owners.contains(&binding.name) =>
                {
                    out.push(st.clone());
                    self.tags.insert(binding.name.clone());
                    self.uninitialized_decls.insert(binding.name.clone());
                    let s = &pattern.span;
                    out.push(uninitialized_spec(
                        s,
                        tag_name(&binding.name),
                        &self.model.operations["owner"].1,
                    ));
                    out.push(bind(
                        s,
                        ready_name(&binding.name),
                        mk_bool(s, false),
                        Mode::Spec,
                    ));
                }
                // Resolution inference uses a private place for a
                // discarded mutable result. Preserve its future and the
                // accompanying resolution check.
                StmtX::Decl { pattern, mode: None, init: None, els: None, .. }
                    if let PatternX::Var(b) = &pattern.x
                        && matches!(b.name.1, VarIdentDisambiguate::ResInfTemp(_))
                        && matches!(&*b.typ, TypX::MutRef(_)) =>
                {
                    out.push(st.clone());
                }
                StmtX::Decl { pattern, mode: mode @ Some((Mode::Exec, _)), init: Some(p), els: None, assert_irrefutable }
                    if matches!(pattern.x, PatternX::Wildcard)
                        && let PlaceX::WithExpr(setup, result) = &p.x
                        && let PlaceX::Local(tmp) = &result.x
                        && matches!(tmp.1, VarIdentDisambiguate::ResInfTemp(_))
                        && let ExprX::Block(steps, None) = &setup.x
                        && let [init, resolution] = steps.as_slice()
                        && let StmtX::Expr(assign) = &init.x
                        && let ExprX::Assign { place, rhs, op: None, .. } = &assign.x
                        && matches!(&place.x, PlaceX::Local(dst) if dst == tmp)
                        && matches!(&rhs.x, ExprX::Call { .. })
                        && matches!(&resolution.x, StmtX::Expr(check) if proof_observation(check)) =>
                {
                    let mut checked = assign.clone();
                    let ExprX::Assign { rhs: value, .. } = &mut Arc::make_mut(&mut checked).x else { unreachable!() };
                    *value = self.expr(rhs)?;
                    let new_setup = mk_block(&setup.span, vec![stmt(checked), resolution.clone()], None);
                    out.push(st.new_x(StmtX::Decl {
                        pattern: pattern.clone(), mode: *mode, els: None, assert_irrefutable: *assert_irrefutable,
                        init: Some(p.new_x(PlaceX::WithExpr(new_setup, result.clone()))),
                    }));
                }
                // Discarding the value still evaluates the entire invocation,
                // including the provider precondition and delivery retag.
                StmtX::Decl { pattern, mode: mode @ Some((Mode::Exec, _)), init: Some(p), els: None, assert_irrefutable }
                    if matches!(pattern.x, PatternX::Wildcard)
                        && let PlaceX::Temporary(value) = &p.x
                        && matches!(value.x, ExprX::Call { .. }) =>
                {
                    let value = self.expr(value)?;
                    out.push(st.new_x(StmtX::Decl {
                        pattern: pattern.clone(), mode: *mode, init: Some(p.new_x(PlaceX::Temporary(value))),
                        els: None, assert_irrefutable: *assert_irrefutable,
                    }));
                }
                // A function pointer (`&dyn Fn` in VIR) bound to a named item or
                // copied from such a binding designates no storage (rule FP).
                StmtX::Decl { pattern, mode: Some((Mode::Exec, _)), init: Some(p), els: None, .. }
                    if let PatternX::Var(b) = &pattern.x
                        && is_function_handle(&b.typ)
                        && match &p.x {
                            PlaceX::Temporary(v) => matches!(&v.x, ExprX::UnaryOpr(UnaryOpr::ToDyn(..), inner)
                                if matches!(&inner.x, ExprX::ExecFnByName(_))),
                            PlaceX::Local(v) => self.function_handles.contains(v),
                            _ => false,
                        } =>
                {
                    let selected = match &p.x {
                        PlaceX::Temporary(value) => {
                            let (fun, _) = super::returned_dependency::coerced_fn_item(value)?;
                            self.target_index(&p.span, fun)
                        }
                        PlaceX::Local(v) => self.handle_selectors.get(v)?.clone(),
                        _ => return None,
                    };
                    // Snapshot the selector at copy time. The source can be
                    // reassigned afterwards, independently of the copy.
                    let slot = self.temp("loan_handle_copy%");
                    self.handle_selectors.insert(b.name.clone(), var(&p.span, &slot, &selected.typ));
                    out.push(bind(&p.span, slot, selected, Mode::Spec));
                    self.function_handles.insert(b.name.clone());
                    out.push(st.clone());
                    if self.owners.contains(&b.name) {
                        out.extend(self.allocate(&pattern.span, &b.name, &b.typ)?);
                    }
                }
                // A conditional selecting between function handles (a join,
                // requirement 9): only its condition is evaluated against
                // memory; each branch designates no storage.
                StmtX::Decl {
                    pattern,
                    mode: mode @ Some((Mode::Exec, _)),
                    init: Some(p),
                    els: None,
                    assert_irrefutable,
                } if let PatternX::Var(b) = &pattern.x
                        && is_function_handle(&b.typ)
                        && let PlaceX::Temporary(v) = &p.x
                        && handle_shape(v, &self.function_handles) =>
                {
                    let slot = self.temp("loan_handle_selector%");
                    let ty = crate::ast_util::int_typ();
                    out.push(uninitialized_spec(&v.span, slot.clone(), &ty));
                    let value = self.handle_value(v, &slot)?;
                    self.handle_selectors.insert(b.name.clone(), var(&v.span, &slot, &ty));
                    if self.owners.contains(&b.name) { return None; }
                    self.function_handles.insert(b.name.clone());
                    out.push(st.new_x(StmtX::Decl {
                        pattern: pattern.clone(),
                        mode: *mode,
                        init: Some(p.new_x(PlaceX::Temporary(value))),
                        els: None,
                        assert_irrefutable: *assert_irrefutable,
                    }));
                }
                StmtX::Decl {
                    pattern,
                    mode: mode @ Some((Mode::Exec, _)),
                    init: Some(p),
                    els: None,
                    assert_irrefutable,
                } if let PatternX::Var(b) = &pattern.x => {
                    if let PlaceX::Temporary(v) = &p.x
                        && let ExprX::Ctor(dt, variant, fields, None) = &v.x
                        && b.user_mut != Some(true) && matches!(&b.by_ref, ByRef::No)
                        && !self.owners.contains(&b.name)
                        && (matches!(dt, Dt::Tuple(_)) || self.model.handle_records.contains(dt))
                        && fields.iter().any(|f| is_function_handle(&f.a.typ))
                        && fields.iter().all(|f| matches!(&*f.a.typ, TypX::Bool | TypX::Int(_))
                            || (is_function_handle(&f.a.typ) && handle_shape(&f.a, &self.function_handles)))
                    {
                        // No addresses of these fields escape. Each noncapturing
                        // item still owes refinement when stored. At a subsequent
                        // load the consumer sees only the advertised interface.
                        let checked = fields.iter().map(|f| Some(f.new_a(self.expr(&f.a)?)))
                            .collect::<Option<Vec<_>>>()?;
                        let value = v.new_x(ExprX::Ctor(dt.clone(), variant.clone(), Arc::new(checked), None));
                        self.handle_holders.insert(b.name.clone());
                        out.push(st.new_x(StmtX::Decl {
                            pattern: pattern.clone(), mode: *mode,
                            init: Some(p.new_x(PlaceX::Temporary(value))),
                            els: None, assert_irrefutable: *assert_irrefutable,
                        }));
                    } else if is_function_handle(&b.typ) && let PlaceX::Temporary(v) = &p.x
                        && matches!(&v.x, ExprX::Call { .. })
                    {
                        // A checked getter's value is opaque at the call site.
                        // Never infer a concrete provider from its signature.
                        let value = self.expr(v)?;
                        if self.owners.contains(&b.name) { return None; }
                        self.function_handles.insert(b.name.clone());
                        out.push(st.new_x(StmtX::Decl {
                            pattern: pattern.clone(), mode: *mode,
                            init: Some(p.new_x(PlaceX::Temporary(value))),
                            els: None, assert_irrefutable: *assert_irrefutable,
                        }));
                    } else if matches!(&*b.typ, TypX::Datatype(..))
                        && let Some(packed) = self.packed_type(&b.typ)
                        && b.user_mut == Some(false) && matches!(b.by_ref, ByRef::No)
                        && let PlaceX::Temporary(ctor) = &p.x
                    {
                        let value = self.variant_value(&b.name, ctor, &packed, &mut out)?;
                        out.push(st.new_x(StmtX::Decl {
                            pattern: pattern.clone(), mode: *mode,
                            init: Some(p.new_x(PlaceX::Temporary(value))),
                            els: None, assert_irrefutable: *assert_irrefutable,
                        }));
                    } else if is_borrowed_resource_type(&b.typ) {
                        let (setup, init) = self.reference_initializer(p, &b.name)?;
                        out.extend(setup);
                        self.initialized_refs.insert(b.name.clone());
                        if let PlaceX::Temporary(value) = &p.x {
                            self.remember_borrow(&b.name, value);
                        }
                        if b.user_mut == Some(false)
                            && let PlaceX::Temporary(value) = &p.x
                            && let ExprX::ReadPlace(source, kind) = &value.x
                            && matches!(
                                self.info.read_kind_finals.get(&kind.id),
                                Some(ReadKind::ImmutBor)
                            )
                            && let PlaceX::Local(owner) = &source.x
                            && self.owners.contains(owner)
                        {
                            self.shared_owners.push((b.name.clone(), owner.clone()));
                        }
                        out.push(Spanned::new(st.span.clone(), StmtX::Decl {
                            pattern: pattern.clone(), mode: *mode, init: Some(init),
                            els: None, assert_irrefutable: *assert_irrefutable,
                        }));
                        self.check_slice_width(&pattern.span, &b.name, &b.typ, &mut out)?;
                    } else if matches!(&*b.typ, TypX::Datatype(dt, ..) if self.model.stored_records.contains_key(dt)) {
                        self.stored_record(st, p, &b.name, &mut out)?;
                    } else {
                        if !plain_storage(&b.typ, &self.model.layouts) {
                            return None;
                        }
                        let mut st = st.clone();
                        if let PlaceX::Temporary(value) = &p.x {
                            let value = self.expr(value)?;
                            st = Spanned::new(
                                st.span.clone(),
                                StmtX::Decl {
                                    pattern: pattern.clone(),
                                    mode: *mode,
                                    init: Some(SpannedTyped::new(
                                        &p.span,
                                        &p.typ,
                                        PlaceX::Temporary(value),
                                    )),
                                    els: None,
                                    assert_irrefutable: *assert_irrefutable,
                                },
                            );
                        } else {
                            out.extend(self.access(p, false)?);
                        }
                        out.push(st);
                        if self.owners.contains(&b.name) {
                            out.extend(self.allocate(&pattern.span, &b.name, &b.typ)?);
                        }
                    }
                }
                _ => return None,
            }
        }
        let tail = match tail {
            Some(t) => Some(self.expr(t)?),
            None => None,
        };
        let tail = self.exit(&e.span, first_owner, &mut out, tail, false)?;
        self.active.truncate(first_owner);
        self.shared_owners.truncate(first_shared);
        Some(e.new_x(ExprX::Block(Arc::new(out), tail)))
    }

    fn temp(&mut self, name: &str) -> VarIdent {
        let id = VarIdent(
            Arc::new(name.into()),
            VarIdentDisambiguate::VirTemp(self.next_site as u64),
        );
        self.next_site += 1;
        id
    }

    fn scalar_call(
        &mut self,
        e: &Expr,
        target: &CallTarget,
        args: &Exprs,
        post_args: &Option<Expr>,
        delivered_slot: Option<&VarIdent>,
    ) -> Option<Expr> {
        let fun = super::retained::resolved_callee(target)?;
        if self.model.interface_calls.contains_key(fun) || self.model.effect_aliases.contains_key(fun) {
            let (callee, fields) = args.split_last()?;
            let args = Arc::new(fields.to_vec());
            if let Some(v) = super::fn_pointer::callee_local(callee) {
                let selector = self.handle_selectors.get(v).cloned();
                return self.evaluated_call(e, target, &args, post_args, delivered_slot, selector);
            }
            if !handle_shape(callee, &self.function_handles) { return None; }
            let id = super::fn_pointer::callee_temp(&e.span);
            let slot = self.temp("loan_inline_selector%");
            let ty = crate::ast_util::int_typ();
            let selected = var(&callee.span, &slot, &ty);
            let value = self.handle_value(callee, &slot)?;
            let before = vec![
                uninitialized_spec(&callee.span, slot, &ty),
                bind(&callee.span, id, value, Mode::Exec),
            ];
            let invocation = self.evaluated_call(e, target, &args, post_args, delivered_slot, Some(selected))?;
            return Some(mk_block(&e.span, before, Some(invocation)));
        }
        self.evaluated_call(e, target, args, post_args, delivered_slot, None)
    }

    fn evaluated_call(
        &mut self,
        e: &Expr,
        target: &CallTarget,
        args: &Exprs,
        post_args: &Option<Expr>,
        delivered_slot: Option<&VarIdent>,
        selector: Option<Expr>,
    ) -> Option<Expr> {
        // Keep the executable trait call and its original operand adjustments.
        // The monitor may consume a contract from the selected implementation.
        let mut fun = super::retained::resolved_callee(target)?;
        let model = self.model;
        if let Some(width) = model.interface_calls.get(fun) {
            return self.pointer_interface_call(e, target, args, post_args, *width, delivered_slot);
        }
        if let Some(alias_targets) = model.effect_aliases.get(fun) {
            // Requirement 9: a call through an obligation-free pointer takes
            // its targets' own proved effects; nothing is synthesized here.
            // Under the removed-guarantee control every call goes through the
            // join path, which then assumes nothing about the outcome.
            let projection = alias_targets.len() == 1 && model.effects.get(&alias_targets[0])
                .is_some_and(|e| matches!(e.access, ScalarLoanAccess::SharedProjection { .. }));
            if (model.control && !projection) || alias_targets.len() > 1 {
                return self.pointer_join_call(e, target, args, post_args, alias_targets, delivered_slot, selector);
            }
            fun = &alias_targets[0];
        }
        if *fun == crate::fun!(CrateId::Vstd => "array"; "array_fill_for_copy_types")
            && let [element] = args.as_slice()
            && matches!(&*element.typ, TypX::Bool | TypX::Int(_))
            && matches!(&*e.typ, TypX::Primitive(Primitive::Array, ts)
                if matches!(ts.as_slice(), [t, _] if crate::ast_util::types_equal(t, &element.typ)))
            && post_args.is_none() {
            // Rust evaluates the operand of [value; N] once. Repeating a
            // primitive value cannot retag a reference or access caller storage.
            return Some(e.new_x(ExprX::Call { target: target.clone(),
                args: Arc::new(vec![self.expr(element)?]), post_args: None, body: None }));
        }
        let identity = self.model.value_identities.contains(fun)
            && matches!(target, CallTarget::Fun(CallTargetKind::Static, _, types, ..)
                if matches!(types.as_slice(), [t] if crate::ast_util::types_equal(t, &e.typ)))
            && matches!(args.as_slice(), [x] if matches!(&*e.typ, TypX::Int(_) | TypX::Bool)
                || (is_function_handle(&e.typ) && handle_shape(x, &self.function_handles)));
        if (identity || self.model.preserving.contains(fun)) && post_args.is_none() {
            let values = args.iter().map(|a| self.expr(a)).collect::<Option<Vec<_>>>()?;
            return Some(e.new_x(ExprX::Call {
                target: target.clone(), args: Arc::new(values), post_args: None, body: None,
            }));
        }
        if self.model.value_functions.contains(fun) {
            self.missing_contract = Some((fun.clone(), e.span.clone()));
            return None;
        }
        if self.nested_names.is_none() && self.input.as_ref().is_some_and(|i| i.frame_key.is_none()) {
            // A protected leaf currently supplies only its own fresh name.
            return None;
        }
        let Some(mut effect) = self.model.effects.get(fun).cloned() else {
            if self.model.scalar_functions.contains(fun) {
                self.missing_contract = Some((fun.clone(), e.span.clone()));
            }
            return None;
        };
        if let ScalarLoanAccess::GenericArgumentReturn { type_parameter, mutable } = effect.access {
            let CallTarget::Fun(CallTargetKind::Static, _, types, ..) = target else { return None };
            let ty = types.get(type_parameter)?;
            if !self.model.plain_value(ty) || !borrowable_range(ty, &self.model.unpadded) { return None; }
            effect.width = self.model.width(ty)?;
            effect.access = if mutable { ScalarLoanAccess::MutableReturnArgument }
                            else { ScalarLoanAccess::SharedReturnCopy };
        }
        self.readable_origins.clear();
        if let ScalarLoanAccess::ScalarFrame { mutable, statics, promoted } = &effect.access {
            return scalar_frame::invoke(self, e, fun, target, args, post_args,
                &effect, *mutable, statics, *promoted);
        }
        if let ScalarLoanAccess::SharedProjection { inputs, sites, promoted, .. } = &effect.access {
            return projection::invoke(self, e, target, args, post_args, inputs,
                effect.parameter, *sites, *promoted, delivered_slot);
        }
        if let ScalarLoanAccess::ParameterReturn { inputs, mutable, actions, path } = &effect.access {
            if self.input.is_some() { return None; }
            return shared_group::call_mixed(self, e, target, args, post_args, inputs, mutable, actions, Some(path), delivered_slot);
        }
        if let ScalarLoanAccess::SharedParameters { inputs, reads } = &effect.access {
            return shared_group::call(self,e,target,args,post_args,inputs,reads);
        }
        if let ScalarLoanAccess::MixedParameters { inputs, mutable, actions } = &effect.access {
            if self.input.is_some() { return None; }
            return shared_group::call_mixed(self,e,target,args,post_args,inputs,mutable,actions,None,None);
        }
        if let ScalarLoanAccess::MutableSlice { actions } = &effect.access {
            if self.input.is_some() { return None; }
            return slice_effect::call(self,e,target,args,post_args,&effect,actions);
        }
        if !effect.access.is_shared() {
            if self.input.as_ref().is_some_and(|i| i.frame_key.is_none() || i.access.is_shared())
                && self.nested_names.is_none() {
                return None;
            }
            return self.mutable_call(e, target, fun, args, post_args, &effect, delivered_slot);
        }
        let mut out = Vec::new();
        let mut saved = Vec::new();
        let mut parent = None;
        let mut stored = None;
        for (i, arg) in args.iter().enumerate() {
            let id = self.temp("loan_call_value%");
            let value = if i == effect.parameter {
                let (setup, init) = self.reference_initializer(&PlaceX::spec_temporary(arg.clone()), &id)?;
                let PlaceX::Temporary(evaluated) = &init.x else { return None };
                out.extend(setup);
                parent = self.tag(&arg.span, &id);
                if let ScalarLoanAccess::SharedReturnStored(slot) = &effect.access {
                    stored = Some(self.field_tag(&arg.span, &id, &slot.field)?);
                }
                evaluated.clone()
            } else {
                self.expr(arg)?
            };
            saved.push(var(&arg.span, &id, &value.typ));
            out.push(bind(&arg.span, id, value, Mode::Exec));
        }
        let s = &e.span;
        let parent = parent?;
        self.check_readable_input(s, fun, &parent, &mut out);
        let name = self.name(s, &mut out);
        let return_names = shared_return::Names::new(s, self.model, &effect.access, |i| saved.get(i).cloned(), stored, |_| self.name(s, &mut out));
        out.push(self.check(
            s,
            self.model.entry_condition(
                s,
                &effect,
                self.state(s),
                parent.clone(),
                name.clone(),
                saved.get(effect.parameter)?,
                return_names.as_ref(),
            ),
            "loan check: the call must establish the protected shared argument".into(),
        ));
        let id = self.temp("loan_call_result%");
        let result = var(s, &id, &e.typ);
        let saved = Arc::new(saved);
        out.push(bind(
            s,
            id,
            e.new_x(ExprX::Call {
                target: target.clone(),
                args: saved.clone(),
                post_args: post_args.clone(),
                body: None,
            }),
            Mode::Exec,
        ));
        let effect_args = vec![self.state(s), parent.clone(), name];
        if let Some(names) = return_names {
            self.deliver_reference(s, &mut out, effect_args, &names, false, delivered_slot,
                fun, |i| saved.get(i).cloned())?;
        } else {
            let post = self.model.call(s, "shared_scalar_exit", effect_args);
            out.push(assign_local(s, self.monitor.clone(), post));
        }
        Some(mk_block(s, out, Some(result)))
    }

    /// A call through an obligation-free pointer, instrumented from its
    /// complete target set (requirement 9). Every target's proved entry
    /// condition is asserted; the outcome pair (outgoing monitor, result tag)
    /// is assumed to be one target's whole proved outcome, never a mix
    /// (requirement 2). Nothing is synthesized: a target without a proved
    /// shared-return effect leaves the call uncovered, to be retried when the
    /// target's own body certifies one. Under the removed-guarantee control
    /// (requirement 16) only the result's tag is unconstrained: the entry
    /// obligations and the outgoing monitor stay, so a use of the result that
    /// needs the callback's guarantee fails and the caller's own loans do not.
    /// A call through a pointer of unknown targets (requirement 10): the
    /// caller establishes the callback interface's entry and gets only its
    /// outcome, the joint (monitor, result tag) of one admitted provider.
    fn pointer_interface_call(
        &mut self,
        e: &Expr,
        target: &CallTarget,
        args: &Exprs,
        post_args: &Option<Expr>,
        width: usize,
        delivered_slot: Option<&VarIdent>,
    ) -> Option<Expr> {
        let model = self.model;
        let [arg] = args.as_slice() else { return None };
        if post_args.is_some() {
            return None;
        }
        if self.nested_names.is_none() && self.input.as_ref().is_some_and(|i| i.frame_key.is_none()) {
            return None;
        }
        self.readable_origins.clear();
        if !model.control && let Some(key) = self.input.as_ref().and_then(|i| i.frame_key.clone())
            && let Some(parent) = scalar_frame::single_reborrow(self, arg) {
            return scalar_frame::callback_operand(self, e, target, arg, width, key, parent, delivered_slot);
        }
        let s = &e.span;
        let mut out = Vec::new();
        let id = self.temp("loan_call_value%");
        out.extend(self.reference(&PlaceX::spec_temporary(arg.clone()), &id)?);
        let parent = self.tag(&arg.span, &id)?;
        let saved = vec![var(&arg.span, &id, &arg.typ)];
        out.push(bind(&arg.span, id, arg.clone(), Mode::Exec));
        let name = self.name(s, &mut out);
        let first = self.name(s, &mut out);
        let second = self.name(s, &mut out);
        let result_name = self.name(s, &mut out);
        let names = vec![name, integer(s, width), first, second, result_name];
        let mut entry = vec![self.state(s), parent.clone()];
        entry.extend(names.iter().cloned());
        out.push(self.check(
            s,
            model.call(s, "shared_callback_entry", entry),
            "loan check: the call must establish the callback interface of the pointer type".into(),
        ));
        let id = self.temp("loan_call_result%");
        let result = var(s, &id, &e.typ);
        out.push(bind(
            s,
            id,
            e.new_x(ExprX::Call {
                target: target.clone(),
                args: Arc::new(saved),
                post_args: None,
                body: None,
            }),
            Mode::Exec,
        ));
        let owner_typ = model.operations["owner"].1.clone();
        let loan_typ = model.operations["ln"].1.clone();
        let bool_typ = Arc::new(TypX::Bool);
        // The outcome existential in skolemized form: fresh `returned` and
        // `root`, the choice assumed, the selected outcome assigned.
        let returned_id = self.temp("loan_callback_returned%");
        let root_id = self.temp("loan_callback_root%");
        out.push(uninitialized_spec(s, returned_id.clone(), &bool_typ));
        out.push(uninitialized_spec(s, root_id.clone(), &loan_typ));
        let returned = var(s, &returned_id, &bool_typ);
        let root = var(s, &root_id, &loan_typ);
        let mut outcome = vec![self.state(s), parent];
        outcome.extend(names);
        outcome.extend([returned.clone(), root.clone()]);
        let choice = model.call(s, "shared_callback_choice", vec![self.state(s), root, integer(s, width), returned]);
        // The provider conversion proves the full sequential trace.
        // vstd::loans::frozen_result_exact proves that this compact
        // evaluation has the same pair on every admitted invocation.
        let after = model.call(s, "checked_callback", outcome.clone());
        out.push(stmt(SpannedTyped::new(s, &unit_typ(), ExprX::AssertAssume {
            is_assume: true,
            expr: self.when_admitted(s, choice),
            msg: None,
        })));
        let tag_id = self.temp("loan_transferred_tag%");
        if model.control {
            // Requirement 16: keep the monitor outcome, so the caller's own
            // loans keep their state, and drop only the guarantee about the
            // returned reference: its tag is unconstrained.
            out.push(uninitialized_spec(s, tag_id.clone(), &owner_typ));
        } else {
            out.push(bind(s, tag_id.clone(), model.call(s, "frozen_callback_tag", outcome), Mode::Spec));
        }
        let tag = var(s, &tag_id, &owner_typ);
        out.push(assign_local(s, self.monitor.clone(), after));
        let delivered = self.temp("loan_delivered_ref%");
        self.retag(s, tag, &delivered, false, &mut out);
        if let Some(slot) = delivered_slot {
            out.push(assign_local(s, slot.clone(), self.tag(s, &delivered)?));
        }
        Some(mk_block(s, out, Some(result)))
    }

    fn pointer_join_call(
        &mut self,
        e: &Expr,
        target: &CallTarget,
        args: &Exprs,
        post_args: &Option<Expr>,
        targets: &[Fun],
        delivered_slot: Option<&VarIdent>,
        selector: Option<Expr>,
    ) -> Option<Expr> {
        let model = self.model;
        let mut effects = Vec::new();
        for t in targets {
            let Some(effect) = model.effects.get(t) else {
                if model.scalar_functions.contains(t) {
                    self.missing_contract = Some((t.clone(), e.span.clone()));
                }
                return None;
            };
            effects.push(effect);
        }
        // The joined pointer type fixes one protected argument and one width
        // across targets; only shared returns with position-independent names
        // are joined here.
        let first_effect = *effects.first()?;
        let parameter = first_effect.parameter;
        if effects.iter().any(|eff| {
            eff.parameter != parameter || eff.width != first_effect.width
                || !eff.access.is_shared() || !eff.access.returns_reference()
                || matches!(eff.access, ScalarLoanAccess::SharedReturnStored(_))
        }) {
            return None;
        }
        if self.nested_names.is_none() && self.input.as_ref().is_some_and(|i| i.frame_key.is_none()) {
            return None;
        }
        self.readable_origins.clear();
        let mut out = Vec::new();
        let mut saved = Vec::new();
        let mut parent = None;
        for (i, arg) in args.iter().enumerate() {
            let id = self.temp("loan_call_value%");
            let value = if i == parameter {
                out.extend(self.reference(&PlaceX::spec_temporary(arg.clone()), &id)?);
                parent = self.tag(&arg.span, &id);
                arg.clone()
            } else {
                self.expr(arg)?
            };
            saved.push(var(&arg.span, &id, &value.typ));
            out.push(bind(&arg.span, id, value, Mode::Exec));
        }
        let s = &e.span;
        let parent = parent?;
        let name = self.name(s, &mut out);
        let mut branch_names = Vec::new();
        for effect in &effects {
            let names = shared_return::Names::new(
                s, model, &effect.access, |i| saved.get(i).cloned(), None,
                |_| self.name(s, &mut out),
            )?;
            branch_names.push(names);
        }
        let guards = targets.iter().map(|t| selector.as_ref().map(|v|
            mk_eq(s, v, &self.target_index(s, t)))).collect::<Vec<_>>();
        if let Some(any) = guards.iter().flatten().cloned().reduce(|a, b|
            a.new_x(ExprX::Logical(LogicalOp::Or, a.clone(), b))) {
            out.push(self.check(s, any,
                "loan check: the selected function must be among the proved targets".into()));
        }
        for ((effect, names), guard) in effects.iter().zip(&branch_names).zip(&guards) {
            let entry_args =
                vec![self.state(s), parent.clone(), name.clone(), integer(s, effect.width)];
            let condition = names.entry(s, model, entry_args, effect.width);
            let condition = if let Some(guard) = guard { mk_implies(s, guard, &condition) } else { condition };
            out.push(self.check(
                s,
                condition,
                "loan check: the call must establish the protected shared argument for every possible target".into(),
            ));
        }
        let id = self.temp("loan_call_result%");
        let result = var(s, &id, &e.typ);
        let saved = Arc::new(saved);
        out.push(bind(
            s,
            id,
            e.new_x(ExprX::Call {
                target: target.clone(),
                args: saved.clone(),
                post_args: post_args.clone(),
                body: None,
            }),
            Mode::Exec,
        ));
        let owner_typ = model.operations["owner"].1.clone();
        let state_typ = model.operations["initial_state"].1.clone();
        let tag_id = self.temp("loan_transferred_tag%");
        let after_id = self.temp("loan_join_state%");
        out.push(uninitialized_spec(s, tag_id.clone(), &owner_typ));
        out.push(uninitialized_spec(s, after_id.clone(), &state_typ));
        let tag = var(s, &tag_id, &owner_typ);
        let after = var(s, &after_id, &state_typ);
        {
            // Requirement 16: the control keeps each target's monitor outcome,
            // so the caller's own loans keep their state, and drops only the
            // guarantee about the returned reference: its tag is unconstrained.
            let mut disjunction: Option<Expr> = None;
            for (names, guard) in branch_names.iter().zip(&guards) {
                let effect_args = vec![self.state(s), parent.clone(), name.clone()];
                let (branch_tag, branch_post) = names.result(s, model, effect_args);
                let posts = mk_eq(s, &after, &branch_post);
                let both = if model.control {
                    posts
                } else {
                    let tags = mk_eq(s, &tag, &branch_tag);
                    tags.new_x(ExprX::Logical(LogicalOp::And, tags.clone(), posts))
                };
                let both = if let Some(guard) = guard {
                    guard.new_x(ExprX::Logical(LogicalOp::And, guard.clone(), both))
                } else { both };
                disjunction = Some(match disjunction {
                    None => both,
                    Some(d) => d.new_x(ExprX::Logical(LogicalOp::Or, d.clone(), both)),
                });
            }
            out.push(stmt(SpannedTyped::new(s, &unit_typ(), ExprX::AssertAssume {
                is_assume: true,
                expr: self.when_admitted(s, disjunction?),
                msg: None,
            })));
        }
        out.push(assign_local(s, self.monitor.clone(), after));
        let delivered = self.temp("loan_delivered_ref%");
        self.retag(s, tag, &delivered, false, &mut out);
        if let Some(slot) = delivered_slot {
            out.push(assign_local(s, slot.clone(), self.tag(s, &delivered)?));
        }
        Some(mk_block(s, out, Some(result)))
    }

    fn deliver_reference(
        &mut self,
        s: &Span,
        out: &mut Vec<Stmt>,
        effect_args: Vec<Expr>,
        names: &shared_return::Names,
        mutable: bool,
        slot: Option<&VarIdent>,
        fun: &Fun,
        scalar_at: impl Fn(usize) -> Option<Expr>,
    ) -> Option<()> {
        let parent = effect_args.get(1)?.clone();
        let incoming = self.temp("loan_transferred_tag%");
        let (return_tag, post) = if self.loop_frame.is_some() {
            names.loop_result(s, self.model, effect_args)
        } else {
            names.result(s, self.model, effect_args)
        };
        let tag = var(s, &incoming, &return_tag.typ);
        out.push(bind(s, incoming, return_tag, Mode::Spec));
        out.push(assign_local(s, self.monitor.clone(), post));
        // The postcondition describes the provider exit. Delivery creates a
        // distinct child and may change permissions at the current watch.
        self.assume_spatial_return(s, out, fun, &[parent], &tag, scalar_at)?;
        let delivered = self.temp("loan_delivered_ref%");
        self.retag(s, tag.clone(), &delivered, mutable, out);
        if let Some(slot) = slot {
            out.push(assign_local(s, slot.clone(), self.tag(s, &delivered)?));
        }
        Some(())
    }

    fn assume_spatial_return(
        &self, s: &Span, out: &mut Vec<Stmt>, fun: &Fun, parents: &[Expr], result: &Expr,
        scalar_at: impl Fn(usize) -> Option<Expr>,
    ) -> Option<()> {
        if let Some(post) = self.model.spatial_posts.get(fun) {
            for clause in post.instantiate(self.model, parents, result, &self.state(s), scalar_at).ok()? {
                out.push(stmt(SpannedTyped::new(s, &unit_typ(), ExprX::AssertAssume {
                    is_assume: true, expr: self.when_admitted(s, clause), msg: None,
                })));
            }
        }
        Some(())
    }

    fn capture_mutable_operand(&mut self, arg: &Expr, slot: &VarIdent) -> Option<Expr> {
        // A reference-returning call can be a mutable argument directly.
        // Its result tag becomes available only after that operand executes.
        if matches!(arg.x, ExprX::Call { .. }) && matches!(&*arg.typ, TypX::MutRef(_)) {
            let value = self.temp("loan_nested_mut_operand%");
            let (mut setup, evaluated) =
                self.reference_initializer(&PlaceX::spec_temporary(arg.clone()), &value)?;
            let PlaceX::Temporary(result) = &evaluated.x else { return None };
            setup.push(bind(&arg.span, value.clone(), result.clone(), Mode::Exec));
            setup.push(assign_local(&arg.span, slot.clone(), self.tag(&arg.span, &value)?));
            return Some(mk_block(&arg.span, setup, Some(var(&arg.span, &value, &arg.typ))));
        }
        let (place, two_phase) = match &arg.x {
            ExprX::BorrowMut(place) => (place, false),
            ExprX::TwoPhaseBorrowMut(place) => (place, true),
            _ => return None,
        };
        let tag = self.temp("loan_arg_borrow%");
        let borrow = arg.new_x(ExprX::BorrowMut(place.clone()));
        let mut setup = self.reference(&PlaceX::spec_temporary(borrow), &tag)?;
        self.inherit_fields(&tag, slot);
        let saved = self.tag(&arg.span, &tag)?;
        setup.push(assign_local(&arg.span, slot.clone(), saved));
        // Keep TwoPhaseBorrowMut directly under the native call. rustc's
        // place is evaluated at reservation, with phase two after all args.
        let checked = SpannedTyped::new(
            &place.span,
            &place.typ,
            PlaceX::WithExpr(mk_block(&arg.span, setup, None), place.clone()),
        );
        Some(arg.new_x(if two_phase {
            ExprX::TwoPhaseBorrowMut(checked)
        } else {
            ExprX::BorrowMut(checked)
        }))
    }

    fn mutable_call(
        &mut self,
        e: &Expr,
        target: &CallTarget,
        fun: &Fun,
        args: &Exprs,
        post_args: &Option<Expr>,
        effect: &ScalarLoanEffect,
        delivered_slot: Option<&VarIdent>,
    ) -> Option<Expr> {
        let s = &e.span;
        let slot = self.temp("loan_operand_tag%");
        let ptr_type = &self.model.operations["owner"].1;
        let parent = var(s, &slot, ptr_type);
        let mut out = vec![uninitialized_spec(s, slot.clone(), ptr_type)];
        let mut evaluated = Vec::new();
        let mut scalar_operands = HashMap::new();
        for (i, arg) in args.iter().enumerate() {
            if i != effect.parameter {
                let mut value = self.expr(arg)?;
                if self.model.spatial_posts.contains_key(fun)
                    || matches!(effect.access, ScalarLoanAccess::MutableReturnChoice { .. }) {
                    let (operand, captured) = self.capture_scalar(
                        &arg.span, value, &mut out, "loan_post_operand%", "loan_post_value%",
                    );
                    value = operand;
                    scalar_operands.insert(i, captured);
                }
                evaluated.push(value);
                continue;
            }
            evaluated.push(self.capture_mutable_operand(arg,&slot)?);
        }
        let mut before = post_args.iter().cloned().map(stmt).collect::<Vec<_>>();
        let name = self.reserve_name(s, &mut out, &mut before);
        let return_names = shared_return::Names::new(s, self.model, &effect.access, |i| scalar_operands.get(&i).cloned(), None,
            |_| self.reserve_name(s, &mut out, &mut before));
        if effect.access.returns_reference() && return_names.is_none() { return None; }
        let mut nested_post=None;
        let domain=if let ScalarLoanAccess::StoredRecord { actions, .. } = &effect.access {
            let mut tags = HashMap::new();
            for step in &**actions {
                if let LoanRecordStep::Through { slot: field, .. } = step {
                    tags.insert(field.field.clone(), self.field_tag(s, &slot, &field.field)?);
                }
            }
            let (pre, post) = stored::relation(self.model, s, self.state(s), parent.clone(),
                                                name.clone(), effect.width, actions, &tags);
            let id = self.temp("loan_record_exit%");
            out.push(uninitialized_spec(s, id.clone(), &post.typ));
            nested_post = Some(var(s, &id, &post.typ));
            before.push(assign_local(s, id, post));
            pre
        } else if let ScalarLoanAccess::MutableCalls {actions}=&effect.access {
            let names=(0..nested_mut::name_count(actions)).map(|_|self.reserve_name(s,&mut out,&mut before)).collect::<Vec<_>>();
            let (pre,post)=nested_mut::relation(self.model,s,self.state(s),parent.clone(),name.clone(),effect.width,actions,&names);
            let key=self.temp("loan_call_nested_exit%");
            out.push(uninitialized_spec(s,key.clone(),&post.typ));
            nested_post=Some(var(s,&key,&post.typ));
            before.push(assign_local(s,key,post));
            pre
        } else { self.model.entry_condition(
                s,
                effect,
                self.state(s),
                parent.clone(),
                name.clone(),
                args.get(effect.parameter)?,
                return_names.as_ref(),
            ) };
        before.push(self.check(s,domain,
            if matches!(effect.access, ScalarLoanAccess::MutableRecord { .. } | ScalarLoanAccess::StoredRecord { .. }) {
                "loan check: the caller must establish the callee's ordered accesses to the record"
            } else {
                "loan check: the call must establish the protected mutable argument"
            }.into(),
        ));
        let call = e.new_x(ExprX::Call {
            target: target.clone(),
            args: Arc::new(evaluated),
            post_args: Some(mk_block(s, before, None)),
            body: None,
        });
        let id = self.temp("loan_call_result%");
        let result = var(s, &id, &e.typ);
        out.push(bind(s, id, call, Mode::Exec));
        if let Some(names) = return_names {
            self.deliver_reference(s, &mut out, vec![self.state(s), parent.clone(), name],
                &names, true, delivered_slot, fun, |i| scalar_operands.get(&i).cloned())?;
            return Some(mk_block(s, out, Some(result)));
        }
        if let Some(post)=nested_post {
            out.push(assign_local(s,self.monitor.clone(),post));
            return Some(mk_block(s,out,Some(result)));
        }
        let wrote = match &effect.access {
            ScalarLoanAccess::MutableMayWrite => {
                let id = self.temp("loan_call_wrote%");
                let wrote = var(s, &id, &bool_typ());
                out.push(bind(
                    s,
                    id,
                    SpannedTyped::new(s, &bool_typ(), ExprX::Nondeterministic),
                    Mode::Spec,
                ));
                wrote
            }
            access => mk_bool(s, *access == ScalarLoanAccess::MutableWrite),
        };
        let post =
            self.model
                .scalar_exit(s, &effect.access, vec![self.state(s), parent, name], wrote);
        out.push(stmt(SpannedTyped::new(
            s,
            &unit_typ(),
            ExprX::Assign {
                place: SpannedTyped::new(s, &post.typ, PlaceX::Local(self.monitor.clone())),
                rhs: post.clone(),
                op: None,
                typ: post.typ.clone(),
                resolve: false,
            },
        )));
        Some(mk_block(s, out, Some(result)))
    }

    /// Evaluate the return operand while its storage is live. Unreachable
    /// normal cleanup after an early return is eliminated by upstream SST.
    fn exit(
        &mut self,
        s: &Span,
        first: usize,
        out: &mut Vec<Stmt>,
        value: Option<Expr>,
        function_exit: bool,
    ) -> Option<Option<Expr>> {
        if first == self.active.len() && !(function_exit && (self.input.is_some() || self.shared_group.is_some() || self.value_entry.is_some())) {
            return Some(value);
        }
        let result = if let Some(value) = value {
            if !(plain_result_value(&value.typ) || (self.value_entry.is_some() && is_function_handle(&value.typ))) {
                return None;
            }
            let id = self.temp("loan_scope_value%");
            let result = var(&value.span, &id, &value.typ);
            out.push(bind(&value.span, id, value.clone(), Mode::Exec));
            Some(result)
        } else {
            None
        };
        for owner in self.active[first..].iter().rev() {
            out.extend(self.deallocate(s, &owner.id)?);
        }
        if first < self.active.len() {
            self.readable_origins.clear();
        }
        if function_exit && let Some(group) = &self.shared_group {
            group.exit(self,s,out)?;
        }
        if function_exit && let Some(entry) = &self.value_entry {
            out.push(self.check(s, mk_eq(s, &self.state(s), entry),
                "loan check: this call must preserve its incoming monitor".into()));
        }
        if function_exit && let Some(input) = &self.input {
            let args = vec![
                self.state(s),
                input.name.clone(),
                self.tag(s, &input.param)?,
            ];
            out.extend(self.transition(
                s,
                self.model.call(s, "leave_ok", args.clone()),
                self.model.call(s, "after_leave", args),
                "ending the argument protector",
            ));
            let relation = |wrote: bool| {
                let value = self.model.scalar_exit(
                    s,
                    &input.access,
                    vec![
                        input.entry.clone(),
                        input.parent.clone(),
                        input.name.clone(),
                    ],
                    mk_bool(s, wrote),
                );
                mk_eq(s, &self.state(s), &value)
            };
            let promised = if let Some(post) = &input.expected_exit {
                mk_eq(s,&self.state(s),post)
            } else if let Some(key) = &input.frame_key {
                if let ScalarLoanAccess::ScalarFrame { mutable, .. } = input.access {
                    self.model.call(s, "scalar_frame_post", vec![
                        input.entry.clone(), self.state(s), key.clone(), input.parent.clone(), mk_bool(s, mutable),
                    ])
                } else {
                    self.model.call(s, "shared_frame_closed", vec![input.entry.clone(), self.state(s), key.clone()])
                }
            } else { match &input.access {
                ScalarLoanAccess::MutableMayWrite => SpannedTyped::new(
                    s,
                    &bool_typ(),
                    ExprX::Logical(LogicalOp::Or, relation(false), relation(true)),
                ),
                access => relation(*access == ScalarLoanAccess::MutableWrite),
            }};
            out.push(self.check(
                s,
                promised,
                "loan check: the callee must establish its monitor postcondition".into(),
            ));
        }
        Some(result)
    }

    fn expr(&mut self, e: &Expr) -> Option<Expr> {
        let result = self.expr_inner(e);
        if result.is_none() && self.first_pending.is_none() {
            self.first_pending = Some(e.span.clone());
        }
        result
    }

    // Look at the effects we actually emitted. A branch can omit a read.
    // A retag, write, or change to an incoming reference slot needs another
    // induction rule. Calls with a proved identity effect have no assignment
    // to the monitor and their argument evaluation is still visited.
    fn loop_read_tags(
        &self,
        cond: &Option<Expr>,
        body: &Expr,
        stable_tags: &HashSet<VarIdent>,
    ) -> Option<(HashSet<VarIdent>, bool)> {
        let mut reads = HashSet::new();
        let mut conditional = false;
        for e in cond.iter().chain(std::iter::once(body)) {
            let result = crate::ast_visitor::expr_visitor_check(e, &mut |_, expr| {
                match &expr.x {
                    ExprX::If(..) | ExprX::Logical(..) => conditional = true,
                    ExprX::Assign { place, .. }
                        if matches!(&place.x, PlaceX::Local(id) if stable_tags.contains(id)) =>
                    {
                        return Err(());
                    }
                    ExprX::Loop { .. } | ExprX::Return(..) | ExprX::BreakOrContinue { .. } => {
                        return Err(());
                    }
                    ExprX::Assign { place, rhs, .. } if matches!(&place.x, PlaceX::Local(id) if id == &self.monitor) =>
                    {
                        let ExprX::Call {
                            target: CallTarget::Fun(_, op, ..),
                            args,
                            ..
                        } = &rhs.x
                        else {
                            return Err(());
                        };
                        if *op != self.model.operations["after_access"].0
                            || !matches!(&args[2].x, ExprX::Const(Constant::Bool(false)))
                        {
                            return Err(());
                        }
                        if let ExprX::Var(tag) = &args[1].x {
                            reads.insert(tag.clone());
                        }
                    }
                    _ => {}
                }
                Ok(())
            });
            if result.is_err() {
                return None;
            }
        }
        Some((reads, conditional))
    }

    fn observed_tag(&self, arg: &Expr, target: &Typ) -> Option<Expr> {
        let shared = |ty: &Typ| matches!(&**ty, TypX::Decorate(TypDecoration::Ref, _, inner)
            if crate::ast_util::types_equal(inner, target));
        // The implicit reborrow for span(r) designates the referent. In
        // span(&r) the target type is different and the place is a pointer slot.
        let id = match &arg.x {
            ExprX::Var(id) if shared(&arg.typ) => id,
            ExprX::ReadPlace(p, k) => match &p.x {
                PlaceX::DerefValue(ValueDeref::Shared, _, base) if shared(&base.typ) => {
                    let PlaceX::Local(id) = &base.x else { return None };
                    id
                }
                PlaceX::DerefMut(base) if matches!(&*base.typ, TypX::MutRef(t)
                    if crate::ast_util::types_equal(t, target)) => {
                    let PlaceX::Local(id) = &base.x else { return None };
                    id
                }
                PlaceX::Local(id) if shared(&p.typ) && matches!(
                    self.info.read_kind_finals.get(&k.id), Some(ReadKind::Copy | ReadKind::Spec)
                ) => id,
                _ => return None,
            },
            _ => return None,
        };
        if self.uninitialized_decls.contains(id) && !self.initialized_refs.contains(id) {
            return None;
        }
        self.tag(&arg.span, id)
    }

    fn lower_observations(&self, condition: &Expr) -> Result<Expr, VirErr> {
        use super::surface::Query;
        if !super::surface::has_observation(condition) {
            return Ok(condition.clone());
        }
        // Read the element type from the span's operand before lowering it to
        // byte geometry. Two views of the same bytes can have different strides.
        let projected = crate::ast_visitor::map_expr_visitor(condition, &|e| {
            let Some((base, first, end)) = super::surface::element_range(e) else {
                return Ok(e.clone());
            };
            let Some(Query::Span((r, ty))) = super::surface::query(base) else {
                return Ok(e.clone());
            };
            let s = &e.span;
            let (elem, count) = match &**ty {
                TypX::Primitive(Primitive::Array, ts) if let [elem, n] = ts.as_slice()
                    && let TypX::ConstInt(n) = &**n && let Ok(n) = usize::try_from(n.clone()) =>
                    (elem, integer(s, n)),
                TypX::Primitive(Primitive::Slice, ts) if let [elem] = ts.as_slice() =>
                    (elem, SpannedTyped::new(s, &crate::ast_util::int_typ(),
                        ExprX::Unary(UnaryOp::Length(ArrayKind::Slice), r.clone()))),
                _ => return Ok(e.clone()),
            };
            if let Some(width) = self.model.width(elem)
                && matches!(&*first.typ, TypX::Int(_)) && matches!(&*end.typ, TypX::Int(_))
                && let Some(tag) = self.observed_tag(r, ty)
            {
                let span = self.model.call(s, "span_of_tag", vec![tag]);
                return Ok(self.model.call(s, "element_range",
                    vec![span, integer(s, width), count, first.clone(), end.clone()]));
            }
            Ok(e.clone())
        })?;
        crate::ast_visitor::map_expr_visitor(&projected, &|e| {
            let observed = super::surface::query(e)
                .and_then(|q| q.bind(|(r, ty)| self.observed_tag(r, ty).ok_or(())).ok())
                .map(|q| q.lower(self.model, &e.span, &self.state(&e.span)));
            Ok(observed.unwrap_or_else(|| e.clone()))
        })
    }

    fn snapshot_geometry(&self, rhs: &Expr) -> Result<Expr, VirErr> {
        // A spec local can be reused under negation or escape into a contract.
        // Only watch-independent observations can be materialized as values.
        super::surface::forbid_nested_permission(rhs)?;
        self.lower_observations(rhs)
    }

    fn observe_assertions(&self, proof: &Expr) -> Option<Expr> {
        if !super::surface::has_observation(proof) {
            return Some(proof.clone());
        }
        crate::ast_visitor::map_expr_visitor(proof, &|e| {
            if let ExprX::Assign { place, rhs, .. } = &e.x
                && let PlaceX::Local(id) = &place.x
                && self.info.var_modes.get(id) == Some(&Mode::Spec)
                && super::surface::has_observation(rhs)
            {
                let value = self.snapshot_geometry(rhs)?;
                let mut replaced = e.clone();
                let ExprX::Assign { rhs, .. } = &mut Arc::make_mut(&mut replaced).x else { unreachable!() };
                *rhs = value;
                return Ok(replaced);
            }
            let ExprX::AssertAssume { is_assume: false, expr, .. } = &e.x else { return Ok(e.clone()) };
            let checked = self.lower_observations(expr)?;
            let mut replaced = e.clone();
            let ExprX::AssertAssume { expr, .. } = &mut Arc::make_mut(&mut replaced).x else { unreachable!() };
            *expr = checked;
            Ok(replaced)
        }).ok()
    }

    fn target_index(&mut self, s: &Span, fun: &Fun) -> Expr {
        let next = self.target_indices.len();
        integer(s, *self.target_indices.entry(fun.clone()).or_insert(next))
    }

    /// Assign the selector inside the evaluated branch. Neither the
    /// condition nor a possibly effectful argument is evaluated twice.
    fn handle_value(&mut self, e: &Expr, slot: &VarIdent) -> Option<Expr> {
        let capture = |value| mk_block(&e.span,
            vec![assign_local(&e.span, slot.clone(), value)], Some(e.clone()));
        let x = match &e.x {
            ExprX::UnaryOpr(UnaryOpr::ToDyn(..), inner) if let ExprX::ExecFnByName(fun) = &inner.x =>
                return Some(capture(self.target_index(&e.span, fun))),
            ExprX::ReadPlace(p, k) => match &p.x {
                PlaceX::Local(v) => return Some(capture(self.handle_selectors.get(v)?.clone())),
                PlaceX::Temporary(t) => {
                    ExprX::ReadPlace(p.new_x(PlaceX::Temporary(self.handle_value(t, slot)?)), k.clone())
                }
                _ => return None,
            },
            ExprX::Block(stmts, Some(tail)) => {
                if stmts.iter().any(|st| !matches!(&st.x, StmtX::Decl { pattern, .. }
                    if matches!(&pattern.x, PatternX::Var(b)
                        if !self.owners.contains(&b.name) && matches!(&*b.typ, TypX::Bool | TypX::Int(_))))) {
                    return None;
                }
                let prefix = self.block(e, stmts, &None)?;
                let ExprX::Block(prefix, None) = &prefix.x else { return None };
                ExprX::Block(prefix.clone(), Some(self.handle_value(tail, slot)?))
            }
            ExprX::Match(p, arms, irrefutable) => {
                let access = self.access(p, false)?;
                let mut checked = Vec::new();
                for arm in arms.iter() {
                    checked.push(arm.new_x(ArmX {
                        pattern: arm.x.pattern.clone(),
                        guard: self.expr(&arm.x.guard)?,
                        body: self.handle_value(&arm.x.body, slot)?,
                    }));
                }
                let value = e.new_x(ExprX::Match(p.clone(), Arc::new(checked), *irrefutable));
                return Some(mk_block(&e.span, access, Some(value)));
            }
            ExprX::If(c, y, Some(n)) => {
                let c = self.expr(c)?;
                ExprX::If(c, self.handle_value(y, slot)?, Some(self.handle_value(n, slot)?))
            }
            _ => return None,
        };
        Some(e.new_x(x))
    }

    fn expr_inner(&mut self, e: &Expr) -> Option<Expr> {
        if proof_observation(e) {
            return self.observe_assertions(e);
        }
        if matches!(&e.x, ExprX::If(..) | ExprX::Block(..))
            && self.info.elided_mut_borrows.contains_key(&e.span.id) {
            // A reference-return plan consumes these adjustments on its
            // selected path. Generic value lowering has no destination tag.
            return None;
        }
        let x = match &e.x {
            ExprX::Ctor(dt, variant, fields, None) if self.model.layouts.contains_key(dt)
                || (matches!(dt, Dt::Tuple(_)) && plain_result_value(&e.typ)) => {
                let fields = fields
                    .iter()
                    .map(|f| Some(f.new_a(self.expr(&f.a)?)))
                    .collect::<Option<Vec<_>>>()?;
                ExprX::Ctor(dt.clone(), variant.clone(), Arc::new(fields), None)
            }
            ExprX::Call {
                target,
                args,
                post_args,
                body: None,
            } => {
                if self.info.elided_mut_borrows.contains_key(&e.span.id) {
                    let dest = self.temp("loan_adjusted_call%");
                    let (steps, result) = self.reference_initializer(&PlaceX::spec_temporary(e.clone()), &dest)?;
                    let PlaceX::Temporary(value) = &result.x else { return None };
                    return Some(mk_block(&e.span, steps, Some(value.clone())));
                }
                return self.scalar_call(e, target, args, post_args, None);
            }
            ExprX::Block(stmts, tail) => return self.block(e, stmts, tail),
            ExprX::Loop { label, cond: original_guard, .. } => {
                let s = &e.span;
                let initialized_on_entry = self.initialized_refs.clone();
                let origins_on_entry = self.readable_origins.clone();
                let mut prefix = Vec::new();
                let private_frame = self.input.as_ref().is_some_and(|i| i.frame_key.is_some());
                let start_sites = self.reserved_sites;
                let mut predicates = if private_frame {
                    vec![]
                } else if let Some(input) = &self.input {
                    let tag = self.tag(s, &input.param)?;
                    let state = self.model.call(
                        s,
                        "scalar_loop_state",
                        vec![
                            input.entry.clone(),
                            self.state(s),
                            input.parent.clone(),
                            tag,
                            input.name.clone(),
                            mk_bool(s, !input.access.is_shared()),
                            mk_bool(
                                s,
                                matches!(
                                    input.access,
                                    ScalarLoanAccess::MutableWrite
                                        | ScalarLoanAccess::MutableMayWrite
                                ),
                            ),
                        ],
                    );
                    vec![
                        mk_implies(s, &input.admitted, &input.domain),
                        mk_implies(s, &input.admitted, &state),
                    ]
                } else if let Some(initial) = &self.value_entry {
                    vec![mk_eq(s, &self.state(s), initial)]
                } else {
                    let frame = self.loop_frame.as_ref()?;
                    let next = var(s, &frame.next, &crate::ast_util::int_typ());
                    let mut invs = vec![self.model.call(
                        s,
                        "local_loop_state",
                        vec![frame.initial.clone(), self.state(s), next.clone()],
                    )];
                    for owner in &self.active {
                        invs.push(self.model.call(
                            s,
                            "local_loop_owner",
                            vec![
                                self.state(s),
                                self.tag(s, &owner.id)?,
                                owner.width.clone(),
                                next.clone(),
                            ],
                        ));
                        if self.active.len() > 1 {
                            invs.push(self.model.call(s, "allocated_at",
                                vec![self.tag(s, &owner.id)?, integer(s,owner.allocation_site)]));
                        }
                    }
                    invs
                };
                let history = loop_history::infer(self, e, &mut prefix, &mut predicates);
                let last_choice = loop_refs::last_choice(self, e, &mut prefix, &mut predicates);
                let mut loop_expr = e.clone();
                let ExprX::Loop {
                    cond, body, invs, loop_isolation, ..
                } = &mut Arc::make_mut(&mut loop_expr).x
                else {
                    unreachable!()
                };
                if history.as_ref().is_some_and(|h| h.used_inside) {
                    // Keep the entry snapshot and the immutable caller-side path
                    // conditions in scope while Verus checks this local induction.
                    *loop_isolation = false;
                }
                if let Some(test) = cond {
                    *test = self.expr(test)?;
                }
                *body = self.expr(body)?;
                // A static name from this activation cannot denote several
                // dynamic loans on a backedge. Loops in local frames already
                // use a serial counter; reject this shape for parameter frames.
                if private_frame {
                    if self.reserved_sites != start_sites { return None; }
                    predicates.extend(parameter_loop::invariants(self, s, cond, body, original_guard, &mut prefix)?);
                }
                self.initialized_refs = initialized_on_entry;
                let mut uses_origin = HashSet::new();
                uses_origin.extend(last_choice);
                if self.loop_frame.is_some() {
                    for (id, write) in self.loop_refs.indirect_at(label.id) {
                        if !self.initialized_refs.contains(id) {
                            continue;
                        }
                        let tag = self.tag(s, id)?;
                        if self.uninitialized_decls.contains(id) {
                            predicates.push(var(s, &ready_name(id), &bool_typ()));
                        }
                        predicates.push(self.model.call(s, "access_ok", vec![
                            self.state(s), tag.clone(), mk_bool(s, write),
                        ]));
                        for owner in &self.active {
                            predicates.push(self.model.call(s, "local_owner_ancestry", vec![
                                self.tag(s, &owner.id)?, tag.clone(),
                            ]));
                        }
                        // A later assignment through another slot can hide the
                        // global origin without changing this read-only loop's
                        // incoming projection. Keep that stronger clause below.
                    }
                }
                for (id, origins, write) in self.loop_refs.at(label.id) {
                    if !self.initialized_refs.contains(id)
                        || !origins
                            .keys()
                            .all(|(owner, _, _)| self.active.iter().any(|v| &v.id == owner))
                    {
                        continue;
                    }
                    // Each reaching assignment must establish one alternative.
                    // Even a reborrow of the same place may change the tag.
                    let mut alternatives = Vec::new();
                    let remaining = history.as_ref().and_then(|h| h.preservation(self, id, write));
                    for origin in origins.values() {
                        let mut tag = self.place_tag(&origin.base)??;
                        if let Some((offset,width)) = origin.returned_field {
                            tag = self.model.call(s, "project", vec![tag,integer(s,offset),integer(s,width)]);
                        }
                        let reference = self.tag(s, id)?;
                        alternatives.push(if remaining.is_some() {
                            self.model.call(s, "local_loop_origin", vec![tag, reference])
                        } else {
                            self.model.call(s, "local_loop_reference",
                                vec![self.state(s), tag, reference, mk_bool(s, write)])
                        });
                    }
                    let some_origin = alternatives.into_iter().reduce(|a, b| {
                        SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::Or, a, b))
                    })?;
                    if self.uninitialized_decls.contains(id) {
                        predicates.push(var(s, &ready_name(id), &bool_typ()));
                    }
                    predicates.push(some_origin);
                    if let Some(preservation) = remaining {
                        predicates.push(preservation);
                    }
                    uses_origin.insert(id.clone());
                }
                let stable_tags = origins_on_entry.keys().map(tag_name).collect();
                let loop_reads = self.loop_frame.as_ref().and_then(|_| {
                    self.loop_read_tags(cond, body, &stable_tags)
                });
                if let Some((reads, false)) = &loop_reads {
                    // The same foreign read is idempotent. Preserve both the
                    // zero-iteration state and the one-read state, including
                    // a still-reserved loan needed after the loop. An active
                    // loan may be frozen by this read. No writability premise
                    // is silently carried across the backedge.
                    if reads.len() == 1 && let Some(owner) = self.active.iter()
                        .find(|owner| reads.contains(&tag_name(&owner.id))) {
                        let tag = self.tag(s, &owner.id)?;
                        let id = self.temp("loan_before_reads%");
                        let state = self.state(s);
                        let before = var(s, &id, &state.typ);
                        prefix.push(bind(s, id, state.clone(), Mode::Spec));
                        let after = self.model.call(s, "after_access", vec![before.clone(), tag, mk_bool(s, false)]);
                        let zero = mk_eq(s, &state, &before);
                        predicates.push(zero.new_x(ExprX::Logical(LogicalOp::Or, zero.clone(), mk_eq(s, &state, &after))));
                        *loop_isolation = false;
                    }
                    for (reference, owner) in &self.shared_owners {
                        if reads.contains(&tag_name(reference)) {
                            predicates.push(self.model.call(
                                s,
                                "local_loop_shared",
                                vec![self.state(s), self.tag(s, owner)?, self.tag(s, reference)?],
                            ));
                            uses_origin.insert(reference.clone());
                        }
                    }
                }
                if let Some((reads, _)) = &loop_reads {
                    for (id, source) in &origins_on_entry {
                        if uses_origin.contains(id) || !reads.contains(&tag_name(id)) {
                            continue;
                        }
                        let mut fields = Vec::new();
                        let owner = projected_local(source, &mut fields)?;
                        if !self.active.iter().any(|v| &v.id == owner) {
                            continue;
                        }
                        if self.uninitialized_decls.contains(id) {
                            predicates.push(var(s, &ready_name(id), &bool_typ()));
                        }
                        predicates.push(self.model.call(s, "local_loop_reference", vec![
                            self.state(s), self.place_tag(source)??, self.tag(s, id)?, mk_bool(s, false),
                        ]));
                    }
                    self.readable_origins = origins_on_entry;
                } else {
                    self.readable_origins.clear();
                }
                if invs.iter().any(|inv| super::surface::has_observation(&inv.inv)) {
                    // Loop isolation forgets the enclosing reference initializer.
                    // An immutable direct borrow keeps its allocation and interval
                    // even when a later access changes the watched permission.
                    for (reference, owner) in &self.shared_owners {
                        let span = |id| Some(self.model.call(s, "span_of_tag", vec![self.tag(s, id)?]));
                        predicates.push(mk_eq(s, &span(reference)?, &span(owner)?));
                    }
                }
                for inv in Arc::make_mut(invs) {
                    inv.inv = self.lower_observations(&inv.inv).ok()?;
                }
                for inv in predicates {
                    Arc::make_mut(invs).push(LoopInvariant {
                        kind: LoopInvariantKind::InvariantAndEnsures,
                        inv,
                    });
                }
                return Some(if prefix.is_empty() { loop_expr } else { mk_block(s, prefix, Some(loop_expr)) });
            }
            ExprX::ArrayLiteral(values) => ExprX::ArrayLiteral(Arc::new(
                values.iter().map(|v| self.expr(v)).collect::<Option<_>>()?,
            )),
            ExprX::NeverToAny(value) => ExprX::NeverToAny(self.expr(value)?),
            ExprX::Return(value) => {
                let value = match value {
                    Some(v) => Some(self.expr(v)?),
                    None => None,
                };
                let mut out = Vec::new();
                let result = self.exit(&e.span, 0, &mut out, value, true)?;
                let ret = e.new_x(ExprX::Return(result));
                return Some(mk_block(&e.span, out, Some(ret)));
            }
            ExprX::EvalAndResolve(value, proof) => {
                ExprX::EvalAndResolve(self.expr(value)?, proof.clone())
            }
            ExprX::Const(_) => return Some(e.clone()),
            // A function pointer to a named item (rule FP) accesses no memory.
            ExprX::UnaryOpr(UnaryOpr::ToDyn(..), inner) if matches!(&inner.x, ExprX::ExecFnByName(_)) => {
                return Some(e.clone());
            }
            ExprX::ReadPlace(p, k) if let PlaceX::Temporary(value) = &p.x => {
                // An unused temporary can still contain a return or a store.
                let place =
                    SpannedTyped::new(&p.span, &p.typ, PlaceX::Temporary(self.expr(value)?));
                ExprX::ReadPlace(place, k.clone())
            }
            ExprX::ReadPlace(p, k) if let PlaceX::Field(_, base) = &p.x
                && matches!(&base.x, PlaceX::Local(v) if self.handle_holders.contains(v))
                && matches!(self.info.read_kind_finals.get(&k.id), Some(ReadKind::Copy)) =>
            {
                return Some(e.clone());
            }
            ExprX::ReadPlace(p, k) if let PlaceX::Local(v) = &p.x
                && self.function_handles.contains(v) && !self.owners.contains(v)
                && matches!(self.info.read_kind_finals.get(&k.id), Some(ReadKind::Copy | ReadKind::Move(_))) =>
            {
                return Some(e.clone());
            }
            ExprX::ReadPlace(p, k) => {
                match self.info.read_kind_finals.get(&k.id)? {
                    ReadKind::Copy | ReadKind::Move(_) => {}
                    _ => return None,
                }
                let value = mk_block(&e.span, self.access(p, false)?, Some(e.clone()));
                // Shared dereference is transparent to the upstream value
                // encoding. The sidecar node records the actual result type.
                return Some(match &p.x {
                    PlaceX::DerefValue(ValueDeref::Shared, target, _) => value.new_typ(target),
                    _ => value,
                });
            }
            ExprX::Assign { place, rhs, op: None, typ, resolve }
                if let PlaceX::Local(id) = &place.x && self.function_handles.contains(id) =>
            {
                let ExprX::Var(slot) = &self.handle_selectors.get(id)?.x else { return None };
                if !handle_shape(rhs, &self.function_handles) || self.owners.contains(id) { return None; }
                let slot = slot.clone();
                ExprX::Assign { place: place.clone(), rhs: self.handle_value(rhs, &slot)?,
                    op: None, typ: typ.clone(), resolve: *resolve }
            }
            ExprX::Assign { place, rhs, op: None, .. }
                if matches!(&place.x, PlaceX::Field(..)) && is_borrowed_resource_type(&place.typ) =>
            {
                return self.replace_field(e, place, rhs);
            }
            ExprX::Assign {
                place,
                rhs,
                op: None,
                ..
            } if let PlaceX::Local(id) = &place.x
                && is_borrowed_resource_type(&place.typ)
                && self.tags.contains(id) =>
            {
                if matches!(&*place.typ, TypX::Decorate(TypDecoration::Ref, _, t) | TypX::MutRef(t)
                    if matches!(&**t, TypX::Datatype(dt, ..) if self.model.stored_records.contains_key(dt))) {
                    // A reassigned holder needs a dynamic slot for each field tag.
                    return None;
                }
                // MIR evaluates the RHS into an operand and then assigns that
                // operand to the binding. The latter retags the reference at
                // the destination, even on the first assignment to a split let.
                let mut value = rhs;
                while let ExprX::EvalAndResolve(inner, _) = &value.x {
                    value = inner;
                }
                if matches!(&value.x, ExprX::ReadPlace(src, k)
                    if matches!(&src.x, PlaceX::Local(_)) && matches!(&*src.typ, TypX::MutRef(_))
                        && !matches!(self.info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)))
                {
                    return None;
                }
                let operand = self.temp("loan_assignment_rhs%");
                let s = &e.span;
                let (mut out, init) = self.reference_initializer(&PlaceX::spec_temporary(rhs.clone()), &operand)?;
                let PlaceX::Temporary(value) = &init.x else { return None };
                let mut assignment = e.clone();
                let ExprX::Assign { rhs: assigned, .. } = &mut Arc::make_mut(&mut assignment).x else { unreachable!() };
                *assigned = value.clone();
                out.push(stmt(assignment));
                let saved = self.temp("loan_assigned_ref%");
                let mutable = matches!(&*place.typ, TypX::MutRef(_));
                self.retag(&place.span, self.tag(s, &operand)?, &saved, mutable, &mut out);
                out.push(assign_local(s, tag_name(id), self.tag(s, &saved)?));
                self.check_slice_width(s, id, &place.typ, &mut out)?;
                if self.uninitialized_decls.contains(id) {
                    out.push(assign_local(s, ready_name(id), mk_bool(s, true)));
                    self.initialized_refs.insert(id.clone());
                }
                self.remember_borrow(id, rhs);
                return Some(mk_block(s, out, None));
            }
            ExprX::Assign {
                place,
                rhs,
                op,
                typ,
                resolve,
            } => {
                let rhs = self.expr(rhs)?;
                let mut before = vec![];
                if op.is_some() {
                    before.extend(self.access(place, false)?);
                }
                before.extend(self.access(place, true)?);
                if !before.is_empty() {
                    self.readable_origins.clear();
                }
                // ast_to_sst evaluates rhs before the LHS place and its WithExpr.
                let p = SpannedTyped::new(
                    &place.span,
                    &place.typ,
                    PlaceX::WithExpr(mk_block(&place.span, before, None), place.clone()),
                );
                ExprX::Assign {
                    place: p,
                    rhs,
                    op: *op,
                    typ: typ.clone(),
                    resolve: *resolve,
                }
            }
            ExprX::Logical(op, left, right) => {
                let left = self.expr(left)?;
                let skip = self.readable_origins.clone();
                let right = self.expr(right)?;
                self.readable_origins.retain(|v, p| skip.get(v).is_some_and(|q| Arc::ptr_eq(p, q)));
                ExprX::Logical(*op, left, right)
            }
            ExprX::Unary(op, operand) => ExprX::Unary(*op, self.expr(operand)?),
            ExprX::Binary(op, left, right) => {
                ExprX::Binary(*op, self.expr(left)?, self.expr(right)?)
            }
            ExprX::Match(p, arms, irrefutable) => {
                ExprX::Match(p.clone(), self.match_variant(p, arms)?, *irrefutable)
            }
            ExprX::If(c, y, n) => {
                let c = self.expr(c)?;
                let incoming = self.initialized_refs.clone();
                let origins = self.readable_origins.clone();
                let y = self.expr(y)?;
                let yes_origins = std::mem::replace(&mut self.readable_origins, origins);
                let yes = std::mem::replace(&mut self.initialized_refs, incoming);
                let n = match n {
                    Some(no) => Some(self.expr(no)?),
                    None => None,
                };
                self.initialized_refs.retain(|v| yes.contains(v));
                self.readable_origins.retain(|v, p| yes_origins.get(v).is_some_and(|q| Arc::ptr_eq(p, q)));
                ExprX::If(c, y, n)
            }
            _ => return None,
        };
        Some(SpannedTyped::new(&e.span, &e.typ, x))
    }
}

/// Rust function pointers also use the shared dyn Fn representation in
/// the value logic. Only a real fn pointer in the source signature can
/// be returned here without transferring a loan to a captured environment.
fn returns_pointer(f: &Function) -> bool {
    is_function_handle(&f.x.outer_ret.x.typ) && f.x.attrs.loan_signature.as_ref()
        .is_some_and(|sig| matches!(sig.output, LoanType::Callable { .. }))
}

pub(super) fn value_signature(f: &Function) -> bool {
    super::scalar_value_signature(&f.x.kind, f.x.mode, &f.x.typ_params, &f.x.params, &f.x.outer_ret)
        || (returns_pointer(f) && matches!(f.x.kind, FunctionKind::Static)
            && f.x.mode == Mode::Exec && f.x.outer_ret.x.mode == Mode::Exec
            && f.x.typ_params.is_empty() && f.x.params.iter().all(|p|
                p.x.mode == Mode::Exec && matches!(&*p.x.typ, TypX::Int(_) | TypX::Bool)))
}

fn identity_signature(f: &Function) -> bool {
    let ([param], [t]) = (f.x.params.as_slice(), f.x.typ_params.as_slice()) else { return false };
    matches!(f.x.kind, FunctionKind::Static) && f.x.mode == Mode::Exec
        && param.x.mode == Mode::Exec && f.x.outer_ret.x.mode == Mode::Exec
        && matches!(&*param.x.typ, TypX::TypParam(v) if v == t)
        && crate::ast_util::types_equal(&param.x.typ, &f.x.outer_ret.x.typ)
}

/// A syntactic identity has no instructions besides the argument move
/// and return. This rule certifies only instances with no retaggable
/// leaves. In particular a reference, Box or closure needs another rule.
fn scalar_identity(f: &Function, body: &Expr, info: &ResolutionInfo) -> bool {
    if !identity_signature(f) || f.x.attrs.is_external_body || f.x.proxy.is_some() { return false; }
    let mut e = body;
    while let ExprX::Block(stmts, Some(tail)) = &e.x {
        if !stmts.is_empty() { return false; }
        e = tail;
    }
    matches!(&e.x, ExprX::ReadPlace(p, k)
        if matches!(&p.x, PlaceX::Local(v) if v == &f.x.params[0].x.name)
        && matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::Move(_) | ReadKind::Copy)))
}

pub(super) fn value_candidate(f: &Function, body: &Expr, info: &ResolutionInfo) -> bool {
    scalar_identity(f, body, info) || value_signature(f) && crate::ast_visitor::expr_visitor_check(body, &mut |_, expr| {
        match &expr.x {
            ExprX::BorrowMut(_) | ExprX::TwoPhaseBorrowMut(_) => Err(()),
            ExprX::ReadPlace(_, k) if matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)) => Err(()),
            _ => Ok(()),
        }
    }).is_ok()
}

/// Select a polymorphic reference interface. Origin is established by the
/// provider's postcondition proof and never inferred at the call site.
fn generic_reference_parameter(f: &Function) -> Option<(usize, usize, bool)> {
    if f.x.mode != Mode::Exec || f.x.outer_ret.x.mode != Mode::Exec || !matches!(f.x.kind, FunctionKind::Static) {
        return None;
    }
    let sig = f.x.attrs.loan_signature.as_ref()?;
    let LoanType::Reference(output, mutable, _) = &sig.output else { return None };
    if matches!(output, LoanLifetime::Unrepresented) { return None; }
    let mut selected = None;
    for (index, p) in f.x.params.iter().enumerate() {
        if p.x.mode != Mode::Exec { return None; }
        if matches!(&*p.x.typ, TypX::Bool | TypX::Int(_)) { continue; }
        if selected.is_some() || !crate::ast_util::types_equal(&p.x.typ, &f.x.outer_ret.x.typ) { return None; }
        let (TypX::MutRef(inner) | TypX::Decorate(TypDecoration::Ref, _, inner)) = &*p.x.typ else { return None };
        let TypX::TypParam(id) = &**inner else { return None };
        let type_parameter = f.x.typ_params.iter().position(|t| t == id)?;
        let LoanType::Reference(input, mut_in, _) = sig.inputs.get(index)? else { return None };
        if input != output || mut_in != mutable { return None; }
        selected = Some((index, type_parameter, *mutable));
    }
    selected
}

impl Model {
pub(super) fn scalar_parameter<'a>(&self, f: &'a Function) -> Option<(usize, &'a Param, usize)> {
    if f.x.mode != Mode::Exec || f.x.attrs.is_external_body {
        return None;
    }
    match &f.x.kind {
        FunctionKind::Static => {}
        FunctionKind::TraitMethodImpl { inherit_body_from: None, .. } if f.x.typ_params.is_empty() => {
            // Only this concrete, independently checked receiver owns the effect.
            let (first, others) = f.x.params.split_first()?;
            let (TypX::MutRef(t) | TypX::Decorate(TypDecoration::Ref, _, t)) = &*first.x.typ else {
                return None;
            };
            if !matches!(&**t, TypX::Int(_) | TypX::Bool) || size(t).is_none()
                || !others.iter().all(|p| scalar_or_array(&p.x.typ))
                || !(scalar_or_array(&f.x.outer_ret.x.typ)
                    || matches!(&*f.x.outer_ret.x.typ, TypX::Datatype(Dt::Tuple(0), ..))) {
                return None;
            }
        }
        _ => return None,
    }
    if let Some((i, _, _)) = generic_reference_parameter(f) {
        return Some((i, &f.x.params[i], 0));
    }
    let mut found = None;
    for (index, p) in f.x.params.iter().enumerate() {
        if p.x.mode != Mode::Exec {
            return None;
        }
        match &*p.x.typ {
            TypX::Decorate(TypDecoration::Ref, _, target)
                if found.is_none() && (matches!(&*f.x.outer_ret.x.typ, TypX::Decorate(TypDecoration::Ref, _, _))
                    || scalar_or_array(&f.x.outer_ret.x.typ) && self.width(target).is_some())
                    && let TypX::Datatype(dt, args, _) = &**target && args.is_empty() =>
            {
                found = Some((index, p, usize::try_from(self.frozen_layouts.get(dt)?.size).ok()?));
            }
            TypX::Decorate(TypDecoration::Ref, _, target)
                if found.is_none()
                    && let TypX::Primitive(Primitive::Slice, elems) = &**target
                    && let [elem] = elems.as_slice() =>
            {
                found = Some((index, p, size(elem)?));
            }
            TypX::MutRef(_) if found.is_none() && slice_effect::element_width(&p.x.typ).is_some()
                && (matches!(&*f.x.outer_ret.x.typ, TypX::Datatype(Dt::Tuple(0), ..)) || scalar_or_array(&f.x.outer_ret.x.typ)) =>
            {
                found = Some((index,p,slice_effect::element_width(&p.x.typ)?));
            }
            TypX::MutRef(target)
                if found.is_none()
                    && (scalar_or_array(&f.x.outer_ret.x.typ)
                        || matches!(&*f.x.outer_ret.x.typ, TypX::Datatype(Dt::Tuple(0), ..)))
                    && let TypX::Datatype(dt, args, _) = &**target
                    && args.is_empty() && self.stored_records.contains_key(dt) =>
            {
                found = Some((index, p, self.width(target)?));
            }
            TypX::MutRef(target)
                if found.is_none() && (matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(_) | TypX::Datatype(Dt::Tuple(0), ..))
                    || scalar_or_array(&f.x.outer_ret.x.typ))
                    && let TypX::Datatype(dt, args, _) = &**target
                    && args.is_empty() && self.unpadded.contains(dt) =>
            {
                found = Some((index, p, usize::try_from(self.frozen_layouts.get(dt)?.size).ok()?));
            }
            TypX::Decorate(TypDecoration::Ref, _, target) | TypX::MutRef(target)
                if found.is_none() && matches!(&**target, TypX::Bool | TypX::Int(_)) =>
            {
                found = Some((index, p, size(target)?));
            }
            TypX::MutRef(target) if found.is_none()
                && matches!(&**target, TypX::Primitive(Primitive::Array, ts)
                    if matches!(ts.as_slice(), [t, _] if matches!(&**t, TypX::Bool | TypX::Int(_))))
                && (scalar_or_array(&f.x.outer_ret.x.typ)
                    || matches!(&*f.x.outer_ret.x.typ, TypX::Datatype(Dt::Tuple(0), ..))) =>
            {
                found = Some((index, p, size(target)?));
            }
            TypX::Bool | TypX::Int(_) => {}
            _ if is_function_handle(&p.x.typ) => {}
            _ => return None,
        }
    }
    found
}
}

/// Verify the callee for every incoming monitor, argument and fresh name in
/// the entry relation. Only generated loan assertions are conditional on it.
/// It never becomes a premise of the author's own verification conditions.
fn enter_parameter(
    frame: &mut Frame, f: &Function, p: &Param, effect: &ScalarLoanEffect,
    nested: Option<&BTreeSet<(Dt, Ident)>>, statics: &BTreeSet<Arc<LoanStatic>>, promoted: bool,
) -> Vec<Stmt> {
    let s = &p.span;
    let mut stmts = Vec::new();
    let mut inputs_prefix = Vec::new();
    let mut arbitrary = |name: &str, typ: &Typ| {
        let id = VarIdent(Arc::new(name.into()), VarIdentDisambiguate::AirLocal);
        let value = var(s, &id, typ);
        inputs_prefix.push(bind(
            s,
            id,
            SpannedTyped::new(s, typ, ExprX::Nondeterministic),
            Mode::Spec,
        ));
        value
    };
    let model = frame.model;
    let entry = arbitrary("loan_incoming%", &model.operations["initial_state"].1);
    let argument = var(s, &p.x.name, &p.x.typ);
    let slice_count = match &effect.access {
        ScalarLoanAccess::SharedSlice => Some(SpannedTyped::new(s, &crate::ast_util::int_typ(),
            ExprX::Unary(UnaryOp::Length(ArrayKind::Slice), argument.clone()))),
        ScalarLoanAccess::MutableSlice { .. } => Some(slice_effect::current_length(s, &argument)),
        _ => None,
    };
    let tag_type = &model.operations["owner"].1;
    let parent = if let Some(count) = slice_count {
        let raw = arbitrary("loan_unshaped_parent%", tag_type);
        let id = VarIdent(Arc::new("loan_parent%".into()), VarIdentDisambiguate::AirLocal);
        let parent = var(s, &id, tag_type);
        // This normalization is the identity on every tag satisfying the
        // physical entry relation. Author assertions can use the slice geometry
        // without assuming that an arbitrary watch grants permission.
        let shaped = model.call(s, "slice_parent", vec![raw, integer(s, effect.width), count]);
        stmts.push(bind(s, id, shaped, Mode::Spec));
        parent
    } else {
        arbitrary("loan_parent%", tag_type)
    };
    let key = nested.map(|_| arbitrary("loan_frame_key%", &crate::ast_util::int_typ()));
    let name = if let Some(key) = &key {
        frame.next_site = 1;
        model.call(s, "ln", vec![integer(s, 0), key.clone(), integer(s, 1)])
    } else {
        arbitrary("loan_argument_name%", &model.operations["ln"].1)
    };
    let inputs = f.x.params.iter().map(|arg| var(s, &arg.x.name, &arg.x.typ)).collect::<Vec<_>>();
    let stored = matches!(effect.access, ScalarLoanAccess::SharedReturnStored(_)).then(||
        arbitrary("loan_incoming_field%", &model.operations["owner"].1));
    let return_names = shared_return::Names::new(s, model, &effect.access, |i| inputs.get(i).cloned(), stored,
        |label| arbitrary(label, &model.operations["ln"].1));
    let mut expected_exit = None;
    let domain = if matches!(effect.access, ScalarLoanAccess::GenericArgumentReturn { .. }) {
        // Arbitrary width, entry monitor, parent tag and loan identifiers
        // are bound once. The exit VC therefore quantifies over every width.
        let width = arbitrary("loan_pointee_width%", &crate::ast_util::int_typ());
        return_names.as_ref().expect("reference result").entry(
            s, model, vec![entry.clone(), parent.clone(), name.clone(), width], 0)
    } else if let ScalarLoanAccess::StoredRecord { actions, .. } = &effect.access {
        let mut tags = HashMap::new();
        let mut shadows = HashMap::new();
        for step in &**actions {
            if let LoanRecordStep::Through { slot, .. } = step
                && !tags.contains_key(&slot.field) {
                let id = frame.temp("loan_record_field%");
                // arbitrary() names an AirLocal. Give every distinct field
                // its own binder, even when two referents have the same type.
                let label = format!("loan_incoming_referent%{}", tags.len());
                let value = arbitrary(&label, tag_type);
                stmts.push(bind(s, tag_name(&id), value.clone(), Mode::Spec));
                frame.tags.insert(id.clone());
                tags.insert(slot.field.clone(), value);
                shadows.insert(slot.field.clone(), stored::FieldValue::Incoming(id));
            }
        }
        frame.stored.insert(p.x.name.clone(), shadows);
        let (domain, post) = stored::relation(model, s, entry.clone(), parent.clone(), name.clone(),
                                              effect.width, actions, &tags);
        let id = frame.temp("loan_expected_record_exit%");
        expected_exit = Some(var(s, &id, &post.typ));
        stmts.push(bind(s, id, post, Mode::Spec));
        domain
    } else if let ScalarLoanAccess::MutableCalls { actions } = &effect.access {
        let names=(0..nested_mut::name_count(actions)).map(|i|arbitrary(&format!("loan_nested_name%{i}"),&model.operations["ln"].1)).collect::<Vec<_>>();
        let (domain,post)=nested_mut::relation(model,s,entry.clone(),parent.clone(),name.clone(),effect.width,actions,&names);
        let id=frame.temp("loan_expected_nested_exit%");
        expected_exit=Some(var(s,&id,&post.typ));
        stmts.push(bind(s,id,post,Mode::Spec));
        frame.nested_names=Some((names,0));
        domain
    } else if let ScalarLoanAccess::MutableSlice { actions } = &effect.access {
        let (domain,post) = slice_effect::for_parameter(model,s,entry.clone(),parent.clone(),name.clone(),&inputs,effect,actions);
        let id = frame.temp("loan_expected_slice_exit%");
        expected_exit = Some(var(s,&id,&post.typ));
        stmts.push(bind(s,id,post,Mode::Spec));
        domain
    } else if let Some(key) = &key {
        let entry_op = if effect.access.is_shared() { "shared_frame_entry" } else { "mutable_frame_entry" };
        let mut domain = model.call(s, entry_op, vec![
            entry.clone(), parent.clone(), key.clone(), integer(s, effect.width),
        ]);
        if let TypX::Decorate(TypDecoration::Ref, _, record) = &*p.x.typ
            && let TypX::Datatype(dt, ..) = &**record
            && let Some(slots) = model.stored_records.get(dt)
        {
            let mut shadows = HashMap::new();
            for (i, slot) in slots.iter().enumerate() {
                let (field, width) = (&slot.field, slot.width);
                if !nested.is_some_and(|used| used.contains(&(dt.clone(), field.clone()))) {
                    continue;
                }
                let id = VarIdent(Arc::new(format!("loan_incoming_slot%{i}")), VarIdentDisambiguate::AirLocal);
                let value = arbitrary(&tag_name(&id).0, &model.operations["owner"].1);
                let condition = model.call(s, "shared_frame_field", vec![
                    entry.clone(), value, integer(s, width),
                ]);
                domain = SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, domain, condition));
                frame.tags.insert(id.clone());
                shadows.insert(field.clone(), stored::FieldValue::Incoming(id));
            }
            frame.stored.insert(p.x.name.clone(), shadows);
        }
        if promoted {
            let world = model.call(s, "promoted_world", vec![entry.clone()]);
            domain = domain.new_x(ExprX::Logical(LogicalOp::And, domain.clone(), world));
        }
        for global in statics {
            let world = model.call(s, "static_world", vec![
                entry.clone(), model.static_name(s, global), integer(s, global.width),
            ]);
            domain = SpannedTyped::new(s, &bool_typ(), ExprX::Logical(LogicalOp::And, domain, world));
        }
        domain
    } else { model.entry_condition(
        s,
        effect,
        entry.clone(),
        parent.clone(),
        name.clone(),
        &argument,
        return_names.as_ref(),
    ) };
    let domain_id = VarIdent(
        Arc::new("loan_admitted%".into()),
        VarIdentDisambiguate::AirLocal,
    );
    let admitted = var(s, &domain_id, &domain.typ);
    stmts.push(bind(s, domain_id, domain.clone(), Mode::Spec));
    stmts.push(bind(s, frame.monitor.clone(), entry.clone(), Mode::Spec));
    frame.input = Some(ScalarInput {
        entry,
        parent: parent.clone(),
        name: name.clone(),
        admitted,
        domain,
        param: p.x.name.clone(),
        access: effect.access.clone(),
        return_names,
        frame_key: key,
        expected_exit,
    });
    let m = frame.state(s);
    if model.readable_inputs.contains_key(&f.x.name) {
        // Prove the declared clause under the existing admission predicate.
        // The body can use it without strengthening the public safety contract.
        let query = surface::Observation::Permission(parent.clone(), false);
        stmts.push(frame.check(s, query.lower(model, s, &m),
            "loan check: the shared entry must imply the declared readable requirement".into()));
    }
    stmts.push(bind(
        s,
        tag_name(&p.x.name),
        model.call(s, "child", vec![m.clone(), parent.clone(), name.clone()]),
        Mode::Spec,
    ));
    frame.tags.insert(p.x.name.clone());
    let perm = model.call(
        s,
        "init_perm",
        vec![
            m.clone(),
            parent.clone(),
            model.call(s, "frz", vec![]),
            mk_bool(s, !effect.access.is_shared()),
            mk_bool(s, true),
        ],
    );
    let mut args = vec![m, parent, name, perm];
    let pre = model.call(s, "borrow_ok", args.clone());
    args.push(mk_bool(s, true));
    stmts.extend(frame.transition(
        s,
        pre,
        model.call(s, "borrowed", args),
        if effect.access.is_shared() {
            "protected shared borrow"
        } else {
            "protected mutable borrow"
        },
    ));
    inputs_prefix.extend(stmts);
    inputs_prefix
}

pub(super) fn instrument(
    f: &Function,
    body: &Expr,
    info: &ResolutionInfo,
    model: &Model,
) -> Result<(Expr, PhysicalCoverage), PhysicalCoverage> {
    if f.x.mode != Mode::Exec {
        return Err(PhysicalCoverage::ProofBody);
    }
    if !model.operations.contains_key("initial_state") {
        return Err(PhysicalCoverage::ModelUnavailable);
    }
    if scalar_identity(f, body, info) {
        return Ok((body.clone(), PhysicalCoverage::ScalarIdentity));
    }
    let parameter = model.scalar_parameter(f);
    let transfer = flow::signature(f);
    let projection = projection::projection_signature(f).and_then(|inputs| {
        let origin = f.x.attrs.loan_signature.as_ref()?.retained.as_ref()?.parameter;
        (inputs.contains(&origin) && projection::valid_origin(f, origin)).then_some((inputs, origin))
    });
    let group = shared_group_signature(f);
    let returned = parameter.as_ref()
        .and_then(|(index, p, _)| shared_return::plan(f, *index, p, body, info, model));
    let group_return = group.as_ref().and_then(|inputs| {
        if !matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(_))
            || model.spatial_posts.contains_key(&f.x.name) { return None; }
        parameter_return::plan_with_accesses(f, body, info, inputs, model)
    });
    if f.x.outer_ret.x.mode == Mode::Exec && is_borrowed_resource_type(&f.x.outer_ret.x.typ)
        && !returns_pointer(f) && returned.is_none() && group_return.is_none() && projection.is_none() {
        return Err(PhysicalCoverage::ReturnedReferenceNeedsLowering);
    }
    if parameter.is_none() && group.is_none() && projection.is_none() && transfer.is_none()
        && f.x
            .params
            .iter()
            .any(|p| !(plain_storage(&p.x.typ, &model.layouts) || is_function_handle(&p.x.typ))
                || p.x.mode != Mode::Exec)
    {
        return Err(PhysicalCoverage::ParameterNeedsLowering);
    }
    let mut owners = HashSet::new();
    let mut has_borrow = false;
    let mut has_loop = false;
    let mut writes_referent = false;
    let mut writes_element = false;
    let mut branches = false;
    let mut used_fields = BTreeSet::new();
    let mut statics = BTreeSet::new();
    let mut interface_call = false;
    let mut promoted = false;
    expr_visitor_walk(body, &mut |e| {
        if proof_observation(e) {
            return VisitorControlFlow::Return;
        }
        promoted |= projection::promoted_unit_slot(e, info);
        has_loop |= matches!(&e.x, ExprX::Loop { .. });
        if let ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, callee, ..), .. } = &e.x {
            interface_call |= model.interface_calls.contains_key(callee)
                || model.effect_aliases.contains_key(callee);
            let direct = model.effects.get(callee).into_iter();
            let aliased = model
                .effect_aliases
                .get(callee)
                .into_iter()
                .flatten()
                .filter_map(|t| model.effects.get(t));
            for effect in direct.chain(aliased) {
                match &effect.access {
                    ScalarLoanAccess::SharedReturnStored(slot) => {
                        used_fields.insert((slot.datatype.clone(), slot.field.clone()));
                    }
                    ScalarLoanAccess::SharedReturnStatic(global) => { statics.insert(global.clone()); }
                    ScalarLoanAccess::SharedProjection { promoted: uses_slot, .. } => promoted |= *uses_slot,
                    ScalarLoanAccess::ScalarFrame { statics: dependencies, promoted: uses_slot, .. } => {
                        statics.extend(dependencies.iter().cloned());
                        promoted |= *uses_slot;
                    }
                    _ => {}
                }
            }
        }
        // A local holder's reference fields are storage locations in their
        // own right. Allocate the holder even if only its payload is borrowed.
        if let ExprX::Block(stmts, _) = &e.x {
            for st in stmts.iter() {
                if let StmtX::Decl { pattern, .. } = &st.x
                    && let PatternX::Var(b) = &pattern.x
                    && let TypX::Datatype(dt, ..) = &*b.typ
                    && model.stored_records.contains_key(dt)
                {
                    owners.insert(b.name.clone());
                }
            }
        }
        writes_referent |=
            matches!(&e.x, ExprX::Assign { place, .. } if matches!(&place.x, PlaceX::DerefMut(_)));
        writes_element |= matches!(&e.x, ExprX::Assign { place, .. }
            if matches!(&place.x, PlaceX::Index(base, ..) if matches!(&base.x, PlaceX::DerefMut(_))));
        branches |= matches!(
            &e.x,
            ExprX::Return(_) | ExprX::If(..) | ExprX::Logical(..) | ExprX::Loop { .. }
        );
        let p = match &e.x {
            ExprX::BorrowMut(p) | ExprX::TwoPhaseBorrowMut(p) => Some(p),
            ExprX::ReadPlace(p, k)
                if matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::ImmutBor)) =>
            {
                Some(p)
            }
            _ => None,
        };
        has_borrow |= p.is_some();
        if let Some(p) = p
            && let Some(v) = borrowed_local(p)
            && (model.width(&p.typ).is_some() || is_function_handle(&p.typ) || matches!(&p.x, PlaceX::Field(..)))
        {
            owners.insert(v.clone());
        }
        VisitorControlFlow::Recurse
    });
    // A call through a pointer of unknown targets needs a supply of fresh
    // names for its outcomes, which the frame key provides.
    let nested = parameter.as_ref().is_some_and(|(_,p,_)| {
        (has_borrow || interface_call) && returned.is_none() && !has_loop && owners.is_empty()
            && matches!(&*p.x.typ, TypX::Decorate(TypDecoration::Ref, _, t) if model.width(t).is_some())
            && scalar_or_array(&f.x.outer_ret.x.typ)
    });
    let nested_mut = if let Some((_,p,width))=parameter
        && matches!(&*p.x.typ,TypX::MutRef(t) if matches!(&**t,TypX::Int(_) | TypX::Bool))
        && has_borrow && returned.is_none() && !has_loop && owners.is_empty() {
        nested_mut::infer(p,width,body,info,model)?
    } else { None };
    let mutable_frame = parameter.as_ref().is_some_and(|(_, p, _)| {
        has_borrow && returned.is_none() && owners.is_empty() && nested_mut.is_none()
            && matches!(&*p.x.typ, TypX::MutRef(t) if scalar_or_array(t))
            && (scalar_or_array(&f.x.outer_ret.x.typ)
                || matches!(&*f.x.outer_ret.x.typ, TypX::Datatype(Dt::Tuple(0), ..)))
    });
    if parameter.is_some() && projection.is_none() && transfer.is_none() && has_borrow && returned.is_none() && !nested && nested_mut.is_none() && !mutable_frame {
        // This contract has one fresh argument name. Nested retags and local
        // allocations need a supply of fresh names for the whole activation.
        return Err(PhysicalCoverage::ParameterNeedsLowering);
    }
    let value_only = parameter.is_none() && owners.is_empty() && !has_borrow
        && !f.x.attrs.is_external_body && f.x.proxy.is_none() && value_signature(f);
    if owners.is_empty() && parameter.is_none() && group.is_none() && projection.is_none() && transfer.is_none() && !value_only {
        return Err(PhysicalCoverage::NoLocalOwnerSelected);
    }
    let monitor = VarIdent(
        Arc::new("loan_physical%".into()),
        VarIdentDisambiguate::AirLocal,
    );
    let mut frame = Frame {
        info,
        model,
        monitor: monitor.clone(),
        owners,
        tags: HashSet::new(),
        stored: HashMap::new(),
        variants: HashMap::new(),
        active: vec![],
        shared_owners: vec![],
        uninitialized_decls: HashSet::new(),
        initialized_refs: BTreeSet::new(),
        function_handles: BTreeSet::new(),
        handle_selectors: HashMap::new(),
        handle_holders: HashSet::new(),
        target_indices: HashMap::new(),
        readable_origins: Default::default(),
        loop_refs: if has_loop {
            loop_refs::LoopReferences::infer(body, info, model)
        } else {
            Default::default()
        },
        immutable_scalars: f.x.params.iter()
            .filter(|p| !p.x.user_mut && matches!(&*p.x.typ, TypX::Int(_) | TypX::Bool))
            .map(|p| p.x.name.clone()).collect(),
        requires: &f.x.require,
        first_pending: None,
        missing_contract: None,
        nested_names: None,
        reserved_sites: 0,
        next_site: 0,
        input: None,
        shared_group: None,
        value_entry: None,
        loop_frame: None,
    };
    if let Some((inputs, results)) = transfer {
        return flow::instrument(&mut frame, f, body, inputs, results)
            .ok_or_else(|| match &frame.missing_contract {
                Some((fun, at)) => PhysicalCoverage::MissingCallContract {
                    callee: crate::ast_util::fun_as_friendly_rust_name(fun), span: at.clone(),
                },
                None => PhysicalCoverage::UnsupportedBody { span: body.span.as_string.to_string() },
            });
    }
    if let Some((inputs, parameter)) = projection {
        return projection::instrument(&mut frame, f, body, &inputs, parameter, promoted)
            .ok_or_else(|| match &frame.missing_contract {
                Some((fun, span)) => PhysicalCoverage::MissingCallContract {
                    callee: crate::ast_util::fun_as_friendly_rust_name(fun),
                    span: span.clone(),
                },
                None => PhysicalCoverage::UnsupportedBody {
                    span: frame.first_pending.as_ref().unwrap_or(&body.span).as_string.to_string(),
                }
            });
    }
    if let (Some(inputs), Some((plan, path, actions))) = (&group, group_return) {
        let mutable = shared_group::mutable_mask(f, inputs);
        let entry = shared_group::enter(&mut frame, f, inputs, &mutable, &actions, Some(&path), false, false);
        let checked = parameter_return::finish(&mut frame, plan).ok_or_else(||
            PhysicalCoverage::UnsupportedBody { span: body.span.as_string.to_string() })?;
        let coverage = PhysicalCoverage::ParameterReturnInstrumented {
            inputs: Arc::new(inputs.clone()), mutable: Arc::new(mutable), actions: Arc::new(actions), path: Arc::new(path),
        };
        return Ok((mk_block(&body.span, entry, Some(checked)), coverage));
    }
    let group_frame = group.as_ref().is_some_and(|inputs| interface_call && !has_loop
        && !shared_group::mutable_mask(f, inputs).iter().any(|m| *m));
    let group = if let Some(inputs) = group {
        let actions = if group_frame { vec![] } else { shared_group::actions(f, body, info, model, &inputs).ok_or_else(||
            PhysicalCoverage::UnsupportedBody { span: body.span.as_string.to_string() })? };
        Some((inputs,actions))
    } else {
        shared_group::guarded_single(f).and_then(|inputs| {
            let actions = shared_group::actions(f, body, info, model, &inputs)?;
            actions.iter().any(|a| !a.when.is_empty()).then_some((inputs,actions))
        })
    };
    let (mut entry, coverage) = if let Some((inputs, actions)) = group {
        let mutable = shared_group::mutable_mask(f,&inputs);
        let entry = shared_group::enter(&mut frame,f,&inputs,&mutable,&actions,None,group_frame,promoted);
        let coverage = if group_frame {
            PhysicalCoverage::SharedGroupFrameInstrumented { inputs: Arc::new(inputs) }
        } else if let [(parameter, width)] = inputs.as_slice() {
            PhysicalCoverage::ConditionalScalarCalleeInstrumented {
                parameter: *parameter, width: *width, actions: Arc::new(actions),
            }
        } else if mutable.iter().any(|m| *m) || actions.iter().any(|a| !a.when.is_empty()) {
            PhysicalCoverage::MixedParametersInstrumented { inputs: Arc::new(inputs), mutable: Arc::new(mutable), actions: Arc::new(actions) }
        } else {
            PhysicalCoverage::SharedParametersInstrumented { inputs: Arc::new(inputs), reads: Arc::new(actions.into_iter().map(|a|a.input).collect()) }
        };
        (entry,coverage)
    } else if let Some((parameter, p, width)) = parameter {
        let (access, coverage) = if let Some(plan) = &returned {
            (plan.access(), plan.coverage(parameter, width))
        } else if let Some(actions)=nested_mut {
            let access=ScalarLoanAccess::MutableCalls {actions:Arc::new(actions)};
            (access.clone(),PhysicalCoverage::MutableScalarCalleeInstrumented {parameter,width,access})
        } else if mutable_frame {
            let effect = scalar_frame::candidate(f, parameter, width, true, &statics, promoted);
            (effect.clone().unwrap_or(ScalarLoanAccess::MutableMayWrite),
             PhysicalCoverage::MutableFrameBodyInstrumented { parameter, width, effect })
        } else if slice_effect::element_width(&p.x.typ).is_some() {
            let actions = slice_effect::infer(f,body,p,info,model).ok_or_else(||
                PhysicalCoverage::UnsupportedBody { span: body.span.as_string.to_string() })?;
            (ScalarLoanAccess::MutableSlice { actions: actions.clone() },
                PhysicalCoverage::MutableSliceCalleeInstrumented { parameter, element_width:width, actions })
        } else if let TypX::MutRef(t) = &*p.x.typ
            && let TypX::Datatype(dt, ..) = &**t
            && model.stored_records.contains_key(dt) {
            let actions = stored::infer(body, p, dt, model, info).ok_or_else(||
                PhysicalCoverage::UnsupportedBody { span: body.span.as_string.to_string() })?;
            (ScalarLoanAccess::StoredRecord { datatype: dt.clone(), actions: actions.clone() },
             PhysicalCoverage::StoredRecordCalleeInstrumented { parameter, width, datatype: dt.clone(), actions })
        } else if matches!(&*p.x.typ, TypX::MutRef(t) if matches!(&**t, TypX::Datatype(Dt::Path(_), ..))) {
            let Some((actions, layouts)) = record_effect::infer(body, p, info, model) else {
                return Err(PhysicalCoverage::UnsupportedBody { span: body.span.as_string.to_string() });
            };
            (ScalarLoanAccess::MutableRecord { actions: actions.clone(), layouts: layouts.clone() },
             PhysicalCoverage::MutableRecordCalleeInstrumented { parameter, width, actions, layouts })
        } else if matches!(&*p.x.typ, TypX::MutRef(_)) {
            // This classification proposes a relation. The VCs on every exit
            // decide whether the source body actually satisfies it.
            // A projected write can miss the watched byte, even without a
            // branch. Prove the allowed pointwise exits against the body.
            let access = match (writes_referent || writes_element, branches || writes_element) {
                (false, _) => ScalarLoanAccess::MutableRead,
                (true, false) => ScalarLoanAccess::MutableWrite,
                (true, true) => ScalarLoanAccess::MutableMayWrite,
            };
            (
                access.clone(),
                PhysicalCoverage::MutableScalarCalleeInstrumented {
                    parameter,
                    width,
                    access,
                },
            )
        } else if nested {
            let effect = scalar_frame::candidate(f, parameter, width, false, &statics, promoted);
            (effect.clone().unwrap_or(ScalarLoanAccess::Shared),
             PhysicalCoverage::SharedFrameBodyInstrumented { parameter, width, effect })
        } else if matches!(&*p.x.typ, TypX::Decorate(TypDecoration::Ref, _, t) if matches!(&**t, TypX::Primitive(Primitive::Slice, _)))
        {
            (
                ScalarLoanAccess::SharedSlice,
                PhysicalCoverage::SharedSliceCalleeInstrumented {
                    parameter,
                    element_width: width,
                },
            )
        } else {
            (
                ScalarLoanAccess::Shared,
                PhysicalCoverage::SharedScalarCalleeInstrumented { parameter, width },
            )
        };
        let effect = ScalarLoanEffect {
            parameter,
            width,
            access,
        };
        (enter_parameter(&mut frame, f, p, &effect, (nested || mutable_frame).then_some(&used_fields), &statics, promoted), coverage)
    } else if value_only {
        let s = &body.span;
        let typ = &model.operations["initial_state"].1;
        let id = frame.temp("loan_value_entry%");
        let initial = var(s, &id, typ);
        frame.value_entry = Some(initial.clone());
        (vec![bind(s, id, SpannedTyped::new(s, typ, ExprX::Nondeterministic), Mode::Spec),
              bind(s, monitor, initial, Mode::Spec)], PhysicalCoverage::ValueCalleePreservesMonitor)
    } else {
        (
            vec![bind(
                &body.span,
                monitor,
                model.call(&body.span, "initial_state", vec![]),
                Mode::Spec,
            )],
            PhysicalCoverage::LocalFrameInstrumented,
        )
    };
    // An isolated frame starts after initialization of immutable statics.
    // Every call that names the same item observes the same allocation.
    if frame.input.is_none() && frame.shared_group.is_none() && !value_only {
        let s = &body.span;
        if promoted {
            let world = vec![frame.state(s), model.call(s, "promoted_root", vec![])];
            entry.extend(frame.transition(s, model.call(s, "fresh_ok", world.clone()),
                model.call(s, "after_alloc", world), "initializing a promoted reference slot"));
        }
        for global in &statics {
            let world = vec![frame.state(s), model.static_name(s, global)];
            entry.extend(frame.transition(s, model.call(s, "static_setup_ok", world.clone()),
                model.call(s, "after_alloc", world), "initializing an immutable static"));
        }
    }
    if let Some(plan) = returned {
        return Ok((shared_return::finish(&mut frame, f, body, plan, entry)?, coverage));
    }
    if has_loop && frame.input.is_none() && !value_only {
        let s = &body.span;
        let initial_id = frame.temp("loan_initial_watch%");
        let initial = frame.state(s);
        let saved = var(s, &initial_id, &initial.typ);
        entry.push(bind(s, initial_id, initial, Mode::Spec));
        let next = frame.temp("loan_next_serial%");
        entry.push(bind(s, next.clone(), integer(s, 0), Mode::Spec));
        frame.loop_frame = Some(LocalLoopFrame {
            initial: saved,
            next,
        });
    }
    for param in f.x.params.iter() {
        if frame.owners.contains(&param.x.name) {
            entry.extend(
                frame
                    .allocate(&param.span, &param.x.name, &param.x.typ)
                    .ok_or(PhysicalCoverage::ParameterNeedsLowering)?,
            );
        }
    }
    let transformed = frame.expr(body).ok_or_else(|| {
        if let Some((fun, span)) = &frame.missing_contract {
            PhysicalCoverage::MissingCallContract {
                callee: crate::ast_util::fun_as_friendly_rust_name(fun),
                span: span.clone(),
            }
        } else {
            PhysicalCoverage::UnsupportedBody {
                span: frame
                    .first_pending
                    .as_ref()
                    .unwrap_or(&body.span)
                    .as_string
                    .to_string(),
            }
        }
    })?;
    if let Some((names,used))=&frame.nested_names && *used!=names.len() {
        return Err(PhysicalCoverage::UnsupportedBody {span:body.span.as_string.to_string()});
    }
    let result = frame
        .exit(&body.span, 0, &mut entry, Some(transformed), true)
        .ok_or_else(|| PhysicalCoverage::UnsupportedBody {
            span: body.span.as_string.to_string(),
        })?;
    Ok((mk_block(&body.span, entry, result), coverage))
}
