//! Resource ownership checks inserted into the verification copy of the VIR.
//! A tracked place remains physically readable after its resource has been
//! transferred. Represent its logical initialization explicitly in the VC.
mod callable;
mod fn_pointer;
pub use fn_pointer::check_uses as check_fn_pointer_uses;
mod physical;
mod returned_dependency;
pub use returned_dependency::record as record_checked_dependencies;
mod public_spans;
pub use public_spans::take_spatial_ensures;
mod retained;
mod surface;
pub use surface::check_context as check_surface_context;

pub fn model_module() -> Path {
    crate::path!(CrateId::Vstd => "loans")
}

use crate::ast::*;
use crate::ast_util::{bool_typ, mk_block, mk_bool, unit_typ};
use crate::ast_visitor::{VisitorScopeMap, map_expr_visitor_env};
use crate::def::Spanned;
use crate::messages::{Span, error};
use crate::resolution_inference::{CapturedPlace, ResolutionInfo};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// Concrete by-value inputs and output for the scalar monitor contract.
pub fn scalar_value_signature(
    kind: &FunctionKind,
    mode: Mode,
    type_params: &[Ident],
    params: &[Param],
    ret: &Param,
) -> bool {
    let scalar = |p: &Param| {
        p.x.mode == Mode::Exec
            && matches!(&*p.x.typ, TypX::Int(_) | TypX::Bool | TypX::Datatype(Dt::Tuple(0), _, _))
    };
    matches!(kind, FunctionKind::Static) && mode == Mode::Exec && type_params.is_empty()
        && params.iter().all(scalar) && scalar(ret)
}

/// A per-site derivation recorded before simplifying the verification copy.
/// Emitting an assertion and proving it are separate stages.
#[derive(Clone, serde::Serialize)]
pub struct LoanSite {
    pub id: crate::messages::AstId,
    pub kind: &'static str,
    pub span: String,
    pub providers: Vec<String>,
    pub coercions: Vec<crate::messages::AstId>,
    pub causes: Vec<String>,
    pub residuals: Vec<LoanResidual>,
    pub type_arguments: Vec<LoanType>,
    pub origin: Option<usize>,
    pub rule: &'static str,
    pub obligations: Vec<String>,
}

impl LoanSite {
    fn new(kind: &'static str, at: &Span, providers: Vec<String>, residuals: Vec<LoanResidual>, rule: &'static str) -> Self {
        Self {
            id: at.id, kind, span: at.as_string.to_string(), providers, coercions: vec![], causes: vec![],
            residuals, type_arguments: vec![], origin: None, rule, obligations: vec![],
        }
    }
}

// Keep the JSON coverage format while retaining the source location for diagnostics.
fn serialize_call_span<S: serde::Serializer>(span: &Span, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(&span.as_string)
}

/// Describes instrumentation coverage separately from the SMT verdict.
#[derive(Clone, serde::Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PhysicalCoverage {
    LocalFrameInstrumented,
    PointerFlowInstrumented { flow: Arc<LoanFlow> },
    SharedGroupFrameInstrumented { inputs: Arc<Vec<(usize, usize)>> },
    SharedProjectionInstrumented { parameter: usize, inputs: Arc<Vec<usize>>, sites: usize, promoted: bool, mutable: bool },
    GenericArgumentReturnInstrumented { parameter: usize, type_parameter: usize, mutable: bool },
    ConditionalScalarCalleeInstrumented { parameter: usize, width: usize, actions: Arc<Vec<LoanParameterAccess>> },
    ParameterReturnInstrumented { inputs: Arc<Vec<(usize, usize)>>, mutable: Arc<Vec<bool>>, actions: Arc<Vec<LoanParameterAccess>>, path: Arc<LoanParameterReturn> },
    MixedParametersInstrumented { inputs: Arc<Vec<(usize,usize)>>, mutable: Arc<Vec<bool>>, actions: Arc<Vec<LoanParameterAccess>> },
    SharedParametersInstrumented { inputs: Arc<Vec<(usize,usize)>>, reads: Arc<Vec<usize>> },
    SharedScalarCalleeInstrumented { parameter: usize, width: usize },
    SharedScalarReturnInstrumented { parameter: usize, width: usize },
    SharedFieldReturnInstrumented { parameter: usize, width: usize, offset: usize, field_width: usize, layouts: Arc<Vec<Dt>> },
    ConditionalFieldReturnInstrumented { parameter: usize, width: usize, offset: Arc<LoanFieldOffset>, field_width: usize, layouts: Arc<Vec<Dt>> },
    MutableRecordCalleeInstrumented { parameter: usize, width: usize, actions: Arc<Vec<LoanFieldAccess>>, layouts: Arc<Vec<Dt>> },
    StoredRecordCalleeInstrumented { parameter: usize, width: usize, datatype: Dt, actions: Arc<Vec<LoanRecordStep>> },
    SharedStaticReturnInstrumented { parameter: usize, width: usize, global: Arc<LoanStatic> },
    SharedStoredReturnInstrumented { parameter: usize, width: usize, slot: Arc<StoredLoanField> },
    MutableArgumentReturnInstrumented { parameter: usize, width: usize },
    MutableFieldReturnInstrumented { parameter: usize, width: usize, offset: usize, field_width: usize, layouts: Arc<Vec<Dt>> },
    ConditionalMutableFieldReturnInstrumented { parameter: usize, width: usize, path: Arc<MutableReturnPath>, field_width: usize, layouts: Arc<Vec<Dt>> },
    SharedFrameBodyInstrumented { parameter: usize, width: usize, effect: Option<ScalarLoanAccess> },
    MutableFrameBodyInstrumented { parameter: usize, width: usize, effect: Option<ScalarLoanAccess> },
    SharedSliceCalleeInstrumented { parameter: usize, element_width: usize },
    MutableSliceCalleeInstrumented { parameter: usize, element_width: usize, actions: Arc<Vec<LoanSliceAccess>> },
    MutableScalarCalleeInstrumented { parameter: usize, width: usize, access: ScalarLoanAccess },
    NoLocalOwnerSelected,
    ValueCalleePreservesMonitor,
    ScalarIdentity,
    ParameterNeedsLowering,
    ReturnedReferenceNeedsLowering,
    MissingCallContract {
        callee: String,
        #[serde(serialize_with = "serialize_call_span")]
        span: Span,
    },
    UnsupportedBody { span: String },
    ModelUnavailable,
    ProofBody,
}

impl PhysicalCoverage {
    /// The body's Tree Borrows instrumentation was produced (rule FP, checker B
    /// fails closed on every other status).
    /// Why the body is not instrumented, for a fail-closed diagnostic.
    pub fn reason(&self) -> String {
        match self {
            Self::NoLocalOwnerSelected => "no local owner is monitored".into(),
            Self::ScalarIdentity => "only scalar instances of this identity are covered".into(),
            Self::ValueCalleePreservesMonitor => "the body only preserves the monitor".into(),
            Self::ParameterNeedsLowering => "a parameter needs lowering".into(),
            Self::ReturnedReferenceNeedsLowering => "the returned reference needs lowering".into(),
            Self::MissingCallContract { callee, span } => format!("no physical contract for `{callee}` at {}", span.as_string),
            Self::UnsupportedBody { span } => format!("unsupported expression at {span}"),
            Self::ModelUnavailable => "the model is unavailable".into(),
            Self::ProofBody => "proof body".into(),
            _ => "instrumented".into(),
        }
    }

    pub fn instruments(&self) -> bool {
        !matches!(self, Self::NoLocalOwnerSelected | Self::ValueCalleePreservesMonitor | Self::ScalarIdentity
            | Self::ParameterNeedsLowering | Self::ReturnedReferenceNeedsLowering
            | Self::MissingCallContract { .. } | Self::UnsupportedBody { .. }
            | Self::ModelUnavailable | Self::ProofBody)
    }

    pub fn scalar_effect(&self) -> Option<ScalarLoanEffect> {
        match *self {
            Self::SharedFrameBodyInstrumented { parameter, width, effect: Some(ref access) }
            | Self::MutableFrameBodyInstrumented { parameter, width, effect: Some(ref access) } =>
                Some(ScalarLoanEffect { parameter, width, access: access.clone() }),
            Self::SharedProjectionInstrumented { parameter, ref inputs, sites, promoted, mutable } => Some(ScalarLoanEffect {
                parameter, width: 0, access: ScalarLoanAccess::SharedProjection { inputs: inputs.clone(), sites, promoted, mutable },
            }),
            Self::StoredRecordCalleeInstrumented { parameter, width, ref datatype, ref actions } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::StoredRecord {
                    datatype: datatype.clone(), actions: actions.clone(),
                } })
            }
            Self::MutableRecordCalleeInstrumented { parameter, width, ref actions, ref layouts } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::MutableRecord {
                    actions: actions.clone(), layouts: layouts.clone(),
                } })
            }
            Self::ConditionalScalarCalleeInstrumented { parameter, width, ref actions } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::MixedParameters {
                    inputs: Arc::new(vec![(parameter,width)]), mutable: Arc::new(vec![true]), actions: actions.clone(),
                } })
            }
            Self::ParameterReturnInstrumented { ref inputs, ref mutable, ref actions, ref path } => {
                let &(parameter, width) = inputs.first()?;
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::ParameterReturn {
                    inputs: inputs.clone(), mutable: mutable.clone(), actions: actions.clone(), path: path.clone(),
                } })
            }
            Self::MixedParametersInstrumented { ref inputs, ref mutable, ref actions } => {
                let &(parameter,width) = inputs.first()?;
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::MixedParameters {
                    inputs: inputs.clone(), mutable: mutable.clone(), actions: actions.clone(),
                } })
            }
            Self::SharedParametersInstrumented { ref inputs, ref reads } => {
                let &(parameter,width) = inputs.first()?;
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::SharedParameters {
                    inputs: inputs.clone(), reads: reads.clone(),
                } })
            }
            Self::GenericArgumentReturnInstrumented { parameter, type_parameter, mutable } => Some(ScalarLoanEffect {
                parameter, width: 0, access: ScalarLoanAccess::GenericArgumentReturn { type_parameter, mutable },
            }),
            Self::SharedScalarCalleeInstrumented { parameter, width } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::Shared })
            }
            Self::SharedScalarReturnInstrumented { parameter, width } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::SharedReturnCopy })
            }
            Self::SharedFieldReturnInstrumented { parameter, width, offset, field_width, ref layouts } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::SharedReturnField { offset, field_width, layouts: layouts.clone() } })
            }
            Self::MutableArgumentReturnInstrumented { parameter, width } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::MutableReturnArgument })
            }
            Self::MutableFieldReturnInstrumented { parameter, width, offset, field_width, ref layouts } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::MutableReturnField { offset, field_width, layouts: layouts.clone() } })
            }
            Self::ConditionalMutableFieldReturnInstrumented { parameter, width, ref path, field_width, ref layouts } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::MutableReturnChoice {
                    path: path.clone(), field_width, layouts: layouts.clone(),
                } })
            }
            Self::ConditionalFieldReturnInstrumented { parameter, width, ref offset, field_width, ref layouts } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::SharedReturnChoice { offset: offset.clone(), field_width, layouts: layouts.clone() } })
            }
            Self::SharedStaticReturnInstrumented { parameter, width, ref global } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::SharedReturnStatic(global.clone()) })
            }
            Self::SharedStoredReturnInstrumented { parameter, width, ref slot } => {
                Some(ScalarLoanEffect { parameter, width, access: ScalarLoanAccess::SharedReturnStored(slot.clone()) })
            }
            Self::MutableSliceCalleeInstrumented { parameter, element_width, ref actions } => {
                Some(ScalarLoanEffect { parameter, width: element_width,
                    access: ScalarLoanAccess::MutableSlice { actions: actions.clone() } })
            }
            Self::SharedSliceCalleeInstrumented { parameter, element_width } => {
                Some(ScalarLoanEffect {
                    parameter,
                    width: element_width,
                    access: ScalarLoanAccess::SharedSlice,
                })
            }
            Self::MutableScalarCalleeInstrumented { parameter, width, ref access } => {
                Some(ScalarLoanEffect { parameter, width, access: access.clone() })
            }
            _ => None,
        }
    }
}

pub fn is_borrowed_resource_type(typ: &Typ) -> bool {
    match &**typ {
        TypX::Decorate(TypDecoration::Tracked, _, t) => is_borrowed_resource_type(t),
        TypX::Decorate(TypDecoration::Ref, _, _) | TypX::MutRef(_) => true,
        _ => false,
    }
}

/// Recognise a return borrowing a field of a tracked argument. Crossing a
/// reference stored in a field reaches a different allocation.
fn returned_projection<'a>(
    expr: &'a Expr,
    fields: &mut Vec<Ident>,
    info: &ResolutionInfo,
) -> Option<&'a VarIdent> {
    fn from_place<'a>(p: &'a Place, fields: &mut Vec<Ident>) -> Option<&'a VarIdent> {
        match &p.x {
            PlaceX::DerefValue(ValueDeref::Shared, _, p) => match &p.x {
                PlaceX::Local(v) => Some(v),
                _ => None,
            },
            PlaceX::Field(f, base) => {
                let param = from_place(base, fields)?;
                fields.push(f.field.clone());
                Some(param)
            }
            _ => None,
        }
    }
    match &expr.x {
        ExprX::Block(stmts, Some(ret)) if stmts.is_empty() => {
            returned_projection(ret, fields, info)
        }
        ExprX::Unary(UnaryOp::CoerceMode {
            op_mode: Mode::Proof, from_mode: Mode::Proof, to_mode: Mode::Proof,
            kind: ModeCoercion::Field,
        }, inner) if matches!(&*inner.typ, TypX::Decorate(TypDecoration::Ref, _, t)
            if matches!(&**t, TypX::Decorate(TypDecoration::Tracked, ..))) => {
            returned_projection(inner, fields, info)
        }
        ExprX::ReadPlace(p, rk) => match info.read_kind_finals.get(&rk.id)? {
            ReadKind::Copy if let PlaceX::Local(v) = &p.x => Some(v),
            ReadKind::ImmutBor => {
                if let PlaceX::DerefValue(ValueDeref::Shared, _, tmp) = &p.x
                    && let PlaceX::Temporary(e) = &tmp.x
                {
                    returned_projection(e, fields, info)
                } else {
                    from_place(p, fields)
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn flag_name(local: &VarIdent) -> VarIdent {
    VarIdent(Arc::new(format!("loan_initialized%{}", local.0)), local.1.clone())
}

fn flag_decl(span: &Span, local: &VarIdent, initialized: bool) -> Stmt {
    let typ = bool_typ();
    let pattern = PatternX::Var(PatternBinding {
        name: flag_name(local),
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
            init: Some(PlaceX::spec_temporary(mk_bool(span, initialized))),
            els: None,
            assert_irrefutable: false,
        },
    )
}

fn flag_write(span: &Span, local: &VarIdent, value: bool) -> Stmt {
    let typ = bool_typ();
    let assign = ExprX::Assign {
        place: SpannedTyped::new(span, &typ, PlaceX::Local(flag_name(local))),
        rhs: mk_bool(span, value),
        op: None,
        typ,
        resolve: false,
    };
    Spanned::new(span.clone(), StmtX::Expr(SpannedTyped::new(span, &unit_typ(), assign)))
}

fn check_available(span: &Span, local: &VarIdent) -> Stmt {
    let assert = ExprX::AssertAssume {
        is_assume: false,
        expr: SpannedTyped::new(span, &bool_typ(), ExprX::Var(flag_name(local))),
        msg: Some(error(
            span,
            format!("loan check: tracked place `{}` must be initialized", local.0),
        )),
    };
    Spanned::new(span.clone(), StmtX::Expr(SpannedTyped::new(span, &unit_typ(), assert)))
}

/// A tracked local can be partly moved. A whole-value use checks every remaining
/// field, while restoring a field initializes exactly its own subplaces.
struct ResourcePlaces<'a> {
    types: &'a HashMap<Dt, Datatype>,
    fields: HashMap<VarIdent, Vec<(Vec<Ident>, VarIdent)>>,
}

fn owned_fields(
    types: &HashMap<Dt, Datatype>,
    typ: &Typ,
    tracked: bool,
    path: &mut Vec<Ident>,
    active: &mut HashSet<Dt>,
    out: &mut Vec<Vec<Ident>>,
) {
    match &**typ {
        TypX::Decorate(TypDecoration::Tracked, _, inner) => {
            return owned_fields(types, inner, true, path, active, out);
        }
        TypX::Decorate(TypDecoration::Arc, _, pointee)
            if !tracked && retained::owns_tracked(pointee, types, &mut HashSet::new()) =>
        {
            // The strong handle moves as one value. Cloning it does not
            // duplicate any initialization flags for the shared pointee.
            out.push(path.clone());
            return;
        }
        TypX::Datatype(Dt::Tuple(_), args, _) if !args.is_empty() => {
            for (i, t) in args.iter().enumerate() {
                path.push(crate::def::positional_field_ident(i));
                owned_fields(types, t, tracked, path, active, out);
                path.pop();
            }
            return;
        }
        TypX::Datatype(name, args, _) if types.contains_key(name) => {
            let dt = &types[name].x;
            if let [variant] = dt.variants.as_slice()
                && !matches!(dt.transparency, DatatypeTransparency::Never)
                && variant.fields.iter().any(|f| f.a.1 != Mode::Spec)
                && active.insert(name.clone())
            {
                for f in variant.fields.iter().filter(|f| f.a.1 != Mode::Spec) {
                    path.push(f.name.clone());
                    let t = crate::sst_util::subst_typ_for_datatype(&dt.typ_params, args, &f.a.0);
                    owned_fields(types, &t, tracked || f.a.1 == Mode::Proof, path, active, out);
                    path.pop();
                }
                active.remove(name);
                return;
            }
        }
        _ => {}
    }
    // References, opaque values, enums, and indivisible (including zero-sized)
    // tokens have an initialization flag for the containing place.
    if tracked {
        out.push(path.clone());
    }
}

fn projected_local<'a>(p: &'a Place, fields: &mut Vec<Ident>) -> Option<&'a VarIdent> {
    match &p.x {
        PlaceX::Local(v) => Some(v),
        PlaceX::ModeUnwrap(p, ModeWrapperMode::Proof) => projected_local(p, fields),
        PlaceX::Field(field, base) if matches!(&*base.typ, TypX::Datatype(..)) => {
            let root = projected_local(base, fields)?;
            fields.push(field.field.clone());
            Some(root)
        }
        _ => None,
    }
}

/// Keep a by-value capture only if the closure uses that place in proof or
/// exec code. The type-checking capture set can include erased spec mentions.
pub fn record_closure_moves(
    f: &Function, info: &mut ResolutionInfo, captures: &HashMap<crate::messages::AstId, Vec<CapturedPlace>>,
) {
    use crate::ast_visitor::{VisitorControlFlow, expr_visitor_walk};
    let Some(body) = &f.x.body else { return };
    if captures.is_empty() { return; }
    let mut moves = HashMap::new();
    expr_visitor_walk(body, &mut |closure| {
        if let ExprX::NonSpecClosure { body, .. } = &closure.x
            && let Some(candidates) = captures.get(&closure.span.id)
        {
            let mut used = HashSet::new();
            let mut observe = |p: &Place, bound: &[Ident]| {
                let mut fields = Vec::new();
                if let Some(local) = projected_local(p, &mut fields) {
                    fields.extend_from_slice(bound);
                    used.insert(CapturedPlace { local: local.clone(), fields });
                }
            };
            expr_visitor_walk(body, &mut |e| {
                match &e.x {
                    ExprX::ReadPlace(p, k) if matches!(info.read_kind_finals.get(&k.id),
                        Some(ReadKind::Move(_) | ReadKind::ImmutBor | ReadKind::Copy)) => observe(p, &[]),
                    ExprX::BorrowMut(p) | ExprX::BorrowMutTracked(p) | ExprX::TwoPhaseBorrowMut(p) => observe(p, &[]),
                    ExprX::Block(stmts, _) => for s in stmts.iter() {
                        if let StmtX::Decl { pattern, init: Some(p), .. } = &s.x {
                            ownership_bindings(pattern, info, &mut Vec::new(), &mut |_, _, fields| observe(p, fields));
                        }
                    },
                    _ => {}
                }
                VisitorControlFlow::Recurse
            });
            let owned: Vec<_> = candidates.iter().filter(|c| used.iter().any(|u| {
                c.local == u.local && (c.fields.starts_with(&u.fields) || u.fields.starts_with(&c.fields))
            })).cloned().collect();
            if !owned.is_empty() { moves.insert(closure.span.id, owned); }
        }
        VisitorControlFlow::Recurse
    });
    info.closure_moves = moves;
}

/// The child is checked when Verus evaluates the closure expression. Preserve
/// that value and apply the transfer in the parent before the next operand.
fn after_closure_capture(e: &Expr, namespace: &str, effects: Vec<Stmt>) -> Expr {
    if effects.is_empty() { return e.clone(); }
    let s = &e.span;
    let id = VarIdent(Arc::new(format!("{namespace}{}", s.id)), VarIdentDisambiguate::AirLocal);
    let mut stmts = vec![physical::bind(s, id.clone(), e.clone(), Mode::Exec)];
    stmts.extend(effects);
    mk_block(s, stmts, Some(SpannedTyped::new(s, &e.typ, ExprX::Var(id))))
}

/// A declaration may move several resource-bearing places without a ReadPlace node.
/// Use the resolved constructor field names, including tuple positions.
fn ownership_bindings(
    pattern: &Pattern,
    info: &ResolutionInfo,
    fields: &mut Vec<Ident>,
    visit: &mut impl FnMut(&Span, &PatternBinding, &[Ident]),
) {
    match &pattern.x {
        PatternX::Var(b) if info.var_modes.get(&b.name).is_some_and(|m| *m != Mode::Spec) => {
            visit(&pattern.span, b, fields);
        }
        PatternX::Constructor(_, _, parts) => {
            for part in parts.iter() {
                fields.push(part.name.clone());
                ownership_bindings(&part.a, info, fields, visit);
                fields.pop();
            }
        }
        _ => {}
    }
}

impl ResourcePlaces<'_> {
    fn declare(&mut self, span: &Span, local: &VarIdent, typ: &Typ, mode: Mode, init: bool) -> Vec<Stmt> {
        let mut leaves = Vec::new();
        owned_fields(self.types, typ, mode == Mode::Proof, &mut Vec::new(), &mut HashSet::new(), &mut leaves);
        if leaves.is_empty() { return Vec::new(); }
        let mut decls = Vec::new();
        let mut flags = Vec::new();
        for fields in leaves {
            let mut label = local.0.to_string();
            for field in &fields {
                label.push('.');
                label.push_str(field);
            }
            let leaf = VarIdent(Arc::new(label), local.1.clone());
            decls.push(flag_decl(span, &leaf, init));
            flags.push((fields, leaf));
        }
        self.fields.insert(local.clone(), flags);
        decls
    }

    fn covered(&self, place: &Place) -> Vec<&VarIdent> {
        self.covered_field(place, &[])
    }

    fn covered_field(&self, place: &Place, fields: &[Ident]) -> Vec<&VarIdent> {
        let mut path = Vec::new();
        let Some(root) = projected_local(place, &mut path) else { return vec![] };
        path.extend_from_slice(fields);
        self.covered_path(root, &path)
    }

    fn covered_path(&self, root: &VarIdent, path: &[Ident]) -> Vec<&VarIdent> {
        self.fields
            .get(root)
            .into_iter()
            .flatten()
            .filter(|(leaf, _)| leaf.starts_with(path))
            .map(|(_, flag)| flag)
            .collect()
    }
}

/// Keep only facts that still hold after an expression whose control flow we
/// do not model. Hidden initialization bits can only be cleared by our stores.
fn forget_cleared(expr: &Expr, known: &mut BTreeSet<VarIdent>) {
    crate::ast_visitor::expr_visitor_walk(expr, &mut |e| {
        if let ExprX::Assign { place, rhs, .. } = &e.x
            && let PlaceX::Local(v) = &place.x
            && !matches!(&rhs.x, ExprX::Const(Constant::Bool(true)))
        {
            known.remove(v);
        }
        crate::ast_visitor::VisitorControlFlow::Recurse
    });
}

struct LoopJumps {
    label: usize,
    breaks: Vec<BTreeSet<VarIdent>>,
    continues: Vec<BTreeSet<VarIdent>>,
}

/// Account for moves on the paths that can reach a loop backedge or exit.
/// A move followed by a function return cannot affect a later iteration.
/// Treat a labeled jump conservatively as a possible exit of this loop.
fn retain_on_continuation(
    expr: &Expr,
    known: &mut BTreeSet<VarIdent>,
    jumps: &mut LoopJumps,
) -> bool {
    match &expr.x {
        ExprX::Return(value) => {
            if let Some(value) = value {
                retain_on_continuation(value, known, jumps);
            }
            false
        }
        ExprX::BreakOrContinue { label, value, is_break } => {
            if let Some(value) = value {
                forget_cleared(value, known);
            }
            if *is_break || label.id != jumps.label {
                jumps.breaks.push(known.clone());
            } else {
                jumps.continues.push(known.clone());
            }
            false
        }
        ExprX::Ghost { expr, .. } | ExprX::NeverToAny(expr) => {
            retain_on_continuation(expr, known, jumps)
        }
        ExprX::EvalAndResolve(value, resolution) => {
            retain_on_continuation(value, known, jumps)
                && retain_on_continuation(resolution, known, jumps)
        }
        ExprX::ReadPlace(place, _) if let PlaceX::Temporary(inner) = &place.x => {
            retain_on_continuation(inner, known, jumps)
        }
        ExprX::Block(stmts, tail) => {
            for stmt in stmts.iter() {
                match &stmt.x {
                    StmtX::Expr(e) if !retain_on_continuation(e, known, jumps) => return false,
                    StmtX::Decl { init, els, .. } => {
                        if let Some(p) = init
                            && !retain_on_continuation(
                                &crate::ast_util::place_to_spec_expr(p),
                                known,
                                jumps,
                            )
                        {
                            return false;
                        }
                        if let Some(e) = els {
                            retain_on_continuation(e, &mut known.clone(), jumps);
                        }
                    }
                    _ => {}
                }
            }
            tail.as_ref().is_none_or(|e| retain_on_continuation(e, known, jumps))
        }
        ExprX::If(condition, yes, no) => {
            if !retain_on_continuation(condition, known, jumps) {
                return false;
            }
            let mut on_yes = known.clone();
            let yes_continues = retain_on_continuation(yes, &mut on_yes, jumps);
            let no_continues = no.as_ref().is_none_or(|e| retain_on_continuation(e, known, jumps));
            match (yes_continues, no_continues) {
                (true, true) => known.retain(|v| on_yes.contains(v)),
                (true, false) => *known = on_yes,
                (false, true) => {}
                (false, false) => return false,
            }
            true
        }
        _ => {
            forget_cleared(expr, known);
            // A jump inside an unanalysed expression could reach an outer
            // label. Use the conservative post-state for that edge as well.
            let jumped = crate::ast_visitor::expr_visitor_dfs(
                expr,
                &mut VisitorScopeMap::new(),
                &mut |_, e| {
                    if matches!(&e.x, ExprX::BreakOrContinue { .. }) {
                        crate::ast_visitor::VisitorControlFlow::Stop(())
                    } else {
                        crate::ast_visitor::VisitorControlFlow::Recurse
                    }
                },
            );
            if matches!(jumped, crate::ast_visitor::VisitorControlFlow::Stop(())) {
                jumps.continues.push(known.clone());
                jumps.breaks.push(known.clone());
            }
            true
        }
    }
}

/// Loop isolation starts a fresh proof. A bit set before entry and never
/// cleared in the loop is inductive. Emit an ordinary checked invariant so
/// its initialization, preservation, and use all go through the verifier.
fn add_initialization_invariants(
    expr: &mut Expr,
    flags: &HashSet<VarIdent>,
    known: &mut BTreeSet<VarIdent>,
) {
    if let ExprX::Loop { body, cond, label, .. } = &expr.x {
        if let Some(condition) = cond {
            forget_cleared(condition, known);
        }
        let mut backedge = known.clone();
        let mut jumps = LoopJumps { label: label.id, breaks: vec![], continues: vec![] };
        if retain_on_continuation(body, &mut backedge, &mut jumps) {
            jumps.continues.push(backedge);
        }
        for state in &jumps.continues {
            known.retain(|v| state.contains(v));
        }
        let mut used = BTreeSet::new();
        crate::ast_visitor::expr_visitor_walk(expr, &mut |e| {
            if let ExprX::Var(v) = &e.x
                && known.contains(v)
            {
                used.insert(v.clone());
            }
            crate::ast_visitor::VisitorControlFlow::Recurse
        });
        let at_header = known.clone();
        for state in jumps.breaks {
            known.retain(|v| state.contains(v));
        }
        let loop_node = Arc::make_mut(expr);
        if let ExprX::Loop {
            body,
            invs,
            loop_isolation,
            is_for_loop,
            allow_complex_invariants,
            ..
        } = &mut loop_node.x
        {
            for v in used {
                let kind = if known.contains(&v) {
                    LoopInvariantKind::InvariantAndEnsures
                } else if *loop_isolation || *allow_complex_invariants {
                    LoopInvariantKind::InvariantExceptBreak
                } else if !*is_for_loop {
                    *allow_complex_invariants = true;
                    LoopInvariantKind::InvariantExceptBreak
                } else {
                    continue;
                };
                Arc::make_mut(invs).push(LoopInvariant {
                    kind,
                    inv: SpannedTyped::new(&loop_node.span, &bool_typ(), ExprX::Var(v)),
                });
            }
            add_initialization_invariants(body, flags, &mut at_header.clone());
        }
        return;
    }
    match &mut Arc::make_mut(expr).x {
        ExprX::Block(stmts, tail) => {
            let mut declared_here = Vec::new();
            for stmt in Arc::make_mut(stmts) {
                match &stmt.x {
                    StmtX::Expr(e) => {
                        let mut e = e.clone();
                        add_initialization_invariants(&mut e, flags, known);
                        *stmt = Spanned::new(stmt.span.clone(), StmtX::Expr(e));
                    }
                    StmtX::Decl { pattern, init, .. } => {
                        if let Some(place) = init {
                            // Other projections can contain arbitrary expression effects.
                            let as_read = crate::ast_util::place_to_spec_expr(place);
                            forget_cleared(&as_read, known);
                        }
                        if let PatternX::Var(b) = &pattern.x
                            && flags.contains(&b.name)
                        {
                            declared_here.push(b.name.clone());
                            if let Some(p) = init
                                && let PlaceX::Temporary(e) = &p.x
                                && matches!(&e.x, ExprX::Const(Constant::Bool(true)))
                            {
                                known.insert(b.name.clone());
                            }
                        }
                    }
                }
            }
            if let Some(e) = tail {
                add_initialization_invariants(e, flags, known);
            }
            for v in declared_here {
                known.remove(&v);
            }
        }
        ExprX::Ghost { expr, .. } => add_initialization_invariants(expr, flags, known),
        ExprX::EvalAndResolve(value, resolution) => {
            // Resolution inference can wrap an entire loop at the last use of
            // an unrelated variable. Its proof runs after the evaluated value.
            add_initialization_invariants(value, flags, known);
            add_initialization_invariants(resolution, flags, known);
        }
        ExprX::If(cond, yes, no) => {
            forget_cleared(cond, known);
            let mut on_yes = known.clone();
            add_initialization_invariants(yes, flags, &mut on_yes);
            if let Some(no) = no {
                add_initialization_invariants(no, flags, known);
            }
            known.retain(|v| on_yes.contains(v));
        }
        ExprX::Assign { place, rhs, .. } if matches!(&place.x, PlaceX::Local(v) if flags.contains(v)) =>
        {
            let PlaceX::Local(v) = &place.x else { unreachable!() };
            if matches!(&rhs.x, ExprX::Const(Constant::Bool(true))) {
                known.insert(v.clone());
            } else {
                known.remove(v);
            }
        }
        _ => forget_cleared(expr, known),
    }
}

fn instrument_body(
    f: &Function,
    info: &ResolutionInfo,
    body: &Expr,
    types: &HashMap<Dt, Datatype>,
) -> Result<Expr, VirErr> {
    let mut locals = ResourcePlaces { types, fields: HashMap::new() };
    let mut params = Vec::new();
    for p in f.x.params.iter() {
        let mode = p.x.unwrapped_info.as_ref().map_or(p.x.mode, |(mode, _)| *mode);
        if mode != Mode::Spec {
            params.extend(locals.declare(&p.span, &p.x.name, &p.x.typ, mode, true));
        }
    }
    let body = map_expr_visitor_env(
        body,
        &mut VisitorScopeMap::new(),
        &mut locals,
        &|locals, _, expr| {
            let span = &expr.span;
            let (place, consume) = match &expr.x {
                ExprX::NonSpecClosure { .. } => {
                    let mut closure = expr.clone();
                    if let ExprX::NonSpecClosure { body, .. } = &mut Arc::make_mut(&mut closure).x {
                        // The worker has a separate proof. Its own initialized
                        // locals can supply checked invariants for its loops.
                        let flags = locals.fields.values().flatten().map(|(_, v)| flag_name(v)).collect();
                        add_initialization_invariants(body, &flags, &mut BTreeSet::new());
                    }
                    let Some(captures) = info.closure_moves.get(&span.id) else { return Ok(closure) };
                    let mut checks = Vec::new();
                    let mut moves = Vec::new();
                    for capture in captures {
                        for flag in locals.covered_path(&capture.local, &capture.fields) {
                            checks.push(check_available(span, flag));
                            moves.push(flag_write(span, flag, false));
                        }
                    }
                    if !moves.is_empty() {
                        let moved = after_closure_capture(&closure, "loan_closure_move%", moves);
                        return Ok(mk_block(span, checks, Some(moved)));
                    }
                    return Ok(closure);
                }
                ExprX::ReadPlace(place, rk) => match info.read_kind_finals.get(&rk.id) {
                    Some(ReadKind::Copy | ReadKind::ImmutBor) => (place, false),
                    Some(ReadKind::Move(_)) => (place, true),
                    _ => return Ok(expr.clone()),
                },
                ExprX::BorrowMut(place)
                | ExprX::BorrowMutTracked(place)
                | ExprX::TwoPhaseBorrowMut(place) => (place, false),
                ExprX::Assign { place, op: None, .. } => {
                    let flags = locals.covered(place);
                    if !flags.is_empty() {
                        let mut stmts = vec![Spanned::new(span.clone(), StmtX::Expr(expr.clone()))];
                        stmts.extend(flags.into_iter().map(|flag| flag_write(span, flag, true)));
                        return Ok(mk_block(span, stmts, None));
                    }
                    return Ok(expr.clone());
                }
                _ => return Ok(expr.clone()),
            };
            let flags = locals.covered(place);
            if flags.is_empty() {
                return Ok(expr.clone());
            }
            let mut checks: Vec<_> = flags.iter().map(|flag| check_available(span, flag)).collect();
            if matches!(&expr.x, ExprX::TwoPhaseBorrowMut(_)) {
                // The call lowering collects two-phase arguments before activation. Keep
                // this node directly under the call and check its place at reservation.
                let checked_place = SpannedTyped::new(
                    &place.span,
                    &place.typ,
                    PlaceX::WithExpr(mk_block(span, checks, None), place.clone()),
                );
                return Ok(SpannedTyped::new(
                    span,
                    &expr.typ,
                    ExprX::TwoPhaseBorrowMut(checked_place),
                ));
            }
            if consume {
                checks.extend(flags.into_iter().map(|flag| flag_write(span, flag, false)));
            }
            Ok(mk_block(span, checks, Some(expr.clone())))
        },
        &|locals, _, stmt| {
            let StmtX::Decl { pattern, init, els: None, .. } = &stmt.x else {
                return Ok(vec![stmt.clone()]);
            };
            let mut before = Vec::new();
            let mut after = vec![stmt.clone()];
            ownership_bindings(pattern, info, &mut Vec::new(), &mut |s, b, fields| {
                if let Some(p) = init {
                    // A temporary evaluates its own reads. A plain initializer
                    // place transfers the bound fields as part of the pattern.
                    for flag in locals.covered_field(p, fields) {
                        before.push(check_available(s, flag));
                        if b.by_ref == ByRef::No && !b.copy {
                            before.push(flag_write(s, flag, false));
                        }
                    }
                }
                after.extend(locals.declare(s, &b.name, &b.typ, info.var_modes[&b.name], init.is_some()));
            });
            before.extend(after);
            Ok(before)
        },
        &|_, t| Ok(t.clone()),
        &|_, _, p| Ok(p.clone()),
        &|_, _, p| Ok(p.clone()),
    )?;
    let flags: HashSet<_> = locals.fields.values().flatten().map(|(_, v)| flag_name(v)).collect();
    let mut body =
        if params.is_empty() { body } else { mk_block(&body.span, params, Some(body.clone())) };
    if !flags.is_empty() {
        add_initialization_invariants(&mut body, &flags, &mut BTreeSet::new());
    }
    Ok(body)
}

/// Requirement 6 at every conversion whose pointer value reaches code that
/// sees only the pointer type (`fn_pointer::Checked::escaping`): when the
/// pointer type has a callback interface, the body asserts the refinement of
/// the target's proved effect to that interface, or the conversion is
/// rejected. The premises of the general vstd theorem are closed formulas
/// and hold or fail independently of the body's own coverage.
fn refine_escaping(
    f: &Function,
    status: &PhysicalCoverage,
    body: &Expr,
    checked: Option<&fn_pointer::Checked>,
    model: &physical::Model,
) -> Result<Expr, VirErr> {
    let mut stmts = Vec::new();
    let mut require_refinement = |span: &Span, expr: Expr, message: String| {
        let check = ExprX::AssertAssume { is_assume: false, expr, msg: Some(error(span, message)) };
        stmts.push(Spanned::new(span.clone(), StmtX::Expr(SpannedTyped::new(span, &unit_typ(), check))));
    };
    if let Some(proof) = callable::return_refinement(f, status, model)? {
        require_refinement(&f.span, proof, "loan check: the provider must refine the declared shared return contract".into());
    }
    for (_, target, span, typ) in checked.into_iter().flat_map(|c| &c.escaping) {
        let Some(width) = model.handle_interface(typ) else { continue };
        let name = crate::ast_util::fun_as_friendly_rust_name(target);
        let Some(effect) = model.effects.get(target) else {
            return Err(error(span, format!(
                "loan check: `{name}` is converted to a function pointer whose type has a callback interface, and the pointer reaches code that sees only that type; `{name}` has no proved loan effect, so the conversion cannot prove refinement")));
        };
        let Some(obligation) = model.interface_refinement(span, effect, width) else {
            return Err(error(span, format!(
                "loan check: the proved loan effect of `{name}` is not admitted by the callback interface of this pointer type")));
        };
        require_refinement(span, obligation, format!(
            "loan check: the conversion of `{name}` must refine the callback interface of the pointer type"));
    }
    if stmts.is_empty() {
        return Ok(body.clone());
    }
    Ok(SpannedTyped::new(&body.span, &body.typ, ExprX::Block(Arc::new(stmts), Some(body.clone()))))
}

/// A rejected lowering can return the original body. Do not let a direct
/// call lose its explicit requirement in a partially supported caller.
fn check_entry_calls(source: &Expr, lowered: &Expr, model: &physical::Model) -> Result<(), VirErr> {
    use crate::ast_visitor::{VisitorControlFlow, expr_visitor_walk};
    let mut calls = Vec::new();
    expr_visitor_walk(source, &mut |e| {
        if let ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, name, ..), .. } = &e.x
            && model.readable_inputs.contains_key(name) {
            calls.push((e.span.clone(), name.clone()));
        }
        VisitorControlFlow::Recurse
    });
    if calls.is_empty() { return Ok(()); }
    let mut checks = HashMap::<_, usize>::new();
    expr_visitor_walk(lowered, &mut |e| {
        if let ExprX::AssertAssume { is_assume: false, msg: Some(m), .. } = &e.x
            && m.note == physical::READ_ENTRY {
            *checks.entry(e.span.id).or_default() += 1;
        }
        VisitorControlFlow::Recurse
    });
    for (span, name) in calls {
        let count = checks.entry(span.id).or_default();
        if *count == 0 {
            let callee = crate::ast_util::fun_as_friendly_rust_name(&name);
            return Err(error(&span, format!(
                "loan check: cannot establish readable for `{callee}` without a verified effect and instrumented call")));
        }
        *count -= 1;
    }
    Ok(())
}

pub fn instrument(
    krate: &Krate,
    infos: &HashMap<Fun, Arc<ResolutionInfo>>,
    layouts: HashMap<Dt, Arc<LoanLayout>>,
    checking_local_callees: bool,
    pointer_control: bool,
) -> Result<(Krate, Vec<(Fun, PhysicalCoverage, Vec<LoanSite>)>), VirErr> {
    let types = krate.datatypes.iter().map(|d| (d.x.name.clone(), d.clone())).collect();
    let signatures = krate
        .functions
        .iter()
        .filter_map(|f| {
            Some((f.x.name.clone(), f.x.attrs.loan_signature.as_ref()?.retained.as_ref()?.clone()))
        })
        .collect();
    let transfers = krate.functions.iter().filter_map(|f| {
        Some((f.x.name.clone(), f.x.attrs.loan_signature.as_ref()?.container_transfer?))
    }).collect();
    let shared_operands = krate.functions.iter().filter(|f| f.x.mode != Mode::Spec)
        .map(|f| (f.x.name.clone(), f.x.params.iter().enumerate().filter_map(|(i, p)| {
            let mut ty = &p.x.typ;
            while let TypX::Decorate(TypDecoration::Tracked, _, inner) = &**ty { ty = inner; }
            (p.x.mode != Mode::Spec && matches!(&**ty, TypX::Decorate(TypDecoration::Ref, ..))).then_some(i)
        }).collect())).collect();
    let mut value_crate = krate.clone();
    let mut posts = HashMap::new();
    for f in &mut Arc::make_mut(&mut value_crate).functions {
        let clauses = take_spatial_ensures(&mut Arc::make_mut(f).x);
        if !clauses.is_empty() {
            posts.insert(f.x.name.clone(), public_spans::Contract::new(f, &clauses)?);
        }
    }
    let mut model = physical::Model::new(&value_crate, layouts);
    for f in &value_crate.functions { callable::validate(f, &model)?; }
    model.control = pointer_control;
    model.spatial_posts = posts;
    // Rule FP, checker B: the provenance edges of calls through recorded
    // pointers, and the use sites that the physical layer must instrument.
    let mut pointer_checks: HashMap<Fun, fn_pointer::Checked> = HashMap::new();
    {
        let contracts: HashMap<Fun, Arc<LoanSignature>> = value_crate.functions.iter()
            .filter_map(|f| Some((f.x.name.clone(), f.x.attrs.loan_signature.clone()?)))
            .collect();
        let obligations = contracts.values().any(|s| {
            s.freed_lender.is_some() || s.retained.as_ref().is_some_and(|d| d.through_pointer.is_some())
        });
        let pointer_cx = fn_pointer::Context {
            contracts, obligations,
            types: &types, signatures: &signatures, transfers: &transfers,
            shared_operands: &shared_operands, model: &model,
        };
        for f in value_crate.functions.iter() {
            if f.x.mode != Mode::Spec && let (Some(info), Some(body)) = (infos.get(&f.x.name), f.x.body.as_ref()) {
                pointer_checks.insert(f.x.name.clone(), fn_pointer::check(&pointer_cx, f, body, info)?);
            }
        }
    }
    let mut lowering = fn_pointer::Lowering::new();
    for f in &mut Arc::make_mut(&mut value_crate).functions {
        if let Some(checked) = pointer_checks.get(&f.x.name)
            && (!checked.lowered.is_empty() || !checked.plain.is_empty() || !checked.opaque.is_empty())
            && let Some(body) = &f.x.body
        {
            let body = lowering.lower(body, checked, &model)?;
            Arc::make_mut(f).x.body = Some(body);
        }
    }
    for (fun, targets) in &lowering.aliases {
        model.effect_aliases.insert(fun.clone(), targets.clone());
    }
    for (fun, width) in &lowering.interfaces {
        model.interface_calls.insert(fun.clone(), *width);
    }
    let krate = &value_crate;
    let mut leaves = HashMap::new();
    // Discover preserving static callees bottom-up. An unresolved call can be
    // retried when another local body establishes its identity relation.
    let mut pending: Vec<_> = krate.functions.iter().filter_map(|f| {
        let info = infos.get(&f.x.name)?;
        let body = f.x.body.as_ref()?;
        physical::value_candidate(f, body, info).then_some((f, body, info))
    }).collect();
    while !pending.is_empty() {
        let before = pending.len();
        pending.retain(|(f, body, info)| {
            let result = physical::instrument(f, body, info, &model);
            if checking_local_callees {
                match &result {
                    Ok((_, PhysicalCoverage::ScalarIdentity)) => {
                        model.value_identities.insert(f.x.name.clone());
                    }
                    Ok((_, PhysicalCoverage::ValueCalleePreservesMonitor)) => {
                        model.preserving.insert(f.x.name.clone());
                    }
                    Err(PhysicalCoverage::MissingCallContract { .. }) => return true,
                    _ => {}
                }
            }
            leaves.insert(f.x.name.clone(), result);
            false
        });
        if pending.len() == before {
            break;
        }
    }
    // Definition order may place a wrapper before its leaf. Retry only bodies
    // that explicitly needed a still-missing effect and only after a new effect
    // was discovered. A cycle cannot certify itself.
    let mut candidates: Vec<_> = krate.functions.iter().filter(|f| {
        model.scalar_parameter(f).is_some() || physical::shared_group_signature(f).is_some() || physical::has_projection_signature(f)
    }).collect();
    loop {
        let mut retry=Vec::new();
        let mut progress=false;
        for f in candidates {
            let (Some(info),Some(body))=(infos.get(&f.x.name),f.x.body.as_ref()) else {continue};
            physical::check_transfer_model(&model, f)?;
            let result=physical::instrument(f,body,info,&model);
            if checking_local_callees {
                match &result {
                    Ok((_,status)) => {
                        if let PhysicalCoverage::PointerFlowInstrumented { flow } = status {
                            progress |= model.pointer_flows.insert(f.x.name.clone(), flow.clone()).is_none();
                        } else if let Some(effect)=status.scalar_effect() {
                            progress |= model.effects.insert(f.x.name.clone(),effect).is_none();
                        }
                    }
                    Err(PhysicalCoverage::MissingCallContract {..}) => retry.push(f),
                    _=>{}
                }
            }
            leaves.insert(f.x.name.clone(),result);
        }
        if !progress || retry.is_empty() {break}
        candidates=retry;
    }
    let mut out = krate.clone();
    let mut coverage = Vec::new();
    for f in &mut Arc::make_mut(&mut out).functions {
        if f.x.mode == Mode::Spec {
            continue;
        }
        if let (Some(info), Some(body)) = (infos.get(&f.x.name), f.x.body.as_ref()) {
            let physical = leaves
                .remove(&f.x.name)
                .unwrap_or_else(|| physical::instrument(f, body, info, &model));
            let (body, status) = match physical {
                Ok(result) => result,
                Err(pending) => (body.clone(), pending),
            };
            if let Some(index) = model.readable_inputs.get(&f.x.name)
                && !status.scalar_effect().is_some_and(|effect| effect.parameter == *index
                    && matches!(effect.access, ScalarLoanAccess::Shared
                        | ScalarLoanAccess::ScalarFrame { mutable: false, .. })) {
                return Err(error(&f.span, "cannot check readable without a verified shared scalar entry"));
            }
            if !model.readable_inputs.is_empty() {
                check_entry_calls(f.x.body.as_ref().unwrap(), &body, &model)?;
            }
            if model.spatial_posts.contains_key(&f.x.name)
                && !status.scalar_effect().is_some_and(|e| e.access.returns_reference()) {
                return Err(error(&f.span, "cannot check the public loan postcondition without the return tag on every path"));
            }
            if let Some(checked) = pointer_checks.get(&f.x.name) {
                for (call, target, origin, coercion) in &checked.tracked {
                    if !model.effects.get(target).is_some_and(|e| e.parameter == *origin
                        && matches!(e.access, ScalarLoanAccess::SharedProjection { .. })) {
                        return Err(error(call, format!(
                            "loan check: tracked ownership alone cannot justify a pending call. Verify that `{}` returns the loan from argument {} without retaining another copy",
                            crate::ast_util::fun_as_friendly_rust_name(target), origin))
                            .secondary_label(coercion, "this conversion carries a lifetime obligation"));
                    }
                }
                for (call, _, coercion) in &checked.physical {
                    if let Some((target, origin)) = checked.lowered.get(&call.id)
                        .map(|t| (t, checked.edges[&call.id].parameter))
                        .or_else(|| checked.inherited.get(&call.id).map(|(t, i)| (t, *i))) {
                        if !model.effects.get(target).is_some_and(|e| {
                            e.parameter == origin && e.access.returns_reference()
                                // A static or a pointer loaded from a slot does not
                                // establish ancestry from the parameter itself.
                                && !matches!(e.access, ScalarLoanAccess::SharedReturnStatic(_)
                                    | ScalarLoanAccess::SharedReturnStored(_))
                                && (!checked.bounded.contains(&call.id)
                                    || matches!(e.access, ScalarLoanAccess::SharedProjection { .. }))
                        }) {
                            return Err(error(call, format!(
                                "loan check: cannot prove this call with a pending lifetime obligation. Provider `{}` must establish the monitor effect and return tag for argument {}",
                                crate::ast_util::fun_as_friendly_rust_name(target), origin))
                                .secondary_label(coercion, "this coercion requires a checked provider contract"));
                        }
                    }
                }
            }
            if let Some(checked) = pointer_checks.get(&f.x.name)
                && let Some((call, what, coercion)) = checked.physical.first()
                && !status.instruments()
            {
                return Err(error(call, format!(
                    "loan check: the result of {what} derives from its argument through a bound dropped by a function-pointer coercion (rust#25860); its lender is not a tracked resource, and the physical layer does not instrument this function ({})", status.reason()))
                    .secondary_label(coercion, "the coercion drops the bound here"));
            }
            let body = lowering.restore(&body)?;
            let body = refine_escaping(f, &status, &body, pointer_checks.get(&f.x.name), &model)?;
            let mut sites = pointer_checks.get(&f.x.name).map(|c| c.sites.clone()).unwrap_or_default();
            callable::check_body(f, &body, &status, &model, &mut sites)?;
            if !sites.is_empty() {
                let mut lowered = HashMap::new();
                crate::ast_visitor::expr_visitor_walk(&body, &mut |e| {
                    if let ExprX::AssertAssume { is_assume: false, msg: Some(m), .. } = &e.x
                        && m.note.starts_with("loan check:") {
                        for site in sites.iter_mut().filter(|s| s.id == e.span.id) {
                            site.obligations.push(m.note.clone());
                        }
                    }
                    if let ExprX::Call { target: CallTarget::Fun(_, name, ..), .. } = &e.x
                        && (**name == *crate::def::nonstatic_call_fun(false)
                            || pointer_checks[&f.x.name].inherited.get(&e.span.id).is_some_and(|(t, _)| name == t)) {
                        *lowered.entry(e.span.id).or_insert(0usize) += 1;
                    }
                    crate::ast_visitor::VisitorControlFlow::Recurse
                });
                for site in &mut sites {
                    if matches!(site.kind, "call" | "direct_call") {
                        let emitted = lowered.get(&site.id) == Some(&1) && !site.obligations.is_empty();
                        if let Some((call, _, coercion)) = pointer_checks[&f.x.name].physical.iter().find(|(s, ..)| s.id == site.id)
                            && !emitted {
                            return Err(error(call, "loan check: the pending call is missing its physical proof")
                                .secondary_label(coercion, "this conversion requires a proof at each invocation"));
                        }
                        if !emitted && site.residuals.is_empty() { site.rule = "unsupported_call"; }
                    }
                }
            }
            coverage.push((f.x.name.clone(), status, sites));
            surface::reject_residual(&body)?;
            let no_calls = HashMap::new();
            let calls = pointer_checks.get(&f.x.name).map_or(&no_calls, |c| &c.edges);
            let body = retained::instrument(f, &body, info, &signatures, &types, &transfers, &shared_operands, &model, calls)?;
            let body = instrument_body(f, info, &body, &types)?;
            let body = physical::reference_value::pack_locals(&body)?;
            Arc::make_mut(f).x.body = Some(body);
        } else if let Some(body) = &f.x.body {
            surface::reject_residual(body)?;
        }
    }
    Ok((out, coverage))
}
