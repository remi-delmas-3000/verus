//! Keep region identities while rustc's polymorphic signature is still available.
//! VIR types carry value semantics; this parallel projection uses the same parameter
//! order as the Rust item, including the receiver.
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::traits::query::OutlivesBound;
use rustc_middle::ty::{self, GenericArgKind, Ty, TyCtxt};
use rustc_span::def_id::DefId;
use rustc_trait_selection::traits::outlives_bounds::InferCtxtExt;
use rustc_type_ir::BoundVarIndexKind;
use std::sync::Arc;
use vir::ast::{LoanLifetime, LoanOccurrence, LoanProjection, LoanResidual, LoanSignature, LoanType, LoanVariance};

fn lifetime(r: ty::Region<'_>) -> LoanLifetime {
    match r.kind() {
        ty::ReStatic => LoanLifetime::Static,
        ty::ReEarlyParam(p) => LoanLifetime::Early(p.index),
        ty::ReBound(BoundVarIndexKind::Bound(depth), br) => {
            LoanLifetime::Bound(depth.as_u32(), br.var.as_u32())
        }
        _ => LoanLifetime::Unrepresented,
    }
}

fn shape<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> LoanType {
    match t.kind() {
        ty::Ref(r, referent, m) => {
            LoanType::Reference(lifetime(*r), m.is_mut(), Arc::new(shape(tcx, *referent)))
        }
        ty::RawPtr(t, m) => LoanType::RawPointer { mutable: m.is_mut(), pointee: Arc::new(shape(tcx, *t)) },
        ty::Adt(def, args) if Some(def.did()) == tcx.lang_items().owned_box() =>
            LoanType::OwnedBox(Arc::new(shape(tcx, args.type_at(0)))),
        ty::FnPtr(sig, hdr) => {
            let binder = sig.with(*hdr);
            let sig = binder.skip_binder();
            LoanType::Callable {
                binders: bound_regions(binder.bound_vars()),
                inputs: sig.inputs().iter().map(|t| shape(tcx, *t)).collect(),
                output: Arc::new(shape(tcx, sig.output())),
            }
        }
        ty::Tuple(ts) => LoanType::Tuple(ts.iter().map(|t| shape(tcx, t)).collect()),
        ty::Array(t, _) | ty::Slice(t) => LoanType::Elements(Arc::new(shape(tcx, *t))),
        ty::Adt(def, args) => LoanType::Adt(
            tcx.def_path_str(def.did()),
            args.iter()
                .map(|a| match a.kind() {
                    GenericArgKind::Type(t) => shape(tcx, t),
                    GenericArgKind::Lifetime(r) => LoanType::Lifetime(lifetime(r)),
                    GenericArgKind::Const(_) => LoanType::Leaf,
                })
                .collect(),
        ),
        ty::Param(p) => LoanType::Parameter(p.index),
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Never | ty::Str => {
            LoanType::Leaf
        }
        _ => LoanType::Unrepresented,
    }
}

fn bound_regions(vars: &[ty::BoundVariableKind<'_>]) -> Vec<u32> {
    vars.iter()
        .enumerate()
        .filter_map(|(i, kind)| {
            matches!(kind, ty::BoundVariableKind::Region(_)).then_some(i as u32)
        })
        .collect()
}

/// Validate the external proxy's declared Rust interface before admitting its
/// container resource contract. Type equality includes the reference region.
pub(crate) fn container_transfer_matches<'tcx>(
    tcx: TyCtxt<'tcx>,
    proxy: DefId,
    transfer: vir::ast::LoanContainerTransfer,
) -> bool {
    use vir::ast::LoanContainerTransfer::*;
    fn shared(t: Ty<'_>) -> Option<(ty::Region<'_>, Ty<'_>)> {
        if let ty::Ref(r, inner, m) = t.kind() && !m.is_mut() {
            Some((*r, *inner))
        } else {
            None
        }
    }
    fn element(t: Ty<'_>) -> Option<Ty<'_>> {
        if let ty::Slice(t) = t.kind() { Some(*t) } else { None }
    }
    let sig = tcx.fn_sig(proxy).skip_binder().skip_binder();
    if transfer.is_tracked_map() {
        let [receiver, key, rest @ ..] = sig.inputs() else { return false };
        let ty::Ref(life, map, mutability) = receiver.kind() else { return false };
        let ty::Adt(dt, types) = map.kind() else { return false };
        // These contracts are attached to the vstd axioms for the two map
        // types. The receiver, key, value and return region must agree.
        let id = dt.did();
        if tcx.crate_name(id.krate).as_str() != "vstd"
            || !matches!(tcx.def_path_str(id).as_str(), "imap::IMap" | "vstd::imap::IMap" | "map::Map" | "vstd::map::Map")
            || types.len() != 2 || types.type_at(0) != *key {
            return false;
        }
        let v = types.type_at(1);
        return match transfer {
            TrackedMapBorrow => !mutability.is_mut() && rest.is_empty()
                && shared(sig.output()) == Some((*life, v)),
            TrackedMapRemove => mutability.is_mut() && rest.is_empty() && sig.output() == v,
            TrackedMapInsert => mutability.is_mut() && rest == [v] && sig.output().is_unit(),
            _ => unreachable!(),
        };
    }
    let [input] = sig.inputs() else { return false };
    let output = sig.output();
    let option_payload = |t: Ty<'tcx>| match t.kind() {
        ty::Adt(adt, args) if Some(adt.did()) == tcx.lang_items().option_type() => Some(args.type_at(0)),
        _ => None,
    };
    match transfer {
        VecSlice => {
            let (Some((a, vec)), Some((b, slice))) = (shared(*input), shared(output)) else { return false };
            matches!(vec.kind(), ty::Adt(adt, args) if tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did())
                && a == b && element(slice) == Some(args.type_at(0)))
        }
        SliceElement => {
            let (Some((a, slice)), Some((b, elem))) = (shared(*input), option_payload(output).and_then(shared)) else { return false };
            a == b && element(slice) == Some(elem)
        }
        InitializedPayload => {
            let (Some((a, storage)), Some((b, value))) = (shared(*input), shared(output))
                else { return false };
            a == b && storage == Ty::new_maybe_uninit(tcx, value)
        }
        OptionPayload => option_payload(*input) == Some(output),
        TrackedMapBorrow | TrackedMapInsert | TrackedMapRemove => unreachable!(),
    }
}

pub(crate) fn record(tcx: TyCtxt<'_>, id: DefId) -> LoanSignature {
    let binder = tcx.fn_sig(id).skip_binder();
    let sig = binder.skip_binder();
    let mut out = LoanSignature {
        readable_input: None,
        callable: None,
        pointer_flow: None,
        retained: None,
        container_transfer: None,
        scalar_loan_effect: None,
        monitor_preservation: vir::ast::LoanMonitorPreservation::Unspecified,
        inputs: sig.inputs().iter().map(|t| shape(tcx, *t)).collect(),
        output: shape(tcx, sig.output()),
        bound_regions: bound_regions(binder.bound_vars()),
        declared_outlives: Vec::new(),
        implied_outlives: None,
        freed_lender: None,
        freed_through: None,
    };
    // instantiate_identity includes predicates inherited from the parent trait/impl.
    for c in tcx.clauses_of(id).instantiate_identity(tcx).clauses {
        let clause = c.skip_normalization().kind();
        let (longer, shorter) = match clause.skip_binder() {
            ty::ClauseKind::RegionOutlives(bound) => {
                (LoanType::Lifetime(lifetime(bound.0)), lifetime(bound.1))
            }
            ty::ClauseKind::TypeOutlives(bound) => (shape(tcx, bound.0), lifetime(bound.1)),
            _ => continue,
        };
        out.declared_outlives.push((bound_regions(clause.bound_vars()), longer, shorter));
    }
    if let Some(local) = id.as_local() {
        // rustc's well-formedness query liberates late-bound regions. Recover the original
        // binder index, including for anonymous regions, before serializing the result.
        let mut slots = std::collections::HashMap::new();
        tcx.instantiate_bound_regions_uncached(binder, |br| {
            let kind = ty::LateParamRegionKind::from_bound(br.var, br.kind);
            let region = ty::Region::new_late_param(tcx, id, kind);
            slots.insert(region, br.var.as_u32());
            region
        });
        let slot = |r| slots.get(&r).map_or_else(|| lifetime(r), |&i| LoanLifetime::Bound(0, i));
        let infcx = tcx.infer_ctxt().build(ty::TypingMode::non_body_analysis());
        let wf = tcx.assumed_wf_types(local).iter().map(|&(ty, _)| ty);
        let bounds = infcx.implied_bounds_tys(local, tcx.param_env(id), wf, true);
        out.implied_outlives = Some(
            bounds
                .map(|bound| match bound {
                    OutlivesBound::RegionSubRegion(shorter, longer) => {
                        (LoanType::Lifetime(slot(longer)), slot(shorter))
                    }
                    OutlivesBound::RegionSubParam(shorter, param) => {
                        (LoanType::Parameter(param.index), slot(shorter))
                    }
                    OutlivesBound::RegionSubAlias(shorter, _) => {
                        (LoanType::Unrepresented, slot(shorter))
                    }
                })
                .collect(),
        );
    }
    out
}

/// Rule FP1: the implied bounds of a function item that its coercion to a
/// function pointer discards. A direct call proves them through the
/// well-formedness of the instantiated parameter types; rustc checks neither at
/// the coercion nor at a call through the pointer that they hold (rust#25860).
///
/// The pointer type's own implied bounds are not compared with the target's:
/// relating the two needs region solving under the pointer's binder. A coercion
/// that keeps a bound through its own parameter types is therefore reported too.
pub(crate) fn dropped_bounds<'tcx>(tcx: TyCtxt<'tcx>, callable: Ty<'tcx>) -> Vec<String> {
    fn generic(t: Ty<'_>) -> bool {
        t.walk().any(|g| match g.kind() {
            GenericArgKind::Lifetime(_) => true,
            GenericArgKind::Type(t) => matches!(t.kind(), ty::Param(_) | ty::Alias(..)),
            GenericArgKind::Const(_) => false,
        })
    }
    // Without a local well-formedness query, report every reference whose
    // pointee carries a region or a type parameter.
    fn by_signature<'tcx>(sig: ty::FnSig<'tcx>) -> Vec<String> {
        let mut out = vec![];
        for t in sig.inputs().iter().chain(std::iter::once(&sig.output())) {
            for g in t.walk() {
                if let GenericArgKind::Type(t) = g.kind()
                    && let ty::Ref(r, pointee, _) = t.kind()
                    && generic(*pointee)
                {
                    out.push(format!("{pointee}: {r}"));
                }
            }
        }
        out
    }
    match callable.kind() {
        ty::FnDef(id, args) => {
            let args = args.skip_binder();
            let Some(local) = id.as_local() else {
                let sig = tcx.fn_sig(*id).instantiate(tcx, args).skip_binder();
                return by_signature(sig);
            };
            let infcx = tcx.infer_ctxt().build(ty::TypingMode::non_body_analysis());
            let wf = tcx.assumed_wf_types(local).iter().map(|&(ty, _)| ty);
            let bounds = infcx.implied_bounds_tys(local, tcx.param_env(*id), wf, true);
            let mut out: Vec<String> = bounds
                .filter_map(|bound| match bound {
                    OutlivesBound::RegionSubRegion(shorter, longer) => {
                        (shorter != longer && !longer.is_static())
                            .then(|| format!("{longer}: {shorter}"))
                    }
                    OutlivesBound::RegionSubParam(shorter, param) => {
                        let actual = args.type_at(param.index as usize);
                        generic(actual).then(|| format!("{param}: {shorter}"))
                    }
                    OutlivesBound::RegionSubAlias(shorter, alias) => {
                        Some(format!("{alias:?}: {shorter}"))
                    }
                })
                .collect();
            out.sort();
            out.dedup();
            out
        }
        ty::Closure(_, args) => by_signature(args.as_closure().sig().skip_binder()),
        _ => vec!["an unrepresented callable".to_string()],
    }
}

/// The strings are for diagnostics. The verifier consumes the typed
/// conditions, which retain the provider binder and both occurrences.
pub(crate) struct MappedConditions {
    pub conditions: Vec<String>,
    pub residuals: Vec<LoanResidual>,
    pub type_arguments: Vec<LoanType>,
}

struct Mapping<'tcx> {
    occurrences: Vec<(LoanLifetime, LoanOccurrence)>,
    captures: Vec<ty::Region<'tcx>>,
    // Display only. The occurrence and exported residual retain the binder index.
    early_names: std::collections::BTreeMap<u32, String>,
}

fn flip(v: LoanVariance) -> LoanVariance {
    match v {
        LoanVariance::Covariant => LoanVariance::Contravariant,
        LoanVariance::Contravariant => LoanVariance::Covariant,
        LoanVariance::Invariant => v,
    }
}

impl<'tcx> Mapping<'tcx> {
    fn classify(&mut self, r: ty::Region<'tcx>) -> LoanLifetime {
        match r.kind() {
            ty::ReBound(..) | ty::ReStatic => lifetime(r),
            ty::ReEarlyParam(p) => {
                self.early_names.entry(p.index).or_insert_with(|| p.name.to_string());
                lifetime(r)
            }
            ty::ReErased => LoanLifetime::Unrepresented,
            _ => {
                let i = self.captures.iter().position(|x| *x == r).unwrap_or_else(|| {
                    self.captures.push(r);
                    self.captures.len() - 1
                });
                LoanLifetime::Captured(i as u32)
            }
        }
    }

    fn region(&mut self, provider: &LoanLifetime, r: ty::Region<'tcx>, path: &[LoanProjection],
              variance: LoanVariance, depth: u32) -> Result<(), String> {
        let region = self.classify(r);
        let key = match provider {
            // A variable bound inside a callback belongs to that callback.
            // Preserve alpha-equivalent local binders without adding them
            // to the enclosing call's instantiation environment.
            LoanLifetime::Bound(n, _) if *n < depth => {
                return if *provider == region { Ok(()) } else {
                    Err(format!("nested callback binders differ at {path:?}"))
                };
            }
            LoanLifetime::Bound(n, i) => LoanLifetime::Bound(n - depth, *i),
            other => other.clone(),
        };
        if matches!(&region, LoanLifetime::Bound(n, _) if *n < depth) {
            return Err(format!("the nested callback captures a provider region at {path:?}"));
        }
        self.occurrences.push((key, LoanOccurrence {
            region, path: path.to_vec(), variance, binder_depth: depth,
        }));
        Ok(())
    }

    fn walk(&mut self, t: &LoanType, p: Ty<'tcx>, path: &[LoanProjection],
            v: LoanVariance, depth: u32) -> Result<(), String> {
        use LoanProjection as P;
        use LoanVariance::Invariant;
        let at = |item| {
            let mut result = path.to_vec();
            result.push(item);
            result
        };
        match (t, p.kind()) {
            (LoanType::Reference(life, mutable, inner), ty::Ref(r, to, m)) if *mutable == m.is_mut() => {
                self.region(life, *r, path, v, depth)?;
                self.walk(inner, *to, &at(P::Pointee), if *mutable { Invariant } else { v }, depth)
            }
            (LoanType::RawPointer { mutable, pointee }, ty::RawPtr(to, m)) if *mutable == m.is_mut() =>
                self.walk(pointee, *to, &at(P::Pointee), if *mutable { Invariant } else { v }, depth),
            (LoanType::OwnedBox(inner), ty::Adt(_, args)) =>
                self.walk(inner, args.type_at(0), &at(P::Pointee), v, depth),
            (LoanType::Tuple(fields), ty::Tuple(ts)) if fields.len() == ts.len() => {
                for (i, (f, ty)) in fields.iter().zip(ts.iter()).enumerate() {
                    self.walk(f, ty, &at(P::Field(i)), v, depth)?;
                }
                Ok(())
            }
            (LoanType::Elements(inner), ty::Array(to, _) | ty::Slice(to)) =>
                self.walk(inner, *to, &at(P::Element), v, depth),
            (LoanType::Adt(_, args), ty::Adt(_, actuals)) if args.len() == actuals.len() => {
                for (i, (a, actual)) in args.iter().zip(actuals.iter()).enumerate() {
                    let path = at(P::TypeArgument(i));
                    // Invariance is conservative for abstract ADTs. We may
                    // require extra proofs but never ignore a direction.
                    match (a, actual.kind()) {
                        (LoanType::Lifetime(l), GenericArgKind::Lifetime(r)) => self.region(l, r, &path, Invariant, depth)?,
                        (_, GenericArgKind::Type(ty)) => self.walk(a, ty, &path, Invariant, depth)?,
                        (LoanType::Leaf, GenericArgKind::Const(_)) => {}
                        _ => return Err(format!("generic argument mismatch at {path:?}")),
                    }
                }
                Ok(())
            }
            (LoanType::Callable { binders, inputs, output }, ty::FnPtr(sig, hdr)) => {
                let pointer = sig.with(*hdr);
                let sig = pointer.skip_binder();
                if *binders != bound_regions(pointer.bound_vars()) || inputs.len() != sig.inputs().len() {
                    return Err(format!("nested callback arity or binder mismatch at {path:?}"));
                }
                for (i, (a, b)) in inputs.iter().zip(sig.inputs()).enumerate() {
                    self.walk(a, *b, &at(P::CallbackInput(i)), flip(v), depth + 1)?;
                }
                self.walk(output, sig.output(), &at(P::CallbackOutput), v, depth + 1)
            }
            (LoanType::Parameter(_) | LoanType::Leaf, _) => Ok(()),
            _ => Err(format!("cannot account for the pointer lifetime at {path:?}")),
        }
    }
}

fn outer(o: &LoanOccurrence) -> LoanLifetime {
    match o.region {
        LoanLifetime::Bound(n, i) if n >= o.binder_depth => LoanLifetime::Bound(n - o.binder_depth, i),
        _ => o.region.clone(),
    }
}

/// Compute the constraints of the wrapper for the pointer signature. Both
/// local proofs and consumers of metadata use the same binder coordinates.
pub(crate) fn mapped_conditions<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: DefId,
    args: ty::GenericArgsRef<'tcx>,
    pointer: ty::PolyFnSig<'tcx>,
    imported: Option<&LoanSignature>,
) -> Result<MappedConditions, String> {
    use LoanProjection as P;
    use LoanVariance::{Contravariant, Covariant};
    let local;
    let sig = if target.is_local() {
        local = record(tcx, target);
        &local
    } else {
        let imported = imported.ok_or("the imported target lacks verified loan signature metadata")?;
        // Reject metadata from a provider with different binder positions.
        let expected = record(tcx, target);
        if expected.inputs != imported.inputs || expected.output != imported.output
            || expected.bound_regions != imported.bound_regions
            || expected.declared_outlives != imported.declared_outlives {
            return Err("the imported loan signature differs from the Rust declaration".into());
        }
        imported
    };
    let bounds = sig.implied_outlives.as_ref().ok_or("the target does not export its implied bounds")?;
    let names: Vec<String> = pointer.bound_vars().iter().enumerate().map(|(i, v)| match v {
        ty::BoundVariableKind::Region(k) => k.get_name(tcx).map_or(format!("'_{i}"), |n| n.to_string()),
        _ => format!("'_{i}"),
    }).collect();
    let ptr = pointer.skip_binder();
    if sig.inputs.len() != ptr.inputs().len() {
        return Err("the pointer type has a different number of parameters".into());
    }
    let mut map = Mapping { occurrences: vec![], captures: vec![], early_names: Default::default() };
    for (i, (t, p)) in sig.inputs.iter().zip(ptr.inputs()).enumerate() {
        map.walk(t, *p, &[P::Input(i)], Contravariant, 0)?;
    }
    map.walk(&sig.output, ptr.output(), &[P::Output], Covariant, 0)?;
    let show = |r: &LoanLifetime| match r {
        LoanLifetime::Bound(_, v) => names.get(*v as usize).cloned().unwrap_or_else(|| format!("'_{v}")),
        LoanLifetime::Static => "'static".to_string(),
        LoanLifetime::Captured(i) => format!("{}", map.captures[*i as usize]),
        LoanLifetime::Early(i) => map.early_names.get(i).cloned().unwrap_or_else(|| format!("'early{i}")),
        LoanLifetime::Unrepresented => "'_".to_string(),
    };
    let mut out = MappedConditions {
        conditions: vec![], residuals: vec![], type_arguments: args.types().map(|t| shape(tcx, t)).collect(),
    };
    let lower = |r: &LoanLifetime| map.occurrences.iter().filter_map(|(k, o)|
        (k == r && o.variance != Contravariant).then_some(o)).collect::<Vec<_>>();
    let upper = |r: &LoanLifetime| map.occurrences.iter().filter_map(|(k, o)|
        (k == r && o.variance != Covariant).then_some(o)).collect::<Vec<_>>();
    for (longer, shorter) in bounds.iter().map(|(a,b)| (a,b))
        .chain(sig.declared_outlives.iter().map(|(_,a,b)| (a,b))) {
        match longer {
            LoanType::Lifetime(longer) => {
                if shorter == longer || matches!(longer, LoanLifetime::Static) { continue; }
                for u in upper(longer) {
                    for l in lower(shorter) {
                        let a = outer(u);
                        let b = outer(l);
                        if a == LoanLifetime::Static || (a == b && a != LoanLifetime::Unrepresented) { continue; }
                        let mut binders: Vec<_> = [&a, &b].into_iter()
                            .filter(|r| matches!(r, LoanLifetime::Bound(..))).map(show).collect();
                        binders.sort();
                        binders.dedup();
                        let prefix = if binders.is_empty() { String::new() } else { format!("for<{}> ", binders.join(", ")) };
                        let text = format!("{prefix}{}: {}", show(&a), show(&b));
                        if a == LoanLifetime::Unrepresented || b == LoanLifetime::Unrepresented {
                            return Err(format!("the condition `{text}` mentions a region the coercion does not name; annotate the pointer type on the `let`"));
                        }
                        if !matches!(u.path.as_slice(), [P::Input(_)]) || !matches!(l.path.as_slice(), [P::Output])
                            || !matches!(a, LoanLifetime::Bound(0, _)) {
                            return Err(format!("the condition `{text}` requires an unsupported projection from {:?} to {:?}", u.path, l.path));
                        }
                        let residual = LoanResidual {
                            provider_longer: longer.clone(), provider_shorter: shorter.clone(),
                            longer: u.clone(), shorter: l.clone(),
                        };
                        if !out.residuals.contains(&residual) {
                            out.residuals.push(residual);
                            out.conditions.push(text);
                        }
                    }
                }
            }
            LoanType::Parameter(index) => {
                let actual = args.type_at(*index as usize);
                if !actual.walk().any(|g| match g.kind() {
                    GenericArgKind::Lifetime(_) => true,
                    GenericArgKind::Type(t) => matches!(t.kind(), ty::Param(_) | ty::Alias(..)),
                    GenericArgKind::Const(_) => false,
                }) { continue; }
                for occurrence in lower(shorter) {
                    let life = outer(occurrence);
                    let carried = ptr.inputs_and_output.iter().any(|t| t.walk().any(|g| matches!(g.kind(),
                        GenericArgKind::Type(t) if matches!(t.kind(), ty::Ref(r, inner, _)
                            if (lifetime(*r) == life || matches!(life, LoanLifetime::Captured(i)
                                    if map.captures.get(i as usize) == Some(r)))
                                && life != LoanLifetime::Unrepresented && inner.walk().any(|h|
                                    h == actual.into())))));
                    if !carried {
                        return Err(format!("the condition `{actual}: {}` is not implied by the pointer type", show(&life)));
                    }
                }
            }
            _ => return Err("the target has an unsupported type or alias outlives bound".into()),
        }
    }
    Ok(out)
}
