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
use vir::ast::{LoanLifetime, LoanSignature, LoanType};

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
        ty::RawPtr(t, _) => LoanType::RawPointer(Arc::new(shape(tcx, *t))),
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

/// A region of the pointer type, as named by the coercion's annotation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PtrRegion<'tcx> {
    /// A region of the pointer's own `for<..>` binder, instantiated at each call.
    Bound(u32),
    Static,
    /// A region of the enclosing item.
    Free(ty::Region<'tcx>),
    /// Erased: the coercion has no annotation that names it.
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Slot {
    Input(usize),
    Output,
}

/// Rule FP, step 1: a dropped implied bound of the target, mapped onto the pointer type.
pub(crate) struct MappedConditions {
    /// Rendered per-call conditions, e.g. "for<'x> 'x: 'long".
    pub conditions: Vec<String>,
    /// For each per-call condition `'u: 'l` with `'u` at input `i` and `'l` at the result:
    /// the result derives from argument `i` (checker B).
    pub edges: Vec<usize>,
}

/// Line up the target's signature (identity substitution, late-bound regions liberated)
/// against the pointer signature, and record for each target region where it occurs in
/// the pointer type and whether that occurrence bounds it from above or from below.
/// Inputs are contravariant: a pointer region at a covariant input position is an upper
/// bound of the target region (`'x: 'inp`), at the output a lower bound (`'out: 'long`).
/// Under `&mut` both bounds apply.
pub(crate) fn mapped_conditions<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: DefId,
    args: ty::GenericArgsRef<'tcx>,
    pointer: ty::PolyFnSig<'tcx>,
) -> Result<MappedConditions, String> {
    use std::collections::HashMap;
    let Some(local) = target.as_local() else {
        return Err("the target is not a local function, so its implied bounds are not available".into());
    };
    let binder = tcx.fn_sig(target).instantiate_identity().skip_normalization();
    let sig = tcx.liberate_late_bound_regions(target, binder);
    let names: Vec<String> = pointer.bound_vars().iter().enumerate().map(|(i, v)| match v {
        ty::BoundVariableKind::Region(k) => k.get_name(tcx).map_or(format!("'_{i}"), |n| n.to_string()),
        _ => format!("'_{i}"),
    }).collect();
    let ptr = pointer.skip_binder();
    let classify = |r: ty::Region<'tcx>| match r.kind() {
        ty::ReBound(BoundVarIndexKind::Bound(_), br) => PtrRegion::Bound(br.var.as_u32()),
        ty::ReBound(..) => PtrRegion::Unknown,
        ty::ReStatic => PtrRegion::Static,
        ty::ReErased => PtrRegion::Unknown,
        _ => PtrRegion::Free(r),
    };
    // (target region) -> list of (pointer region, slot, depth, is_upper)
    let mut uppers: HashMap<ty::Region<'tcx>, Vec<(PtrRegion<'tcx>, Slot, usize)>> = HashMap::new();
    let mut lowers: HashMap<ty::Region<'tcx>, Vec<(PtrRegion<'tcx>, Slot, usize)>> = HashMap::new();
    fn walk<'tcx>(
        t: Ty<'tcx>, p: Ty<'tcx>, slot: Slot, depth: usize, invariant: bool,
        classify: &dyn Fn(ty::Region<'tcx>) -> PtrRegion<'tcx>,
        uppers: &mut HashMap<ty::Region<'tcx>, Vec<(PtrRegion<'tcx>, Slot, usize)>>,
        lowers: &mut HashMap<ty::Region<'tcx>, Vec<(PtrRegion<'tcx>, Slot, usize)>>,
    ) -> Result<(), String> {
        match (t.kind(), p.kind()) {
            (ty::Ref(rt, tt, m), ty::Ref(rp, tp, _)) => {
                let entry = (classify(*rp), slot, depth);
                let input = matches!(slot, Slot::Input(_));
                if invariant || input { uppers.entry(*rt).or_default().push(entry); }
                if invariant || !input { lowers.entry(*rt).or_default().push(entry); }
                walk(*tt, *tp, slot, depth + 1, invariant || m.is_mut(), classify, uppers, lowers)
            }
            (ty::Ref(..), _) => Err("the pointer type does not have a reference where the target has one".into()),
            _ if !t.walk().any(|g| matches!(g.kind(), GenericArgKind::Lifetime(_))) => Ok(()),
            _ => Err(format!("a region of the target inside `{t}` is not reachable through references")),
        }
    }
    if sig.inputs().len() != ptr.inputs().len() {
        return Err("the pointer type has a different number of parameters".into());
    }
    for (i, (t, p)) in sig.inputs().iter().zip(ptr.inputs().iter()).enumerate() {
        walk(*t, *p, Slot::Input(i), 0, false, &classify, &mut uppers, &mut lowers)?;
    }
    walk(sig.output(), ptr.output(), Slot::Output, 0, false, &classify, &mut uppers, &mut lowers)?;

    // The target's implied bounds over the same liberated regions.
    let infcx = tcx.infer_ctxt().build(ty::TypingMode::non_body_analysis());
    let wf = tcx.assumed_wf_types(local).iter().map(|&(ty, _)| ty);
    let bounds: Vec<_> = infcx.implied_bounds_tys(local, tcx.param_env(target), wf, true).collect();
    let show = |r: PtrRegion<'tcx>| match r {
        PtrRegion::Bound(v) => names.get(v as usize).cloned().unwrap_or_else(|| format!("'_{v}")),
        PtrRegion::Static => "'static".to_string(),
        PtrRegion::Free(r) => format!("{r}"),
        PtrRegion::Unknown => "'_".to_string(),
    };
    let mut out = MappedConditions { conditions: vec![], edges: vec![] };
    let binder_names = |rs: &[PtrRegion<'tcx>]| {
        let mut b: Vec<String> = rs.iter().filter_map(|r| matches!(r, PtrRegion::Bound(_)).then(|| show(*r))).collect();
        b.sort(); b.dedup();
        if b.is_empty() { String::new() } else { format!("for<{}> ", b.join(", ")) }
    };
    for bound in bounds {
        match bound {
            OutlivesBound::RegionSubRegion(shorter, longer) => {
                if shorter == longer || longer.is_static() { continue; }
                for &(u, us, ud) in uppers.get(&longer).into_iter().flatten() {
                    for &(l, ls, ld) in lowers.get(&shorter).into_iter().flatten() {
                        if u == l || u == PtrRegion::Static { continue; }
                        let text = format!("{}{}: {}", binder_names(&[u, l]), show(u), show(l));
                        if matches!(u, PtrRegion::Unknown) || matches!(l, PtrRegion::Unknown) {
                            return Err(format!("the condition `{text}` mentions a region the coercion does not name; annotate the pointer type on the `let`"));
                        }
                        match (u, us, ud, ls, ld) {
                            (PtrRegion::Bound(_), Slot::Input(i), 0, Slot::Output, 0) => {
                                out.edges.push(i);
                                out.conditions.push(text);
                            }
                            _ => return Err(format!("the condition `{text}` is not a dependency of the result on one argument, which is the only form the loan monitor checks")),
                        }
                    }
                }
            }
            // `T: 'r`: the instantiated `T` must outlive each pointer region that bounds `'r`
            // from below. The pointer type's own well-formedness provides it when the pointer
            // has a reference with that region whose pointee contains the instantiated `T`.
            OutlivesBound::RegionSubParam(shorter, param) => {
                let actual = tcx.erase_and_anonymize_regions(args.type_at(param.index as usize));
                let generic = actual.walk().any(|g| match g.kind() {
                    GenericArgKind::Lifetime(_) => true,
                    GenericArgKind::Type(t) => matches!(t.kind(), ty::Param(_) | ty::Alias(..)),
                    GenericArgKind::Const(_) => false,
                });
                if !generic { continue; }
                for &(l, _, _) in lowers.get(&shorter).into_iter().flatten() {
                    let carried = ptr.inputs_and_output.iter().any(|t| t.walk().any(|g| matches!(g.kind(),
                        GenericArgKind::Type(t) if matches!(t.kind(), ty::Ref(r, inner, _)
                            if classify(*r) == l
                                && tcx.erase_and_anonymize_regions(*inner).walk().any(|h| h == actual.into())))));
                    if !carried {
                        return Err(format!("the condition `{actual}: {}` is not implied by the pointer type", show(l)));
                    }
                }
            }
            OutlivesBound::RegionSubAlias(shorter, alias) => {
                return Err(format!("the bound `{alias:?}: {shorter}` of the target mentions an alias"));
            }
        }
    }
    out.conditions.sort();
    out.conditions.dedup();
    let mut edges = out.edges.clone();
    edges.sort(); edges.dedup();
    out.edges = edges;
    Ok(out)
}
