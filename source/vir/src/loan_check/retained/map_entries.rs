//! A shared lookup borrows storage owned by a tracked map. For a directly
//! owned receiver, an exclusive operation makes continued entry stability an
//! additional contract obligation. Escaping mutable aliases need an effect
//! summary of their own before this local rule can be used.
use super::*;
use crate::messages::AstId;

#[derive(Default)]
pub(super) struct MapEntries {
    pub borrows: HashMap<AstId, Owner>,
    pub writes: HashMap<AstId, Owner>,
}

fn direct_place(p: &Place) -> Option<Owner> {
    fn root(p: &Place, fields: &mut Vec<Ident>) -> Option<VarIdent> {
        match &p.x {
            PlaceX::WithExpr(_, p) | PlaceX::ModeUnwrap(p, ModeWrapperMode::Proof) => root(p, fields),
            PlaceX::Field(field, base) => {
                let local = root(base, fields)?;
                fields.push(field.field.clone());
                Some(local)
            }
            PlaceX::Local(local) => Some(local.clone()),
            _ => None,
        }
    }
    let mut fields = vec![];
    let local = root(p, &mut fields)?;
    Some(Owner { local, fields, entry: true })
}

fn shared_receiver(e: &Expr, info: &ResolutionInfo) -> Option<Owner> {
    direct_place(shared_place(e, info)?)
}

fn mutable_place(e: &Expr) -> Option<&Place> {
    match &e.x {
        ExprX::BorrowMut(p) | ExprX::BorrowMutTracked(p) | ExprX::TwoPhaseBorrowMut(p) => Some(p),
        _ => None,
    }
}

fn overlap(a: &Owner, b: &Owner) -> bool {
    a.local == b.local && (a.fields.starts_with(&b.fields) || b.fields.starts_with(&a.fields))
}

// If an unresolved mutable receiver can contain this map, writes can reach
// it without syntactically naming its owner. Opaque and polymorphic types
// with unknown representation require a separate contract.
fn may_contain_map(t: &Typ, maps: &HashSet<Dt>, types: &HashMap<Dt,Datatype>, seen: &mut HashSet<Dt>) -> bool {
    match &**t {
        TypX::Bool | TypX::Int(_) | TypX::Float(_) | TypX::Real | TypX::SpecFn(..) => false,
        TypX::Decorate(TypDecoration::Ghost, ..) => false,
        TypX::Decorate(_, _, t) | TypX::MutRef(t) => may_contain_map(t, maps, types, seen),
        TypX::Datatype(Dt::Tuple(_), ts, _) | TypX::Primitive(Primitive::Array | Primitive::Slice, ts) =>
            ts.iter().any(|t| may_contain_map(t,maps,types,seen)),
        TypX::Datatype(dt, ts, _) => {
            if maps.contains(dt) { return true; }
            let Some(adt) = types.get(dt) else { return true };
            if !seen.insert(dt.clone()) { return true; }
            let possible = adt.x.variants.iter().flat_map(|v| v.fields.iter())
                .filter(|f| f.a.1 != Mode::Spec)
                .any(|f| may_contain_map(&crate::sst_util::subst_typ_for_datatype(&adt.x.typ_params,ts,&f.a.0),maps,types,seen));
            seen.remove(dt);
            possible || matches!(adt.x.transparency, DatatypeTransparency::Never)
        }
        _ => true,
    }
}

pub(super) fn analyze(body: &Expr, inputs: &Inputs, types: &HashMap<Dt,Datatype>) -> MapEntries {
    use LoanContainerTransfer::*;
    let mut sites = MapEntries::default();
    let mut map_types = HashSet::new();
    expr_visitor_walk(body, &mut |e| {
        if let ExprX::Call { target, args, .. } = &e.x
            && let Some(op) = resolved_callee(target).and_then(|f| inputs.transfers.get(f))
            && op.is_tracked_map() && let Some(arg) = args.first()
        {
            match op {
                TrackedMapBorrow => {
                    if let Some(owner) = shared_receiver(arg,inputs.info)
                        && inputs.owners.contains_key(&owner.local)
                        && let TypX::Datatype(dt,..) = &*crate::ast_util::undecorate_typ(&arg.typ) {
                        sites.borrows.insert(e.span.id,owner);
                        map_types.insert(dt.clone());
                    }
                }
                TrackedMapInsert | TrackedMapRemove => {
                    if let Some(p) = mutable_place(arg) && let Some(owner) = direct_place(p)
                        && inputs.owners.contains_key(&owner.local) {
                        sites.writes.insert(arg.span.id,owner);
                    }
                }
                _ => unreachable!(),
            }
        }
        VisitorControlFlow::Recurse
    });
    if sites.borrows.is_empty() { return MapEntries::default(); }
    // A mutable borrow of Vec<plain data, Global> cannot reach a tracked
    // map. In particular the cuckoo table's vector of candidate positions
    // is unrelated to the tracked maps held by its two lock tokens.
    let possibly_aliases = |t: &Typ| {
        !inputs.model.plain_value(t)
            && !global_vec_element(t).is_some_and(|elem| inputs.model.plain_value(elem))
            && may_contain_map(t, &map_types, types, &mut HashSet::new())
    };
    let mut excluded = vec![];
    let mut unknown_alias = false;
    expr_visitor_walk(body, &mut |e| {
        if let Some(p) = mutable_place(e) && !sites.writes.contains_key(&e.span.id) {
            if let Some(place) = direct_place(p) && inputs.owners.contains_key(&place.local) {
                excluded.push(place);
            } else if possibly_aliases(&p.typ) {
                unknown_alias = true;
            }
        }
        // Replacing a map through a reference can reach a map with no local
        // receiver at the assignment. Named stores already invalidate owners.
        if let ExprX::Assign { place, .. } = &e.x && direct_place(place).is_none()
            && possibly_aliases(&place.typ) {
            unknown_alias = true;
        }
        VisitorControlFlow::Recurse
    });
    if unknown_alias { return MapEntries::default(); }
    sites.borrows.retain(|_,owner| !excluded.iter().any(|p| overlap(p,owner)));
    sites
}
