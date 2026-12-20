//! Ordered accesses through one mutable, concrete, frozen record parameter.
use super::*;

fn field_layout(
    layouts: &HashMap<Dt, Arc<LoanLayout>>,
    ty: &Dt,
    field: &Ident,
) -> Option<(usize, usize)> {
    let (_, offset, width) = layouts.get(ty)?.fields.iter().find(|(name, ..)| name == field)?;
    Some((usize::try_from(*offset).ok()?, usize::try_from(*width).ok()?))
}

/// Recheck the imported field names and offsets against the consumer's layout.
pub(super) fn matches_layout(
    actions: &[LoanFieldAccess],
    layouts: &HashMap<Dt, Arc<LoanLayout>>,
    root: &Dt,
    size: usize,
) -> bool {
    layouts.get(root).is_some_and(|l| l.size == size as u64)
        && actions.iter().all(|a| {
            if a.path.is_empty() {
                return layouts[root].is_copy && a.offset == 0 && a.width == size;
            }
            if a.path.first().is_some_and(|(ty, _)| ty != root) {
                return false;
            }
            let mut offset = 0usize;
            let mut width = size;
            for (ty, field) in &a.path {
                let Some((delta, bytes)) = field_layout(layouts, ty, field) else { return false };
                if delta.checked_add(bytes).is_none_or(|end| end > width) {
                    return false;
                }
                let Some(next) = offset.checked_add(delta) else { return false };
                offset = next;
                width = bytes;
            }
            offset == a.offset && width == a.width
        })
}

struct Infer<'a> {
    param: &'a VarIdent,
    model: &'a Model,
    actions: Vec<LoanFieldAccess>,
    layouts: BTreeSet<Dt>,
}

impl Infer<'_> {
    fn access(&mut self, place: &Place, write: bool) -> Option<()> {
        // This walk admits no address-taking. A read of an unborrowed scalar
        // or plain temporary does not access the protected argument.
        let mut base = place;
        while let PlaceX::Field(_, p) = &base.x {
            base = p;
        }
        if matches!(&base.x, PlaceX::Local(id) if id != self.param)
            && (scalar_or_array(&base.typ) || self.model.copy_record(&base.typ))
        {
            return Some(());
        }
        let width = if self.model.copy_record(&place.typ) {
            if let TypX::Datatype(dt, ..) = &*place.typ {
                self.layouts.insert(dt.clone());
            }
            self.model.width(&place.typ)?
        } else {
            size(&place.typ)?
        };
        let mut p = place;
        let mut path = vec![];
        let mut offset = 0usize;
        while let PlaceX::Field(f, base) = &p.x {
            let (delta, _) = field_layout(&self.model.frozen_layouts, &f.datatype, &f.field)?;
            offset = offset.checked_add(delta)?;
            self.layouts.insert(f.datatype.clone());
            path.push((f.datatype.clone(), f.field.clone()));
            p = base;
        }
        let PlaceX::DerefMut(parent) = &p.x else { return None };
        if !matches!(&parent.x, PlaceX::Local(id) if id == self.param) {
            return None;
        }
        path.reverse();
        self.actions.push(LoanFieldAccess { path, offset, width, write });
        Some(())
    }
}

/// Evaluate the accepted Rust operations in order. A caller that can export a
/// branch predicate supplies its meaning in terms of the original formals.
pub(super) fn walk_paths(
    e: &Expr,
    info: &ResolutionInfo,
    model: &Model,
    guard: impl Fn(&Expr) -> Option<(usize, bool)>,
    access: impl FnMut(&Place, bool, &[(usize, bool)]) -> Option<()>,
) -> Option<()> {
    Walk { info, model, guard, access, paths: vec![Vec::new()] }.expr(e)
}

pub(super) fn walk_accesses(
    e: &Expr,
    info: &ResolutionInfo,
    model: &Model,
    access: &mut impl FnMut(&Place, bool) -> Option<()>,
) -> Option<()> {
    walk_paths(e, info, model, |_| None, |place, write, _| access(place, write))
}

// Each conjunction describes a disjoint way control can reach the next
// expression. A return removes its own paths after evaluating the result.
type PathGuard = Vec<(usize, bool)>;

fn restricted(paths: &[PathGuard], arg: usize, polarity: bool) -> Vec<PathGuard> {
    paths
        .iter()
        .filter_map(|path| {
            if let Some((_, value)) = path.iter().find(|(i, _)| *i == arg) {
                return (*value == polarity).then(|| path.clone());
            }
            let mut guarded = path.clone();
            guarded.push((arg, polarity));
            Some(guarded)
        })
        .collect()
}

struct Walk<'a, G, A> {
    info: &'a ResolutionInfo,
    model: &'a Model,
    guard: G,
    access: A,
    paths: Vec<PathGuard>,
}
impl<G, A> Walk<'_, G, A>
where
    G: Fn(&Expr) -> Option<(usize, bool)>,
    A: FnMut(&Place, bool, &[(usize, bool)]) -> Option<()>,
{
    fn visit_place(&mut self, place: &Place, write: bool) -> Option<()> {
        for path in &self.paths {
            (self.access)(place, write, path)?;
        }
        Some(())
    }

    fn expr(&mut self, e: &Expr) -> Option<()> {
        if self.paths.is_empty() || proof_observation(e) {
            return Some(());
        }
        match &e.x {
            ExprX::EvalAndResolve(x, _) | ExprX::NeverToAny(x) | ExprX::Unary(_, x) => self.expr(x),
            ExprX::Binary(_, x, y) => {
                self.expr(x)?;
                self.expr(y)
            }
            ExprX::Call {
                target: CallTarget::Fun(CallTargetKind::Static, fun, ..),
                args,
                post_args: None,
                body: None,
            } if self.model.preserving.contains(fun) => {
                for arg in args.iter() {
                    self.expr(arg)?;
                }
                Some(())
            }
            ExprX::If(cond, yes, no) => {
                let (arg, polarity) = (self.guard)(cond)?;
                let incoming = std::mem::take(&mut self.paths);
                let yes_paths = restricted(&incoming, arg, polarity);
                let no_paths = restricted(&incoming, arg, !polarity);
                self.paths = yes_paths.clone();
                self.expr(yes)?;
                let yes_live = std::mem::replace(&mut self.paths, no_paths.clone());
                if let Some(no) = no {
                    self.expr(no)?;
                }
                // Once both arms rejoin normally, every input path is live
                // again. Keep the original predicate for subsequent accesses.
                self.paths = if yes_live == yes_paths && self.paths == no_paths {
                    incoming
                } else {
                    let mut live = yes_live;
                    live.append(&mut self.paths);
                    live
                };
                Some(())
            }
            ExprX::Return(value) => {
                if let Some(value) = value {
                    self.expr(value)?;
                }
                self.paths.clear();
                Some(())
            }
            ExprX::Const(_) => Some(()),
            ExprX::Ctor(_, _, fields, None) if self.model.copy_record(&e.typ) => {
                for field in fields.iter() {
                    self.expr(&field.a)?;
                }
                Some(())
            }
            ExprX::ArrayLiteral(values) => {
                for value in values.iter() {
                    self.expr(value)?;
                }
                Some(())
            }
            // Rust discards the value of a return used as a statement. The
            // return operand still runs and cuts off the continuation.
            ExprX::ReadPlace(p, k)
                if matches!(self.info.read_kind_finals.get(&k.id), Some(ReadKind::Unused))
                    && matches!(&*p.typ, TypX::Decorate(TypDecoration::Never, ..))
                    && let PlaceX::Temporary(inner) = &p.x =>
            {
                self.expr(inner)
            }
            ExprX::ReadPlace(p, k)
                if matches!(
                    self.info.read_kind_finals.get(&k.id),
                    Some(ReadKind::Copy | ReadKind::Move(_))
                ) =>
            {
                if let PlaceX::Temporary(x) = &p.x {
                    self.expr(x)
                } else {
                    self.visit_place(p, false)
                }
            }
            ExprX::Assign { place, rhs, op, .. } => {
                self.expr(rhs)?;
                if op.is_some() {
                    self.visit_place(place, false)?;
                }
                self.visit_place(place, true)
            }
            ExprX::Block(stmts, tail) => {
                for st in &**stmts {
                    match &st.x {
                        StmtX::Expr(x) => self.expr(x)?,
                        StmtX::Decl { init, pattern, els: None, .. }
                            if matches!(&pattern.x, PatternX::Var { .. })
                                && (scalar_or_array(&pattern.typ)
                                    || self.model.copy_record(&pattern.typ)) =>
                        {
                            if let Some(p) = init {
                                if let PlaceX::Temporary(x) = &p.x {
                                    self.expr(x)?;
                                } else {
                                    self.visit_place(p, false)?;
                                }
                            }
                        }
                        _ => return None,
                    }
                }
                if let Some(x) = tail {
                    self.expr(x)?;
                }
                Some(())
            }
            _ => None,
        }
    }
}

pub(super) fn infer(
    body: &Expr,
    arg: &Param,
    info: &ResolutionInfo,
    model: &Model,
) -> Option<(Arc<Vec<LoanFieldAccess>>, Arc<Vec<Dt>>)> {
    let mut input = Infer { param: &arg.x.name, model, actions: vec![], layouts: BTreeSet::new() };
    walk_accesses(body, info, model, &mut |p, write| input.access(p, write))?;
    let TypX::MutRef(record) = &*arg.x.typ else { return None };
    let TypX::Datatype(root, ..) = &**record else { return None };
    input.layouts.insert(root.clone());
    if !matches_layout(&input.actions, &model.frozen_layouts, root, model.width(record)?) {
        return None;
    }
    Some((Arc::new(input.actions), Arc::new(input.layouts.into_iter().collect())))
}

pub(super) fn trace(
    model: &Model,
    s: &Span,
    m: Expr,
    p: Expr,
    n: Expr,
    actions: &[LoanFieldAccess],
) -> Expr {
    let mut trace = model.call(s, "record_enter", vec![m, p, n]);
    for a in actions {
        trace = model.call(
            s,
            "record_step",
            vec![trace, integer(s, a.offset), integer(s, a.width), mk_bool(s, a.write)],
        );
    }
    trace
}
