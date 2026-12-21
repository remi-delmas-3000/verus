//! Keep the tag stored in a reference field separate from the holder's tag.
use super::*;
use crate::ast_util::{mk_tuple, mk_tuple_field_opr};

#[derive(Clone)]
pub(super) enum FieldValue {
    // A parameter contract supplies the incoming Ptr independently.
    Incoming(VarIdent),
    // The location of this pair is stable across updates and reborrows.
    Local(VarIdent, Typ),
}


pub(super) struct Slot {
    pub field: Ident,
    pub width: usize,
    pub mutable: bool,
}

/// The field order here is the declaration order in which the completed
/// aggregate is retagged. Constructor operands have their own source order.
pub(super) fn shapes(
    krate: &Krate,
    frozen: &HashMap<Dt, Arc<LoanLayout>>,
    plain: &HashMap<Dt, Arc<LoanLayout>>,
) -> HashMap<Dt, Vec<Slot>> {
    krate
        .datatypes
        .iter()
        .filter_map(|d| {
            frozen.get(&d.x.name)?;
            let mut refs = Vec::new();
            for field in &*d.x.variants[0].fields {
                let t = &field.a.0;
                if let TypX::Decorate(TypDecoration::Ref, _, target) | TypX::MutRef(target) = &**t
                    && matches!(&**target, TypX::Int(_) | TypX::Bool)
                    && let Some(width) = size(target)
                {
                    refs.push(Slot { field: field.name.clone(), width, mutable: matches!(&**t, TypX::MutRef(_)) });
                } else if !plain_storage(t, plain) {
                    return None;
                }
            }
            (!refs.is_empty()).then(|| (d.x.name.clone(), refs))
        })
        .collect()
}

impl Frame<'_> {
    pub(super) fn field_tag(&self, s: &Span, holder: &VarIdent, field: &Ident) -> Option<Expr> {
        match self.stored.get(holder)?.get(field)? {
            FieldValue::Incoming(id) => self.tag(s, id),
            FieldValue::Local(id, ty) => {
                let project = UnaryOpr::Field(mk_tuple_field_opr(2, 1));
                Some(SpannedTyped::new(s, &self.model.operations["owner"].1,
                    ExprX::UnaryOpr(project, var(s, id, ty))))
            }
        }
    }

    pub(super) fn inherit_fields(&mut self, src: &VarIdent, dest: &VarIdent) {
        if let Some(fields) = self.stored.get(src).cloned() {
            self.stored.insert(dest.clone(), fields);
        }
    }

    /// The RHS is evaluated before the slot access. Keep the assignment and
    /// replacement of its Ptr in the same block, including inside branches.
    /// Restrict this to local holders. Updating a caller's slot also needs
    /// an exported store effect.
    pub(super) fn replace_field(&mut self, e: &Expr, place: &Place, rhs: &Expr) -> Option<Expr> {
        let PlaceX::Field(field, base) = &place.x else { return None };
        let PlaceX::Local(local) = &base.x else { return None };
        let FieldValue::Local(slot, _) = self.stored.get(local)?.get(&field.field)?.clone() else {
            return None;
        };
        let s = &e.span;
        let operand = self.temp("loan_field_rhs%");
        let (mut out, init) = self.reference_initializer(&PlaceX::spec_temporary(rhs.clone()), &operand)?;
        let PlaceX::Temporary(value) = &init.x else { return None };
        let mut assignment = e.clone();
        let ExprX::Assign { rhs, place: dest, .. } = &mut Arc::make_mut(&mut assignment).x else {
            return None;
        };
        *rhs = value.clone();
        let checks = self.place_access(place, true)?;
        *dest = place.new_x(PlaceX::WithExpr(mk_block(s, checks, None), place.clone()));
        out.push(stmt(assignment));
        let child = self.temp("loan_field_child%");
        self.retag(s, self.tag(s, &operand)?, &child, matches!(&*place.typ, TypX::MutRef(_)), &mut out);
        let value = SpannedTyped::new(s, &place.typ, ExprX::UnaryOpr(
            UnaryOpr::Field(field.clone()), var(s, local, &base.typ)));
        let pair = mk_tuple(s, &Arc::new(vec![value, self.tag(s, &child)?]));
        out.push(assign_local(s, slot, pair));
        self.readable_origins.clear();
        Some(mk_block(s, out, None))
    }

    pub(super) fn stored_record(
        &mut self,
        st: &Stmt,
        p: &Place,
        local: &VarIdent,
        out: &mut Vec<Stmt>,
    ) -> Option<()> {
        let PlaceX::Temporary(value) = &p.x else { return None };
        let ExprX::Ctor(dt, variant, fields, None) = &value.x else { return None };
        let refs = self.model.stored_records.get(dt)?;
        let mut values = Vec::new();
        let mut operands = HashMap::new();
        for field in &**fields {
            let source = &field.a;
            let id = self.temp("loan_field_operand%");
            let evaluated = if refs.iter().any(|r| r.field == field.name) {
                let (setup, place) =
                    self.reference_initializer(&PlaceX::spec_temporary(source.clone()), &id)?;
                out.extend(setup);
                let PlaceX::Temporary(v) = &place.x else { return None };
                operands.insert(field.name.clone(), (id.clone(), v.typ.clone()));
                v.clone()
            } else {
                self.expr(source)?
            };
            values.push(field.new_a(var(&source.span, &id, &evaluated.typ)));
            out.push(bind(&source.span, id, evaluated, Mode::Exec));
        }
        let ctor = value.new_x(ExprX::Ctor(dt.clone(), variant.clone(), Arc::new(values), None));
        let StmtX::Decl { pattern, mode, els: None, assert_irrefutable, .. } = &st.x else {
            return None;
        };
        out.push(Spanned::new(
            st.span.clone(),
            StmtX::Decl {
                pattern: pattern.clone(),
                mode: *mode,
                init: Some(p.new_x(PlaceX::Temporary(ctor))),
                els: None,
                assert_irrefutable: *assert_irrefutable,
            },
        ));
        if self.owners.contains(local) {
            out.extend(self.allocate(&st.span, local, &p.typ)?);
        }
        let mut slots = HashMap::new();
        for reference in refs {
            let (operand, typ) = operands.get(&reference.field)?;
            let s = &value.span;
            let child = self.temp("loan_stored_field%");
            self.retag(s, self.tag(s, operand)?, &child, reference.mutable, out);
            let slot = self.temp("loan_ref%stored");
            let pair = mk_tuple(s, &Arc::new(vec![var(s, operand, typ), self.tag(s, &child)?]));
            slots.insert(reference.field.clone(), FieldValue::Local(slot.clone(), pair.typ.clone()));
            out.push(bind(s, slot, pair, Mode::Spec));
        }
        self.stored.insert(local.clone(), slots);
        Some(())
    }
}

/// A first-level field of the actual record, possibly reached through its
/// protected argument. A dereference of another pointer is a different place.
pub(super) fn holder_field(p: &Place) -> Option<(&VarIdent, &FieldOpr)> {
    let PlaceX::Field(field, holder) = &p.x else { return None };
    let base = match &holder.x { PlaceX::DerefMut(base) => base, _ => holder };
    let PlaceX::Local(id) = &base.x else { return None };
    Some((id, field))
}

pub(super) fn infer(body: &Expr, p: &Param, root: &Dt, model: &Model, info: &ResolutionInfo)
    -> Option<Arc<Vec<LoanRecordStep>>>
{
    let mut actions = Vec::new();
    record_effect::walk_accesses(body, info, model, &mut |place, write| {
        if matches!(&place.x, PlaceX::Local(id) if id != &p.x.name && scalar_or_array(&place.typ)) {
            return Some(());
        }
        let (field_place, indirect) = match &place.x {
            PlaceX::DerefMut(slot) => (slot, true),
            PlaceX::DerefValue(ValueDeref::Shared, _, slot) => (slot, true),
            PlaceX::Field(..) => (place, false),
            _ => return None,
        };
        let (holder, field) = holder_field(field_place)?;
        if holder != &p.x.name || &field.datatype != root { return None; }
        let (_, offset, width) = model.frozen_layouts.get(root)?.fields.iter().find(|(name, ..)| name == &field.field)?;
        let (offset, width) = (usize::try_from(*offset).ok()?, usize::try_from(*width).ok()?);
        let slot = model.stored_records.get(root)?.iter().find(|r| r.field == field.field);
        actions.push(if indirect {
            let slot = slot?;
            if write && !slot.mutable || size(&place.typ) != Some(slot.width) { return None; }
            LoanRecordStep::Through { write, slot: StoredLoanField { datatype: root.clone(),
                field: field.field.clone(), offset, slot_width: width, referent_width: slot.width } }
        } else {
            if slot.is_some() || size(&place.typ) != Some(width) { return None; }
            LoanRecordStep::Field(LoanFieldAccess { path: vec![(root.clone(),field.field.clone())], offset, width, write })
        });
        Some(())
    })?;
    Some(Arc::new(actions))
}

pub(super) fn fits(root: &Dt, actions: &[LoanRecordStep], slots: &[Slot], layout: &LoanLayout) -> bool {
    actions.iter().all(|a| {
        let (field, offset, width) = match a {
            LoanRecordStep::Field(a) => {
                let [(dt, field)] = a.path.as_slice() else { return false };
                if dt != root || slots.iter().any(|s| &s.field == field) { return false; }
                (field, a.offset, a.width)
            }
            LoanRecordStep::Through { slot, write } => {
                if &slot.datatype != root || !slots.iter().any(|s| s.field == slot.field
                    && s.width == slot.referent_width && (!write || s.mutable)) { return false; }
                (&slot.field, slot.offset, slot.slot_width)
            }
        };
        layout.fields.iter().any(|(f, o, w)| f == field && *o == offset as u64 && *w == width as u64)
    })
}

/// Build a relation from the checked interface. Tags for the referents are
/// independent inputs, so the proof also covers a referent overlapping the holder.
pub(super) fn relation(model: &Model, s: &Span, entry: Expr, parent: Expr, name: Expr,
    width: usize, actions: &[LoanRecordStep], tags: &HashMap<Ident, Expr>) -> (Expr, Expr)
{
    let mut trace = model.call(s, "record_enter", vec![entry, parent, name.clone()]);
    for action in actions {
        trace = match action {
            LoanRecordStep::Field(a) => model.call(s, "record_step", vec![trace,
                integer(s, a.offset), integer(s, a.width), mk_bool(s, a.write)]),
            LoanRecordStep::Through { slot, write } => {
                let load = model.call(s, "record_step", vec![trace,
                    integer(s, slot.offset), integer(s, slot.slot_width), mk_bool(s, false)]);
                model.call(s, "record_referent", vec![load, tags[&slot.field].clone(),
                    integer(s, slot.referent_width), mk_bool(s, *write)])
            }
        };
    }
    (model.call(s, "record_entry", vec![trace.clone(), name.clone(), integer(s, width)]),
     model.call(s, "record_exit", vec![trace, name]))
}
