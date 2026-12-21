//! Reuse generic constructors and patterns in the verification copy. For
//! instance, Layer<Option<R>> carries Layer<Option<(R, Ptr)>> alongside
//! its ordinary source view. A nullary variant has no pointer to retag.
use super::*;
use crate::ast_util::{mk_tuple, mk_tuple_field_opr, mk_tuple_typ};

// Only substitute the parameter when every field is that parameter. In
// particular D<T> could contain Vec<T> or use T in a function signature.
pub(super) fn supported(d: &Datatype) -> bool {
    let [(param, _)] = d.x.typ_params.as_slice() else { return false };
    !d.x.destructor
        && d.x.user_defined_invariant_fn.is_none()
        && d.x
            .typ_bounds
            .iter()
            .all(|b| matches!(&**b, GenericBoundX::Trait(TraitId::Sizedness(_), _)))
        && d.x.variants.iter().any(|v| !v.fields.is_empty())
        && d.x.variants.iter().all(|v| {
            matches!(v.fields.as_slice(), [] | [_])
                && v.fields.iter().all(|f| matches!(&*f.a.0, TypX::TypParam(p) if p == param))
        })
}

impl Frame<'_> {
    pub(super) fn packed_type(&self, ty: &Typ) -> Option<Typ> {
        if matches!(&**ty, TypX::MutRef(_) | TypX::Decorate(TypDecoration::Ref, ..)) {
            let ptr = self.model.operations["owner"].1.clone();
            return Some(mk_tuple_typ(&Arc::new(vec![ty.clone(), ptr])));
        }
        let TypX::Datatype(dt, args, impls) = &**ty else { return None };
        let [payload] = args.as_slice() else { return None };
        if !impls.is_empty() || !self.model.variant_types.contains(dt) {
            return None;
        }
        let inner = self.packed_type(payload)?;
        Some(Arc::new(TypX::Datatype(dt.clone(), Arc::new(vec![inner]), impls.clone())))
    }

    // Evaluate each operand once. Build the two views from the same
    // constructor and temporary. The type is computed even for an empty arm.
    fn construct(
        &mut self,
        e: &Expr,
        ty: &Typ,
        packed_ty: &Typ,
        out: &mut Vec<Stmt>,
    ) -> Option<(Expr, Expr)> {
        let s = &e.span;
        if is_borrowed_resource_type(ty) {
            let tmp = self.temp("loan_variant_operand%");
            let (setup, init) =
                self.reference_initializer(&PlaceX::spec_temporary(e.clone()), &tmp)?;
            out.extend(setup);
            let PlaceX::Temporary(value) = &init.x else { return None };
            out.push(bind(s, tmp.clone(), value.clone(), Mode::Exec));
            let child = self.temp("loan_variant_child%");
            self.retag(s, self.tag(s, &tmp)?, &child, matches!(&**ty, TypX::MutRef(_)), out);
            let value = var(s, &tmp, ty);
            let pair = mk_tuple(s, &Arc::new(vec![value.clone(), self.tag(s, &child)?]));
            return Some((value, pair));
        }
        let ExprX::Ctor(dt, variant, fields, None) = &e.x else { return None };
        let TypX::Datatype(_, args, _) = &**ty else { return None };
        let TypX::Datatype(_, wrapped, _) = &**packed_ty else { return None };
        let mut ordinary = Vec::new();
        let mut packed = Vec::new();
        for field in fields.iter() {
            let (value, pair) = self.construct(&field.a, &args[0], &wrapped[0], out)?;
            ordinary.push(field.new_a(value));
            packed.push(field.new_a(pair));
        }
        let build = |typ: &Typ, args| {
            SpannedTyped::new(
                s,
                typ,
                ExprX::Ctor(dt.clone(), variant.clone(), Arc::new(args), None),
            )
        };
        Some((build(ty, ordinary), build(packed_ty, packed)))
    }

    pub(super) fn variant_value(
        &mut self,
        id: &VarIdent,
        ctor: &Expr,
        ty: &Typ,
        out: &mut Vec<Stmt>,
    ) -> Option<Expr> {
        if self.owners.contains(id) || self.loop_frame.is_some() {
            return None;
        }
        let (ordinary, product) = self.construct(ctor, &ctor.typ, ty, out)?;
        let name = self.temp("loan_ref%variant");
        out.push(bind(&ctor.span, name.clone(), product, Mode::Spec));
        self.variants.insert(id.clone(), var(&ctor.span, &name, ty));
        Some(ordinary)
    }

    fn unpack(&mut self, pattern: &Pattern, packed: Expr, setup: &mut Vec<Stmt>) -> Option<()> {
        let s = &pattern.span;
        match &pattern.x {
            PatternX::Var(b)
                if matches!(b.by_ref, ByRef::No)
                    && b.user_mut != Some(true)
                    && is_borrowed_resource_type(&b.typ) =>
            {
                let ptr = SpannedTyped::new(
                    s,
                    &self.model.operations["owner"].1,
                    ExprX::UnaryOpr(UnaryOpr::Field(mk_tuple_field_opr(2, 1)), packed),
                );
                self.retag(s, ptr, &b.name, matches!(&*b.typ, TypX::MutRef(_)), setup);
            }
            PatternX::Constructor(dt, variant, fields) => {
                let TypX::Datatype(actual, args, _) = &*packed.typ else { return None };
                if actual != dt {
                    return None;
                }
                for field in fields.iter() {
                    let op = FieldOpr {
                        datatype: dt.clone(),
                        variant: variant.clone(),
                        field: field.name.clone(),
                        get_variant: false,
                        check: VariantCheck::None,
                    };
                    let inner = SpannedTyped::new(
                        s,
                        &args[0],
                        ExprX::UnaryOpr(UnaryOpr::Field(op), packed.clone()),
                    );
                    self.unpack(&field.a, inner, setup)?;
                }
            }
            _ => return None,
        }
        Some(())
    }

    pub(super) fn match_variant(&mut self, place: &Place, arms: &Arms) -> Option<Arms> {
        let PlaceX::Local(id) = &place.x else { return None };
        let packed = self.variants.remove(id)?;
        let mut result = Vec::new();
        let initialized = self.initialized_refs.clone();
        for arm in arms.iter() {
            if !matches!(arm.x.guard.x, ExprX::Const(Constant::Bool(true))) {
                return None;
            }
            let mut setup = Vec::new();
            self.unpack(&arm.x.pattern, packed.clone(), &mut setup)?;
            self.initialized_refs = initialized.clone();
            self.readable_origins.clear();
            let body = self.expr(&arm.x.body)?;
            let body = mk_block(&arm.x.body.span, setup, Some(body));
            result.push(arm.new_x(ArmX {
                pattern: arm.x.pattern.clone(),
                guard: arm.x.guard.clone(),
                body,
            }));
        }
        self.initialized_refs = initialized;
        self.readable_origins.clear();
        Some(Arc::new(result))
    }
}
