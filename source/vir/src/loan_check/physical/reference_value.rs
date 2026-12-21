//! Pack a reference and its ghost Ptr after the monitor has established both.
//! Use VIR's product representation so projection, nested updates and solver
//! lowering go through the ordinary datatype path. Field zero retains the
//! original type (including MutRef's current/future pair or raw metadata).
use super::*;
use crate::ast_util::{mk_tuple, mk_tuple_field_opr};

const VALUE: usize = 0;
const TAG: usize = 1;

fn reference_type(t: &Typ) -> bool {
    matches!(
        &**t,
        TypX::MutRef(_)
            | TypX::Decorate(TypDecoration::Ref, ..)
            | TypX::Primitive(Primitive::Ptr, _)
            | TypX::Decorate(TypDecoration::ConstPtr, ..)
    )
}

fn packed_name(id: &VarIdent) -> VarIdent {
    VarIdent(Arc::new(format!("loan_ref%{}", id.0)), id.1.clone())
}

type Projections = HashMap<VarIdent, (VarIdent, usize)>;

// Apply this after resource checking so the synthetic product cannot change
// the Rust move paths. Only rewrite uses dominated by the completed binding.
// In particular a call may initialize the delivery tag in its initializer.
pub(in crate::loan_check) fn pack_locals(body: &Expr) -> Result<Expr, VirErr> {
    map_expr_visitor_env(
        body,
        &mut VisitorScopeMap::new(),
        &mut Projections::new(),
        &|fields, scope, e| {
            if let ExprX::Var(id) = &e.x
                && let Some((packed, index)) = fields.get(id)
                && let Some(binding) = scope.get(packed)
            {
                let base = var(&e.span, packed, &binding.typ);
                let field = UnaryOpr::Field(mk_tuple_field_opr(2, *index));
                return Ok(e.new_x(ExprX::UnaryOpr(field, base)));
            }
            Ok(e.clone())
        },
        &|fields, scope, st| {
            let mut result = vec![st.clone()];
            if let StmtX::Decl { pattern, init: Some(_), els: None, .. } = &st.x
                && let PatternX::Var(b) = &pattern.x
                && b.user_mut.is_some()
                && reference_type(&b.typ)
                && let Some(tag) = scope.get(&tag_name(&b.name))
            {
                let s = &st.span;
                let id = packed_name(&b.name);
                let value = var(s, &b.name, &b.typ);
                let ptr = var(s, &tag_name(&b.name), &tag.typ);
                let pair = mk_tuple(s, &Arc::new(vec![value, ptr]));
                result.push(bind(s, id.clone(), pair, Mode::Spec));
                fields.insert(b.name.clone(), (id.clone(), VALUE));
                fields.insert(tag_name(&b.name), (id, TAG));
            }
            Ok(result)
        },
        &|_, t| Ok(t.clone()),
        &|fields, scope, p| {
            if let PlaceX::Local(id) = &p.x
                && let Some((packed, index)) = fields.get(id)
                && let Some(binding) = scope.get(packed)
            {
                let base = SpannedTyped::new(&p.span, &binding.typ, PlaceX::Local(packed.clone()));
                return Ok(p.new_x(PlaceX::Field(mk_tuple_field_opr(2, *index), base)));
            }
            Ok(p.clone())
        },
        &|_, _, p| Ok(p.clone()),
    )
}

/// Bind the product once. Consumers get only the projections, so the value
/// cannot expose watch bits to ordinary Verus equality.
pub(super) fn pack(
    s: &Span,
    id: VarIdent,
    value: Expr,
    tag: Expr,
    out: &mut Vec<Stmt>,
) -> (Expr, Expr) {
    let pair = mk_tuple(s, &Arc::new(vec![value.clone(), tag.clone()]));
    let base = var(s, &id, &pair.typ);
    out.push(bind(s, id, pair, Mode::Spec));
    let get = |i, typ| {
        SpannedTyped::new(
            s,
            typ,
            ExprX::UnaryOpr(UnaryOpr::Field(mk_tuple_field_opr(2, i)), base.clone()),
        )
    };
    (get(VALUE, &value.typ), get(TAG, &tag.typ))
}

impl Frame<'_> {
    /// Check the cached endpoint against independent fat-pointer metadata.
    /// A slice of zero-sized elements still has a length. Do not derive
    /// the count by dividing the byte span by the stride.
    pub(super) fn check_slice_width(
        &self,
        s: &Span,
        id: &VarIdent,
        typ: &Typ,
        out: &mut Vec<Stmt>,
    ) -> Option<()> {
        let (TypX::MutRef(target) | TypX::Decorate(TypDecoration::Ref, _, target)) = &**typ else {
            return Some(());
        };
        let TypX::Primitive(Primitive::Slice, args) = &**target else { return Some(()) };
        let [elem] = args.as_slice() else { return None };
        let width = integer(s, self.model.width(elem)?);
        let payload = var(s, id, typ);
        let count = if matches!(&**typ, TypX::MutRef(_)) {
            slice_effect::current_length(s, &payload)
        } else {
            SpannedTyped::new(
                s,
                &crate::ast_util::int_typ(),
                ExprX::Unary(UnaryOp::Length(ArrayKind::Slice), payload),
            )
        };
        let tag = self.tag(s, id)?;
        self.model.operations.get("slice_parent")?;
        let expected = self.model.call(s, "slice_parent", vec![tag.clone(), width, count]);
        out.push(self.check(
            s,
            mk_eq(s, &tag, &expected),
            "loan check: slice span must match its length and element width".into(),
        ));
        Some(())
    }
}
