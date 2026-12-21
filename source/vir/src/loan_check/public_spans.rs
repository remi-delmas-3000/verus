//! Spatial postconditions bind the referent at call entry and the reference in
//! the return place. The ordinary value encoding of a shared reference has
//! neither identity. Keep the clauses separate from ordinary value ensures.
use super::*;
use crate::ast_visitor::map_expr_visitor;

/// Split mixed top-level conjunctions so ordinary Verus callers retain the
/// functional conjuncts even when they do not consume the loan contract.
pub fn take_spatial_ensures(f: &mut FunctionX) -> Exprs {
    fn split(e: &Expr, value: &mut Vec<Expr>, spatial: &mut Vec<Expr>) {
        if !surface::has_observation(e) {
            value.push(e.clone());
        } else if let ExprX::Logical(LogicalOp::And, a, b)
        | ExprX::Binary(BinaryOp::BoolAndNoSC, a, b) = &e.x
        {
            split(a, value, spatial);
            split(b, value, spatial);
        } else {
            spatial.push(e.clone());
        }
    }
    if !f.ensure.0.iter().any(surface::has_observation) {
        return Arc::new(vec![]);
    }
    let (mut value, mut spatial) = (Vec::new(), Vec::new());
    for e in f.ensure.0.iter() {
        split(e, &mut value, &mut spatial);
    }
    f.ensure.0 = Arc::new(value);
    Arc::new(spatial)
}

pub(super) struct Contract {
    clauses: Exprs,
    result: VarIdent,
    formals: Vec<VarIdent>,
    input: usize,
}

fn shared(t: &Typ) -> Option<&Typ> {
    if let TypX::Decorate(TypDecoration::Ref, _, v) = &**t { Some(v) } else { None }
}

fn reference(t: &Typ) -> bool {
    shared(t).is_some() || matches!(&**t, TypX::MutRef(_))
}

pub(super) fn referent<'a>(
    e: &'a Expr,
    target: &Typ,
    input: &VarIdent,
    result: &VarIdent,
) -> Option<&'a VarIdent> {
    let named = |t: &Typ| shared(t).is_some_and(|v| crate::ast_util::types_equal(v, target));
    match &e.x {
        ExprX::Var(id) if named(&e.typ) => Some(id),
        ExprX::ReadPlace(p, _) => match &p.x {
            PlaceX::Local(id) if named(&p.typ) => Some(id),
            PlaceX::DerefValue(ValueDeref::Shared, _, base) if named(&base.typ) => {
                if let PlaceX::Local(id) = &base.x {
                    Some(id)
                } else {
                    None
                }
            }
            PlaceX::DerefMut(base)
                if matches!(&*base.typ, TypX::MutRef(t)
                if crate::ast_util::types_equal(t, target)) =>
            {
                match &base.x {
                    PlaceX::Local(id) if id == result => Some(id),
                    PlaceX::Temporary(v) => {
                        // span(old(p)) coerces the entry reference to &T.
                        // A projection or final(p) is a different observation.
                        let ExprX::Old(pre) = &v.x else { return None };
                        let ExprX::ReadPlace(local, _) = &pre.x else { return None };
                        let PlaceX::Local(id) = &local.x else { return None };
                        (id == input && crate::ast_util::types_equal(&local.typ, &base.typ))
                            .then_some(id)
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn scalar(t: &Typ) -> bool {
    matches!(&**t, TypX::Int(_) | TypX::Bool)
}

impl Contract {
    pub(super) fn new(f: &Function, clauses: &Exprs) -> Result<Self, VirErr> {
        let params = &f.x.params;
        let mut sources = params.iter().enumerate().filter(|(_, p)| reference(&p.x.typ));
        let supported = matches!(f.x.kind, FunctionKind::Static)
            && reference(&f.x.inner_ret.x.typ)
            && f.x.typ_params.is_empty()
            && params
                .iter()
                .all(|p| p.x.mode == Mode::Exec && (reference(&p.x.typ) || scalar(&p.x.typ)));
        let input = sources.next().map(|(i, _)| i).filter(|_| supported && sources.next().is_none())
            .ok_or_else(|| error(&clauses[0].span,
                "an exported span binding currently needs one reference parameter and a reference result"))?;
        let result = &f.x.inner_ret.x.name;
        let src = &params[input].x.name;
        let mut templates = Vec::new();
        for clause in clauses.iter() {
            // Replace entire observations before visiting the read places inside
            // them as scalar terms. Never use a Rust reference as an SMT span.
            let spans = map_expr_visitor(clause, &|e| {
                let Some(q) = surface::query(e) else {
                    if surface::is_observation(e) {
                        return Err(error(
                            &e.span,
                            "unbound observation in the public span postcondition",
                        ));
                    }
                    return Ok(e.clone());
                };
                let surface::Query::Span(arg, target) = q else {
                    return Err(error(
                        &e.span,
                        "this public postcondition supports span observations",
                    ));
                };
                let id = referent(arg, target, src, result)
                    .filter(|v| *v == result || *v == src)
                    .ok_or_else(|| {
                    error(&arg.span, "a public span must name the incoming reference or the result")
                })?;
                Ok(e.new_x(ExprX::Var(id.clone())))
            })?;
            let pure = map_expr_visitor(&spans, &|e| {
                fn place(p: &Place) -> Result<Expr, VirErr> {
                    let x = match &p.x {
                        PlaceX::Local(id) if scalar(&p.typ) => ExprX::Var(id.clone()),
                        PlaceX::Temporary(v) => return Ok(v.clone()),
                        PlaceX::Field(field, base) => {
                            ExprX::UnaryOpr(UnaryOpr::Field(field.clone()), place(base)?)
                        }
                        _ => {
                            return Err(error(
                                &p.span,
                                "this place needs an additional binding in the public loan contract",
                            ));
                        }
                    };
                    Ok(SpannedTyped::new(&p.span, &p.typ, x))
                }
                match &e.x {
                    ExprX::ReadPlace(p, _) => place(p),
                    ExprX::Block(stmts, Some(tail)) if stmts.is_empty() => Ok(tail.clone()),
                    // Mode checking already restricted calls in a postcondition
                    // to spec functions. Preserve the function's visibility.
                    ExprX::Call {
                        target: CallTarget::Fun(CallTargetKind::Static, ..),
                        post_args: None,
                        body: None,
                        ..
                    } => Ok(e.clone()),
                    ExprX::Const(_)
                    | ExprX::Var(_)
                    | ExprX::Logical(..)
                    | ExprX::Binary(..)
                    | ExprX::Unary(..)
                    | ExprX::UnaryOpr(UnaryOpr::Field(_), _)
                    | ExprX::If(_, _, Some(_)) => Ok(e.clone()),
                    _ => {
                        Err(error(&e.span, "unsupported expression in a public span postcondition"))
                    }
                }
            })?;
            crate::ast_visitor::expr_visitor_check(&pure, &mut |_, e| {
                if let ExprX::Var(id) = &e.x {
                    let geometry = (id == src || id == result)
                        && matches!(&*e.typ, TypX::Datatype(Dt::Path(p), ..)
                            if p == &crate::path!(CrateId::Vstd => "loans", "Span"));
                    let value = params.iter().any(|p| {
                        p.x.name == *id
                            && scalar(&p.x.typ)
                            && crate::ast_util::types_equal(&p.x.typ, &e.typ)
                    });
                    if !geometry && !value {
                        return Err(error(
                            &e.span,
                            "unbound value in the public span postcondition",
                        ));
                    }
                }
                Ok(())
            })?;
            templates.push(pure);
        }
        Ok(Self {
            clauses: Arc::new(templates),
            result: result.clone(),
            input,
            formals: params.iter().map(|p| p.x.name.clone()).collect(),
        })
    }

    pub(super) fn instantiate(
        &self,
        model: &physical::Model,
        input: &Expr,
        ret: &Expr,
        scalar_at: impl Fn(usize) -> Option<Expr>,
    ) -> Result<Vec<Expr>, VirErr> {
        self.clauses
            .iter()
            .map(|clause| {
                map_expr_visitor(clause, &|e| {
                    let ExprX::Var(id) = &e.x else { return Ok(e.clone()) };
                    if id == &self.result || id == &self.formals[self.input] {
                        let tag = if id == &self.result { ret } else { input };
                        return Ok(model.call(&e.span, "span_of_tag", vec![tag.clone()]));
                    }
                    self.formals.iter().position(|v| v == id).and_then(&scalar_at).ok_or_else(
                        || {
                            error(
                                &e.span,
                                "cannot bind an operand of the public span postcondition",
                            )
                        },
                    )
                })
            })
            .collect()
    }
}
