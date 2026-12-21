//! Loan postconditions bind incoming reference tags and the reference in
//! the return place. The ordinary value encoding of a shared reference has
//! neither identity. Keep the clauses separate from ordinary value ensures.
use super::*;
use crate::ast_visitor::map_expr_visitor;

/// Split mixed top-level conjunctions so ordinary Verus callers retain the
/// functional conjuncts even when they do not consume the loan contract.
fn take_spatial(clauses: &mut Exprs) -> Exprs {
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
    if !clauses.iter().any(surface::has_observation) {
        return Arc::new(vec![]);
    }
    let (mut value, mut spatial) = (Vec::new(), Vec::new());
    for e in clauses.iter() {
        split(e, &mut value, &mut spatial);
    }
    *clauses = Arc::new(value);
    Arc::new(spatial)
}

pub fn take_spatial_ensures(f: &mut FunctionX) -> Exprs {
    take_spatial(&mut f.ensure.0)
}

/// A shared scalar retag already requires a readable incoming path. Only
/// extract requirements that can be proved from that existing entry rule.
/// Stronger requirements need a separate rule for unverified callers.
pub(super) fn extract_entry(f: &mut Function) -> Result<(), VirErr> {
    let clauses = take_spatial(&mut Arc::make_mut(f).x.require);
    if clauses.is_empty() {
        return Ok(());
    }
    let invalid = |s: &Span| error(s,
        "a loan precondition requires readable(p) on a named shared scalar input of a checked direct scalar function");
    let span = &clauses[0].span;
    if !matches!(f.x.kind, FunctionKind::Static) || f.x.body.is_none()
        || f.x.attrs.is_external_body || !f.x.typ_params.is_empty()
        || !scalar(&f.x.outer_ret.x.typ) || f.x.outer_ret.x.mode != Mode::Exec
    {
        return Err(invalid(span));
    }
    let index = f.x.params.iter().position(|p| shared(&p.x.typ).is_some_and(scalar))
        .ok_or_else(|| invalid(span))?;
    if !f.x.params.iter().enumerate().all(|(i, p)|
        p.x.mode == Mode::Exec && (i == index || scalar(&p.x.typ))) {
        return Err(invalid(span));
    }
    let input = &f.x.params[index].x.name;
    for clause in clauses.iter() {
        surface::positive_clauses(clause)?;
        let Some(surface::Observation::Permission((arg, t), false)) = surface::query(clause)
            else { return Err(invalid(&clause.span)) };
        if referent(arg, t, input, &f.x.inner_ret.x.name) != Some(input) {
            return Err(invalid(&arg.span));
        }
    }
    let attrs = Arc::make_mut(&mut Arc::make_mut(f).x.attrs);
    let sig = attrs.loan_signature.as_mut().ok_or_else(|| invalid(span))?;
    Arc::make_mut(sig).readable_input = Some(index);
    Ok(())
}

#[derive(Clone, Copy)]
enum Endpoint {
    Input(usize),
    Result,
}

pub(super) struct Contract {
    clauses: Exprs,
    // Compiler-only placeholders in the checked formula. Resolve these
    // against the actual Ptr operands, never the source reference values.
    observations: HashMap<VarIdent, surface::Observation<Endpoint>>,
    formals: Vec<VarIdent>,
    input_count: usize,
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
        let sources: Vec<_> =
            params.iter().filter(|p| reference(&p.x.typ)).map(|p| &p.x.name).collect();
        let supported = matches!(f.x.kind, FunctionKind::Static)
            && reference(&f.x.inner_ret.x.typ)
            && f.x.typ_params.is_empty()
            && params
                .iter()
                .all(|p| p.x.mode == Mode::Exec && (reference(&p.x.typ) || scalar(&p.x.typ)));
        if !supported || sources.is_empty() {
            return Err(error(
                &clauses[0].span,
                "a loan postcondition needs a direct function with reference inputs, optional scalars and a reference result",
            ));
        }
        let result = &f.x.inner_ret.x.name;
        let mut templates = Vec::new();
        let observations = std::cell::RefCell::new(HashMap::new());
        for clause in clauses.iter() {
            surface::positive_clauses(clause)?;
            let spans = map_expr_visitor(clause, &|e| {
                // Postorder traversal leaves tag projections for below_tags.
                if surface::tag_projection(e).is_some() {
                    return Ok(e.clone());
                }
                let Some(q) = surface::query(e) else {
                    if surface::is_observation(e) {
                        return Err(error(
                            &e.span,
                            "unbound observation in the public loan postcondition",
                        ));
                    }
                    return Ok(e.clone());
                };
                let bound = q.bind(|(arg, target)| {
                    // Index the reference operands in declaration order. A
                    // lifetime or equal pointee value cannot choose a lender.
                    for (i, src) in sources.iter().enumerate() {
                        match referent(arg, target, src, result) {
                            Some(v) if v == *src => return Ok(Endpoint::Input(i)),
                            Some(v) if v == result => return Ok(Endpoint::Result),
                            _ => {}
                        }
                    }
                    Err(error(
                        &arg.span,
                        "a public loan clause must name an incoming reference or the result",
                    ))
                })?;
                let mut bindings = observations.borrow_mut();
                let key = VarIdent(
                    Arc::new("loan_observation%".into()),
                    VarIdentDisambiguate::VirTemp(bindings.len() as u64),
                );
                bindings.insert(key.clone(), bound);
                Ok(e.new_x(ExprX::Var(key)))
            })?;
            surface::reject_residual(&spans)?;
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
                        Err(error(&e.span, "unsupported expression in a public loan postcondition"))
                    }
                }
            })?;
            crate::ast_visitor::expr_visitor_check(&pure, &mut |_, e| {
                if let ExprX::Var(id) = &e.x {
                    let observation = observations.borrow().contains_key(id);
                    let value = params.iter().any(|p| {
                        p.x.name == *id
                            && scalar(&p.x.typ)
                            && crate::ast_util::types_equal(&p.x.typ, &e.typ)
                    });
                    if !observation && !value {
                        return Err(error(
                            &e.span,
                            "unbound value in the public loan postcondition",
                        ));
                    }
                }
                Ok(())
            })?;
            templates.push(pure);
        }
        Ok(Self {
            clauses: Arc::new(templates),
            observations: observations.into_inner(),
            input_count: sources.len(),
            formals: params.iter().map(|p| p.x.name.clone()).collect(),
        })
    }

    pub(super) fn instantiate(
        &self,
        model: &physical::Model,
        inputs: &[Expr],
        ret: &Expr,
        exit: &Expr,
        scalar_at: impl Fn(usize) -> Option<Expr>,
    ) -> Result<Vec<Expr>, VirErr> {
        if inputs.len() != self.input_count {
            return Err(error(
                &ret.span,
                "missing reference input for the public loan postcondition",
            ));
        }
        self.clauses
            .iter()
            .map(|clause| {
                map_expr_visitor(clause, &|e| {
                    let ExprX::Var(id) = &e.x else { return Ok(e.clone()) };
                    if let Some(q) = self.observations.get(id) {
                        let actual = q.clone().bind(|endpoint| -> Result<Expr, VirErr> {
                            Ok(match endpoint {
                                Endpoint::Input(i) => inputs[i].clone(),
                                Endpoint::Result => ret.clone(),
                            })
                        })?;
                        return Ok(actual.lower(model, &e.span, exit));
                    }
                    self.formals.iter().position(|v| v == id).and_then(&scalar_at).ok_or_else(
                        || {
                            error(
                                &e.span,
                                "cannot bind an operand of the public loan postcondition",
                            )
                        },
                    )
                })
            })
            .collect()
    }
}
