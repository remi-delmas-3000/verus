//! Public effects on a callback and on the function returning it are
//! distinct promises. A provider proves both. An external specification's
//! author assumes responsibility for exactly the clauses they publish.
//!
//! Consume these clauses after mode checking and before exporting ordinary
//! value contracts. No uninterpreted observation may survive into SMT.
use super::*;
use crate::ast_visitor::{expr_visitor_check, expr_visitor_walk, VisitorControlFlow};
use std::sync::LazyLock;

static CALLBACK: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "shared_callback"));
static ARGUMENT: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "returns_argument"));
static ARGUMENT_OR_STATIC: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "returns_argument_or_static"));
static PRESERVES: LazyLock<Fun> =
    LazyLock::new(|| crate::fun!(CrateId::Vstd => "loans"; "preserves_monitor"));

pub(super) fn observation(e: &Expr) -> bool {
    match &e.x {
        ExprX::Call { target: CallTarget::Fun(_, name, ..), .. } | ExprX::ExecFnByName(name) =>
            name == &*CALLBACK || name == &*PRESERVES
                || name == &*ARGUMENT || name == &*ARGUMENT_OR_STATIC,
        _ => false,
    }
}

fn present(e: &Expr) -> bool {
    expr_visitor_check(e, &mut |_, e| if observation(e) { Err(()) } else { Ok(()) }).is_err()
}

fn shared(t: &LoanType) -> bool {
    let LoanType::Callable { binders, inputs, output } = t else { return false };
    matches!(inputs.as_slice(), [p @ LoanType::Reference(LoanLifetime::Bound(0, 0), false, _) ]
        if binders.as_slice() == [0] && p == &**output)
}

fn local(e: &Expr) -> Option<&VarIdent> {
    match &e.x {
        ExprX::Var(id) => Some(id),
        ExprX::ReadPlace(p, _) if let PlaceX::Local(id) = &p.x => Some(id),
        _ => None,
    }
}

fn take_clause(
    f: &Function, e: &Expr, post: bool, out: &mut Vec<Expr>, contract: &mut LoanCallableContract,
) -> Result<(), VirErr> {
    let bad = || error(&e.span,
        "use shared_callback(f) on a named function pointer in requires, shared_callback(result) or preserves_monitor() in ensures, as separate clauses or positive conjuncts");
    if !present(e) {
        out.push(e.clone());
    } else if let ExprX::Logical(LogicalOp::And, a, b)
        | ExprX::Binary(BinaryOp::BoolAndNoSC, a, b) = &e.x
    {
        take_clause(f, a, post, out, contract)?;
        take_clause(f, b, post, out, contract)?;
    } else if let ExprX::Call { target: CallTarget::Fun(_, name, ..), args, .. } = &e.x {
        if name == &*ARGUMENT || name == &*ARGUMENT_OR_STATIC {
            let valid = if let ([result, input], [param]) = (args.as_slice(), f.x.params.as_slice())
                && let TypX::Decorate(TypDecoration::Ref, _, t) = &*param.x.typ
            {
                let r = &f.x.inner_ret.x.name;
                let x = &param.x.name;
                post && f.x.body.is_some() && !f.x.attrs.is_external_body
                    && public_spans::referent(result, t, x, r) == Some(r)
                    && public_spans::referent(input, t, x, r) == Some(x)
            } else { false };
            if !valid || contract.shared_return.is_some() {
                return Err(error(&e.span,
                    "use a single returns_argument(result, input) or returns_argument_or_static(result, input) postcondition on a checked provider with one shared input"));
            }
            contract.shared_return = Some(if name == &*ARGUMENT {
                LoanSharedReturn::Argument
            } else {
                LoanSharedReturn::ArgumentOrStatic
            });
        } else if name == &*PRESERVES && post && args.is_empty() {
            contract.preserves = true;
        } else if name == &*CALLBACK && let [arg] = args.as_slice() && let Some(v) = local(arg) {
            let sig = f.x.attrs.loan_signature.as_ref().ok_or_else(bad)?;
            let supported = if post && v == &f.x.inner_ret.x.name {
                contract.result = true;
                shared(&sig.output)
            } else if !post && let Some(i) = f.x.params.iter().position(|p| &p.x.name == v) {
                if !contract.arguments.contains(&i) { contract.arguments.push(i); }
                sig.inputs.get(i).is_some_and(shared)
            } else { return Err(bad()); };
            if !supported {
                return Err(error(&arg.span,
                    "shared_callback needs a for<'a> fn(&'a T) -> &'a T pointer with the same lifetime and referent"));
            }
        } else { return Err(bad()); }
    } else { return Err(bad()); }
    Ok(())
}

/// A declaration is kept distinct from a successfully exported proof.
/// The declaration alone grants no additional rights to a checked caller.
pub(super) fn extract(f: &mut Function) -> Result<(), VirErr> {
    if !f.x.require.iter().chain(f.x.ensure.0.iter()).any(present) { return Ok(()); }
    if !matches!(f.x.kind, FunctionKind::Static) || f.x.mode != Mode::Exec {
        return Err(error(&f.span, "a callback loan contract needs an executable free function"));
    }
    let mut contract = LoanCallableContract { shared_return: None, arguments: vec![], result: false, preserves: false };
    let (mut require, mut ensure) = (Vec::new(), Vec::new());
    for e in f.x.require.iter() { take_clause(f, e, false, &mut require, &mut contract)?; }
    for e in f.x.ensure.0.iter() { take_clause(f, e, true, &mut ensure, &mut contract)?; }
    let function = &mut Arc::make_mut(f).x;
    function.require = Arc::new(require);
    function.ensure.0 = Arc::new(ensure);
    let attrs = Arc::make_mut(&mut function.attrs);
    let Some(sig) = &mut attrs.loan_signature else {
        return Err(error(&f.span, "missing source signature for the callback loan contract"));
    };
    let sig = Arc::make_mut(sig);
    if attrs.is_external_body && contract.preserves {
        if matches!(&sig.output, LoanType::Callable { .. }) && !contract.result {
            return Err(error(&f.span,
                "preserves_monitor() describes the getter. Also specify shared_callback(result) to justify calls through its return value"));
        }
        sig.monitor_preservation = LoanMonitorPreservation::TrustedExternal;
    }
    sig.callable = Some(Arc::new(contract));
    Ok(())
}

pub(super) fn validate(f: &Function, model: &physical::Model) -> Result<(), VirErr> {
    let Some(c) = f.x.attrs.loan_signature.as_ref().and_then(|s| s.callable.as_ref()) else {
        return Ok(());
    };
    if c.arguments.iter().any(|&i| f.x.params.get(i).and_then(|p| model.handle_interface(&p.x.typ)).is_none())
        || c.result && model.handle_interface(&f.x.outer_ret.x.typ).is_none() {
        return Err(error(&f.span, "shared_callback needs a frozen, nonempty referent of known width"));
    }
    if (c.preserves || c.result) && !physical::value_signature(f) {
        return Err(error(&f.span, "this monitor preservation contract needs by-value scalar parameters and a scalar or shared callback result"));
    }
    if f.x.attrs.is_external_body && c.result && !c.preserves {
        return Err(error(&f.span,
            "shared_callback(result) describes the returned pointer. The external getter also needs a monitor effect such as preserves_monitor()"));
    }
    Ok(())
}

/// Use the independently instrumented body, never the declared origin, to
/// instantiate exactly the same joint effect used for pointer conversions.
pub(super) fn return_refinement(
    f: &Function, status: &PhysicalCoverage, model: &physical::Model,
) -> Result<Option<Expr>, VirErr> {
    let Some(contract) = f.x.attrs.loan_signature.as_ref()
        .and_then(|s| s.callable.as_ref()).and_then(|c| c.shared_return.as_ref())
    else { return Ok(None) };
    let unsupported = || error(&f.span,
        "loan check: the provider must establish a shared argument or immutable static return effect of known width");
    let width = model.pointer_interface(&f.x.params[0].x.typ, &f.x.outer_ret.x.typ)
        .ok_or_else(unsupported)?;
    let effect = status.scalar_effect().ok_or_else(unsupported)?;
    let proof = model.interface_refinement(&f.span, &effect, width).ok_or_else(unsupported)?;
    if matches!(contract, LoanSharedReturn::Argument)
        && !matches!(effect.access, ScalarLoanAccess::SharedReturnCopy
            | ScalarLoanAccess::GenericArgumentReturn { mutable: false, .. })
    {
        return Err(error(&f.span,
            "loan check: returns_argument requires the input origin, but this provider returns an immutable static"));
    }
    Ok(Some(proof))
}

pub(super) fn check_body(
    f: &Function, body: &Expr, status: &PhysicalCoverage, model: &physical::Model, sites: &mut Vec<LoanSite>,
) -> Result<(), VirErr> {
    if let Some(c) = f.x.attrs.loan_signature.as_ref().and_then(|s| s.callable.as_ref()) {
        if (c.preserves || c.result) && !matches!(status, PhysicalCoverage::ValueCalleePreservesMonitor) {
            return Err(error(&f.span, format!("loan check: cannot prove the declared monitor and callback postconditions. {}", status.reason())));
        }
        if !c.arguments.is_empty() && !status.instruments() {
            return Err(error(&f.span, format!("loan check: cannot check the declared callback use. {}", status.reason())));
        }
    }
    if model.getters.is_empty() { return Ok(()); }
    let mut missing = None;
    expr_visitor_walk(body, &mut |e| {
        if let ExprX::Call { target: CallTarget::Fun(CallTargetKind::Static, name, ..), .. } = &e.x
            && let Some(trusted) = model.getters.get(name)
        {
            let provider = crate::ast_util::fun_as_friendly_rust_name(name);
            if !model.preserving.contains(name) {
                missing = Some(error(&e.span, format!(
                    "loan check: `{provider}` has no established monitor and callback contract. Verify its body or declare preserves_monitor() and shared_callback(result) on its external specification")));
                return VisitorControlFlow::Stop(());
            }
            sites.push(LoanSite::new("callback_result", &e.span, vec![provider], vec![],
                if *trusted { "trusted_callback_result" } else { "checked_callback_result" }));
        }
        VisitorControlFlow::Recurse
    });
    if let Some(err) = missing { return Err(err); }
    Ok(())
}
