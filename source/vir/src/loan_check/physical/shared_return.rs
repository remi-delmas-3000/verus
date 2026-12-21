//! Check returned reference origins in the callee and retag delivery in the caller.
use super::*;

#[derive(Clone)]
pub(super) struct Names {
    copy: Expr,
    origin: OriginNames,
}

#[derive(Clone)]
enum OriginNames {
    Argument,
    MutableArgument { reborrow: Expr },
    Field { borrow: Expr, adjustment: Option<Expr>, offset: Expr, width: usize },
    Stored { tag: Expr, slot: Arc<StoredLoanField> },
    Static { root: Expr, width: usize, materialized: Expr, reborrow: Expr },
    MutablePaths { path: BoundPath, names: Vec<Expr>, width: usize },
}

#[derive(Clone)]
enum BoundPath {
    Field { offset: usize, borrows: usize },
    If { guard: Expr, yes: Box<BoundPath>, no: Box<BoundPath> },
}

impl BoundPath {
    fn bind(path: &MutableReturnPath, arg: &impl Fn(usize) -> Option<Expr>) -> Option<(Self, usize)> {
        Some(match path {
            MutableReturnPath::Field { offset, borrows } if *borrows > 0 =>
                (Self::Field { offset: *offset, borrows: *borrows }, *borrows),
            MutableReturnPath::Field { .. } => return None,
            MutableReturnPath::If { parameter, yes, no } => {
                let guard = arg(*parameter)?;
                if !matches!(&*guard.typ, TypX::Bool) { return None; }
                let (yes, y) = Self::bind(yes, arg)?;
                let (no, n) = Self::bind(no, arg)?;
                (Self::If { guard, yes: Box::new(yes), no: Box::new(no) }, y.max(n))
            }
        })
    }

    fn select(&self, leaf: &impl Fn(usize, usize) -> Expr) -> Expr {
        match self {
            Self::Field { offset, borrows } => leaf(*offset, *borrows),
            Self::If { guard, yes, no } => {
                let yes = yes.select(leaf);
                yes.new_x(ExprX::If(guard.clone(), yes.clone(), Some(no.select(leaf))))
            }
        }
    }
}

pub(super) fn fits_mutable_choice(f: &Function, effect: &ScalarLoanEffect, path: &MutableReturnPath, width: usize) -> bool {
    fn fits(path: &MutableReturnPath, f: &Function, width: usize, size: usize) -> bool {
        match path {
            MutableReturnPath::Field { offset, borrows } =>
                *borrows > 0 && offset.checked_add(width).is_some_and(|end| end <= size),
            MutableReturnPath::If { parameter, yes, no } =>
                f.x.params.get(*parameter).is_some_and(|p| p.x.mode == Mode::Exec && matches!(&*p.x.typ, TypX::Bool))
                && fits(yes, f, width, size) && fits(no, f, width, size),
        }
    }
    let Some(sig) = &f.x.attrs.loan_signature else { return false };
    let Some(LoanType::Reference(from, true, _)) = sig.inputs.get(effect.parameter) else { return false };
    matches!(&sig.output, LoanType::Reference(to, true, _) if from == to && !matches!(to, LoanLifetime::Unrepresented))
        && matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(ty) if size(ty) == Some(width))
        && f.x.params.iter().enumerate().all(|(i, p)| p.x.mode == Mode::Exec
            && (i == effect.parameter || matches!(&*p.x.typ, TypX::Int(_) | TypX::Bool)))
        && fits(path, f, width, effect.width)
}

fn offset_expr(s: &Span, choice: &LoanFieldOffset, args: &impl Fn(usize) -> Option<Expr>) -> Option<Expr> {
    Some(match choice {
        LoanFieldOffset::Fixed(n) => integer(s, *n),
        LoanFieldOffset::If { parameter, field, yes, no } => {
            let arg = args(*parameter)?;
            let guard = match field {
                None => arg.clone(),
                Some(field) => SpannedTyped::new(
                    s,
                    &bool_typ(),
                    ExprX::UnaryOpr(UnaryOpr::Field(field.clone()), arg.clone()),
                ),
            };
            let yes = offset_expr(s, yes, args)?;
            let no = offset_expr(s, no, args)?;
            yes.new_x(ExprX::If(guard, yes.clone(), Some(no)))
        }
    })
}

impl Names {
    pub(super) fn new(
        s: &Span,
        model: &Model,
        access: &ScalarLoanAccess,
        args: impl Fn(usize) -> Option<Expr>,
        stored_tag: Option<Expr>,
        mut fresh: impl FnMut(&str) -> Expr,
    ) -> Option<Self> {
        let origin = match access {
            ScalarLoanAccess::GenericArgumentReturn { mutable: false, .. } | ScalarLoanAccess::SharedReturnCopy => OriginNames::Argument,
            ScalarLoanAccess::GenericArgumentReturn { mutable: true, .. } | ScalarLoanAccess::MutableReturnArgument => OriginNames::MutableArgument { reborrow: fresh("loan_reborrow_name%") },
            ScalarLoanAccess::SharedReturnStored(slot) => OriginNames::Stored {
                tag: stored_tag?, slot: slot.clone(),
            },
            ScalarLoanAccess::SharedReturnField { offset, field_width, .. }
            | ScalarLoanAccess::MutableReturnField { offset, field_width, .. } => OriginNames::Field {
                borrow: fresh("loan_field_name%"),
                adjustment: matches!(access, ScalarLoanAccess::MutableReturnField { .. })
                    .then(|| fresh("loan_adjusted_field_name%")),
                offset: integer(s, *offset), width: *field_width,
            },
            ScalarLoanAccess::SharedReturnChoice { offset, field_width, .. } => OriginNames::Field {
                borrow: fresh("loan_field_name%"), adjustment: None,
                offset: offset_expr(s, offset, &args)?, width: *field_width,
            },
            ScalarLoanAccess::MutableReturnChoice { path, field_width, .. } => {
                let (path, max_depth) = BoundPath::bind(path, &args)?;
                let names = (0..max_depth).map(|i| fresh(&format!("loan_path_name%{i}"))).collect();
                OriginNames::MutablePaths { path, names, width: *field_width }
            }
            ScalarLoanAccess::SharedReturnStatic(global) => OriginNames::Static {
                root: model.static_name(s, global), width: global.width,
                materialized: fresh("loan_static_constant%"), reborrow: fresh("loan_static_reborrow%"),
            },
            _ => return None,
        };
        Some(Self { copy: fresh("loan_result_name%"), origin })
    }

    fn extend(&self, s: &Span, args: &mut Vec<Expr>) {
        match &self.origin {
            OriginNames::Argument => args.push(self.copy.clone()),
            OriginNames::MutablePaths { .. } => unreachable!("path operands are evaluated on the selected branch"),
            OriginNames::MutableArgument { reborrow } => args.extend([reborrow.clone(), self.copy.clone()]),
            OriginNames::Field { borrow, adjustment, offset, width } => {
                args.push(borrow.clone());
                args.extend(adjustment.iter().cloned());
                args.extend([self.copy.clone(), offset.clone(), integer(s, *width)]);
            }
            OriginNames::Stored { tag, slot } => {
                args.extend([self.copy.clone(), tag.clone(), integer(s, slot.offset),
                    integer(s, slot.slot_width), integer(s, slot.referent_width)]);
            }
            OriginNames::Static { root, width, materialized, reborrow } => {
                args.extend([root.clone(), integer(s, *width), materialized.clone(),
                    reborrow.clone(), self.copy.clone()]);
            }
        }
    }

    fn operations(&self) -> (&'static str, &'static str, &'static str) {
        match &self.origin {
            OriginNames::MutablePaths { .. } => unreachable!("path contract uses the selected reborrow chain"),
            OriginNames::MutableArgument { .. } => ("mut_return_entry", "mut_return_tag", "mut_return_exit"),
            OriginNames::Argument => ("shared_return_entry", "shared_return_tag", "shared_return_exit"),
            OriginNames::Stored { .. } => ("shared_stored_entry", "shared_stored_tag", "shared_stored_exit"),
            OriginNames::Static { .. } => ("shared_static_entry", "shared_static_tag", "shared_static_exit"),
            OriginNames::Field { adjustment: Some(_), .. } => ("mut_field_entry", "mut_field_tag", "mut_field_exit"),
            OriginNames::Field { .. } => ("shared_field_entry", "shared_field_tag", "shared_field_exit"),
        }
    }

    pub(super) fn entry(&self, s: &Span, model: &Model, mut args: Vec<Expr>, size: usize) -> Expr {
        if let OriginNames::MutablePaths { path, names, width } = &self.origin {
            let initial = args[0].clone();
            let outer = args[2].clone();
            args.push(mk_bool(s, false));
            let domain = model.call(s, "mut_scalar_entry", args);
            return path.select(&|offset, count| {
                let mut tests = vec![domain.clone(), mk_bool(s, offset.checked_add(*width).is_some_and(|end| end <= size))];
                let mut previous = vec![&outer];
                for name in names[..count].iter().chain([&self.copy]) {
                    tests.push(model.call(s, "fresh_ok", vec![initial.clone(), name.clone()]));
                    for old in &previous {
                        let eq = mk_eq(s, old, name);
                        tests.push(eq.new_x(ExprX::Unary(UnaryOp::Not, eq.clone())));
                    }
                    previous.push(name);
                }
                tests.into_iter().reduce(|a, b| a.new_x(ExprX::Logical(LogicalOp::And, a.clone(), b))).unwrap()
            });
        }
        self.extend(s, &mut args);
        model.call(s, self.operations().0, args)
    }

    pub(super) fn loop_result(&self, s: &Span, model: &Model, mut args: Vec<Expr>) -> (Expr, Expr) {
        if !matches!(&self.origin, OriginNames::Argument) {
            return self.result(s, model, args);
        }
        self.extend(s, &mut args);
        (model.call(s, "copy_return_tag", args.clone()), model.call(s, "checked_copy_exit", args))
    }

    pub(super) fn result(&self, s: &Span, model: &Model, mut args: Vec<Expr>) -> (Expr, Expr) {
        if let OriginNames::MutablePaths { path, names, width } = &self.origin {
            let trace = path.select(&|offset, count| {
                let mut start = args.clone();
                start.extend([integer(s, offset), integer(s, *width)]);
                let mut trace = model.call(s, "mut_path_start", start);
                for name in names[..count].iter().chain([&self.copy]) {
                    trace = model.call(s, "mut_path_step", vec![trace, name.clone()]);
                }
                trace
            });
            return (model.call(s, "mut_path_tag", vec![trace.clone()]),
                    model.call(s, "mut_path_exit", vec![trace, args[2].clone()]));
        }
        self.extend(s, &mut args);
        let (_, tag, exit) = self.operations();
        (model.call(s, tag, args.clone()), model.call(s, exit, args))
    }
}

pub(super) struct Plan {
    body: ReturnPath,
    access: ScalarLoanAccess,
}

enum ReturnPath {
    Leaf { value: Expr, field: Option<Place> },
    Stored { value: Expr, place: Place },
    Static { value: Expr, materialized: Span, reborrow: Span },
    MutableArgument { value: Expr, reborrow: Span, transfer: Span },
    MutableField { value: Expr, field: Place, borrows: Vec<Span>, transfer: Span },
    Branch { condition: Expr, yes: Box<ReturnPath>, no: Box<ReturnPath> },
}

impl Plan {
    pub(super) fn access(&self) -> ScalarLoanAccess {
        self.access.clone()
    }

    pub(super) fn coverage(&self, parameter: usize, width: usize) -> PhysicalCoverage {
        match &self.access {
            ScalarLoanAccess::GenericArgumentReturn { type_parameter, mutable } =>
                PhysicalCoverage::GenericArgumentReturnInstrumented { parameter, type_parameter: *type_parameter, mutable: *mutable },
            ScalarLoanAccess::SharedReturnField { offset, field_width, layouts } => {
                PhysicalCoverage::SharedFieldReturnInstrumented {
                    parameter,
                    width,
                    offset: *offset,
                    field_width: *field_width,
                    layouts: layouts.clone(),
                }
            }
            ScalarLoanAccess::MutableReturnField { offset, field_width, layouts } => {
                PhysicalCoverage::MutableFieldReturnInstrumented {
                    parameter, width, offset: *offset, field_width: *field_width, layouts: layouts.clone(),
                }
            }
            ScalarLoanAccess::MutableReturnChoice { path, field_width, layouts } => {
                PhysicalCoverage::ConditionalMutableFieldReturnInstrumented {
                    parameter, width, path: path.clone(), field_width: *field_width, layouts: layouts.clone(),
                }
            }
            ScalarLoanAccess::SharedReturnChoice { offset, field_width, layouts } => {
                PhysicalCoverage::ConditionalFieldReturnInstrumented {
                    parameter,
                    width,
                    offset: offset.clone(),
                    field_width: *field_width,
                    layouts: layouts.clone(),
                }
            }
            ScalarLoanAccess::SharedReturnStored(slot) => {
                PhysicalCoverage::SharedStoredReturnInstrumented {
                    parameter,
                    width,
                    slot: slot.clone(),
                }
            }
            ScalarLoanAccess::SharedReturnStatic(global) => {
                PhysicalCoverage::SharedStaticReturnInstrumented { parameter, width, global: global.clone() }
            }
            ScalarLoanAccess::MutableReturnArgument => PhysicalCoverage::MutableArgumentReturnInstrumented { parameter, width },
            ScalarLoanAccess::SharedReturnCopy => {
                PhysicalCoverage::SharedScalarReturnInstrumented { parameter, width }
            }
            _ => unreachable!("return plan has a reference effect"),
        }
    }
}

fn offset_of_effect(effect: ScalarLoanAccess) -> Option<(Arc<LoanFieldOffset>, usize)> {
    match effect {
        ScalarLoanAccess::SharedReturnField { offset, field_width, .. } => {
            Some((Arc::new(LoanFieldOffset::Fixed(offset)), field_width))
        }
        ScalarLoanAccess::SharedReturnChoice { offset, field_width, .. } => {
            Some((offset, field_width))
        }
        _ => None,
    }
}

// Keep the resolved Rust field place for the actual body check. Independently
// accumulate its byte offset to describe the contract that will be exported.
fn field_offset(
    place: &Place,
    root: &VarIdent,
    model: &Model,
    layouts: &mut BTreeSet<Dt>,
) -> Option<(usize, usize)> {
    let PlaceX::Field(f, base) = &place.x else { return None };
    let layout = model.frozen_layouts.get(&f.datatype)?;
    layouts.insert(f.datatype.clone());
    let (_, offset, width) = layout.fields.iter().find(|(name, ..)| name == &f.field)?;
    let offset = usize::try_from(*offset).ok()?;
    let width = usize::try_from(*width).ok()?;
    let base_offset = match &base.x {
        PlaceX::DerefMut(p) | PlaceX::DerefValue(ValueDeref::Shared, _, p) if matches!(&p.x, PlaceX::Local(v) if v == root) => {
            0
        }
        PlaceX::Field(..) => field_offset(base, root, model, layouts)?.0,
        _ => return None,
    };
    Some((base_offset.checked_add(offset)?, width))
}

pub(super) fn plan(
    f: &Function,
    index: usize,
    p: &Param,
    body: &Expr,
    info: &ResolutionInfo,
    model: &Model,
) -> Option<Plan> {
    let generic = generic_reference_parameter(f).map(|(_, t, _)| t);
    let sig = f.x.attrs.loan_signature.as_ref()?;
    if let (Some(LoanType::Reference(from, true, _)), LoanType::Reference(to, true, _)) =
        (sig.inputs.get(index), &sig.output)
    {
        if (generic.is_none() && !f.x.typ_params.is_empty()) || f.x.outer_ret.x.mode != Mode::Exec || from != to
            || matches!(from, LoanLifetime::Unrepresented)
            || !matches!(&*f.x.outer_ret.x.typ, TypX::MutRef(t) if generic.is_some() || size(t).is_some()) {
            return None;
        }
        let mut value = body;
        let mut wrappers = Vec::new();
        while let ExprX::Block(stmts, Some(tail)) = &value.x {
            if !stmts.is_empty() { return None; }
            wrappers.push(elided(value, info)?);
            value = tail;
        }
        // The outermost forwarded reborrow transfers the chosen reference
        // into the return place. It has its own loan and source operation.
        if wrappers.first().is_none_or(|outer| outer.is_empty()) { return None; }
        let mut borrow = value;
        while let ExprX::EvalAndResolve(operand, _) = &borrow.x { borrow = operand; }
        if let ExprX::BorrowMut(field) = &borrow.x
            && let PlaceX::DerefMut(root) = &field.x
            && matches!(&root.x, PlaceX::Local(v) if v == &p.x.name)
            && crate::ast_util::types_equal(&p.x.typ, &f.x.outer_ret.x.typ)
            && elided(borrow, info)?.is_empty()
            && wrappers.iter().map(|w| w.len()).sum::<usize>() == 1
        {
            return Some(Plan { body: ReturnPath::MutableArgument {
                value: value.clone(), reborrow: borrow.span.clone(), transfer: wrappers[0][0].clone(),
            }, access: if let Some(type_parameter) = generic { ScalarLoanAccess::GenericArgumentReturn { type_parameter, mutable: true } } else { ScalarLoanAccess::MutableReturnArgument } });
        }
        if generic.is_some() { return None; }
        let mut layouts = BTreeSet::new();
        let (path, public, field_width) = mutable_field_path(f, p, body, info, model, &[], &mut layouts)?;
        let layouts = Arc::new(layouts.into_iter().collect());
        let access = match public {
            MutableReturnPath::Field { offset, borrows: 2 } =>
                ScalarLoanAccess::MutableReturnField { offset, field_width, layouts },
            path => ScalarLoanAccess::MutableReturnChoice { path: Arc::new(path), field_width, layouts },
        };
        return Some(Plan { body: path, access });
    }
    if let Some(type_parameter) = generic {
        let mut plan = return_path(f, p, body, info, model)?;
        if plan.access != ScalarLoanAccess::SharedReturnCopy { return None; }
        plan.access = ScalarLoanAccess::GenericArgumentReturn { type_parameter, mutable: false };
        return Some(plan);
    }
    if !f.x.typ_params.is_empty()
        || f.x.outer_ret.x.mode != Mode::Exec
        || !matches!(&*f.x.outer_ret.x.typ, TypX::Decorate(TypDecoration::Ref, _, t)
            if matches!(&**t, TypX::Int(_) | TypX::Bool))
    {
        return None;
    }
    let (Some(LoanType::Reference(from, false, _)), LoanType::Reference(to, false, _)) =
        (sig.inputs.get(index), &sig.output)
    else {
        return None;
    };
    if matches!(from, LoanLifetime::Unrepresented) || from != to {
        return None;
    }
    return_path(f, p, body, info, model)
}

pub(super) fn elided<'a>(expr: &Expr, info: &'a ResolutionInfo) -> Option<&'a [Span]> {
    match info.elided_mut_borrows.get(&expr.span.id) {
        None => Some(&[]),
        Some(crate::resolution_inference::ElidedMutBorrows::SamePlace(v)) => Some(v),
        Some(crate::resolution_inference::ElidedMutBorrows::NeedsLowering) => None,
    }
}

/// An adjustment on a block or conditional takes effect after its selected
/// operand. The ancestor slice therefore follows the local adjustments.
fn mutable_field_path(
    f: &Function, p: &Param, e: &Expr, info: &ResolutionInfo, model: &Model,
    after: &[Span], layouts: &mut BTreeSet<Dt>,
) -> Option<(ReturnPath, MutableReturnPath, usize)> {
    match &e.x {
        ExprX::Block(stmts, Some(tail)) if stmts.is_empty() => {
            let mut suffix = elided(e, info)?.to_vec();
            suffix.extend_from_slice(after);
            mutable_field_path(f, p, tail, info, model, &suffix, layouts)
        }
        ExprX::If(guard, yes, Some(no)) => {
            let ExprX::ReadPlace(place, mode) = &guard.x else { return None };
            let PlaceX::Local(binding) = &place.x else { return None };
            if !matches!(info.read_kind_finals.get(&mode.id), Some(ReadKind::Copy))
                || !matches!(&*place.typ, TypX::Bool) { return None; }
            let parameter = f.x.params.iter().position(|q| &q.x.name == binding)?;
            let mut suffix = elided(e, info)?.to_vec();
            suffix.extend_from_slice(after);
            let (yes_body, yes_path, width) = mutable_field_path(f, p, yes, info, model, &suffix, layouts)?;
            let (no_body, no_path, no_width) = mutable_field_path(f, p, no, info, model, &suffix, layouts)?;
            if width != no_width { return None; }
            Some((ReturnPath::Branch { condition: guard.clone(), yes: Box::new(yes_body), no: Box::new(no_body) },
                  MutableReturnPath::If { parameter, yes: Arc::new(yes_path), no: Arc::new(no_path) }, width))
        }
        _ => {
            let mut expr = e;
            while let ExprX::EvalAndResolve(operand, _) = &expr.x { expr = operand; }
            let ExprX::BorrowMut(field) = &expr.x else { return None };
            let (offset, width) = field_offset(field, &p.x.name, model, layouts)?;
            let mut borrows = elided(expr, info)?.to_vec();
            borrows.push(expr.span.clone());
            borrows.extend_from_slice(after);
            let transfer = borrows.pop()?;
            let path = MutableReturnPath::Field { offset, borrows: borrows.len() };
            Some((ReturnPath::MutableField { value: e.clone(), field: field.clone(), borrows, transfer }, path, width))
        }
    }
}

fn return_path(
    f: &Function,
    p: &Param,
    body: &Expr,
    info: &ResolutionInfo,
    model: &Model,
) -> Option<Plan> {
    let mut result = body;
    while let ExprX::Block(stmts, Some(tail)) = &result.x {
        if !stmts.is_empty() {
            return None;
        }
        result = tail;
    }
    if let ExprX::If(cond, yes, Some(no)) = &result.x {
        let ExprX::ReadPlace(guard, k) = &cond.x else { return None };
        if !matches!(info.read_kind_finals.get(&k.id), Some(ReadKind::Copy))
            || !matches!(&*guard.typ, TypX::Bool)
        {
            return None;
        }
        let (binding, field) = match &guard.x {
            PlaceX::Local(v) => (v, None),
            PlaceX::Field(opr, base)
                if model
                    .public_bool_fields
                    .contains(&(opr.datatype.clone(), opr.field.clone())) =>
            {
                let PlaceX::DerefValue(ValueDeref::Shared, _, src) = &base.x else { return None };
                let PlaceX::Local(v) = &src.x else { return None };
                if v != &p.x.name {
                    return None;
                }
                (v, Some(opr.clone()))
            }
            _ => return None,
        };
        let parameter = f.x.params.iter().position(|arg| &arg.x.name == binding)?;
        let yes = return_path(f, p, yes, info, model)?;
        let no = return_path(f, p, no, info, model)?;
        let layouts: BTreeSet<_> =
            yes.access.return_layouts().iter().chain(no.access.return_layouts()).cloned().collect();
        let (yes_offset, field_width) = offset_of_effect(yes.access)?;
        let (no_offset, no_width) = offset_of_effect(no.access)?;
        if field_width != no_width {
            return None;
        }
        let offset =
            Arc::new(LoanFieldOffset::If { parameter, field, yes: yes_offset, no: no_offset });
        return Some(Plan {
            body: ReturnPath::Branch {
                condition: cond.clone(),
                yes: Box::new(yes.body),
                no: Box::new(no.body),
            },
            access: ScalarLoanAccess::SharedReturnChoice {
                offset,
                field_width,
                layouts: Arc::new(layouts.into_iter().collect()),
            },
        });
    }
    let ExprX::ReadPlace(place, k) = &result.x else { return None };
    match info.read_kind_finals.get(&k.id)? {
        ReadKind::Copy
            if matches!(&place.x, PlaceX::Local(v) if v == &p.x.name)
                && crate::ast_util::types_equal(&p.x.typ, &f.x.outer_ret.x.typ) =>
        {
            Some(Plan {
                body: ReturnPath::Leaf { value: result.clone(), field: None },
                access: ScalarLoanAccess::SharedReturnCopy,
            })
        }
        ReadKind::ImmutBor => {
            let PlaceX::DerefValue(ValueDeref::Shared, _, tmp) = &place.x else { return None };
            if let PlaceX::Field(fld, base) = &tmp.x
                && let PlaceX::DerefValue(ValueDeref::Shared, _, root) = &base.x
                && matches!(&root.x, PlaceX::Local(id) if id == &p.x.name)
                && let TypX::Decorate(TypDecoration::Ref, _, scalar) = &*tmp.typ
                && matches!(&**scalar, TypX::Int(_) | TypX::Bool)
            {
                let (offset, slot_width) =
                    field_offset(tmp, &p.x.name, model, &mut BTreeSet::new())?;
                let slot = Arc::new(StoredLoanField {
                    datatype: fld.datatype.clone(),
                    field: fld.field.clone(),
                    offset,
                    slot_width,
                    referent_width: size(scalar)?,
                });
                return Some(Plan {
                    body: ReturnPath::Stored { value: result.clone(), place: tmp.clone() },
                    access: ScalarLoanAccess::SharedReturnStored(slot),
                });
            }
            let PlaceX::Temporary(expr) = &tmp.x else { return None };
            let ExprX::ReadPlace(field, mode) = &expr.x else { return None };
            if !matches!(info.read_kind_finals.get(&mode.id), Some(ReadKind::ImmutBor))
                || !matches!(&*field.typ, TypX::Int(_) | TypX::Bool)
            {
                return None;
            }
            if let PlaceX::Temporary(constant) = &field.x
                && matches!(&constant.x, ExprX::Const(Constant::Int(_) | Constant::Bool(_)))
                && let Some((crate_id, item)) = f.x.attrs.loan_static_id
                && let Some(width) = size(&field.typ) {
                // The literal is the sole tail of a checked, non-generic
                // scalar return path. The two actual shared borrows remain
                // distinct from the transfer to the return place.
                return Some(Plan {
                    body: ReturnPath::Static { value: result.clone(), materialized: constant.span.clone(),
                        reborrow: expr.span.clone() },
                    access: ScalarLoanAccess::SharedReturnStatic(Arc::new(LoanStatic {
                        promoted: true, crate_id, item, width,
                    })),
                });
            }
            if let PlaceX::Temporary(constant) = &field.x
                && let ExprX::StaticVar(item) = &constant.x
                && let Some(global) = model.statics.get(item)
                && size(&field.typ) == Some(global.width)
            {
                return Some(Plan {
                    body: ReturnPath::Static { value: result.clone(), materialized: constant.span.clone(),
                        reborrow: expr.span.clone() },
                    access: ScalarLoanAccess::SharedReturnStatic(global.clone()),
                });
            }
            let mut layouts = BTreeSet::new();
            let (offset, width) = field_offset(field, &p.x.name, model, &mut layouts)?;
            Some(Plan {
                body: ReturnPath::Leaf { value: result.clone(), field: Some(field.clone()) },
                access: ScalarLoanAccess::SharedReturnField {
                    offset,
                    field_width: width,
                    layouts: Arc::new(layouts.into_iter().collect()),
                },
            })
        }
        _ => None,
    }
}

pub(super) fn finish(
    frame: &mut Frame,
    f: &Function,
    body: &Expr,
    plan: Plan,
    steps: Vec<Stmt>,
) -> Result<Expr, PhysicalCoverage> {
    Ok(mk_block(&body.span, steps, Some(finish_path(frame, f, plan.body)?)))
}

fn finish_path(frame: &mut Frame, f: &Function, path: ReturnPath) -> Result<Expr, PhysicalCoverage> {
    let argument_reborrow = match &path {
        ReturnPath::MutableArgument { reborrow, .. } => Some(reborrow.clone()),
        _ => None,
    };
    let transfer = match &path {
        ReturnPath::MutableArgument { transfer, .. } | ReturnPath::MutableField { transfer, .. } => Some(transfer.clone()),
        _ => None,
    };
    let (body, field, stored, mutable_spans, static_spans) = match path {
        ReturnPath::Branch { condition, yes, no } => {
            let guard = frame.expr(&condition).ok_or_else(|| {
                PhysicalCoverage::UnsupportedBody { span: condition.span.as_string.to_string() }
            })?;
            let yes = finish_path(frame, f, *yes)?;
            let no = finish_path(frame, f, *no)?;
            return Ok(SpannedTyped::new(
                &condition.span,
                &yes.typ,
                ExprX::If(guard, yes.clone(), Some(no)),
            ));
        }
        ReturnPath::MutableArgument { value, .. } => (value, None, None, None, None),
        ReturnPath::Leaf { value, field } => (value, field, None, None, None),
        ReturnPath::Stored { value, place } => (value, None, Some(place), None, None),
        ReturnPath::MutableField { value, field, borrows, .. } =>
            (value, Some(field), None, Some(borrows), None),
        ReturnPath::Static { value, materialized, reborrow } =>
            (value, None, None, None, Some((materialized, reborrow))),
    };
    let mut steps = Vec::new();
    let s = &body.span;
    let input = frame.input.as_ref().expect("protected result parameter");
    let arg = frame.tag(s, &input.param).expect("protected parameter tag");
    let names = input.return_names.clone().expect("return loan names");
    let protector = input.name.clone();
    let caller_tag = input.parent.clone();
    let args = vec![input.entry.clone(), input.parent.clone(), protector.clone()];

    let parent = if let Some(place) = stored {
        let read = frame.access(&place, false).ok_or_else(|| {
            PhysicalCoverage::UnsupportedBody { span: place.span.as_string.to_string() }
        })?;
        steps.extend(read);
        let OriginNames::Stored { tag, .. } = &names.origin else { unreachable!() };
        tag.clone()
    } else if let OriginNames::MutableArgument { reborrow } = &names.origin {
        let span = argument_reborrow.as_ref().expect("mutable argument reborrow");
        let id = frame.temp("loan_return_operand%");
        frame.retag_named(span, arg.clone(), &id, reborrow.clone(), true, &mut steps);
        frame.tag(span, &id).expect("mutable return operand")
    } else if let Some((first, second)) = static_spans {
        let OriginNames::Static { root, width, materialized, reborrow } = &names.origin else { unreachable!() };
        let owner = frame.model.call(&first, "owner", vec![frame.state(&first), root.clone(), integer(&first, *width)]);
        let constant = frame.temp("loan_static_constant_tag%");
        frame.retag_named(&first, owner, &constant, materialized.clone(), false, &mut steps);
        let access = frame.temp("loan_static_reborrow_tag%");
        frame.retag_named(&second, frame.tag(&first, &constant).unwrap(), &access, reborrow.clone(), false, &mut steps);
        frame.tag(&second, &access).unwrap()
    } else if let (Some(place), Some(spans)) = (&field, &mutable_spans) {
        let mut parent = frame.place_tag(place).flatten().ok_or_else(|| PhysicalCoverage::UnsupportedBody {
            span: place.span.as_string.to_string(),
        })?;
        let ids = match &names.origin {
            OriginNames::Field { borrow, adjustment: Some(adj), .. } => vec![borrow, adj],
            OriginNames::MutablePaths { names, .. } => names[..spans.len()].iter().collect(),
            _ => unreachable!("mutable field path needs a name for each borrow"),
        };
        for (span, name) in spans.iter().zip(ids) {
            let id = frame.temp("loan_adjusted_field%");
            frame.retag_named(span, parent, &id, name.clone(), true, &mut steps);
            parent = frame.tag(span, &id).expect("mutable field tag");
        }
        parent
    } else if let (Some(place), OriginNames::Field { borrow: field_name, .. }) = (field, &names.origin) {
        let error = || PhysicalCoverage::UnsupportedBody { span: place.span.as_string.to_string() };
        let projected = frame.place_tag(&place).flatten().ok_or_else(error)?;
        let id = frame.temp("loan_field_result%");
        frame.retag_named(&place.span, projected, &id, field_name.clone(), false, &mut steps);
        frame.tag(&place.span, &id).expect("field borrow tag")
    } else {
        arg.clone()
    };
    let result_id = frame.temp("loan_scope_value%");
    frame.retag_named(transfer.as_ref().unwrap_or(s), parent, &result_id, names.copy.clone(), transfer.is_some(), &mut steps);
    let result = var(s, &result_id, &body.typ);
    let tag = frame.tag(s, &result_id).expect("materialized return tag");
    steps.push(bind(s, result_id, body.clone(), Mode::Exec));
    let leave = vec![frame.state(s), protector, arg];
    steps.extend(frame.transition(
        s,
        frame.model.call(s, "leave_ok", leave.clone()),
        frame.model.call(s, "after_leave", leave),
        "ending the argument protector",
    ));
    let (expected_tag, expected_exit) = names.result(s, frame.model, args);
    steps.push(frame.check(
        s,
        mk_eq(s, &tag, &expected_tag),
        "loan check: the callee must establish the returned reference tag".into(),
    ));
    steps.push(frame.check(
        s,
        mk_eq(s, &frame.state(s), &expected_exit),
        "loan check: the callee must establish its monitor postcondition".into(),
    ));
    if let Some(post) = frame.model.spatial_posts.get(&f.x.name) {
        let clauses = post.instantiate(frame.model, &[caller_tag], &tag, &frame.state(s), |i| {
            f.x.params.get(i).map(|p| var(&p.span, &p.x.name, &p.x.typ))
        })
            .map_err(|_| PhysicalCoverage::UnsupportedBody { span: s.as_string.to_string() })?;
        for condition in clauses {
            let at = condition.span.clone();
            steps.push(frame.check(&at, condition, "loan check: the returned reference must satisfy its public loan postcondition".into()));
        }
    }
    Ok(mk_block(&body.span, steps, Some(result)))
}
