//! Verification-only state of the watched-loan monitor.
//! The compiler inserts calls after mode checking and resolution inference.
use crate::prelude::*;

#[doc(hidden)]
pub mod transfer;

verus! {

/// The state of an open loan. `ResC`: Reserved, and read from elsewhere while protected.
/// `ResIM`: Reserved, inside an UnsafeCell, not protected. `Cel`: a shared reference to a
/// byte inside an UnsafeCell.
pub enum Perm { Res, ResC, ResIM, Act, Frz, Cel }

pub enum W { NotYet, Open(Perm), Ended }

/// What was done at the watched location through `t` or below it.
pub enum TA { Nothing, Read, Written }

pub ghost struct Loan { pub site: int, pub i: int, pub j: int }

pub open spec fn ln(site: int, i: int, j: int) -> Loan {
    Loan { site, i, j }
}

/// The part of a pointee type that the aliasing rules look at. `cells`: the offsets, from
/// the first byte of the pointee, that are inside an UnsafeCell. `freeze`: the type
/// contains no UnsafeCell (a zero-sized cell makes a type not `freeze` with no cell byte).
pub ghost struct Ty { pub cells: spec_fn(int) -> bool, pub freeze: bool }

/// A type without UnsafeCell.
pub open spec fn frz() -> Ty {
    Ty { cells: |o: int| false, freeze: true }
}

/// A type whose bytes `a..b` are inside an UnsafeCell.
pub open spec fn cell_at(a: int, b: int) -> Ty {
    Ty { cells: |o: int| a <= o < b, freeze: false }
}

pub ghost struct Mon {
    pub w: Loan,        // the watched loan
    pub t: Loan,        // the watched protector
    pub la: Loan,       // the allocation of the watched location (named by its owner)
    pub l: int,         // the watched location: an address in that allocation
    pub ws: W,          // the state of `w` at `l`
    pub wacc: bool,     // was `l` accessed through `w` or below it
    pub wprot: bool,    // is `w` protected now
    pub ta: TA,         // what was done at `l` through `t` or below it
    pub tmade: bool,    // has `t` been created
    pub tprot: bool,    // is `t` protected now
    pub tabove: bool,   // is `t` strictly above `w`
    pub tcell: bool,    // is `t` a `Cel` at `l`
}

pub ghost struct Ptr {
    pub tag: Loan,       // the dynamic loan, including when W and T are both elsewhere
    pub under: bool,     // is `w` on my path
    pub under_t: bool,   // is `t` on my path
    pub alloc: Loan,     // the allocation I point into (named by its owner)
    pub lo: int,         // the bytes I designate: lo..hi
    pub hi: int,
    pub alo: int,        // the extent of that allocation: alo..ahi
    pub ahi: int,
}

/// The kind belongs to the pointer stored in a slot. In particular a raw
/// cast changes its static kind but keeps the same provenance. The slot
/// itself, when borrowed, has a different allocation and byte range.
pub enum PointerKind { Shared, Mutable, RawConst, RawMut, Boxed }
pub ghost struct Pointer { pub kind: PointerKind, pub loc: Ptr }

pub open spec fn shared_pointer(p: Ptr) -> Pointer { Pointer { kind: PointerKind::Shared, loc: p } }
pub open spec fn mutable_pointer(p: Ptr) -> Pointer { Pointer { kind: PointerKind::Mutable, loc: p } }
pub open spec fn raw_const_pointer(p: Ptr) -> Pointer { Pointer { kind: PointerKind::RawConst, loc: p } }
pub open spec fn raw_mut_pointer(p: Ptr) -> Pointer { Pointer { kind: PointerKind::RawMut, loc: p } }
pub open spec fn box_pointer(p: Ptr) -> Pointer { Pointer { kind: PointerKind::Boxed, loc: p } }
pub open spec fn pointer_tag(p: Pointer) -> Ptr { p.loc }

/// Allocation and half-open byte interval designated by a reference.
pub ghost struct Span { pub alloc: Loan, pub lo: int, pub hi: int }

impl Span {
    /// Project the half-open element range of a typed array or slice observation.
    #[rustc_diagnostic_item = "verus::vstd::loans::Span::elems"]
    pub uninterp spec fn elems<I: Integer, J: Integer>(self, first: I, end: J) -> Span;
}

/// The current function returns with every incoming monitor unchanged.
/// This is a postcondition, checked on all exits of a verified body.
pub uninterp spec fn preserves_monitor() -> bool;

/// A noncapturing shared callback meets the checked read-only interface.
/// It may return a reborrow of its input or an immutable static. Ordinary
/// value preconditions and guarantees are expressed separately via the
/// callable's requires and ensures predicates.
pub uninterp spec fn shared_callback<F>(callback: F) -> bool;

/// Provider postconditions for the two certified shared callback effects.
/// These clauses must name the actual result and the sole shared input.
/// They constrain the whole return effect, independently of value equality.
pub uninterp spec fn returns_argument<T>(result: &T, input: &T) -> bool;

/// Admit either forwarding the input or returning an immutable static.
/// A single choice determines both the outgoing monitor and the result tag.
pub uninterp spec fn returns_argument_or_static<T>(result: &T, input: &T) -> bool;

/// Opaque operand for loan clauses. The verifier consumes the projection
/// before value equality can identify references with different lenders.
pub ghost struct Tag { token: int }

pub uninterp spec fn tag<T: ?Sized>(r: &T) -> Tag;

pub uninterp spec fn below_tags(child: Tag, parent: Tag) -> bool;

pub uninterp spec fn same_alloc<T: ?Sized, U: ?Sized>(p: &T, q: &U) -> bool;

pub open spec fn same_alloc_of(p: Ptr, q: Ptr) -> bool {
    p.alloc == q.alloc
}

/// The compiler resolves this observation against the reference's Ptr.
pub uninterp spec fn span<T: ?Sized>(r: &T) -> Span;

/// The allocation bounds carried by the reference's tag.
pub uninterp spec fn extent<T: ?Sized>(r: &T) -> Span;

/// True when the two referents have no byte in common.
pub uninterp spec fn disjoint<T: ?Sized, U: ?Sized>(p: &T, q: &U) -> bool;

/// Positive clauses in loan-checked assertions and invariants. A particular watch
/// instantiates the permission check for the referent at the observation point.
pub uninterp spec fn readable<T: ?Sized>(r: &T) -> bool;
pub uninterp spec fn writable<T: ?Sized>(r: &T) -> bool;

/// The child carries the parent's ancestors for both independent watches.
pub uninterp spec fn below<T: ?Sized, U: ?Sized>(child: &T, parent: &U) -> bool;

pub open spec fn below_at_watch(child: Ptr, parent: Ptr) -> bool {
    &&& child.alloc == parent.alloc
    &&& parent.under ==> child.under
    &&& parent.under_t ==> child.under_t
}

pub open spec fn spans_disjoint(p: Span, q: Span) -> bool {
    p.alloc != q.alloc || p.lo >= p.hi || q.lo >= q.hi || p.hi <= q.lo || q.hi <= p.lo
}

pub open spec fn span_of_tag(p: Ptr) -> Span {
    Span { alloc: p.alloc, lo: p.lo, hi: p.hi }
}

pub open spec fn extent_of_tag(p: Ptr) -> Span {
    Span { alloc: p.alloc, lo: p.alo, hi: p.ahi }
}

// Keep invalid observations unconstrained for each input tuple. A single
// arbitrary constant would prove equality between unrelated invalid ranges.
pub uninterp spec fn unspecified_element_range(base: Span, width: int, count: int, first: int, end: int) -> Span;

/// Like sequence indexing, an out-of-domain observation has an unspecified value.
pub open spec fn element_range(base: Span, width: int, count: int, first: int, end: int) -> Span
    recommends 0 <= first <= end <= count, 0 <= width, base.hi - base.lo == count * width,
{
    if 0 <= first <= end <= count && 0 <= width && base.hi - base.lo == count * width {
        Span { alloc: base.alloc, lo: base.lo + first * width, hi: base.lo + end * width }
    } else {
        unspecified_element_range(base, width, count, first, end)
    }
}

pub open spec fn mk(under: bool, under_t: bool, alloc: Loan, lo: int, hi: int, alo: int, ahi: int) -> Ptr {
    Ptr { tag: alloc, under, under_t, alloc, lo, hi, alo, ahi }
}

/// The access designated by `r` contains the watched location: same allocation, and the
/// watched address is one of its bytes.
pub open spec fn hits(m: Mon, r: Ptr) -> bool {
    r.alloc == m.la && r.lo <= m.l < r.hi
}

/// The bytes designated by `r` are inside its allocation. Checked at every access and at
/// every borrow, whether or not the watched location is among those bytes.
pub open spec fn in_bounds(r: Ptr) -> bool {
    r.alo <= r.lo && r.lo <= r.hi && r.hi <= r.ahi
}

/// An access through `w` or below it is allowed.
pub open spec fn own_ok(write: bool, m: Mon) -> bool {
    if write {
        ||| m.ws is NotYet
        ||| m.ws == W::Open(Perm::Res)
        ||| m.ws == W::Open(Perm::ResIM)
        ||| m.ws == W::Open(Perm::Act)
        ||| m.ws == W::Open(Perm::Cel)
        ||| (m.ws == W::Open(Perm::ResC) && !m.wprot)
    } else {
        !(m.ws is Ended)
    }
}

/// The permission of `w` after an access through an unrelated pointer.
pub open spec fn for_ws(write: bool, m: Mon) -> W {
    if m.ws == W::Open(Perm::Cel) || m.ws == W::Open(Perm::ResIM) {
        m.ws
    } else if m.ws is Open {
        if write {
            W::Ended
        } else if m.ws == W::Open(Perm::Res) && m.wprot {
            W::Open(Perm::ResC)
        } else if m.ws == W::Open(Perm::Act) {
            if m.wprot { W::Ended } else { W::Open(Perm::Frz) }
        } else {
            m.ws
        }
    } else {
        m.ws
    }
}

/// An access through an unrelated pointer may not end a protected loan at a location it accessed.
pub open spec fn for_ok(write: bool, m: Mon) -> bool {
    !(m.wprot && m.wacc && m.ws is Open && for_ws(write, m) is Ended)
}

pub open spec fn access_ok(m: Mon, r: Ptr, write: bool) -> bool {
    &&& in_bounds(r)
    &&& hits(m, r) ==> (if r.under { own_ok(write, m) } else { for_ok(write, m) })
}

pub open spec fn ta_up(ta: TA, write: bool) -> TA {
    if write || ta is Written { TA::Written } else { TA::Read }
}

/// The permission of `w` after an access through `w` or below it.
pub open spec fn own_ws(write: bool, m: Mon) -> W {
    if write && m.ws is Open && m.ws != W::Open(Perm::Cel) { W::Open(Perm::Act) } else { m.ws }
}

pub open spec fn after_access(m: Mon, r: Ptr, write: bool) -> Mon {
    if hits(m, r) {
        Mon {
            ws: if r.under { own_ws(write, m) } else { for_ws(write, m) },
            wacc: m.wacc || (r.under && m.ws is Open),
            ta: if r.under_t { ta_up(m.ta, write) } else { m.ta },
            ..m
        }
    } else {
        m
    }
}

pub open spec fn fresh_ok(m: Mon, name: Loan) -> bool {
    &&& name == m.w ==> m.ws is NotYet
    &&& name == m.t ==> !m.tmade
}

pub open spec fn child(m: Mon, r: Ptr, name: Loan) -> Ptr {
    Ptr { tag: name, under: r.under || name == m.w, under_t: r.under_t || name == m.t, ..r }
}

/// The permission a new reference gets at the watched location. `r`: the place it is
/// created from, with the range of the new reference.
pub open spec fn init_perm(m: Mon, r: Ptr, ty: Ty, mutable: bool, prot: bool) -> Perm {
    let in_cell = if hits(m, r) { (ty.cells)(m.l - r.lo) } else { !ty.freeze };
    if mutable {
        if in_cell && !prot { Perm::ResIM } else { Perm::Res }
    } else {
        if in_cell { Perm::Cel } else { Perm::Frz }
    }
}

/// Creating a reference reads its range through its parent, except where it is a `Cel`.
pub open spec fn creation_reads(m: Mon, r: Ptr, init: Perm) -> bool {
    hits(m, r) && init != Perm::Cel
}

pub open spec fn borrow_ok(m: Mon, r: Ptr, name: Loan, init: Perm) -> bool {
    &&& fresh_ok(m, name)
    &&& in_bounds(r)
    &&& creation_reads(m, r, init) ==> access_ok(m, r, false)
}

/// A borrow through `r`: a read through `r` (not for a `Cel`), then a new loan, protected
/// if it is an argument.
pub open spec fn borrowed(m: Mon, r: Ptr, name: Loan, init: Perm, prot: bool) -> Mon {
    let acc = creation_reads(m, r, init);
    let m1 = if acc { after_access(m, r, false) } else { m };
    Mon {
        ws: if name == m.w { W::Open(init) } else { m1.ws },
        wacc: if name == m.w { acc } else { m1.wacc },
        wprot: if name == m.w { prot } else { m.wprot },
        tabove: if name == m.w { r.under_t } else { m.tabove },
        ta: if name == m.t { if acc { TA::Read } else { TA::Nothing } } else { m1.ta },
        tmade: m.tmade || name == m.t,
        tprot: if name == m.t { prot } else { m.tprot },
        tcell: if name == m.t { init == Perm::Cel } else { m.tcell },
        ..m
    }
}

pub open spec fn after_alloc(m: Mon, name: Loan) -> Mon {
    Mon {
        ws: if name == m.w { W::Open(Perm::Act) } else { m.ws },
        wacc: if name == m.w { true } else { m.wacc },
        wprot: if name == m.w { false } else { m.wprot },
        tabove: if name == m.w { false } else { m.tabove },
        ta: if name == m.t { TA::Read } else { m.ta },
        tmade: m.tmade || name == m.t,
        tprot: if name == m.t { false } else { m.tprot },
        tcell: if name == m.t { false } else { m.tcell },
        ..m
    }
}

/// Does the end of the protector of the loan `name`, held by pointer `y`, reach `w`?
/// Only if it is the watched protector, it is not a `Cel` at `l`, it accessed `l`, and `w`
/// is neither above nor below it.
pub open spec fn end_reaches(m: Mon, name: Loan, y: Ptr) -> bool {
    name == m.t && !m.tcell && !(m.ta is Nothing) && !y.under && !m.tabove && m.ws is Open
}

pub open spec fn leave_ok(m: Mon, name: Loan, y: Ptr) -> bool {
    &&& name == m.t ==> m.tprot
    &&& end_reaches(m, name, y) ==> for_ok(m.ta is Written, m)
}

/// Miri performs every end access in this frame before removing any of
/// its protectors. A leaf with one protector composes the two operations.
pub open spec fn end_access(m: Mon, name: Loan, tag: Ptr) -> Mon {
    Mon { ws: if end_reaches(m, name, tag) { for_ws(m.ta is Written, m) } else { m.ws }, ..m }
}

pub open spec fn unprotect(m: Mon, name: Loan) -> Mon {
    Mon {
        tprot: if name == m.t { false } else { m.tprot },
        wprot: if name == m.w { false } else { m.wprot },
        ..m
    }
}

pub open spec fn after_leave(m: Mon, name: Loan, y: Ptr) -> Mon {
    unprotect(end_access(m,name,y),name)
}

pub open spec fn at_spec(r: Ptr, lo: int, hi: int) -> Ptr {
    Ptr { lo, hi, ..r }
}

/// The indexed element occupies a whole element-width inside the base span.
pub open spec fn element(r: Ptr, index: int, width: int) -> Ptr {
    at_spec(r, r.lo + index * width, r.lo + (index + 1) * width)
}

pub open spec fn project(r: Ptr, offset: int, width: int) -> Ptr {
    at_spec(r, r.lo + offset, r.lo + offset + width)
}

/// Instantiate an incoming slice tag from its actual fat-pointer length.
pub open spec fn slice_parent(p: Ptr, width: int, count: int) -> Ptr {
    Ptr { hi: p.lo + count * width, ..p }
}

pub proof fn slice_parent_preserves_input(p: Ptr, width: int, count: int)
    requires p.hi - p.lo == count * width,
    ensures slice_parent(p, width, count) == p,
{}

pub open spec fn mon0(w: Loan, t: Loan, la: Loan, l: int) -> Mon {
    Mon { w, t, la, l, ws: W::NotYet, wacc: false, wprot: false, ta: TA::Nothing, tmade: false, tprot: false, tabove: false, tcell: false }
}

pub open spec fn dealloc_ok(m: Mon, r: Ptr) -> bool {
    &&& in_bounds(r)
    &&& hits(m, r) ==> {
        &&& access_ok(m, r, true)
        &&& !(m.wprot && m.wacc && m.ws is Open && m.ws != W::Open(Perm::Cel))
    }
}

pub open spec fn after_dealloc(m: Mon, r: Ptr) -> Mon {
    if hits(m, r) && m.ws is Open { Mon { ws: W::Ended, ..m } } else { m }
}


/// An isolated function with scalar inputs owns all allocations in its trace.
/// Callers may use only this postcondition. All four watch choices are free.
pub proof fn initial_state() -> (m: Mon)
    ensures m == mon0(m.w, m.t, m.la, m.l),
{
    mon0(ln(0, 0, 0), ln(0, 0, 0), ln(0, 0, 0), 0)
}

pub open spec fn owner(m: Mon, name: Loan, size: int) -> Ptr {
    mk(name == m.w, name == m.t, name, 0, size, 0, size)
}

/// Domain of a protected shared argument to a leaf operating on a frozen scalar.
pub open spec fn shared_scalar_entry(m: Mon, parent: Ptr, name: Loan, width: int) -> bool {
    &&& parent.hi - parent.lo == width
    &&& borrow_ok(m, parent, name, Perm::Frz)
}

/// A shared slice retags its referent. Its logical element count comes from
/// the value at this call, including for zero-length or zero-width slices.
pub open spec fn shared_slice_entry(m: Mon, parent: Ptr, name: Loan, element_width: int, count: int) -> bool {
    &&& 0 <= count
    &&& 0 <= element_width
    &&& shared_scalar_entry(m, parent, name, count * element_width)
}

/// Entering this call already reads the frozen scalar. Subsequent reads
/// through that protected argument leave the pointwise monitor in that state.
pub open spec fn shared_scalar_exit(m: Mon, parent: Ptr, name: Loan) -> Mon {
    let arg = child(m, parent, name);
    let entry = borrowed(m, parent, name, Perm::Frz, true);
    after_leave(entry, name, arg)
}

/// In addition to the argument, the callee needs a name for the reference it
/// materializes in the return place. The caller separately retags delivery.
pub open spec fn shared_return_entry(m: Mon, parent: Ptr, name: Loan, width: int, result: Loan) -> bool {
    shared_scalar_entry(m, parent, name, width) && name != result && fresh_ok(m, result)
}

pub open spec fn shared_return_tag(m: Mon, parent: Ptr, name: Loan, result: Loan) -> Ptr {
    let entered = borrowed(m, parent, name, Perm::Frz, true);
    child(entered, child(m, parent, name), result)
}

pub open spec fn shared_return_exit(m: Mon, parent: Ptr, name: Loan, result: Loan) -> Mon {
    let arg = child(m, parent, name);
    let entered = borrowed(m, parent, name, Perm::Frz, true);
    let copied = borrowed(entered, arg, result, Perm::Frz, false);
    after_leave(copied, name, arg)
}

/// Returning a mutable argument first reborrows it and then retags the
/// transfer to the return place. The protector covers the incoming reference.
pub open spec fn mut_return_entry(m: Mon, parent: Ptr, arg: Loan, size: int, operand: Loan, result: Loan) -> bool {
    &&& mut_scalar_entry(m, parent, arg, size, false)
    &&& fresh_ok(m, operand) && fresh_ok(m, result)
    &&& arg != operand && arg != result && operand != result
}

pub open spec fn mut_return_result(m: Mon, parent: Ptr, name: Loan, operand: Loan, result: Loan) -> (Mon, Ptr) {
    let arg = child(m, parent, name);
    let entered = borrowed(m, parent, name, Perm::Res, true);
    let tmp = child(entered, arg, operand);
    let next = borrowed(entered, arg, operand, Perm::Res, false);
    let transferred = child(next, tmp, result);
    let post = borrowed(next, tmp, result, Perm::Res, false);
    (after_leave(post, name, arg), transferred)
}

pub open spec fn mut_return_tag(m: Mon, parent: Ptr, name: Loan, operand: Loan, result: Loan) -> Ptr {
    mut_return_result(m, parent, name, operand, result).1
}

pub open spec fn mut_return_exit(m: Mon, parent: Ptr, name: Loan, operand: Loan, result: Loan) -> Mon {
    mut_return_result(m, parent, name, operand, result).0
}

/// The three callee loans are the written borrow, the adjustment of its
/// tail expression, and the reborrow into the return place.
pub open spec fn mut_field_entry(m: Mon, parent: Ptr, arg: Loan, size: int, field: Loan,
                                 adjusted: Loan, result: Loan, offset: int, width: int) -> bool {
    &&& mut_scalar_entry(m, parent, arg, size, false)
    &&& fresh_ok(m, field) && fresh_ok(m, adjusted) && fresh_ok(m, result)
    &&& arg != field && arg != adjusted && arg != result
    &&& field != adjusted && field != result && adjusted != result
    &&& 0 <= offset && 0 <= width && offset + width <= size
}

pub open spec fn mut_field_result(m: Mon, parent: Ptr, name: Loan, field: Loan, adjusted: Loan,
                                  result: Loan, offset: int, width: int) -> (Mon, Ptr) {
    let arg = child(m, parent, name);
    let entered = borrowed(m, parent, name, Perm::Res, true);
    let view = project(arg, offset, width);
    let written = child(entered, view, field);
    let m1 = borrowed(entered, view, field, Perm::Res, false);
    let adjusted_tag = child(m1, written, adjusted);
    let m2 = borrowed(m1, written, adjusted, Perm::Res, false);
    let tag = child(m2, adjusted_tag, result);
    let transferred = borrowed(m2, adjusted_tag, result, Perm::Res, false);
    (after_leave(transferred, name, arg), tag)
}

pub open spec fn mut_field_tag(m: Mon, parent: Ptr, arg: Loan, field: Loan, adjusted: Loan,
                                result: Loan, offset: int, width: int) -> Ptr {
    mut_field_result(m, parent, arg, field, adjusted, result, offset, width).1
}

pub open spec fn mut_field_exit(m: Mon, parent: Ptr, arg: Loan, field: Loan, adjusted: Loan,
                                 result: Loan, offset: int, width: int) -> Mon {
    mut_field_result(m, parent, arg, field, adjusted, result, offset, width).0
}

/// State while transferring a projected reference to a mutable return place.
/// The protector belongs to the argument even after projection and reborrowing.
pub ghost struct MutableReturn {
    pub state: Mon,
    pub argument: Ptr,
    pub current: Ptr,
}

pub open spec fn mut_path_start(m: Mon, parent: Ptr, arg: Loan, offset: int, width: int) -> MutableReturn {
    let argument = child(m, parent, arg);
    MutableReturn { state: borrowed(m, parent, arg, Perm::Res, true), argument,
                    current: project(argument, offset, width) }
}

pub open spec fn mut_path_step(r: MutableReturn, name: Loan) -> MutableReturn {
    MutableReturn { state: borrowed(r.state, r.current, name, Perm::Res, false),
                    current: child(r.state, r.current, name), ..r }
}

pub open spec fn mut_path_tag(r: MutableReturn) -> Ptr { r.current }

pub open spec fn mut_path_exit(r: MutableReturn, arg: Loan) -> Mon {
    after_leave(r.state, arg, r.argument)
}

/// The immutable scalar already exists when control enters a function.
/// Anonymous promoted storage may coincide with another immutable
/// allocation. Leave that equality unconstrained at each promotion site.
pub uninterp spec fn promotion_storage(site: int) -> int;

/// Used only while installing the initial immutable world, before any
/// user code executes. Re-encountering the same root is a no-op.
pub open spec fn static_setup_ok(m: Mon, root: Loan) -> bool {
    root.j == 2 && (fresh_ok(m,root) || after_alloc(m,root) == m)
}

pub open spec fn static_world(m: Mon, root: Loan, width: int) -> bool {
    let p = owner(m, root, width);
    &&& 0 < width
    &&& existing_tag(m, p)
    &&& consistent_permissions(m)
    &&& access_ok(m, p, false)
    &&& m.w == root ==> !m.wprot
    &&& m.t == root ==> !m.tprot
}

pub open spec fn shared_static_entry(m: Mon, parent: Ptr, arg: Loan, size: int, root: Loan,
                                     width: int, first: Loan, second: Loan, result: Loan) -> bool {
    &&& shared_scalar_entry(m, parent, arg, size)
    &&& static_world(m, root, width)
    &&& root != arg && root != first && root != second && root != result
    &&& arg != first && arg != second && arg != result
    &&& first != second && first != result && second != result
    &&& fresh_ok(m, first) && fresh_ok(m, second) && fresh_ok(m, result)
}

/// The constant, the reborrow, and assignment to the return place all name
/// loans in the static's allocation. The protected argument can alias it.
pub open spec fn shared_static_result(m: Mon, parent: Ptr, name: Loan, root: Loan,
                                      width: int, first: Loan, second: Loan, result: Loan) -> (Mon, Ptr) {
    let arg = child(m, parent, name);
    let entered = borrowed(m, parent, name, Perm::Frz, true);
    let base = owner(entered, root, width);
    let constant = child(entered, base, first);
    let m1 = borrowed(entered, base, first, Perm::Frz, false);
    let shared = child(m1, constant, second);
    let m2 = borrowed(m1, constant, second, Perm::Frz, false);
    let returned = child(m2, shared, result);
    let copied = borrowed(m2, shared, result, Perm::Frz, false);
    (after_leave(copied, name, arg), returned)
}

pub open spec fn shared_static_tag(m: Mon, parent: Ptr, name: Loan, root: Loan, width: int,
                                   first: Loan, second: Loan, result: Loan) -> Ptr {
    shared_static_result(m, parent, name, root, width, first, second, result).1
}

pub open spec fn shared_static_exit(m: Mon, parent: Ptr, name: Loan, root: Loan, width: int,
                                    first: Loan, second: Loan, result: Loan) -> Mon {
    shared_static_result(m, parent, name, root, width, first, second, result).0
}

/// The callback interface derived from the pointer type
/// `for<'a> fn(&'a T) -> &'a T`, for a frozen plain pointee of `width` bytes.
/// It admits a provider that returns its argument and a provider that returns
/// an immutable static of the pointee's width. The caller names both
/// outcomes' loans. Compiler-allocated names have `j != 2`; static roots have
/// `j == 2`.
pub open spec fn shared_callback_entry(m: Mon, parent: Ptr, arg: Loan, width: int,
                                       first: Loan, second: Loan, result: Loan) -> bool {
    &&& shared_return_entry(m, parent, arg, width, result)
    &&& fresh_ok(m, first) && fresh_ok(m, second)
    &&& arg != first && arg != second && first != second && first != result && second != result
    &&& arg.j != 2 && first.j != 2 && second.j != 2 && result.j != 2
}

/// The outcome of a call through such a pointer, selected by `returned` (a
/// provider that returns its argument) or else by `root`, the root of an
/// immutable static of the pointee's width that the provider returns. A
/// caller assumes the choice for fresh `returned` and `root` and continues
/// with the selected (monitor, result tag) pair: the outcome existential in
/// skolemized form. On the `apply` query, a disjunction of the two outcomes
/// inside one spec function cost 4.6 times the solver resources of this form
/// (125M against 27M rlimit, evidence/tbmon/runs/2026-12-19-apply-demo/debug/harness).
pub open spec fn shared_callback_choice(m: Mon, root: Loan, width: int, returned: bool) -> bool {
    returned || (static_world(m, root, width) && root.j == 2)
}

pub open spec fn shared_callback_result(m: Mon, parent: Ptr, arg: Loan, width: int,
                                        first: Loan, second: Loan, result: Loan,
                                        returned: bool, root: Loan) -> (Mon, Ptr) {
    if returned {
        (shared_return_exit(m, parent, arg, result), shared_return_tag(m, parent, arg, result))
    } else {
        shared_static_result(m, parent, arg, root, width, first, second, result)
    }
}

pub open spec fn shared_callback_tag(m: Mon, parent: Ptr, arg: Loan, width: int,
                                     first: Loan, second: Loan, result: Loan,
                                     returned: bool, root: Loan) -> Ptr {
    shared_callback_result(m, parent, arg, width, first, second, result, returned, root).1
}

pub open spec fn shared_callback_exit(m: Mon, parent: Ptr, arg: Loan, width: int,
                                      first: Loan, second: Loan, result: Loan,
                                      returned: bool, root: Loan) -> Mon {
    shared_callback_result(m, parent, arg, width, first, second, result, returned, root).0
}

/// Finite premises of the conversion rule for these two certified
/// provider effects. A returned immutable static must have the advertised
/// pointee size and designate the immutable allocation namespace.
pub open spec fn shared_callback_refinement(
    offered: int, required: int, returned: bool, root: Loan, result_width: int,
) -> bool {
    &&& offered == required
    &&& result_width == offered
    &&& !returned ==> root.j == 2
}

/// Check the two refinement implications once for every incoming watch,
/// parent, name supply, and static identity. The converter instantiates this
/// theorem only with an independently proved copy or static provider. The
/// static's initialization is required in exactly the static case.
pub proof fn shared_callback_refinement_sound(
    offered: int, required: int, returned: bool, root: Loan, result_width: int,
    m: Mon, p: Ptr, a: Loan, first: Loan, second: Loan, r: Loan,
)
    requires
        shared_callback_refinement(offered, required, returned, root, result_width),
        shared_callback_entry(m, p, a, offered, first, second, r),
        !returned ==> static_world(m, root, result_width),
    ensures
        returned ==> shared_return_entry(m, p, a, required, r),
        !returned ==> shared_static_entry(m, p, a, required, root, result_width, first, second, r),
        shared_callback_choice(m, root, offered, returned),
        shared_callback_result(m, p, a, offered, first, second, r, returned, root) ==
            if returned {
                (shared_return_exit(m, p, a, r), shared_return_tag(m, p, a, r))
            } else {
                (shared_static_exit(m, p, a, root, result_width, first, second, r),
                 shared_static_tag(m, p, a, root, result_width, first, second, r))
            },
{
}

/// Aggregate the external reads of two frozen ranges. An arbitrary
/// number of reads in a frozen reborrow chain have the same effect on
/// pre-existing loans as the first read of the original parent.
pub open spec fn read_pair(m: Mon, x: Ptr, y: Ptr) -> Mon {
    let hx = hits(m, x);
    let hy = hits(m, y);
    let foreign = (hx && !x.under) || (hy && !y.under);
    let own = (hx && x.under) || (hy && y.under);
    let through = (hx && x.under_t) || (hy && y.under_t);
    Mon {
        ws: if foreign { for_ws(false, m) } else { m.ws },
        wacc: m.wacc || own && m.ws is Open,
        ta: if through { ta_up(m.ta, false) } else { m.ta },
        ..m
    }
}

/// Close the group of newly created shared loans. For the two watched
/// names we need both their membership and their source, including the
/// name of each predecessor on the selected path.
pub open spec fn frozen_finish(m: Mon, add_w: bool, add_t: bool,
                               w_source: Ptr, t_source: Ptr) -> Mon {
    Mon {
        ws: if add_w { W::Open(Perm::Frz) } else { m.ws },
        wacc: if add_w { hits(m, w_source) } else { m.wacc },
        wprot: m.wprot && !add_w,
        tabove: if add_w { w_source.under_t } else { m.tabove },
        ta: if add_t {
            if hits(m, t_source) { TA::Read } else { TA::Nothing }
        } else { m.ta },
        tmade: m.tmade || add_t,
        tprot: m.tprot && !add_t,
        tcell: m.tcell && !add_t,
        ..m
    }
}

pub open spec fn frozen_result(m: Mon, p: Ptr, a: Loan, width: int,
                              first: Loan, second: Loan, r: Loan, returned: bool, root: Loan)
    -> (Mon, Ptr)
{
    let g = owner(m, root, width);
    let arg = child(m, p, a);
    let constant = child(m, g, first);
    let shared = child(m, constant, second);
    let source = if returned { arg } else { shared };
    let w_input = m.w == a || m.w == r || (!returned && (m.w == first || m.w == second));
    let t_input = m.t == a || m.t == r || (!returned && (m.t == first || m.t == second));
    let wp = if m.w == a { p } else if m.w == r { source } else if m.w == first { g } else { constant };
    let tp = if m.t == a || returned { p } else { g };
    let old = read_pair(m, p, if returned { p } else { g });
    (frozen_finish(old, w_input, t_input, wp, tp), child(m, source, r))
}

proof fn frozen_copy_exact(m: Mon, p: Ptr, a: Loan, width: int,
                           first: Loan, second: Loan, r: Loan, root: Loan)
    requires shared_callback_entry(m, p, a, width, first, second, r),
    ensures
        frozen_result(m, p, a, width, first, second, r, true, root) ==
            (shared_return_exit(m, p, a, r), shared_return_tag(m, p, a, r)),
{
}

proof fn frozen_static_exact(m: Mon, p: Ptr, a: Loan, width: int,
                             first: Loan, second: Loan, r: Loan, root: Loan)
    requires
        shared_callback_entry(m, p, a, width, first, second, r),
        shared_callback_choice(m, root, width, false),
    ensures
        frozen_result(m, p, a, width, first, second, r, false, root)
            == shared_static_result(m, p, a, root, width, first, second, r),
{
    let g = owner(m, root, width);
    let arg = child(m, p, a);
    let base = child(m, g, first);
    let shared = child(m, base, second);
    let entered = borrowed(m, p, a, Perm::Frz, true);
    let seen = borrowed(entered, g, first, Perm::Frz, false);
    let retagged = borrowed(seen, base, second, Perm::Frz, false);
    let last = borrowed(retagged, shared, r, Perm::Frz, false);
    // All reads of the constant have the same range. Ending the
    // argument protector cannot add a second change at this byte.
    assert(entered.w == m.w && entered.t == m.t);
    assert(seen.w == m.w && seen.t == m.t);
    assert(retagged.w == m.w && retagged.t == m.t);
    assert(last.ws == end_access(last, a, arg).ws);
}

pub proof fn frozen_result_exact(m: Mon, p: Ptr, a: Loan, width: int,
                                first: Loan, second: Loan, r: Loan, returned: bool, root: Loan)
    requires
        shared_callback_entry(m, p, a, width, first, second, r),
        shared_callback_choice(m, root, width, returned),
    ensures
        frozen_result(m, p, a, width, first, second, r, returned, root)
            == shared_callback_result(m, p, a, width, first, second, r, returned, root),
        frozen_callback_tag(m, p, a, width, first, second, r, returned, root)
            == shared_callback_tag(m, p, a, width, first, second, r, returned, root),
{
    if returned {
        frozen_copy_exact(m, p, a, width, first, second, r, root);
    } else {
        frozen_static_exact(m, p, a, width, first, second, r, root);
    }
}

pub open spec fn frozen_callback_tag(m: Mon, parent: Ptr, arg: Loan, width: int,
                                     first: Loan, second: Loan, result: Loan,
                                     returned: bool, root: Loan) -> Ptr {
    let source = if returned { child(m, parent, arg) }
        else { child(m, child(m, owner(m, root, width), first), second) };
    child(m, source, result)
}

pub open spec fn frozen_callback_exit(m: Mon, parent: Ptr, arg: Loan, width: int,
                                      first: Loan, second: Loan, result: Loan,
                                      returned: bool, root: Loan) -> Mon {
    frozen_result(m, parent, arg, width, first, second, result, returned, root).0
}

/// Keep the precise definition inside the model. A user of this proof
/// needs only the observations below. All entries and exits are related
/// at the same watch, whether or not the watch selected an internal tag.
pub closed spec fn sealed_callback_exit(m: Mon, p: Ptr, a: Loan, width: int, f: Loan,
                                g: Loan, r: Loan, local: bool, root: Loan) -> Mon {
    frozen_callback_exit(m, p, a, width, f, g, r, local, root)
}

pub open spec fn observed_frozen_step(m: Mon, n: Mon, p: Ptr, w_created: bool,
                                     t_created: bool) -> bool {
    let next = after_access(m, p, false);
    &&& n.w == m.w && n.t == m.t && n.la == m.la && n.l == m.l
    &&& n.wprot == m.wprot && n.tprot == m.tprot
    &&& n.tmade == (m.tmade || t_created)
    &&& consistent_permissions(n)
    &&& (n.ws is NotYet) == (m.ws is NotYet && !w_created)
    &&& (n.ws is Ended) == (m.ws is Ended)
    &&& n.ws == W::Open(Perm::Act) ==> m.ws == W::Open(Perm::Act)
    &&& (w_created || m.ws == W::Open(Perm::Frz)) ==> n.ws == W::Open(Perm::Frz)
    &&& !w_created ==> n.tabove == m.tabove
    &&& !t_created ==> n.tcell == m.tcell
    &&& !t_created && m.t != m.la ==> n.ta == next.ta
    &&& !t_created ==> (n.ta is Written) == (m.ta is Written)
    &&& m.la.j != 2 ==> {
        &&& !w_created ==> n.ws == next.ws && n.wacc == next.wacc
        &&& !t_created ==> n.ta == next.ta
    }
}

pub proof fn checked_callback(m: Mon, p: Ptr, a: Loan, width: int, f: Loan,
                              g: Loan, r: Loan, local: bool, root: Loan) -> (n: Mon)
    ensures
        n == sealed_callback_exit(m,p,a,width,f,g,r,local,root),
        shared_callback_entry(m,p,a,width,f,g,r) && shared_callback_choice(m, root, width, local)
            && consistent_permissions(m) ==> {
            let wc = m.w == a || m.w == r || (!local && (m.w == f || m.w == g));
            let tc = m.t == a || m.t == r || (!local && (m.t == f || m.t == g));
            &&& observed_frozen_step(m,n,p,wc,tc)
            &&& access_ok(n, frozen_callback_tag(m,p,a,width,f,g,r,local,root), false)
        },
{
    frozen_callback_exit(m,p,a,width,f,g,r,local,root)
}


/// Call with an immediately evaluated shared operand and a shared result.
/// The operand, protected parameter, two possible static retags, return,
/// and delivery have six distinct positions in the current activation.
pub open spec fn callback_reserved(z: Loan, k: int, i: int) -> bool {
    z.j == 1 && z.i == k && i <= z.site < i + 6
}

pub open spec fn callback_created(z: Loan, k: int, i: int, local: bool) -> bool {
    callback_reserved(z, k, i) && (!local || z.site < i + 2 || z.site >= i + 4)
}

pub open spec fn callback_operand_entry(m: Mon, p: Ptr, width: int, k: int, i: int) -> bool {
    &&& p.hi - p.lo == width
    &&& consistent_permissions(m)
    &&& access_ok(m, p, false)
    &&& callback_reserved(m.w, k, i) ==> m.ws is NotYet
    &&& callback_reserved(m.t, k, i) ==> !m.tmade
}

pub closed spec fn callback_operand_state(m: Mon, p: Ptr, k: int, i: int) -> Mon {
    borrowed(m, p, ln(i, k, 1), Perm::Frz, false)
}

pub open spec fn callback_operand_choice(m: Mon, p: Ptr, width: int, k: int, i: int,
                                         local: bool, root: Loan) -> bool {
    shared_callback_choice(callback_operand_state(m, p, k, i), root, width, local)
}

pub open spec fn callback_operand_tag(m: Mon, p: Ptr, width: int, k: int, i: int,
                                        local: bool, root: Loan) -> Ptr {
    let operand = child(m, p, ln(i, k, 1));
    let a = ln(i + 1, k, 1);
    let first = ln(i + 2, k, 1);
    let second = ln(i + 3, k, 1);
    let r = ln(i + 4, k, 1);
    let value = frozen_callback_tag(m, operand, a, width, first, second, r, local, root);
    child(m, value, ln(i + 5, k, 1))
}

pub closed spec fn callback_operand_exit(m: Mon, p: Ptr, width: int, k: int, i: int,
                                         local: bool, root: Loan) -> Mon {
    let s = callback_operand_state(m, p, k, i);
    let operand = child(m, p, ln(i, k, 1));
    let a = ln(i + 1, k, 1);
    let first = ln(i + 2, k, 1);
    let second = ln(i + 3, k, 1);
    let r = ln(i + 4, k, 1);
    let value = frozen_callback_tag(s, operand, a, width, first, second, r, local, root);
    let post = sealed_callback_exit(s, operand, a, width, first, second, r, local, root);
    borrowed(post, value, ln(i + 5, k, 1), Perm::Frz, false)
}

proof fn operand_enters(m: Mon, p: Ptr, width: int, k: int, i: int)
    requires callback_operand_entry(m, p, width, k, i),
    ensures ({
        let s = callback_operand_state(m, p, k, i);
        let operand = child(m, p, ln(i, k, 1));
        &&& borrow_ok(m, p, ln(i,k,1), Perm::Frz)
        &&& observed_frozen_step(m, s, p, m.w == ln(i,k,1), m.t == ln(i,k,1))
        &&& shared_callback_entry(s, operand, ln(i+1,k,1), width, ln(i+2,k,1), ln(i+3,k,1), ln(i+4,k,1))
    }),
{
}

pub proof fn check_callback_operand(m: Mon, p: Ptr, width: int, k: int, i: int,
                                    local: bool, root: Loan) -> (n: Mon)
    ensures
        n == callback_operand_exit(m, p, width, k, i, local, root),
        callback_operand_entry(m,p,width,k,i) && callback_operand_choice(m,p,width,k,i,local,root) ==> {
            let tag = callback_operand_tag(m,p,width,k,i,local,root);
            &&& observed_frozen_step(m,n,p,callback_created(m.w,k,i,local),callback_created(m.t,k,i,local))
            &&& access_ok(n,tag,false)
            &&& tag.tag == ln(i+5,k,1)
            &&& tag.hi - tag.lo == width
            &&& tag.alloc == (if local { p.alloc } else { root })
        },
{
    let s = callback_operand_state(m,p,k,i);
    let operand = child(m,p,ln(i,k,1));
    let a = ln(i+1,k,1);
    let first = ln(i+2,k,1);
    let second = ln(i+3,k,1);
    let r = ln(i+4,k,1);
    let post = checked_callback(s,operand,a,width,first,second,r,local,root);
    let value = frozen_callback_tag(s,operand,a,width,first,second,r,local,root);
    if callback_operand_entry(m,p,width,k,i) && callback_operand_choice(m,p,width,k,i,local,root) {
        operand_enters(m,p,width,k,i);
        assert(borrow_ok(post,value,ln(i+5,k,1),Perm::Frz));
        let n=borrowed(post,value,ln(i+5,k,1),Perm::Frz,false);
        let tag = callback_operand_tag(m,p,width,k,i,local,root);
        assert(access_ok(n,tag,false));
        assert(tag.tag == ln(i+5,k,1));
        assert(tag.hi - tag.lo == width);
        assert(tag.alloc == (if local { p.alloc } else { root }));
        assert(callback_created(m.w,k,i,local) ==> n.ws == W::Open(Perm::Frz));
        assert(observed_frozen_step(m,n,p,callback_created(m.w,k,i,local),callback_created(m.t,k,i,local)));
    }
    borrowed(post,value,ln(i+5,k,1),Perm::Frz,false)
}


pub open spec fn shared_field_entry(m: Mon, parent: Ptr, arg: Loan, size: int, field: Loan,
                                    result: Loan, offset: int, width: int) -> bool {
    &&& shared_return_entry(m, parent, arg, size, result)
    &&& field != arg && field != result && fresh_ok(m, field)
    &&& 0 <= offset && 0 <= width && offset + width <= size
}

/// The argument protector covers the complete frozen record. Both of the
/// callee's return loans designate only the selected field's bytes.
pub open spec fn shared_field_result(m: Mon, parent: Ptr, name: Loan, field: Loan,
                                     result: Loan, offset: int, width: int) -> (Mon, Ptr) {
    let arg = child(m, parent, name);
    let entered = borrowed(m, parent, name, Perm::Frz, true);
    let view = project(arg, offset, width);
    let borrowed_field = child(entered, view, field);
    let created = borrowed(entered, view, field, Perm::Frz, false);
    let tag = child(created, borrowed_field, result);
    let copied = borrowed(created, borrowed_field, result, Perm::Frz, false);
    (after_leave(copied, name, arg), tag)
}

pub open spec fn shared_field_tag(m: Mon, parent: Ptr, arg: Loan, field: Loan, result: Loan,
                                  offset: int, width: int) -> Ptr {
    shared_field_result(m, parent, arg, field, result, offset, width).1
}

pub open spec fn shared_field_exit(m: Mon, parent: Ptr, arg: Loan, field: Loan, result: Loan,
                                   offset: int, width: int) -> Mon {
    shared_field_result(m, parent, arg, field, result, offset, width).0
}

/// Read the pointer-sized slot, then create the return loan on the stored
/// referent. The two tags may designate different allocations or overlap.
pub open spec fn stored_slot_state(m: Mon, parent: Ptr, arg: Loan, offset: int, slot_width: int) -> Mon {
    let entered = borrowed(m, parent, arg, Perm::Frz, true);
    after_access(entered, project(child(m,parent,arg),offset,slot_width), false)
}

/// An incoming tag was created before this call can borrow its argument.
pub open spec fn existing_tag(m: Mon, tag: Ptr) -> bool {
    &&& tag.under ==> !(m.ws is NotYet)
    &&& tag.under_t ==> m.tmade
}

/// An uncreated loan cannot be protected. An active permission records an
/// earlier access at this byte, including initial ownership at allocation.
pub open spec fn consistent_permissions(m: Mon) -> bool {
    &&& m.ws is NotYet ==> !m.wprot
    &&& !m.tmade ==> !m.tprot
    &&& m.ws == W::Open(Perm::Act) ==> m.wacc
}

/// A contiguous interval in the caller's namespace. In loops each
/// invocation also has a fresh serial. Calls inside a provider reserve
/// disjoint subintervals. No watch is excluded by the choice of site.
pub open spec fn projection_name(base: Loan, offset: int) -> Loan {
    ln(base.site + offset, base.i, base.j)
}

pub open spec fn projection_member(z: Loan, base: Loan, count: int) -> bool {
    z.i == base.i && z.j == base.j && base.site <= z.site < base.site + count
}

pub open spec fn projection_entry(m: Mon, base: Loan, count: int) -> bool {
    &&& consistent_permissions(m)
    &&& projection_member(m.w, base, count) ==> m.ws is NotYet
    &&& projection_member(m.t, base, count) ==> !m.tmade
}

pub open spec fn projection_input(m: Mon, p: Ptr) -> bool {
    existing_tag(m, p) && access_ok(m, p, false)
}

pub open spec fn reserved(n: Mon) -> bool {
    n.ws == W::Open(Perm::Res) || n.ws == W::Open(Perm::ResC)
}

pub open spec fn projection_permission(n: Mon, mutable: bool) -> bool {
    n.ws is NotYet || n.ws == W::Open(Perm::Frz) || mutable && reserved(n)
}

/// The visible effect is the ordered reads of all frozen arguments.
/// W and T can independently select an internal loan. In that case the
/// callee still supplies its state, including the end of its protection.
pub open spec fn projection_frame(
    observed: Mon, n: Mon, base: Loan, count: int, mutable: bool,
) -> bool {
    let own_w = projection_member(n.w, base, count);
    let own_t = projection_member(n.t, base, count);
    &&& n.w == observed.w && n.t == observed.t && n.la == observed.la && n.l == observed.l
    &&& consistent_permissions(n)
    &&& if own_w {
        &&& !n.wprot
        &&& projection_permission(n, mutable)
    } else {
        &&& n.ws == observed.ws && n.wacc == observed.wacc
        &&& n.wprot == observed.wprot && n.tabove == observed.tabove
    }
    &&& if own_t {
        !n.tprot && (n.tmade ==> !(n.ta is Written))
    } else {
        &&& n.tmade == observed.tmade && n.tprot == observed.tprot
        &&& n.ta == observed.ta && n.tcell == observed.tcell
    }
}

pub open spec fn projection_result(
    n: Mon, base: Loan, count: int, source: Ptr, r: Ptr, mutable: bool,
) -> bool {
    let own_w = projection_member(n.w, base, count);
    let own_t = projection_member(n.t, base, count);
    &&& mutable && own_w && r.under ==> reserved(n)
    &&& r.alloc == source.alloc && r.lo == source.lo && r.hi == source.hi
    &&& r.alo == source.alo && r.ahi == source.ahi
    &&& projection_member(r.tag, base, count)
    &&& source.under || r.tag == n.w ==> r.under
    &&& source.under_t || r.tag == n.t ==> r.under_t
    &&& r.under ==> source.under || own_w
    &&& r.under_t ==> source.under_t || own_t
    &&& projection_input(n, r)
}


pub open spec fn projection_post(
    observed: Mon, n: Mon, base: Loan, count: int, source: Ptr, r: Ptr, mutable: bool,
) -> bool {
    &&& projection_frame(observed,n,base,count,mutable)
    &&& projection_result(n,base,count,source,r,mutable)
}

pub closed spec fn sealed_frozen_read(m: Mon, p: Ptr) -> Mon {
    after_access(m,p,false)
}

/// The returned state is the real read transition. In particular a read
/// through a tag whose creation already read the same bytes is idempotent.
pub proof fn checked_frozen_read(m: Mon, p: Ptr) -> (n: Mon)
    ensures
        n == sealed_frozen_read(m,p),
        after_access(m,p,false) == m ==> n == m,
        n.w == m.w && n.t == m.t && n.la == m.la && n.l == m.l,
        n.wprot == m.wprot && n.tprot == m.tprot && n.tmade == m.tmade,
        n.tabove == m.tabove && n.tcell == m.tcell,
        n.ws == (if hits(m,p) && !p.under { for_ws(false,m) } else { m.ws }),
        n.wacc == (m.wacc || hits(m,p) && p.under && m.ws is Open),
        n.ta == (if hits(m,p) && p.under_t && !(m.ta is Written) { TA::Read } else { m.ta }),
        consistent_permissions(m) ==> consistent_permissions(n),
{
    after_access(m,p,false)
}

#[verifier::opaque]
pub closed spec fn sealed_read_borrow(m: Mon, p: Ptr, a: Loan, prot: bool, reserve: bool) -> Mon {
    borrowed(m, p, a, init_perm(m, p, frz(), reserve, prot), prot)
}

pub open spec fn read_borrow_ok(m: Mon, p: Ptr, a: Loan) -> bool {
    fresh_ok(m, a) && access_ok(m, p, false)
}

/// Check the authorization and expose a field-by-field normal form.
/// In particular, a read through the new tag cannot activate it.
pub proof fn checked_read_borrow(m: Mon, p: Ptr, a: Loan, prot: bool, reserve: bool) -> (n: Mon)
    ensures
        read_borrow_ok(m, p, a) == borrow_ok(m, p, a, init_perm(m,p,frz(),reserve,prot)),
        n == sealed_read_borrow(m, p, a, prot, reserve),
        n.w == m.w && n.t == m.t && n.la == m.la && n.l == m.l,
        n.wprot == (if a == m.w { prot } else { m.wprot }),
        n.tprot == (if a == m.t { prot } else { m.tprot }),
        n.tmade == (m.tmade || a == m.t),
        n.tabove == (if a == m.w { p.under_t } else { m.tabove }),
        n.tcell == (m.tcell && a != m.t),
        n.ws == (if a == m.w { W::Open(if reserve { Perm::Res } else { Perm::Frz }) }
                 else if hits(m,p) && !p.under { for_ws(false, m) } else { m.ws }),
        n.wacc == (if a == m.w { hits(m,p) } else { m.wacc || hits(m,p) && p.under && m.ws is Open }),
        n.ta == (if a == m.t { if hits(m,p) { TA::Read } else { TA::Nothing } }
                 else if hits(m,p) && p.under_t && !(m.ta is Written) { TA::Read } else { m.ta }),
        consistent_permissions(m) && read_borrow_ok(m, p, a) && existing_tag(m, p) ==> {
            &&& consistent_permissions(n)
            &&& projection_input(n, child(m,p,a))
            &&& after_access(n,child(m,p,a),false) == n
            &&& (n.ws is Ended) == (m.ws is Ended)
            &&& (n.ws is NotYet) == (m.ws is NotYet && a != m.w)
            &&& n.ws == W::Open(Perm::Act) ==> m.ws == W::Open(Perm::Act)
        },
{
    reveal(sealed_read_borrow);
    borrowed(m, p, a, init_perm(m, p, frz(), reserve, prot), prot)
}
/// A private frame may have many independently selected parents. Expose
/// the consequences needed for the next read, leaving the full transition
/// sealed. This avoids unfolding the permission automaton for every earlier
/// parent at every later obligation.
pub proof fn checked_shared_step(m: Mon, p: Ptr, a: Loan, prot: bool, reserve: bool) -> (n: Mon)
    ensures
        n == sealed_read_borrow(m,p,a,prot,reserve),
        consistent_permissions(m) && read_borrow_ok(m,p,a) && existing_tag(m,p) ==> {
            &&& n.w == m.w && n.t == m.t && n.la == m.la && n.l == m.l
            &&& n.wprot == (if a == m.w { prot } else { m.wprot })
            &&& n.tprot == (if a == m.t { prot } else { m.tprot })
            &&& n.tmade == (m.tmade || a == m.t)
            &&& consistent_permissions(n)
            &&& (n.ws is NotYet) == (m.ws is NotYet && a != m.w)
            &&& (n.ws is Ended) == (m.ws is Ended)
            &&& n.ws == W::Open(Perm::Act) ==> m.ws == W::Open(Perm::Act) && (p.under || !hits(m,p))
            &&& (n.ta is Written) == (m.ta is Written && a != m.t)
            &&& a == m.t && !hits(m,p) ==> n.ta is Nothing
            &&& n.ta is Nothing || a == m.t || !(m.ta is Nothing)
                || hits(m,p) && p.under_t
        },
{
    checked_read_borrow(m,p,a,prot,reserve)
}

/// A read-only caller proves this sufficient condition at each protector
/// before it removes any protection. This check does not apply to writers.
pub open spec fn end_read_ok(m: Mon, name: Loan, tag: Ptr) -> bool {
    &&& name == m.t ==> m.tprot
    &&& end_reaches(m,name,tag) ==> for_ws(m.ta is Written, m) == m.ws
}
pub proof fn checked_read_end(m: Mon, name: Loan, tag: Ptr) -> (n: Mon)
    ensures n == m, end_read_ok(m,name,tag) ==> leave_ok(m,name,tag) && n == end_access(m,name,tag),
{
    m
}

/// Keep the external reads and concrete events in lockstep. The watches
/// may select private loans independently, including protected parameters.
#[verifier::opaque]
pub open spec fn projection_state(o: Mon, n: Mon, b: Loan, k: int, mutable: bool) -> bool {
    &&& o.w == n.w && o.t == n.t && o.la == n.la && o.l == n.l
    &&& consistent_permissions(n)
    &&& if projection_member(o.w,b,k) {
        projection_permission(n, mutable)
    } else {
        &&& n.ws == o.ws && n.wacc == o.wacc
        &&& n.wprot == o.wprot && n.tabove == o.tabove
    }
    &&& if projection_member(o.t,b,k) {
        n.tmade ==> !(n.ta is Written)
    } else {
        &&& n.tmade == o.tmade && n.tprot == o.tprot
        &&& n.ta == o.ta && n.tcell == o.tcell
    }
}
pub open spec fn read_done(o: Mon, b: Loan, k: int, p: Ptr) -> bool {
    let t = after_access(o,p,false);
    &&& projection_member(o.w,b,k) || (o.ws == t.ws && o.wacc == t.wacc)
    &&& projection_member(o.t,b,k) || o.ta == t.ta
}

pub proof fn projection_advance(o: Mon, n: Mon, b: Loan, k: int, p: Ptr, a: Loan, prot: bool, repeated: bool, reserve: bool, mutable: bool)
    -> (m: Mon)
    ensures
        m == sealed_read_borrow(n,p,a,prot,reserve),
        projection_state(o,n,b,k,mutable) && projection_member(a,b,k) && (reserve ==> mutable)
            && read_borrow_ok(n,p,a) && existing_tag(n,p) && (!repeated || read_done(o,b,k,p)) ==> {
            let next = if repeated { o } else { after_access(o,p,false) };
            &&& projection_state(next,m,b,k,mutable)
            &&& consistent_permissions(m)
            &&& read_done(next,b,k,child(n,p,a))
            &&& m.w == n.w && m.t == n.t && m.la == n.la && m.l == n.l
            &&& m.wprot == (if a == n.w { prot } else { n.wprot })
            &&& m.tprot == (if a == n.t { prot } else { n.tprot })
            &&& m.tmade == (n.tmade || a == n.t)
            &&& m.ws == (if a == n.w { W::Open(if reserve { Perm::Res } else { Perm::Frz }) }
                 else if hits(n,p) && !p.under { for_ws(false, n) } else { n.ws })
            &&& m.ta == (if a == n.t { if hits(n,p) { TA::Read } else { TA::Nothing } }
                 else if hits(n,p) && p.under_t && !(n.ta is Written) { TA::Read } else { n.ta })
            &&& (m.ws is NotYet) == (n.ws is NotYet && a != n.w)
            &&& (m.ws is Ended) == (n.ws is Ended)
            &&& m.ws == W::Open(Perm::Act) ==> n.ws == W::Open(Perm::Act)
            &&& projection_input(m, child(n,p,a))
        },
{
    reveal(projection_state);
    checked_read_borrow(n,p,a,prot,reserve)
}

/// A later materialization can only read through an existing leaf.
/// The full transition is sealed to keep a chain of such copies linear.
pub proof fn projection_copy(o: Mon, n: Mon, b: Loan, k: int, p: Ptr, a: Loan, reserve: bool, mutable: bool)
    -> (m: Mon)
    ensures
        m == sealed_read_borrow(n,p,a,false,reserve),
        projection_state(o,n,b,k,mutable) && projection_member(a,b,k) && (reserve ==> mutable)
            && read_borrow_ok(n,p,a) && existing_tag(n,p) && read_done(o,b,k,p) ==> {
            &&& projection_state(o,m,b,k,mutable)
            &&& read_done(o,b,k,child(n,p,a))
            &&& consistent_permissions(m)
            &&& m.w == n.w && m.t == n.t && m.la == n.la && m.l == n.l
            &&& m.wprot == n.wprot && m.tprot == n.tprot
            &&& m.tmade == (n.tmade || a == n.t)
            &&& (m.ws is NotYet) == (n.ws is NotYet && a != n.w)
            &&& (m.ws is Ended) == (n.ws is Ended)
            &&& reserved(m) == (reserved(n) || a == n.w && reserve)
            &&& m.ws == W::Open(Perm::Act) ==> n.ws == W::Open(Perm::Act)
            &&& m.ta is Nothing || !(n.ta is Nothing) || hits(n,p) && (p.under_t || a == n.t)
        },
{
    reveal(projection_state);
    projection_advance(o,n,b,k,p,a,false,true,reserve,mutable)
}

pub proof fn projection_begin(m: Mon, b: Loan, k: int, mutable: bool)
    ensures projection_entry(m,b,k) ==> projection_state(m,m,b,k,mutable),
{ reveal(projection_state); }

/// A read at the end of a protector can conflict with a younger
/// reservation which did not exist when the protecting loan was created.
/// Perform the real end access, while every protector is still installed.
pub open spec fn projection_end_ok(n: Mon, a: Loan, p: Ptr, b: Loan, k: int) -> bool {
    &&& leave_ok(n,a,p)
    &&& !projection_member(n.w,b,k) ==> end_access(n,a,p).ws == n.ws
}

/// For whole-slot transfers, each protected tag has seen only its
/// original range. Its visible read has already been accounted for.
pub open spec fn projection_read_exit(o: Mon, n: Mon, b: Loan, k: int, a: Loan, p: Ptr) -> bool {
    &&& read_done(o,b,k,p)
    &&& a == n.t ==> n.tprot && n.tmade && (n.ta is Nothing || hits(n,p))
}

#[verifier::opaque]
pub closed spec fn sealed_end(n: Mon, a: Loan, p: Ptr) -> Mon {
    end_access(n,a,p)
}

pub proof fn projection_read_end(o: Mon, n: Mon, b: Loan, k: int, a: Loan, p: Ptr, mutable: bool)
    -> (r: Mon)
    ensures
        r == sealed_end(n,a,p),
        projection_state(o,n,b,k,mutable) && projection_member(a,b,k)
            && projection_read_exit(o,n,b,k,a,p) ==> {
            &&& projection_end_ok(n,a,p,b,k)
            &&& projection_state(o,r,b,k,mutable)
            &&& r.w == n.w && r.t == n.t && r.la == n.la && r.l == n.l
            &&& r.wprot == n.wprot && r.tprot == n.tprot && r.tmade == n.tmade
            &&& r.ta == n.ta && consistent_permissions(r)
            &&& reserved(n) == reserved(r)
            &&& (r.ws is NotYet) == (n.ws is NotYet)
            &&& (r.ws is Ended) == (n.ws is Ended)
            &&& (r.ws == W::Open(Perm::Act)) == (n.ws == W::Open(Perm::Act))
        },
{
    reveal(projection_state);
    reveal(sealed_end);
    end_access(n,a,p)
}

pub proof fn projection_end(o: Mon, n: Mon, b: Loan, k: int, a: Loan, p: Ptr, mutable: bool)
    -> (r: Mon)
    ensures
        r == end_access(n,a,p),
        projection_state(o,n,b,k,mutable) && projection_member(a,b,k)
            && projection_end_ok(n,a,p,b,k) ==> {
            &&& projection_state(o,r,b,k,mutable)
            &&& reserved(n) ==> reserved(r)
            &&& !(n.ws is Ended) ==> !(r.ws is Ended)
        },
{
    reveal(projection_state);
    end_access(n,a,p)
}

pub proof fn projection_close(o: Mon,n: Mon,b: Loan,k: int,a: Loan,mutable: bool)
    -> (r: Mon)
    ensures
        r == unprotect(n,a),
        projection_state(o,n,b,k,mutable) && projection_member(a,b,k) ==> projection_state(o,r,b,k,mutable),
{
    reveal(projection_state);
    unprotect(n,a)
}
/// Independently of the number of returned pointers the caller gets one
/// outcome for both watches. Every result is checked against this state.
pub proof fn projection_finish(o: Mon, n: Mon, b: Loan, k: int, mutable: bool)
    ensures
        projection_state(o,n,b,k,mutable)
            && (projection_member(n.w,b,k) ==> !n.wprot)
            && (projection_member(n.t,b,k) ==> !n.tprot)
        ==> projection_frame(o,n,b,k,mutable),
{ reveal(projection_state); }

/// The exit obligation. Retain the result's dynamic identity and both
/// ancestry bits, even though the internal events are private.
pub proof fn projection_done(o: Mon, n: Mon, b: Loan, k: int, p: Ptr, r: Ptr, mutable: bool)
    ensures
        ({
            &&& projection_state(o,n,b,k,mutable)
            &&& projection_member(n.w,b,k) ==> !n.wprot
            &&& mutable && r.under && projection_member(n.w,b,k) ==> reserved(n)
            &&& projection_member(n.t,b,k) ==> !n.tprot
            &&& r.alloc == p.alloc && r.lo == p.lo && r.hi == p.hi
            &&& r.alo == p.alo && r.ahi == p.ahi
            &&& projection_member(r.tag,b,k)
            &&& p.under || r.tag == n.w ==> r.under
            &&& p.under_t || r.tag == n.t ==> r.under_t
            &&& r.under ==> p.under || projection_member(n.w,b,k)
            &&& r.under_t ==> p.under_t || projection_member(n.t,b,k)
            &&& projection_input(n,r)
        }) ==> projection_post(o,n,b,k,p,r,mutable),
{ reveal(projection_state); }

pub proof fn still_read(o: Mon, b: Loan, k: int, p: Ptr, q: Ptr)
    ensures read_done(o,b,k,p) ==> read_done(after_access(o,q,false),b,k,p),
{}

pub proof fn projection_absorb_frame(
    o: Mon, before: Mon, b: Loan, k: int, n: Mon, sub: Loan, count: int, mutable: bool, inner: bool,
)
    ensures
        projection_state(o,before,b,k,mutable) && (inner ==> mutable)
        && projection_member(sub,b,k) && sub.site + count <= b.site + k
        && projection_frame(before,n,sub,count,inner)
        ==> projection_state(o,n,b,k,mutable),
{ reveal(projection_state); }

pub proof fn projection_absorb_result(
    o: Mon, n: Mon, b: Loan, k: int, sub: Loan, count: int, p: Ptr, tag: Ptr, mutable: bool, reserve: bool,
)
    ensures
        projection_state(o,n,b,k,mutable) && projection_member(sub,b,k)
        && sub.site + count <= b.site + k && projection_result(n,sub,count,p,tag,reserve)
        && read_done(o,b,k,p) ==> read_done(o,b,k,tag),
{ reveal(projection_state); }

pub proof fn projection_absorb(o: Mon, before: Mon, b: Loan, k: int, n: Mon, sub: Loan, count: int, p: Ptr, tag: Ptr, mutable: bool)
    ensures
        projection_state(o,before,b,k,mutable)
        && projection_member(sub,b,k) && sub.site + count <= b.site + k
        && projection_post(before,n,sub,count,p,tag,mutable)
        && read_done(o,b,k,p) ==> {
            &&& projection_state(o,n,b,k,mutable)
            &&& read_done(o,b,k,tag)
        },
{ reveal(projection_state); }
pub proof fn projection_visible(o: Mon, n: Mon, b: Loan, k: int, p: Ptr, mutable: bool)
    ensures projection_state(o,n,b,k,mutable) && read_done(o,b,k,p)
        ==> projection_state(o,after_access(n,p,false),b,k,mutable),
{ reveal(projection_state); }

/// Straight-line activations reserve a namespace for their internal retags.
/// The watch can choose any site in that namespace, including this argument.
pub open spec fn fresh_frame(m: Mon, parent: Ptr, frame: int) -> bool {
    &&& existing_tag(m, parent)
    &&& consistent_permissions(m)
    &&& m.w.j == 1 && m.w.i == frame ==> m.ws is NotYet
    &&& m.t.j == 1 && m.t.i == frame ==> !m.tmade
}

pub open spec fn shared_frame_entry(m: Mon, parent: Ptr, frame: int, width: int) -> bool {
    fresh_frame(m, parent, frame) && shared_scalar_entry(m, parent, ln(0, frame, 1), width)
}

pub open spec fn mutable_frame_entry(m: Mon, parent: Ptr, frame: int, width: int) -> bool {
    // A writable range of a plain scalar cannot come from a frozen
    // immutable static (namespace 2) or a promoted immutable slot (3).
    // Shared parameters have no such restriction. Check this premise
    // against the actual allocation at every caller of a mutable frame.
    &&& parent.alloc.j != 2 && parent.alloc.j != 3
    &&& fresh_frame(m, parent, frame)
    &&& mut_scalar_entry(m, parent, ln(0, frame, 1), width, true)
}

/// At a watched byte, zero or more writes through subranges of the same
/// argument either miss the byte throughout or have the effect of one write.
pub open spec fn loop_writes_from(start: Mon, current: Mon, arg: Ptr) -> bool {
    current == start || current == after_access(start, arg, true)
}

/// A stored shared scalar is live and readable at function entry. Its
/// allocation can coincide with the outer argument's allocation.
pub open spec fn shared_frame_field(m: Mon, p: Ptr, width: int) -> bool {
    &&& existing_tag(m, p)
    &&& p.hi - p.lo == width
    &&& access_ok(m, p, false)
}

/// Watches keep their identity across a call. All protectors created in this
/// straight-line activation have ended when it returns its scalar result.
pub open spec fn shared_frame_closed(entry: Mon, m: Mon, frame: int) -> bool {
    &&& consistent_permissions(m)
    &&& entry.w == m.w && entry.t == m.t && entry.la == m.la && entry.l == m.l
    &&& m.w.j == 1 && m.w.i == frame ==> !m.wprot
    &&& m.t.j == 1 && m.t.i == frame ==> !m.tprot
    &&& !(m.w.j == 1 && m.w.i == frame) ==> m.wprot == entry.wprot
    &&& !(m.t.j == 1 && m.t.i == frame) ==> (m.tprot == entry.tprot && m.tmade == entry.tmade)
}

/// Outside the private namespace, match both watched components against
/// one and the same action. Newly allocated internal loans may be watched
/// too. Their protection has ended and no pointer escapes this activation.
pub open spec fn visible_frame_step(expected: Mon, m: Mon, frame: int) -> bool {
    &&& !(m.w.j == 1 && m.w.i == frame) ==> {
        &&& m.ws == expected.ws
        &&& m.wacc == expected.wacc
        &&& m.tabove == expected.tabove
    }
    &&& !(m.t.j == 1 && m.t.i == frame) ==> m.ta == expected.ta && m.tcell == expected.tcell
}

/// The checked scalar can read its argument or, with a mutable argument,
/// write to it. A callback may also read an immutable static. On those
/// allocations we preserve lifetime and freshness, while allowing the
/// additional foreign reads. The incoming watch is never reselected.
pub open spec fn scalar_frame_post(entry: Mon, m: Mon, frame: int, parent: Ptr, mutable: bool) -> bool {
    &&& shared_frame_closed(entry, m, frame)
    &&& if entry.la.j == 2 || entry.la.j == 3 {
        !(m.w.j == 1 && m.w.i == frame) ==> {
            &&& (m.ws is NotYet) == (entry.ws is NotYet)
            &&& (m.ws is Ended) == (entry.ws is Ended)
            &&& m.ws == W::Open(Perm::Act) ==> entry.ws == W::Open(Perm::Act)
        }
    } else {
        ||| visible_frame_step(after_access(entry, parent, false), m, frame)
        ||| mutable && visible_frame_step(after_access(entry, parent, true), m, frame)
    }
}

/// Calls in an isolated activation reserve one numerical key per dynamic
/// visit. The loop serial is shared by all the sites in the activation.
pub open spec fn frame_key(name: Loan, repeating: bool) -> int {
    if repeating { name.i } else { name.site }
}

pub open spec fn shared_stored_entry(m: Mon, parent: Ptr, arg: Loan, size: int, result: Loan,
                                     stored: Ptr, offset: int, slot_width: int, width: int) -> bool {
    &&& shared_return_entry(m,parent,arg,size,result)
    &&& existing_tag(m,stored)
    &&& 0 <= offset && 0 <= slot_width && offset + slot_width <= size
    &&& stored.hi - stored.lo == width
    &&& access_ok(borrowed(m,parent,arg,Perm::Frz,true),project(child(m,parent,arg),offset,slot_width),false)
    &&& borrow_ok(stored_slot_state(m,parent,arg,offset,slot_width),stored,result,Perm::Frz)
}

pub open spec fn shared_stored_tag(m: Mon, parent: Ptr, arg: Loan, result: Loan,
                                   stored: Ptr, offset: int, slot_width: int, width: int) -> Ptr {
    child(stored_slot_state(m,parent,arg,offset,slot_width),stored,result)
}

pub open spec fn shared_stored_exit(m: Mon, parent: Ptr, arg: Loan, result: Loan,
                                    stored: Ptr, offset: int, slot_width: int, width: int) -> Mon {
    let read = stored_slot_state(m,parent,arg,offset,slot_width);
    after_leave(borrowed(read,stored,result,Perm::Frz,false),arg,child(m,parent,arg))
}

pub open spec fn mut_scalar_entry(m: Mon, parent: Ptr, name: Loan, width: int, may_write: bool) -> bool {
    &&& parent.hi - parent.lo == width
    &&& borrow_ok(m, parent, name, Perm::Res)
    &&& may_write ==> access_ok(m, parent, true)
}

/// For one frozen scalar, repeated accesses through the protected argument
/// have the same pointwise effect as the first write, or as entry alone if it
/// was only read. The compiler checks this relation on every normal return.
pub open spec fn mut_scalar_exit(m: Mon, parent: Ptr, name: Loan, wrote: bool) -> Mon {
    let arg = child(m, parent, name);
    let entry = borrowed(m, parent, name, Perm::Res, true);
    let last = if wrote { after_access(entry, arg, true) } else { entry };
    after_leave(last, name, arg)
}

/// Replay checked accesses through the protected argument in source evaluation order.
pub ghost struct RecordAccess {
    pub tag: Ptr,
    pub state: Mon,
    pub allowed: bool,
}

/// An ordered contract for a sequence of protected, frozen scalar parameters.
pub ghost struct SharedAccesses { pub state: Mon, pub allowed: bool }

pub open spec fn shared_begin(m: Mon) -> SharedAccesses {
    SharedAccesses { state: m, allowed: true }
}
pub open spec fn shared_enter(a: SharedAccesses, parent: Ptr, name: Loan, width: int) -> SharedAccesses {
    SharedAccesses { state: borrowed(a.state,parent,name,Perm::Frz,true),
                     allowed: a.allowed && shared_scalar_entry(a.state,parent,name,width) }
}
/// A forwarding provider operates on the complete input ranges. It need
/// not know their sizes. The call site must supply frozen, full-range tags.
pub open spec fn group_enter_frozen(a: SharedAccesses, parent: Ptr, name: Loan) -> SharedAccesses {
    shared_enter(a, parent, name, parent.hi - parent.lo)
}

/// A read-only promoted slot containing `&()` has pointer width. It
/// predates the call and is distinct from stack storage. The projection
/// rule neither writes the slot nor lets its address escape. Sharing an
/// immutable promotion across uses is therefore unobservable here.
pub open spec fn promoted_root() -> Loan { ln(0, 0, 3) }

pub open spec fn thin_pointer_bytes() -> int { (usize::BITS as int) / 8 }

pub open spec fn promoted_slot(m: Mon) -> Ptr {
    owner(m, promoted_root(), thin_pointer_bytes())
}

pub open spec fn promoted_world(m: Mon) -> bool {
    static_world(m, promoted_root(), thin_pointer_bytes())
}

pub open spec fn shared_read(a: SharedAccesses, tag: Ptr) -> SharedAccesses {
    SharedAccesses { state: after_access(a.state,tag,false), allowed: a.allowed && access_ok(a.state,tag,false) }
}
pub open spec fn group_enter_mut(a: SharedAccesses, parent: Ptr, name: Loan, width: int) -> SharedAccesses {
    SharedAccesses { state: borrowed(a.state,parent,name,Perm::Res,true),
                     allowed: a.allowed && parent.hi - parent.lo == width && borrow_ok(a.state,parent,name,Perm::Res) }
}
pub open spec fn group_write(a: SharedAccesses, tag: Ptr) -> SharedAccesses {
    SharedAccesses { state: after_access(a.state,tag,true), allowed: a.allowed && access_ok(a.state,tag,true) }
}
pub open spec fn group_access_if(a: SharedAccesses, tag: Ptr, write: bool, take: bool) -> SharedAccesses {
    if !take { a } else if write { group_write(a,tag) } else { shared_read(a,tag) }
}
pub open spec fn shared_end_access(a: SharedAccesses, name: Loan, tag: Ptr) -> SharedAccesses {
    SharedAccesses { state: end_access(a.state,name,tag), allowed: a.allowed && leave_ok(a.state,name,tag) }
}
pub open spec fn shared_unprotect(a: SharedAccesses, name: Loan) -> SharedAccesses {
    SharedAccesses { state: unprotect(a.state,name), ..a }
}
pub open spec fn shared_group_allowed(a: SharedAccesses) -> bool { a.allowed }
pub open spec fn shared_group_state(a: SharedAccesses) -> Mon { a.state }

/// Return-place retags run after protecting every argument and before ending any protector.
pub open spec fn group_return_start(a: SharedAccesses, selected: Ptr) -> RecordAccess {
    RecordAccess { state: a.state, allowed: a.allowed, tag: selected }
}

pub open spec fn group_return_copy(a: RecordAccess, name: Loan) -> RecordAccess {
    RecordAccess {
        state: borrowed(a.state, a.tag, name, Perm::Frz, false),
        allowed: a.allowed && borrow_ok(a.state, a.tag, name, Perm::Frz),
        tag: child(a.state, a.tag, name),
    }
}

pub open spec fn group_return_reborrow(a: RecordAccess, name: Loan) -> RecordAccess {
    RecordAccess {
        state: borrowed(a.state, a.tag, name, Perm::Res, false),
        allowed: a.allowed && borrow_ok(a.state, a.tag, name, Perm::Res),
        tag: child(a.state, a.tag, name),
    }
}

pub open spec fn group_return_tag(a: RecordAccess) -> Ptr { a.tag }

pub open spec fn group_return_accesses(a: RecordAccess) -> SharedAccesses {
    SharedAccesses { state: a.state, allowed: a.allowed }
}

pub open spec fn record_enter(m: Mon, p: Ptr, n: Loan) -> RecordAccess {
    RecordAccess { tag: child(m,p,n), state: borrowed(m,p,n,Perm::Res,true),
                   allowed: borrow_ok(m,p,n,Perm::Res) }
}

pub open spec fn record_step(a: RecordAccess, offset: int, width: int, write: bool) -> RecordAccess {
    let field = project(a.tag,offset,width);
    RecordAccess { state: after_access(a.state,field,write),
                   allowed: a.allowed && 0 <= offset && 0 <= width && offset + width <= a.tag.hi - a.tag.lo
                       && access_ok(a.state,field,write), ..a }
}

/// The slot was loaded through the holder. This access is in the allocation
/// designated by the reference value that the slot held.
pub open spec fn record_referent(a: RecordAccess, tag: Ptr, width: int, write: bool) -> RecordAccess {
    RecordAccess { state: after_access(a.state, tag, write),
                   allowed: a.allowed && tag.hi - tag.lo == width && access_ok(a.state, tag, write), ..a }
}

/// An unprotected operand created inside a wrapper around a checked scalar call.
pub open spec fn nested_operand(a: RecordAccess, parent: Ptr, name: Loan) -> RecordAccess {
    RecordAccess { state: borrowed(a.state,parent,name,Perm::Res,false),
                   allowed: a.allowed && borrow_ok(a.state,parent,name,Perm::Res), ..a }
}

pub open spec fn nested_leaf(a: RecordAccess,parent: Ptr,name: Loan,width: int,writes: bool) -> RecordAccess {
    RecordAccess { state: mut_scalar_exit(a.state,parent,name,writes),
                   allowed: a.allowed && mut_scalar_entry(a.state,parent,name,width,writes), ..a }
}

pub open spec fn record_entry(a: RecordAccess, arg: Loan, size: int) -> bool {
    a.tag.hi - a.tag.lo == size && a.allowed && leave_ok(a.state,arg,a.tag)
}

/// Rust checks the element index even when the element occupies zero bytes.
pub open spec fn slice_step(a: RecordAccess, index: int, count: int, width: int, write: bool) -> RecordAccess {
    let next = record_step(a, index * width, width, write);
    RecordAccess { allowed: next.allowed && 0 <= index < count, ..next }
}

pub open spec fn mut_slice_entry(a: RecordAccess, arg: Loan, count: int, width: int) -> bool {
    count >= 0 && width >= 0 && record_entry(a, arg, count * width)
}

pub open spec fn record_exit(a: RecordAccess, arg: Loan) -> Mon {
    after_leave(a.state,arg,a.tag)
}


/// A protected copy and transfer have the same external reads as a
/// reborrow of the parent. Keep both dynamic names observable.
pub open spec fn copy_return_tag(m: Mon, p: Ptr, a: Loan, r: Loan) -> Ptr {
    child(m,child(m,p,a),r)
}

pub closed spec fn sealed_copy_exit(m: Mon, p: Ptr, a: Loan, r: Loan) -> Mon {
    shared_return_exit(m,p,a,r)
}

pub proof fn checked_copy_exit(m: Mon, p: Ptr, a: Loan, r: Loan) -> (n: Mon)
    ensures
        n == sealed_copy_exit(m,p,a,r),
        copy_return_tag(m,p,a,r) == shared_return_tag(m,p,a,r),
        consistent_permissions(m) && existing_tag(m,p) && read_borrow_ok(m,p,a)
            && fresh_ok(m,r) && a != r ==> {
            &&& n.w == m.w && n.t == m.t && n.la == m.la && n.l == m.l
            &&& n.wprot == m.wprot && n.tprot == m.tprot
            &&& n.tmade == (m.tmade || a == m.t || r == m.t)
            &&& (n.ws is NotYet) == (m.ws is NotYet && a != m.w && r != m.w)
            &&& (n.ws is Ended) == (m.ws is Ended)
            &&& consistent_permissions(n)
            &&& projection_input(n,copy_return_tag(m,p,a,r))
            &&& n.ws == (if a == m.w || r == m.w { W::Open(Perm::Frz) }
                else if hits(m,p) && !p.under { for_ws(false,m) } else { m.ws })
            &&& n.wacc == (if a == m.w || r == m.w { hits(m,p) }
                else { m.wacc || hits(m,p) && p.under && m.ws is Open })
            &&& n.tabove == (if a == m.w { p.under_t }
                else if r == m.w { p.under_t || a == m.t } else { m.tabove })
            &&& n.tcell == (m.tcell && a != m.t && r != m.t)
            &&& n.ta == (if a == m.t || r == m.t { if hits(m,p) { TA::Read } else { TA::Nothing } }
                else if hits(m,p) && p.under_t && !(m.ta is Written) { TA::Read } else { m.ta })
        },
{
    shared_return_exit(m,p,a,r)
}

/// Loop head for a protected frozen argument with no nested reborrows.
/// Entry already read the argument. On one watched byte, repeated writes
/// through that same tag have the effect of the first write.
pub open spec fn scalar_loop_state(initial: Mon, current: Mon, parent: Ptr, arg: Ptr,
                                   name: Loan, mutable: bool, may_write: bool) -> bool {
    let entered = borrowed(initial, parent, name, if mutable { Perm::Res } else { Perm::Frz }, true);
    &&& arg == child(initial, parent, name)
    &&& (current == entered || (may_write && current == after_access(entered, arg, true)))
}

/// At a loop head in an isolated frame, every name with a serial number
/// at least `next` is still fresh. Protected call arguments have returned.
pub open spec fn local_loop_state(initial: Mon, m: Mon, next: int) -> bool {
    &&& consistent_permissions(m)
    &&& m.w == initial.w && m.t == initial.t && m.la == initial.la && m.l == initial.l
    &&& 0 <= next
    &&& next <= m.w.i ==> m.ws is NotYet
    &&& next <= m.t.i ==> !m.tmade
    &&& !m.wprot && !m.tprot
}

/// The extent and ancestry of a live owner's tag survive the loop. The
/// active permission is needed at bytes inside this allocation.
pub open spec fn local_loop_owner(m: Mon, p: Ptr, width: int, next: int) -> bool {
    &&& existing_tag(m, p) && p.tag == p.alloc
    &&& p.alloc.i < next
    &&& p.lo == p.alo && p.hi == p.ahi && p.hi - p.lo == width && in_bounds(p)
    &&& p.under == (p.alloc == m.w) && p.under_t == (p.alloc == m.t)
    &&& hits(m, p) && p.under ==> m.ws == W::Open(Perm::Act)
}

/// Simultaneously live local owners born at different source sites have
/// distinct allocations, including when the loop proof forgets their values.
pub open spec fn allocated_at(p: Ptr, site: int) -> bool {
    p.alloc.site == site
}

/// A read through this immutable child is also an own read for every watched
/// ancestor of its owner. Both operands stay usable on this read-only loop.
pub open spec fn local_loop_shared(m: Mon, owner: Ptr, child: Ptr) -> bool {
    &&& owner.under ==> child.under
    &&& access_ok(m, child, false)
}

/// A reference into a live local allocation descends from its owner loan.
pub open spec fn local_owner_ancestry(owner: Ptr, r: Ptr) -> bool {
    owner.alloc == r.alloc ==> {
        &&& owner.under ==> r.under
        &&& owner.under_t ==> r.under_t
    }
}

/// The current loan of a loop-carried reference designates a known source
/// place. A reborrow can change either ancestry bit on each iteration.
pub open spec fn local_loop_origin(source: Ptr, r: Ptr) -> bool {
    &&& r.alloc == source.alloc && r.lo == source.lo && r.hi == source.hi
    &&& r.alo == source.alo && r.ahi == source.ahi
    &&& source.under ==> r.under
    &&& source.under_t ==> r.under_t
}

pub open spec fn local_loop_reference(m: Mon, source: Ptr, r: Ptr, write: bool) -> bool {
    local_loop_origin(source, r) && access_ok(m, r, write)
}

} // verus!
