//! Proofs for transferring pointer leaves through by-value aggregates.
//! Every step exposes only the consequences used in the next step.
//! The hidden state is still the concrete Tree Borrows transition.
use super::*;


verus! {
/// One straight-line transfer of a value containing pointer leaves.
/// The protected arguments occupy the first sites. Only the prefix of
/// `released` argument protectors has been removed. `visible` folds
/// entry reads in order, `current` follows the actual retags.
pub ghost struct Transfer {
    pub entry: Mon, pub visible: Mon, pub current: Mon,
    pub base: Loan, pub count: int, pub used: int, pub args: int, pub ended: int, pub released: int,
}

#[verifier::opaque]
pub open spec fn transfer_valid(a: Transfer) -> bool {
    let n = a.current;
    let o = a.visible;
    let e = a.entry;
    let b = a.base;
    let k = a.count;
    &&& 0 <= a.released <= a.ended <= a.args <= a.used <= k
    &&& a.released > 0 ==> a.ended == a.args
    &&& projection_entry(e,b,k)
    &&& projection_state(o,n,b,k,true)
    &&& o.w == e.w && o.t == e.t && o.la == e.la && o.l == e.l
    &&& o.wprot == e.wprot && o.tprot == e.tprot && o.tmade == e.tmade
    &&& (n.ws is Ended) == (e.ws is Ended)
    &&& n.ws is NotYet ==> e.ws is NotYet
    &&& n.ws == W::Open(Perm::Act) ==> e.ws == W::Open(Perm::Act)
    &&& e.tmade ==> n.tmade
    &&& if projection_member(n.w,b,k) {
        &&& n.wprot == (projection_member(n.w,b,a.args) && n.w.site >= b.site + a.released)
        &&& n.w.site >= b.site + a.used ==> n.ws is NotYet
    } else { n.wprot == e.wprot }
    &&& if projection_member(n.t,b,k) {
        &&& n.tprot == (projection_member(n.t,b,a.args) && n.t.site >= b.site + a.released)
        &&& n.t.site >= b.site + a.used ==> !n.tmade
    } else { n.tprot == e.tprot }
}

/// A carried pointer still has its source's range and ancestry. If it
/// aliases the watched protector at the watched byte, its creation has
/// already accounted for the read.
#[verifier::opaque]
pub open spec fn carries(a: Transfer, source: Ptr, p: Ptr, reserve: bool) -> bool {
    &&& projection_result(a.current,a.base,a.count,source,p,reserve)
    &&& read_done(a.visible,a.base,a.count,p)
    &&& p.under_t && hits(a.current,p) ==> !(a.current.ta is Nothing)
}

#[verifier::opaque]
pub open spec fn guard_at(a: Transfer, i: int, p: Ptr) -> bool {
    &&& 0 <= i < a.args
    &&& read_done(a.visible,a.base,a.count,p)
    &&& a.current.t == projection_name(a.base,i) && !(a.current.ta is Nothing) ==> hits(a.current,p)
}

/// The facts needed by all *other* leaves at a step. The observation
/// advances only on entry and only by a read of `q`.
#[verifier::opaque]
pub open spec fn transfer_link(a: Transfer, c: Transfer, q: Ptr) -> bool {
    let n = a.current;
    let r = c.current;
    &&& c.entry == a.entry && a.base == c.base && a.count == c.count && a.args <= c.args
    &&& c.visible == a.visible || c.visible == after_access(a.visible,q,false)
    &&& n.w == r.w && n.t == r.t && n.la == r.la && n.l == r.l
    &&& n.tmade ==> r.tmade
    &&& n.tmade && !(n.ta is Nothing) ==> !(r.ta is Nothing)
    &&& projection_member(n.t,a.base,a.count) && n.tprot && n.ta is Nothing ==> r.ta is Nothing
    &&& r.ws is NotYet ==> n.ws is NotYet
    &&& (n.ws is Ended) == (r.ws is Ended)
    &&& reserved(n) ==> reserved(r)
    &&& r.ws == W::Open(Perm::Act) ==> n.ws == W::Open(Perm::Act) && r.wprot == n.wprot
}

pub proof fn transfer_keep(a: Transfer, c: Transfer, q: Ptr, source: Ptr, p: Ptr, reserve: bool)
    ensures transfer_valid(a) && transfer_link(a,c,q) && carries(a,source,p,reserve)
        ==> carries(c,source,p,reserve),
{
    reveal(transfer_valid);
    reveal(projection_state);
    reveal(carries);
    reveal(transfer_link);
    still_read(a.visible,a.base,a.count,p,q);
}

pub proof fn transfer_keep_guard(a: Transfer, c: Transfer, q: Ptr, i: int, p: Ptr)
    ensures transfer_valid(a) && a.released == 0 && transfer_link(a,c,q) && guard_at(a,i,p)
        ==> guard_at(c,i,p),
{
    reveal(transfer_valid);
    reveal(projection_state);
    reveal(guard_at);
    reveal(transfer_link);
    still_read(a.visible,a.base,a.count,p,q);
}

pub open spec fn transfer_next(a: Transfer) -> Loan { projection_name(a.base,a.used) }
pub open spec fn transfer_child(a: Transfer, p: Ptr) -> Ptr { child(a.current,p,transfer_next(a)) }

pub proof fn transfer_begin(e: Mon, b: Loan, k: int) -> (a: Transfer)
    ensures
        a.entry == e && a.visible == e && a.current == e && a.base == b && a.count == k,
        a.used == 0 && a.args == 0 && a.ended == 0 && a.released == 0,
        projection_entry(e,b,k) && k >= 0 ==> transfer_valid(a),
{
    reveal(transfer_valid);
    projection_begin(e,b,k,true);
    Transfer { entry: e, visible: e, current: e, base: b, count: k, used: 0, args: 0, ended: 0, released: 0 }
}

/// A protected entry retag introduces a guard. An immutable promotion
/// encountered in the body introduces a visible read without a guard.
pub open spec fn transfer_enter_ok(a: Transfer, p: Ptr, protect: bool) -> bool {
    transfer_valid(a) && a.used < a.count && a.ended == 0 && (!protect || a.used == a.args) && a.released == 0
        && projection_input(a.entry,p)
}

pub proof fn transfer_enter(a: Transfer, p: Ptr, protect: bool, reserve: bool) -> (c: Transfer)
    ensures
        c.current == sealed_read_borrow(a.current,p,transfer_next(a),protect,reserve),
        c.entry == a.entry && c.visible == after_access(a.visible,p,false) && c.base == a.base && c.count == a.count,
        c.used == a.used + 1 && c.args == a.args + if protect { 1int } else { 0int } && c.released == 0 && c.ended == a.ended,
        transfer_enter_ok(a,p,protect) ==> {
            &&& read_borrow_ok(a.current,p,transfer_next(a))
            &&& transfer_valid(c)
            &&& transfer_link(a,c,p)
            &&& carries(c,p,transfer_child(a,p),reserve)
            &&& protect ==> guard_at(c,a.args,transfer_child(a,p))
        },
{
    reveal(transfer_valid);
    reveal(transfer_link);
    reveal(projection_state);
    reveal(carries);
    reveal(guard_at);
    let n = projection_advance(a.visible,a.current,a.base,a.count,p,transfer_next(a),protect,false,reserve,true);
    Transfer { visible: after_access(a.visible,p,false), current: n, used: a.used+1,
        args: a.args+if protect { 1int } else { 0int }, released: 0, ..a }
}

pub open spec fn transfer_copy_ok(a: Transfer, source: Ptr, p: Ptr, reserve: bool) -> bool {
    transfer_valid(a) && a.used < a.count && a.ended == 0 && a.released == 0 && carries(a,source,p,reserve)
}

pub proof fn transfer_copy(a: Transfer, source: Ptr, p: Ptr, reserve: bool) -> (c: Transfer)
    ensures
        c.current == sealed_read_borrow(a.current,p,transfer_next(a),false,reserve),
        c.entry == a.entry && c.visible == a.visible && c.base == a.base && c.count == a.count,
        c.used == a.used + 1 && c.args == a.args && c.released == 0 && c.ended == a.ended,
        transfer_copy_ok(a,source,p,reserve) ==> {
            &&& read_borrow_ok(a.current,p,transfer_next(a))
            &&& transfer_valid(c)
            &&& transfer_link(a,c,p)
            &&& carries(c,source,transfer_child(a,p),reserve)
        },
{
    reveal(transfer_valid);
    reveal(transfer_link);
    reveal(projection_state);
    reveal(carries);
    let n = projection_advance(a.visible,a.current,a.base,a.count,p,transfer_next(a),false,true,reserve,true);
    Transfer { current: n, used: a.used+1, released: 0, ..a }
}

pub open spec fn transfer_end_ok(a: Transfer, i: int, p: Ptr) -> bool {
    transfer_valid(a) && a.released == 0 && i == a.ended && guard_at(a,i,p)
}

pub proof fn transfer_end(a: Transfer, i: int, p: Ptr) -> (c: Transfer)
    ensures
        c.current == sealed_end(a.current,projection_name(a.base,i),p),
        c.entry == a.entry && c.visible == a.visible && c.base == a.base && c.count == a.count,
        c.used == a.used && c.args == a.args && c.ended == a.ended+1 && c.released == a.released,
        transfer_end_ok(a,i,p) ==> {
            &&& leave_ok(a.current,projection_name(a.base,i),p)
            &&& transfer_valid(c)
            &&& transfer_link(a,c,p)
        },
{
    reveal(transfer_valid);
    reveal(transfer_link);
    reveal(guard_at);
    reveal(projection_state);
    let n = projection_read_end(a.visible,a.current,a.base,a.count,projection_name(a.base,i),p,true);
    Transfer { current: n, ended: a.ended+1, ..a }
}

pub open spec fn transfer_release_ok(a: Transfer, i: int) -> bool {
    transfer_valid(a) && a.ended == a.args && i == a.released && i < a.args
}

pub proof fn transfer_release(a: Transfer, i: int, p: Ptr) -> (c: Transfer)
    ensures
        c.current == unprotect(a.current,projection_name(a.base,i)),
        c.entry == a.entry && c.visible == a.visible && c.base == a.base && c.count == a.count,
        c.used == a.used && c.args == a.args && c.ended == a.ended && c.released == a.released+1,
        transfer_release_ok(a,i) ==> transfer_valid(c) && transfer_link(a,c,p),
{
    reveal(transfer_valid);
    reveal(transfer_link);
    reveal(projection_state);
    let n = projection_close(a.visible,a.current,a.base,a.count,projection_name(a.base,i),true);
    Transfer { current: n, released: a.released+1, ..a }
}

pub open spec fn transfer_finish_ok(a: Transfer) -> bool {
    transfer_valid(a) && a.args == a.released && a.used == a.count
}

pub proof fn transfer_finish(a: Transfer)
    ensures
        transfer_finish_ok(a) ==> projection_frame(a.visible,a.current,a.base,a.count,true),
{
    reveal(transfer_valid);
    reveal(projection_state);
}

pub open spec fn transfer_result(n: Mon, base: Loan, count: int, source: Ptr, r: Ptr, reserve: bool) -> bool {
    &&& projection_result(n,base,count,source,r,reserve)
    &&& r.under_t && hits(n,r) ==> !(n.ta is Nothing)
}

pub proof fn transfer_origin(a: Transfer, source: Ptr, p: Ptr, reserve: bool)
    ensures
        carries(a,source,p,reserve) ==> {
            &&& projection_input(a.current,p)
            &&& transfer_result(a.current,a.base,a.count,source,p,reserve)
        },
{ reveal(carries); }


pub open spec fn transfer_call_ok(a: Transfer, size: int) -> bool {
    transfer_valid(a) && a.ended == 0 && 0 < size && a.used + size <= a.count
}

pub proof fn transfer_call(a: Transfer, size: int)
    ensures
        transfer_call_ok(a,size) ==> projection_entry(a.current,transfer_next(a),size),
{
    reveal(transfer_valid);
    reveal(projection_state);
}

/// Accumulate the visible reads of a nested call in its declared order.
/// The incoming watch, the enclosing observation and the cursor stay fixed.
pub proof fn transfer_observe(a: Transfer, source: Ptr, p: Ptr, reserve: bool) -> (c: Transfer)
    ensures
        c.current == after_access(a.current,p,false),
        c.entry == a.entry && c.visible == a.visible && c.base == a.base && c.count == a.count,
        c.used == a.used && c.args == a.args && c.ended == a.ended && c.released == a.released,
        transfer_valid(a) && carries(a,source,p,reserve)
            ==> transfer_valid(c) && transfer_link(a,c,p),
{
    reveal(transfer_valid);
    reveal(transfer_link);
    reveal(projection_state);
    reveal(carries);
    projection_visible(a.visible,a.current,a.base,a.count,p,true);
    Transfer { current: after_access(a.current,p,false), ..a }
}

/// Import exactly one state for all results. The premise refers to the
/// same watch after the visible reads, including any read of a prior tag.
pub proof fn transfer_delegate(a: Transfer, size: int, n: Mon, q: Ptr) -> (c: Transfer)
    ensures
        c.current == n && c.entry == a.entry && c.visible == a.visible && c.base == a.base && c.count == a.count,
        c.used == a.used+size && c.args == a.args && c.ended == a.ended && c.released == a.released,
        transfer_call_ok(a,size)
            && projection_frame(a.current,n,transfer_next(a),size,true)
            ==> transfer_valid(c) && transfer_link(a,c,q),
{
    reveal(transfer_valid);
    reveal(transfer_link);
    reveal(projection_state);
    projection_absorb_frame(a.visible,a.current,a.base,a.count,n,transfer_next(a),size,true,true);
    Transfer { current: n, used: a.used+size, ..a }
}

pub proof fn transfer_receive(
    a: Transfer, c: Transfer, size: int, source: Ptr, p: Ptr, r: Ptr, reserve: bool,
)
    ensures
        transfer_call_ok(a,size) && transfer_valid(c)
            && c.base == a.base && c.count == a.count && c.visible == a.visible
            && projection_frame(a.current,c.current,transfer_next(a),size,true)
            && carries(a,source,p,reserve)
            && transfer_result(c.current,transfer_next(a),size,p,r,reserve)
            ==> carries(c,source,r,reserve),
{
    reveal(transfer_valid);
    reveal(projection_state);
    reveal(carries);
    projection_absorb_result(a.visible,c.current,a.base,a.count,transfer_next(a),size,p,r,true,reserve);
}


/// The promoted slot is immortal and immutable. The subcall may read it,
/// so the observation of the enclosing frame must also include that read.
pub proof fn transfer_promoted(a: Transfer)
    ensures
        transfer_valid(a) && promoted_world(a.entry) ==> {
            &&& promoted_world(a.current)
            &&& promoted_slot(a.current) == promoted_slot(a.entry)
        },
{
    reveal(transfer_valid);
    reveal(projection_state);
}

pub proof fn transfer_observe_promoted(a: Transfer) -> (c: Transfer)
    ensures
        c.current == after_access(a.current,promoted_slot(a.current),false),
        c.entry == a.entry && c.visible == after_access(a.visible,promoted_slot(a.entry),false)
            && c.base == a.base && c.count == a.count,
        c.used == a.used && c.args == a.args && c.ended == a.ended && c.released == a.released,
        transfer_valid(a) && promoted_world(a.entry)
            ==> transfer_valid(c) && transfer_link(a,c,promoted_slot(a.entry)),
{
    reveal(transfer_valid);
    reveal(transfer_link);
    reveal(projection_state);
    transfer_promoted(a);
    let p = promoted_slot(a.entry);
    Transfer { current: after_access(a.current,promoted_slot(a.current),false), visible: after_access(a.visible,p,false), ..a }
}

pub open spec fn transfer_state(a: Transfer) -> Mon { a.current }
pub open spec fn transfer_view(a: Transfer) -> Mon { a.visible }

}
