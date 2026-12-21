use vstd::loans::*;
use vstd::prelude::*;

verus! {

// The reader requirement adds no assumption to the ordinary scalar entry.
proof fn entry(m: Mon, p: Ptr, a: Loan)
    requires shared_scalar_entry(m, p, a, 4),
    ensures access_ok(m, p, false),
{}

// A stale actual usually fails during the preceding implicit reborrow.
// Exercise the same lowered predicate directly at the admission boundary.
proof fn ended() {
    let a = ln(1, 0, 0);
    let t = ln(2, 0, 0);
    let m = mon0(a, t, a, 0);
    let p = owner(m, a, 4);
    let live = after_alloc(m, a);
    assert(access_ok(live, p, false));
    assert(dealloc_ok(live, p));
    let dead = after_dealloc(live, p);
    assert(!access_ok(dead, p, false));
    #[cfg(wrong)]
    assert(access_ok(dead, p, false));
}

}
fn main() {}
