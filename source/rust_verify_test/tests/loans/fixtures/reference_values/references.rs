use vstd::prelude::*;
use vstd::loans;
verus! {
fn swap_target() -> (v: u32)
    ensures v == 7,
{
    let mut a = 7u32;
    let mut b = 7u32;
    let mut r = &a;
    let saved = r;
    r = &b;
    assert(*r == *saved);
    assert(loans::disjoint(r, saved));
    #[cfg(negative)]
    { b = 8; }
    #[cfg(not(negative))]
    { a = 8; }
    *r
}

fn old_and_final(x: &mut u32)
    requires *old(x) == 4,
    ensures *final(x) == 11,
{
    let y = &mut *x;
    *y = 11;
}
}
fn main() {}
