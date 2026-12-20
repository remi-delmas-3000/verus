// Composed scenario: a reference returned through a function pointer, read in a loop that may
// write its lender.
//
// `first` returns its argument, so `r` is a child of the shared borrow of `a`. Reads in the loop
// are permitted, and the write after the loop comes after the last use of `r`. A write to `a`
// inside the loop disables `r`, and the read in the next iteration is undefined behavior.
//
// Miri (-Zmiri-tree-borrows) on the mirror in miri/composed_miri.rs:
//   ok_reads_then_owner_write   no UB
//   ub_owner_write_in_loop      UB at the read `s = *r` in the second iteration
//
// The checker rejects the first function today, in mode L as well, although rustc accepts it
// (known_gaps.rs). With the direct call `first(&a)` in place of `f(&a)` it verifies.
//
// rustc's borrow check rejects the functions under `#[cfg(rustc_rejects)]`. The tests compile
// them only with `--cfg rustc_rejects`.

use vstd::prelude::*;

verus! {

fn first(x: &u32) -> &u32 {
    x
}

fn ok_reads_then_owner_write() -> u32 {
    let mut a: u32 = 1;
    let f: for<'a> fn(&'a u32) -> &'a u32 = first;
    let r = f(&a);
    let mut s: u32 = 0;
    let mut i: u32 = 0;
    while i < 2
        invariant
            i <= 2,
        decreases 2 - i,
    {
        s = *r;
        i += 1;
    }
    a = 3;
    s
}

#[cfg(rustc_rejects)]
fn ub_owner_write_in_loop() -> u32 {
    let mut a: u32 = 1;
    let f: for<'a> fn(&'a u32) -> &'a u32 = first;
    let r = f(&a);
    let mut s: u32 = 0;
    let mut i: u32 = 0;
    while i < 2
        invariant
            i <= 2,
        decreases 2 - i,
    {
        s = *r;
        a = i;
        i += 1;
    }
    s
}

fn main() {}

} // verus!
