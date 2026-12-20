// Composed scenario: a reference selected by a branch, and a write guarded by the same
// condition.
//
// A write to `a` disables a reference to `a` and leaves a reference to `b` intact, so whether
// `*r` is undefined behavior depends on how the two tests of `c` correlate. The first two
// functions assign `r` in each branch; the last two select it with an `if` expression.
//
// Miri (-Zmiri-tree-borrows) on the mirror in miri/composed_miri.rs, for c = true and false:
//   ok_write_other, ok_write_other_if_expr         no UB for either c
//   ub_write_selected, ub_write_selected_if_expr   UB at `*r` for c = true
//
// The checker has no rule yet for the `if` expression form (known_gaps.rs).
//
// rustc's borrow check rejects the functions under `#[cfg(rustc_rejects)]`. The tests compile
// them only with `--cfg rustc_rejects`.

use vstd::prelude::*;

verus! {

#[cfg(rustc_rejects)]
fn ok_write_other(c: bool) -> u32 {
    let mut a: u32 = 1;
    let b: u32 = 2;
    let r: &u32;
    if c {
        r = &a;
    } else {
        r = &b;
    }
    if !c {
        a = 5;
    }
    *r
}

#[cfg(rustc_rejects)]
fn ub_write_selected(c: bool) -> u32 {
    let mut a: u32 = 1;
    let b: u32 = 2;
    let r: &u32;
    if c {
        r = &a;
    } else {
        r = &b;
    }
    if c {
        a = 5;
    }
    *r
}

#[cfg(rustc_rejects)]
fn ok_write_other_if_expr(c: bool) -> u32 {
    let mut a: u32 = 1;
    let b: u32 = 2;
    let r = if c { &a } else { &b };
    if !c {
        a = 5;
    }
    *r
}

#[cfg(rustc_rejects)]
fn ub_write_selected_if_expr(c: bool) -> u32 {
    let mut a: u32 = 1;
    let b: u32 = 2;
    let r = if c { &a } else { &b };
    if c {
        a = 5;
    }
    *r
}

fn main() {}

} // verus!
