// Composed scenario: a field reference returned through a function pointer, then a write to a
// field of the lender.
//
// `left` returns `&p.a`. A write to `p.b` leaves the bytes of `a` intact, so the read `*r` is
// permitted; a write to `p.a` disables `r`. The caller calls `left` only through the pointer
// `f`, so its proof of `*r` uses the effect carried by the pointer, which mode C drops.
//
// Miri (-Zmiri-tree-borrows) on the mirror in miri/composed_miri.rs:
//   ok_read_then_write       no UB
//   ok_other_field_written   no UB
//   ub_same_field_written    UB at the read `*r`
//
// rustc's borrow check rejects the functions under `#[cfg(rustc_rejects)]`. The tests compile
// them only with `--cfg rustc_rejects`.

use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn left(p: &Pair) -> &u32 {
    &p.a
}

fn ok_read_then_write() -> u32 {
    let mut p = Pair { a: 1, b: 2 };
    let f: for<'a> fn(&'a Pair) -> &'a u32 = left;
    let r = f(&p);
    let v = *r;
    p.a = 3;
    v
}

#[cfg(rustc_rejects)]
fn ok_other_field_written() -> u32 {
    let mut p = Pair { a: 1, b: 2 };
    let f: for<'a> fn(&'a Pair) -> &'a u32 = left;
    let r = f(&p);
    p.b = 3;
    *r
}

#[cfg(rustc_rejects)]
fn ub_same_field_written() -> u32 {
    let mut p = Pair { a: 1, b: 2 };
    let f: for<'a> fn(&'a Pair) -> &'a u32 = left;
    let r = f(&p);
    p.a = 3;
    *r
}

fn main() {}

} // verus!
