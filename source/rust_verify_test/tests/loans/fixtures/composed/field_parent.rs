// Composed scenario: a field reborrow through a mutable reference to a record, then a write
// through the parent.
//
// Tree Borrows tracks permissions per byte. A write through `mp` to field `b` is a foreign write
// for the child `ra` only on the bytes of `b`, which `ra` never accesses. A write to field `a`,
// or to the whole record, disables `ra` on the bytes that `*ra = 4` writes.
//
// Miri (-Zmiri-tree-borrows) on the mirror in miri/composed_miri.rs:
//   ok_sibling_write      no UB
//   ub_same_field_write   UB at the write `*ra = 4`
//   ub_record_write       UB at the write `*ra = 4`
//
// The checker has no rule yet for a whole-record store through a reference (known_gaps.rs).
//
// rustc's borrow check rejects the functions under `#[cfg(rustc_rejects)]`. The tests compile
// them only with `--cfg rustc_rejects`.

use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn ok_sibling_write() -> u32 {
    let mut p = Pair { a: 1, b: 2 };
    let mp = &mut p;
    let ra = &mut mp.a;
    mp.b = 3;
    *ra = 4;
    p.a
}

#[cfg(rustc_rejects)]
fn ub_same_field_write() -> u32 {
    let mut p = Pair { a: 1, b: 2 };
    let mp = &mut p;
    let ra = &mut mp.a;
    mp.a = 3;
    *ra = 4;
    p.a
}

#[cfg(rustc_rejects)]
fn ub_record_write() -> u32 {
    let mut p = Pair { a: 1, b: 2 };
    let mp = &mut p;
    let ra = &mut mp.a;
    *mp = Pair { a: 3, b: 3 };
    *ra = 4;
    p.a
}

fn main() {}

} // verus!
