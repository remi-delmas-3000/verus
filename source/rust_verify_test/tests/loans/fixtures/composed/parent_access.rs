// Composed scenario: a child reborrow of a mutable reference, then accesses through its parent.
//
// Tree Borrows keeps an unwritten mutable child Reserved when its parent reads (a foreign read
// for the child), so a later write through the child is permitted. Once the child has written
// it is Active: the parent read freezes it, and its next write is undefined behavior. A shared
// child is Frozen, and a write through its parent disables it.
//
// Miri (-Zmiri-tree-borrows) on the mirror in miri/composed_miri.rs:
//   ok_parent_read_before_child_write        no UB
//   ub_parent_read_after_child_write         UB at the write `*m1 = v`
//   ok_shared_child_read_then_parent_write   no UB
//   ub_parent_write_then_shared_child_read   UB at the read `*s`
//
// rustc's borrow check rejects the functions under `#[cfg(rustc_rejects)]`. The tests compile
// them only with `--cfg rustc_rejects`.

use vstd::prelude::*;

verus! {

#[cfg(rustc_rejects)]
fn ok_parent_read_before_child_write() -> u32 {
    let mut x: u32 = 0;
    let m0 = &mut x;
    let m1 = &mut *m0;
    let v = *m0;
    *m1 = v;
    x
}

#[cfg(rustc_rejects)]
fn ub_parent_read_after_child_write() -> u32 {
    let mut x: u32 = 0;
    let m0 = &mut x;
    let m1 = &mut *m0;
    *m1 = 1;
    let v = *m0;
    *m1 = v;
    x
}

fn ok_shared_child_read_then_parent_write() -> u32 {
    let mut x: u32 = 0;
    let m = &mut x;
    let s = &*m;
    let v = *s;
    *m = 2;
    x
}

#[cfg(rustc_rejects)]
fn ub_parent_write_then_shared_child_read() -> u32 {
    let mut x: u32 = 0;
    let m = &mut x;
    let s = &*m;
    *m = 2;
    let v = *s;
    v
}

fn main() {}

} // verus!
