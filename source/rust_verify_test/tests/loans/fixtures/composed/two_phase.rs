// Composed scenario: a method call whose receiver is a mutable borrow of `x` and whose argument
// reads `x`.
//
// The receiver borrow is created before the argument is evaluated. Tree Borrows keeps it
// Reserved under the argument's read, so the write in `bump` is permitted. If the receiver's
// parent `m` has already written, `m` is Active: the argument's read freezes it, and the write
// in `bump` through its child is undefined behavior.
//
// Miri (-Zmiri-tree-borrows) on the mirror in miri/composed_miri.rs:
//   ok_two_phase           no UB
//   ok_reserved_receiver   no UB
//   ub_active_receiver     UB at the write in `bump` (the checker reports the call)
//
// rustc's borrow check rejects the functions under `#[cfg(rustc_rejects)]`. The tests compile
// them only with `--cfg rustc_rejects`.

use vstd::prelude::*;

verus! {

pub trait Ops {
    fn bump(&mut self, v: u32);
    fn get(&self) -> u32;
}

impl Ops for u32 {
    fn bump(&mut self, v: u32) {
        *self = self.wrapping_add(v);
    }

    fn get(&self) -> u32 {
        *self
    }
}

fn ok_two_phase() -> u32 {
    let mut x: u32 = 1;
    x.bump(x.get());
    x
}

#[cfg(rustc_rejects)]
fn ok_reserved_receiver() -> u32 {
    let mut x: u32 = 1;
    let m = &mut x;
    m.bump(x.get());
    x
}

#[cfg(rustc_rejects)]
fn ub_active_receiver() -> u32 {
    let mut x: u32 = 1;
    let m = &mut x;
    *m = 2;
    m.bump(x.get());
    x
}

fn main() {}

} // verus!
