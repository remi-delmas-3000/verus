// Composed scenario: a protected mutable argument and a shared argument to the same place, with
// the write through the mutable one before or after the callee returns.
//
// Passing `&x` next to `&mut x` reads `x` while the callee protects its mutable parameter, so
// Tree Borrows marks that Reserved parameter as conflicted. A write through it before the
// callee returns is undefined behavior. After the return the protector is gone, and a write
// through the returned reference is permitted.
//
// Miri (-Zmiri-tree-borrows) on the mirror in miri/composed_miri.rs:
//   ok_write_after_return   no UB
//   ub_write_during_call    UB at the write `*m = v` in `keep_write`
//
// The checker has no rule yet for a function that returns its mutable argument (known_gaps.rs).
//
// rustc's borrow check rejects the functions under `#[cfg(rustc_rejects)]`. The tests compile
// them only with `--cfg rustc_rejects`.

use vstd::prelude::*;

verus! {

fn keep<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 {
    let v = *s;
    m
}

fn keep_write<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 {
    let v = *s;
    *m = v;
    m
}

#[cfg(rustc_rejects)]
fn ok_write_after_return() -> u32 {
    let mut x: u32 = 1;
    let r = keep(&mut x, &x);
    *r = 2;
    x
}

#[cfg(rustc_rejects)]
fn ub_write_during_call() -> u32 {
    let mut x: u32 = 1;
    let r = keep_write(&mut x, &x);
    *r = 2;
    x
}

fn main() {}

} // verus!
