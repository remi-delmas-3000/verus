// Composed scenario: a mutable loan carried through a loop that reads its owner.
//
// Reads of `x` are foreign reads for `m`. Tree Borrows keeps the unwritten `m` Reserved through
// any number of them, so the write after the loop is permitted. If the loop body writes
// through `m` first, the read of `x` freezes `m`, and the write in the next iteration is
// undefined behavior.
//
// Miri (-Zmiri-tree-borrows) on the mirror in miri/composed_miri.rs, for n = 0, 1, 2, 3:
//   ok_reads_then_write          no UB for every n
//   ub_write_then_read_in_loop   UB at `*m = i` for n >= 2
//
// Check both the whole fixture and the selected operation in composed.rs.
// The selected safe case must have positive loan coverage.
//
// rustc's borrow check rejects the functions under `#[cfg(rustc_rejects)]`. The tests compile
// them only with `--cfg rustc_rejects`.

use vstd::prelude::*;

verus! {

#[cfg(rustc_rejects)]
fn ok_reads_then_write(n: u32) -> u32 {
    let mut x: u32 = 0;
    let m = &mut x;
    let mut v: u32 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
        decreases n - i,
    {
        v = x;
        i += 1;
    }
    *m = v;
    x
}

#[cfg(rustc_rejects)]
fn ub_write_then_read_in_loop(n: u32) -> u32 {
    let mut x: u32 = 0;
    let m = &mut x;
    let mut v: u32 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
        decreases n - i,
    {
        *m = i;
        v = x;
        i += 1;
    }
    v
}

fn main() {}

} // verus!
