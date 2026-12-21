use vstd::prelude::*;
use vstd::loans;
verus! {
fn slice() {
    let a = [1u32, 2, 3, 4];
    let s: &[u32] = &a;
    assert(s.len() == 4);
    assert(loans::span(s) == loans::extent(s));
    assert(loans::span(s).elems(1int, 3int).hi - loans::span(s).elems(1int, 3int).lo == 8);
}

fn nested() {
    let a = [[1u32, 2, 3], [4, 5, 6]];
    let rows: &[[u32; 3]] = &a;
    let row: &[u32] = &rows[1];
    assert(loans::span(row) == loans::span(rows).elems(1int, 2int));
    assert(loans::extent(row) == loans::extent(rows));
    #[cfg(negative)]
    assert(loans::extent(row) == loans::span(row));
    assert(loans::span(row).elems(1int, 2int).lo == loans::span(rows).lo + 16);
    let cell = &row[1];
    assert(loans::span(cell) == loans::span(row).elems(1int, 2int));
    assert(loans::extent(cell) == loans::extent(rows));
}

fn zst() {
    let a = [(), (), ()];
    let s: &[()] = &a;
    assert(s.len() == 3);
    #[cfg(negative)]
    assert(s.len() == 0);
    assert(loans::span(s).elems(1int, 3int) == loans::span(s).elems(0int, 0int));
}
fn mutable() -> (v: u32)
    ensures v == 42,
{
    let mut a = [1u32, 2, 3];
    let s: &mut [u32] = &mut a;
    s[1] = 42;
    a[1]
}
}
fn main() {}
