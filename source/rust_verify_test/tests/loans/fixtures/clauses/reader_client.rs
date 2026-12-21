use vstd::prelude::*;

verus! {
fn live() -> u32 {
    let x = 7u32;
    let y = 9u32;
    let _ = reader::read(&x);
    reader::read(&y)
}

#[cfg(stale)]
fn stale() -> u32 {
    let mut x = 7u32;
    let r = &x;
    x = 7;
    reader::read(r)
}
}
fn main() {}

verus! {
#[cfg(discard)]
fn after_discard() -> u32 {
    let x = 5u32;
    let r = &x;
    let _ = reader::read(r);
    *r
}
}
