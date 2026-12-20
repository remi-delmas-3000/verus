// A single-target inline callee (both branches the same target) whose condition reads a stale reference (undefined behavior).
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }
fn read_single() -> (v: u32) {
    let mut y = 1u32;
    let x = 1u32;
    let ry = &y;
    y = 2;
    let r = (if *ry == 1 { first as fn(&u32) -> &u32 } else { first as fn(&u32) -> &u32 })(&x);
    *r
}

} // verus!
fn main() {}
