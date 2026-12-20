// A stale read in the condition of a join that is bound to a local before the call (undefined behavior).
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn read() -> (v: u32) {
    let mut y = 1u32;
    let x = 1u32;
    let ry = &y;
    y = 2;
    let f: fn(&u32) -> &u32 = if *ry == 1 { first } else { second_static };
    let r = f(&x);
    *r
}

} // verus!
fn main() {}
