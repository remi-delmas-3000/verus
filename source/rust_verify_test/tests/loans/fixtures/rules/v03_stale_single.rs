// Stale read through a pointer call result (target `first`): `x` is written while `r`, derived from `x`, is live, so `*r` is undefined behavior.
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
    let mut x = 1u32;
    let f: fn(&u32) -> &u32 = first;
    let r = f(&x);
    x = 2;
    *r
}

} // verus!
fn main() {}
