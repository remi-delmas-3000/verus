// Discarded result: single target and join; the effect must still be applied at each call.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn read(c: bool) -> (v: u32) ensures v == 1 {
    let x = 1u32;
    let f: fn(&u32) -> &u32 = first;
    f(&x);
    let g: fn(&u32) -> &u32 = if c { first } else { second_static };
    g(&x);
    x
}

} // verus!
fn main() {}
