// Join, one crate: two providers with different proved origins under one pointer. The
// call through the joined local is instrumented with the disjunction of the providers'
// proved (tag, monitor) outcomes.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn read(c: bool) -> (v: u32) ensures c ==> v == 1, !c ==> v == 7 {
    let x = 1u32;
    let f: fn(&u32) -> &u32 = if c { first } else { second_static };
    let r = f(&x);
    *r
}

} // verus!
fn main() {}
