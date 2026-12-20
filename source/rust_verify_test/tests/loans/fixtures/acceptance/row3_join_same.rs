// Join of two providers that both return their argument. Before function-pointer
// support the caller was unsupported_body; it is now instrumented.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

pub fn first_b<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn read(c: bool) -> (v: u32) ensures v == 1 {
    let x = 1u32;
    let f: fn(&u32) -> &u32 = if c { first } else { first_b };
    let r = f(&x);
    *r
}

} // verus!
fn main() {}
