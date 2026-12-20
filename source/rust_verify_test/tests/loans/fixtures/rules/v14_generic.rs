// A generic function item instantiated at u32 (the target is recorded without its
// type arguments): positive read, then a stale read in a second function.
use vstd::prelude::*;

verus! {

pub fn ident<'a, T>(x: &'a T) -> (r: &'a T)
    ensures *r == *x,
{ x }

fn read() -> (v: u32) ensures v == 1 {
    let x = 1u32;
    let f: fn(&u32) -> &u32 = ident::<u32>;
    let r = f(&x);
    *r
}

fn stale() -> (v: u32) {
    let mut x = 1u32;
    let f: fn(&u32) -> &u32 = ident::<u32>;
    let r = f(&x);
    x = 2;
    *r
}

} // verus!
fn main() {}
