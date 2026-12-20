// A consumer that discards the callback's result.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn apply_discard(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let _ = f(x);
    *x
}

fn uses() {
    let x = 1u32;
    let _c = apply_discard(first, &x);
}

} // verus!
fn main() {}
