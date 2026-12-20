// Single target, one crate: the proved effect of `first` reaches the caller through an
// ordinary pointer assignment; the coercion drops no bound, so no obligation is pending.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn read() -> (v: u32) ensures v == 1 {
    let x = 1u32;
    let f: fn(&u32) -> &u32 = first;
    let r = f(&x);
    *r
}

} // verus!
fn main() {}
