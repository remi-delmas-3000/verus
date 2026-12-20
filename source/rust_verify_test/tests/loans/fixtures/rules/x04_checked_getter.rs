// Positive neighbor of x03_extbody_getter.rs: the getter is verified and returns the
// proved provider `first`; the conversion is in return position and must prove refinement
// there. Expected: accepted, with one refinement assertion in `get`.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn get() -> (r: fn(&u32) -> &u32)
    ensures forall|y: &u32| #[trigger] r.requires((y,)),
{ first }

fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}

fn uses() {
    let x = 1u32;
    let f = get();
    let _a = apply(f, &x);
}

} // verus!
fn main() {}
