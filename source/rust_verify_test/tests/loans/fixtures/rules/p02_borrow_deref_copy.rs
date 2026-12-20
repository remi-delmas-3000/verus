// The borrowed pointer is dereferenced into a second local before it reaches `apply`.
// Expected: rejected at the conversion.
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub fn trusted<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}

fn uses() {
    let x = 1u32;
    let g: fn(&u32) -> &u32 = trusted;
    let rg = &g;
    let h = *rg;
    let _a = apply(h, &x);
}

} // verus!
fn main() {}
