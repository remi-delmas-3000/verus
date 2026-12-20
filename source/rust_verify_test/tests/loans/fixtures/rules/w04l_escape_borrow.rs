// A plain pointer local is borrowed and the borrow is dereferenced into `apply`. Expected: rejected at the conversion of `trusted`.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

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
    let _a = apply(*rg, &x);
}

} // verus!
fn main() {}
