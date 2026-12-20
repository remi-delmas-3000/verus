// Negative: `trusted` has no proved loan effect and is converted to the interface pointer
// type at the call of the opaque consumer. Under --check-loans the conversion must fail.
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
    let _a = apply(first, &x);
    let _b = apply(trusted, &x);
}

} // verus!
fn main() {}
