// Provider crate with a proved provider and an external_body provider that has no proved
// loan effect.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

#[verifier::external_body]
pub fn trusted<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

} // verus!
