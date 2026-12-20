// Provider crate for callers that are verified without its source. It is verified with
// --check-loans, and its export carries each function's derived loan contract (the
// retained origin of the result), so a caller crate can verify against the exported
// contract alone.
use vstd::prelude::*;

verus! {

// rust#25860 written in verified code: no external_body. The derived contract
// records that the result retains the loan of `val` (parameter 1).
pub fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

// The first/second pair: same pointer type, different proved origins.
pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

pub fn second<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &7 }

} // verus!
