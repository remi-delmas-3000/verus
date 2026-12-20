// A provider that returns the promoted constant `&7`. Its return is not lowered
// (returned_reference_needs_lowering), so a call through a pointer to it reports
// missing_call_contract. The test records that coverage.
use vstd::prelude::*;

verus! {

pub fn second_promoted<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &7 }

fn read() -> (v: u32) ensures v == 7 {
    let x = 1u32;
    let f: fn(&u32) -> &u32 = second_promoted;
    let r = f(&x);
    *r
}

} // verus!
fn main() {}
