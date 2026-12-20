// The provider of row1_direct.rs assigned to an ordinary pointer that drops no bound.
// Before function-pointer support the caller reported missing_call_contract: the proved
// contract of `first` was lost at the indirect call. The caller is now instrumented,
// and mode C, which drops the returned tag, makes its loan proof fail.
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
