// Direct call of the provider: value verified, caller local_frame_instrumented.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn read() -> (v: u32) ensures v == 1 {
    let x = 1u32;
    let r = first(&x);
    *r
}

} // verus!
fn main() {}
