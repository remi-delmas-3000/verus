// The promoted constant has its own allocation. A write to x after the call
// must leave the returned reference readable. The test checks both the
// static provider and the instrumented caller.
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
