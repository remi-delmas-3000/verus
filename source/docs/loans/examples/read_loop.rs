use vstd::prelude::*;
use vstd::loans::{span, readable};

verus! {
fn forward(x: &u32) -> (r: &u32)
    ensures span(r) == span(x),
{ x }

fn read() -> u32 {
    let x = 7u32;
    let r = forward(&x);
    let mut i = 0u32;
    while i < 2
        invariant i <= 2, readable(r),
        decreases 2 - i,
    { let v = *r; i += 1; }
    *r
}
}
fn main() {}
