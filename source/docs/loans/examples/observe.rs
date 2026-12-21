use vstd::prelude::*;

verus! {
fn observe<'a>(x: &'a u32, y: &mut u32, write_back: bool) -> (r: &'a u32)
    ensures *r == *x, *final(y) == *old(y),
{
    let saved = *y;
    if write_back { *y = saved; }
    x
}
}

fn main() {}
