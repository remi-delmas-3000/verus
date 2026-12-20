use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn swap(a: &mut u32, b: &mut u32)
    ensures
        *final(a) == *old(b),
        *final(b) == *old(a),
{
    let t: u32 = *a;
    *a = *b;
    *b = t;
}

fn main() {}
}
