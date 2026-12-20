use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn copy_from(dst: &mut u32, src: &u32)
    ensures
        *final(dst) == *src,
{
    *dst = *src;
}

fn main() {}
}
