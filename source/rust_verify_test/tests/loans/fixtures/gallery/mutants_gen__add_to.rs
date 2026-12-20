use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn add_to(dst: &mut u32, src: &u32)
    requires
        *old(dst) + *src <= u32::MAX,
    ensures
        *final(dst) == *old(dst) + *src,
{
    *dst += *src;
}

fn main() {}
}
