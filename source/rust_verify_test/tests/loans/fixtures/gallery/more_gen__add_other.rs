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

fn add_other() -> (r: u32)
    ensures
        r == 3,
{
    let mut x: u32 = 1;
    let y: u32 = 2;
    add_to(&mut x, &y);
    x
}

fn main() {}
}
