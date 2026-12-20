use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub struct Counter<'a> {
    pub r: &'a mut u32,
    pub n: u32,
}

fn tick(c: &mut Counter)
    requires
        *old(c).r < 100,
        old(c).n < 100,
    ensures
        final(c).n == old(c).n + 1,
        *final(c).r == *old(c).r + 1,
{
    *c.r += 1;
    c.n += 1;
}

fn main() {}
}
