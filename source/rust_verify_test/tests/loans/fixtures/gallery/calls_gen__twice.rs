use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn incr(y: &mut u32)
    requires
        *old(y) < u32::MAX,
    ensures
        *final(y) == *old(y) + 1,
{
    *y += 1;
}

fn twice() -> (r: u32)
    ensures
        r == 2,
{
    let mut x: u32 = 0;
    let a = &mut x;
    incr(a);
    incr(a);
    x
}

fn main() {}
}
