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

fn bump_n(n: u32) -> (r: u32)
    ensures
        r == n,
{
    let mut x: u32 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            x == i,
        decreases n - i,
    {
        incr(&mut x);
        i += 1;
    }
    x
}

fn main() {}
}
