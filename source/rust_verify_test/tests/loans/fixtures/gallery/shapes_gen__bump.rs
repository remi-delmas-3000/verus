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

fn bump(x: &mut u32, n: u32)
    requires
        *old(x) + n <= u32::MAX,
    ensures
        *final(x) == *old(x) + n,
{
    let ghost x0 = *x;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            *x == x0 + i,
        decreases n - i,
    {
        let r = &mut *x;
        *r += 1;
        i += 1;
    }
}

fn main() {}
}
