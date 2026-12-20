use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn m_pick_loop_stale(n: u32) -> u32
    requires
        n < 1000,
{
    let mut a: u32 = 0;
    let mut b: u32 = 0;
    let mut r = expand_mut(&mut a);
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
        decreases n - i,
    {
        if i % 2 == 0 {
            r = expand_mut(&mut b);
        } else {
            r = expand_mut(&mut a);
        }
        *r = i;
        i += 1;
    }
    let y: u32 = b;
    let z: u32 = a;
    *r = 7;
    a
}

fn main() {}
}
