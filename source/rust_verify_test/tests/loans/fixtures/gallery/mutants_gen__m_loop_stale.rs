use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn m_loop_stale(n: u32) -> u32 {
    let mut x: u32 = 0;
    let a = expand_mut(&mut x);
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
        decreases n - i,
    {
        *a = i;
        x = 5;
        i += 1;
    }
    x
}

fn main() {}
}
