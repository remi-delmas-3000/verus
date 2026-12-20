use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn m_bump_stale(x: &mut u32, n: u32) {
    let r0 = expand_mut(&mut *x);
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
        decreases n - i,
    {
        *x = 1;
        i += 1;
    }
    *r0 = 0;
}

fn use_m_bump_stale() -> u32 {
    let mut x: u32 = 0;
    m_bump_stale(&mut x, 2);
    x
}

fn main() {}
}
