use vstd::prelude::*;

verus! {

fn expand<'a, T>(r: &'a T) -> (out: &'a T)
    ensures *out == *r,
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn m_shared_stale(n: u32) -> u32 {
    let mut x: u32 = 1;
    let s = expand(&x);
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
        decreases n - i,
    {
        let y: u32 = *s;
        let z: u32 = x;
        i += 1;
    }
    x = 2;
    let y: u32 = *s;
    x
}

fn main() {}
}
