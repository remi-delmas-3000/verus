use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn m_fill_stale(v: &mut [u32; 4]) {
    let e = expand_mut(&mut v[0]);
    let mut i: usize = 0;
    while i < 4
        invariant
            i <= 4,
        decreases 4 - i,
    {
        v[i] = 0;
        i += 1;
    }
    *e = 9;
}

fn use_m_fill_stale() -> u32 {
    let mut v: [u32; 4] = [0; 4];
    m_fill_stale(&mut v);
    v[2]
}

fn main() {}
}
