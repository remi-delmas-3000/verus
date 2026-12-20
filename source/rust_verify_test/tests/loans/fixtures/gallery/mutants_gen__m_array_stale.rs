use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn fill(v: &mut [u32; 4], x: u32)
    ensures
        forall|k: int| 0 <= k < 4 ==> (*final(v))[k] == x,
{
    let mut i: usize = 0;
    while i < 4
        invariant
            i <= 4,
            forall|k: int| 0 <= k < i ==> v[k] == x,
        decreases 4 - i,
    {
        v[i] = x;
        i += 1;
    }
}

fn m_array_stale() -> u32 {
    let mut v: [u32; 4] = [0; 4];
    let e = expand_mut(&mut v[1]);
    fill(&mut v, 7);
    *e = 1;
    v[2]
}

fn main() {}
}
