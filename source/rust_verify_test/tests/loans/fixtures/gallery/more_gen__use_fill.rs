use vstd::prelude::*;

verus! {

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

fn use_fill() -> (r: u32)
    ensures
        r == 7,
{
    let mut v: [u32; 4] = [0; 4];
    fill(&mut v, 7);
    v[2]
}

fn main() {}
}
