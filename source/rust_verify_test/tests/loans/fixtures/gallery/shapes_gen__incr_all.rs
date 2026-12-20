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

fn incr(y: &mut u32)
    requires
        *old(y) < u32::MAX,
    ensures
        *final(y) == *old(y) + 1,
{
    *y += 1;
}

fn incr_all(v: &mut [u32; 4])
    requires
        forall|k: int| 0 <= k < 4 ==> old(v)[k] < 100,
    ensures
        forall|k: int| 0 <= k < 4 ==> (*final(v))[k] == (*old(v))[k] + 1,
{
    let ghost v0 = *v;
    let mut i: usize = 0;
    while i < 4
        invariant
            i <= 4,
            forall|k: int| 0 <= k < i ==> v[k] == v0[k] + 1,
            forall|k: int| i <= k < 4 ==> v[k] == v0[k],
        decreases 4 - i,
    {
        assert(v[i as int] == v0[i as int] && v0[i as int] < 100);
        incr(&mut v[i]);
        i += 1;
    }
}

fn main() {}
}
