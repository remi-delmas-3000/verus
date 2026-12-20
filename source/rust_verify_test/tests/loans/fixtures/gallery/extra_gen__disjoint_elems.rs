use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

fn disjoint_elems() -> (r: u32)
    ensures
        r == 6,
{
    let mut v: [u32; 4] = [0; 4];
    let e = expand_mut(&mut v[1]);
    v[2] = 5;
    *e = 1;
    v[1] + v[2]
}

fn main() {}
}
