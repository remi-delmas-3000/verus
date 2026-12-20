use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

fn hole_c() -> (r: u32)
    ensures
        r == 2,
{
    let mut x: u32 = 0;
    let a = expand_mut(&mut x);
    let v: u32 = x;
    *a = 2;
    v
}

fn main() {}
}
