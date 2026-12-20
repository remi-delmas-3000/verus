use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

fn hole_b() -> (r: u32)
    ensures
        r == 1,
{
    let mut x: u32 = 0;
    let a = expand_mut(&mut x);
    let b = &mut x;
    *b = 1;
    *a = 2;
    x
}

fn main() {}
}
