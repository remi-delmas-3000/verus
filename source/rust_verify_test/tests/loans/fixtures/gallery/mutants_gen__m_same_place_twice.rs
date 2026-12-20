use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn copy_from(dst: &mut u32, src: &u32)
    ensures
        *final(dst) == *src,
{
    *dst = *src;
}

fn m_same_place_twice() {
    let mut x: u32 = 1;
    copy_from(expand_mut(&mut x), &x);
}

fn main() {}
}
