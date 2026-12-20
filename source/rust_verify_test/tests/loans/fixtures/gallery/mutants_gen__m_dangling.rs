use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn m_dangling() -> u32 {
    let mut y: u32 = 0;
    let mut r = expand_mut(&mut y);
    {
        let mut x: u32 = 1;
        r = expand_mut(&mut x);
        *r = 2;
    }
    *r = 3;
    y
}

fn main() {}
}
