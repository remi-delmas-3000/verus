use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn incr(y: &mut u32)
    requires
        *old(y) < u32::MAX,
    ensures
        *final(y) == *old(y) + 1,
{
    *y += 1;
}

fn m_owner_read() -> u32 {
    let mut x: u32 = 0;
    let a = expand_mut(&mut x);
    incr(a);
    let y: u32 = x;
    incr(a);
    x
}

fn main() {}
}
