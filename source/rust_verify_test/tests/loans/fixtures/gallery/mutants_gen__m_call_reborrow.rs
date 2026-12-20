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

fn swap(a: &mut u32, b: &mut u32)
    ensures
        *final(a) == *old(b),
        *final(b) == *old(a),
{
    let t: u32 = *a;
    *a = *b;
    *b = t;
}

fn m_call_reborrow() -> u32 {
    let mut x: u32 = 0;
    let mut z: u32 = 1;
    let a = expand_mut(&mut x);
    swap(&mut x, &mut z);
    incr(a);
    x
}

fn main() {}
}
