use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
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

fn swap_two() -> (r: (u32, u32))
    ensures
        r == (2u32, 1u32),
{
    let mut x: u32 = 1;
    let mut y: u32 = 2;
    swap(&mut x, &mut y);
    (x, y)
}

fn main() {}
}
