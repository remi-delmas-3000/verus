use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn sum(a: &u32, b: &u32) -> (r: u32)
    requires
        *a + *b <= u32::MAX,
    ensures
        r == *a + *b,
{
    *a + *b
}

fn sum_same() -> (r: u32)
    ensures
        r == 6,
{
    let x: u32 = 3;
    sum(&x, &x)
}

fn main() {}
}
