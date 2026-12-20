use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn max_ref<'a>(a: &'a u32, b: &'a u32) -> (r: &'a u32)
    ensures
        *r == (if *a >= *b { *a } else { *b }),
{
    if *a >= *b {
        a
    } else {
        b
    }
}

fn use_max() -> (v: u32)
    ensures
        v == 7,
{
    let x: u32 = 4;
    let y: u32 = 7;
    let m = max_ref(&x, &y);
    *m
}

fn main() {}
}
