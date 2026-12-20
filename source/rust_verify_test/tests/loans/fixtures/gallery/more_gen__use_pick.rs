use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn pick<'a>(c: bool, a: &'a mut u32, b: &'a mut u32) -> (r: &'a mut u32)
    ensures
        c ==> *r == *old(a) && *final(a) == *final(r) && *final(b) == *old(b),
        !c ==> *r == *old(b) && *final(b) == *final(r) && *final(a) == *old(a),
{
    if c {
        a
    } else {
        b
    }
}

fn use_pick() -> (v: u32)
    ensures
        v == 11,
{
    let mut x: u32 = 1;
    let mut y: u32 = 2;
    let r = pick(true, &mut x, &mut y);
    *r = 9;
    x + y
}

fn main() {}
}
