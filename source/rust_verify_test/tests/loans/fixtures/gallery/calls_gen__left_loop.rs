use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn left<'a>(p: &'a mut Pair) -> (r: &'a mut u32)
    ensures
        *r == (*old(p)).a,
        (*final(p)).a == *final(r),
        (*final(p)).b == (*old(p)).b,
{
    &mut p.a
}

fn left_loop(n: u32) -> (v: u32)
    requires
        n > 0,
    ensures
        v == n - 1,
{
    let mut p = Pair { a: 0, b: 2 };
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            i > 0 ==> p.a == i - 1,
        decreases n - i,
    {
        let r = left(&mut p);
        *r = i;
        i += 1;
    }
    p.a
}

fn main() {}
}
