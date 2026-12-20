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

fn outer<'a>(p: &'a mut Pair) -> (r: &'a mut u32)
    ensures
        *r == (*old(p)).a,
        (*final(p)).a == *final(r),
        (*final(p)).b == (*old(p)).b,
{
    left(p)
}

fn use_outer() -> (v: u32)
    ensures
        v == 7,
{
    let mut p = Pair { a: 1, b: 2 };
    let r = outer(&mut p);
    *r = 5;
    p.a + p.b
}

fn main() {}
}
