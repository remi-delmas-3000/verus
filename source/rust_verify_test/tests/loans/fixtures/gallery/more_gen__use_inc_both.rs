use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn inc_a(p: &mut Pair)
    requires
        (*old(p)).a < u32::MAX,
    ensures
        (*final(p)).a == (*old(p)).a + 1,
        (*final(p)).b == (*old(p)).b,
{
    p.a += 1;
}

fn inc_b(p: &mut Pair)
    requires
        (*old(p)).b < u32::MAX,
    ensures
        (*final(p)).b == (*old(p)).b + 1,
        (*final(p)).a == (*old(p)).a,
{
    p.b += 1;
}

fn inc_both(p: &mut Pair)
    requires
        (*old(p)).a < u32::MAX,
        (*old(p)).b < u32::MAX,
    ensures
        (*final(p)).a == (*old(p)).a + 1,
        (*final(p)).b == (*old(p)).b + 1,
{
    inc_a(p);
    inc_b(p);
}

fn use_inc_both() -> (v: u32)
    ensures
        v == 5,
{
    let mut p = Pair { a: 1, b: 2 };
    inc_both(&mut p);
    p.a + p.b
}

fn main() {}
}
