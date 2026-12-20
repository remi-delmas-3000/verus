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

fn main() {}
}
