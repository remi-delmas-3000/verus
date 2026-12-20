use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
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

fn main() {}
}
