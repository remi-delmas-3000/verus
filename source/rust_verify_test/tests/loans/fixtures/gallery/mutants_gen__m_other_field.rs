use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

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

fn m_other_field() -> u32 {
    let mut p = Pair { a: 1, b: 2 };
    let r = left(expand_mut(&mut p));
    p.b = 3;
    *r = 5;
    p.b
}

fn main() {}
}
