use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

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

fn left<'a>(p: &'a mut Pair) -> (r: &'a mut u32)
    ensures
        *r == (*old(p)).a,
        (*final(p)).a == *final(r),
        (*final(p)).b == (*old(p)).b,
{
    &mut p.a
}

fn m_swap_same_field() {
    let mut p = Pair { a: 1, b: 2 };
    let r1 = left(expand_mut(&mut p));
    let r2 = left(&mut p);
    swap(r1, r2);
}

fn main() {}
}
