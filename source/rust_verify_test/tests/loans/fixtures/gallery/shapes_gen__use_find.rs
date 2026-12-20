use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub struct Counter<'a> {
    pub r: &'a mut u32,
    pub n: u32,
}

fn find<'a>(p: &'a mut Pair, k: u32) -> (r: Option<&'a mut u32>)
    ensures
        r is Some <==> (*old(p)).a == k,
        final(p).b == old(p).b,
{
    if p.a == k {
        Some(&mut p.a)
    } else {
        None
    }
}

fn use_find() -> (v: u32)
    ensures
        v == 2,
{
    let mut p = Pair { a: 1, b: 2 };
    match find(&mut p, 1) {
        Some(r) => {
            *r = 5;
        }
        None => {
        }
    }
    p.b
}

fn main() {}
}
