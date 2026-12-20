use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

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

fn stale_find() {
    let mut p = Pair { a: 1, b: 2 };
    let e = expand_mut(&mut p);
    match find(e, 1) {
        Some(r) => {
            let x: u32 = p.a;
            *r = 5;
        }
        None => {
        }
    }
}

fn main() {}
}
