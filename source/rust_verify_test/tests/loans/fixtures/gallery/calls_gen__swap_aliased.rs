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

fn swap_aliased() {
    let mut x: u32 = 1;
    let a = expand_mut(&mut x);
    let b = expand_mut(&mut x);
    swap(a, b);
}

fn main() {}
}
