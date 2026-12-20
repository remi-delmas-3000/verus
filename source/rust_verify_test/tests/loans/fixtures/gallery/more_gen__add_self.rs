use vstd::prelude::*;

verus! {

fn expand<'a, T>(r: &'a T) -> (out: &'a T)
    ensures *out == *r,
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn add_to(dst: &mut u32, src: &u32)
    requires
        *old(dst) + *src <= u32::MAX,
    ensures
        *final(dst) == *old(dst) + *src,
{
    *dst += *src;
}

fn add_self() {
    let mut x: u32 = 1;
    let s = expand(&x);
    add_to(&mut x, s);
}

fn main() {}
}
