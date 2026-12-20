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

fn tick(c: &mut Counter)
    requires
        *old(c).r < 100,
        old(c).n < 100,
    ensures
        final(c).n == old(c).n + 1,
        *final(c).r == *old(c).r + 1,
{
    *c.r += 1;
    c.n += 1;
}

fn stale_counter() {
    let mut x: u32 = 0;
    let ex = expand_mut(&mut x);
    let mut c = Counter { r: ex, n: 0 };
    x = 9;
    tick(&mut c);
}

fn main() {}
}
