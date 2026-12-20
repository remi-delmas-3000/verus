use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn count(n: u32, acc: &mut u32)
    requires
        *old(acc) + n <= u32::MAX,
    ensures
        *final(acc) == *old(acc) + n,
    decreases n,
{
    if n > 0 {
        *acc += 1;
        count(n - 1, acc);
    }
}

fn count_to(n: u32) -> (r: u32)
    ensures
        r == n,
{
    let mut x: u32 = 0;
    count(n, &mut x);
    x
}

fn main() {}
}
