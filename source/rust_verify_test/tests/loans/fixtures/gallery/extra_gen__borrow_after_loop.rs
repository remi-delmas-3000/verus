use vstd::prelude::*;

verus! {

fn incr(y: &mut u32)
    requires
        *old(y) < u32::MAX,
    ensures
        *final(y) == *old(y) + 1,
{
    *y += 1;
}

fn borrow_after_loop(n: u32) -> (r: u32)
    requires
        n < 1000,
    ensures
        r == n + 1,
{
    let mut x: u32 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            x == i,
        decreases n - i,
    {
        incr(&mut x);
        i += 1;
    }
    incr(&mut x);
    x
}

fn main() {}
}
