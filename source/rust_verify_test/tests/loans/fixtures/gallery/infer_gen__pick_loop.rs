use vstd::prelude::*;

verus! {

fn pick_loop(n: u32) -> u32
    requires
        n < 1000,
{
    let mut a: u32 = 0;
    let mut b: u32 = 0;
    let mut r = &mut a;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
        decreases n - i,
    {
        if i % 2 == 0 {
            r = &mut b;
        } else {
            r = &mut a;
        }
        *r = i;
        i += 1;
    }
    *r = 7;
    let y: u32 = b;
    a
}

fn main() {}
}
