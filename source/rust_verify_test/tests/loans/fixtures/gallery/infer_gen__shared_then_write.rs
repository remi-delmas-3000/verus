use vstd::prelude::*;

verus! {

fn shared_then_write(n: u32) -> (r: u32)
    ensures
        r == 2,
{
    let mut x: u32 = 1;
    let s = &x;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
        decreases n - i,
    {
        let y: u32 = *s;
        let z: u32 = x;
        i += 1;
    }
    let y: u32 = *s;
    x = 2;
    x
}

fn main() {}
}
