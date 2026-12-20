use vstd::prelude::*;

verus! {

fn tiny() -> (r: u32)
    ensures
        r == 2,
{
    let mut x: u32 = 0;
    let a = &mut x;
    let c = &mut *a;
    *c = 1;
    let b = &mut x;
    *b = 2;
    x
}

fn main() {}
}
