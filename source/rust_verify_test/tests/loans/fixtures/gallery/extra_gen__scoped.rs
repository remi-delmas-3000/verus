use vstd::prelude::*;

verus! {

fn scoped() -> (r: u32)
    ensures
        r == 0,
{
    let y: u32 = 0;
    {
        let mut x: u32 = 1;
        let r = &mut x;
        *r = 2;
    }
    y
}

fn main() {}
}
