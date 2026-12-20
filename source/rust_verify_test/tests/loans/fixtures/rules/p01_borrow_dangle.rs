// A dangling provider reaches the opaque consumer through a borrow of a pointer local.
// Expected: rejected at the conversion of `dangle`. The program is undefined behavior
// (dangling reference).
use vstd::prelude::*;

verus! {

pub fn dangle<'a>(x: &'a u32) -> (r: &'a u32)
{
    let y = *x;
    &y
}

fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}

fn uses() {
    let x = 1u32;
    let g: fn(&u32) -> &u32 = dangle;
    let rg = &g;
    let _a = apply(*rg, &x);
}

} // verus!
fn main() {}
