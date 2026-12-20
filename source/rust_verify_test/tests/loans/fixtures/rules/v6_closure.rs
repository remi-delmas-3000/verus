// A non-capturing closure coerced to the interface pointer type at the call of the
// opaque consumer. Expected: rejected under --check-loans.
use vstd::prelude::*;

verus! {

fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}

fn uses() {
    let x = 1u32;
    let _a = apply(|y| y, &x);
}

} // verus!
fn main() {}
