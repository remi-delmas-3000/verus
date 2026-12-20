// Consumer crate: `apply` is verified once against the callback interface of its pointer
// type, with no provider in scope. It states the value-level precondition
// `f.requires((x,))`, without which no call through an opaque pointer verifies.
use vstd::prelude::*;

verus! {

pub fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}

} // verus!
