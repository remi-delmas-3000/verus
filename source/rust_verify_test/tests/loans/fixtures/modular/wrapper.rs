use vstd::prelude::*;
verus! {

pub fn forward<'a>(x: &'a u32, y: &u32) -> (r: &'a u32)
    ensures *r == *x,
{ provider::project(x, y) }

}
