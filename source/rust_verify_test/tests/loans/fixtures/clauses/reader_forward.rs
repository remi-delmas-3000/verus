use vstd::loans;
use vstd::prelude::*;

verus! {
pub fn forward(p: &u32) -> (v: u32)
    requires loans::readable(p),
    ensures v == *p,
{ reader::read(p) }
}
