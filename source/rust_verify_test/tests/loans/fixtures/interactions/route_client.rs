use vstd::prelude::*;
use routing::*;
verus! {
fn through_raw(p: *const u32) -> *const u32 {
    let r = raw_const(p);
    raw_const(r)
}
fn through_box(p: Box<u32>) -> Box<u32> {
    boxed(p)
}
fn through_tuple<'a>(a: &'a u32, b: &'a mut u32, p: *mut u32, q: *const u32, z: Box<u32>)
    -> (&'a u32, &'a mut u32, *mut u32, *const u32, Box<u32>)
{
    let slot = route(a, b, p, q, z);
    (slot.0, slot.1, slot.3, slot.2, slot.4)
}
}
fn main() {}
