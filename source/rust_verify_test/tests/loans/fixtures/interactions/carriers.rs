// One process compares all five pointer kinds. The wrappers have the same
// pointee so a value-only encoding cannot distinguish the input paths.
use vstd::prelude::*;

verus! {

pub fn shared(x: &u32) -> &u32 { x }
pub fn loan_mut(x: &mut u32) -> &mut u32 { x }
pub fn raw_const(x: *const u32) -> *const u32 { x }
pub fn raw_mut(x: *mut u32) -> *mut u32 { x }
pub fn boxed(x: Box<u32>) -> Box<u32> { x }

// A stored pointer has both a slot and a referent. The result exchanges
// the raw pointer positions and moves the box without moving its allocation.
pub fn route<'a>(a: &'a u32, b: &'a mut u32, p: *mut u32, q: *const u32, z: Box<u32>)
    -> (&'a u32, &'a mut u32, *const u32, *mut u32, Box<u32>)
{
    let slot = (a, b, p, q, z);
    (slot.0, slot.1, slot.3, slot.2, slot.4)
}

}

fn main() {}
