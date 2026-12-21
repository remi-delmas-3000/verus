use vstd::prelude::*;

verus! {

pub fn freeze(p: *mut u32) -> *const u32 { p as *const u32 }
pub fn thaw(p: *const u32) -> *mut u32 { p as *mut u32 }

}
