use vstd::prelude::*;

verus! {

fn round_trip(p: *mut u32) -> *mut u32 {
    let q = raw::freeze(p);
    raw::thaw(q)
}

}
fn main() {}
