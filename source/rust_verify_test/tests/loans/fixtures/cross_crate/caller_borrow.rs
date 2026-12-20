// Caller crate: borrows a pointer local that holds the imported external_body provider
// and passes the dereferenced borrow to the imported consumer. Expected: rejected at the
// conversion.
use vstd::prelude::*;

verus! {

fn uses() {
    let x = 1u32;
    let g: fn(&u32) -> &u32 = providers::trusted;
    let rg = &g;
    let _a = apply_lib::apply(*rg, &x);
}

} // verus!
fn main() {}
