// Caller crate: imports both crates and passes each provider and a runtime-selected
// pointer to `apply`, verified without either body. Each conversion carries an assertion
// that the provider refines the callback interface of the pointer type.
use vstd::prelude::*;

verus! {

fn uses(c: bool) {
    let x = 1u32;
    let _a = apply_lib::apply(providers::first, &x);
    let _b = apply_lib::apply(providers::second_static, &x);
    let f: fn(&u32) -> &u32 = if c { providers::first } else { providers::second_static };
    let _c = apply_lib::apply(f, &x);
}

} // verus!
fn main() {}
