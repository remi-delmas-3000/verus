// Both binders have a region at index zero. Only the outer one participates
// in 'a: 'static. The callback's own lifetime remains universally quantified.
use vstd::prelude::*;

verus! {

fn forward<'out, 'input>(
    _proof: &'out &'input (), x: &'input u32,
    _callback: for<'inner> fn(&'inner u32) -> &'inner u32,
) -> &'out u32 {
    x
}

fn identity(x: &u32) -> &u32 { x }

fn caller(x: &'static u32) -> u32 {
    let f: for<'a> fn(
        &'static &'static (), &'a u32, for<'b> fn(&'b u32) -> &'b u32,
    ) -> &'static u32 = forward;
    let r = f(&&(), x, identity);
    *r
}

}

fn main() {}
