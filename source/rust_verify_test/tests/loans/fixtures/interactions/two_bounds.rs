// One result origin, two independent input requirements. Deliberately put
// the result source last, in a different order from the destination binder.
use vstd::prelude::*;

verus! {

fn project<'out, 'left, 'right>(
    _pl: &'out &'left (), _pr: &'out &'right (),
    _r: &'right u32, l: &'left u32,
) -> &'out u32 {
    l
}

fn caller(l: &'static u32, r: &'static u32) -> u32 {
    let f: for<'a, 'b> fn(
        &'static &'static (), &'static &'static (), &'b u32, &'a u32,
    ) -> &'static u32 = project;
    let g = f;
    let first = g(&&(), &&(), r, l);

    // Counterfactuals for the *strict* contract with both 'static
    // obligations. An implementation must check admission even on discard.
    #[cfg(short_left)]
    { let x = 7u32; let _ = g(&&(), &&(), r, &x); }
    #[cfg(short_right)]
    { let x = 7u32; let _ = g(&&(), &&(), &x, l); }

    *first
}

}

fn main() {}
