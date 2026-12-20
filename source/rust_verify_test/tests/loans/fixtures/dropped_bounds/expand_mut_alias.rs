// The forwarding function writes through its &mut parameter while the pointer call's
// result is live: rustc ends the reborrow of `x` at the call, because 'x is unconstrained.
use vstd::prelude::*;

verus! {

fn lifetime_translator_mut<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp mut T) -> (r: &'out mut T)
{ val }

fn expand_mut_alias<'short, 'long>(x: &'short mut u32) -> (r: &'long mut u32)
    ensures *r == 2, *final(x) == 2,
{
    let f: for<'y> fn(&'static &'static (), &'y mut u32) -> &'long mut u32 = lifetime_translator_mut;
    let r = f(&&(), x);
    *x = 1;
    *r = 2;
    r
}

} // verus!

fn main() {}
