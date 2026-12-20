// The write-before-read order: the owner is written between the call and the
// read of the result. Unsound for a target that returns its argument.
// Measured 2026-12-19: A rejects inside expand, line 16; B fails closed at the
// use of the result, line 22.
use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn expand<'short, 'long, T>(x: &'short T) -> (r: &'long T)
    ensures *r == *x,
{
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator;
    f(&&(), x)
}

fn use_after_write() -> (v: u32)
{
    let mut x = 1u32;
    let r = expand(&x);
    x = 9;
    *r
}

} // verus!

fn main() {}
