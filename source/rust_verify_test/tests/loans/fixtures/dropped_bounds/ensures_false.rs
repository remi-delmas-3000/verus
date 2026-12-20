// Each verifying function of the FP programs with `ensures false`; every one must fail.
use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures false,
{ val }

fn lifetime_translator_ok<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn expand<'short, 'long, T>(x: &'short T) -> (r: &'long T)
    ensures false,
{
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator_ok;
    f(&&(), x)
}

fn lifetime_translator_mut<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp mut T) -> (r: &'out mut T)
{ val }

fn expand_mut<'short, 'long, T>(x: &'short mut T) -> (r: &'long mut T)
    ensures false,
{
    let f: for<'x> fn(&'static &'static (), &'x mut T) -> &'long mut T = lifetime_translator_mut;
    f(&&(), x)
}

} // verus!

fn main() {}
