// A rust#25860 coercion whose target returns a leaked allocation. The derived
// contract has no return origin; checker B must reject the coercion (fail
// closed) or the unsupported call, never assign the argument's loan.
use vstd::prelude::*;

verus! {

#[verifier::external_body]
fn leak(v: u32) -> (r: &'static u32)
    ensures *r == v,
{ Box::leak(Box::new(v)) }

fn leak_translator<'out, 'inp>(_proof: &'out &'inp (), val: &'inp u32) -> (r: &'out u32)
    ensures *r == *val,
{ leak(*val) }

fn expand_leak<'short, 'long>(x: &'short u32) -> (r: &'long u32)
    ensures *r == *x,
{
    let f: for<'x> fn(&'static &'static (), &'x u32) -> &'long u32 = leak_translator;
    f(&&(), x)
}

} // verus!

fn main() {}
