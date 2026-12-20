// Honest-signature control with an exec lender: the generic forwarder `expand`
// returns the lifetime of its argument; the caller uses the result while `x` is live.
use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn expand<'a, T>(x: &'a T) -> (r: &'a T)
    ensures *r == *x,
{
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'a T = lifetime_translator;
    f(&&(), x)
}

fn reader() -> (v: u32)
    ensures v == 5,
{
    let x = 5u32;
    let r = expand(&x);
    *r
}

} // verus!

fn main() { println!("reader returned {}", reader()); }
