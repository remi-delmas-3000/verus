// Sound: the result of a call through the rust#25860 pointer is used while its
// exec lender `x` is live and unmodified. The pointer type is honest about the
// result's lifetime only through the dropped bound.
use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn reader() -> (v: u32)
    ensures v == 5,
{
    let x = 5u32;
    let f: for<'x> fn(&'static &'static (), &'x u32) -> &'static u32 = lifetime_translator;
    let r = f(&&(), &x);
    *r
}

} // verus!

fn main() { println!("reader returned {}", reader()); }
