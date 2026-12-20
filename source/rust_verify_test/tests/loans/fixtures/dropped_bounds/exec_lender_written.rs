// Unsound: the exec lender `x` is written while the result of a call through
// the rust#25860 pointer is still used. Tree Borrows disables the result's tag.
use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn reader() -> (v: u32)
    ensures v == 5,
{
    let mut x = 5u32;
    let f: for<'x> fn(&'static &'static (), &'x u32) -> &'static u32 = lifetime_translator;
    let r = f(&&(), &x);
    x = 6;
    *r
}

} // verus!

fn main() { println!("reader returned {}", reader()); }
