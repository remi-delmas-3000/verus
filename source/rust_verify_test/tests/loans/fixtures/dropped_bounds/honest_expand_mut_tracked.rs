// Honest-signature control: `expand_mut` returns the lifetime of its argument.
// A verified expand_mut whose lender is a tracked token.
use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};

verus! {

fn lifetime_translator_mut<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp mut T) -> (r: &'out mut T)
    ensures *r == *old(val), *final(val) == *final(r),
{ val }

fn expand_mut<'a, T>(x: &'a mut T) -> (r: &'a mut T)
    ensures *r == *old(x), *final(x) == *final(r),
{
    let f: for<'x> fn(&'static &'static (), &'x mut T) -> &'a mut T = lifetime_translator_mut;
    f(&&(), x)
}

fn write_through() -> (v: u32)
    ensures v == 2,
{
    let (cell, mut perm) = PCell::new(1u32);
    let a = expand_mut(&mut perm);
    cell.write(Tracked(a.borrow_mut()), 2);
    cell.read(Tracked(perm.borrow()))
}

} // verus!

fn main() { println!("write_through returned {}", write_through()); }
