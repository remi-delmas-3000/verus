// A verified expand_mut whose lender is a tracked token.
use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};

verus! {

fn lifetime_translator_mut<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp mut T) -> (r: &'out mut T)
    ensures *r == *old(val), *final(val) == *final(r),
{ val }

fn expand_mut<'short, 'long, T>(x: &'short mut T) -> (r: &'long mut T)
    ensures *r == *old(x), *final(x) == *final(r),
{
    let f: for<'x> fn(&'static &'static (), &'x mut T) -> &'long mut T = lifetime_translator_mut;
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

// A non-erased lender needs both the physical permission and the
// prophecy linking the returned reference to the final value of local.
fn use_locally() -> (v: u32)
    ensures v == 3,
{
    let mut local = 1u32;
    let r = expand_mut(&mut local);
    *r = 3;
    local
}

} // verus!

fn main() { println!("write_through returned {}", write_through()); }
