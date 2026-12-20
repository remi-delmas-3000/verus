// The pointer is called in the function that owns the tracked lender.
use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn local() -> (v: u32)
    ensures v == 1,
{
    let (cell, perm) = PCell::new(1u32);
    let f: for<'x> fn(&'static &'static (), &'x Tracked<PointsTo<u32>>) -> &'static Tracked<PointsTo<u32>> = lifetime_translator;
    let r = f(&&(), &perm);
    cell.read(Tracked(r.borrow()))
}

} // verus!

fn main() { println!("local returned {}", local()); }
