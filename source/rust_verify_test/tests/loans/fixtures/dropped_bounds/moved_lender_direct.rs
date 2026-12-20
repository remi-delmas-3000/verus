use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};
verus! {
fn id_mut<'a>(x: &'a mut Tracked<PointsTo<u32>>) -> (r: &'a mut Tracked<PointsTo<u32>>)
    ensures *r == *old(x), *final(x) == *final(r),
{ x }
fn write_through() -> (v: u32)
    ensures v == 2,
{
    let (cell, mut perm) = PCell::new(1u32);
    let a = id_mut(&mut perm);
    let moved = perm;
    cell.write(Tracked(a.borrow_mut()), 2);
    cell.read(Tracked(moved.borrow()))
}
}
fn main() {}
