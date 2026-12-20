// The write through m happens while the callback result is live, but the result is
// never used again. No undefined behavior under Tree Borrows (the write only disables
// the result's tag).
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn consumer_mut_unused(f: fn(&u32) -> &u32, m: &mut u32) -> u32
    requires forall|y: &u32| #[trigger] f.requires((y,)),
{
    let r = f(&*m);
    *m = 5;
    0
}

fn uses() {
    let mut z = 1u32;
    let _a = consumer_mut_unused(first, &mut z);
}

} // verus!
fn main() {}
