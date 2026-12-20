// As w02c_write_live_unused.rs, with a direct call of the static-returning provider.
// No undefined behavior: the result points to SEVEN.
use vstd::prelude::*;

verus! {

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn direct_static_write(m: &mut u32) -> u32
{
    let r = second_static(&*m);
    *m = 5;
    0
}

fn uses() {
    let mut z = 1u32;
    let _a = direct_static_write(&mut z);
}

} // verus!
fn main() {}
