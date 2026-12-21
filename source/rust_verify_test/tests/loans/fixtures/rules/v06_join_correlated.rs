// Join correlation: the write happens only when the static target was selected, so the program is safe at run time. It verifies only if the selector-outcome correlation is kept (requirement 9).
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn read(c: bool) -> (v: u32) {
    let mut x = 1u32;
    let f: fn(&u32) -> &u32 = if c { first } else { second_static };
    let r = f(&x);
    #[cfg(not(write_lender))]
    if !c { x = 2; }
    #[cfg(write_lender)]
    if c { x = 2; }
    *r
}

} // verus!
fn main() {}
