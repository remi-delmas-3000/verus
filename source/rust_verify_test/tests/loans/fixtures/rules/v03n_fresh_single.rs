// Safe neighbor of v03_stale_single.rs: the read happens before the write.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn read() -> (v: u32) ensures v == 1 {
    let mut x = 1u32;
    let f: fn(&u32) -> &u32 = first;
    let r = f(&x);
    let v = *r;
    x = 2;
    v
}

} // verus!
fn main() {}
