// Bound neighbor of v18f_inline_write_cond.rs: the same join bound to a local first.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }
fn read_write_cond(c: bool) -> (v: u32) {
    let mut y = 1u32;
    let x = 1u32;
    let ry = &y;
    let f: fn(&u32) -> &u32 = if { y = 2; c } { first } else { second_static };
    let r = f(&x);
    let a = *ry;
    let b = *r;
    a
}

} // verus!
fn main() {}
