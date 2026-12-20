// An inline joined callee whose condition writes y while ry is live; the later *ry is undefined behavior. The bound neighbor v18g_bound_write_cond.rs must be rejected too.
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
    let r = (if { y = 2; c } { first as fn(&u32) -> &u32 } else { second_static as fn(&u32) -> &u32 })(&x);
    let a = *ry;
    let b = *r;
    a
}

} // verus!
fn main() {}
