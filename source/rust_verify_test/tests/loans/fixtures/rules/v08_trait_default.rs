// A trait method with a default body (returns the static) overridden by an
// impl that returns its argument. The pointer is <S as Tr>::m, whose actual
// target is S's impl. A stale read of the result after writing x is UB.
use vstd::prelude::*;

verus! {

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub trait Tr {
    fn m<'a>(x: &'a u32) -> (r: &'a u32) { &SEVEN }
}

pub struct S;

impl Tr for S {
    fn m<'a>(x: &'a u32) -> (r: &'a u32) { x }
}

fn read() -> (v: u32) {
    let mut x = 1u32;
    let f: fn(&u32) -> &u32 = <S as Tr>::m;
    let r = f(&x);
    x = 2;
    *r
}

} // verus!
fn main() {}
