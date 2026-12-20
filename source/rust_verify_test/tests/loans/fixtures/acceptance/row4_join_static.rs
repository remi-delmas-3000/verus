// Join of `first` with a provider that returns a named immutable static (the promoted
// `&7` of promoted_constant.rs has a separate return limitation). Before function-pointer
// support the caller was unsupported_body; it is now instrumented.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn read(c: bool) -> (v: u32) ensures c ==> v == 1, !c ==> v == 7 {
    let x = 1u32;
    let f: fn(&u32) -> &u32 = if c { first } else { second_static };
    let r = f(&x);
    *r
}

} // verus!
fn main() {}
