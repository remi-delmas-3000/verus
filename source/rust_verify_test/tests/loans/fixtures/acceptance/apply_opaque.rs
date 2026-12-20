// Opaque callback, one crate, first version: `apply` omits `f.requires((x,))` and `uses`
// adds two u32 results, so plain Verus already rejects it at the value level.
// apply_opaque_v2.rs is the corrected program.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32 {
    let r = f(x);
    *r
}

fn uses() -> u32 {
    let x = 1u32;
    let a = apply(first, &x);
    let b = apply(second_static, &x);
    let f: fn(&u32) -> &u32 = if a == 1 { first } else { second_static };
    apply(f, &x) + b
}

} // verus!
fn main() {}
