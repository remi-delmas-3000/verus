// Opaque callback, one crate: `apply` is verified once from the callback interface of
// its pointer type, and the read at `*r` is justified by that interface, not by the
// providers' bodies. `uses` passes `first`, `second_static` and a runtime-selected
// pointer. Mode C drops the returned tag; `apply` then fails with loan-check errors only.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

pub fn second_static<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &SEVEN }

fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}

fn uses(c: bool) {
    let x = 1u32;
    let _a = apply(first, &x);
    let _b = apply(second_static, &x);
    let f: fn(&u32) -> &u32 = if c { first } else { second_static };
    let _c = apply(f, &x);
}

} // verus!
fn main() {}
