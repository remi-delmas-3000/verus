// Positive neighbor of the escape cases, with the proved provider `first` in every
// escape position. Expected: verifies; each conversion carries a refinement assertion
// (or the position is unsupported, recorded as measured).
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}

fn get() -> (g: fn(&u32) -> &u32)
    ensures forall|y: &u32| #[trigger] g.requires((y,)),
{
    first
}

struct H { f: fn(&u32) -> &u32 }

fn id<T>(t: T) -> (r: T)
    ensures r == t,
{ t }

fn u_return() { let x = 1u32; let _a = apply(get(), &x); }
fn u_struct() { let x = 1u32; let h = H { f: first }; let _a = apply(h.f, &x); }
fn u_generic() { let x = 1u32; let g = id::<fn(&u32) -> &u32>(first); let _a = apply(g, &x); }
fn u_cast() { let x = 1u32; let _a = apply(first as fn(&u32) -> &u32, &x); }
fn u_tuple() { let x = 1u32; let t: (fn(&u32) -> &u32, u8) = (first, 0u8); let _a = apply(t.0, &x); }
fn u_reassign() { let x = 1u32; let mut f: fn(&u32) -> &u32 = first; f = first; let _a = apply(f, &x); }
fn u_match(c: bool) { let x = 1u32; let g: fn(&u32) -> &u32 = match c { true => first, false => first }; let _a = apply(g, &x); }
fn u_block() { let x = 1u32; let g: fn(&u32) -> &u32 = { let _z = 0u8; first }; let _a = apply(g, &x); }
fn u_borrow() { let x = 1u32; let g: fn(&u32) -> &u32 = first; let rg = &g; let _a = apply(*rg, &x); }

} // verus!
fn main() {}
