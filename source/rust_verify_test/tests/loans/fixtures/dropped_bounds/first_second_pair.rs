// Two targets with the same pointer type and different proved origins, joined
// under one pointer. The coercion drops no bound, so no obligation is pending;
// the join means no single target contract applies. The caller reads the
// result while the lender is live, so the program is sound; record the
// coverage the monitor reports for the joined call.
use vstd::prelude::*;

verus! {

fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

fn second<'a>(_x: &'a u32) -> (r: &'a u32)
    ensures *r == 7,
{ &7 }

fn choose(c: bool) -> (v: u32)
    ensures c ==> v == 1, !c ==> v == 7,
{
    let f: fn(&u32) -> &u32 = if c { first } else { second };
    let x = 1u32;
    let r = f(&x);
    if c { assert(*r == *&x); }
    *r
}

} // verus!

fn main() { println!("{} {}", choose(true), choose(false)); }
