use vstd::prelude::*;

verus! {
fn inc(x: u64) -> (r: u64)
    requires x < 1000,
    ensures r == x + 1,
{ x + 1 }

fn apply_once<F: FnOnce(u64) -> u64>(f: F, x: u64) -> (r: u64)
    requires f.requires((x,)),
    ensures f.ensures((x,), r),
{ f(x) }

fn run_at_five<F: Fn(u64) -> u64>(f: F) -> (r: u64)
    requires
        f.requires((5u64,)),
        forall|y: u64| f.ensures((5u64,), y) ==> y == 6,
    ensures r == 6,
{ f(5) }

fn via_mut<F: FnMut(u64) -> u64>(mut f: F, x: u64) -> (r: u64)
    requires f.requires((x,)),
    ensures f.ensures((x,), r),
{ f(x) }

fn demo() {
    let p: fn(u64) -> u64 = inc;
    let a = apply_once(p, 5);
    assert(a == 6);
    let b = run_at_five(p);
    assert(b == 6);
    let c = |x: u64| -> (y: u64)
        requires x < 1000,
        ensures y == x + 1,
    { x + 1 };
    let d = via_mut(c, 5);
    assert(d == 6);
}
}

fn main() {}
