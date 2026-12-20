// p1a_twice_alone.rs with #[verifier::rlimit(300)] on the consumer.
use vstd::prelude::*;

verus! {

pub fn first<'a>(x: &'a u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

#[verifier::rlimit(300)]
fn apply_twice(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r1 = f(x);
    let r2 = f(x);
    let a = *r1;
    let _b = *r2;
    a
}

fn uses() {
    let x = 1u32;
    let _a = apply_twice(first, &x);
}

} // verus!
fn main() {}
