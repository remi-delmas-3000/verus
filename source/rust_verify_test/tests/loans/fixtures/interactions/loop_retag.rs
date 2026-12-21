// At one syntactic call site, use a different origin on the next iteration.
// Both owners contain 5. Only the path of the last borrow decides the answer.
use vstd::prelude::*;

verus! {

fn forward(x: &u32) -> &u32 { x }

fn previous_owner() -> u32 {
    let mut a = 5u32;
    let b = 5u32;
    let f: fn(&u32) -> &u32 = forward;
    let mut r = &a;
    let mut i = 0u32;
    while i < 2
        invariant
            i <= 2,
            forall|z: &u32| #[trigger] f.requires((z,)),
        decreases 2 - i,
    {
        r = f(if i == 0 { &a } else { &b });
        i += 1;
    }
    a = 5;
    *r
}

fn last_owner() -> u32 {
    let a = 5u32;
    let mut b = 5u32;
    let f: fn(&u32) -> &u32 = forward;
    let mut r = &a;
    let mut i = 0u32;
    while i < 2
        invariant
            i <= 2,
            forall|z: &u32| #[trigger] f.requires((z,)),
        decreases 2 - i,
    {
        r = f(if i == 0 { &a } else { &b });
        i += 1;
    }
    b = 5;
    *r
}

}

fn main() {}
