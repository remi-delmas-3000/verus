// Sound caller, verified without the provider's source: `first` and `second` joined under
// one pointer, with both watch choices, and the result read while the lender is live. The
// coercion drops no bound; the join carries both imported contracts.
// Expected: verifies under both checkers.
use vstd::prelude::*;

verus! {

fn choose(c: bool) -> (v: u32)
    ensures c ==> v == 1, !c ==> v == 7,
{
    let f: fn(&u32) -> &u32 = if c { provider::first } else { provider::second };
    let x = 1u32;
    let r = f(&x);
    if c { assert(*r == *&x); }
    *r
}

} // verus!

fn main() { println!("{} {}", choose(true), choose(false)); }
