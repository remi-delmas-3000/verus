// Unsound caller, verified without the provider's source: only the exported contract and
// the compiled rlib are present. The coercion drops the implied bound `'inp: 'out`
// (rust#25860), and the result of the call is read after its lender `x` is reassigned.
// The paired control removes the intervening write. Both runs check that the
// imported provider dependency reaches the local user through expand.
// Checker A rejects the invocation inside `expand`. Checker B accepts the
// coercion, carries the edge from the imported contract, and rejects the read of `r`
// after `x` is reassigned (line 22).
use vstd::prelude::*;

verus! {

fn expand<'short, 'long>(x: &'short u32) -> &'long u32 {
    let f: for<'x> fn(&'static &'static (), &'x u32) -> &'long u32 = provider::lifetime_translator;
    f(&&(), x)
}

fn stale() -> u32 {
    let mut x = 1u32;
    let r = expand(&x);
    x = 2;
    *r
}

} // verus!

fn main() { println!("{}", stale()); }
