// Unsound caller, verified without the provider's source: only the exported contract and
// the compiled rlib are present. The coercion drops the implied bound `'inp: 'out`
// (rust#25860), and the result of the call is read after its lender `x` is reassigned.
// Measured: both checkers reject at the coercion, because a residual obligation of a
// target in another crate is not mapped yet (open requirement 4 of the design record).
// Intended: checker A rejects the direct call inside `expand`; checker B accepts the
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
