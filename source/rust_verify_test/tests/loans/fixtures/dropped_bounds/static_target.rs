// The `second` shape: a rust#25860 coercion whose target returns a promoted
// constant, not its argument. The target's derived contract has no return
// origin, so checker B must reject the coercion (fail closed, requirement 8:
// the mapped condition may not supply the origin). Measured 2026-12-19:
// B rejects at the coercion, line 17; A also rejects, line 18 (the direct call
// checks the target's signature bound even though the body never uses it, the
// same conservatism as expand_mut_tracked.rs).
use vstd::prelude::*;

verus! {

fn constant_translator<'out, 'inp>(_proof: &'out &'inp (), _val: &'inp u32) -> (r: &'out u32)
    ensures *r == 7,
{ &7 }

fn expand_const<'short, 'long>(x: &'short u32) -> (r: &'long u32)
    ensures *r == 7,
{
    let f: for<'x> fn(&'static &'static (), &'x u32) -> &'long u32 = constant_translator;
    f(&&(), x)
}

fn use_const() -> (v: u32)
    ensures v == 7,
{
    let x = 1u32;
    let r = expand_const(&x);
    *r
}

} // verus!

fn main() { println!("{}", use_const()); }
