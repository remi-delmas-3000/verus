// The covering-set case (requirement 21): the target returns through argument
// 0 while the mapped condition names argument 1. An edge justified only by the
// condition would name the wrong argument; the derivation finds no supported
// origin for `*proof` (a reference loaded from a pointee), so checker B must
// reject the coercion (fail closed), not assign argument 1.
use vstd::prelude::*;

verus! {

fn proof_translator<'out, 'inp>(proof: &'out &'inp u32, _val: &'inp u32) -> (r: &'out u32)
    ensures *r == **proof,
{ *proof }

fn expand_proof<'short, 'long>(y: &'short u32) -> (r: &'long u32)
    ensures *r == 7,
{
    let f: for<'x> fn(&'static &'static u32, &'x u32) -> &'long u32 = proof_translator;
    f(&&7, y)
}

} // verus!

fn main() {}
