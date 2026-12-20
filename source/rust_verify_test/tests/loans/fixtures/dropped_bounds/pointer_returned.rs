use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn make<'long, T>() -> for<'x> fn(&'static &'static (), &'x T) -> &'long T {
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator;
    f
}

} // verus!

fn main() {}
