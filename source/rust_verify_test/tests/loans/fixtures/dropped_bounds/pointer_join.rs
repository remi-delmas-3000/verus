// A join of two coerced pointers: only a run-time companion could carry the target.
use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn lifetime_translator2<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn expand<'short, 'long, T>(x: &'short T, b: bool) -> (r: &'long T) {
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T =
        if b { lifetime_translator } else { lifetime_translator2 };
    f(&&(), x)
}

} // verus!

fn main() {}
