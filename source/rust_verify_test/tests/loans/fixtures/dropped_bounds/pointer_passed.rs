use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn call<'long, T>(f: for<'x> fn(&'static &'static (), &'x T) -> &'long T, x: &T) -> &'long T {
    f(&&(), x)
}

fn expand<'short, 'long, T>(x: &'short T) -> (r: &'long T) {
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator;
    call(f, x)
}

} // verus!

fn main() {}
