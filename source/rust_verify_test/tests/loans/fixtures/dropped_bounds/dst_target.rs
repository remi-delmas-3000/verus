// A target that stores its argument through a mutable reference to a reference.
use vstd::prelude::*;

verus! {

fn store<'out, 'inp, T>(_proof: &'out &'inp (), dst: &mut &'out T, val: &'inp T) {
    *dst = val;
}

fn expand_into<'short, 'long, T>(x: &'short T, dst: &mut &'long T) {
    let f: for<'x> fn(&'static &'static (), &mut &'long T, &'x T) = store;
    f(&&(), dst, x)
}

} // verus!

fn main() {}
