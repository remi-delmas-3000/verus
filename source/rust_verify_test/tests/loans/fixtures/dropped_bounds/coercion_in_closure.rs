// The coercion and the pointer call inside a closure body.
use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn dangling() -> (r: u32) {
    let c = || -> (r: &'static u32) {
        let b = Box::new(7u32);
        let f: for<'x> fn(&'static &'static (), &'x u32) -> &'static u32 = lifetime_translator;
        f(&&(), &*b)
    };
    *c()
}

} // verus!

fn main() {}
