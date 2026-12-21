// Neither the coerced pointer nor its body is visible in the client.
// The direct wrapper inherits the residual from the pointer call.
use vstd::prelude::*;

verus! {

fn forward<'long, 'short>(x: &'short u32) -> &'long u32 {
    let f: for<'a> fn(&'static &'static (), &'a u32) -> &'long u32 = extract;
    f(&&(), x)
}

fn extract<'long, 'short>(_p: &'long &'short (), v: &'short u32) -> &'long u32 { v }

fn demands_static(x: &'static u32) -> u32 { *x }

fn caller() -> u32 {
    let x = 5u32;
    let borrowed = forward(&x);
    #[cfg(escapes)]
    { demands_static(borrowed) }
    #[cfg(not(escapes))]
    { *borrowed }
}

}

fn main() {}
