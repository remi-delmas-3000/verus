// rust#25860 written in verified code: no external_body anywhere.
use vstd::prelude::*;

verus! {

fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn expand<'short, 'long, T>(x: &'short T) -> (r: &'long T)
    ensures *r == *x,
{
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator;
    f(&&(), x)
}

fn dangling() -> (r: &'static u32)
    ensures *r == 7,
{
    let b = Box::new(7u32);
    expand(&*b)
}

/// Example A: proves 7; reads freed memory.
fn example_a() -> (v: u32)
    ensures v == 7,
{
    let r = dangling();
    let _other = Box::new(99u32);
    *r
}

} // verus!

fn main() { println!("example_a returned {}", example_a()); }
