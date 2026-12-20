// Example B of RUSTC-LIFETIME-HOLE.md (docs/loans) with a verified expand_mut.
use vstd::prelude::*;

verus! {

fn lifetime_translator_mut<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp mut T) -> (r: &'out mut T)
{ val }

fn expand_mut<'short, 'long, T>(x: &'short mut T) -> (r: &'long mut T)
{
    let f: for<'x> fn(&'static &'static (), &'x mut T) -> &'long mut T = lifetime_translator_mut;
    f(&&(), x)
}

fn example_b() -> (v: u32)
    ensures v == 1,
{
    let mut x = 0u32;
    let a = expand_mut(&mut x);
    let b = &mut x;
    *b = 1;
    *a = 2;
    x
}

} // verus!

fn main() { println!("example_b returned {}", example_b()); }
