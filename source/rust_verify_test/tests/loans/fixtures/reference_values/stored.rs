use vstd::prelude::*;

verus! {

struct Holder<'a> {
    r: &'a u32,
}

fn replace() -> (v: u32)
    ensures v == 7,
{
    let mut a = 7u32;
    let mut b = 7u32;
    let mut holder = Holder { r: &a };
    holder.r = &b;
    #[cfg(negative)]
    { b = 9; }
    #[cfg(not(negative))]
    { a = 9; }
    *holder.r
}

}
fn main() {}
