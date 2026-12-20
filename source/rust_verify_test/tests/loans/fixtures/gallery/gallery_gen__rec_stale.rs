use vstd::prelude::*;

verus! {

fn expand_mut<'a, T>(r: &'a mut T) -> (out: &'a mut T)
    ensures *out == *old(r), *final(r) == *final(out),
{ r }

fn count(n: u32, acc: &mut u32)
    requires
        *old(acc) + n <= u32::MAX,
    ensures
        *final(acc) == *old(acc) + n,
    decreases n,
{
    if n > 0 {
        *acc += 1;
        count(n - 1, acc);
    }
}

fn rec_stale() -> u32 {
    let mut x: u32 = 0;
    let a = expand_mut(&mut x);
    count(2, a);
    x = 5;
    count(1, a);
    x
}

fn main() {}
}
