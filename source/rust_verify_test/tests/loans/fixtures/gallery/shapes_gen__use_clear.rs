use vstd::loans;
use vstd::prelude::*;

verus! {

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub struct Counter<'a> {
    pub r: &'a mut u32,
    pub n: u32,
}

fn clear(v: &mut [u32]) {
    let mut s: &mut [u32] = v;
    while s.len() > 0
        invariant
            loans::span(s) == loans::span(v).elems(v.len() - s@.len(), v.len()),
        decreases s@.len(),
    {
        let (a, b) = s.split_at_mut(1);
        a[0] = 0;
        s = b;
    }
}

fn use_clear() -> usize {
    let mut v: Vec<u32> = vec![1, 2, 3];
    clear(v.as_mut_slice());
    v.len()
}

fn main() {}
}
