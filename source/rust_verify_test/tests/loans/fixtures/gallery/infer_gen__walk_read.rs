use vstd::loans;
use vstd::prelude::*;

verus! {

fn walk_read() -> usize {
    let mut v: Vec<u32> = vec![1, 2, 3];
    let mut s: &mut [u32] = v.as_mut_slice();
    while s.len() > 0
        invariant
            loans::span(s) == loans::span(v).elems(v.len() - s@.len(), v.len()),
        decreases s@.len(),
    {
        let (a, b) = s.split_at_mut(1);
        a[0] = 0;
        s = b;
    }
    v.len()
}

fn main() {}
}
