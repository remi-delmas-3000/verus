use vstd::loans;
use vstd::prelude::*;

verus! {

fn clear_anc(v: &mut [u32]) {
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

fn main() {}
}
