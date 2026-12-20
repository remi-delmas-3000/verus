use vstd::prelude::*;

verus! {

fn push_len(v: &mut Vec<usize>)
    ensures
        final(v)@ == old(v)@.push(old(v)@.len() as usize),
{
    v.push(v.len());
}

fn main() {}
}
