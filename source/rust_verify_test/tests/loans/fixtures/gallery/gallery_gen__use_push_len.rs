use vstd::prelude::*;

verus! {

fn push_len(v: &mut Vec<usize>)
    ensures
        final(v)@ == old(v)@.push(old(v)@.len() as usize),
{
    v.push(v.len());
}

fn use_push_len() -> usize {
    let mut v: Vec<usize> = vec![7, 8];
    push_len(&mut v);
    v.len()
}

fn main() {}
}
