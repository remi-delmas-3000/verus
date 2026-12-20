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

fn push_len(v: &mut Vec<usize>)
    ensures
        final(v)@ == old(v)@.push(old(v)@.len() as usize),
{
    v.push(v.len());
}

fn main() {}
}
