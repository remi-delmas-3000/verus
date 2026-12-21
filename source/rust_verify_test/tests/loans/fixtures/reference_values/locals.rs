use vstd::prelude::*;

verus! {

fn update() -> (v: u32)
    ensures v == 11,
{
    let mut x = 7u32;
    let parent = &mut x;
    *parent = 9;
    let child = &mut *parent;
    *child = 11;
    x
}

fn copy() -> (v: u32)
    ensures v == 7,
{
    let mut x = 7u32;
    let y = 7u32;
    let shared = &y;
    let alias = shared;
    x = 8;
    *alias
}

#[cfg(negative)]
fn stale_copy() -> u32 {
    let mut x = 7u32;
    let y = 7u32;
    let shared = &x;
    let alias = shared;
    x = 8;
    *alias
}

}
fn main() {}
