use vstd::prelude::*;
verus! {
fn consumer() -> u32 {
    let x = 5u32;
    let r = provider::identity(&x);
    *r
}
}
fn main() {}
