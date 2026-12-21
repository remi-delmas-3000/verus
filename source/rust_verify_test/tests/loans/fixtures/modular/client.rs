use vstd::prelude::*;
verus! {

fn live() -> u32 {
    let x = 7u32;
    let r = provider::identity(&x);
    *r
}

fn independent() -> u32 {
    let mut x = 7u32;
    let r = provider::constant(&x);
    x = 8;
    *r
}

fn stale() -> u32 {
    let mut x = 7u32;
    let r = provider::identity(&x);
    x = 8;
    *r
}

fn after_release() -> u32 {
    let mut x = 7u32;
    let r = provider::keep(&mut x, &x);
    *r = 2;
    x
}

fn during_call() -> u32 {
    let mut x = 7u32;
    let r = provider::keep_write(&mut x, &x);
    *r = 2;
    x
}

}
fn main() {}
