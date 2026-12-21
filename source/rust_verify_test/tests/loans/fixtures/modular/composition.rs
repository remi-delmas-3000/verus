use vstd::prelude::*;
verus! {

fn repeated() -> u32 {
    let x = 7u32;
    let y = 7u32;
    let r = wrapper::forward(&x, &y);
    let s = wrapper::forward(r, &y);
    *s
}

fn stale_forward() -> u32 {
    let mut x = 7u32;
    let y = 7u32;
    let r = wrapper::forward(&x, &y);
    x = 8;
    *r
}

fn discarded_read() -> u32 {
    let mut x = 7u32;
    let r = &x;
    let _ = provider::inspect(&mut x);
    *r
}

fn discarded() -> u32 {
    let mut x = 7u32;
    let r = &x;
    let _ = provider::replace(&mut x);
    *r
}

}
fn main() {}
