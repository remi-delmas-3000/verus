use vstd::prelude::*;

verus! {

fn present() -> (v: u32)
    ensures v == 2,
{
    let mut x = 1u32;
    let item = Some(&mut x);
    #[cfg(negative)]
    { x = 2; }
    match item {
        Some(r) => { *r = 2; }
        None => {}
    }
    x
}

fn absent() -> (v: u32)
    ensures v == 1,
{
    let x = 1u32;
    let item: Option<&mut u32> = None;
    match item {
        Some(r) => { *r = 2; }
        None => {}
    }
    let marker = &x;
    *marker
}

struct Layer<T> { inner: T }

fn nested() -> (v: u32)
    ensures v == 4,
{
    let mut x = 1u32;
    let item = Layer { inner: Some(&mut x) };
    #[cfg(negative)]
    { x = 4; }
    match item {
        Layer { inner: Some(r) } => { *r = 4; }
        Layer { inner: None } => {}
    }
    x
}

}
fn main() {}
