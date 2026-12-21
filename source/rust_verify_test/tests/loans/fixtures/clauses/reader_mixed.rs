use vstd::prelude::*;

verus! {
fn client() -> u32 {
    let x = 3u32;
    reader::checked(0, &x)
}
}
fn main() {}
