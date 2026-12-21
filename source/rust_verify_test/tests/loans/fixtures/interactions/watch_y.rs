// The result always derives from x. Both branches leave the value of y
// unchanged. A pre-existing shared loan of y detects the write precisely
// when it occurs, even if the caller discards the result.
use vstd::prelude::*;

verus! {

fn touch<'a>(x: &'a mut u32, y: &mut u32, write: bool) -> &'a mut u32 {
    let v = *y;
    if write { *y = v; }
    x
}

fn reader() -> u32 {
    let mut x = 1u32;
    let mut y = 2u32;
    let old = &y;
    #[cfg(indirect)]
    let f: for<'a, 'b> fn(&'a mut u32, &'b mut u32, bool) -> &'a mut u32 = touch;
    #[cfg(indirect)]
    let _ = f(&mut x, &mut y, cfg!(write));
    #[cfg(not(indirect))]
    let _ = touch(&mut x, &mut y, cfg!(write));
    *old
}

}
fn main() {}
