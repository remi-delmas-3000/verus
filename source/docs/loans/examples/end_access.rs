// Miri only. The "write" path intentionally triggers undefined behavior.
fn competing(t: &mut u8, base: *mut u8, write: bool) -> *mut u8 {
    let saved = *t;
    if write {
        *t = saved;
    }
    // W is created at element zero, after T accessed element one.
    let w = unsafe { &mut *base };
    (&raw mut *w).wrapping_add(1)
}

fn main() {
    let write = std::env::args().nth(1).unwrap() == "write";
    let mut a = [0_u8, 7];
    let base = (&raw mut a).cast::<u8>();
    let result = competing(unsafe { &mut *base.add(1) }, base, write);
    unsafe { *result = 4 };
    assert_eq!(a[1], 4);
}
