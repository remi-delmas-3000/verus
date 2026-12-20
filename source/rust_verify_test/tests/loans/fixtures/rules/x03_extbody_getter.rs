// A pointer whose target has no proved loan effect reaches the opaque consumer as the
// result of a call, not through a conversion in the checked body: the conversion happens
// inside an external_body getter. Intended: rejected, because the target set of the value
// is not established by a checked construction (closed world; requirements 9 and 19).
// The program is undefined behavior at the retag of the callback result in apply.
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub fn trusted<'a>(x: &'a u32) -> &'a u32 {
    let y = *x;
    let p: *const u32 = &y;
    unsafe { &*p }
}

#[verifier::external_body]
fn get() -> (r: fn(&u32) -> &u32)
    ensures forall|y: &u32| #[trigger] r.requires((y,)),
{ trusted }

fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}

fn uses() {
    let x = 1u32;
    let f = get();
    let _a = apply(f, &x);
}

} // verus!
fn main() {}
