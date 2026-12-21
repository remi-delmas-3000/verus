use vstd::loans;
use vstd::prelude::*;
verus! {
pub fn identity_mut(x: &mut u32) -> (r: &mut u32)
    ensures
        loans::below(r, old(x)),
        loans::readable(r),
        loans::span(r) == loans::span(old(x)),
{ x }
}

#[cfg(strong)]
verus! {
pub fn too_strong(x: &mut u32) -> (r: &mut u32)
    ensures loans::writable(r),
{ x }
}
