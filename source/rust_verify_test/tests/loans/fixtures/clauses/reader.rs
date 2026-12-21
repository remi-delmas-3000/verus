use vstd::loans;
use vstd::prelude::*;

verus! {
pub fn read(p: &u32) -> (v: u32)
    requires loans::readable(p),
    ensures v == *p,
{ *p }

#[cfg(bad)]
pub fn bad(p: &u32) -> u32
    requires loans::writable(p),
{ *p }
}

verus! {
#[cfg(mixed)]
pub fn checked(n: u32, p: &u32) -> (v: u32)
    requires n > 0 && loans::readable(p),
    ensures v == *p,
{ *p }
}
