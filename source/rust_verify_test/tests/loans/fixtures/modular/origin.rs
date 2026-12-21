use vstd::prelude::*;
use vstd::loans::returns_argument;
verus! {

pub fn claimed(x: &u32) -> (r: &u32)
    ensures returns_argument(r, x),
{
    #[cfg(wrong)]
    { &7 }
    #[cfg(not(wrong))]
    { x }
}

}
