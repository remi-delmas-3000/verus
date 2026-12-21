use vstd::loans;
use vstd::prelude::*;

// Clause aliases expand before watch checking. The operands stay visible.
macro_rules! from {
    ($r:expr, $x:expr) => {
        verus_proof_expr!(loans::below_tags(loans::tag($r), loans::tag($x))
            && loans::span($r) == loans::span($x))
    };
}

verus! {

pub fn identity(x: &u32) -> (r: &u32)
    ensures
        *r == *x,
        from!(r, x),
        loans::readable(r),
        loans::same_alloc(r, x),
        loans::extent(r) == loans::extent(x),
{ x }

pub fn guarded(x: &u32, flag: bool) -> (r: &u32)
    ensures
        flag ==> from!(r, x),
        if flag { loans::readable(r) } else { loans::below(r, x) },
{ x }

pub fn project<'a>(x: &'a u32, y: &u32) -> (r: &'a u32)
    ensures
        from!(r, x),
        loans::readable(r),
{ x }

#[cfg(wrong)]
pub fn wrong<'a>(x: &'a u32, y: &u32) -> (r: &'a u32)
    ensures loans::below(r, y),
{ x }

}
