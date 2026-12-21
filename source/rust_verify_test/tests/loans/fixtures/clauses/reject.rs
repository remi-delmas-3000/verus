use vstd::loans;
use vstd::prelude::*;

macro_rules! either {
    ($a:expr, $b:expr) => {
        verus_proof_expr!(loans::readable($a) || loans::readable($b))
    };
}

verus! {

fn reject() {
    let x = 7u32;
    let y = 7u32;
    let a = &x;
    let b = &y;
    #[cfg(disjunction)]
    assert(loans::readable(a) || loans::readable(b));
    #[cfg(negation)]
    assert(!loans::writable(a));
    #[cfg(antecedent)]
    assert(loans::readable(a) ==> loans::readable(b));
    #[cfg(selector)]
    assert(if loans::below(a, b) { true } else { true });
    #[cfg(equality)]
    assert(loans::tag(a) == loans::tag(b));
    #[cfg(alias)]
    assert(either!(a, b));
    #[cfg(escape)]
    { let ghost saved = loans::readable(a); }
    #[cfg(existential)]
    assert(exists |i: int| i == 0 && loans::readable(a));
    #[cfg(unchecked)]
    assume(loans::readable(a));
}

}
fn main() {}

#[cfg(post)]
verus! {
pub fn invalid_post(x: &u32) -> (r: &u32)
    ensures loans::readable(r) || loans::writable(r),
{ x }
}

#[cfg(helper)]
verus! {
spec fn disguise(x: &u32) -> bool {
    loans::readable(x)
}
}
