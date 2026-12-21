use vstd::loans;
use vstd::prelude::*;

verus! {

fn caller(flag: bool) {
    let x = 7u32;
    let y = 7u32;
    let a = &x;
    let b = &y;
    let r = provider::identity(a);
    assert(*r == *b);
    assert(loans::same_alloc(r, a) && !loans::same_alloc(r, b));
    assert(loans::below_tags(loans::tag(r), loans::tag(a)));
    assert(flag ==> loans::readable(r));
    assert(if flag { loans::below(r, a) } else { loans::readable(r) });
    assert(match flag { true => loans::readable(r), false => loans::below(r, a) });
    let p = provider::project(a, b);
    assert(loans::below(p, a) && loans::readable(p));
    let g = provider::guarded(a, flag);
    assert(flag ==> loans::below(g, a));
    #[cfg(wrong)]
    assert(loans::below(r, b));
}

}
fn main() {}
