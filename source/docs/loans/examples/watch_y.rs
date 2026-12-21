use vstd::prelude::*;
use vstd::loans::*;

verus! {
proof fn watch_y(m: Mon, p: Ptr, arg: Loan, write_back: bool)
    requires
        m.ws == W::Open(Perm::Res),
        !m.wprot,
        p.under,
        hits(m, p),
        mut_scalar_entry(m, p, arg, 4, write_back),
    ensures
        mut_scalar_exit(m, p, arg, write_back).ws
            == W::Open(if write_back { Perm::Act } else { Perm::Res }),
{}
}

fn main() {}
