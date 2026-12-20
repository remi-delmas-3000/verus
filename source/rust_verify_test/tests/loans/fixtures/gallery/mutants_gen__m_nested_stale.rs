use vstd::prelude::*;

verus! {

fn expand<'a, T>(r: &'a T) -> (out: &'a T)
    ensures *out == *r,
{ r }

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn add_to(dst: &mut u32, src: &u32)
    requires
        *old(dst) + *src <= u32::MAX,
    ensures
        *final(dst) == *old(dst) + *src,
{
    *dst += *src;
}

fn m_nested_stale(n: u32, m: u32) -> u32
    requires
        n * m <= u32::MAX,
{
    let mut x: u32 = 0;
    let mut y: u32 = 1;
    let s = expand(&x);
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            x == i * m,
            y == 1,
            n * m <= u32::MAX,
        decreases n - i,
    {
        let mut j: u32 = 0;
        while j < m
            invariant
                i < n,
                j <= m,
                x == i * m + j,
                y == 1,
                n * m <= u32::MAX,
            decreases m - j,
        {
            proof {
                assert(i * m + j < n * m) by (nonlinear_arith) requires i < n, j < m;
            }
            add_to(&mut x, &y);
            j += 1;
        }
        proof {
            assert((i + 1) * m == i * m + m) by (nonlinear_arith);
        }
        i += 1;
    }
    let z: u32 = *s;
    x
}

fn main() {}
}
