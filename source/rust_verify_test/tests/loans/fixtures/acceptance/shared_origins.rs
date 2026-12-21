use vstd::prelude::*;
use vstd::loans::{returns_argument, returns_argument_or_static, shared_callback};

verus! {

exec static SEVEN: u32 ensures SEVEN == 7 { 7 }

fn forward(x: &u32) -> (r: &u32)
    ensures returns_argument(r, x),
{ x }

fn first(x: &u32) -> (r: &u32)
    ensures returns_argument_or_static(r, x),
{ x }

#[cfg(not(strict))]
fn other(x: &u32) -> (r: &u32)
    ensures returns_argument_or_static(r, x),
{ &SEVEN }

#[cfg(strict)]
fn other(x: &u32) -> (r: &u32)
    ensures returns_argument(r, x),
{ &SEVEN }

fn read(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires shared_callback(f), f.requires((x,)),
{
    let r = f(x);
    *r
}

fn client(c: bool) {
    let x = 7u32;
    let f: fn(&u32) -> &u32 = if c { first } else { other };
    let _v = read(f, &x);
}

}
fn main() {}
