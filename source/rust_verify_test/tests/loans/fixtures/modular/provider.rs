use vstd::prelude::*;
verus! {

pub fn identity(x: &u32) -> (r: &u32)
    ensures *r == *x,
{ x }

pub fn constant(_x: &u32) -> (r: &u32)
    ensures *r == 7,
{ &7 }

pub fn project<'a>(x: &'a u32, _y: &u32) -> (r: &'a u32)
    ensures *r == *x,
{ x }

pub fn inspect(m: &mut u32) -> u32 { *m }

pub fn replace(m: &mut u32) -> u32 {
    let old = *m;
    *m = 8;
    old
}

pub fn keep<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 {
    let v = *s;
    m
}

pub fn keep_write<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 {
    let v = *s;
    *m = v;
    m
}

}
