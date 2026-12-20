// Plain-Rust mirrors of the programs in tests/loans/fixtures/composed, for Miri with Tree
// Borrows. The loans tests do not compile this file.
//
// Where rustc rejects the Verus program, the mirror creates the conflicting reference from a
// raw pointer with the same parent: `&mut *(&raw mut *m0)` in place of `&mut *m0`, and
// `&*(&raw const x)` in place of `&x`. A raw borrow is not retagged, so the new reference has
// the same parent, the same retag and the same later accesses; only rustc's borrow check
// differs.
//
// Run one function (and its argument, if it takes one) with
//     miri --sysroot "$(cargo +nightly miri setup --print-sysroot)" --edition 2024 \
//         -Zmiri-tree-borrows composed_miri.rs -- <function> [n | true | false]
#![allow(unused, dead_code)]

struct Pair { a: u32, b: u32 }

// parent_access
fn ok_parent_read_before_child_write() -> u32 {
    let mut x: u32 = 0; let m0 = &mut x; let m1 = unsafe { &mut *(&raw mut *m0) };
    let v = *m0; *m1 = v; x
}
fn ub_parent_read_after_child_write() -> u32 {
    let mut x: u32 = 0; let m0 = &mut x; let m1 = unsafe { &mut *(&raw mut *m0) };
    *m1 = 1; let v = *m0; *m1 = v; x
}
fn ok_shared_child_read_then_parent_write() -> u32 {
    let mut x: u32 = 0; let m = &mut x; let s = &*m; let v = *s; *m = 2; x
}
fn ub_parent_write_then_shared_child_read() -> u32 {
    let mut x: u32 = 0; let m = &mut x; let s = unsafe { &*(&raw const *m) }; *m = 2; let v = *s; v
}

// two_phase
trait Ops { fn bump(&mut self, v: u32); fn get(&self) -> u32; }
impl Ops for u32 {
    fn bump(&mut self, v: u32) { *self = self.wrapping_add(v); }
    fn get(&self) -> u32 { *self }
}
fn ok_two_phase() -> u32 { let mut x: u32 = 1; x.bump(x.get()); x }
fn ok_reserved_receiver() -> u32 {
    let mut x: u32 = 1; let m = unsafe { &mut *(&raw mut x) }; m.bump(x.get()); x
}
fn ub_active_receiver() -> u32 {
    let mut x: u32 = 1; let m = unsafe { &mut *(&raw mut x) }; *m = 2; m.bump(x.get()); x
}

// protector_end
fn keep<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 { let v = *s; m }
fn keep_write<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 { let v = *s; *m = v; m }
fn ok_write_after_return() -> u32 {
    let mut x: u32 = 1; let px = &raw mut x;
    let r = keep(unsafe { &mut *px }, unsafe { &*px }); *r = 2; x
}
fn ub_write_during_call() -> u32 {
    let mut x: u32 = 1; let px = &raw mut x;
    let r = keep_write(unsafe { &mut *px }, unsafe { &*px }); *r = 2; x
}

// field_parent
fn ok_sibling_write() -> u32 {
    let mut p = Pair { a: 1, b: 2 }; let mp = &mut p; let ra = &mut mp.a; mp.b = 3; *ra = 4; p.a
}
fn ub_same_field_write() -> u32 {
    let mut p = Pair { a: 1, b: 2 }; let mp = &mut p; let ra = unsafe { &mut *(&raw mut mp.a) };
    mp.a = 3; *ra = 4; p.a
}
fn ub_record_write() -> u32 {
    let mut p = Pair { a: 1, b: 2 }; let mp = &mut p; let ra = unsafe { &mut *(&raw mut mp.a) };
    *mp = Pair { a: 3, b: 3 }; *ra = 4; p.a
}

// loop_reserved
fn ok_reads_then_write(n: u32) -> u32 {
    let mut x: u32 = 0; let m = unsafe { &mut *(&raw mut x) }; let mut v: u32 = 0; let mut i: u32 = 0;
    while i < n { v = x; i += 1; }
    *m = v; x
}
fn ub_write_then_read_in_loop(n: u32) -> u32 {
    let mut x: u32 = 0; let m = unsafe { &mut *(&raw mut x) }; let mut v: u32 = 0; let mut i: u32 = 0;
    while i < n { *m = i; v = x; i += 1; }
    v
}

// branch_correlated
fn ok_write_other(c: bool) -> u32 {
    let mut a: u32 = 1; let b: u32 = 2; let pa = &raw mut a; let r: &u32;
    if c { r = unsafe { &*pa }; } else { r = &b; }
    if !c { a = 5; }
    *r
}
fn ub_write_selected(c: bool) -> u32 {
    let mut a: u32 = 1; let b: u32 = 2; let pa = &raw mut a; let r: &u32;
    if c { r = unsafe { &*pa }; } else { r = &b; }
    if c { a = 5; }
    *r
}

fn ok_write_other_if_expr(c: bool) -> u32 {
    let mut a: u32 = 1; let b: u32 = 2; let pa = &raw mut a;
    let r: &u32 = if c { unsafe { &*pa } } else { &b };
    if !c { a = 5; }
    *r
}
fn ub_write_selected_if_expr(c: bool) -> u32 {
    let mut a: u32 = 1; let b: u32 = 2; let pa = &raw mut a;
    let r: &u32 = if c { unsafe { &*pa } } else { &b };
    if c { a = 5; }
    *r
}

// pointer_field
fn left(p: &Pair) -> &u32 { &p.a }
fn ok_read_then_write() -> u32 {
    let mut p = Pair { a: 1, b: 2 }; let f: for<'a> fn(&'a Pair) -> &'a u32 = left;
    let r = f(&p); let v = *r; p.a = 3; v
}
fn ok_other_field_written() -> u32 {
    let mut p = Pair { a: 1, b: 2 }; let f: for<'a> fn(&'a Pair) -> &'a u32 = left; let pp = &raw mut p;
    let r = f(unsafe { &*pp }); p.b = 3; *r
}
fn ub_same_field_written() -> u32 {
    let mut p = Pair { a: 1, b: 2 }; let f: for<'a> fn(&'a Pair) -> &'a u32 = left; let pp = &raw mut p;
    let r = f(unsafe { &*pp }); p.a = 3; *r
}

// pointer_loop
fn first(x: &u32) -> &u32 { x }
fn ok_reads_then_owner_write() -> u32 {
    let mut a: u32 = 1; let f: for<'a> fn(&'a u32) -> &'a u32 = first; let r = f(&a);
    let mut s: u32 = 0; let mut i: u32 = 0;
    while i < 2 { s = *r; i += 1; }
    a = 3; s
}
fn ub_owner_write_in_loop() -> u32 {
    let mut a: u32 = 1; let f: for<'a> fn(&'a u32) -> &'a u32 = first; let pa = &raw mut a;
    let r = f(unsafe { &*pa }); let mut s: u32 = 0; let mut i: u32 = 0;
    while i < 2 { s = *r; a = i; i += 1; }
    s
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n = || args[2].parse::<u32>().unwrap();
    let c = || args[2] == "true";
    let r = match args[1].as_str() {
        "ok_parent_read_before_child_write" => ok_parent_read_before_child_write(),
        "ub_parent_read_after_child_write" => ub_parent_read_after_child_write(),
        "ok_shared_child_read_then_parent_write" => ok_shared_child_read_then_parent_write(),
        "ub_parent_write_then_shared_child_read" => ub_parent_write_then_shared_child_read(),
        "ok_two_phase" => ok_two_phase(),
        "ok_reserved_receiver" => ok_reserved_receiver(),
        "ub_active_receiver" => ub_active_receiver(),
        "ok_write_after_return" => ok_write_after_return(),
        "ub_write_during_call" => ub_write_during_call(),
        "ok_sibling_write" => ok_sibling_write(),
        "ub_same_field_write" => ub_same_field_write(),
        "ub_record_write" => ub_record_write(),
        "ok_reads_then_write" => ok_reads_then_write(n()),
        "ub_write_then_read_in_loop" => ub_write_then_read_in_loop(n()),
        "ok_write_other" => ok_write_other(c()),
        "ub_write_selected" => ub_write_selected(c()),
        "ok_write_other_if_expr" => ok_write_other_if_expr(c()),
        "ub_write_selected_if_expr" => ub_write_selected_if_expr(c()),
        "ok_read_then_write" => ok_read_then_write(),
        "ok_other_field_written" => ok_other_field_written(),
        "ub_same_field_written" => ub_same_field_written(),
        "ok_reads_then_owner_write" => ok_reads_then_owner_write(),
        "ub_owner_write_in_loop" => ub_owner_write_in_loop(),
        other => panic!("unknown function {other}"),
    };
    println!("returned {r}");
}
