//! One function of the loan-checker gallery per test, checked with `--check-loans`
//! (rustc lifetimes on). The outcomes pin the base checker; a change here is a behavior
//! change to review, which may or may not be a regression.

use crate::harness::*;

#[test]
fn calls_gen_bump_n() {
    case("calls_gen__bump_n")
        .file("calls_gen__bump_n.rs", include_str!("fixtures/gallery/calls_gen__bump_n.rs"))
        .step(run(L, "calls_gen__bump_n.rs").lib().succeeds().counts(4, 0).coverage(&[
            ("bump_n", "local_frame_instrumented"),
            ("incr", "mutable_scalar_callee_instrumented"),
            ("main", "value_callee_preserves_monitor"),
        ]))
        .check();
}

#[test]
fn calls_gen_count() {
    case("calls_gen__count")
        .file("calls_gen__count.rs", include_str!("fixtures/gallery/calls_gen__count.rs"))
        .step(run(L, "calls_gen__count.rs").lib().succeeds().counts(2, 0).coverage(&[
            ("count", "missing_call_contract"),
            ("main", "value_callee_preserves_monitor"),
        ]))
        .check();
}

#[test]
fn calls_gen_count_to() {
    case("calls_gen__count_to")
        .file("calls_gen__count_to.rs", include_str!("fixtures/gallery/calls_gen__count_to.rs"))
        .step(run(L, "calls_gen__count_to.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("count", "missing_call_contract"),
            ("count_to", "missing_call_contract"),
            ("main", "value_callee_preserves_monitor"),
        ]))
        .check();
}

#[test]
fn calls_gen_incr() {
    case("calls_gen__incr")
        .file("calls_gen__incr.rs", include_str!("fixtures/gallery/calls_gen__incr.rs"))
        .step(
            run(L, "calls_gen__incr.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "incr"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn calls_gen_left() {
    case("calls_gen__left")
        .file("calls_gen__left.rs", include_str!("fixtures/gallery/calls_gen__left.rs"))
        .step(
            run(L, "calls_gen__left.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "left"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("left", "mutable_field_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn calls_gen_left_loop() {
    case("calls_gen__left_loop")
        .file("calls_gen__left_loop.rs", include_str!("fixtures/gallery/calls_gen__left_loop.rs"))
        .step(run(L, "calls_gen__left_loop.rs").lib().succeeds().counts(4, 0).coverage(&[
            ("left", "mutable_field_return_instrumented"),
            ("left_loop", "local_frame_instrumented"),
            ("main", "value_callee_preserves_monitor"),
        ]))
        .check();
}

#[test]
fn calls_gen_stale_left() {
    case("calls_gen__stale_left")
        .file("calls_gen__stale_left.rs", include_str!("fixtures/gallery/calls_gen__stale_left.rs"))
        .step(
            run(L, "calls_gen__stale_left.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot borrow `(Verus spec p)` as mutable more than once at a time",
                        "calls_gen__stale_left.rs:27:19",
                        "&mut p",
                    ),
                    (
                        "cannot borrow `p` as mutable more than once at a time",
                        "calls_gen__stale_left.rs:27:19",
                        "&mut p",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("left", "mutable_field_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("stale_left", "local_frame_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn calls_gen_swap() {
    case("calls_gen__swap")
        .file("calls_gen__swap.rs", include_str!("fixtures/gallery/calls_gen__swap.rs"))
        .step(
            run(L, "calls_gen__swap.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "swap"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("swap", "mixed_parameters_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn calls_gen_swap_aliased() {
    case("calls_gen__swap_aliased")
        .file(
            "calls_gen__swap_aliased.rs",
            include_str!("fixtures/gallery/calls_gen__swap_aliased.rs"),
        )
        .step(
            run(L, "calls_gen__swap_aliased.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot borrow `(Verus spec x)` as mutable more than once at a time",
                        "calls_gen__swap_aliased.rs:27:24",
                        "&mut x",
                    ),
                    (
                        "cannot borrow `x` as mutable more than once at a time",
                        "calls_gen__swap_aliased.rs:27:24",
                        "&mut x",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("swap", "mixed_parameters_instrumented"),
                    ("swap_aliased", "local_frame_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn calls_gen_swap_two() {
    case("calls_gen__swap_two")
        .file("calls_gen__swap_two.rs", include_str!("fixtures/gallery/calls_gen__swap_two.rs"))
        .step(run(L, "calls_gen__swap_two.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("swap", "mixed_parameters_instrumented"),
            ("swap_two", "local_frame_instrumented"),
        ]))
        .check();
}

#[test]
fn calls_gen_twice() {
    case("calls_gen__twice")
        .file("calls_gen__twice.rs", include_str!("fixtures/gallery/calls_gen__twice.rs"))
        .step(run(L, "calls_gen__twice.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("incr", "mutable_scalar_callee_instrumented"),
            ("main", "value_callee_preserves_monitor"),
            ("twice", "local_frame_instrumented"),
        ]))
        .check();
}

#[test]
fn calls_gen_use_left() {
    case("calls_gen__use_left")
        .file("calls_gen__use_left.rs", include_str!("fixtures/gallery/calls_gen__use_left.rs"))
        .step(run(L, "calls_gen__use_left.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("left", "mutable_field_return_instrumented"),
            ("main", "value_callee_preserves_monitor"),
            ("use_left", "local_frame_instrumented"),
        ]))
        .check();
}

#[test]
fn extra_gen_borrow_after_loop() {
    case("extra_gen__borrow_after_loop")
        .file(
            "extra_gen__borrow_after_loop.rs",
            include_str!("fixtures/gallery/extra_gen__borrow_after_loop.rs"),
        )
        .step(run(L, "extra_gen__borrow_after_loop.rs").lib().succeeds().counts(4, 0).coverage(&[
            ("borrow_after_loop", "local_frame_instrumented"),
            ("incr", "mutable_scalar_callee_instrumented"),
            ("main", "value_callee_preserves_monitor"),
        ]))
        .check();
}

#[test]
fn extra_gen_disjoint_elems() {
    case("extra_gen__disjoint_elems")
        .file(
            "extra_gen__disjoint_elems.rs",
            include_str!("fixtures/gallery/extra_gen__disjoint_elems.rs"),
        )
        .step(
            run(L, "extra_gen__disjoint_elems.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "disjoint_elems"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec v)[_]` because it is borrowed",
                        "extra_gen__disjoint_elems.rs:15:5",
                        "v[2] = 5",
                    ),
                    (
                        "cannot assign to `v[_]` because it is borrowed",
                        "extra_gen__disjoint_elems.rs:15:5",
                        "v[2] = 5",
                    ),
                ])
                .coverage(&[
                    ("disjoint_elems", "missing_call_contract"),
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn extra_gen_incr() {
    case("extra_gen__incr")
        .file("extra_gen__incr.rs", include_str!("fixtures/gallery/extra_gen__incr.rs"))
        .step(
            run(L, "extra_gen__incr.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "incr"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn extra_gen_scoped() {
    case("extra_gen__scoped")
        .file("extra_gen__scoped.rs", include_str!("fixtures/gallery/extra_gen__scoped.rs"))
        .step(
            run(L, "extra_gen__scoped.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "scoped"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("scoped", "local_frame_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn gallery_gen_count() {
    case("gallery_gen__count")
        .file("gallery_gen__count.rs", include_str!("fixtures/gallery/gallery_gen__count.rs"))
        .step(run(L, "gallery_gen__count.rs").lib().succeeds().counts(2, 0).coverage(&[
            ("count", "missing_call_contract"),
            ("main", "value_callee_preserves_monitor"),
        ]))
        .check();
}

#[test]
fn gallery_gen_push_len() {
    case("gallery_gen__push_len")
        .file("gallery_gen__push_len.rs", include_str!("fixtures/gallery/gallery_gen__push_len.rs"))
        .step(
            run(L, "gallery_gen__push_len.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "push_len"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("push_len", "parameter_needs_lowering"),
                ]),
        )
        .check();
}

#[test]
fn gallery_gen_rec_stale() {
    case("gallery_gen__rec_stale")
        .file(
            "gallery_gen__rec_stale.rs",
            include_str!("fixtures/gallery/gallery_gen__rec_stale.rs"),
        )
        .step(
            run(L, "gallery_gen__rec_stale.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec x)` because it is borrowed",
                        "gallery_gen__rec_stale.rs:26:5",
                        "x = 5",
                    ),
                    (
                        "cannot assign to `x` because it is borrowed",
                        "gallery_gen__rec_stale.rs:26:5",
                        "x = 5",
                    ),
                ])
                .coverage(&[
                    ("count", "missing_call_contract"),
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("rec_stale", "missing_call_contract"),
                ]),
        )
        .check();
}

#[test]
fn gallery_gen_tiny() {
    case("gallery_gen__tiny")
        .file("gallery_gen__tiny.rs", include_str!("fixtures/gallery/gallery_gen__tiny.rs"))
        .step(
            run(L, "gallery_gen__tiny.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "tiny"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("tiny", "local_frame_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn gallery_gen_use_push_len() {
    case("gallery_gen__use_push_len")
        .file(
            "gallery_gen__use_push_len.rs",
            include_str!("fixtures/gallery/gallery_gen__use_push_len.rs"),
        )
        .step(run(L, "gallery_gen__use_push_len.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("push_len", "parameter_needs_lowering"),
            ("use_push_len", "no_local_owner_selected"),
        ]))
        .check();
}

#[test]
fn hole_gen_hole_b() {
    case("hole_gen__hole_b")
        .file("hole_gen__hole_b.rs", include_str!("fixtures/gallery/hole_gen__hole_b.rs"))
        .step(
            run(L, "hole_gen__hole_b.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "hole_b"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot borrow `(Verus spec x)` as mutable more than once at a time",
                        "hole_gen__hole_b.rs:15:13",
                        "&mut x",
                    ),
                    (
                        "cannot borrow `x` as mutable more than once at a time",
                        "hole_gen__hole_b.rs:15:13",
                        "&mut x",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("hole_b", "missing_call_contract"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn hole_gen_hole_c() {
    case("hole_gen__hole_c")
        .file("hole_gen__hole_c.rs", include_str!("fixtures/gallery/hole_gen__hole_c.rs"))
        .step(
            run(L, "hole_gen__hole_c.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "hole_c"])
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot use `x` because it was mutably borrowed",
                    "hole_gen__hole_c.rs:15:18",
                    "x",
                )])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("hole_c", "missing_call_contract"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn infer_gen_clear_anc() {
    case("infer_gen__clear_anc")
        .file("infer_gen__clear_anc.rs", include_str!("fixtures/gallery/infer_gen__clear_anc.rs"))
        .step(run(L, "infer_gen__clear_anc.rs").lib().args(&["--verify-root", "--verify-function", "clear_anc"])
        .fails()
        .no_counts()
        .errors(&[
            ("loan span observation requires a named reference with a known tag in a checked assertion, loop invariant or ge", "infer_gen__clear_anc.rs:10:13", "loans::span(s)"),
        ])
        .coverage(&[]))
        .check();
}

#[test]
fn infer_gen_pick_loop() {
    case("infer_gen__pick_loop")
        .file("infer_gen__pick_loop.rs", include_str!("fixtures/gallery/infer_gen__pick_loop.rs"))
        .step(
            run(L, "infer_gen__pick_loop.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "pick_loop"])
                .succeeds()
                .counts(2, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("pick_loop", "local_frame_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn infer_gen_shared_then_write() {
    case("infer_gen__shared_then_write")
        .file(
            "infer_gen__shared_then_write.rs",
            include_str!("fixtures/gallery/infer_gen__shared_then_write.rs"),
        )
        .step(
            run(L, "infer_gen__shared_then_write.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "shared_then_write"])
                .succeeds()
                .counts(2, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("shared_then_write", "local_frame_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn infer_gen_walk_none() {
    case("infer_gen__walk_none")
        .file("infer_gen__walk_none.rs", include_str!("fixtures/gallery/infer_gen__walk_none.rs"))
        .step(
            run(L, "infer_gen__walk_none.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "walk_none"])
                .fails()
                .counts(0, 0)
                .errors(&[("mismatched types", "infer_gen__walk_none.rs:11:43", "v")])
                .coverage(&[]),
        )
        .check();
}

#[test]
fn infer_gen_walk_read() {
    case("infer_gen__walk_read")
        .file("infer_gen__walk_read.rs", include_str!("fixtures/gallery/infer_gen__walk_read.rs"))
        .step(
            run(L, "infer_gen__walk_read.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "walk_read"])
                .fails()
                .counts(0, 0)
                .errors(&[("mismatched types", "infer_gen__walk_read.rs:11:43", "v")])
                .coverage(&[]),
        )
        .check();
}

#[test]
fn more_gen_add_other() {
    case("more_gen__add_other")
        .file("more_gen__add_other.rs", include_str!("fixtures/gallery/more_gen__add_other.rs"))
        .step(run(L, "more_gen__add_other.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("add_other", "local_frame_instrumented"),
            ("add_to", "mixed_parameters_instrumented"),
            ("main", "value_callee_preserves_monitor"),
        ]))
        .check();
}

#[test]
fn more_gen_add_self() {
    case("more_gen__add_self")
        .file("more_gen__add_self.rs", include_str!("fixtures/gallery/more_gen__add_self.rs"))
        .step(
            run(L, "more_gen__add_self.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot borrow `x` as mutable because it is also borrowed as immutable",
                    "more_gen__add_self.rs:26:12",
                    "&mut x",
                )])
                .coverage(&[
                    ("add_self", "local_frame_instrumented"),
                    ("add_to", "mixed_parameters_instrumented"),
                    ("expand", "generic_argument_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn more_gen_add_to() {
    case("more_gen__add_to")
        .file("more_gen__add_to.rs", include_str!("fixtures/gallery/more_gen__add_to.rs"))
        .step(
            run(L, "more_gen__add_to.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "add_to"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("add_to", "mixed_parameters_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn more_gen_fill() {
    case("more_gen__fill")
        .file("more_gen__fill.rs", include_str!("fixtures/gallery/more_gen__fill.rs"))
        .step(
            run(L, "more_gen__fill.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "fill"])
                .succeeds()
                .counts(2, 0)
                .coverage(&[
                    ("fill", "mutable_scalar_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn more_gen_inc_a() {
    case("more_gen__inc_a")
        .file("more_gen__inc_a.rs", include_str!("fixtures/gallery/more_gen__inc_a.rs"))
        .step(
            run(L, "more_gen__inc_a.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "inc_a"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("inc_a", "mutable_record_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn more_gen_inc_b() {
    case("more_gen__inc_b")
        .file("more_gen__inc_b.rs", include_str!("fixtures/gallery/more_gen__inc_b.rs"))
        .step(
            run(L, "more_gen__inc_b.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "inc_b"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("inc_b", "mutable_record_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn more_gen_inc_both() {
    case("more_gen__inc_both")
        .file("more_gen__inc_both.rs", include_str!("fixtures/gallery/more_gen__inc_both.rs"))
        .step(run(L, "more_gen__inc_both.rs").lib().succeeds().counts(4, 0).coverage(&[
            ("inc_a", "mutable_record_callee_instrumented"),
            ("inc_b", "mutable_record_callee_instrumented"),
            ("inc_both", "parameter_needs_lowering"),
            ("main", "value_callee_preserves_monitor"),
        ]))
        .check();
}

#[test]
fn more_gen_left() {
    case("more_gen__left")
        .file("more_gen__left.rs", include_str!("fixtures/gallery/more_gen__left.rs"))
        .step(
            run(L, "more_gen__left.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "left"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("left", "mutable_field_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn more_gen_max_ref() {
    case("more_gen__max_ref")
        .file("more_gen__max_ref.rs", include_str!("fixtures/gallery/more_gen__max_ref.rs"))
        .step(
            run(L, "more_gen__max_ref.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "max_ref"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("max_ref", "returned_reference_needs_lowering"),
                ]),
        )
        .check();
}

#[test]
fn more_gen_nested_bump() {
    case("more_gen__nested_bump")
        .file("more_gen__nested_bump.rs", include_str!("fixtures/gallery/more_gen__nested_bump.rs"))
        .step(run(L, "more_gen__nested_bump.rs").lib()
        .fails()
        .counts(6, 1)
        .errors(&[
            ("while loop: resource limit (rlimit) exceeded; consider rerunning with `--profile` for more details", "more_gen__nested_bump.rs:37:9", "while j < m"),
        ])
        .coverage(&[
            ("add_to", "mixed_parameters_instrumented"),
            ("main", "value_callee_preserves_monitor"),
            ("nested_bump", "local_frame_instrumented"),
        ]))
        .check();
}

#[test]
fn more_gen_outer() {
    case("more_gen__outer")
        .file("more_gen__outer.rs", include_str!("fixtures/gallery/more_gen__outer.rs"))
        .step(run(L, "more_gen__outer.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("left", "mutable_field_return_instrumented"),
            ("main", "value_callee_preserves_monitor"),
            ("outer", "returned_reference_needs_lowering"),
        ]))
        .check();
}

#[test]
fn more_gen_pick() {
    case("more_gen__pick")
        .file("more_gen__pick.rs", include_str!("fixtures/gallery/more_gen__pick.rs"))
        .step(run(L, "more_gen__pick.rs").lib().args(&["--verify-root", "--verify-function", "pick"])
        .fails()
        .counts(0, 1)
        .errors(&[
            ("function body check: resource limit (rlimit) exceeded; consider rerunning with `--profile` for more details", "more_gen__pick.rs:10:1", "fn pick<'a>(c: bool, a: &'a mut u32, b: &'a mut u32) -> (r: "),
        ])
        .coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("pick", "parameter_return_instrumented"),
        ]))
        .check();
}

#[test]
fn more_gen_sum() {
    case("more_gen__sum")
        .file("more_gen__sum.rs", include_str!("fixtures/gallery/more_gen__sum.rs"))
        .step(
            run(L, "more_gen__sum.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "sum"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("sum", "shared_parameters_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn more_gen_sum_same() {
    case("more_gen__sum_same")
        .file("more_gen__sum_same.rs", include_str!("fixtures/gallery/more_gen__sum_same.rs"))
        .step(run(L, "more_gen__sum_same.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("sum", "shared_parameters_instrumented"),
            ("sum_same", "local_frame_instrumented"),
        ]))
        .check();
}

#[test]
fn more_gen_use_fill() {
    case("more_gen__use_fill")
        .file("more_gen__use_fill.rs", include_str!("fixtures/gallery/more_gen__use_fill.rs"))
        .step(run(L, "more_gen__use_fill.rs").lib().succeeds().counts(4, 0).coverage(&[
            ("fill", "mutable_scalar_callee_instrumented"),
            ("main", "value_callee_preserves_monitor"),
            ("use_fill", "local_frame_instrumented"),
        ]))
        .check();
}

#[test]
fn more_gen_use_inc_both() {
    case("more_gen__use_inc_both")
        .file(
            "more_gen__use_inc_both.rs",
            include_str!("fixtures/gallery/more_gen__use_inc_both.rs"),
        )
        .step(run(L, "more_gen__use_inc_both.rs").lib().succeeds().counts(5, 0).coverage(&[
            ("inc_a", "mutable_record_callee_instrumented"),
            ("inc_b", "mutable_record_callee_instrumented"),
            ("inc_both", "parameter_needs_lowering"),
            ("main", "value_callee_preserves_monitor"),
            ("use_inc_both", "missing_call_contract"),
        ]))
        .check();
}

#[test]
fn more_gen_use_max() {
    case("more_gen__use_max")
        .file("more_gen__use_max.rs", include_str!("fixtures/gallery/more_gen__use_max.rs"))
        .step(run(L, "more_gen__use_max.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("max_ref", "returned_reference_needs_lowering"),
            ("use_max", "missing_call_contract"),
        ]))
        .check();
}

#[test]
fn more_gen_use_outer() {
    case("more_gen__use_outer")
        .file("more_gen__use_outer.rs", include_str!("fixtures/gallery/more_gen__use_outer.rs"))
        .step(run(L, "more_gen__use_outer.rs").lib().succeeds().counts(4, 0).coverage(&[
            ("left", "mutable_field_return_instrumented"),
            ("main", "value_callee_preserves_monitor"),
            ("outer", "returned_reference_needs_lowering"),
            ("use_outer", "missing_call_contract"),
        ]))
        .check();
}

#[test]
fn more_gen_use_pick() {
    case("more_gen__use_pick")
        .file("more_gen__use_pick.rs", include_str!("fixtures/gallery/more_gen__use_pick.rs"))
        .step(run(L, "more_gen__use_pick.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("pick", "parameter_return_instrumented"),
            ("use_pick", "local_frame_instrumented"),
        ]))
        .check();
}

#[test]
fn mutants_gen_add_to() {
    case("mutants_gen__add_to")
        .file("mutants_gen__add_to.rs", include_str!("fixtures/gallery/mutants_gen__add_to.rs"))
        .step(
            run(L, "mutants_gen__add_to.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "add_to"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("add_to", "mixed_parameters_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_copy_from() {
    case("mutants_gen__copy_from")
        .file(
            "mutants_gen__copy_from.rs",
            include_str!("fixtures/gallery/mutants_gen__copy_from.rs"),
        )
        .step(
            run(L, "mutants_gen__copy_from.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "copy_from"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("copy_from", "mixed_parameters_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_fill() {
    case("mutants_gen__fill")
        .file("mutants_gen__fill.rs", include_str!("fixtures/gallery/mutants_gen__fill.rs"))
        .step(
            run(L, "mutants_gen__fill.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "fill"])
                .succeeds()
                .counts(2, 0)
                .coverage(&[
                    ("fill", "mutable_scalar_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_incr() {
    case("mutants_gen__incr")
        .file("mutants_gen__incr.rs", include_str!("fixtures/gallery/mutants_gen__incr.rs"))
        .step(
            run(L, "mutants_gen__incr.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "incr"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_left() {
    case("mutants_gen__left")
        .file("mutants_gen__left.rs", include_str!("fixtures/gallery/mutants_gen__left.rs"))
        .step(
            run(L, "mutants_gen__left.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "left"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("left", "mutable_field_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_array_stale() {
    case("mutants_gen__m_array_stale")
        .file(
            "mutants_gen__m_array_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__m_array_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__m_array_stale.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot borrow `(Verus spec v)` as mutable more than once at a time",
                        "mutants_gen__m_array_stale.rs:33:10",
                        "&mut v",
                    ),
                    (
                        "cannot borrow `v` as mutable more than once at a time",
                        "mutants_gen__m_array_stale.rs:33:10",
                        "&mut v",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("fill", "mutable_scalar_callee_instrumented"),
                    ("m_array_stale", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_bump_stale() {
    case("mutants_gen__m_bump_stale")
        .file(
            "mutants_gen__m_bump_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__m_bump_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__m_bump_stale.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "m_bump_stale"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `*(Verus spec x)` because it is borrowed",
                        "mutants_gen__m_bump_stale.rs:22:9",
                        "*x = 1",
                    ),
                    (
                        "cannot assign to `*x` because it is borrowed",
                        "mutants_gen__m_bump_stale.rs:22:9",
                        "*x = 1",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("m_bump_stale", "missing_call_contract"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_call_reborrow() {
    case("mutants_gen__m_call_reborrow")
        .file(
            "mutants_gen__m_call_reborrow.rs",
            include_str!("fixtures/gallery/mutants_gen__m_call_reborrow.rs"),
        )
        .step(
            run(L, "mutants_gen__m_call_reborrow.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot borrow `(Verus spec x)` as mutable more than once at a time",
                        "mutants_gen__m_call_reborrow.rs:37:10",
                        "&mut x",
                    ),
                    (
                        "cannot borrow `x` as mutable more than once at a time",
                        "mutants_gen__m_call_reborrow.rs:37:10",
                        "&mut x",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("m_call_reborrow", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("swap", "mixed_parameters_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_dangling() {
    case("mutants_gen__m_dangling")
        .file(
            "mutants_gen__m_dangling.rs",
            include_str!("fixtures/gallery/mutants_gen__m_dangling.rs"),
        )
        .step(
            run(L, "mutants_gen__m_dangling.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "m_dangling"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "`(Verus spec x)` does not live long enough",
                        "mutants_gen__m_dangling.rs:19:24",
                        "&mut x",
                    ),
                    ("`x` does not live long enough", "mutants_gen__m_dangling.rs:19:24", "&mut x"),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("m_dangling", "missing_call_contract"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_field_stale() {
    case("mutants_gen__m_field_stale")
        .file(
            "mutants_gen__m_field_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__m_field_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__m_field_stale.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec p).a` because it is borrowed",
                        "mutants_gen__m_field_stale.rs:26:5",
                        "p.a = 3",
                    ),
                    (
                        "cannot assign to `p.a` because it is borrowed",
                        "mutants_gen__m_field_stale.rs:26:5",
                        "p.a = 3",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("left", "mutable_field_return_instrumented"),
                    ("m_field_stale", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_fill_stale() {
    case("mutants_gen__m_fill_stale")
        .file(
            "mutants_gen__m_fill_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__m_fill_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__m_fill_stale.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "m_fill_stale"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec v)[_]` because it is borrowed",
                        "mutants_gen__m_fill_stale.rs:22:9",
                        "v[i] = 0",
                    ),
                    (
                        "cannot assign to `v[_]` because it is borrowed",
                        "mutants_gen__m_fill_stale.rs:22:9",
                        "v[i] = 0",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("m_fill_stale", "missing_call_contract"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_loop_stale() {
    case("mutants_gen__m_loop_stale")
        .file(
            "mutants_gen__m_loop_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__m_loop_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__m_loop_stale.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "m_loop_stale"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec x)` because it is borrowed",
                        "mutants_gen__m_loop_stale.rs:24:9",
                        "x = 5",
                    ),
                    (
                        "cannot assign to `x` because it is borrowed",
                        "mutants_gen__m_loop_stale.rs:24:9",
                        "x = 5",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("m_loop_stale", "missing_call_contract"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_nested_stale() {
    case("mutants_gen__m_nested_stale")
        .file(
            "mutants_gen__m_nested_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__m_nested_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__m_nested_stale.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot borrow `x` as mutable because it is also borrowed as immutable",
                    "mutants_gen__m_nested_stale.rs:52:20",
                    "&mut x",
                )])
                .coverage(&[
                    ("add_to", "mixed_parameters_instrumented"),
                    ("expand", "generic_argument_return_instrumented"),
                    ("m_nested_stale", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_other_field() {
    case("mutants_gen__m_other_field")
        .file(
            "mutants_gen__m_other_field.rs",
            include_str!("fixtures/gallery/mutants_gen__m_other_field.rs"),
        )
        .step(
            run(L, "mutants_gen__m_other_field.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec p).b` because it is borrowed",
                        "mutants_gen__m_other_field.rs:26:5",
                        "p.b = 3",
                    ),
                    (
                        "cannot assign to `p.b` because it is borrowed",
                        "mutants_gen__m_other_field.rs:26:5",
                        "p.b = 3",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("left", "mutable_field_return_instrumented"),
                    ("m_other_field", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_owner_read() {
    case("mutants_gen__m_owner_read")
        .file(
            "mutants_gen__m_owner_read.rs",
            include_str!("fixtures/gallery/mutants_gen__m_owner_read.rs"),
        )
        .step(
            run(L, "mutants_gen__m_owner_read.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot use `x` because it was mutably borrowed",
                    "mutants_gen__m_owner_read.rs:27:18",
                    "x",
                )])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("m_owner_read", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_owner_read_first() {
    case("mutants_gen__m_owner_read_first")
        .file(
            "mutants_gen__m_owner_read_first.rs",
            include_str!("fixtures/gallery/mutants_gen__m_owner_read_first.rs"),
        )
        .step(
            run(L, "mutants_gen__m_owner_read_first.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot use `x` because it was mutably borrowed",
                    "mutants_gen__m_owner_read_first.rs:26:18",
                    "x",
                )])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("m_owner_read_first", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_owner_write() {
    case("mutants_gen__m_owner_write")
        .file(
            "mutants_gen__m_owner_write.rs",
            include_str!("fixtures/gallery/mutants_gen__m_owner_write.rs"),
        )
        .step(
            run(L, "mutants_gen__m_owner_write.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec x)` because it is borrowed",
                        "mutants_gen__m_owner_write.rs:27:5",
                        "x = 5",
                    ),
                    (
                        "cannot assign to `x` because it is borrowed",
                        "mutants_gen__m_owner_write.rs:27:5",
                        "x = 5",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("m_owner_write", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_pick_loop_stale() {
    case("mutants_gen__m_pick_loop_stale")
        .file(
            "mutants_gen__m_pick_loop_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__m_pick_loop_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__m_pick_loop_stale.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "m_pick_loop_stale"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot use `b` because it was mutably borrowed",
                        "mutants_gen__m_pick_loop_stale.rs:35:18",
                        "b",
                    ),
                    (
                        "cannot use `a` because it was mutably borrowed",
                        "mutants_gen__m_pick_loop_stale.rs:36:18",
                        "a",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("m_pick_loop_stale", "missing_call_contract"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_same_place_twice() {
    case("mutants_gen__m_same_place_twice")
        .file(
            "mutants_gen__m_same_place_twice.rs",
            include_str!("fixtures/gallery/mutants_gen__m_same_place_twice.rs"),
        )
        .step(
            run(L, "mutants_gen__m_same_place_twice.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot borrow `x` as immutable because it is also borrowed as mutable",
                    "mutants_gen__m_same_place_twice.rs:23:35",
                    "&x",
                )])
                .coverage(&[
                    ("copy_from", "mixed_parameters_instrumented"),
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("m_same_place_twice", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_shared_stale() {
    case("mutants_gen__m_shared_stale")
        .file(
            "mutants_gen__m_shared_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__m_shared_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__m_shared_stale.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "m_shared_stale"])
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `x` because it is borrowed",
                    "mutants_gen__m_shared_stale.rs:27:5",
                    "x = 2",
                )])
                .coverage(&[
                    ("expand", "generic_argument_return_instrumented"),
                    ("m_shared_stale", "missing_call_contract"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_m_swap_same_field() {
    case("mutants_gen__m_swap_same_field")
        .file(
            "mutants_gen__m_swap_same_field.rs",
            include_str!("fixtures/gallery/mutants_gen__m_swap_same_field.rs"),
        )
        .step(
            run(L, "mutants_gen__m_swap_same_field.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot borrow `(Verus spec p)` as mutable more than once at a time",
                        "mutants_gen__m_swap_same_field.rs:36:19",
                        "&mut p",
                    ),
                    (
                        "cannot borrow `p` as mutable more than once at a time",
                        "mutants_gen__m_swap_same_field.rs:36:19",
                        "&mut p",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("left", "mutable_field_return_instrumented"),
                    ("m_swap_same_field", "local_frame_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("swap", "mixed_parameters_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_swap() {
    case("mutants_gen__swap")
        .file("mutants_gen__swap.rs", include_str!("fixtures/gallery/mutants_gen__swap.rs"))
        .step(
            run(L, "mutants_gen__swap.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "swap"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("swap", "mixed_parameters_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_use_m_bump_stale() {
    case("mutants_gen__use_m_bump_stale")
        .file(
            "mutants_gen__use_m_bump_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__use_m_bump_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__use_m_bump_stale.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `*(Verus spec x)` because it is borrowed",
                        "mutants_gen__use_m_bump_stale.rs:22:9",
                        "*x = 1",
                    ),
                    (
                        "cannot assign to `*x` because it is borrowed",
                        "mutants_gen__use_m_bump_stale.rs:22:9",
                        "*x = 1",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("m_bump_stale", "mutable_frame_body_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("use_m_bump_stale", "missing_call_contract"),
                ]),
        )
        .check();
}

#[test]
fn mutants_gen_use_m_fill_stale() {
    case("mutants_gen__use_m_fill_stale")
        .file(
            "mutants_gen__use_m_fill_stale.rs",
            include_str!("fixtures/gallery/mutants_gen__use_m_fill_stale.rs"),
        )
        .step(
            run(L, "mutants_gen__use_m_fill_stale.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec v)[_]` because it is borrowed",
                        "mutants_gen__use_m_fill_stale.rs:22:9",
                        "v[i] = 0",
                    ),
                    (
                        "cannot assign to `v[_]` because it is borrowed",
                        "mutants_gen__use_m_fill_stale.rs:22:9",
                        "v[i] = 0",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("m_fill_stale", "mutable_frame_body_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("use_m_fill_stale", "missing_call_contract"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_bump() {
    case("shapes_gen__bump")
        .file("shapes_gen__bump.rs", include_str!("fixtures/gallery/shapes_gen__bump.rs"))
        .step(
            run(L, "shapes_gen__bump.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "bump"])
                .fails()
                .counts(1, 1)
                .errors(&[(
                    "possible arithmetic underflow/overflow",
                    "shapes_gen__bump.rs:30:9",
                    "*r += 1",
                )])
                .coverage(&[
                    ("bump", "unsupported_body"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_clear() {
    case("shapes_gen__clear")
        .file("shapes_gen__clear.rs", include_str!("fixtures/gallery/shapes_gen__clear.rs"))
        .step(run(L, "shapes_gen__clear.rs").lib().args(&["--verify-root", "--verify-function", "clear"])
        .fails()
        .no_counts()
        .errors(&[
            ("loan span observation requires a named reference with a known tag in a checked assertion, loop invariant or ge", "shapes_gen__clear.rs:20:13", "loans::span(s)"),
        ])
        .coverage(&[]))
        .check();
}

#[test]
fn shapes_gen_find() {
    case("shapes_gen__find")
        .file("shapes_gen__find.rs", include_str!("fixtures/gallery/shapes_gen__find.rs"))
        .step(
            run(L, "shapes_gen__find.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "find"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("find", "parameter_needs_lowering"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_incr() {
    case("shapes_gen__incr")
        .file("shapes_gen__incr.rs", include_str!("fixtures/gallery/shapes_gen__incr.rs"))
        .step(
            run(L, "shapes_gen__incr.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "incr"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_incr_all() {
    case("shapes_gen__incr_all")
        .file("shapes_gen__incr_all.rs", include_str!("fixtures/gallery/shapes_gen__incr_all.rs"))
        .step(
            run(L, "shapes_gen__incr_all.rs")
                .lib()
                .fails()
                .counts(3, 1)
                .errors(&[(
                    "assertion failed",
                    "shapes_gen__incr_all.rs:39:16",
                    "v[i as int] == v0[i as int] && v0[i as int] < 100",
                )])
                .coverage(&[
                    ("incr", "mutable_scalar_callee_instrumented"),
                    ("incr_all", "unsupported_body"),
                    ("main", "value_callee_preserves_monitor"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_push_len() {
    case("shapes_gen__push_len")
        .file("shapes_gen__push_len.rs", include_str!("fixtures/gallery/shapes_gen__push_len.rs"))
        .step(
            run(L, "shapes_gen__push_len.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "push_len"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("push_len", "parameter_needs_lowering"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_stale_counter() {
    case("shapes_gen__stale_counter")
        .file(
            "shapes_gen__stale_counter.rs",
            include_str!("fixtures/gallery/shapes_gen__stale_counter.rs"),
        )
        .step(
            run(L, "shapes_gen__stale_counter.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `(Verus spec x)` because it is borrowed",
                        "shapes_gen__stale_counter.rs:35:5",
                        "x = 9",
                    ),
                    (
                        "cannot assign to `x` because it is borrowed",
                        "shapes_gen__stale_counter.rs:35:5",
                        "x = 9",
                    ),
                ])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("stale_counter", "local_frame_instrumented"),
                    ("tick", "stored_record_callee_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_stale_find() {
    case("shapes_gen__stale_find")
        .file(
            "shapes_gen__stale_find.rs",
            include_str!("fixtures/gallery/shapes_gen__stale_find.rs"),
        )
        .step(
            run(L, "shapes_gen__stale_find.rs")
                .lib()
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot use `p.a` because it was mutably borrowed",
                    "shapes_gen__stale_find.rs:36:26",
                    "p.a",
                )])
                .coverage(&[
                    ("expand_mut", "generic_argument_return_instrumented"),
                    ("find", "parameter_needs_lowering"),
                    ("main", "value_callee_preserves_monitor"),
                    ("stale_find", "unsupported_body"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_tick() {
    case("shapes_gen__tick")
        .file("shapes_gen__tick.rs", include_str!("fixtures/gallery/shapes_gen__tick.rs"))
        .step(
            run(L, "shapes_gen__tick.rs")
                .lib()
                .args(&["--verify-root", "--verify-function", "tick"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("tick", "stored_record_callee_instrumented"),
                ]),
        )
        .check();
}

#[test]
fn shapes_gen_use_clear() {
    case("shapes_gen__use_clear")
        .file("shapes_gen__use_clear.rs", include_str!("fixtures/gallery/shapes_gen__use_clear.rs"))
        .step(run(L, "shapes_gen__use_clear.rs").lib()
        .fails()
        .no_counts()
        .errors(&[
            ("loan span observation requires a named reference with a known tag in a checked assertion, loop invariant or ge", "shapes_gen__use_clear.rs:20:13", "loans::span(s)"),
        ])
        .coverage(&[]))
        .check();
}

#[test]
fn shapes_gen_use_counter() {
    case("shapes_gen__use_counter")
        .file("shapes_gen__use_counter.rs", include_str!("fixtures/gallery/shapes_gen__use_counter.rs"))
        .step(run(L, "shapes_gen__use_counter.rs").lib()
        .fails()
        .counts(2, 1)
        .errors(&[
            ("function body check: resource limit (rlimit) exceeded; consider rerunning with `--profile` for more details", "shapes_gen__use_counter.rs:27:1", "fn use_counter() -> (v: u32"),
        ])
        .coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("tick", "stored_record_callee_instrumented"),
            ("use_counter", "local_frame_instrumented"),
        ]))
        .check();
}

#[test]
fn shapes_gen_use_find() {
    case("shapes_gen__use_find")
        .file("shapes_gen__use_find.rs", include_str!("fixtures/gallery/shapes_gen__use_find.rs"))
        .step(run(L, "shapes_gen__use_find.rs").lib().succeeds().counts(3, 0).coverage(&[
            ("find", "parameter_needs_lowering"),
            ("main", "value_callee_preserves_monitor"),
            ("use_find", "unsupported_body"),
        ]))
        .check();
}
