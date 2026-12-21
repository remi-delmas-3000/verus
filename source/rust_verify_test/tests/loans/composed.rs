//! Composed scenarios: each fixture pairs safe and undefined-behavior variants that differ in
//! one statement and exercise one Tree Borrows interaction (see fixtures/composed/). Miri
//! with Tree Borrows gives the verdict of every function (fixtures/composed/miri/).

use crate::harness::*;

/// A child reborrow of a mutable reference, then a read or write through its parent.
/// Mode B agrees with Miri on all four functions: the parent read before the child's first
/// write verifies (Reserved), and the two undefined behaviors are rejected at the access Miri flags.
#[test]
fn parent_access() {
    case("composed_parent_access")
        .file("parent_access.rs", include_str!("fixtures/composed/parent_access.rs"))
        .step(
            run(A, "parent_access.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot use `*m0` because it was mutably borrowed",
                        "parent_access.rs:26:13",
                        "*m0",
                    ),
                    (
                        "cannot use `*m0` because it was mutably borrowed",
                        "parent_access.rs:37:13",
                        "*m0",
                    ),
                    (
                        "cannot assign to `*m` because it is borrowed",
                        "parent_access.rs:56:5",
                        "*m = 2",
                    ),
                ])
                .coverage(&[]),
        )
        .step(run(L, "parent_access.rs").succeeds().counts(2, 0).coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("ok_shared_child_read_then_parent_write", "local_frame_instrumented"),
        ]))
        .step(
            run(B, "parent_access.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(3, 2)
                .errors(&[
                    ("loan check: write must be permitted", "parent_access.rs:38:5", "*m1"),
                    ("loan check: read must be permitted", "parent_access.rs:57:13", "*s"),
                ])
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_parent_read_before_child_write", "local_frame_instrumented"),
                    ("ok_shared_child_read_then_parent_write", "local_frame_instrumented"),
                    ("ub_parent_read_after_child_write", "local_frame_instrumented"),
                    ("ub_parent_write_then_shared_child_read", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// A method call whose receiver borrows `x` mutably and whose argument reads `x`.
/// Mode B agrees with Miri on all three functions; the undefined behavior of `ub_active_receiver`
/// is reported at the call, where the caller must establish the protected receiver.
#[test]
fn two_phase() {
    case("composed_two_phase")
        .file("two_phase.rs", include_str!("fixtures/composed/two_phase.rs"))
        .step(
            run(A, "two_phase.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot borrow `x` as immutable because it is also borrowed as mutable",
                        "two_phase.rs:46:12",
                        "x",
                    ),
                    (
                        "cannot borrow `x` as immutable because it is also borrowed as mutable",
                        "two_phase.rs:55:12",
                        "x",
                    ),
                ])
                .coverage(&[]),
        )
        .step(run(L, "two_phase.rs").succeeds().counts(4, 0).coverage(&[
            ("impl&%0::bump", "mutable_scalar_callee_instrumented"),
            ("impl&%0::get", "shared_scalar_callee_instrumented"),
            ("main", "value_callee_preserves_monitor"),
            ("ok_two_phase", "local_frame_instrumented"),
        ]))
        .step(
            run(B, "two_phase.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(5, 1)
                .errors(&[(
                    "loan check: the call must establish the protected mutable argument",
                    "two_phase.rs:55:5",
                    "m.bump(x.get())",
                )])
                .coverage(&[
                    ("impl&%0::bump", "mutable_scalar_callee_instrumented"),
                    ("impl&%0::get", "shared_scalar_callee_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_reserved_receiver", "local_frame_instrumented"),
                    ("ok_two_phase", "local_frame_instrumented"),
                    ("ub_active_receiver", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// Sibling writes preserve the loan. Both same-field and whole-record writes invalidate it.
#[test]
fn field_parent() {
    let covered = &[
        ("main", "value_callee_preserves_monitor"),
        ("ok_sibling_write", "local_frame_instrumented"),
        ("ub_record_write", "local_frame_instrumented"),
        ("ub_same_field_write", "local_frame_instrumented"),
    ];
    case("composed_field_parent")
        .file("field_parent.rs", include_str!("fixtures/composed/field_parent.rs"))
        .step(
            run(A, "field_parent.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `mp.a` because it is borrowed",
                        "field_parent.rs:41:5",
                        "mp.a = 3",
                    ),
                    (
                        "cannot assign to `(Verus spec mp).a` because it is borrowed",
                        "field_parent.rs:41:5",
                        "mp.a = 3",
                    ),
                    (
                        "cannot assign to `*mp` because it is borrowed",
                        "field_parent.rs:51:5",
                        "*mp = Pair { a: 3, b: 3 }",
                    ),
                    (
                        "cannot assign to `*(Verus spec mp)` because it is borrowed",
                        "field_parent.rs:51:5",
                        "*mp = Pair { a: 3, b: 3 }",
                    ),
                ])
                .coverage(&[]),
        )
        .step(run(L, "field_parent.rs").succeeds().counts(2, 0).coverage(&[
            ("main", "value_callee_preserves_monitor"),
            ("ok_sibling_write", "local_frame_instrumented"),
        ]))
        .step(
            run(B, "field_parent.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(2, 2)
                .errors(&[
                    ("loan check: write must be permitted", "field_parent.rs:42:5", "*ra"),
                    ("loan check: write must be permitted", "field_parent.rs:52:5", "*ra"),
                ])
                .coverage(covered),
        )
        .step(
            run(B, "field_parent.rs")
                .args(&["--cfg", "rustc_rejects", "--verify-root", "--verify-function", "ub_record_write"])
                .fails()
                .counts(0, 1)
                .errors(&[("loan check: write must be permitted", "field_parent.rs:52:5", "*ra")])
                .coverage(covered),
        )
        .check();
}

/// Owner reads preserve a reservation until the first write activates it.
#[test]
fn loop_reserved() {
    let covered = &[
        ("main", "value_callee_preserves_monitor"),
        ("ok_reads_then_write", "local_frame_instrumented"),
        ("ub_write_then_read_in_loop", "local_frame_instrumented"),
    ];
    case("composed_loop_reserved")
        .file("loop_reserved.rs", include_str!("fixtures/composed/loop_reserved.rs"))
        .step(
            run(A, "loop_reserved.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot use `x` because it was mutably borrowed",
                        "loop_reserved.rs:33:13",
                        "x",
                    ),
                    (
                        "cannot use `x` because it was mutably borrowed",
                        "loop_reserved.rs:52:13",
                        "x",
                    ),
                ])
                .coverage(&[]),
        )
        .step(
            run(B, "loop_reserved.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(3, 1)
                .errors(&[
                    ("loan check: write must be permitted", "loop_reserved.rs:51:9", "*m"),
                    ("loan check: read must be permitted", "loop_reserved.rs:52:13", "x"),
                ])
                .coverage(covered),
        )
        .step(
            run(B, "loop_reserved.rs")
                .args(&["--cfg", "rustc_rejects", "--verify-root", "--verify-function", "ok_reads_then_write"])
                .succeeds()
                .counts(1, 0)
                .coverage(covered),
        )
        .check();
}

/// Both branch forms must preserve which reference the write invalidates.
#[test]
fn branch_correlated() {
    let covered = &[
        ("main", "value_callee_preserves_monitor"),
        ("ok_write_other", "local_frame_instrumented"),
        ("ok_write_other_if_expr", "local_frame_instrumented"),
        ("ub_write_selected", "local_frame_instrumented"),
        ("ub_write_selected_if_expr", "local_frame_instrumented"),
    ];
    case("composed_branch_correlated")
        .file("branch_correlated.rs", include_str!("fixtures/composed/branch_correlated.rs"))
        .step(
            run(A, "branch_correlated.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `a` because it is borrowed",
                        "branch_correlated.rs:32:9",
                        "a = 5",
                    ),
                    (
                        "cannot assign to `a` because it is borrowed",
                        "branch_correlated.rs:48:9",
                        "a = 5",
                    ),
                    (
                        "cannot assign to `a` because it is borrowed",
                        "branch_correlated.rs:59:9",
                        "a = 5",
                    ),
                    (
                        "cannot assign to `a` because it is borrowed",
                        "branch_correlated.rs:70:9",
                        "a = 5",
                    ),
                ])
                .coverage(&[]),
        )
        .step(
            run(B, "branch_correlated.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(3, 2)
                .errors(&[
                    ("loan check: read must be permitted", "branch_correlated.rs:50:5", "*r"),
                    ("loan check: read must be permitted", "branch_correlated.rs:72:5", "*r"),
                ])
                .coverage(covered),
        )
        .step(
            run(B, "branch_correlated.rs")
                .args(&["--cfg", "rustc_rejects", "--verify-root", "--verify-function", "ok_write_other_if_expr"])
                .succeeds()
                .counts(1, 0)
                .coverage(covered),
        )
        .step(
            run(B, "branch_correlated.rs")
                .args(&["--cfg", "rustc_rejects", "--verify-root", "--verify-function", "ub_write_selected_if_expr"])
                .fails()
                .counts(0, 1)
                .errors(&[("loan check: read must be permitted", "branch_correlated.rs:72:5", "*r")])
                .coverage(covered),
        )
        .check();
}

/// The provider summary must distinguish a write after release from a
/// conflict during the call. Selected-function checks live in modular.rs.
#[test]
fn protector_end() {
    case("composed_protector_end")
        .file("protector_end.rs", include_str!("fixtures/composed/protector_end.rs"))
        .step(
            run(A, "protector_end.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot borrow `x` as immutable because it is also borrowed as mutable",
                        "protector_end.rs:36:26",
                        "&x",
                    ),
                    (
                        "cannot borrow `x` as immutable because it is also borrowed as mutable",
                        "protector_end.rs:44:32",
                        "&x",
                    ),
                ])
                .coverage(&[]),
        )
        .step(
            run(B, "protector_end.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(4, 1)
                .errors(&[
                    (
                        "loan check: the caller must establish the protected arguments and ordered accesses",
                        "protector_end.rs:44:13",
                        "keep_write(&mut x, &x)",
                    ),
                    ("loan check: write must be permitted", "protector_end.rs:45:5", "*r"),
                ])
                .coverage(&[
                    ("keep", "parameter_return_instrumented"),
                    ("keep_write", "parameter_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_write_after_return", "local_frame_instrumented"),
                    ("ub_write_during_call", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// A field reference returned through a function pointer, then a write to a field of the
/// lender. Modes L and B agree with Miri on all three functions, including the write to the
/// other field. Mode C, which drops the returned tag at the pointer call, rejects all three.
#[test]
fn pointer_field() {
    case("composed_pointer_field")
        .file("pointer_field.rs", include_str!("fixtures/composed/pointer_field.rs"))
        .step(
            run(A, "pointer_field.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(0, 0)
                .errors(&[
                    (
                        "cannot assign to `p.b` because it is borrowed",
                        "pointer_field.rs:43:5",
                        "p.b = 3",
                    ),
                    (
                        "cannot assign to `p.a` because it is borrowed",
                        "pointer_field.rs:52:5",
                        "p.a = 3",
                    ),
                ])
                .coverage(&[]),
        )
        .step(run(L, "pointer_field.rs").succeeds().counts(3, 0).coverage(&[
            ("left", "shared_field_return_instrumented"),
            ("main", "value_callee_preserves_monitor"),
            ("ok_read_then_write", "local_frame_instrumented"),
        ]))
        .step(
            run(B, "pointer_field.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(4, 1)
                .errors(&[("loan check: read must be permitted", "pointer_field.rs:53:5", "*r")])
                .coverage(&[
                    ("left", "shared_field_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_other_field_written", "local_frame_instrumented"),
                    ("ok_read_then_write", "local_frame_instrumented"),
                    ("ub_same_field_written", "local_frame_instrumented"),
                ]),
        )
        .step(
            run(C, "pointer_field.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(2, 3)
                .errors(&[
                    (
                        "loan check: shared borrow must be permitted",
                        "pointer_field.rs:32:13",
                        "f(&p)",
                    ),
                    ("loan check: write must be permitted", "pointer_field.rs:34:5", "p.a"),
                    (
                        "loan check: shared borrow must be permitted",
                        "pointer_field.rs:42:13",
                        "f(&p)",
                    ),
                    ("loan check: read must be permitted", "pointer_field.rs:44:5", "*r"),
                    (
                        "loan check: shared borrow must be permitted",
                        "pointer_field.rs:51:13",
                        "f(&p)",
                    ),
                    ("loan check: read must be permitted", "pointer_field.rs:53:5", "*r"),
                ])
                .coverage(&[
                    ("left", "shared_field_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_other_field_written", "local_frame_instrumented"),
                    ("ok_read_then_write", "local_frame_instrumented"),
                    ("ub_same_field_written", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// A reference returned through a function pointer and read in a loop. Modes L and B reject
/// the safe function, which rustc accepts, at the read in the loop and at the loop invariant
/// (`known_gaps::gap_composed_pointer_loop`); after a direct call the same loop verifies. Mode B
/// rejects the unsafe function at the read Miri flags, and also at the owner write.
#[test]
fn pointer_loop() {
    case("composed_pointer_loop")
        .file("pointer_loop.rs", include_str!("fixtures/composed/pointer_loop.rs"))
        .step(
            run(A, "pointer_loop.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `a` because it is borrowed",
                    "pointer_loop.rs:57:9",
                    "a = i",
                )])
                .coverage(&[]),
        )
        .step(
            run(L, "pointer_loop.rs")
                .fails()
                .counts(3, 1)
                .errors(&[
                    ("loan check: read must be permitted", "pointer_loop.rs:37:13", "*r"),
                    (
                        "invariant not satisfied at end of loop body",
                        "pointer_loop.rs:32:5",
                        "while i < 2",
                    ),
                ])
                .coverage(&[
                    ("first", "shared_scalar_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_reads_then_owner_write", "local_frame_instrumented"),
                ]),
        )
        .step(
            run(B, "pointer_loop.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(4, 2)
                .errors(&[
                    ("loan check: read must be permitted", "pointer_loop.rs:37:13", "*r"),
                    (
                        "invariant not satisfied at end of loop body",
                        "pointer_loop.rs:32:5",
                        "while i < 2",
                    ),
                    ("loan check: read must be permitted", "pointer_loop.rs:56:13", "*r"),
                    ("loan check: write must be permitted", "pointer_loop.rs:57:9", "a"),
                ])
                .coverage(&[
                    ("first", "shared_scalar_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_reads_then_owner_write", "local_frame_instrumented"),
                    ("ub_owner_write_in_loop", "local_frame_instrumented"),
                ]),
        )
        .step(
            run(C, "pointer_loop.rs")
                .args(&["--cfg", "rustc_rejects"])
                .fails()
                .counts(2, 4)
                .errors(&[
                    ("loan check: read must be permitted", "pointer_loop.rs:37:13", "*r"),
                    (
                        "invariant not satisfied at end of loop body",
                        "pointer_loop.rs:32:5",
                        "while i < 2",
                    ),
                    (
                        "loan check: shared borrow must be permitted",
                        "pointer_loop.rs:29:13",
                        "f(&a)",
                    ),
                    ("invariant not satisfied before loop", "pointer_loop.rs:32:5", "while i < 2"),
                    ("loan check: read must be permitted", "pointer_loop.rs:56:13", "*r"),
                    ("loan check: write must be permitted", "pointer_loop.rs:57:9", "a"),
                    (
                        "loan check: shared borrow must be permitted",
                        "pointer_loop.rs:48:13",
                        "f(&a)",
                    ),
                    ("invariant not satisfied before loop", "pointer_loop.rs:51:5", "while i < 2"),
                ])
                .coverage(&[
                    ("first", "shared_scalar_return_instrumented"),
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_reads_then_owner_write", "local_frame_instrumented"),
                    ("ub_owner_write_in_loop", "local_frame_instrumented"),
                ]),
        )
        .check();
}
