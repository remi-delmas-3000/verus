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

/// A field reborrow through `&mut Pair`, then a write through the parent to the same field,
/// the other field, or the whole record. Mode B agrees with Miri on the field writes; the
/// whole-record store is `unsupported_body`, so its undefined behavior has no loan proof
/// (`known_gaps::gap_composed_record_write`).
#[test]
fn field_parent() {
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
                .counts(3, 1)
                .errors(&[("loan check: write must be permitted", "field_parent.rs:42:5", "*ra")])
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_sibling_write", "local_frame_instrumented"),
                    ("ub_record_write", "unsupported_body"),
                    ("ub_same_field_write", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// A mutable loan carried through a loop that reads its owner. Mode B rejects the safe function
/// at the write after the loop (`known_gaps::gap_composed_loop_reserved`). It rejects the unsafe
/// one at the write Miri flags, and also at the owner read in the loop body.
#[test]
fn loop_reserved() {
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
                .counts(3, 2)
                .errors(&[
                    ("loan check: write must be permitted", "loop_reserved.rs:36:5", "*m"),
                    ("loan check: write must be permitted", "loop_reserved.rs:51:9", "*m"),
                    ("loan check: read must be permitted", "loop_reserved.rs:52:13", "x"),
                ])
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_reads_then_write", "local_frame_instrumented"),
                    ("ub_write_then_read_in_loop", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// A reference selected by a branch, and a write guarded by the same condition. With `r`
/// assigned in each branch, mode B keeps the correlation: the safe function verifies and the
/// unsafe one is rejected at `*r`. The `if` expression form is `unsupported_body`
/// (`known_gaps::gap_composed_branch_if_expr`).
#[test]
fn branch_correlated() {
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
                .counts(4, 1)
                .errors(&[(
                    "loan check: read must be permitted",
                    "branch_correlated.rs:50:5",
                    "*r",
                )])
                .coverage(&[
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_write_other", "local_frame_instrumented"),
                    ("ok_write_other_if_expr", "unsupported_body"),
                    ("ub_write_selected", "local_frame_instrumented"),
                    ("ub_write_selected_if_expr", "unsupported_body"),
                ]),
        )
        .check();
}

/// A protected mutable argument and a shared argument to the same place. The helpers report
/// `returned_reference_needs_lowering` and their callers `missing_call_contract`, so mode B
/// succeeds although `ub_write_during_call` has undefined behavior
/// (`known_gaps::gap_composed_protector_end`).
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
                .succeeds()
                .counts(5, 0)
                .coverage(&[
                    ("keep", "returned_reference_needs_lowering"),
                    ("keep_write", "returned_reference_needs_lowering"),
                    ("main", "value_callee_preserves_monitor"),
                    ("ok_write_after_return", "missing_call_contract"),
                    ("ub_write_during_call", "missing_call_contract"),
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
