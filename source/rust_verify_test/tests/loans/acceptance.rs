//! Single-crate acceptance programs for loan effects carried through function pointers,
//! each run in mode A (plain Verus), mode B (`--check-loans --no-lifetime`) and, where the
//! pointer control is meaningful, mode C (`--loan-pointer-control`).

use crate::harness::*;

/// Single target, one crate: the proved effect of `first` reaches the caller through an
/// ordinary pointer assignment; the coercion drops no bound, so no obligation is pending.
#[test]
fn apply_single() {
    case("apply_single")
        .file("apply_single.rs", include_str!("fixtures/acceptance/apply_single.rs"))
        .step(run(A, "apply_single.rs").succeeds().counts(2, 0).coverage(&[]))
        .step(run(B, "apply_single.rs").succeeds().counts(2, 0).coverage(&[
            ("first", "shared_scalar_return_instrumented"),
            ("read", "local_frame_instrumented"),
        ]))
        .step(
            run(C, "apply_single.rs")
                .fails()
                .counts(1, 1)
                .errors(&[
                    ("loan check: deallocation must be permitted", "apply_single.rs:11:38", "{"),
                    (
                        "loan check: shared borrow must be permitted",
                        "apply_single.rs:14:13",
                        "f(&x)",
                    ),
                ])
                .coverage(&[
                    ("first", "shared_scalar_return_instrumented"),
                    ("read", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// Join, one crate: two providers with different proved origins under one pointer. The
/// call through the joined local is instrumented with the disjunction of the providers'
/// proved (tag, monitor) outcomes.
#[test]
fn apply_join() {
    case("apply_join")
        .file("apply_join.rs", include_str!("fixtures/acceptance/apply_join.rs"))
        .step(run(A, "apply_join.rs").succeeds().counts(4, 0).coverage(&[]))
        .step(run(B, "apply_join.rs").succeeds().counts(4, 0).coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("first", "shared_scalar_return_instrumented"),
            ("read", "local_frame_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
        ]))
        .step(
            run(C, "apply_join.rs")
                .fails()
                .counts(3, 1)
                .errors(&[
                    ("loan check: deallocation must be permitted", "apply_join.rs:18:66", "{"),
                    ("loan check: shared borrow must be permitted", "apply_join.rs:21:13", "f(&x)"),
                ])
                .coverage(&[
                    ("SEVEN", "value_callee_preserves_monitor"),
                    ("first", "shared_scalar_return_instrumented"),
                    ("read", "local_frame_instrumented"),
                    ("second_static", "shared_static_return_instrumented"),
                ]),
        )
        .check();
}

/// Opaque callback, one crate, first version: `apply` omits `f.requires((x,))` and `uses`
/// adds two u32 results, so plain Verus already rejects it at the value level.
/// apply_opaque_v2.rs is the corrected program.
#[test]
fn apply_opaque() {
    case("apply_opaque")
        .file("apply_opaque.rs", include_str!("fixtures/acceptance/apply_opaque.rs"))
        .step(
            run(A, "apply_opaque.rs")
                .fails()
                .counts(3, 2)
                .errors(&[
                    (
                        "Call to non-static function fails to satisfy `callee.requires(args)`",
                        "apply_opaque.rs:19:13",
                        "f(x)",
                    ),
                    (
                        "possible arithmetic underflow/overflow",
                        "apply_opaque.rs:28:5",
                        "apply(f, &x) + b",
                    ),
                ])
                .coverage(&[]),
        )
        .step(
            run(B, "apply_opaque.rs")
                .fails()
                .counts(3, 2)
                .errors(&[
                    (
                        "Call to non-static function fails to satisfy `callee.requires(args)`",
                        "apply_opaque.rs:19:13",
                        "f(x)",
                    ),
                    (
                        "possible arithmetic underflow/overflow",
                        "apply_opaque.rs:28:5",
                        "apply(f, &x) + b",
                    ),
                ])
                .coverage(&[
                    ("SEVEN", "value_callee_preserves_monitor"),
                    ("apply", "shared_frame_body_instrumented"),
                    ("first", "shared_scalar_return_instrumented"),
                    ("second_static", "shared_static_return_instrumented"),
                    ("uses", "local_frame_instrumented"),
                ]),
        )
        .step(
            run(C, "apply_opaque.rs")
                .fails()
                .counts(3, 2)
                .errors(&[
                    (
                        "Call to non-static function fails to satisfy `callee.requires(args)`",
                        "apply_opaque.rs:19:13",
                        "f(x)",
                    ),
                    (
                        "loan check: shared borrow must be permitted",
                        "apply_opaque.rs:19:13",
                        "f(x)",
                    ),
                    (
                        "possible arithmetic underflow/overflow",
                        "apply_opaque.rs:28:5",
                        "apply(f, &x) + b",
                    ),
                ])
                .coverage(&[
                    ("SEVEN", "value_callee_preserves_monitor"),
                    ("apply", "shared_frame_body_instrumented"),
                    ("first", "shared_scalar_return_instrumented"),
                    ("second_static", "shared_static_return_instrumented"),
                    ("uses", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// A promoted constant has a static origin. Writing the argument's owner
/// after the call must leave the result readable.
#[test]
fn promoted_constant() {
    case("promoted_constant")
        .file("promoted_constant.rs", include_str!("fixtures/acceptance/promoted_constant.rs"))
        .step(run(A, "promoted_constant.rs").succeeds().counts(2, 0).coverage(&[]))
        .step(run(B, "promoted_constant.rs").succeeds().counts(2, 0).coverage(&[
            ("read", "local_frame_instrumented"),
            ("second_promoted", "shared_static_return_instrumented"),
        ]))
        .variant("promoted_constant.rs", "independent.rs", &[
            ("let x = 1u32;", "let mut x = 1u32;"),
            ("    *r\n", "    x = 9;\n    *r\n"),
        ])
        .step(run(B, "independent.rs").succeeds().counts(2, 0).coverage(&[
            ("read", "local_frame_instrumented"),
            ("second_promoted", "shared_static_return_instrumented"),
        ]))
        .check();
}

/// Direct call of the provider: value verified, caller local_frame_instrumented.
#[test]
fn row1_direct() {
    case("row1_direct")
        .file("row1_direct.rs", include_str!("fixtures/acceptance/row1_direct.rs"))
        .step(run(A, "row1_direct.rs").succeeds().counts(2, 0).coverage(&[]))
        .step(run(B, "row1_direct.rs").succeeds().counts(2, 0).coverage(&[
            ("first", "shared_scalar_return_instrumented"),
            ("read", "local_frame_instrumented"),
        ]))
        .check();
}

/// The provider of row1_direct.rs assigned to an ordinary pointer that drops no bound.
/// Before function-pointer support the caller reported missing_call_contract: the proved
/// contract of `first` was lost at the indirect call. The caller is now instrumented,
/// and mode C, which drops the returned tag, makes its loan proof fail.
#[test]
fn row2_pointer() {
    case("row2_pointer")
        .file("row2_pointer.rs", include_str!("fixtures/acceptance/row2_pointer.rs"))
        .step(run(A, "row2_pointer.rs").succeeds().counts(2, 0).coverage(&[]))
        .step(run(B, "row2_pointer.rs").succeeds().counts(2, 0).coverage(&[
            ("first", "shared_scalar_return_instrumented"),
            ("read", "local_frame_instrumented"),
        ]))
        .step(
            run(C, "row2_pointer.rs")
                .fails()
                .counts(1, 1)
                .errors(&[
                    ("loan check: deallocation must be permitted", "row2_pointer.rs:13:38", "{"),
                    (
                        "loan check: shared borrow must be permitted",
                        "row2_pointer.rs:16:13",
                        "f(&x)",
                    ),
                ])
                .coverage(&[
                    ("first", "shared_scalar_return_instrumented"),
                    ("read", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// Join of two providers that both return their argument. Before function-pointer
/// support the caller was unsupported_body; it is now instrumented.
#[test]
fn row3_join_same() {
    case("row3_join_same")
        .file("row3_join_same.rs", include_str!("fixtures/acceptance/row3_join_same.rs"))
        .step(run(A, "row3_join_same.rs").succeeds().counts(3, 0).coverage(&[]))
        .step(run(B, "row3_join_same.rs").succeeds().counts(3, 0).coverage(&[
            ("first", "shared_scalar_return_instrumented"),
            ("first_b", "shared_scalar_return_instrumented"),
            ("read", "local_frame_instrumented"),
        ]))
        .step(
            run(C, "row3_join_same.rs")
                .fails()
                .counts(2, 1)
                .errors(&[
                    ("loan check: deallocation must be permitted", "row3_join_same.rs:15:45", "{"),
                    (
                        "loan check: shared borrow must be permitted",
                        "row3_join_same.rs:18:13",
                        "f(&x)",
                    ),
                ])
                .coverage(&[
                    ("first", "shared_scalar_return_instrumented"),
                    ("first_b", "shared_scalar_return_instrumented"),
                    ("read", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// Join of `first` with a provider that returns a named immutable static (the promoted
/// `&7` of promoted_constant.rs has a separate return limitation). Before function-pointer
/// support the caller was unsupported_body; it is now instrumented.
#[test]
fn row4_join_static() {
    case("row4_join_static")
        .file("row4_join_static.rs", include_str!("fixtures/acceptance/row4_join_static.rs"))
        .step(run(A, "row4_join_static.rs").succeeds().counts(4, 0).coverage(&[]))
        .step(run(B, "row4_join_static.rs").succeeds().counts(4, 0).coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("first", "shared_scalar_return_instrumented"),
            ("read", "local_frame_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
        ]))
        .step(
            run(C, "row4_join_static.rs")
                .fails()
                .counts(3, 1)
                .errors(&[
                    (
                        "loan check: deallocation must be permitted",
                        "row4_join_static.rs:18:66",
                        "{",
                    ),
                    (
                        "loan check: shared borrow must be permitted",
                        "row4_join_static.rs:21:13",
                        "f(&x)",
                    ),
                ])
                .coverage(&[
                    ("SEVEN", "value_callee_preserves_monitor"),
                    ("first", "shared_scalar_return_instrumented"),
                    ("read", "local_frame_instrumented"),
                    ("second_static", "shared_static_return_instrumented"),
                ]),
        )
        .check();
}

/// Opaque callback, one crate: `apply` is verified once from the callback interface of
/// its pointer type, and the read at `*r` is justified by that interface, not by the
/// providers' bodies. `uses` passes `first`, `second_static` and a runtime-selected
/// pointer. Mode C drops the returned tag; `apply` then fails with loan-check errors only.
#[test]
fn apply_opaque_v2() {
    case("apply_opaque_v2")
        .file("apply_opaque_v2.rs", include_str!("fixtures/acceptance/apply_opaque_v2.rs"))
        .step(run(A, "apply_opaque_v2.rs")
        .succeeds()
        .counts(5, 0)
        .coverage(&[]))
        .step(run(B, "apply_opaque_v2.rs")
        .succeeds()
        .counts(5, 0)
        .coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("apply", "shared_frame_body_instrumented"),
            ("first", "shared_scalar_return_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
            ("uses", "local_frame_instrumented"),
        ])
        .sst(
            "apply",
            &[
                "loan check: protected shared borrow must be permitted",
                "loan check: the call must establish the callback interface of the pointer type",
                "loan check: read must be permitted",
                "loan check: ending the argument protector must be permitted",
                "loan check: the callee must establish its monitor postcondition",
            ],
            &[
                "access_ok",
                "callback_operand_choice",
                "callback_operand_entry",
                "callback_operand_tag",
                "check_callback_operand",
                "checked_frozen_read",
                "scalar_frame_post",
                "shared_frame_entry",
            ],
        )
        .sst(
            "uses",
            &[
                "loan check: the conversion of `apply_opaque_v2::first` must refine the callback interface of the pointer type",
                "loan check: the conversion of `apply_opaque_v2::second_static` must refine the callback interface of the pointer type",
                "loan check: the conversion of `apply_opaque_v2::first` must refine the callback interface of the pointer type",
                "loan check: the conversion of `apply_opaque_v2::second_static` must refine the callback interface of the pointer type",
                "loan check: allocation must be permitted",
                "loan check: shared borrow must be permitted",
                "loan check: shared borrow must be permitted",
                "loan check: the call needs a live argument and a fresh activation for its internal loans",
                "loan check: shared borrow must be permitted",
                "loan check: shared borrow must be permitted",
                "loan check: the call needs a live argument and a fresh activation for its internal loans",
                "loan check: shared borrow must be permitted",
                "loan check: shared borrow must be permitted",
                "loan check: the call needs a live argument and a fresh activation for its internal loans",
                "loan check: deallocation must be permitted",
            ],
            &[
                "scalar_frame_post",
                "shared_callback_refinement",
                "shared_frame_entry",
            ],
        ))
        .step(run(C, "apply_opaque_v2.rs")
        .fails()
        .counts(4, 1)
        .errors(&[
            ("loan check: shared borrow must be permitted", "apply_opaque_v2.rs:22:13", "f(x)"),
            ("loan check: the callee must establish its monitor postcondition", "apply_opaque_v2.rs:21:1", "{"),
        ])
        .coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("apply", "shared_frame_body_instrumented"),
            ("first", "shared_scalar_return_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
            ("uses", "local_frame_instrumented"),
        ]))
        .check();
}

/// Negative: `trusted` has no proved loan effect and is converted to the interface pointer
/// type at the call of the opaque consumer. Under --check-loans the conversion must fail.
#[test]
fn apply_opaque_unproved() {
    case("apply_opaque_unproved")
        .file("apply_opaque_unproved.rs", include_str!("fixtures/acceptance/apply_opaque_unproved.rs"))
        .step(run(A, "apply_opaque_unproved.rs")
        .succeeds()
        .counts(3, 0)
        .coverage(&[]))
        .step(run(B, "apply_opaque_unproved.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: `apply_opaque_unproved::trusted` is converted to a function pointer whose type has a callback inte", "apply_opaque_unproved.rs:26:20", "trusted"),
        ])
        .coverage(&[]))
        .step(run(C, "apply_opaque_unproved.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: `apply_opaque_unproved::trusted` is converted to a function pointer whose type has a callback inte", "apply_opaque_unproved.rs:26:20", "trusted"),
        ])
        .coverage(&[]))
        .check();
}
