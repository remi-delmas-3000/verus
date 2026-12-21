//! Coercions that drop implied bounds (rust#25860) and their neighbors, in plain Verus and
//! under `--check-loans --no-lifetime`.

use crate::harness::*;

/// The covering-set case (requirement 21): the target returns through argument
/// 0 while the mapped condition names argument 1. An edge justified only by the
/// condition would name the wrong argument; the derivation finds no supported
/// origin for `*proof` (a reference loaded from a pointee), so checker B must
/// reject the coercion (fail closed), not assign argument 1.
#[test]
fn arg0_target() {
    case("arg0_target")
        .file("arg0_target.rs", include_str!("fixtures/dropped_bounds/arg0_target.rs"))
        .step(run(A, "arg0_target.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("lifetime may not live long enough", "arg0_target.rs:18:5", "f(&&7, y)"),
        ])
        .coverage(&[]))
        .step(run(B, "arg0_target.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: the coercion target `arg0_target::proof_translator` has no proved return origin; the side conditio", "arg0_target.rs:17:71", "proof_translator"),
        ])
        .coverage(&[]))
        .check();
}

/// A rust#25860 coercion whose target returns a leaked allocation. The derived
/// contract has no return origin; checker B must reject the coercion (fail
/// closed) or the unsupported call, never assign the argument's loan.
#[test]
fn box_leak_target() {
    case("box_leak_target")
        .file("box_leak_target.rs", include_str!("fixtures/dropped_bounds/box_leak_target.rs"))
        .step(run(A, "box_leak_target.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("lifetime may not live long enough", "box_leak_target.rs:21:5", "f(&&(), x)"),
        ])
        .coverage(&[]))
        .step(run(B, "box_leak_target.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: the coercion target `box_leak_target::leak_translator` has no proved return origin; the side condi", "box_leak_target.rs:20:70", "leak_translator"),
        ])
        .coverage(&[]))
        .check();
}

/// The coercion and the pointer call inside a closure body.
#[test]
fn coercion_in_closure() {
    case("coercion_in_closure")
        .file("coercion_in_closure.rs", include_str!("fixtures/dropped_bounds/coercion_in_closure.rs"))
        .step(run(A, "coercion_in_closure.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("cannot return value referencing local data `*b`", "coercion_in_closure.rs:14:9", "f(&&(), &*b)"),
        ])
        .coverage(&[]))
        .step(run(B, "coercion_in_closure.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: a locally shortened result can escape or require a longer lifetime. Use the lender's lifetime or keep the result local", "coercion_in_closure.rs:14:9", "f(&&(), &*b)"),
        ])
        .coverage(&[]))
        .check();
}

/// A target that stores its argument through a mutable reference to a reference.
#[test]
fn dst_target() {
    case("dst_target")
        .file("dst_target.rs", include_str!("fixtures/dropped_bounds/dst_target.rs"))
        .step(run(A, "dst_target.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("the coercion drops the implied bounds `'inp: 'out`, `'out: '_`, `T: '_`, `T: 'inp`, `T: 'out` of `store`; rust", "dst_target.rs:11:69", "store"),
        ])
        .coverage(&[]))
        .step(run(B, "dst_target.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("the coercion drops the implied bounds `'inp: 'out`, `'out: '_`, `T: '_`, `T: 'inp`, `T: 'out` of `store`; rust", "dst_target.rs:11:69", "store"),
        ])
        .coverage(&[]))
        .check();
}

/// Each verifying function of the FP programs with `ensures false`; every one must fail.
#[test]
fn ensures_false() {
    case("ensures_false")
        .file("ensures_false.rs", include_str!("fixtures/dropped_bounds/ensures_false.rs"))
        .step(
            run(A, "ensures_false.rs")
                .fails()
                .counts(0, 0)
                .errors(&[
                    ("lifetime may not live long enough", "ensures_false.rs:18:5", "f(&&(), x)"),
                    ("lifetime may not live long enough", "ensures_false.rs:28:5", "f(&&(), x)"),
                ])
                .coverage(&[]),
        )
        .step(
            run(B, "ensures_false.rs")
                .fails()
                .counts(2, 3)
                .errors(&[
                    ("postcondition not satisfied", "ensures_false.rs:15:13", "false"),
                    ("postcondition not satisfied", "ensures_false.rs:25:13", "false"),
                    ("postcondition not satisfied", "ensures_false.rs:7:13", "false"),
                ])
                .coverage(&[
                    ("expand", "shared_projection_instrumented"),
                    ("expand_mut", "shared_projection_instrumented"),
                    ("lifetime_translator", "shared_projection_instrumented"),
                    ("lifetime_translator_mut", "shared_projection_instrumented"),
                    ("lifetime_translator_ok", "shared_projection_instrumented"),
                ]),
        )
        .check();
}

/// Dropped lifetime bound with a verified expand_mut.
#[test]
fn example_b() {
    case("example_b")
        .file("example_b.rs", include_str!("fixtures/dropped_bounds/example_b.rs"))
        .step(run(A, "example_b.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("lifetime may not live long enough", "example_b.rs:12:5", "f(&&(), x)"),
        ])
        .coverage(&[]))
        .step(run(B, "example_b.rs")
            .fails()
            .counts(2, 1)
            .errors(&[("loan check: write must be permitted", "example_b.rs:22:5", "*a")])
            .coverage(&[
                ("example_b", "local_frame_instrumented"),
                ("expand_mut", "shared_projection_instrumented"),
                ("lifetime_translator_mut", "shared_projection_instrumented"),
            ]))
        .check();
}

/// Sound: the result of a call through the rust#25860 pointer is used while its
/// exec lender `x` is live and unmodified. The pointer type is honest about the
/// result's lifetime only through the dropped bound.
#[test]
fn exec_lender_live() {
    case("exec_lender_live")
        .file("exec_lender_live.rs", include_str!("fixtures/dropped_bounds/exec_lender_live.rs"))
        .step(run(A, "exec_lender_live.rs").succeeds().counts(2, 0).coverage(&[]))
        .step(
            run(B, "exec_lender_live.rs")
                .succeeds()
                .counts(2, 0)
                .coverage(&[
                    ("lifetime_translator", "shared_projection_instrumented"),
                    ("reader", "local_frame_instrumented"),
                ])
                .sst(
                    "reader",
                    &[
                        "loan check: initializing a promoted reference slot must be permitted",
                        "loan check: allocation must be permitted",
                        "loan check: shared borrow must be permitted",
                        "loan check: shared borrow must be permitted",
                        "loan check: the call must establish the protected arguments and return",
                        "loan check: shared borrow must be permitted",
                        "loan check: read must be permitted",
                        "loan check: deallocation must be permitted",
                    ],
                    &[
                        "access_ok",
                        "checked_frozen_read",
                        "projection_entry",
                        "projection_frame",
                        "projection_input",
                        "transfer_result",
                    ],
                ),
        )
        .check();
}

/// Unsound: the exec lender `x` is written while the result of a call through
/// the rust#25860 pointer is still used. Tree Borrows disables the result's tag.
#[test]
fn exec_lender_written() {
    case("exec_lender_written")
        .file(
            "exec_lender_written.rs",
            include_str!("fixtures/dropped_bounds/exec_lender_written.rs"),
        )
        .step(
            run(A, "exec_lender_written.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `x` because it is borrowed",
                    "exec_lender_written.rs:17:5",
                    "x = 6",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "exec_lender_written.rs")
                .fails()
                .counts(1, 1)
                .errors(&[(
                    "loan check: read must be permitted",
                    "exec_lender_written.rs:18:5",
                    "*r",
                )])
                .coverage(&[
                    ("lifetime_translator", "shared_projection_instrumented"),
                    ("reader", "local_frame_instrumented"),
                ]),
        )
        .check();
}

/// rust#25860 written in verified code: no external_body anywhere.
#[test]
fn expand_fnptr() {
    case("expand_fnptr")
        .file("expand_fnptr.rs", include_str!("fixtures/dropped_bounds/expand_fnptr.rs"))
        .step(run(A, "expand_fnptr.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("lifetime may not live long enough", "expand_fnptr.rs:14:5", "f(&&(), x)"),
        ])
        .coverage(&[]))
        .step(run(B, "expand_fnptr.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: this use reads the result of `expand_fnptr::dangling`, which borrows one of its locals, freed when", "expand_fnptr.rs:30:5", "*r"),
        ])
        .coverage(&[]))
        .check();
}

/// The forwarding function writes through its &mut parameter while the pointer call's
/// result is live: rustc ends the reborrow of `x` at the call, because 'x is unconstrained.
#[test]
fn expand_mut_alias() {
    case("expand_mut_alias")
        .file("expand_mut_alias.rs", include_str!("fixtures/dropped_bounds/expand_mut_alias.rs"))
        .step(run(A, "expand_mut_alias.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("cannot assign to `*(Verus spec x)` because it is borrowed", "expand_mut_alias.rs:15:5", "*x = 1"),
            ("cannot assign to `*x` because it is borrowed", "expand_mut_alias.rs:15:5", "*x = 1"),
            ("lifetime may not live long enough", "expand_mut_alias.rs:17:5", "r"),
        ])
        .coverage(&[]))
        .step(run(B, "expand_mut_alias.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: a locally shortened result can escape or require a longer lifetime. Use the lender's lifetime or keep the result local", "expand_mut_alias.rs:17:5", "r"),
        ])
        .coverage(&[]))
        // Separate the return escape from the two competing writes.
        .variant("expand_mut_alias.rs", "escape.rs", &[("*x = 1;", "")])
        .step(run(B, "escape.rs").fails().no_counts().errors(&[(
            "loan check: a locally shortened result can escape or require a longer lifetime. Use the lender's lifetime or keep the result local",
            "escape.rs:17:5", "r",
        )]))
        .variant("expand_mut_alias.rs", "local.rs", &[
            (" -> (r: &'long mut u32)", ""),
            ("    ensures *r == 2, *final(x) == 2,", ""),
            ("    r\n", ""),
        ])
        .step(run(B, "local.rs").fails().counts(1, 1)
            .errors(&[("loan check: write must be permitted", "local.rs:16:5", "*r")])
            .coverage(&[
                ("expand_mut_alias", "mutable_frame_body_instrumented"),
                ("lifetime_translator_mut", "shared_projection_instrumented"),
            ]))
        .variant("local.rs", "exclusive.rs", &[("*x = 1;", "")])
        .step(run(B, "exclusive.rs").succeeds().counts(2, 0)
            .coverage(&[
                ("expand_mut_alias", "mutable_frame_body_instrumented"),
                ("lifetime_translator_mut", "shared_projection_instrumented"),
            ]))
        .check();
}

/// A verified expand_mut whose lender is a tracked token.
#[test]
fn expand_mut_tracked() {
    case("expand_mut_tracked")
        .file(
            "expand_mut_tracked.rs",
            include_str!("fixtures/dropped_bounds/expand_mut_tracked.rs"),
        )
        .step(
            run(A, "expand_mut_tracked.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "lifetime may not live long enough",
                    "expand_mut_tracked.rs:15:5",
                    "f(&&(), x)",
                )])
                .coverage(&[]),
        )
        .step(run(B, "expand_mut_tracked.rs").succeeds().counts(4, 0).coverage(&[
            ("expand_mut", "shared_projection_instrumented"),
            ("lifetime_translator_mut", "shared_projection_instrumented"),
            ("use_locally", "local_frame_instrumented"),
            ("write_through", "no_local_owner_selected"),
        ]))
        .check();
}

/// The tracked lender of expand_mut's result is moved before the result is used.
#[test]
fn expand_mut_tracked_moved() {
    case("expand_mut_tracked_moved")
        .file(
            "expand_mut_tracked_moved.rs",
            include_str!("fixtures/dropped_bounds/expand_mut_tracked_moved.rs"),
        )
        .step(
            run(A, "expand_mut_tracked_moved.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "lifetime may not live long enough",
                    "expand_mut_tracked_moved.rs:15:5",
                    "f(&&(), x)",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "expand_mut_tracked_moved.rs")
                .fails()
                .counts(2, 1)
                .errors(&[(
                    "loan check: the tracked borrow retained by `a` must still be live",
                    "expand_mut_tracked_moved.rs:24:24",
                    "a.borrow_mut()",
                )])
                .coverage(&[
                    ("expand_mut", "shared_projection_instrumented"),
                    ("lifetime_translator_mut", "shared_projection_instrumented"),
                    ("write_through", "no_local_owner_selected"),
                ]),
        )
        .check();
}

/// Two targets with the same pointer type and different proved origins, joined
/// under one pointer. The coercion drops no bound, so no obligation is pending;
/// the join means no single target contract applies. The caller reads the
/// result while the lender is live, so the program is sound; record the
/// coverage the monitor reports for the joined call.
#[test]
fn first_second_pair() {
    case("first_second_pair")
        .file("first_second_pair.rs", include_str!("fixtures/dropped_bounds/first_second_pair.rs"))
        .step(run(A, "first_second_pair.rs").succeeds().counts(3, 0).coverage(&[]))
        .step(run(B, "first_second_pair.rs").succeeds().counts(3, 0).coverage(&[
            ("choose", "local_frame_instrumented"),
            ("first", "shared_scalar_return_instrumented"),
            ("second", "shared_static_return_instrumented"),
        ]))
        .check();
}

/// Honest-signature control with an exec lender: the generic forwarder `expand`
/// returns the lifetime of its argument; the caller uses the result while `x` is live.
#[test]
fn honest_expand_exec() {
    case("honest_expand_exec")
        .file("honest_expand_exec.rs", include_str!("fixtures/dropped_bounds/honest_expand_exec.rs"))
        .step(run(A, "honest_expand_exec.rs")
        .succeeds()
        .counts(3, 0)
        .coverage(&[]))
        .step(run(B, "honest_expand_exec.rs")
        .call("expand", "forwarded_dependency", 1, &[(1, 0)])
        .call("reader", "bounded_local_use", 0, &[(0, 0)])
        .succeeds()
        .counts(3, 0)
        .coverage(&[
            ("expand", "shared_projection_instrumented"),
            ("lifetime_translator", "shared_projection_instrumented"),
            ("reader", "local_frame_instrumented"),
        ]))
        .variant("honest_expand_exec.rs", "same_value.rs", &[
            ("let x = 5u32;", "let mut x = 5u32;"),
            ("    *r\n", "    x = 5;\n    *r\n"),
        ])
        .step(run(B, "same_value.rs").fails().counts(2, 1)
            .errors(&[("loan check: read must be permitted", "same_value.rs:24:5", "*r")])
            .coverage(&[
                ("expand", "shared_projection_instrumented"),
                ("lifetime_translator", "shared_projection_instrumented"),
                ("reader", "local_frame_instrumented"),
            ]))
        .check();
}

/// Honest-signature control: `expand_mut` returns the lifetime of its argument.
/// A verified expand_mut whose lender is a tracked token.
#[test]
fn honest_expand_mut_tracked() {
    case("honest_expand_mut_tracked")
        .file(
            "honest_expand_mut_tracked.rs",
            include_str!("fixtures/dropped_bounds/honest_expand_mut_tracked.rs"),
        )
        .step(run(A, "honest_expand_mut_tracked.rs").succeeds().counts(3, 0).coverage(&[]))
        .step(run(B, "honest_expand_mut_tracked.rs").succeeds().counts(3, 0).coverage(&[
            ("expand_mut", "shared_projection_instrumented"),
            ("lifetime_translator_mut", "shared_projection_instrumented"),
            ("write_through", "no_local_owner_selected"),
        ]))
        .check();
}

/// Honest-signature control: `expand_mut` returns the lifetime of its argument.
/// The tracked lender of expand_mut's result is moved before the result is used.
#[test]
fn honest_expand_mut_tracked_moved() {
    case("honest_expand_mut_tracked_moved")
        .file(
            "honest_expand_mut_tracked_moved.rs",
            include_str!("fixtures/dropped_bounds/honest_expand_mut_tracked_moved.rs"),
        )
        .step(
            run(A, "honest_expand_mut_tracked_moved.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot move out of `perm` because it is borrowed",
                    "honest_expand_mut_tracked_moved.rs:24:17",
                    "perm",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "honest_expand_mut_tracked_moved.rs")
                .fails()
                .counts(2, 1)
                .errors(&[(
                    "loan check: the tracked borrow retained by `a` must still be live",
                    "honest_expand_mut_tracked_moved.rs:25:24",
                    "a.borrow_mut()",
                )])
                .coverage(&[
                    ("expand_mut", "shared_projection_instrumented"),
                    ("lifetime_translator_mut", "shared_projection_instrumented"),
                    ("write_through", "no_local_owner_selected"),
                ]),
        )
        .check();
}

/// Honest-signature control: `expand` returns the lifetime of its argument.
#[test]
fn honest_reader() {
    case("honest_reader")
        .file("honest_reader.rs", include_str!("fixtures/dropped_bounds/honest_reader.rs"))
        .step(run(A, "honest_reader.rs").succeeds().counts(4, 0).coverage(&[]))
        .step(run(B, "honest_reader.rs").succeeds().counts(4, 0).coverage(&[
            ("Shared::write_two", "parameter_needs_lowering"),
            ("expand", "shared_projection_instrumented"),
            ("lifetime_translator", "shared_projection_instrumented"),
            ("two_reads", "no_local_owner_selected"),
        ]))
        .check();
}

/// Honest-signature control: `expand` returns the lifetime of its argument.
#[test]
fn honest_reader_stale() {
    case("honest_reader_stale")
        .file(
            "honest_reader_stale.rs",
            include_str!("fixtures/dropped_bounds/honest_reader_stale.rs"),
        )
        .step(
            run(A, "honest_reader_stale.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot move out of `reader` because it is borrowed",
                    "honest_reader_stale.rs:92:5",
                    "reader",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "honest_reader_stale.rs")
                .fails()
                .counts(3, 1)
                .errors(&[(
                    "loan check: the tracked borrow retained by `state` must still be live",
                    "honest_reader_stale.rs:94:43",
                    "state.permission",
                )])
                .coverage(&[
                    ("Shared::write_two", "parameter_needs_lowering"),
                    ("expand", "shared_projection_instrumented"),
                    ("lifetime_translator", "shared_projection_instrumented"),
                    ("two_reads", "no_local_owner_selected"),
                ]),
        )
        .check();
}

/// The pointer is called in the function that owns the tracked lender.
#[test]
fn local_pointer_call() {
    case("local_pointer_call")
        .file(
            "local_pointer_call.rs",
            include_str!("fixtures/dropped_bounds/local_pointer_call.rs"),
        )
        .step(run(A, "local_pointer_call.rs").succeeds().counts(2, 0).coverage(&[]))
        .step(run(B, "local_pointer_call.rs").succeeds().counts(2, 0).coverage(&[
            ("lifetime_translator", "shared_projection_instrumented"),
            ("local", "no_local_owner_selected"),
        ]))
        .check();
}

#[test]
fn moved_lender_direct() {
    case("moved_lender_direct")
        .file(
            "moved_lender_direct.rs",
            include_str!("fixtures/dropped_bounds/moved_lender_direct.rs"),
        )
        .step(
            run(A, "moved_lender_direct.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot move out of `perm` because it is borrowed",
                    "moved_lender_direct.rs:12:17",
                    "perm",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "moved_lender_direct.rs")
                .fails()
                .counts(1, 1)
                .errors(&[(
                    "loan check: the tracked borrow retained by `a` must still be live",
                    "moved_lender_direct.rs:13:24",
                    "a.borrow_mut()",
                )])
                .coverage(&[
                    ("id_mut", "returned_reference_needs_lowering"),
                    ("write_through", "no_local_owner_selected"),
                ]),
        )
        .check();
}

/// A join of two coerced pointers: only a run-time companion could carry the target.
#[test]
fn pointer_join() {
    case("pointer_join")
        .file("pointer_join.rs", include_str!("fixtures/dropped_bounds/pointer_join.rs"))
        .step(run(A, "pointer_join.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("the coercion drops the implied bounds `'inp: 'out`, `T: 'inp`, `T: 'out` of `lifetime_translator`; rustc does ", "pointer_join.rs:16:16", "lifetime_translator"),
        ])
        .coverage(&[]))
        .step(run(B, "pointer_join.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("the coercion drops the implied bounds `'inp: 'out`, `T: 'inp`, `T: 'out` of `lifetime_translator`; rustc does ", "pointer_join.rs:16:16", "lifetime_translator"),
        ])
        .coverage(&[]))
        .check();
}

#[test]
fn pointer_passed() {
    case("pointer_passed")
        .file("pointer_passed.rs", include_str!("fixtures/dropped_bounds/pointer_passed.rs"))
        .step(run(A, "pointer_passed.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("the function pointer from this coercion carries the side condition `for<'x> 'x: 'long` (rust#25860), which is ", "pointer_passed.rs:14:66", "lifetime_translator"),
        ])
        .coverage(&[]))
        .step(run(B, "pointer_passed.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("the function pointer from this coercion carries the side condition `for<'x> 'x: 'long` (rust#25860), which is ", "pointer_passed.rs:14:66", "lifetime_translator"),
        ])
        .coverage(&[]))
        .check();
}

#[test]
fn pointer_returned() {
    case("pointer_returned")
        .file("pointer_returned.rs", include_str!("fixtures/dropped_bounds/pointer_returned.rs"))
        .step(run(A, "pointer_returned.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("the function pointer from this coercion carries the side condition `for<'x> 'x: 'long` (rust#25860), which is ", "pointer_returned.rs:10:66", "lifetime_translator"),
        ])
        .coverage(&[]))
        .step(run(B, "pointer_returned.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("the function pointer from this coercion carries the side condition `for<'x> 'x: 'long` (rust#25860), which is ", "pointer_returned.rs:10:66", "lifetime_translator"),
        ])
        .coverage(&[]))
        .check();
}

#[test]
fn reader_uses_before_release() {
    case("reader_uses_before_release")
        .file(
            "reader_uses_before_release.rs",
            include_str!("fixtures/dropped_bounds/reader_uses_before_release.rs"),
        )
        .step(
            run(A, "reader_uses_before_release.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "lifetime may not live long enough",
                    "reader_uses_before_release.rs:19:5",
                    "f(&&(), x)",
                )])
                .coverage(&[]),
        )
        .step(run(B, "reader_uses_before_release.rs").succeeds().counts(4, 0).coverage(&[
            ("Shared::write_two", "parameter_needs_lowering"),
            ("expand", "shared_projection_instrumented"),
            ("lifetime_translator", "shared_projection_instrumented"),
            ("two_reads", "no_local_owner_selected"),
        ]))
        .check();
}

#[test]
fn reader_uses_before_release_false() {
    case("reader_uses_before_release_false")
        .file(
            "reader_uses_before_release_false.rs",
            include_str!("fixtures/dropped_bounds/reader_uses_before_release_false.rs"),
        )
        .step(
            run(A, "reader_uses_before_release_false.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "lifetime may not live long enough",
                    "reader_uses_before_release_false.rs:19:5",
                    "f(&&(), x)",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "reader_uses_before_release_false.rs")
                .fails()
                .counts(3, 1)
                .errors(&[(
                    "postcondition not satisfied",
                    "reader_uses_before_release_false.rs:77:13",
                    "false",
                )])
                .coverage(&[
                    ("Shared::write_two", "parameter_needs_lowering"),
                    ("expand", "shared_projection_instrumented"),
                    ("lifetime_translator", "shared_projection_instrumented"),
                    ("two_reads", "no_local_owner_selected"),
                ]),
        )
        .check();
}

#[test]
fn stale_reader_copied_pointer() {
    case("stale_reader_copied_pointer")
        .file(
            "stale_reader_copied_pointer.rs",
            include_str!("fixtures/dropped_bounds/stale_reader_copied_pointer.rs"),
        )
        .step(
            run(A, "stale_reader_copied_pointer.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "lifetime may not live long enough",
                    "stale_reader_copied_pointer.rs:20:5",
                    "g(&&(), x)",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "stale_reader_copied_pointer.rs")
                .fails()
                .counts(3, 1)
                .errors(&[(
                    "loan check: the tracked borrow retained by `state` must still be live",
                    "stale_reader_copied_pointer.rs:94:43",
                    "state.permission",
                )])
                .coverage(&[
                    ("Shared::write_two", "parameter_needs_lowering"),
                    ("expand", "shared_projection_instrumented"),
                    ("lifetime_translator", "shared_projection_instrumented"),
                    ("two_reads", "no_local_owner_selected"),
                ]),
        )
        .check();
}

#[test]
fn stale_reader_fnptr() {
    case("stale_reader_fnptr")
        .file(
            "stale_reader_fnptr.rs",
            include_str!("fixtures/dropped_bounds/stale_reader_fnptr.rs"),
        )
        .step(
            run(A, "stale_reader_fnptr.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "lifetime may not live long enough",
                    "stale_reader_fnptr.rs:19:5",
                    "f(&&(), x)",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "stale_reader_fnptr.rs")
                .fails()
                .counts(3, 1)
                .errors(&[(
                    "loan check: the tracked borrow retained by `state` must still be live",
                    "stale_reader_fnptr.rs:93:43",
                    "state.permission",
                )])
                .coverage(&[
                    ("Shared::write_two", "parameter_needs_lowering"),
                    ("expand", "shared_projection_instrumented"),
                    ("lifetime_translator", "shared_projection_instrumented"),
                    ("two_reads", "no_local_owner_selected"),
                ]),
        )
        .check();
}

/// The `second` shape: a rust#25860 coercion whose target returns a promoted
/// constant, not its argument. The target's derived contract has no return
/// origin, so checker B must reject the coercion (fail closed, requirement 8:
/// the mapped condition may not supply the origin). Measured 2026-12-19:
/// B rejects at the coercion, line 17; A also rejects, line 18 (the direct call
/// checks the target's signature bound even though the body never uses it, the
/// same conservatism as expand_mut_tracked.rs).
#[test]
fn static_target() {
    case("static_target")
        .file("static_target.rs", include_str!("fixtures/dropped_bounds/static_target.rs"))
        .step(run(A, "static_target.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("lifetime may not live long enough", "static_target.rs:20:5", "f(&&(), x)"),
        ])
        .coverage(&[]))
        .step(run(B, "static_target.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: the coercion target `static_target::constant_translator` has no proved return origin; the side con", "static_target.rs:19:70", "constant_translator"),
        ])
        .coverage(&[]))
        .check();
}

/// The write-before-read order: the owner is written between the call and the
/// read of the result. Unsound for a target that returns its argument.
/// The monitor checks the dependency on x across the wrapper and rejects
/// the read after the owner write.
#[test]
fn write_before_read() {
    case("write_before_read")
        .file("write_before_read.rs", include_str!("fixtures/dropped_bounds/write_before_read.rs"))
        .step(run(A, "write_before_read.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("lifetime may not live long enough", "write_before_read.rs:17:5", "f(&&(), x)"),
        ])
        .coverage(&[]))
        .step(run(B, "write_before_read.rs")
        .fails()
        .counts(2, 1)
        .errors(&[
            ("loan check: read must be permitted", "write_before_read.rs:25:5", "*r"),
        ])
        .coverage(&[
            ("expand", "shared_projection_instrumented"),
            ("lifetime_translator", "shared_projection_instrumented"),
            ("use_after_write", "local_frame_instrumented"),
        ]))
        .check();
}
