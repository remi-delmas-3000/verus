//! Deciding programs for the rules of the function-pointer design record (docs/loans),
//! run in modes A and B (and C for the pointer control).

use crate::harness::*;

/// Stale read through a pointer call result (target `first`): `x` is written while `r`, derived from `x`, is live, so `*r` is undefined behavior.
#[test]
fn v03_stale_single() {
    case("v03_stale_single")
        .file("v03_stale_single.rs", include_str!("fixtures/rules/v03_stale_single.rs"))
        .step(
            run(A, "v03_stale_single.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `x` because it is borrowed",
                    "v03_stale_single.rs:20:5",
                    "x = 2",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "v03_stale_single.rs")
                .fails()
                .counts(3, 1)
                .errors(&[("loan check: read must be permitted", "v03_stale_single.rs:21:5", "*r")])
                .coverage(&[
                    ("SEVEN", "value_callee_preserves_monitor"),
                    ("first", "shared_scalar_return_instrumented"),
                    ("read", "local_frame_instrumented"),
                    ("second_static", "shared_static_return_instrumented"),
                ]),
        )
        .check();
}

/// Safe neighbor of v03_stale_single.rs: the read happens before the write.
#[test]
fn v03n_fresh_single() {
    case("v03n_fresh_single")
        .file("v03n_fresh_single.rs", include_str!("fixtures/rules/v03n_fresh_single.rs"))
        .step(run(A, "v03n_fresh_single.rs").succeeds().counts(4, 0).coverage(&[]))
        .step(run(B, "v03n_fresh_single.rs").succeeds().counts(4, 0).coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("first", "shared_scalar_return_instrumented"),
            ("read", "local_frame_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
        ]))
        .check();
}

/// Join: one possible target (`first`) makes `*r` stale after the write, so the program is undefined behavior.
#[test]
fn v05_stale_join() {
    case("v05_stale_join")
        .file("v05_stale_join.rs", include_str!("fixtures/rules/v05_stale_join.rs"))
        .step(
            run(A, "v05_stale_join.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `x` because it is borrowed",
                    "v05_stale_join.rs:20:5",
                    "x = 2",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "v05_stale_join.rs")
                .fails()
                .counts(3, 1)
                .errors(&[("loan check: read must be permitted", "v05_stale_join.rs:21:5", "*r")])
                .coverage(&[
                    ("SEVEN", "value_callee_preserves_monitor"),
                    ("first", "shared_scalar_return_instrumented"),
                    ("read", "local_frame_instrumented"),
                    ("second_static", "shared_static_return_instrumented"),
                ]),
        )
        .check();
}

/// A trait method with a default body (returns the static) overridden by an
/// impl that returns its argument. The pointer is <S as Tr>::m, whose actual
/// target is S's impl. A stale read of the result after writing x is UB.
#[test]
fn v08_trait_default() {
    case("v08_trait_default")
        .file("v08_trait_default.rs", include_str!("fixtures/rules/v08_trait_default.rs"))
        .step(run(A, "v08_trait_default.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("cannot assign to `x` because it is borrowed", "v08_trait_default.rs:24:5", "x = 2"),
        ])
        .coverage(&[]))
        .step(run(B, "v08_trait_default.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: a trait method or generic function coerced to a function pointer of type `fn(&T) -> &T` has no rec", "v08_trait_default.rs:22:31", "<S as Tr>::m"),
        ])
        .coverage(&[]))
        .check();
}

/// Discarded result: single target and join; the effect must still be applied at each call.
#[test]
fn v12_discard() {
    case("v12_discard")
        .file("v12_discard.rs", include_str!("fixtures/rules/v12_discard.rs"))
        .step(run(A, "v12_discard.rs").succeeds().counts(4, 0).coverage(&[]))
        .step(run(B, "v12_discard.rs").succeeds().counts(4, 0).coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("first", "shared_scalar_return_instrumented"),
            ("read", "local_frame_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
        ]))
        .step(
            run(C, "v12_discard.rs")
                .fails()
                .counts(3, 1)
                .errors(&[
                    ("loan check: shared borrow must be permitted", "v12_discard.rs:19:5", "f(&x)"),
                    ("loan check: shared borrow must be permitted", "v12_discard.rs:21:5", "g(&x)"),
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

/// A generic function item instantiated at u32 (the target is recorded without its
/// type arguments): positive read, then a stale read in a second function.
#[test]
fn v14_generic() {
    case("v14_generic")
        .file("v14_generic.rs", include_str!("fixtures/rules/v14_generic.rs"))
        .step(run(A, "v14_generic.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("cannot assign to `x` because it is borrowed", "v14_generic.rs:22:5", "x = 2"),
        ])
        .coverage(&[]))
        .step(run(B, "v14_generic.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: a trait method or generic function coerced to a function pointer of type `fn(&T) -> &T` has no rec", "v14_generic.rs:13:31", "ident::<u32>"),
            ("loan check: a trait method or generic function coerced to a function pointer of type `fn(&T) -> &T` has no rec", "v14_generic.rs:20:31", "ident::<u32>"),
        ])
        .coverage(&[]))
        .check();
}

/// A stale read in the condition of a join that is bound to a local before the call (undefined behavior).
#[test]
fn v15d_bound_callee_stale() {
    case("v15d_bound_callee_stale")
        .file(
            "v15d_bound_callee_stale.rs",
            include_str!("fixtures/rules/v15d_bound_callee_stale.rs"),
        )
        .step(
            run(A, "v15d_bound_callee_stale.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `y` because it is borrowed",
                    "v15d_bound_callee_stale.rs:20:5",
                    "y = 2",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "v15d_bound_callee_stale.rs")
                .fails()
                .counts(3, 1)
                .errors(&[(
                    "loan check: read must be permitted",
                    "v15d_bound_callee_stale.rs:21:34",
                    "*ry",
                )])
                .coverage(&[
                    ("SEVEN", "value_callee_preserves_monitor"),
                    ("first", "shared_scalar_return_instrumented"),
                    ("read", "local_frame_instrumented"),
                    ("second_static", "shared_static_return_instrumented"),
                ]),
        )
        .check();
}

/// Inline cast callees whose evaluation reads a stale reference (undefined behavior), three shapes.
#[test]
fn v18a_inline_cast_if_stale() {
    case("v18a_inline_cast_if_stale")
        .file(
            "v18a_inline_cast_if_stale.rs",
            include_str!("fixtures/rules/v18a_inline_cast_if_stale.rs"),
        )
        .step(
            run(A, "v18a_inline_cast_if_stale.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `y` because it is borrowed",
                    "v18a_inline_cast_if_stale.rs:19:5",
                    "y = 2",
                )])
                .coverage(&[]),
        )
        .step(run(B, "v18a_inline_cast_if_stale.rs").fails()
        .counts(3, 1)
        .errors(&[
            ("loan check: read must be permitted", "v18a_inline_cast_if_stale.rs:20:17", "*ry"),
        ]).coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("first", "shared_scalar_return_instrumented"),
            ("read_cast_if", "local_frame_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
        ]))
        .variant("v18a_inline_cast_if_stale.rs", "live.rs", &[("y = 2;", "")])
        .step(run(B, "live.rs").succeeds().counts(4, 0)
            .coverage(&[
                ("SEVEN", "value_callee_preserves_monitor"),
                ("first", "shared_scalar_return_instrumented"),
                ("read_cast_if", "local_frame_instrumented"),
                ("second_static", "shared_static_return_instrumented"),
            ]))
        .check();
}

/// A single-target inline callee (both branches the same target) whose condition reads a stale reference (undefined behavior).
#[test]
fn v18d_inline_single_stale() {
    case("v18d_inline_single_stale")
        .file(
            "v18d_inline_single_stale.rs",
            include_str!("fixtures/rules/v18d_inline_single_stale.rs"),
        )
        .step(
            run(A, "v18d_inline_single_stale.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `y` because it is borrowed",
                    "v18d_inline_single_stale.rs:19:5",
                    "y = 2",
                )])
                .coverage(&[]),
        )
        .step(run(B, "v18d_inline_single_stale.rs").fails()
        .counts(3, 1)
        .errors(&[
            ("loan check: read must be permitted", "v18d_inline_single_stale.rs:20:17", "*ry"),
        ]).coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("first", "shared_scalar_return_instrumented"),
            ("read_single", "local_frame_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
        ]))
        .variant("v18d_inline_single_stale.rs", "live.rs", &[("y = 2;", "")])
        .step(run(B, "live.rs").succeeds().counts(4, 0)
            .coverage(&[
                ("SEVEN", "value_callee_preserves_monitor"),
                ("first", "shared_scalar_return_instrumented"),
                ("read_single", "local_frame_instrumented"),
                ("second_static", "shared_static_return_instrumented"),
            ]))
        .check();
}

/// An inline joined callee whose condition writes y while ry is live; the later *ry is undefined behavior. The bound neighbor v18g_bound_write_cond.rs must be rejected too.
#[test]
fn v18f_inline_write_cond() {
    case("v18f_inline_write_cond")
        .file("v18f_inline_write_cond.rs", include_str!("fixtures/rules/v18f_inline_write_cond.rs"))
        .step(
            run(A, "v18f_inline_write_cond.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `y` because it is borrowed",
                    "v18f_inline_write_cond.rs:19:19",
                    "y = 2",
                )])
                .coverage(&[]),
        )
        .step(run(B, "v18f_inline_write_cond.rs").fails()
        .counts(3, 1)
        .errors(&[
            ("loan check: read must be permitted", "v18f_inline_write_cond.rs:20:13", "*ry"),
        ]).coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("first", "shared_scalar_return_instrumented"),
            ("read_write_cond", "local_frame_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
        ]))
        .variant("v18f_inline_write_cond.rs", "live.rs", &[("y = 2;", "")])
        .step(run(B, "live.rs").succeeds().counts(4, 0)
            .coverage(&[
                ("SEVEN", "value_callee_preserves_monitor"),
                ("first", "shared_scalar_return_instrumented"),
                ("read_write_cond", "local_frame_instrumented"),
                ("second_static", "shared_static_return_instrumented"),
            ]))
        .check();
}

/// Bound neighbor of v18f_inline_write_cond.rs: the same join bound to a local first.
#[test]
fn v18g_bound_write_cond() {
    case("v18g_bound_write_cond")
        .file("v18g_bound_write_cond.rs", include_str!("fixtures/rules/v18g_bound_write_cond.rs"))
        .step(
            run(A, "v18g_bound_write_cond.rs")
                .fails()
                .counts(0, 0)
                .errors(&[(
                    "cannot assign to `y` because it is borrowed",
                    "v18g_bound_write_cond.rs:19:36",
                    "y = 2",
                )])
                .coverage(&[]),
        )
        .step(
            run(B, "v18g_bound_write_cond.rs")
                .fails()
                .counts(3, 1)
                .errors(&[(
                    "loan check: read must be permitted",
                    "v18g_bound_write_cond.rs:21:13",
                    "*ry",
                )])
                .coverage(&[
                    ("SEVEN", "value_callee_preserves_monitor"),
                    ("first", "shared_scalar_return_instrumented"),
                    ("read_write_cond", "local_frame_instrumented"),
                    ("second_static", "shared_static_return_instrumented"),
                ]),
        )
        .check();
}

/// A dangling provider reaches the opaque consumer through a borrow of a pointer local.
/// Expected: rejected at the conversion of `dangle`. The program is undefined behavior
/// (dangling reference).
#[test]
fn p01_borrow_dangle() {
    case("p01_borrow_dangle")
        .file("p01_borrow_dangle.rs", include_str!("fixtures/rules/p01_borrow_dangle.rs"))
        .step(run(A, "p01_borrow_dangle.rs")
        .fails()
        .counts(0, 0)
        .errors(&[
            ("cannot return reference to local variable `y`", "p01_borrow_dangle.rs:11:5", "&y"),
        ])
        .coverage(&[]))
        .step(run(B, "p01_borrow_dangle.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: `p01_borrow_dangle::dangle` is converted to a function pointer whose type has a callback interface", "p01_borrow_dangle.rs:23:31", "dangle"),
        ])
        .coverage(&[]))
        .check();
}

/// The borrowed pointer is dereferenced into a second local before it reaches `apply`.
/// Expected: rejected at the conversion.
#[test]
fn p02_borrow_deref_copy() {
    case("p02_borrow_deref_copy")
        .file("p02_borrow_deref_copy.rs", include_str!("fixtures/rules/p02_borrow_deref_copy.rs"))
        .step(run(A, "p02_borrow_deref_copy.rs")
        .succeeds()
        .counts(2, 0)
        .coverage(&[]))
        .step(run(B, "p02_borrow_deref_copy.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: `p02_borrow_deref_copy::trusted` is converted to a function pointer whose type has a callback inte", "p02_borrow_deref_copy.rs:21:31", "trusted"),
        ])
        .coverage(&[]))
        .check();
}

/// A plain pointer local is borrowed and the borrow is dereferenced into `apply`. Expected: rejected at the conversion of `trusted`.
#[test]
fn w04l_escape_borrow() {
    case("w04l_escape_borrow")
        .file("w04l_escape_borrow.rs", include_str!("fixtures/rules/w04l_escape_borrow.rs"))
        .step(run(A, "w04l_escape_borrow.rs")
        .succeeds()
        .counts(3, 0)
        .coverage(&[]))
        .step(run(B, "w04l_escape_borrow.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: `w04l_escape_borrow::trusted` is converted to a function pointer whose type has a callback interfa", "w04l_escape_borrow.rs:25:31", "trusted"),
        ])
        .coverage(&[]))
        .check();
}

/// Positive neighbor of the escape cases, with the proved provider `first` in every
/// escape position. Expected: verifies; each conversion carries a refinement assertion
/// (or the position is unsupported, recorded as measured).
#[test]
fn w04p_escape_positive() {
    case("w04p_escape_positive")
        .file("w04p_escape_positive.rs", include_str!("fixtures/rules/w04p_escape_positive.rs"))
        .step(run(A, "w04p_escape_positive.rs")
        .succeeds()
        .counts(13, 0)
        .coverage(&[]))
        .step(run(B, "w04p_escape_positive.rs")
        .succeeds()
        .counts(13, 0)
        .coverage(&[
            ("apply", "shared_frame_body_instrumented"),
            ("first", "shared_scalar_return_instrumented"),
            ("get", "value_callee_preserves_monitor"),
            ("id", "scalar_identity"),
            ("u_block", "local_frame_instrumented"),
            ("u_borrow", "local_frame_instrumented"),
            ("u_cast", "local_frame_instrumented"),
            ("u_generic", "local_frame_instrumented"),
            ("u_match", "local_frame_instrumented"),
            ("u_reassign", "local_frame_instrumented"),
            ("u_return", "local_frame_instrumented"),
            ("u_struct", "local_frame_instrumented"),
            ("u_tuple", "local_frame_instrumented"),
        ])
        .sst(
            "u_borrow",
            &[
                "loan check: the conversion of `w04p_escape_positive::first` must refine the callback interface of the pointer type",
                "loan check: allocation must be permitted",
                "loan check: allocation must be permitted",
                "loan check: shared borrow must be permitted",
                "loan check: read must be permitted",
                "loan check: shared borrow must be permitted",
                "loan check: shared borrow must be permitted",
                "loan check: the call needs a live argument and a fresh activation for its internal loans",
                "loan check: deallocation must be permitted",
                "loan check: deallocation must be permitted",
            ],
            &[
                "access_ok",
                "scalar_frame_post",
                "shared_callback_refinement",
                "shared_frame_entry",
            ],
        ))
        .check();
}

/// Positive neighbor of x03_extbody_getter.rs: the getter is verified and returns the
/// proved provider `first`; the conversion is in return position and must prove refinement
/// there. Expected: accepted, with one refinement assertion in `get`.
#[test]
fn x04_checked_getter() {
    case("x04_checked_getter")
        .file("x04_checked_getter.rs", include_str!("fixtures/rules/x04_checked_getter.rs"))
        .step(run(A, "x04_checked_getter.rs")
        .succeeds()
        .counts(4, 0)
        .coverage(&[]))
        .step(run(B, "x04_checked_getter.rs")
        .succeeds()
        .counts(4, 0)
        .coverage(&[
            ("apply", "shared_frame_body_instrumented"),
            ("first", "shared_scalar_return_instrumented"),
            ("get", "value_callee_preserves_monitor"),
            ("uses", "local_frame_instrumented"),
        ])
        .callback_result("uses", "x04_checked_getter::get", "checked_callback_result")
        .sst(
            "get",
            &[
                "loan check: the conversion of `x04_checked_getter::first` must refine the callback interface of the pointer type",
                "loan check: this call must preserve its incoming monitor",
            ],
            &[
                "shared_callback_refinement",
            ],
        ))
        .check();
}

/// A non-capturing closure coerced to the interface pointer type at the call of the
/// opaque consumer. Expected: rejected under --check-loans.
#[test]
fn v6_closure() {
    case("v6_closure")
        .file("v6_closure.rs", include_str!("fixtures/rules/v6_closure.rs"))
        .step(run(A, "v6_closure.rs")
        .succeeds()
        .counts(2, 0)
        .coverage(&[]))
        .step(run(B, "v6_closure.rs")
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: a closure coerced to a function pointer of type `fn(&T) -> &T` has no conversion proof for the poi", "v6_closure.rs:16:20", "|y| y"),
        ])
        .coverage(&[]))
        .check();
}

/// p1a_twice_alone.rs with #[verifier::rlimit(300)] on the consumer.
#[test]
fn p1b_twice_rlimit() {
    case("p1b_twice_rlimit")
        .file("p1b_twice_rlimit.rs", include_str!("fixtures/rules/p1b_twice_rlimit.rs"))
        .step(run(A, "p1b_twice_rlimit.rs").succeeds().counts(3, 0).coverage(&[]))
        .step(run(B, "p1b_twice_rlimit.rs").succeeds().counts(3, 0).coverage(&[
            ("apply_twice", "shared_frame_body_instrumented"),
            ("first", "shared_scalar_return_instrumented"),
            ("uses", "local_frame_instrumented"),
        ]))
        .check();
}
