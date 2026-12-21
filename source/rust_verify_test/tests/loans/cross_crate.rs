//! Multi-crate cases: each step runs in the same directory, so a later step imports the
//! crates that earlier steps exported.

use crate::harness::*;

/// The cross-crate chain: providers are proved and exported (mode L); `apply` is verified
/// in its own crate against the callback interface (modes B and C) and exported; the
/// caller imports both and is verified in modes A and B without either body.
#[test]
fn chain() {
    case("chain")
        .file("providers.rs", include_str!("fixtures/cross_crate/providers.rs"))
        .file("apply_lib_v2.rs", include_str!("fixtures/cross_crate/apply_lib_v2.rs"))
        .file("caller_v2.rs", include_str!("fixtures/cross_crate/caller_v2.rs"))
        .step(run(L, "providers.rs").lib().export()
        .succeeds()
        .counts(3, 0)
        .coverage(&[
            ("SEVEN", "value_callee_preserves_monitor"),
            ("first", "shared_scalar_return_instrumented"),
            ("second_static", "shared_static_return_instrumented"),
        ]))
        .step(run(B, "apply_lib_v2.rs").crate_name("apply_lib").lib()
        .succeeds()
        .counts(1, 0)
        .coverage(&[
            ("apply", "shared_frame_body_instrumented"),
        ]))
        .step(run(C, "apply_lib_v2.rs").crate_name("apply_lib").lib()
        .fails()
        .counts(0, 1)
        .errors(&[
            ("loan check: shared borrow must be permitted", "apply_lib_v2.rs:11:13", "f(x)"),
            ("loan check: the callee must establish its monitor postcondition", "apply_lib_v2.rs:10:1", "{"),
        ])
        .coverage(&[
            ("apply", "shared_frame_body_instrumented"),
        ]))
        .step(run(L, "apply_lib_v2.rs").crate_name("apply_lib").lib().export()
        .succeeds()
        .counts(1, 0)
        .coverage(&[
            ("apply", "shared_frame_body_instrumented"),
        ]))
        .step(run(A, "caller_v2.rs").deps(&["providers", "apply_lib"])
        .succeeds()
        .counts(1, 0)
        .coverage(&[]))
        .step(run(B, "caller_v2.rs").deps(&["providers", "apply_lib"])
        .succeeds()
        .counts(1, 0)
        .coverage(&[
            ("uses", "local_frame_instrumented"),
        ])
        .sst(
            "uses",
            &[
                "loan check: the conversion of `providers::first` must refine the callback interface of the pointer type",
                "loan check: the conversion of `providers::second_static` must refine the callback interface of the pointer type",
                "loan check: the conversion of `providers::first` must refine the callback interface of the pointer type",
                "loan check: the conversion of `providers::second_static` must refine the callback interface of the pointer type",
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
        .check();
}

/// The chain with the provider crate compiled without --check-loans: its providers carry
/// no exported loan effect, so the caller's conversions to the interface type must fail.
#[test]
fn unchecked_provider() {
    case("unchecked_provider")
        .file("providers.rs", include_str!("fixtures/cross_crate/providers.rs"))
        .file("apply_lib_v2.rs", include_str!("fixtures/cross_crate/apply_lib_v2.rs"))
        .file("caller_v2.rs", include_str!("fixtures/cross_crate/caller_v2.rs"))
        .step(run(A, "providers.rs").lib().export()
        .succeeds()
        .counts(3, 0)
        .coverage(&[]))
        .step(run(L, "apply_lib_v2.rs").crate_name("apply_lib").lib().export()
        .succeeds()
        .counts(1, 0)
        .coverage(&[
            ("apply", "shared_frame_body_instrumented"),
        ]))
        .step(run(B, "caller_v2.rs").deps(&["providers", "apply_lib"])
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: `providers::first` is converted to a function pointer whose type has a callback interface, and the", "caller_v2.rs:10:31", "providers::first"),
        ])
        .coverage(&[]))
        .check();
}

/// Cross-crate escape through a borrow: the caller passes a dereferenced borrow of a
/// pointer local holding an imported external_body provider; rejected at the conversion.
#[test]
fn caller_borrow() {
    case("caller_borrow")
        .file("providers_trusted.rs", include_str!("fixtures/cross_crate/providers_trusted.rs"))
        .file("apply_lib_v2.rs", include_str!("fixtures/cross_crate/apply_lib_v2.rs"))
        .file("caller_borrow.rs", include_str!("fixtures/cross_crate/caller_borrow.rs"))
        .step(run(L, "providers_trusted.rs").crate_name("providers").lib().export()
        .succeeds()
        .counts(1, 0)
        .coverage(&[
            ("first", "shared_scalar_return_instrumented"),
        ]))
        .step(run(L, "apply_lib_v2.rs").crate_name("apply_lib").lib().export()
        .succeeds()
        .counts(1, 0)
        .coverage(&[
            ("apply", "shared_frame_body_instrumented"),
        ]))
        .step(run(A, "caller_borrow.rs").deps(&["providers", "apply_lib"])
        .succeeds()
        .counts(1, 0)
        .coverage(&[]))
        .step(run(B, "caller_borrow.rs").deps(&["providers", "apply_lib"])
        .fails()
        .no_counts()
        .errors(&[
            ("loan check: `providers::trusted` is converted to a function pointer whose type has a callback interface, and t", "caller_borrow.rs:10:31", "providers::trusted"),
        ])
        .coverage(&[]))
        .check();
}

/// Import the residual, forward the dependency and check its local use.
/// Lifetime checking rejects the invocation. The monitor detects the stale read.
#[test]
fn residual_callers() {
    case("residual_callers")
        .file("provider.rs", include_str!("fixtures/cross_crate/provider.rs"))
        .file("caller_stale.rs", include_str!("fixtures/cross_crate/caller_stale.rs"))
        .file("caller_sound.rs", include_str!("fixtures/cross_crate/caller_sound.rs"))
        .step(run(L, "provider.rs").lib().export()
        .succeeds()
        .counts(3, 0)
        .coverage(&[
            ("first", "shared_scalar_return_instrumented"),
            ("lifetime_translator", "shared_projection_instrumented"),
            ("second", "shared_static_return_instrumented"),
        ]))
        .step(run(A, "caller_sound.rs").deps(&["provider"])
        .succeeds()
        .counts(1, 0)
        .coverage(&[]))
        .step(run(B, "caller_sound.rs").deps(&["provider"])
        .succeeds()
        .counts(1, 0)
        .coverage(&[
            ("choose", "local_frame_instrumented"),
        ]))
        .step(run(A, "caller_stale.rs").deps(&["provider"])
        .fails()
        .counts(0, 0)
        .errors(&[
            ("lifetime may not live long enough", "caller_stale.rs:15:5", "f(&&(), x)"),
        ])
        .coverage(&[]))
        .step(run(B, "caller_stale.rs").deps(&["provider"])
        .call("expand", "forwarded_dependency", 1, &[(1, 0)])
        .call("stale", "bounded_local_use", 0, &[(0, 0)])
        .fails()
        .counts(1, 1)
        .errors(&[
            ("loan check: read must be permitted", "caller_stale.rs:22:5", "*r"),
        ])
        .coverage(&[
            ("expand", "shared_projection_instrumented"),
            ("stale", "local_frame_instrumented"),
        ]))
        .variant("caller_stale.rs", "live.rs", &[("x = 2;", "")])
        .step(run(B, "live.rs").deps(&["provider"]).succeeds().counts(2, 0)
            .call("expand", "forwarded_dependency", 1, &[(1, 0)])
            .call("stale", "bounded_local_use", 0, &[(0, 0)])
            .coverage(&[
                ("expand", "shared_projection_instrumented"),
                ("stale", "local_frame_instrumented"),
            ]))
        .check();
}
