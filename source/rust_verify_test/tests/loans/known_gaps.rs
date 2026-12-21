//! Historical target outcomes. Run with `-- --ignored` and inspect coverage before promotion.

use crate::harness::*;

/// A pointer whose target has no proved loan effect reaches the opaque consumer as the
/// result of a call, not through a conversion in the checked body: the conversion happens
/// inside an external_body getter. Intended: rejected, because the target set of the value
/// is not established by a checked construction (closed world; requirements 9 and 19).
/// The program is undefined behavior at the retag of the callback result in apply.
#[test]
#[ignore = "known gap: first missing compiler rule: a pointer value from unchecked code is trusted"]
fn gap_x03_extbody_getter() {
    case("gap_x03_extbody_getter")
        .file("x03_extbody_getter.rs", include_str!("fixtures/rules/x03_extbody_getter.rs"))
        .step(run(B, "x03_extbody_getter.rs").fails())
        .check();
}

/// Join correlation: the write happens only when the static target was selected, so the program is safe at run time. It verifies only if the selector-outcome correlation is kept (requirement 9).
#[test]
#[ignore = "known gap: open requirement 3: joins do not keep the selector"]
fn gap_v06_join_correlated() {
    case("gap_v06_join_correlated")
        .file("v06_join_correlated.rs", include_str!("fixtures/rules/v06_join_correlated.rs"))
        .step(run(B, "v06_join_correlated.rs").succeeds())
        .check();
}

/// As w02c_write_live_unused.rs, with a direct call of the static-returning provider.
/// No undefined behavior: the result points to SEVEN.
#[test]
#[ignore = "known gap: open requirement 6: static outcome rejects a safe write"]
fn gap_w02f_direct_static_write() {
    case("gap_w02f_direct_static_write")
        .file(
            "w02f_direct_static_write.rs",
            include_str!("fixtures/rules/w02f_direct_static_write.rs"),
        )
        .step(run(B, "w02f_direct_static_write.rs").succeeds())
        .check();
}

/// The write through m happens while the callback result is live, but the result is
/// never used again. No undefined behavior under Tree Borrows (the write only disables
/// the result's tag).
#[test]
#[ignore = "known gap: open requirement 6: static outcome rejects a safe write"]
fn gap_w02c_write_live_unused() {
    case("gap_w02c_write_live_unused")
        .file("w02c_write_live_unused.rs", include_str!("fixtures/rules/w02c_write_live_unused.rs"))
        .step(run(B, "w02c_write_live_unused.rs").succeeds())
        .check();
}

/// A consumer that discards the callback's result.
#[test]
#[ignore = "known gap: open requirement 7: a discarded result is not lowered"]
fn gap_p2_discard_alone() {
    case("gap_p2_discard_alone")
        .file("p2_discard_alone.rs", include_str!("fixtures/rules/p2_discard_alone.rs"))
        .step(run(B, "p2_discard_alone.rs").coverage_not("apply_discard", "unsupported_body"))
        .check();
}

/// A consumer that calls the callback twice, with the default solver limits.
#[test]
#[ignore = "known gap: solver limit: two interface calls exceed the scaled rlimit"]
fn gap_p1a_twice_alone() {
    case("gap_p1a_twice_alone")
        .file("p1a_twice_alone.rs", include_str!("fixtures/rules/p1a_twice_alone.rs"))
        .step(run(B, "p1a_twice_alone.rs").succeeds())
        .check();
}

/// Opaque callback, one crate: `apply` is verified once from the callback interface of
/// its pointer type, and the read at `*r` is justified by that interface, not by the
/// providers' bodies. `uses` passes `first`, `second_static` and a runtime-selected
/// pointer. Mode C drops the returned tag; `apply` then fails with loan-check errors only.
#[test]
#[ignore = "known gap: open requirement 5: no exported effect for frame bodies such as apply"]
fn gap_apply_opaque_v2() {
    case("gap_apply_opaque_v2")
        .file("apply_opaque_v2.rs", include_str!("fixtures/acceptance/apply_opaque_v2.rs"))
        .step(run(B, "apply_opaque_v2.rs").coverage_not("uses", "missing_call_contract"))
        .check();
}

/// composed/pointer_loop.rs: a reference returned through a function pointer and read in a
/// loop. rustc accepts the safe function and Miri reports no UB. After the direct call
/// `first(&a)` the same loop verifies. Intended: mode L verifies the file.
#[test]
#[ignore = "known gap: a reference returned through a function pointer loses its loan in a loop"]
fn gap_composed_pointer_loop() {
    case("gap_composed_pointer_loop")
        .file("pointer_loop.rs", include_str!("fixtures/composed/pointer_loop.rs"))
        .step(run(L, "pointer_loop.rs").succeeds())
        .check();
}
