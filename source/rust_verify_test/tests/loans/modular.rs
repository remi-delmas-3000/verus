//! Stage 2. A selected caller may consume an independently verified direct
//! effect, even when its own crate is only partially checked.
use crate::harness::*;

fn files(name: &'static str) -> Case {
    case(name)
        .file("provider.rs", include_str!("fixtures/modular/provider.rs"))
        .file("client.rs", include_str!("fixtures/modular/client.rs"))
}

fn selected(name: &'static str) -> Step {
    run(B, "client.rs").deps(&["provider"]).args(&["--verify-root", "--verify-function", name])
}

fn verified_provider() -> Step {
    run(L, "provider.rs").lib().export().succeeds().counts(7, 0).coverage(&[
        ("identity", "shared_scalar_return_instrumented"),
        ("constant", "shared_static_return_instrumented"),
        ("keep", "parameter_return_instrumented"),
        ("keep_write", "parameter_return_instrumented"),
        ("inspect", "mutable_scalar_callee_instrumented"),
        ("replace", "mutable_scalar_callee_instrumented"),
        ("project", "shared_projection_instrumented"),
    ])
}

fn client(name: &'static str) -> Step {
    selected(name).coverage(&[
        ("after_release", "local_frame_instrumented"),
        ("during_call", "local_frame_instrumented"),
        ("independent", "local_frame_instrumented"),
        ("live", "local_frame_instrumented"),
        ("stale", "local_frame_instrumented"),
    ])
}

// Equal values do not determine origin. Only the static result survives
// writing x. The other pair differs in whether the protector is still live.
#[test]
fn direct_effects() {
    files("modular_direct_effects")
        .step(verified_provider())
        .step(client("live").succeeds().counts(1, 0))
        .step(client("independent").succeeds().counts(1, 0))
        .step(client("stale").fails().counts(0, 1).errors(&[
            ("loan check: read must be permitted", "client.rs:21:5", "*r"),
        ]))
        .step(client("after_release").succeeds().counts(1, 0))
        .step(client("during_call").fails().counts(0, 1).errors(&[
            ("loan check: the caller must establish the protected arguments and ordered accesses",
                "client.rs:33:13", "provider::keep_write(&mut x, &x)"),
            ("loan check: write must be permitted", "client.rs:34:5", "*r"),
        ]))
        .check();
}

// Same source, ordinary ensures and rlib, but no verified monitor export.
// Other unselected callers have missing dependencies too. Only live is diagnosed.
#[test]
fn missing_effect() {
    files("modular_missing_effect")
        .step(run(A, "provider.rs").lib().export().succeeds().counts(7, 0).coverage(&[]))
        .step(selected("live").fails().no_counts().errors(&[(
            "loan check: incomplete verification: no verified loan effect for `provider::identity`",
            "client.rs:6:13",
            "provider::identity(&x)",
        )]))
        .check();
}

// The local helpers are outside the selection. Do not silently accept
// either caller. The imported equivalents above check both actual verdicts.
#[test]
fn selected_protector_end() {
    let select = |name| {
        run(B, "protector_end.rs")
            .args(&["--cfg", "rustc_rejects", "--verify-root", "--verify-function", name])
            .fails()
            .no_counts()
    };
    case("modular_selected_protector_end")
        .file("protector_end.rs", include_str!("fixtures/composed/protector_end.rs"))
        .step(select("ok_write_after_return").errors(&[
            ("loan check: incomplete verification: no verified loan effect for `protector_end::keep`",
                "protector_end.rs:36:13", "keep(&mut x, &x)"),
        ]))
        .step(select("ub_write_during_call").errors(&[
            ("loan check: incomplete verification: no verified loan effect for `protector_end::keep_write`",
                "protector_end.rs:44:13", "keep_write(&mut x, &x)"),
        ]))
        .check();
}

#[test]
fn declared_origin() {
    case("modular_declared_origin")
        .file("origin.rs", include_str!("fixtures/modular/origin.rs"))
        .step(
            run(L, "origin.rs")
                .lib()
                .succeeds()
                .counts(1, 0)
                .coverage(&[("claimed", "shared_scalar_return_instrumented")]),
        )
        .step(run(L, "origin.rs").lib().args(&["--cfg", "wrong"]).fails().no_counts().errors(&[(
            "loan check: returns_argument requires the input origin",
            "origin.rs:5:1",
            "pub fn claimed",
        )]))
        .check();
}

// Keep the wrapper and client in separate crates. -L resolves the wrapper's
// transitive dependency on the provider rlib in the isolated test directory.
#[test]
fn composition() {
    files("modular_composition")
        .file("wrapper.rs", include_str!("fixtures/modular/wrapper.rs"))
        .file("composition.rs", include_str!("fixtures/modular/composition.rs"))
        .step(verified_provider())
        .step(
            run(L, "wrapper.rs")
                .lib()
                .deps(&["provider"])
                .export()
                .succeeds()
                .counts(1, 0)
                .coverage(&[("forward", "shared_projection_instrumented")]),
        )
        .step(
            run(B, "composition.rs")
                .deps(&["provider", "wrapper"])
                .args(&["-L", "dependency=."])
                .fails()
                .counts(2, 2)
                .errors(&[
                    ("loan check: read must be permitted", "composition.rs:17:5", "*r"),
                    ("loan check: read must be permitted", "composition.rs:31:5", "*r"),
                ])
                .coverage(&[
                    ("repeated", "local_frame_instrumented"),
                    ("stale_forward", "local_frame_instrumented"),
                    ("discarded_read", "local_frame_instrumented"),
                    ("discarded", "local_frame_instrumented"),
                ]),
        )
        .check();
}
