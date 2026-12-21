//! Check both the verdict and the presence of the tagged payload in SST.
//! The old separate shadow locals alone give the same verdict on these cases.
use crate::harness::*;

#[test]
fn locals() {
    let file = "locals.rs";
    case("reference_value_locals")
        .file(file, include_str!("fixtures/reference_values/locals.rs"))
        .step(run(A, file).succeeds().counts(2, 0).coverage(&[]))
        .step(
            run(L, file)
                .succeeds()
                .counts(2, 0)
                .wrapped("update", &["parent", "child"])
                .wrapped("copy", &["shared", "alias"])
                .coverage(&[
                    ("copy", "local_frame_instrumented"),
                    ("update", "local_frame_instrumented"),
                ]),
        )
        .step(
            run(B, file)
                .args(&["--cfg", "negative"])
                .fails()
                .counts(2, 1)
                .wrapped("stale_copy", &["shared", "alias"])
                .errors(&[("loan check: read must be permitted", "locals.rs:34:5", "*alias")]),
        )
        .check();
}

#[test]
fn replace_field() {
    let file = "stored.rs";
    let checked = || {
        run(B, file)
            .wrapped("replace", &["stored"])
            .coverage(&[("replace", "local_frame_instrumented")])
    };
    case("reference_value_stored")
        .file(file, include_str!("fixtures/reference_values/stored.rs"))
        .step(checked().succeeds().counts(1, 0))
        .step(checked().args(&["--cfg", "negative"]).fails().counts(0, 1).errors(&[(
            "loan check: read must be permitted",
            "stored.rs:20:5",
            "*holder.r",
        )]))
        .check();
}

#[test]
fn raw_qualifiers() {
    let client = |mode| {
        run(mode, "raw_client.rs")
            .deps(&["raw"])
            .coverage(&[("round_trip", "pointer_flow_instrumented")])
    };
    case("reference_value_raw")
        .file("raw.rs", include_str!("fixtures/reference_values/raw.rs"))
        .file("raw_client.rs", include_str!("fixtures/reference_values/raw_client.rs"))
        .step(
            run(L, "raw.rs")
                .lib()
                .export()
                .succeeds()
                .counts(2, 0)
                .wrapped("freeze", &["transfer"])
                .wrapped("thaw", &["transfer"])
                .coverage(&[
                    ("freeze", "pointer_flow_instrumented"),
                    ("thaw", "pointer_flow_instrumented"),
                ]),
        )
        .step(client(B).succeeds().counts(1, 0))
        .step(client(C).fails().counts(0, 1).errors(&[(
            "loan check: a returned pointer must preserve its source",
            "raw_client.rs:7:5",
            "raw::thaw(q)",
        )]))
        .check();
}

#[test]
fn variants() {
    let file = "variants.rs";
    let checked = || {
        run(B, file)
            .wrapped("present", &["variant"])
            .wrapped("absent", &["variant"])
            .wrapped("nested", &["variant"])
            .coverage(&[
                ("present", "local_frame_instrumented"),
                ("absent", "local_frame_instrumented"),
                ("nested", "local_frame_instrumented"),
            ])
    };
    case("reference_value_variants")
        .file(file, include_str!("fixtures/reference_values/variants.rs"))
        .step(checked().succeeds().counts(3, 0))
        .step(checked().args(&["--cfg", "negative"]).fails().counts(1, 2).errors(&[
            ("loan check: mutable borrow must be permitted", "variants.rs:13:14", "r"),
            ("loan check: mutable borrow must be permitted", "variants.rs:42:29", "r"),
        ]))
        .check();
}

#[test]
fn geometry() {
    let file = "geometry.rs";
    let checked = || {
        run(B, file)
            .wrapped("nested", &["rows", "row", "cell"])
            .wrapped("mutable", &["s"])
            .wrapped("slice", &["s"])
            .wrapped("zst", &["s"])
            .coverage(&[
                ("mutable", "local_frame_instrumented"),
                ("slice", "local_frame_instrumented"),
                ("nested", "local_frame_instrumented"),
                ("zst", "local_frame_instrumented"),
            ])
    };
    case("reference_value_geometry")
        .file(file, include_str!("fixtures/reference_values/geometry.rs"))
        .step(checked().succeeds().counts(4, 0))
        .step(checked().args(&["--cfg", "negative"]).fails().counts(2, 2).errors(&[
            ("assertion failed", "geometry.rs:19:12", "loans::extent(row)"),
            ("assertion failed", "geometry.rs:31:12", "s.len()"),
        ]))
        .check();
}

#[test]
fn equality_and_prophecy() {
    let file = "references.rs";
    let checked = || {
        run(B, file)
            .wrapped("old_and_final", &["y"])
            .wrapped("swap_target", &["r", "saved"])
            .coverage(&[
                ("swap_target", "local_frame_instrumented"),
                ("old_and_final", "mutable_frame_body_instrumented"),
            ])
    };
    case("reference_value_equality")
        .file(file, include_str!("fixtures/reference_values/references.rs"))
        .step(checked().succeeds().counts(2, 0))
        .step(checked().args(&["--cfg", "negative"]).fails().counts(1, 1).errors(&[(
            "loan check: read must be permitted",
            "references.rs:18:5",
            "*r",
        )]))
        .check();
}
