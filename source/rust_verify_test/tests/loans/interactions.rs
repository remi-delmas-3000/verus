//! Interaction tests. Keep the positive and negative controls together.
//! Each additional process distinguishes a different verification rule.
use crate::harness::*;

#[test]
fn simultaneous_bounds() {
    let file = "two_bounds.rs";
    case("simultaneous_bounds")
        .file(file, include_str!("fixtures/interactions/two_bounds.rs"))
        .step(run(B, file).succeeds().counts(2, 0).coverage(&[
            ("project", "shared_projection_instrumented"),
            ("caller", "shared_group_frame_instrumented"),
        ]).call("caller", "static_input", 3, &[(3, 0), (2, 1)]))
        .step(run(B, file).args(&["--cfg", "short_left"]).fails().no_counts().errors(&[
            ("loan check: argument 3 cannot establish `for<'a> 'a: 'static`", "two_bounds.rs:24:29", "g(&&(), &&(), r, &x)"),
        ]))
        .step(run(B, file).args(&["--cfg", "short_right"]).fails().no_counts().errors(&[
            ("loan check: argument 2 cannot establish `for<'b> 'b: 'static`", "two_bounds.rs:26:29", "g(&&(), &&(), &x, l)"),
        ]))
        .check();
}

#[test]
fn nested_binders() {
    let file = "nested_binders.rs";
    case("nested_binders")
        .file(file, include_str!("fixtures/interactions/nested_binders.rs"))
        .step(run(B, file).succeeds().counts(3, 0).coverage(&[
            ("forward", "shared_projection_instrumented"),
            ("identity", "shared_scalar_return_instrumented"),
            ("caller", "shared_frame_body_instrumented"),
        ]).call("caller", "static_input", 1, &[(1, 0)]))
        .check();
}

#[test]
fn forwarded_demand() {
    let file = "forwarded.rs";
    case("forwarded_demand")
        .file(file, include_str!("fixtures/interactions/forwarded.rs"))
        .step(run(B, file).succeeds().counts(4, 0).coverage(&[
            ("extract", "shared_projection_instrumented"),
            ("forward", "shared_projection_instrumented"),
            ("demands_static", "shared_scalar_callee_instrumented"),
            ("caller", "local_frame_instrumented"),
        ]).call("forward", "forwarded_dependency", 1, &[(1, 0)])
            .call("caller", "bounded_local_use", 0, &[(0, 0)]))
        .step(run(B, file).args(&["--cfg", "escapes"]).fails().no_counts().errors(&[
            ("loan check: a locally shortened result can escape", "forwarded.rs:20:22", "borrowed"),
        ]))
        .check();
}

#[test]
fn last_iteration() {
    let file = "loop_retag.rs";
    case("last_iteration")
        .file(file, include_str!("fixtures/interactions/loop_retag.rs"))
        .step(run(B, file).fails().counts(4, 1).coverage(&[
            ("forward", "shared_scalar_return_instrumented"),
            ("previous_owner", "local_frame_instrumented"),
            ("last_owner", "local_frame_instrumented"),
        ]).errors(&[("loan check: read must be permitted", "loop_retag.rs:44:5", "*r")]))
        .check();
}

#[test]
fn discarded_result_other_argument() {
    let file = "watch_y.rs";
    let coverage = &[
        ("touch", "parameter_return_instrumented"),
        ("reader", "local_frame_instrumented"),
    ];
    case("discarded_result_other_argument")
        .file(file, include_str!("fixtures/interactions/watch_y.rs"))
        .step(run(B, file).args(&["--cfg", "indirect"]).succeeds().counts(2, 0).coverage(coverage))
        .step(run(B, file).args(&["--cfg", "indirect", "--cfg", "write"])
            .fails().counts(1, 1).coverage(coverage)
            .errors(&[("loan check: read must be permitted", "watch_y.rs:24:5", "*old")]))
        .check();
}

/// The provider permutes the two raw leaves. A separately compiled
/// consumer reverses the permutation. A value-only assertion cannot
/// distinguish two pointers whose pointees happen to compare equal.
#[test]
fn pointer_transfers() {
    let client = "route_client.rs";
    let coverage = &[
        ("through_raw", "pointer_flow_instrumented"),
        ("through_box", "pointer_flow_instrumented"),
        ("through_tuple", "pointer_flow_instrumented"),
    ];
    case("pointer_transfers")
        .file("carriers.rs", include_str!("fixtures/interactions/carriers.rs"))
        .file(client, include_str!("fixtures/interactions/route_client.rs"))
        .step(run(L, "carriers.rs").crate_name("routing").lib().export().succeeds().counts(6, 0)
            .coverage(&[
                ("shared", "shared_scalar_return_instrumented"),
                ("loan_mut", "mutable_argument_return_instrumented"),
                ("raw_const", "pointer_flow_instrumented"),
                ("raw_mut", "pointer_flow_instrumented"),
                ("boxed", "pointer_flow_instrumented"),
                ("route", "pointer_flow_instrumented"),
            ]).wrapped("raw_mut", &["transfer"]).wrapped("raw_const", &["transfer"]).transfer("route", &[
                ("Shared", 0), ("Mutable", 1), ("RawConst", 3), ("RawMut", 2), ("Boxed", 4),
            ]))
        .step(run(B, client).deps(&["routing"]).succeeds().counts(3, 0).coverage(coverage)
            .transfer("through_tuple", &[
                ("Shared", 0), ("Mutable", 1), ("RawMut", 2), ("RawConst", 3), ("Boxed", 4),
            ]))
        .step(run(C, client).deps(&["routing"]).fails().counts(0, 3).coverage(coverage)
            .errors(&[
                ("loan check: a returned pointer must preserve its source", "route_client.rs:6:5", "raw_const(r)"),
                ("loan check: the reference or box must still carry a readable loan", "route_client.rs:9:5", "boxed(p)"),
                ("loan check: the reference or box must still carry a readable loan", "route_client.rs:14:9", "slot"),
            ]))
        .check();
}
