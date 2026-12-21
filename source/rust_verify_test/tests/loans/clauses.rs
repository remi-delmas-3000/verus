//! Contract expressions are checked before any observation is lowered to
//! the local watch. Exercise the same grammar on both sides of an export.
use crate::harness::*;

#[test]
fn direct_postconditions() {
    let client = || {
        run(B, "client.rs").deps(&["provider"]).coverage(&[("caller", "local_frame_instrumented")])
    };
    case("loan_clause_direct")
        .file("provider.rs", include_str!("fixtures/clauses/provider.rs"))
        .file("client.rs", include_str!("fixtures/clauses/client.rs"))
        .file("minimal.rs", include_str!("fixtures/clauses/minimal.rs"))
        .step(run(L, "provider.rs").lib().export().succeeds().counts(3, 0).coverage(&[
            ("identity", "shared_scalar_return_instrumented"),
            ("guarded", "shared_scalar_return_instrumented"),
            ("project", "shared_projection_instrumented"),
        ]))
        // The minimal client contains no loan syntax. These observations
        // must have come from the separately compiled provider contract.
        .step(
            run(B, "minimal.rs")
                .deps(&["provider"])
                .succeeds()
                .counts(1, 0)
                .coverage(&[("consumer", "local_frame_instrumented")])
                .sst(
                    "consumer",
                    &[
                        "loan check: allocation must be permitted",
                        "loan check: shared borrow must be permitted",
                        "loan check: shared borrow must be permitted",
                        "loan check: the call must establish the protected shared argument",
                        "loan check: shared borrow must be permitted",
                        "loan check: read must be permitted",
                        "loan check: deallocation must be permitted",
                    ],
                    &[
                        "access_ok",
                        "below_at_watch",
                        "extent_of_tag",
                        "same_alloc_of",
                        "shared_return_entry",
                        "shared_return_exit",
                        "shared_return_tag",
                        "span_of_tag",
                    ],
                ),
        )
        .step(client().succeeds().counts(1, 0))
        .step(client().args(&["--cfg", "wrong"]).fails().counts(0, 1).errors(&[(
            "assertion failed",
            "client.rs:23:12",
            "loans::below(r, b)",
        )]))
        .step(run(L, "provider.rs").lib().args(&["--cfg", "wrong"]).fails().counts(3, 1).errors(&[
            (
                "loan check: the returned reference must satisfy its public loan postcondition",
                "provider.rs:37:13",
                "loans::below(r, y)",
            ),
        ]))
        .check();
}

#[test]
fn mutable_reservation() {
    // The incoming contract permits reservation. It does not require the
    // right to write immediately in the presence of other protectors.
    case("loan_clause_mutable")
        .file("mutable.rs", include_str!("fixtures/clauses/mutable.rs"))
        .step(
            run(L, "mutable.rs")
                .lib()
                .succeeds()
                .counts(1, 0)
                .coverage(&[("identity_mut", "mutable_argument_return_instrumented")]),
        )
        .step(run(L, "mutable.rs").lib().args(&["--cfg", "strong"]).fails().counts(1, 1).errors(&[
            (
                "loan check: the returned reference must satisfy its public loan postcondition",
                "mutable.rs:15:13",
                "loans::writable(r)",
            ),
        ]))
        .check();
}

#[test]
fn watch_discipline() {
    let clause = "loan clauses require conjunction or a shared guard";
    let guard = "loan clause guard must be shared by all watches";
    let context = "loan clauses need a checked assertion";
    let mut test = case("loan_clause_rejections")
        .file("reject.rs", include_str!("fixtures/clauses/reject.rs"));
    for (cfg, diagnostic, at, text) in [
        ("disjunction", clause, "reject.rs:18:12", "loans::readable(a)"),
        ("negation", clause, "reject.rs:20:13", "loans::writable(a)"),
        ("antecedent", guard, "reject.rs:22:12", "loans::readable(a)"),
        ("selector", guard, "reject.rs:24:15", "loans::below(a, b)"),
        ("equality", "opaque loan tags", "reject.rs:26:12", "loans::tag(a)"),
        ("alias", clause, "reject.rs:6:27", "loans::readable("),
        ("escape", context, "reject.rs:30:25", "loans::readable(a)"),
        ("existential", clause, "reject.rs:32:38", "loans::readable(a)"),
        ("post", clause, "reject.rs:43:13", "loans::readable(r)"),
        (
            "helper",
            "loan observation requires a checked executable context",
            "reject.rs:50:5",
            "loans::readable(x)",
        ),
        ("unchecked", context, "reject.rs:34:12", "loans::readable(a)"),
    ] {
        test = test.step(
            run(B, "reject.rs")
                .args(&["--cfg", cfg])
                .fails()
                .no_counts()
                .errors(&[(diagnostic, at, text)]),
        );
    }
    test.check();
}
