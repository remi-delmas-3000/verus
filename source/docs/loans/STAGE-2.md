# Stage 2 · checking direct calls across crate boundaries

Run the [modular tests](../../rust_verify_test/tests/loans/modular.rs) from `verus/source` after building the fork. The tests use named functions throughout. No function pointer conversion or higher-order contract is needed.

```sh
source ../tools/activate
vargo test -p rust_verify_test --test loans -- modular:: composed::protector_end
```

The harness builds providers with rustc lifetime checking and loan checking (L). Clients use loan checking in place of rustc lifetime checking (B). It passes the provider rlib and VIR metadata to a new verifier process. Each negative control checks the diagnostic and its location. A client source file may contain multiple callers, so selection matters.

## First Stage 2 run · 2026-12-21

All five modular tests and the whole-fixture protector regression passed. The combined loan suite, including ignored cases, executed 171 tests and 286 verification steps. It matched 142 expectations and failed 29. All remaining mismatches were present in the [earlier 36-case baseline](REGRESSION-STATUS.md). They comprise 17 dropped-bound tests, six rule tests, three acceptance tests, two cross-crate tests and the composed pointer loop.

Seven earlier mismatches left the failure list. The two protector cases now distinguish a verified whole crate, isolated functions missing dependencies and imported providers. The field, loop and branch tests now check the previously uncovered operations and include the selected-function controls. Two gallery expectations now require instrumentation of the caller and successful verification of the repeated counter update, respectively. Keep the historical status file for comparison.

The standalone debug verifier also checked the wrapper with two workers after the provider source was moved aside. After the wrapper source was moved aside, the repeated client verified and the stale client failed at `composition.rs:17`. The default debug worker stack had overflowed during the wrapper proof. Loan verification now uses the same 20 MiB worker stack as vargo in debug builds unless the caller sets `RUST_MIN_STACK`.

## What the experiments distinguish

| Test | Evidence required |
| --- | --- |
| `direct_effects` | With both values initially 7, read through the live identity result and the static result after a write. Reject the stale identity result at `*r`. For the mutable return, allow writing after release and reject the conflicting call to `keep_write`. |
| `missing_effect` | Export the same provider under ordinary verification (A). Its value guarantees survive. Selecting `live` must now fail at `provider::identity(&x)` with an incomplete verification error. |
| `declared_origin` | Check the input-origin promise on a provider returning its argument. Replace the body with a static return and reject the promise at the provider. |
| `selected_protector_end` | Selecting either caller alone in the original fixture excludes the local providers from verification. Diagnose the missing effect at the selected call, without relying on a proof of an unselected function. |
| `composition` | A second crate forwards one of two shared references via a named provider. A third crate calls this wrapper twice successfully and rejects a stale read after writing the source. Discarding a read-only call's result permits a later read. Discarding a writing call's result still invalidates the earlier reference. |

## Follow one protected call

1. In [provider.rs](../../rust_verify_test/tests/loans/fixtures/modular/provider.rs), `identity` returns its input. [shared_return.rs](../../vir/src/loan_check/physical/shared_return.rs) inspects the body and checks the shared return effect. `shared_return_entry` in [loans.rs](../../vstd/loans.rs) requires a protected argument of the right width and a distinct fresh result name. `shared_return_tag` gives the result its ancestry. `shared_return_exit` accounts for the protected read, the return copy and the end of protection.
2. A successful full provider run can publish `scalar_loan_effect` via [export_verified_loan_effects](../../rust_verify/src/verifier.rs). [Model::new](../../vir/src/loan_check/physical.rs) loads that metadata. The client instantiates the contract at its current monitor and argument, checks entry, updates the monitor and retags delivery. The later read checks the delivered tag against the state after the write. A static return uses a different allocation.
3. For [wrapper.rs](../../rust_verify_test/tests/loans/fixtures/modular/wrapper.rs), [flow.rs](../../vir/src/loan_check/physical/flow.rs) imports the projection's joint outcome. Rust can represent the tail as a shared reborrow of a temporary call result. Keep the executable expression once and account separately for delivery, reborrow and transfer into the wrapper's return slot. The wrapper checks the returned source and the outgoing frame before exporting its own summary.
4. The [query](../../rust_verify/src/query.rs) enables discovery of local callee effects only for whole-crate verification. [The verifier](../../rust_verify/src/verifier.rs) now rejects a selected `missing_call_contract` in loan mode without rustc lifetime checking. This diagnostic means the proof is incomplete. It does not establish an invalid access. A separately checked imported provider supplies the missing evidence.

## Relationship to Lean and remaining scope

The provider and caller checks correspond to the forward implementation and caller obligations of [modular_sound](lean/Protectors.lean). The tests exercise the same incoming watch across the transition. They do not prove that native event extraction, retag counts, fresh names or protector masks satisfy the Lean invariant for arbitrary Rust. No claim of reverse refinement or exactness follows.

The forwarding example uses the existing shared projection contract for two inputs. The one-input scalar identity wrapper remains unsupported. Express both shapes in the [common contract language](LOAN-CONTRACTS.md) using tag-bearing VIR wrappers. Do not add a special conversion between the two effect kinds. Other unsupported statuses such as `unsupported_body` and `returned_reference_needs_lowering` still require coverage review. A partial verification can use imported effects but does not automatically verify local providers.
