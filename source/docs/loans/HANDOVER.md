# Verus loan checker handover · 2026-12-21

Start with the [design decisions](src/decisions.md) for the implementation requirements and their regression cases.

> **Stage 2 update.** The [direct-call tests and proof trace](STAGE-2.md) supersede the protector investigation below. Start there for current reproduction commands. Next implement the [contract language and VIR wrappers](LOAN-CONTRACTS.md). Reuse ghost `Ptr` and start with the [slice invariants and regression pairs](LOAN-CONTRACTS.md#span-extent-and-slice-metadata). Use paired regressions for correspondence evidence now. Port the generic Lean proofs to VIR and SST semantics later. The remainder records the baseline before this work.

**Focus the next implementation work on Stage 2, modular verification of direct calls.** Start by investigating why selecting a caller changes loan coverage in `protector_end`. Preserve the full three-stage design. Leave function-pointer coercions, contract inference and polymorphic appliers for Stage 3.

## Checkout and evidence

The [36-case regression status](REGRESSION-STATUS.md) covers the work on `loan-checker-fnptr-wip` committed as `7910f8466` (shared return origin contracts) and `b68244c89` (roadmap and design).

The combined run used the working tree before those two commits. It exercised 170 tests and 273 verifier steps. The active suite matched 123 of 158 expectations. Eleven of 12 ignored tests matched their intended outcomes. In total, 134 matched and 36 differed. The older 152-pass baseline in the previous handoff describes an earlier checkout.

Only eight cases changed an expected exit status. The other 28 differ in diagnostics, proof obligations or coverage. An expected rejection can be a passing test. A successful ordinary verification can lack physical loan coverage. Review the actual operation and proof evidence before changing any expectation. The book checks and the 64-theorem Lean axiom audit passed in the preceding review. These results do not establish native event correspondence.

## First investigation

[The fixture](../../rust_verify_test/tests/loans/fixtures/composed/protector_end.rs) contrasts a write after the protector ends with a conflicting write while it is active. Both tests below use the same source.

- [Whole fixture](../../rust_verify_test/tests/loans/composed.rs) — Mode B instruments both callers. The safe caller verifies and the check at `keep_write(&mut x, &x)` fails on line 44. The old expectation still accepts the whole fixture.
- [Selected functions](../../rust_verify_test/tests/loans/known_gaps.rs) — Both selected callers exit successfully with `missing_call_contract`, even for `ub_write_during_call`. Neither result establishes the required physical proof.

Trace which provider effects are available when a function filter is active. Compare [coverage and effect discovery](../../vir/src/loan_check.rs), [mutable return handling](../../vir/src/loan_check/physical/parameter_return.rs) and [verified effect export](../../rust_verify/src/verifier.rs). The cause of the discrepancy is still open. If the necessary provider proof is unavailable, expose incomplete verification. Never assume an unchecked callee's effect.

## Reproduce from the repository root

Run the two focused commands separately. Both currently produce comparison failures for the different reasons above. The full run includes ignored tests and preserves comparisons while writing fresh per-case reports.

```sh
cd source
source ../tools/activate
vargo test -p rust_verify_test --test loans -- composed::protector_end --exact
vargo test -p rust_verify_test --test loans -- known_gaps::gap_composed_protector_end --ignored --exact

review_dir=$(mktemp -d)
echo "$review_dir"
LOANS_REPORT="$review_dir/runs" vargo test -p rust_verify_test --test loans -- --include-ignored > "$review_dir/full.log" 2>&1
tail -45 "$review_dir/full.log"
```

Mode B uses `--check-loans --no-lifetime`. Check each step's coverage, error span and proof obligations in the reports. [The harness](../../rust_verify_test/tests/loans/harness.rs) distinguishes reporting from recording. Avoid `LOANS_RECORD` during comparison because it disables expectation checks.

## Stage 2 acceptance target

Follow the [roadmap](ROADMAP.md). Verify two named providers separately. One returns its argument and the other returns an immutable static of equal value. Give the client only exported metadata. Require the live read and static-after-write cases to pass with coverage, and the stale input-derived read to fail at the read. Remove the exported loan effect while retaining the value guarantee and confirm that the client loses the physical proof. Extend this to protector release, a named wrapper, repeated calls and discarded results.

Use [the modular model](MODULAR-LOANS.md) to distinguish soundness from exactness. For Stage 3, preserve the forwarding experiment and audit in the original workspace (`work/design-audit/modular/alignment.md`). Its relay probes are outside the registered suite.
