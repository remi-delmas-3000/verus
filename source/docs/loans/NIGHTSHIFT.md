# Nightshift goal · prove callable effects across abstraction boundaries

> **Deferred to Stage 3.** This brief records the higher-order work. The [three-stage roadmap](ROADMAP.md) sets the current implementation priority to modular verification of direct calls.

**Goal.** Starting from `626abfcc`, make a checked indirect call as
accountable as a direct call. Given an arbitrary incoming watch, establish
the actual call preconditions and all possible effects. Verify a higher-order
consumer once from the exported interface, without its providers' bodies.
Carry the same evidence through checked code, including discarded results.
Let authors state just the missing fact and give a useful diagnostic when
verification fails.

This is an execution brief, not a claim that a single night will close every
theorem. Work in dependency order. Keep the entire register below visible
until each item has evidence. The first end-to-end target is an inherited
residual across a real crate boundary. No implementation change is implied
by this plan.

## Start here

Read the [walkthrough](WALKTHROUGH.md), [implementation audit](FPC-DLM-AUDIT.md),
[author experience proposal](CONTRACTS-AND-DIAGNOSTICS.md) and
[original requirements and acceptance procedure](FPC-DLM-REQUIREMENTS.md).
Use the [test guide](../../rust_verify_test/tests/loans/README.md) for modes
and the [implementation history](IMPLEMENTATION-DESIGN.md) for retractions.
The original evidence archive is absent. Record any missing inputs and
denominators explicitly.

**Trust decision.** The author of an `external_body` owns the implementation's
conformance to its complete interface. The checker owns every non-external
construct and may use exactly the trusted guarantees supplied, including
the safe signature. Do not infer an extra effect from mere callability or
treat missing metadata as trusted. Preserve the old x03 result for history.
Grade checked code with contract-abiding external providers. State the
closed-world claim over checked constructions and explicitly identified
trusted interfaces separately from a theorem about unrestricted safe clients.

### Phase 0 · freeze the questions

1. Record the actual head, working diff, untracked inputs, toolchains,
   solver flags, limits, fixture hashes and binary hashes. Put evidence in a
   durable run directory outside build caches. Before evaluating a change,
   freeze and hash a manifest of cases, modes, expected operation, reason,
   coverage and proof path. Preserve both old and amended inputs.
2. Build from `source/` with local Z3 4.16.0 and pinned Rust 1.100.1.
   The previous local run passed 152 active tests, with all 12 ignored
   expectations failing separately. Preserve the original names and counts.
3. Reproduce the [direct probes](FPC-DLM-AUDIT.md#direct-probes-on-this-checkout)
   with raw stderr, JSON and emitted SST/AIR for the key sites. Supplement
   with a provider returning x that conditionally writes back to a distinct
   mutable y. The return origin and final values stay fixed. A watch on y
   must see the activation only on the write path.

```sh
source ../tools/activate
vargo test -p rust_verify_test --test loans
vargo test -p rust_verify_test --test loans -- --ignored
```

Run the second command separately and inspect individual failures. Recording
with `LOANS_RECORD` bypasses comparison. Never use a recording run as the
regression verdict.

### Phase 1 · close the unchecked inference in checked code

- Make a list of required conversion and call IDs before lowering. Preserve
  source spans and binders. Reconcile them after lowering with checked
  static rules, generated VCs, explicit trust or blocking diagnostics.
  Catch dropped IDs, duplicate IDs, inline callee side effects, unsupported
  operands, deep copies, cycles and unused results. Distinguish ordinary
  unsupported coverage from a pending safety obligation, which must block.
- In `fn_pointer::Lowering::lower`, replace the residual path's
  type-and-index synthesis with an independently established provider
  transition or a checked refinement to a summary. Support the provider
  of `exec_lender_live` itself. Until available, block at the affected call.
  Do not score refusal as success for the live or stale-use milestone.
- Keep ordinary value preconditions, typed residuals, retained resource
  dependencies and result origins distinct. Join entire outcomes including
  visible stores. Give internal retags fresh, private identities. Preserve
  call order, the choice of watch and every required exit event.
- First checkpoint: live verifies with an actual provider proof, written
  fails at its stale read, missing effect blocks at the call, and an
  unsupported enclosing body cannot erase a pending obligation. Include
  the same cases with a discarded return and two invocations.

### Phase 2 · make the interface modular

- Elaborate all callable kinds to the same `call_requires` and
  `call_ensures` semantics. Record the conversion substitution and prove
  both refinement implications. Preserve lifetime binders and captured
  regions in metadata. Consume imported implied bounds in place of the
  current local-only path. Check each invocation at its actual extent.
- Verify the provider separately and export only justified effects. Verify
  the consumer without target bodies. Export a frame relation for the
  consumer and check its client without either body. Validate stale or
  incompatible metadata rejection. The provider and consumer may require
  L for export. Also demonstrate B on the claimed independent path and
  label any reliance on rustc-assisted certification.
- Demonstrate one nonempty residual inherited from a real target. Check
  a short local use, a genuine long escape, a retained tracked permission
  before and after release, an indirect store/load and a join. Supply two
  providers with different origins and two with different internal retag
  counts to a fixed consumer. Remove the residual, strengthen the promised
  origin incorrectly and remove the tag in C as independent controls.
- Second checkpoint: archived proof chain from provider through coercion,
  call, return delivery and dependent use. A client whose own frame is
  uncovered is partial even if every conversion assertion verifies.

### Phase 3 · finish coverage, inference and diagnostics

Implement the register below, starting with the baseline cases. Provide
the inferred interface in source terms. Build the author tests from the
[syntax proposal](CONTRACTS-AND-DIAGNOSTICS.md). First exercise annotation-free
bodies. Then demonstrate an actual need for each explicit refinement. For
every diagnostic show the primary operation, failed condition, cause or
missing evidence and a verified repair or honest limitation. Keep proof
failures, missing lowering, metadata errors, resource limits and physical
UB evidence distinct. Pin user-facing text and machine-readable fields.

### Phase 4 · validate the full claim

Run all modes, separate crates, negative controls and regressions below.
Freeze a fresh review packet without private implementation notes. The
original acceptance procedure requires independent review before crediting
a native claim. Record review pending when it has not occurred. Do not
silently narrow the goal to fit available time.

## Baseline cases to resolve

Each row refers to `known_gaps::gap_*` in [known_gaps.rs](../../rust_verify_test/tests/loans/known_gaps.rs).
For every supported case replace an old expectation only after preserving
its original result. Promote a fixed case into the active suite with
coverage and controls. A changed exit code alone earns no credit.

| Suffix | Required outcome or disposition |
|---|---|
| `x03_extbody_getter` | Historical trust-policy test. Retain its record. Split out an honest external getter, an unjustified checked refinement and the fully checked x04 neighbor. Never require proving the excluded body. |
| `v06_join_correlated` | Preserve the selector. Allow the static-only write and reject its flipped stale neighbor. |
| `w02f_direct_static_write` | Prove the supported direct static case without assuming all possible arguments are disjoint from every static. |
| `w02c_write_live_unused` | Repeat through the opaque interface with dead and live results and an actual alias control. |
| `p2_discard_alone` | Instrument the invocation and all effects even for `let _ = f(x)`. |
| `p1a_twice_alone` | Verify both calls at the normal budget, each with its own precondition. Compare `p1b_twice_rlimit` and report solver work. |
| `apply_opaque_v2` | Prove and export the consumer frame. Cover `uses` in one and three crates. |
| `composed_pointer_loop` | Preserve readability across the backedge and reject the sibling overwriting the lender before the next read. |
| `composed_loop_reserved` | Preserve Reserved across permitted reads and distinguish an already activated loan. |
| `composed_protector_end` | Model both argument retags, conflict, return-place transfer and ordered protector release. Accept the post-return write and reject the in-call write. |
| `composed_branch_if_expr` | Lower both expression branches with correlated tags. Prove the disjoint write and reject the selected-field write. |
| `composed_record_write` | Use the full layout and tag of the whole-record store. Reject the subsequent stale field access and retain the sibling-field control. |

Also enumerate every active case reporting `unsupported_body`,
`missing_call_contract`, `*_needs_lowering` or `no_local_owner_selected`.
Classify each at the actual operation. In particular keep inline callees
v18a/d/f, the v18g evaluated-local control, promoted constants, trait
and generic targets, closures, untraced pointer flows, imported residuals
and `honest_expand_exec`. The absence of an ignored test does not close
a requirement. Reconcile all 23 composed functions with their mirrors,
including the original 33 Miri runs when available. Use separate semantic
controls for erased resources.

## Completion register

Numbers refer to [R1–R25](FPC-DLM-REQUIREMENTS.md). “Partial” means
there is a relevant implementation or example but the full claim is
unproved. “Open” means the specified evidence or mechanism is outstanding.
This is a planning assessment, not an independent review.

| ID | Start | Evidence required for closure |
|---|---|---|
| 1 | Partial | Same functional, validity and loan contract for direct and indirect use. Removing a required guarantee breaks the dependent proof. |
| 2 | Partial | A single joint outcome for state, tags, resources and visible stores, including unit and discarded returns. Reject impossible mixed outcomes. |
| 3 | Open | Validate defaults against all behaviors of the supported Rust types, including stored, projected, static, fresh and ambient effects. |
| 4 | Partial | Distinguish internal refinements from public safety conditions. Reject an unjustified extra public safety premise. |
| 5 | Open | State and prove the safe-client theorem under explicit typing, coercion and external assumptions. Identify every separately compiled boundary that enforces them. |
| 6 | Partial | Both implications for all supported conversions and exits. No fictitious events. Negative precondition and postcondition controls. |
| 7 | Partial | Account for every implied bound at conversion, copy, call and escape. Include a transported residual, not just refusal. |
| 8 | Partial | Demonstrate distinct origin, validity and effect evidence. Hold type and lifetime fixed while varying the provider. |
| 9 | Partial | Complete target or trusted-interface evidence across selections, copies, fields, returns, captures, forwarding and imports. Preserve correlations. |
| 10 | Partial | Fixed higher-order consumer, absent provider source, repeated, skipped, stored and forwarded callbacks. Prove a client of the consumer. |
| 11 | Partial | State the supported semantics and observation theorem. Justify protector release, value resolution, event extraction and each unsupported class separately. |
| 12 | Partial | Whole access bounds, padding, overlapping subranges, ZST, slices, raw and nested pointers, pointer slots, retags, drops, two-phase order and exits. |
| 13 | Partial | Tracked moves, partial moves, reinitialization, proof uses, zero-byte tokens and stale dual dependencies. Reproduce lock, rwlock and FIFO cases. Separate interleaving, synchronization and race proofs. |
| 14 | Partial | Test human-written examples for functions, pointers, closures, loops, residuals and effects, including useful errors and machine-readable repairs. |
| 15 | Partial | Per-site correspondence from source to typed VIR to SST/AIR or static derivation, import/export and executable erasure checks. |
| 16 | Partial | Frozen corpus, complete denominators and controls. Track parse, lowering, coverage, proof, intended operation and result independently. |
| 17 | Partial | Independent A and B evidence. Inspect B's inputs for inferred-region or verdict dependence. Investigate discrepancies before labeling precision. |
| 18 | Open | Swap equivalent providers with different internal borrow counts without changing public metadata shape or consumer proof. |
| 19 | Partial | Every pending ID proved or blocked at its site, including discard, unavailable effect, long chains beyond 64 copies and cycles. |
| 20 | Partial | Record per-call instantiation evidence. Separate the local shortened use from a genuine long demand and a merely inferred comparison. |
| 21 | Open | Account for every permitted source, including indirect `*arg0` versus argument 1. Membership alone cannot certify ancestry. |
| 22 | Partial | One symbolic layout contract instantiated at two widths and varying dynamic extents. Keep unsupported widths visible. |
| 23 | Open | One callable mechanism through function items, pointers, captures, `Fn`, `FnOnce`, supported and stateful `FnMut`, and dynamic methods. |
| 24 | Partial | Preserve the pinned suites and compare the same corpus with a pinned main build. Measure idle compiler allocations, visits, VCs, executable work and timing noise separately. |
| 25 | Partial | Keep invalidated claims, counterexamples and corrected evidence, including FP5/FP7, line 21, the corrected residual witness and x03 trust clarification. |

## Exit report

Run the four historical comparison suites individually with
`vargo test -p rust_verify_test --test NAME`. The recorded reference
counts are `fn_pointers` 5, `traits_dyn` 56, `safe_api` 35 and
`closures` 12. Verify the actual target list before comparison. Also
run `exec_closures` and `mut_refs_closures` when changing callable
lowering. Compare identical builds, flags, limits, hardware and repeated
measurements for performance. Report blocked suites and changed denominators.

Deliver the revision and patches, manifest and hashes, rebuild commands,
raw outcomes, proof traces, exported artifacts, remaining gaps and a
status per row. Preserve safe neighbors and nonvacuity checks. Mark
unsupported, timed out, unreviewed and missing evidence distinctly. If
time ends, give the next failing operation and smallest reproduction.
No green test count, enlarged solver budget, external annotation or
new exclusion substitutes for a missing proof.
