# Nightshift goal · finish the Verus loan checker

> **Deferred to Stage 3.** This brief records the higher-order work. The [three-stage roadmap](ROADMAP.md) sets the current implementation priority to modular verification of direct calls.

Work in the local `verus` checkout on `loan-checker-fnptr-wip`. Start from
the actual working tree, including uncommitted design and test files. The
measured baseline is `626abfcc4`. Use `verus/source/` for the paths below.

**Implement, test and document the complete demonic loan monitor and
function-pointer contract mechanism in the native Verus pipeline.** A
checked client must be able to verify an indirect call against a separately
proved interface, then justify every dependent use. For every incoming
watch, prove the invocation is admissible and cover every possible effect
of the provider on that same watch. Give the author a useful error at the
first unsupported or unproved obligation. Keep working through the
completion register in `docs/loans/NIGHTSHIFT.md` and R1–R25 in
`docs/loans/FPC-DLM-REQUIREMENTS.md`. The deliverable is a working verifier
with evidence for the claims it makes.

## Start with a failing end-to-end proof

Reproduce the `dropped_bounds/exec_lender_live` and `exec_lender_written`
pair in `rust_verify_test/tests/loans/fixtures/`. In B the current reader is
instrumented while `lifetime_translator` reports
`returned_reference_needs_lowering`. Follow the call from
`rust_verify/src/loan_signature.rs` through `vir/src/loan_check/fn_pointer.rs`
to `physical.rs::pointer_call_effect` and inspect the SST and AIR. Remove
the ability to obtain a call effect from an argument index and type/layout
alone. Make the provider prove it. Withhold the proof as a control and
require the call to block. Restore it and prove the live reader under a
justified duration rule. Reject the stale reader at the final dereference.
Keep the separate freed-box case in `expand_fnptr`. A refusal of all three
at conversion is incomplete.

## Finish the mechanism

1. **Preserve pointer identity in VIR.** Give every occurrence of `&T`,
   `&mut T`, `*mut T`, `*const T` and `Box<T>` a verification-only
   representation of its dynamic loan identity, allocation generation,
   range, extent, and ancestry relative to both W and T. Keep the Rust
   kind and mutability. Preserve nested pointer leaves inside parameters,
   results, fields, tuples, enums, arrays, slices, captures and generics.
   Distinguish a pointer slot from its referent. Carry the same information
   through VIR simplification, polymorphic lowering, SST and AIR. Ordinary
   equal values or addresses must never collapse distinct loans. Preserve
   prophecy resolution, tracked ownership, executable ABI and erasure.
2. **Instrument all relevant operations.** Derive own or foreign access
   from the actual tag and the selected byte. Prove whole-range validity
   separately. Cover allocation, copy, move, borrow, reborrow, raw casts
   and permissioned accesses, projections, loads, stores, calls, delivery,
   drops and deallocation. Use fresh dynamic names on repeated visits.
   Preserve evaluation order, two-phase reservation and activation, nested
   protectors, and all end accesses before unprotecting the frame. Carry
   correlated state through joins, loops, backedges, early exits and
   retained resources. Never reset the watch across a call.
3. **Represent obligations as typed data.** Recover all declared and
   implied bounds. Record binder depth, slot, substitution, variance,
   captured regions and input/output projections. Support multiple
   simultaneous obligations, nested and sibling `for<...>` binders, and
   obligations unrelated to result origin. Preserve them through copies,
   selection, storage, higher-order calls, returns and crate metadata.
   Prove each at each invocation, including discarded calls. Require a
   separate provider and nonescape proof for a bounded local use. A short
   read cannot discharge a genuine `'static` demand.
4. **Unify contracts.** Extend the existing `call_requires` and
   `call_ensures` path for items, function pointers, closures, `Fn`,
   `FnMut`, `FnOnce` and dynamic calls. At coercion prove that advertised
   inputs satisfy the provider's requirements and all provider outcomes
   satisfy the advertised postcondition. Keep ordinary values, prophecies,
   permissions, stores, result origins, retained dependencies and monitor
   updates in one outcome. Cover derived, stored, static and genuinely
   fresh results. Infer safe defaults, verify author refinements, and
   prove a fixed consumer without provider bodies. Export the consumer's
   own effect and use it in a third crate.
5. **Account for checked code.** Inventory required sites before lowering.
   Reconcile each with its proof, checked static rule, explicit trust
   boundary or blocking diagnostic. Missing coverage must never count as
   a proof. An `external_body` author owns the hidden implementation's
   compliance with its complete interface. Every stronger assumption in
   checked code needs evidence. Keep the historical x03 result separate
   from failures of checked code. Report source spans, lost obligations,
   causality, proof status and actionable repairs in text and JSON.

## Evidence required to finish

- Use `docs/loans/CORPUS.md` to select tests by the bug each can catch.
  Preserve the baseline 152 active tests and the original 12 gap
  observations. Resolve each gap against the current trust boundary.
  Add a test only for a distinct failure mode. Prefer cheap structural
  tests and paired witnesses in one invocation. Keep broad generation
  and timing studies out of the default build. Measure the added cost.
- Run the loan suite in the relevant A, B, C and L configurations.
  Demonstrate independent B reasoning without rustc lifetime verdicts.
  Use Miri for concrete physical traces, resource checks for erased
  permissions and the Lean models for their stated semantics. Check the
  emitted obligations and metadata. Remove one necessary fact at a time
  and show exactly which proof breaks.
- Run the callable, safe API and closure compatibility suites. Check
  unchanged executable behavior, compiler work with loan checking off,
  normal solver limits and the cost of repeated calls. Do not buy a pass
  by increasing budgets, weakening the specification, adding trust,
  dropping unsupported sites or recording new expectations blindly.
- Deliver the implementation diff, runnable tests, user guide, reproducible
  commands, timing and coverage deltas, and evidence for each requirement.
  Distinguish verified, blocked, unsupported, failed and awaiting review.
  If anything remains open, identify the smallest failing program, exact
  operation, missing proof and next code change. Keep the goal open.

See the [execution plan](NIGHTSHIFT.md), [code audit](PIPELINE-AUDIT.md)
and [regression corpus](CORPUS.md) for the implementation details.
