# Audit requirements for loan verification

Use this document to review a change independently of the [implementation plan](IMPLEMENTATION.md).
The [guide](README.md) explains the model. The [language design](LOAN-CONTRACTS.md)
defines the meaning of clauses. Soundness takes priority over modularity, then precision.
Preserve the original review numbers 1–25 when referring to old findings.
The numbers identify obligations, never a claim that the current checkout meets them.

## Decide the claim before reviewing the patch

| Claim | Required scope |
| --- | --- |
| Stage 1, fixed executions | Check the event semantics, extraction and witness argument in 11–13, 15–17, 22 and 26–30 as applicable. A Lean theorem over supplied events does not validate the translator. |
| Stage 2, current priority | Apply 1–5 and 8 to direct calls, then 11–19, 21–22 and 24–32. Record the supported fragment. Treat unrestricted safe clients, concurrency and general heap effects as open until demonstrated. |
| Stage 3, deferred | Retain the Stage 2 obligations and apply the full matrix to conversions, indirect calls, closures and dynamic dispatch. Preserve existing regressions while changing Stage 2. |

A reviewer can pass a **scoped** change with explicitly deferred features.
Any accepted use of an unsupported feature that a proof relies on is a blocker.
A diagnostic refusing sound code counts against coverage or precision. An accepted
invalid operation, a missing operation or an unproved assumption counts against soundness.

## Review procedure

1. Record revision, dirty changes, target layout, tool versions, flags, solver limits and the exact supported operations. Pin the pre-change tests before updating expectations.
2. Start with the author's source. Derive the expected event sequence and the first operation that needs a proof. Make a safe neighbor by changing just one fact. Include a case where only provenance changes.
3. Inspect typed VIR, emitted checks, exported facts, consumer inputs, SST and AIR as relevant. Count expected and dispositioned operations by source site. A function coverage label alone is insufficient.
4. Separate proof, intended rejection, unsupported path, ordinary Rust rejection, solver unknown, regression and suspected unsoundness. Record expected and actual diagnostics with primary spans. For a suspected violation give a feasible execution or a semantic argument. A failed invariant alone supplies neither.
5. Repeat across a crate boundary. Use the [harness modes](../../rust_verify_test/tests/loans/README.md#modes). A uses ordinary lifetime checking. B disables it for the client. L verifies providers with lifetimes enabled. C deliberately loses pointer evidence. Disclose the L dependency of an imported proof even when the client uses B.
6. Remove the decisive evidence. A client whose conclusion needs it must lose that proof. Keep the ordinary program and its value postconditions fixed.

Record one row per claim and control in the review report.

```text
ID | scope and mode | fixture and edit | expected | actual and span
   | emitted operation or theorem | trusted assumptions | verdict | remaining gap
```

## Acceptance matrix

Read each row as a required property followed by an attempt to falsify it.
An interface can have a weak default only if it admits every licensed behavior.
If that guarantee cannot be justified for a type, require explicit evidence or
decline the use. Never obtain a stronger origin from lifetime constraints.

| ID and property | Evidence the reviewer must demand |
| --- | --- |
| 1. Callable contract | Identify the provider proof and exported contract. The same guarantee must be usable by direct and indirect calls. Removing a necessary proved guarantee from the interface must deprive an isolated caller of a conclusion that specifically needs it. Account separately for any trusted provider. |
| 2. Monitor and tag | Trace one watch through the call. Check that the outgoing state, tags, and visible stores are from one allowed outcome. Try combining the state of one branch and tag of another where that pair is impossible. Include a call with an effect and no used result. |
| 3. Type-level default | Use two valid providers of the same type, one returning its argument, one an immutable static. Both must implement the weak interface. Requiring the static provider to prove its result comes from an unrelated input must fail. Include stored references, fresh allocations and other reachable effects before claiming broader coverage. |
| 4. Public and internal | Show the automatic public precondition on the exported type. A stronger internal precondition must be discharged at every caller. Attempt to expose the same restriction as a safe public entry condition where safe Rust callers cannot establish it. The API proof must refuse that restriction. |
| 5. Safe-client theorem | Name the typing rules, permitted unverified boundaries, semantic model, assumptions, theorem statement and proof artifact. Client tests are finite evidence. With the theorem open, leave the arbitrary-safe-client claim open, including any claim about a particular rustc with known typing defects. |
| 6. Coercion proof | Inspect the two implications for the actual coercion. Exercise a target with an extra precondition and a target lacking a promised postcondition. Both must fail conversion to that interface. Also demonstrate a valid conversion. Check that the proof-only wrapper introduces no extra semantic event. |
| 7. Residuals | Account for every required bound against the destination's own bounds. Follow each residual to every use and show its instantiation, including two calls at different instantiations and a call with a discarded result. A missing premise must prevent acceptance even where the result has no observable origin. |
| 8. Lifetime and origin | Trace an origin used downstream back to the provider theorem. Hold the signature and residual fixed and change the provider's origin. Both providers may still satisfy the same weak interface. A strong claim specific to the old provider must lose its proof where the new provider violates it. An edge synthesized from the bound fails this row even if it produces the marked diagnostic. |
| 9. Pointer value flow | Trace contracts and residuals across copies, joins, stores/loads, calls, returns, captures and unverified boundaries. For the first milestone, inspect the derivation of the complete target set across a join, a store and a metadata import. Supplying an additional possible target without its conversion evidence must block acceptance. Include a legal transfer that preserves a residual. A blanket escape rejection counts as unsupported flow. |
| 10. Higher-order checking | Keep the verified consumer artifact fixed and supply two separately proved providers. Inspect the proof inputs of the consumer, including verification metadata. Forwarding or invoking a callback twice must preserve its contract and justify each invocation independently. |
| 11. Meaning of a verdict | For a reachable violation give the feasible path, watch and failing semantic operation, with an independent execution or semantic derivation as applicable. For a proof give its scope over paths and watches. Preserve counterexamples to induction, timeouts and unknowns under their own labels. |
| 12. Spans, order and protectors | Check emitted event order, access width, allocation, byte membership, ancestry and release against the reference semantics. Include disjoint and partial overlaps, a whole access that exceeds bounds while missing the watch, slice indexing and relevant exits. Include reservation and activation, drops, stored paths, zero-sized accesses, loops and early returns. |
| 13. Tracked and concurrent | Inventory moves, partial moves, proof uses and spec-only uses, including a zero-byte permission and a reference dependent on one. Removing the ghost dependency must break the proof that its stale use is detected. Record the real lock, rwlock and FIFO cases separately from reductions. A local token proof alone earns no claim about inter-thread interference or race detection. |
| 14. Surface language | Archive exactly what the user wrote, run it through the frontend and inspect the resulting contract and obligation. Show which ordinary programs require zero annotations and which need a refinement or invariant. Proposed syntax, generated annotations and manually supplied hints each have their own status. |
| 15. Compiler integration | Identify frontend facts, VIR insertion, exported/imported metadata, emitted SST/AIR and results by operation. Reconcile expected and actual coercion and call obligations individually. Compare executable behavior with ordinary erasure for the claimed executable cases. ABI or general preservation claims need evidence of their own. |
| 16. Corpus | Reconcile the frozen manifest to ingestion, lowering, coverage and verdicts. Score paired controls and the marked sites. Record checker mode, compiler defects, unsupported inputs and missing or timed-out runs. Report physical UB, erased resource violations and ordinary functional failures separately. |
| 17. Independent checkers | Produce independent evidence in each mode. Trace A to rustc checking the required obligation without DLM. Inspect the data sources and VCs for B with rustc lifetime checking disabled. If the modes disagree, justify the safe acceptance before recording a precision difference. A possible soundness defect stays open. |
| 18. Stable interface | Swap providers with different retag counts under the same interface. Compare exported types and caller proof inputs. Internal names must be private or monitor-allocated. Reject a design requiring the consumer to supply a fresh name per private retag. |
| 19. Fail closed per call | Compare required call IDs with checked, discharged or individually rejected IDs. Force an unavailable physical effect and exercise a long chain of copies and a cycle. Require a blocking error at the affected call or a completed derivation. A successful run with a missing ID fails. |
| 20. Per-call precision | Use the local-result control and a case that genuinely requires longer validity. Record what regions A actually checks when evidence is available, and B's independent justification. Direct-call acceptance measures a verdict. Testing the pointer-type witness alternative requires running that alternative or labeling its prediction inferred. |
| 21. Possible sources | Inspect the computed set on a case with more than one eligible argument and a result reachable through a stored reference. Omission of a legal source, or a definite edge justified only by membership, fails. Retain static and fresh possibilities. Test both a direct argument and a pointer loaded through `*arg0`. |
| 22. Width and layout | Inspect the layout parameter in the public metadata. Use at least two sizes with the same generic provider and consumer, and vary a dynamic extent where supported. An unsupported generic pointee remains visible. |
| 23. Callable contracts | Follow `call_requires` and `call_ensures` from the surface through one pointer, one capturing closure and one dynamic method. Check that preconditions, residuals and effects survive each applicable conversion. Passing the existing ordinary closure tests alone cannot establish this. |
| 24. Regression and cost | Pin the worktree suite baseline and the main-tree reference for common runners separately. Keep shared failures visible. On functions with no coercions inspect work counters or equivalent control flow, new allocations/VCs, and generated code. Report comparable timings and noise separately. A parity run that discards timings only answers the verdict question. |
| 25. Rejected alternatives | For each alternative, require a named program, the deciding criterion, original evidence and measured/inferred label. Preserve the two historical corrections below. |
| 26. Reference representation | Trace all four pointer kinds from creation to consumption. Mutate through a reference and replace a stored reference with an equal-valued one. The former keeps the outer PtrInfo and prophecy. The latter changes the inner PtrInfo. Compare ordinary equality, raw casts, enum variants and nested aggregate updates. |
| 27. Public clause semantics | Prove both directions of the watch translation for each admitted connective. Try complementary local permissions, a negative assumption, a hidden helper and a saved shared guard. Check provider and client positions. |
| 28. Monitor refinement | Exhibit admission, exit coverage for the actual shared result, and invariant preservation. Require reverse refinement for exactness. Test loss of correlation separately from excess shared outcomes under one watch. |
| 29. Storage lifetime | Distinguish slot death from heap disposal. Check initialization, full owner range, allocation identity, authority, active protectors, double free and address reuse. Require independent ownership checks for empty ranges. Pair an own free under weak and strong protection with a foreign free that disables an accessed weak loan. Distinguish a first access by the free from an untouched off-path byte. Check the Lean cases (`docs/loans/lean/Deallocation.lean`) against the selected policy. |
| 30. Framing and loops | Challenge the summary with an unrelated byte, a write followed by restoration, a private reborrow and a saved path changed on a backedge. Establish initialization, preservation and every exit. Check a second iteration with fresh names. |
| 31. Language generality | Express identity, projection, forwarding, guarded choice, optional results and discarded effects using the same primitives. Change argument order and nesting. A new signature-specific compiler case counts as partial coverage. |
| 32. Provider evidence | Verify the same imported requirement at two distinct actuals. Remove metadata, fail the provider, run selection only and substitute incompatible layout or stale evidence. None may grant the missing fact. |

## Reference representation gate

Apply requirement 26 to [Stage 2.4a](TYPE-AND-VALUE-DECORATIONS.md#reference-values-in-vir)
before expanding the contract language. Request a typed VIR dump immediately
before monitor instrumentation, the corresponding SST, and the final AIR.
Inspect `crate-loan-types.vir` for the recursive translation and
`crate-loan-layouts.txt` for its source layout inputs. Check
the nested fixture (`rust_verify_test/tests/loans/fixtures/reference_values/v_recursive.rs`)
and the layout fixture (`rust_verify_test/tests/loans/fixtures/reference_values/v_geometry.rs`).
Both must reach the type pass. Their current coverage rejections remain
separate evidence that physical verification of these signatures is open.
A packed temporary after instrumentation alone cannot demonstrate the change.

Audit the representation, computations and solver obligations separately.
For the computation step, inspect the private VIR for the following cases.

- In `*r = other` with `r: &mut &T`, the complete inner wrapper is replaced.
  The outer evidence and outer prophecy remain unchanged. A retag produces
  a new wrapper. Reject a mutation of an existing wrapper's tag in place.
- Exercise all four combinations of L and P path membership across watches.
  Include a sibling write that is foreign to L and updates P's history.
- Check that two executions of one site use different serials, including
  after nested calls. Save entry paths before parameter replacement. On
  every normal exit prepare the result, run all end accesses, unprotect,
  write back state and only then perform caller delivery. Discard the result
  in a second client and compare the monitor updates.
- Distinguish a weakly protected owner's permitted free from an illegal
  foreign write through its parent. Verify which pass emits each event.
  A model proof alone cannot establish coverage of Box in the compiler.
- Inspect unsupported operations as well as pending constructors. Missing
  transitions can leave no pending operands. Require an explicit coverage
  argument before using the computed state in solver obligations.

| Test | Evidence required |
| --- | --- |
| Same type and equal value, different lenders | Source type IDs and ordinary equality match mainline. Write through one owner. Only the corresponding loan is disabled. |
| Four reference kinds | Find the producer and `RefInfo` operand without looking up a local's shadow name. Check a temporary and a cross-crate result as well as locals. |
| Source geometry | Compare slot width, pointee width, alignment, and field offsets to the compilation target. Check a padded struct, a slice of that struct, and a zero-sized element. Preserve the original type under symbolic size queries. Missing metadata or conflicting layouts cannot yield a zero-byte default. |
| Nested mutable field replacement | Check the complete current and future values and the one outer PtrInfo. Swap an equal-valued reference, then remove the payload. Prove the updated evidence reaches the owner on resolution. |
| Raw pointer and wide metadata | Preserve existing executable and spec comparisons, const casts and slice counts. Query metadata without reading the target. A cast alone supplies no authority. |
| Two different watches on one run | Retain common branches, allocation, tag, extent, count and result. Permit different ancestry bits. Try to branch on the private evidence and require rejection. |
| Generic and opaque values | Pass a nested reference through a generic identity. Remove transfer evidence from an opaque dependency and block the dependent access. |
| Erasure and coverage | Compare ordinary results, stores and feasible paths under admitted inputs. Confirm no runtime fields or operations were added. Record unsupported cases separately. |

## First audit for Stage 2.3

Start with a named scalar reader. Require a checked entry clause and an effect
even for a scalar return. Use [clauses](../../rust_verify_test/tests/loans/clauses.rs)
and [modular calls](../../rust_verify_test/tests/loans/modular.rs) as the starting harness.

| Experiment | Required outcome |
| --- | --- |
| Live input, checked provider and separately compiled client | Verify and show the caller obligation and the provider assumption refer to the same pre-retag pointer and state. |
| Argument evaluation itself uses an invalid path | Reject at that access. The callee requirement cannot authorize evaluating the argument. |
| Evaluated input lacks the premise | Reject at the call with the provider clause as secondary evidence. If no such source state is reachable in the fragment, test the logical rule separately and record the limitation. |
| Body performs an unjustified write | Fail the provider even if all return values meet their ordinary specification. |
| Forwarding call, discarded result, subsequent use | Establish admission at each call. Preserve the effect through the wrapper and check the final use against the resulting state. |
| Metadata removed while the ordinary signature survives | Block the dependent proof. Repeat with a successful ordinary client that does not need that fact. |

## Proof boundary

[Pointwise framing](POINTWISE-FRAMING.md) explains the per-event assumptions.
For [modular verification](lean/Protectors.lean#L457), audit the provider implementation
hypothesis against the emitted summary and the invariant against the supplied
events. A summary may overapproximate. Do not claim exactness without the reverse
direction. [Agree](lean/ModularLoans.lean#L196) concerns which shared outputs each
watch permits. It cannot validate event extraction or justify choosing a separate
execution per byte. Keep these as separate findings.

## Controls to preserve

- Historical FP5 and FP7 results inferred provenance from a lifetime condition. That inference was withdrawn. Hold the bound fixed and substitute a static or unrelated lender. A rerun must trace the actual provider guarantee.
- An earlier diagnostic on line 21 of a historical case was counted despite missing the required use site. Compare the operation, span and cause in the current fixture. Never reward an unrelated rejection. The original review record is in commit `796f5a9ca`, file `source/docs/loans/FPC-DLM-REQUIREMENTS.md`.
- Compare [reference values](../../rust_verify_test/tests/loans/reference_values.rs), [interactions](../../rust_verify_test/tests/loans/interactions.rs), [cross-crate checks](../../rust_verify_test/tests/loans/cross_crate.rs), [known gaps](../../rust_verify_test/tests/loans/known_gaps.rs) and the ordinary compatibility targets. Include ignored controls. Record additions, removed cases and changed expectations separately.
- For Stage 3 retain `fn_pointers`, `traits_dyn`, `safe_api` and `closures` as compatibility targets. The old worktree recorded 5, 56, 35 and 12 passing tests respectively. Recount on the pinned baseline before drawing comparisons. Compare idle-path work and timings separately from verdicts.
