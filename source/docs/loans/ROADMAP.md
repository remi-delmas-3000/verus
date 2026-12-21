# Demonic loan monitoring in three stages

**Next implementation target — Stage 2, modular verification of direct calls in Verus.**
The [first direct-call experiments](STAGE-2.md) established a limited baseline. Next implement the [common contract language and VIR wrappers](LOAN-CONTRACTS.md). Use regression evidence now and defer the Lean semantics of VIR and SST. Keep the whole-program model as a reference. Preserve the higher-order design for Stage 3. This roadmap sets the order of work. The [requirements](FPC-DLM-REQUIREMENTS.md) still govern the claims we make.

| Stage | What the verifier knows at a call | Question to settle |
| --- | --- | --- |
| 1. Whole program | The operations of the callee are available. | Does an arbitrary fixed watch expose every modeled violation? |
| 2. Modular direct calls | The callee is statically known. Only its proved contract is available to the caller. | Can we replace the body with that contract and still justify every caller operation? |
| 3. Higher-order calls | A value carries the contract of the callable selected at runtime. | Can we transport, refine and compose that contract while preserving the facts a client needs? |

Use the same running example throughout. A provider returns either its input reference or a reference to an immutable static. Both may point to the value 7. The client writes to the original location and reads through the result. In Stage 1 follow each provider's operations. In Stage 2 call each provider by name across a crate boundary. In Stage 3 select the provider conditionally and call it through an applier. Only the last experiment needs a function pointer.

## 1. Whole-program foundation

Fix the execution and choose an arbitrary byte, watched loan and protector. Check whole-operation conditions even on a miss. On a hit, follow the actual access order, ancestry, permissions, retags and protector end events. Quantify over all legal watches for each execution.

**Evidence and limits.** The [Lean reduction](src/03-mathematical-foundations/reduction.md) proves an equal verdict for the restricted machine given its events. The compiler still has to supply faithful events, including masks and order. Miri can check concrete schedules under the selected aliasing model. A successful run covers that execution. It cannot establish universal safety or validate our event extraction on its own.

For each operation needed by Stage 2, keep a whole-body example and a conflicting control. Compare the first relevant operation and reason for rejection. Record any model or extraction mismatch separately. Extend this foundation as direct-call examples demand it. Completing coverage of all Rust features is outside the first milestone.

## 2. Modular verification of direct calls

**Scope.** Start with ordinary functions whose identities are known statically. A provider can have lifetime and type parameters. Its contract is fixed once those parameters are instantiated. The caller need not know its implementation or quantify over another callable's contract.

### What a direct-call contract must establish

1. **Provider.** For every admitted input, incoming monitor and watch, prove that the body is safe and every supported exit satisfies the joint postcondition. Establish result origin independently of lifetime validity and value equality. Include changes through arguments and stores, including effects of calls returning unit.
2. **Export.** Publish the proved effect with its binders and layout requirements. Distinguish checked effects, explicitly trusted specifications and missing evidence. Keep private loan names local to the proof.
3. **Caller.** Evaluate arguments in order, instantiate the summary at the actual paths, establish its precondition and handle every permitted outcome. Thread the same watch through the call. Account for each retag, protector entry, end access, release and delivery exactly once. Carry the outgoing state even when the result is discarded.
4. **Coverage.** A successful ordinary verification with an uninstrumented required call is incomplete loan verification. Make the missing obligation and location visible. Never fall back to a preserving effect merely because a summary is absent.

[ModularLoans.lean](lean/ModularLoans.lean) defines provider implementation and composition. [Protectors.lean](lean/Protectors.lean) proves `modular_sound` from verified providers and a checked caller for its modeled operations. For the native checker, document how initial states, events and summaries correspond to that model. Use reverse refinement for claims of exactness via `modular_exact`. A conservative summary may be sound and still reject a safe caller. Agreement about shared outputs alone cannot establish exactness.

### First implementation milestone

[Stage 2 experiments and proof trace](STAGE-2.md) records the supported direct-call cases and remaining limits.

Build a small direct-call regression group. Keep the existing mixed suite as a regression baseline. The following are **acceptance targets**, not reported passes.

| Check | Positive control | Negative control |
| --- | --- | --- |
| Exported origin | Read through an input-derived result while the input is unchanged. Read a static result after writing the input. | With equal initial values, write the input and read its stale reborrow. Reject at the final read. |
| Missing evidence | Verify the client using the checked provider's exported metadata without its source. | Remove the required effect while keeping ordinary value guarantees. The client must lose the physical proof. |
| Protector duration | Write through the returned mutable reference after the call ends. | Reject the conflicting write during the call or its corresponding call precondition. |
| Composition | Verify a direct wrapper calling a named provider, then a client of that wrapper. | Discard a result or call twice and show that a later conflicting access still fails because of the earlier effect. |

**Start with the first two rows.** Use the same client shape and two named providers. Compile the provider separately with loan checking enabled. Verify the consumer in mode B (`--check-loans --no-lifetime`) using exported metadata. Compare against the whole-body controls and record positive coverage for the provider and client, the actual obligations and the diagnostic span. A generic solver failure or an unrelated rejection cannot satisfy the negative control.

Then reproduce [protector_end.rs](../../rust_verify_test/tests/loans/fixtures/composed/protector_end.rs) under whole-fixture and selected-function verification. If selecting a caller removes its provider proof, report the missing dependency or use already verified metadata. A selected run cannot assume an unchecked provider body. Follow with repeated and discarded direct calls and a separately compiled wrapper.

**Stage 2 exit criteria for this fragment.** Demonstrate all four rows, including separate compilation and explicit incomplete-coverage reporting. Trace one example from supplied events to provider proof, export, import and client obligation. Document remaining restrictions and any loss of precision. Expand to fields, stored references, slices, generic layouts, loops and tracked resources incrementally. Keep unsupported features, trusted boundaries and the arbitrary safe-client theorem visible as open work.

## 3. Function pointers and higher-order contracts — deferred

Keep the [applier design](IMPLEMENTATION-DESIGN.md#why-an-applier-needs-a-polymorphic-contract). A wrapper that preserves the actual callback's guarantees is polymorphic in its contract. It adds its own entry and exit events. Reuse the Stage 2 effect relation for each invocation.

1. Reflect the full contract through Verus's callable mechanisms. Transport lifetime residuals, origin and joint effects through coercions, copies, storage, arguments and returns.
2. Propagate into unconstrained destinations. Check refinement at constrained destinations. Preserve a saved selector at joins where available, otherwise compose conservatively or request a common annotation.
3. Verify an applier once, instantiate it at separate clients and exercise repeated, discarded and forwarded calls. Include a negative conversion control for each refinement implication.
4. Extend the same discipline to closures and dynamic dispatch. Keep unrestricted safe clients and unverified boundaries explicit in the scope of each claim.

Existing indirect-call tests stay in the regression suite. Defer new callback syntax, contract inference for pointer flow, coercion proofs and applier polymorphism during Stage 2. Revisit the [higher-order work register](NIGHTSHIFT.md) when Stage 3 starts.
