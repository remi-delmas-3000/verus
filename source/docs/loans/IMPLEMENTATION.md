# Implementing modular loan verification in Verus

**Stage 2.4a comes first.** Establish the reference representation before
adding further contract syntax. Preserve the checked Stage 2.3 reader as a
regression. The [reference design](#reference-values-in-vir) specifies the
required compiler interface and migration order.

Use the [language specification](LOAN-CONTRACTS.md) for clause meaning,
the [guide](README.md) for the semantic model and the [audit](REQUIREMENTS.md)
for independent tests. This document specifies the implementation order and
invariants. Descriptions of current code identify starting points. Everything
under a required change is work to verify or implement.

## Reference values in VIR

Follow [Type and value decorations in Verus VIR](TYPE-AND-VALUE-DECORATIONS.md).
It defines the source types, typed values, monitor, provenance, lowering
laws and migration gates. Preserve the source decorations. Build the
recursive V translation (`vir/src/loan_check/verification_types.rs`)
before physical instrumentation. Inspect `crate-loan-types.vir` under
`--log vir`. The existing `LoanValue` path below still serves the physical
checker until value elaboration and erasure consume the translated VIR. Require the [representation audit](REQUIREMENTS.md#reference-representation-gate)
before extending contract syntax.

## Stage 2.4a implementation checkpoint

Keep three changes independently testable. Preserve ordinary Verus
behavior at every step.

1. **Represent values.** Inspect constructors and projections in the private
   VIR. Require a typed evidence operand on every constructed reference.
   Distinguish pending operands from initialized evidence.
2. **Implement operations.** Supply evidence at inputs and retags. Preserve
   it through moves, projections, calls and returns. Update the selected
   current value while preserving the outer evidence and prophecy. Lower
   the recursive values and check that erasure preserves ordinary behavior.
   Reject unresolved operands before relying on the new path.
3. **Add assertions.** Only after establishing the operations, generate
   the additional monitor obligations over initialized evidence. Test both
   permitted and rejected accesses, including unsupported operations.

The current operations (`vir/src/loan_check/verification_types/events.rs`)
are visible in the private VIR. See [stable evidence and changing state](TYPE-AND-VALUE-DECORATIONS.md#stable-evidence-and-changing-state)
for the supported cases and remaining gaps. Inspect `ghost_events` in
the loan harness for per-function checks, including the ordering of
protector ends and caller delivery. These checks complement the ordinary
SST and AIR tests, which still exercise the legacy checker.

Start with `vir/src/loan_check/verification_types.rs`
and `vir/src/loan_check/source_layout.rs`. The
[query](../../rust_verify/src/query.rs) retains the typed intermediate and
passes its source layouts to the physical checker. Slice-span checks consume
the stride from the translated reference. Keep the source element as the
type argument to symbolic size queries. Do not use a layout fact as evidence
of initialization, permission or liveness. Run `cargo test -p vir --lib`
and the `reference_values` tests in the loan harness.

### Legacy physical checker

Inspect `crate-loan-values.vir` under `--log vir` to see which parameter,
initializer, deferred and pattern bindings entered the plan. Check the
[builder and reconciliation pass](../../vir/src/loan_check/physical/reference_value.rs)
against the emitted body, then inspect SST and final AIR for both projections.
A planned binding can fail to lower. Even a matching declaration cannot
establish that all uses are dominated by the right definition.

Inspect `Aggregate` entries for named constructors and temporary match
inputs. Look for `Transfer` entries for nested tuple paths on input,
local and result bindings. Test field reordering with equal payloads and
compare the published source trees to the independently typed result
paths. Check that the original pointer qualifier survives extraction of
the block tail.

For guarded raw transfers, compare each `LoanSource::If` with the Boolean
formal in the provider. Validate both alternatives against the original
pointee types and nested lifetimes on publication and import. At calls
instantiate both the assumed relation and the new summary using the actual
guard. The binary encoding (`vir/src/ast/loan_sources.rs`) keeps flat
indices for unconditional transfers. A conditional emits both subtrees,
then a reserved marker and the guard parameter. Reject missing operands
and validate the decoded result count against the signature. Check the
[guarded tests](../../rust_verify_test/tests/loans/reference_values.rs)
for inversion, composition, tuple correlation and missing exports.
For branching arguments, inspect the ordered operand bindings and both
projections of each selected product. The original guard and copied
payload must survive even when source locations coincide. Reject a
conditional retag or write until its effects are included in the relation.
Inspect the final AIR result equation as well as the tag proof. Every
returned reference or raw pointer must use its saved payload projection.

For local reference arrays, inspect the indexed lowering (`vir/src/loan_check/physical/indexed.rs`).
Check that the SST for `a[i][j]` reads the pointer slot before reading the
selected target. Inspect the AIR update for `a[i] = r` and `*a[i] = v`.
Only slot replacement changes the stored evidence. Require one update
containing the new payload and the new path. A later update through
the pointer must project both fields from the same preceding array.
For a reference-valued `if` initializer, find the `Choice` entry and
compare its source tree with the constructor in each incoming arm.
Inspect both AIR projections of the joined value. The independent check
covers branch structure, spans and types. Matching spans alone cannot
establish provenance. Test a write of equal
data to a sibling element and to the selected element. The latter must
invalidate the shared path even when the ordinary postcondition holds.

For mutable local records (`rust_verify_test/tests/loans/fixtures/reference_values/stored_pair.rs`),
check the declared field identity even when constructor order differs.
Compare the planned and emitted replacements with the exact holder and
field projection. For direct shared dereferences the AIR check must use
both fields of the same product version after a branch. This does not
yet prove that every replacement is dominated by the intended guard.

For local reborrows (`rust_verify_test/tests/loans/fixtures/reference_values/alias_chain.rs`),
inspect the Storage entries linking the two receivers to one owner.
Keep the receiver's slot access and the loaded pointer's target access
distinct. Check that the stored payload comes from the writing receiver's
updated current projection. Retain resolution statements when recognizing
the borrow inside EvalAndResolve. Exercise both a stale receiver and a
stale target in the mode without lifetime checking.

Continue with typed evidence for outstanding temporary and nested
occurrences, movable aliases, effectful indices and joins. Verify the
selected origin on every incoming edge. Keep Rust resource paths intact through move checking.
Independently inventory implicit effects before erasure. A declaration count
cannot establish that each access, release or drop was checked.

## Stage 2.3 implementation checkpoint

The first patch implements the restricted [reader](../../rust_verify_test/tests/loans/fixtures/clauses/reader.rs).
`extract_entry` splits ordinary conjuncts and records the named formal index
in `LoanSignature.readable_input`. Rebuild dependencies after this change to
serialized VIR. The index declares an obligation. Only the checked scalar
effect authorizes a call. The provider proves the implication from its
existing entry domain to `access_ok(M, parent, false)` before creating the
protected path. This avoids adding a new trusted premise.

Both direct shared scalar and shared frame calls lower that same observation.
`check_entry_calls` compares source call sites with emitted assertion counts
by span ID, including when instrumentation falls back to the original body.
This is a coverage check. Inspect SST for the operand and order as well.
[Reader regressions](../../rust_verify_test/tests/loans/clauses.rs) cover cross-crate
forwarding, ordinary imports, precondition splitting and an export without
a verified effect.

After the reference migration, generalize the entry language to normalized
clauses over multiple inputs and shared guards. Preserve the original entry
timing. Any stronger requirement needs its own discharge rule.

## Stage 2.3 regression baseline

| Change | Where to start | Completion evidence |
| --- | --- | --- |
| Capture a requirement on a named shared scalar parameter | [Context validation](../../vir/src/loan_check/surface.rs#L157), [contract extraction](../../vir/src/loan_check/public_spans.rs#L9) | Reject invalid uses at the offending expression. Preserve ordinary value clauses. |
| Check one entry state on both sides | [Physical entry](../../vir/src/loan_check/physical.rs#L568), [monitor predicates](../../vstd/loans.rs#L234) | The consumer asserts the instantiated requirement before entry retags. The provider uses it only at the matching boundary. |
| Transport checked evidence | [Verifier export](../../rust_verify/src/verifier.rs#L2712), [signature recording](../../rust_verify/src/loan_signature.rs#L136) | A separately compiled client succeeds with the evidence and loses its dependent proof without it. |
| Exercise composition | [Clause tests](../../rust_verify_test/tests/loans/clauses.rs), [modular tests](../../rust_verify_test/tests/loans/modular.rs) | Forward through another function. Discard a result. Check the following read. Inspect all three sites in SST. |

Add the tests before broadening acceptance. For each extension first record the
unsupported-signature error on its positive case. Replace it with a checked
success only after the emitted caller obligation and provider proof are visible.
Keep the existing negative case for a mutable reservation that allows reading
without proving immediate writing.

## 1. Translate and retain the contract

### Frontend and typed data

Record type, mutability, lifetime binders, paths and layout while rustc still
has them. [loan_signature.rs](../../rust_verify/src/loan_signature.rs) records
signature shape and occurrences. Resolve declaration identities rather than
matching source text. Keep binder scope and variance. Never manufacture a
lender by finding the first compatible lifetime. Reject an unknown layout
before issuing a width-dependent proof.

Represent the transition `(V, M) → (V', M')` over shared values and monitor
snapshots for a fixed watch I. Use typed nodes with the following information. These are
logical fields, independent of the chosen Rust struct names.

| Field | Contents |
| --- | --- |
| Binders | Type and region parameters, saved argument indices, return slot, store paths, layout parameters and scoped private witnesses. |
| Entry | Shared value and resource requirements, well-formed pointer facts and local instances of public loan requirements. |
| Exit | Shared choices, results, changed stores, ownership transfers, required origins, local transition and permission clauses. |
| Evidence | Declaring item, checked interface version, trust status, source spans and proof dependencies. Keep diagnostic identifiers out of logical equality. |

Build one formula representation for authored clauses, inferred summaries and
imported contracts. Expose read-only ghost observations and predicates in
ordinary contracts. Bind `loans::monitor()` to the unique state variable
at the observation point and its `old` form to the saved input. Track
watch dependence through user-defined spec functions and imports.
Sequencing, implicit operations and private intermediate witnesses belong
to compiler lowering. The public language has no event scripts. Keep terms typed by
observation point. Resolve aliases before testing the grammar. Keep a stable
mapping from formal path to actual operand. A pointer argument may occur
twice. Both occurrences refer to the saved actual with their own ordered
entry operations.

### Extract entry clauses without creating assumptions

1. Walk the original header while the function and its source spans are available.
   Reuse the split of mixed top-level conjunctions in `take_spatial_ensures`.
   Preserve both ordinary and spatial parts. Never split guarded outcomes in a
   way that drops their guard.
2. Extend `check_context` and `positive_clauses` for the admitted direct
   requirement. Initially accept a named shared scalar formal. Check the
   operand type, initialization and boundary. Preserve existing callback
   extraction. Reject unsupported forms specifically.
3. Bind the observation to a formal index and projection path. Factor the
   logic in `Contract::new` and `instantiate` so that an entry clause needs
   no return binder. Keep snapshots separate from the current expression.
4. Lower `readable(p)` to the read guard on the saved incoming PtrInfo and M.
   A query creates no read event. Materializing the argument and retagging it
   can each create an event. Do not conflate these three operations.
5. Consume each observation exactly once in a checked context. Preserve
   `reject_residual` as a final check. A removed precondition must survive
   on every verification path that could otherwise assume the provider's
   guarantees. If an ordinary client cannot establish the premise, withhold
   the dependent guarantee or reject that interface.

Explicit loan requirements on internal helpers are justified at every caller.
For an exported safe entry, prove any additional safety premise from the public
contract available to all admitted clients or restrict the interface. Do not
silently strengthen the obligations of unverified Rust callers.

## 2. Instrument typed places

### Places, stores and geometry

Resolve an lvalue once to an owner or dereference, a path, type, offset and
width. Apply each displacement in allocation coordinates. For a stored
pointer, first check the **slot** using the enclosing path. Obtain the
referent path from the selected payload. Never use the slot's allocation as
the referent's. See [stored.rs](../../vir/src/loan_check/physical/stored.rs)
and [variants.rs](../../vir/src/loan_check/physical/variants.rs).

For `m.item = Some(b)`, evaluate the RHS and destination in Rust order.
Check the projected write. Replace the complete inner pair. Reconstruct the
variant, record and current payload, retaining m's PtrInfo and future. Invalidate
cached origin and permission facts for affected paths, including aliases.
For a move invalidate the source according to the original move analysis.
A copy carries its PtrInfo until a required retag supplies a child.

Use actual target size, padding and offsets. Keep `lo,hi` and `alo,ahi` distinct.
Require checked bounds for every access. Recompute typed slice endpoints
from the independent count and stride. Preserve the count for zero-sized
elements. Check raw offset formation separately from its eventual use.
Follow [slice_effect.rs](../../vir/src/loan_check/physical/slice_effect.rs).
An inaccessible dynamic size blocks that operation. A guessed width of one
can hide overlap.

## 3. Instrument ordered events

Extend [the physical pass](../../vir/src/loan_check/physical.rs) after mode
checking and resolution inference. Use the source operation's span on each
assertion. Save operands once. Emit guard and successor from identical
pre-state temporaries, in that order. Keep the fixed tuple (allocation,
byte, L, P) unchanged even across calls. Never reset it to make a proof pass.

| Event | Required steps |
| --- | --- |
| Owner begins | Allocate a fresh dynamic name. Bind owner PtrInfo. Assert `fresh_ok` then apply `after_alloc`. Track active owners by scope. Repeated visits to a site need distinct names. |
| Read or write | Compute the complete projected span, assert `access_ok`, then use `after_access`. On a hit the L bit selects own or foreign and the P bit controls history. An equal-value store is still a write. |
| Borrow or argument retag | Compute the new span and initial permission for the watched byte. Assert `borrow_ok`, use `borrowed` and construct `child` from the same parent, name and incoming monitor. Set protection for the required call argument. |
| Two-phase receiver | Preserve the reservation point before evaluating later arguments. Distinguish the Rust activation point and the Tree Borrows event that first writes. Never insert a synthetic write merely for taking a mutable reference. |
| Transfer or reborrow | Follow explicit event semantics. Never replay a creation read while projecting a value. Preserve the incoming path on a pure transfer. |
| Exit | Save the result before destroying locals. Process departing owners in reverse order at the appropriate scope. Apply each required `leave_ok` and `end_access` while all protectors of this frame remain live. Then `unprotect` this frame only. |
| Storage ends | Prove ownership and full range. Check `dealloc_ok` before `after_dealloc`. Do not equate dropping a pointer slot with freeing its target. |

Track `loan_permission, loan_accessed, loan_protection` and `protector_history, protector_created, protector_active, protector_above_loan, protector_is_cell` independently.
When L is created set `protector_above_loan` from its parent's P bit. A release may affect
a competing L created after the last write through P. Preserve that earlier
history. The [protector proof](lean/Protectors.lean) uses a family invariant.
Do not assume that every single choice of P precisely simulates release.

### Heap and tracked resources

Keep [tracked resource checking](../../vir/src/loan_check/retained.rs) on
original move paths. Bind retained dependencies to resource identities across
moves, partial moves, forwards and returns. A proof-only ownership transfer
can invalidate a dependent reference even for a zero-byte resource. A spec
observation creates no executable access. A new guard cannot revive an old
dependency by matching its type.

For future heap support bind [allocator evidence](../../vstd/raw_ptr.rs#L910)
to the same shared fresh allocation as the monitor root. Represent initialization
and disposal rights separately. Prove destructor effects, consume matching
ownership on free and end affected loans. Address reuse needs a distinct
identity. Test dangling copies, protected disposal, repeated free and
conditional ownership transfer. Keep this extension outside the first
reader patch. The disposal proof (`docs/loans/lean/Deallocation.lean`) handles one
allocation with ordinary bytes. The shared liveness guard is mandatory
even if its byte domain is empty. The allocation-wide policy assumes a
nonempty domain and consistent protection across bytes.

At entry, capture immutable protector strength with the fresh tag.
Consult [Miri's retag policy](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/mod.rs)
to decide whether protection applies. For protected Box arguments record
weak, for protected references record strong. The monitor stores this
distinction in `loan_protection` on L. Both
kinds participate in ordinary accesses and end accesses. A provider cannot
choose the strength at disposal. Preserve it across calls and moves.
Reject unsupported retag cases and disposal through unmodeled paths.

For the Miri target, check the full write under all protectors first.
On ordinary bytes reject a still-protected strong L if the write's
**output** log says seen. This includes the first own write. Only then
retire the tree. Keep liveness correlated with every outcome. Never try
to release an already retired tree. See `free_iff` and `modular_sound`.
The [Rocq artifact](https://doi.org/10.5281/zenodo.15002703) uses a
different second guard. In `simuliris/theories/tree_borrows/bor_semantics.v`
compare `pointer_kind_to_strength`, `memory_deallocate` and `DeallocIS`.
The proof of `history_event` preserves the equivalence of Active and a
recorded write for protected tags starting with consistent history.
Equivalence of the ancestor traversal still needs a separate argument.

## 4. Check the provider and instantiate the call

Start at [instrumentation dispatch](../../vir/src/loan_check/physical.rs#L3334).
Review [shared returns](../../vir/src/loan_check/physical/shared_return.rs),
[argument groups](../../vir/src/loan_check/physical/shared_group.rs) and
[record effects](../../vir/src/loan_check/physical/record_effect.rs) as existing
producers of facts. Translate their evidence into the common formula
representation. Add no special reader, identity, projection or callback
contract kind. Keep old lowering only for cases with an explicit equivalence
argument or a visibly restricted scope.

### Provider proof

Quantify over legal input values, ownership, pointer records and an arbitrary
incoming watch state satisfying the invariant and public entry. For a
borrowed input the caller may already have arbitrarily many loans. Initializing
a private empty monitor would lose them. Reserve `initial_state` for justified
isolated roots.

Execute the argument retags in order. Check every body event, even on paths
that diverge. Materialize the result under protection. Complete scope exits
and releases. At each normal exit prove **one** relation on the actual shared
outputs, updated resources and stores, result projections and outgoing state.
Prove preserved components explicitly. Hide internal names. A caller must
not need to supply a different number of witnesses after an internal reborrow
is added.

For a recursive group install provisional contracts only for induction under
the verifier's recursion rules. Discharge every body against that interface
before publishing any member. Reject unsupported recursion until the induction
and freshness arguments exist.

### Consumer proof

```text
evaluate actuals exactly once, including their access checks
save V and M at the agreed boundary
assert Entry(I, V, M)
choose arbitrary allowed shared V' and local M'
assume Exit(I, V, M, V', M') from checked evidence
install outgoing stores, ownership and M' together
check required delivery retags and continue
```

The choice stands for universal reasoning over possible exits. Use the same
shared selection for all clauses. Never use one witness for the returned
path and another for the outgoing store. If the proof reasons watch by watch,
justify which outcomes are common or retain a conservative overapproximation.
[A comparison of the two rules](lean/ModularLoans.lean#L196) identifies the
extra agreement obligation for precision. A local existential choice cannot
select a convenient global execution.

If the provider summary already includes protected entry and release,
applying those events again in the consumer would change the trace. Bind
the result to the prepared return path, then check only the caller's delivery
events. Discarding the result hides its value. It does not erase the entry
obligation, stores or history. For a void reader, inspect how a foreign read
affects an existing active loan even when the integer is unchanged.

### Metadata and trust

Keep proof candidates separate from exportable evidence. Extend the existing
loan signature and [export path](../../rust_verify/src/verifier.rs#L2712).
Serialize checked normalized formulas, formal paths, snapshot conventions,
binder scopes, layout parameters and version. Do not serialize provider-local
variable identities as consumer obligations. Preserve diagnostic source
locations separately.

On import, validate interface identity, substitution, expected layout,
evidence version and availability. Keep verified mode L exports distinct
from trusted external assumptions. Failed runs, selection-only verification,
ordinary metadata and a B-only proof cannot mint a checked provider summary.
Require a usable proof before consuming a stronger effect. Incomplete metadata
must never become an identity transition. Exercise provider replacement and
an isolated consumer with no source or body available.

## 5. Loops and nonlocal control flow

Use [loop references](../../vir/src/loan_check/physical/loop_refs.rs),
[parameter loops](../../vir/src/loan_check/physical/parameter_loop.rs)
and [history tracking](../../vir/src/loan_check/physical/loop_history.rs)
as the starting points. Determine which owners, pointers, resources and
protector histories can survive to the header. For each live reference
retain its current path, valid geometry, origin alternatives and the
permissions required by the next iteration. A saved reference reassigned
through another reference must follow its new tag. An old owner-path equality
cannot serve as an invariant after that assignment.

1. Prove header facts from the preheader. Use the same arbitrary watch.
2. Havoc modified components together. Retain proved invariants and frame
   facts. Include stores reachable through aliases.
3. Generate fresh allocation and loan names on repeated visits. A static site
   identifies an operation, not a dynamic loan. Maintain enough history for
   tags that survive the iteration.
4. Check preservation at normal backedges and `continue`. At `break` and
   early return, perform only the cleanup for departed scopes. Preserve
   enclosing protectors. Reject unsupported unwind paths explicitly.
5. When inference loses an origin, request a clause about the current pointer
   or conservatively drop the fact. Never restore the original path by fiat.

For an untouched component, prove preservation as in [pointwise
framing](POINTWISE-FRAMING.md). A history bit already set on entry cannot
prove absence of new writes. Give each such query an independent observation
interval. Keep the underlying loan and protector histories intact.

## 6. Lowering, diagnostics and regression work

Follow [VIR to SST](../../vir/src/ast_to_sst.rs#L4364) through mutable
resolution and [SST to AIR](../../vir/src/sst_to_air.rs#L2269) through nested
updates. Preserve projections in temporaries and snapshots. The existing
[mutable update axioms](../../vir/src/prelude.rs#L258) establish new current
and unchanged future. For a nested mutable value, update the ordinary
and evidence currents together. Preserve both futures and the outer PtrInfo.
For a complete replacement test that the new information travels with the
new payload. Inspect triggers and generic boxing
when a projection leaves a datatype. Never infer ancestry from SMT value
equality.

Record each operation's source span, attempted rule, actual lowering,
guard and coverage result. Diagnose evaluation failures at the argument,
missing entry at the call, invalid exit at the return, unsupported transfer
at the first lost path, release conflict at exit with the protected
argument, and missing evidence at the importing use. Keep timeout and
unknown distinct. When a required site has no lowering, block that site
even if the enclosing function has other successful checks.

Run from `verus/source` after activating the toolchain.

```sh
source ../tools/activate
vargo build
vargo test -p rust_verify_test --test loans -- clauses:: modular:: reference_values::
vargo test -p rust_verify_test --test loans -- --include-ignored --test-threads=8
vargo test -p rust_verify_test --test mut_refs --test mut_refs_old --test mut_refs_slices_arrays --test raw_ptrs
python3 docs/loans/check.py --all
```

Use the [test harness](../../rust_verify_test/tests/loans/README.md) to compare
verdicts, coverage and generated assertions. Run paired positives and
negatives before updating any expected messages. Record the pre-change count
and explain every change. Follow [requirements 26–32](REQUIREMENTS.md)
before claiming a general implementation.

## 7. Preserve the Stage 3 boundary

A function pointer carries its verified interface. At assignment propagate
the source contract to an unannotated destination. Otherwise prove that
destination requirements imply source requirements and that source outcomes
under the admitted entry imply the destination guarantees. A proof-only
conversion must add no runtime access. Preserve any missing lifetime condition
as a typed residual only in an interface that can enforce it at every use.
Check every call, including discarded results, with its own region instantiation.
An origin still requires an independent provider proof.

Through joins preserve a shared guard and the complete correlated branches
when possible. Otherwise require both admissions and allow the union of
complete exits. If that relation cannot be represented, require an explicit
interface. Compute a sound fixed point for copies, stores, loads and loops or
reject the unresolved use. No depth limit may silently clear a pending check.

Lower the [specialized callback machinery](../../vir/src/loan_check/callable.rs)
through the common contract. Verify an applier once with a symbolic contract
parameter and carry that same parameter through forwarding and repeated
invocations. Connect to `call_requires` and `call_ensures`. Preserve receiver
and capture dependencies. Test the same compiled consumer with two providers
and a third that fails refinement. Keep [indirect-call tracking](../../vir/src/loan_check/fn_pointer.rs)
separate from the provider proof. Recovering a target or a dependency
index alone never entitles the caller to an effect.
