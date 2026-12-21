# Implementing modular loan verification in Verus

Work on **Stage 2 direct calls**. Start with a scalar reader whose author
writes `requires loans::readable(p)`. Keep the existing direct-call regression
suite running while migrating the compiler. Stage 3 must reuse the resulting
contract representation. Defer new function pointer features.

Use the [language specification](LOAN-CONTRACTS.md) for clause meaning,
the [guide](README.md) for the semantic model and the [audit](REQUIREMENTS.md)
for independent tests. This document specifies the implementation order and
invariants. Descriptions of current code identify starting points. Everything
under a required change is work to verify or implement.

## First patch series

| Change | Where to start | Completion evidence |
| --- | --- | --- |
| Capture a requirement on a named shared scalar parameter | [Context validation](../../vir/src/loan_check/surface.rs#L157), [contract extraction](../../vir/src/loan_check/public_spans.rs#L9) | Reject invalid uses at the offending expression. Preserve ordinary value clauses. |
| Check one entry state on both sides | [Physical entry](../../vir/src/loan_check/physical.rs#L568), [monitor predicates](../../vstd/loans.rs#L226) | The consumer asserts the instantiated requirement before entry retags. The provider uses it only at the matching boundary. |
| Transport checked evidence | [Verifier export](../../rust_verify/src/verifier.rs#L2712), [signature recording](../../rust_verify/src/loan_signature.rs#L136) | A separately compiled client succeeds with the evidence and loses its dependent proof without it. |
| Exercise composition | [Clause tests](../../rust_verify_test/tests/loans/clauses.rs), [modular tests](../../rust_verify_test/tests/loans/modular.rs) | Forward through another function. Discard a result. Check the following read. Inspect all three sites in SST. |

Add the tests before broadening acceptance. Start by recording today's
unsupported-signature error on the positive case. Replace it with a checked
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

Represent a contract over ordinary inputs X, outputs Y, fixed watch I and
snapshots M and N. Use typed nodes with the following information. These are
logical fields, independent of the chosen Rust struct names.

| Field | Contents |
| --- | --- |
| Binders | Type and region parameters, saved argument indices, return slot, store paths, layout parameters and scoped private witnesses. |
| Entry | Shared value and resource requirements, well-formed pointer facts and local instances of public loan requirements. |
| Exit | Shared choices, results, changed stores, ownership transfers, required origins, local transition and permission clauses. |
| Evidence | Declaring item, checked interface version, trust status, source spans and proof dependencies. Keep diagnostic identifiers out of logical equality. |

Build one formula representation for authored clauses, inferred summaries and
imported contracts. Supply projections, conjunction, shared guards, sequencing,
resource transfer, local witnesses and event relations. Keep terms typed by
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
4. Lower `readable(p)` to the read guard on the saved incoming Ptr and M.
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

## 2. Make every reference carry its evidence

The current [reference pass](../../vir/src/loan_check/physical/reference_value.rs)
packs eligible initialized locals after resource checking. It rewrites
expressions and places. [By-value flow](../../vir/src/loan_check/physical/flow.rs)
packs selected transfers. These are useful starting points. Packing after a
producer loses the tag cannot recover provenance.

Maintain one representation in the instrumented copy. Use VIR products with
the existing payload in field zero and a ghost [Ptr](../../vstd/loans.rs#L56)
in field one. Centralize construction, value projection, Ptr projection,
payload update and replacement. Hide tuple offsets from the rest of the pass.
Keep the original Rust ABI and ownership paths. Eliminate companion names
only after every reader consumes the same projection.

| Source | Preserve in field zero | Additional rule |
| --- | --- | --- |
| `&mut T` | `TypX::MutRef`, current and future | Resolve only the payload. Updating current keeps future and the outer Ptr. Preserve old snapshots separately. |
| `&T` | Shared payload and any wide metadata | Capture the path before decoration erasure or value simplification. |
| `*mut T` | Primitive pointer, address and metadata | Projection never loads or validates a T. |
| `*const T` | Const-qualified raw payload | Qualifier changes preserve provenance. Casting back cannot confer write permission. |

Transform the verification type recursively through tuples, fields, variants,
type arguments and function boundaries. Memoize datatype translation and
preserve recursive references to the translated type. Do not recursively
expand a linked structure. A variant stores only its active fields. Validate
the discriminant before projecting. Ensure pattern bindings transport the
same record as ordinary field access. Compare ordinary operands with their
original equality, including for aggregates, boxing and generics. Exclude
both ancestry bits and all other ghost fields. Preserve executable pointer
comparisons according to their source operation.

### Places, stores and geometry

Resolve an lvalue once to an owner or dereference, a path, type, offset and
width. Apply each displacement in allocation coordinates. For a stored
pointer, first check the **slot** using the enclosing path. Obtain the
referent path from the selected payload. Never use the slot's allocation as
the referent's. See [stored.rs](../../vir/src/loan_check/physical/stored.rs)
and [variants.rs](../../vir/src/loan_check/physical/variants.rs).

For `m.item = Some(b)`, evaluate the RHS and destination in Rust order.
Check the projected write. Replace the complete inner pair. Reconstruct the
variant, record and current payload, retaining m's Ptr and future. Invalidate
cached origin and permission facts for affected paths, including aliases.
For a move invalidate the source according to the original move analysis.
A copy carries its Ptr until a required retag supplies a child.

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
byte, W, T) unchanged even across calls. Never reset it to make a proof pass.

| Event | Required steps |
| --- | --- |
| Owner begins | Allocate a fresh dynamic name. Bind owner Ptr. Assert `fresh_ok` then apply `after_alloc`. Track active owners by scope. Repeated visits to a site need distinct names. |
| Read or write | Compute the complete projected span, assert `access_ok`, then use `after_access`. On a hit the W bit selects own or foreign and the T bit controls history. An equal-value store is still a write. |
| Borrow or argument retag | Compute the new span and initial permission for the watched byte. Assert `borrow_ok`, use `borrowed` and construct `child` from the same parent, name and incoming monitor. Set protection for the required call argument. |
| Two-phase receiver | Preserve the reservation point before evaluating later arguments. Distinguish the Rust activation point and the Tree Borrows event that first writes. Never insert a synthetic write merely for taking a mutable reference. |
| Transfer or reborrow | Follow explicit event semantics. Never replay a creation read while projecting a value. Preserve the incoming path on a pure transfer. |
| Exit | Save the result before destroying locals. Process departing owners in reverse order at the appropriate scope. Apply each required `leave_ok` and `end_access` while all protectors of this frame remain live. Then `unprotect` this frame only. |
| Storage ends | Prove ownership and full range. Check `dealloc_ok` before `after_dealloc`. Do not equate dropping a pointer slot with freeing its target. |

Track `ws, wacc, wprot` and `ta, tmade, tprot, tabove, tcell` independently.
When W is created set `tabove` from its parent's T bit. A release may affect
a competing W created after the last write through T. Preserve that earlier
history. The [protector proof](lean/Protectors.lean) uses a family invariant.
Do not assume that every single choice of T precisely simulates release.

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
reader patch. The current protector theorem omits these events.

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
save X and M at the agreed boundary
assert Entry(I, X, M)
choose arbitrary allowed shared Y and local N
assume Exit(I, X, M, Y, N) from checked evidence
install outgoing stores, ownership and N together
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
and unchanged future. Rebuilding field zero keeps field one unchanged.
Test both equations and Ptr preservation. For a complete replacement test
that the old Ptr is **not** retained. Inspect triggers and generic boxing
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
