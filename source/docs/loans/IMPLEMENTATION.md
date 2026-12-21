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

**Decision.** Preserve mainline's source types and decorations. Add a typed,
verification-only value representation before loan instrumentation. Every
supported path to a reference must produce one value from which the verifier
can project both the original Verus semantics and the ghost `loans::PtrInfo`.
The same rule applies to parameters, temporaries, fields, array elements,
mutable snapshots and results. A variable name is never the identity of a loan.

This section is the implementation target. The current tree calls the ghost
record [`loans::Ptr`](../../vstd/loans.rs#L56). The proposed rename and VIR
nodes below are still to be implemented. The scope is data references and raw
data pointers. Leave callable representation and contract extensions for
separate changes.

### 1. Why a new type decoration cannot work

Take two distinct locals with equal contents.

```rust,ignore
let x = 7u32;
let y = 7u32;
let a = &x;
let b = &y;
```

The frontend gives a and b the same decorated type. The ordinary value
encoding can identify their values. If we declare a solver function
`info : ordinary_ref -> PtrInfo`, congruence then forces
`info(a) == info(b)`. Even a perfectly fresh loan generator cannot undo
that implication. A type argument cannot distinguish two dynamic borrows
at one site either.

Mainline [translates source types](../../rust_verify/src/rust_to_vir_base.rs#L985)
using the following constructors. Keep them unchanged for source typing.

| Rust | Source VIR, abbreviated | Existing solver representation |
| --- | --- | --- |
| `&T` | `Decorate(Ref, None, T)` | Same value sort as T. Shared dereferences are ordinarily implicit. |
| `&mut T` | `MutRef(T)` | Abstract `Poly` value with current and future projections. |
| `*mut T` | `Primitive(Ptr, [T])` | A pointer value with its own sort when monomorphic, boxed where required. |
| `*const T` | `Decorate(ConstPtr, None, Primitive(Ptr, [T]))` | Same underlying pointer sort as the mutable raw pointer. |

The distinction is visible in two separate functions. [`typ_to_air`](../../vir/src/sst_to_air.rs#L149)
strips decorations when selecting a value sort. [`typ_to_ids`](../../vir/src/sst_to_air.rs#L326)
can retain them when constructing type identities. Adding dynamic evidence to
`TypDecoration`, its allocator argument or the type ID would give the wrong
semantics in both places. Keep trait selection, type equality, source layout,
type substitution and user-visible diagnostics on the original type.

For comparison, the pinned upstream sources are [VIR types](https://github.com/verus-lang/verus/blob/462108d3a767b9538586c705bf3e5b523518f6b8/source/vir/src/ast.rs#L231-L396),
[implicit places](https://github.com/verus-lang/verus/blob/462108d3a767b9538586c705bf3e5b523518f6b8/source/vir/src/ast.rs#L1441-L1476)
and [mutable borrow lowering](https://github.com/verus-lang/verus/blob/462108d3a767b9538586c705bf3e5b523518f6b8/source/vir/src/ast_to_sst.rs#L4328-L4375).

### 2. The ghost record and its interpretation

Rename the ghost record and references to its type in vstd, the monitor,
transfer helpers and fixtures. Keep [`Primitive::Ptr`](../../vir/src/ast.rs#L317)
and [`raw_ptr::PtrData<T>`](../../vstd/raw_ptr.rs#L91) unchanged. Use
`info` for the whole record and `tag` for the dynamic identity within it.
The following layout preserves the existing monitor operations.

```text
PtrInfo {
    tag: Loan, alloc: Loan,
    lo: int, hi: int, alo: int, ahi: int,
    under: bool, under_t: bool
}
```

| Component | Who chooses it | Stability |
| --- | --- | --- |
| `tag` | Allocation or retag event | Same dynamic name for this occurrence in a shared execution. |
| `alloc` | Allocation event | Stable across projection. Reuse of an address needs a fresh identity. |
| `[lo,hi)` | Referent offset and layout including dynamic length | Changes with the designated place. |
| `[alo,ahi)` | Backing allocation | Survives a subslice or field projection within the allocation. |
| `under`, `under_t` | Interpretation of the path for the fixed watch I | May differ across watches of the **same** reference. |

There are three different logical objects. `Loan` names a node. The public
`Tag` is an opaque observation consumed by checked clauses. `PtrInfo` is
the internal evidence for that pointer under I. Do not store a second Tag
beside the record. Compile `below_tags(tag(c),tag(p))` from the two original
paths before ordinary value simplification. The internal ancestry predicate
needs more information than the two name fields alone.

For one execution, fix shared branch choices, names of visible allocations
and loans, ordinary values, geometry and metadata. Then quantify over
`I = (allocation, byte, W, T)`. In each instance the wrapper contains
`info_I`. For a child k derived from q on the same designated range,

```text
child.info_I.tag     = k
child.info_I.under   = q.info_I.under   || k == W
child.info_I.under_t = q.info_I.under_t || k == T
```

This is a relation between executions of the encoding. A solver query for
one watch needs no global map of all watches. Shared outputs must still have
a common witness. The contract cannot select an allocation, a returned branch
or a stored origin by testing a local bit. Permissions, protector flags and
histories live in the changing `Mon`. Copies of a reference must consult
the current monitor on each use.

### 3. Required VIR interface

Use a single verification type constructor `TypX::LoanValue(source: Typ)`.
Write `V(S)` for it and `O(S)` for the ordinary Verus representation of S.
The source type includes its decorations. In the verification copy, normalize
`V(S)` to `O(S)` only when S is known to contain no pointer evidence.
An unresolved type parameter does not justify this optimization.

Derive the four wrapper kinds from the original outer constructor before
calling any helper that strips decorations. Treat a const raw pointer as one
raw value. Never wrap its inner primitive a second time. Keep all unrelated
decorations, including `Tracked` and `Ghost`, on the appropriate source path.
Only wrap actual reference-bearing data. Compiler-generated monitor values
and evidence fields are outside the translation.

The names below specify the proposed typed interface. Each operation is a
compiler node or checked builder with a single lowering. Only the compiler
can construct an arbitrary wrapper or access its internal evidence.

```text
SharedNew    (V(T), PtrInfo)                 -> V(&T)
SharedValue  (V(&T))                         -> V(T)
MutNew       (V(T), fresh future, PtrInfo)   -> V(&mut T)
MutCurrent   (V(&mut T))                     -> V(T)
MutFuture    (V(&mut T))                     -> V(T)
MutUpdate    (V(&mut T), V(T))               -> V(&mut T)
RawNew       (O(R), PtrInfo)                 -> V(R)       R = *mut T or *const T
RawValue     (V(R))                          -> O(R)
RefInfo      (V(S))                          -> PtrInfo    S = any of the four
Erase        (V(S))                          -> O(S)       S = any supported type
```

`MutCurrent` and `MutFuture` extend the [existing projections](../../vir/src/ast.rs#L530).
Use `RefInfo` as the common projection, including for mutable references.
An entry snapshot saves the whole incoming wrapper. `old` selects that
snapshot. `final` uses the existing prophecy rules. Neither permits reading
a future tag as a current permission. Do not expose the private constructors,
future evidence or watch bits as ordinary spec functions.

Add handling in typed visitors, substitution, simplification, mode-sensitive
validation, pretty printing and the VIR to SST translation. Require the
source type of a projection to match the wrapper. Reject `RefInfo` on an
ordinary value, a bare tag, an inactive enum field or a missing producer.
Preserve source spans on every generated guard. Keep `DerefMut` and the
fork's [`DerefValue`](../../vir/src/ast.rs#L1483) until the corresponding
access has been classified. Distinguish a pure spec projection from a
Rust load through the same syntax.

#### Constructor and projection laws

Use definitional projections when lowering to products. The equations below
are proof obligations for any optimized encoding. Quantify over well-formed
inputs with justified origins only. Constructor calls here are internal
proof terms. They do not perform a second borrow or memory access.

```text
SharedValue(SharedNew(v,p)) = v
RefInfo(SharedNew(v,p))     = p
RawValue(RawNew(r,p))       = r
RefInfo(RawNew(r,p))        = p
MutCurrent(MutNew(v,f,p))   = v
MutFuture(MutNew(v,f,p))    = f
RefInfo(MutNew(v,f,p))      = p

MutCurrent(MutUpdate(m,v))  = v
MutFuture(MutUpdate(m,v))   = MutFuture(m)
RefInfo(MutUpdate(m,v))     = RefInfo(m)
```

Here f names the prediction allocated by mutable borrow lowering. The
source program cannot choose it. Treat `MutNew` as a binding with a fresh
result subject to these equations. Do not postulate an ordinary mutable
constructor for arbitrary v and f. Preserve the restrictions on prophetic
expressions in [mode checking](../../vir/src/modes.rs).

### 4. Concrete lowering without changing ordinary equality

Use one typed VIR value per binding. At lowering time represent it as a
private product of its ordinary value and evidence. This product is an
implementation detail of `LoanValue`. A source tuple pattern cannot destructure
it. The following equations specify the evidence type E recursively.

```text
V(S)                 lowers to (O(S), E(S))
E(scalar)            = unit
E(&T)                = (PtrInfo, E(T))
E(&mut T)            = (PtrInfo, MutRef<E(T)>)
E(*mut T)            = PtrInfo
E(*const T)          = PtrInfo
E((A,B))             = (E(A), E(B))
E(struct D)          = record of evidence for D's fields
E(enum D)            = same active variant with evidence for its fields
E([T; n]) or E([T])  = indexable evidence with the same logical length
```

Drop unit components when safe, including the inner mutable evidence for
a scalar referent. The ordinary component of `V(&mut T)` remains mainline's
abstract `MutRef<O(T)>`. The nested evidence component carries the current
and future evidence for **pointers stored in T**. Both projections use the
same borrow and resolution events. The outer PtrInfo is independent of the
nested update. This factoring avoids rebuilding an ordinary mutable reference
from its current and future values, which mainline does not guarantee is
possible.

For a shared reference, `SharedValue` combines the ordinary shared value
with its nested evidence. For mutable m with representation
`(u, (p, h))` and replacement value `(v, e)`, the rules are

```text
MutCurrent(m)          = (current(u), current(h))
MutFuture(m)           = (future(u),  future(h))
RefInfo(m)             = p
MutUpdate(m, (v,e))    = (update_current(u,v), (p, update_current(h,e)))
Erase(m)               = u
```

For a scalar m, h disappears. A write to its pointee leaves p unchanged.
Assigning a different reference to m replaces u and p together. For a
shared reborrow of a projected place, derive the child from the selected
parent's information and pair it with the saved projected value. Never
copy a parent's identity merely because the child span is equal.

Apply the [existing update axioms](../../vir/src/prelude.rs#L258) to the
ordinary component. Generate typed instances for private evidence or
equivalent projection equations. At the original [resolution point](../../vir/src/resolve_axioms.rs#L143)
join current and future for **both** u and h. The compiler must justify
that the same borrow has resolved before adding either equality. Never
resolve h early because it is ghost data. When borrowing a place, initialize
both currents from its one saved value and route both futures back to that
place at the original second phase. Preserve two-phase receiver evaluation
order. A reborrow gets its own new child and coupled prediction for the
subplace. Resolution changes no protector or loan permission by itself.

Maintain a well-formedness relation between O and E. Match discriminants,
lengths, type substitutions, pointer geometry and initialization. At
construction, copy, argument binding and result delivery prove preservation
of that relation. At a branch select both components with the same saved
guard. Do not pair a nondeterministically chosen evidence value with a
known payload. Only expose evidence from a checked producer or a justified
boundary assumption.

### 5. Erasure is the compatibility test

For each supported operation op, on every execution admitted by its checks,
require the following commuting diagram, including effects on the ordinary
store and the returned value.

```text
       V(inputs)    ── instrumented op under I ──► V(outputs)
           │                                           │
         Erase                                       Erase
           │                                           │
           ▼                                           ▼
       O(inputs)    ───── ordinary Verus op ─────► O(outputs)
```

For nondeterministic operations require each erased extended outcome to
be an allowed ordinary outcome with the same visible choices. Check that
admitted executions are covered separately. Throwing away every execution
would otherwise pass the diagram vacuously. This is a design obligation.
The Lean monitor proofs assume supplied events and do not establish this
compiler property.

Ordinary equality, spec function arguments, triggers, hashing by source
type, trait selection and ordinary imported interfaces use the appropriate
original projection. Keep wrapped values available for later uses. Never
use equality of erased values to rewrite an information projection. Internal
equality of two full wrappers is stronger and private. In particular,
`a == b` in the opening example gives no identity between their loan names.
Never expose equality of full private products as source-level structural
equality, even when they occur inside a datatype.

Keep the [raw pointer view](../../vstd/raw_ptr.rs#L187) on the ordinary
component. Preserve executable comparison of address and metadata and the
existing specification rules for abstract provenance. Do not equate
`raw_ptr::Provenance` with a loan name or assume distinct loan names imply
different addresses. A qualifier cast preserves the information record.
A wide-pointer cast must also account for any metadata change. A raw pointer
may be null, dangling or outside its allocation. Construction grants no
liveness or read access. For a raw origin with no justified PtrInfo, keep
ordinary verification available and report unsupported loan coverage at
the first operation requiring that evidence. Never invent a live root.
A general representation of exposed or unknown provenance is future work.

### 6. Follow one nested update end to end

Take `m: &mut Slot` with a field `item: Option<&u32>` and a counter. The
old and new referenced integers are both 7. P denotes the outer PtrInfo.
A and B are the actual stored paths after the relevant retags.

```text
                                  ordinary current     current evidence
before                            (0, Some(7))          ((), Some(A))
m.count = 1                       (1, Some(7))          ((), Some(A))
m.item = Some(b)                  (1, Some(7))          ((), Some(B))
m.item = None                     (1, None)             ((), None)

outer info throughout             P
both future projections           unchanged by each update
```

Resolve the destination place once. Evaluate the RHS in Rust order.
Check the slot write through P over the field's byte interval. Rebuild
the complete selected field and enclosing current payload in the same
step. A later match checks the slot through P and selects the corresponding
evidence arm. A read through the loaded path uses B or its justified child.
The `None` arm cannot project a path. An alias of the old payload keeps A,
subject to the current monitor. Equality of the two integers is irrelevant.

For recursive datatypes, memoize the evidence declaration before visiting
recursive fields. Preserve indirection at recursive edges. Do not expand a
raw pointee. For generics pass a private evidence type parameter alongside
the unchanged source parameter, instantiate it consistently and preserve
it through boxing and unboxing. An opaque imported type needs a certified
transfer interface. Missing evidence blocks dependent verification.

### 7. Pass order and migration gates

1. **Rename and baseline.** Rename the existing loan record to PtrInfo and
   update all ghost signatures, tests and serialization consumers in one
   patch. Rebuild vstd and imported fixtures. Verify unchanged semantics.
2. **Capture source facts.** Retain source types, dereferences, layout,
   move paths, evaluation order and resolution points through mode and
   resource checking. Freeze or remap their node identities before rewriting.
   Do not feed private products back into Rust ownership or lifetime analysis.
3. **Build typed values.** In the loan verification copy, elaborate signatures,
   parameter bindings, constructor results, places, aggregates and returns
   before the physical monitor pass. Use explicit evidence inputs for
   boundary values. Represent a pending retag as a typed producer whose
   guard, fresh name and successor the monitor pass must supply. No unbound
   producer may survive to SST.
4. **Instrument.** Start with the four leaf kinds, then fields, variants,
   indexed places and generic transfers. Make reads, stores, contracts
   and calls consume `RefInfo` of the saved operand. Do not re-evaluate a
   place. Bind provider exit before delivery and create the caller child
   only at the delivery event. Keep actuals, result, outgoing stores and
   monitor in one transition.
5. **Lower and compare.** Expand the typed operations into private products
   before ordinary solver lowering. Check [SST updates](../../vir/src/ast_to_sst.rs#L4364),
   [AIR reconstruction](../../vir/src/sst_to_air.rs#L2269), nested resolution
   and the original source-level equality. Verify no executable fields,
   extra executable calls or ABI changes.
6. **Retire migration paths.** [Late packing](../../vir/src/loan_check/physical/reference_value.rs#L30)
   currently requires a companion `loan_tag%` local. [Stored fields](../../vir/src/loan_check/physical/stored.rs)
   and [variants](../../vir/src/loan_check/physical/variants.rs) also have
   specialized handling. Remove each dependency once its consumers use
   the typed path. Temporary solver variables are fine. Reconstructing a
   reference's identity from a local name is forbidden on migrated paths.

Require a VIR dump **before** physical instrumentation showing a typed
producer and projection for each supported kind. Require SST and AIR after
lowering to demonstrate preservation. Seeing a tuple in final SST alone
does not meet this gate. Run the [reference regressions](../../rust_verify_test/tests/loans/reference_values.rs)
and [independent review checks](REQUIREMENTS.md#reference-representation-gate)
before expanding entry syntax. Record unsupported operations explicitly.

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
| Check one entry state on both sides | [Physical entry](../../vir/src/loan_check/physical.rs#L568), [monitor predicates](../../vstd/loans.rs#L226) | The consumer asserts the instantiated requirement before entry retags. The provider uses it only at the matching boundary. |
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
byte, W, T) unchanged even across calls. Never reset it to make a proof pass.

| Event | Required steps |
| --- | --- |
| Owner begins | Allocate a fresh dynamic name. Bind owner PtrInfo. Assert `fresh_ok` then apply `after_alloc`. Track active owners by scope. Repeated visits to a site need distinct names. |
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
