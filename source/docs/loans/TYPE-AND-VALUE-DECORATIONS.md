# Type and value decorations in Verus VIR

**Stage 2.4a · Design prerequisite for modular loan verification**

A Rust type tells us how to interpret a pointer. Its value tells us which
borrow produced this particular pointer and which bytes it designates.
Whether we may use it depends on the current state of the borrow tree.
VIR, the typed Verus intermediate representation, must preserve these
three facts separately.

| Question | Authoritative representation | When it changes |
| --- | --- | --- |
| What kind of value is this? | Original decorated VIR type S | Static typing and substitution |
| Which path does this occurrence carry? | Recursive `V(S)` with embedded `PtrInfo` at each pointer leaf | Construction, retag, projection, replacement or transfer |
| Can this path perform the operation now? | Current monitor M plus shared validity, lifetime and resource facts | Every relevant program event |

This document is the implementation contract for reference representation.
The [contract language](LOAN-CONTRACTS.md) consumes these operations.
The [compiler plan](IMPLEMENTATION.md) and [audit](REQUIREMENTS.md#reference-representation-gate)
depend on the representation gate at the end.

## Reference values in VIR

**Decision.** Preserve mainline's source types and decorations. Add a typed,
verification-only value representation before loan instrumentation. Every
supported path to a reference must produce one value from which the verifier
can project both the original Verus semantics and the ghost `loans::PtrInfo`.
The same rule applies to parameters, temporaries, fields, array elements,
mutable snapshots and results. A variable name is never the identity of a loan.

The recursive type translation (`vir/src/loan_check/verification_types.rs`)
builds a separate verification VIR after source resolution inference. With
`--check-loans --log vir`, inspect `crate-loan-types.vir`. The declaration
of each wrapper has exactly one [PtrInfo](../../vstd/loans.rs#L64). Section 4
defines how declarations, including recursive and generic ones, compose.

### What the value translation does today

The value constructors (`vir/src/loan_check/verification_types/values.rs`)
build expressions in the private verification VIR. An ordinary shared borrow
constructs `SharedRef` from the borrowed value and one `info` operand. A
mutable borrow binds one native borrow once. Its current and future
projections populate separate fields of `MutRef`, with one outer `info`.
For example, in `&mut &u32` each projection has type `SharedRef<u32>`.
Replacing the inner reference can therefore change the current inner
evidence independently of the future inner evidence. A two-phase borrow
keeps its reservation in a deferred `LoanNew` until the parent call can
activate it. The new path does not implement activation yet.

A raw qualifier change constructs the destination wrapper from the
source's pointer and evidence projections. Both projections use the same
saved operand, including for wide pointers. Field types are checked against
the instantiated declarations. The VIR tests (`vir/src/loan_check/verification_types/tests.rs`)
exercise these invariants before physical instrumentation.

### Stable evidence and changing state

For the lifetime of one mutable reference, its outer `PtrInfo` is stable.
There is **no future outer tag**. Suppose `r: &mut &u32` and the program
does `*r = other`. In the verification value the assignment replaces
`r.current` with the entire shared wrapper for `other`. This changes the
inner pointer and its evidence together. The assignment leaves `r.info`
and the prophecy `r.future` alone. Resolution eventually relates the
final contents to that prophecy. A subsequent read of `**r` reads the
slot through `r.info`, then the pointee through `r.current.info`.

The event translation (`vir/src/loan_check/verification_types/events.rs`)
builds the following computations in the private VIR.

| Event | Computation |
| --- | --- |
| Addressable local with known width | Allocate a root name once at the binding. Use `after_alloc` and derive `owner` from its source byte width. A slot's allocation name is independent of any pointer it stores. |
| Project a field or element | Use `project` or `element` with source offsets and widths. Retain allocation and backing extent. Slice length remains ordinary metadata even for a zero stride. |
| Borrow a supported frozen place | Save the parent once. Compute `child` and `borrowed` from the same pre-state, name and range. Only the latter performs the creation read. |
| Read or write | Apply `after_access` to the current monitor. An ordinary write updates the selected place after evaluating the right-hand side. |
| Retag a reference at a boundary | Construct a new wrapper. Preserve the payload or both native mutable projections. Supply the newly computed child evidence. |
| Copy, move, or change a raw qualifier | Carry evidence with the value. No new loan is created by the qualifier change. |

For a direct call with an available translated body, private ghost
parameters carry the monitor and serial by mutable reference, and the
outer invocation key by value. These compiler-only parameters are added
after the recursive translation. They are outside the program's borrow
tree. Each executed allocation or retag consumes one serial. Freshness
across independent outer invocations still requires distinct keys.

The callee saves protected entry paths, prepares a reference result under
protection, performs **all** end accesses, then removes the protectors and
writes back the monitor and serial. Caller delivery is separate, including
when the result is discarded. See the call fixture (`rust_verify_test/tests/loans/fixtures/reference_values/ghost_call.rs`)
and the operation proofs (`rust_verify_test/tests/loans/fixtures/reference_values/ghost_state.rs`).

**Migration boundary.** This is a partial computation in the private VIR.
An unsupported borrow can still contain `LoanPending(kind, site)`. SST
rejects unresolved operands. Their absence alone cannot certify coverage.
Unknown layouts or interior mutability, complex places, by-reference
patterns, two-phase activation, imported or indirect calls, nested argument
and result retags, and storage disposal still need work. Some such events
are currently omitted from this intermediate. Its output must not be used
to discharge obligations until coverage is checked, the input invariants
are established and ordinary-value erasure and solver lowering are in place.
The physical checker still consumes source VIR and source layout facts.

### Legacy physical path

The [typed leaf plan](../../vir/src/loan_check/physical/reference_value.rs)
records input, initializer, deferred and pattern bindings before physical
summary discovery. Each selected producer must supply the original value
and a typed PtrInfo at its evaluation site. The physical pass uses the
resulting info projection directly. Ordinary payload expressions and
places are redirected after checking Rust move paths. Selected call results
use a typed temporary before delivery to the receiving binding. Before
accepting a summary, reconcile planned bindings against declarations in
the lowered body. Require one declaration of the expected product type
and the expected initialization form. VIR uses `&dyn Fn` for some function
handles. Exempt only handles independently classified by the call rules.

The [constructor pass](../../vir/src/loan_check/physical/variants.rs) handles
immutable local constructors and temporary match inputs for tuples and
selected generic records and enums. Each executable field of a supported
generic declaration is a type parameter. The declaration maps each
variant and field name to its parameter position. Initializer order may
differ. For example, the nested test (`rust_verify_test/tests/loans/fixtures/reference_values/aggregate.rs`)
stores two shared references with equal contents and a mutable reference.
Matching the second shared field must recover its own path. Invalidating
the first field's source leaves the second usable.

The [transfer pass](../../vir/src/loan_check/physical/flow.rs) also checks
planned tuple positions on parameters, immutable locals and results.
For a permutation, the destination type comes from the result declaration
while provenance comes from the actual operand. A raw qualifier adjustment
or shared reborrow may be visible only on the surrounding block. Retain its
type when extracting the final operand and validate the adjustment.

The indexed pass (`vir/src/loan_check/physical/indexed.rs`) handles
local array literals of thin shared or mutable references to supported
fixed-size targets. For `a: [&[u32; 2]; 2]` the plan records
`[LoanValue(&[u32; 2]); 2]`. Consider the nested read (`rust_verify_test/tests/loans/fixtures/reference_values/nested_idx.rs`)
`a[i][j]`. Two different allocations can matter to the very same expression.

```text
array storage      [ slot 0 | slot 1 ]    read slot i at pointer width
                         │
selected PtrInfo         └────────────► [ word 0 | word 1 ]   read word j
```

The outer array owns the slots. The selected element supplies the target
tag, span and extent. Check both indices against their respective lengths.
Computing a fixed length must never evaluate the access a second time.
For slot replacement (`rust_verify_test/tests/loans/fixtures/reference_values/slot_join.rs`)
evaluate the new value first, then check the slot. If resolution inference
marked the assignment, resolve only the displaced Rust payload at that
point. Install the new payload and its path with one array update. Writing
through a mutable element updates its current value, preserving its future
and path.

A mutable choice (`rust_verify_test/tests/loans/fixtures/reference_values/choose_mut.rs`)
or shared choice (`rust_verify_test/tests/loans/fixtures/reference_values/choose_shared.rs`)
can produce a whole pair on each edge of an `if`. Evaluate the guard
once and construct the pair inside the chosen arm. Both projections
then use the same saved result. The pre-instrumentation plan records
these initializers as `Choice` and reconciliation checks each corresponding
constructor, including nested branches (`rust_verify_test/tests/loans/fixtures/reference_values/nested_join.rs`).
This checks the shape of the generated code. It leaves semantic origin
and dominance to be established. General blocks, loops and arbitrary
aggregate joins still need independent coverage.

The plan remains partial. In particular, general indexed and recursive
storage, nested replacement, opaque imports and resolution of evidence in
mutable aggregate fields still require work. Checking declaration types
does not prove event coverage or the validity of every origin.

## 1. Why a type decoration alone cannot carry a loan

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

## 2. The ghost record and its interpretation

Use PtrInfo throughout vstd, the monitor, transfer helpers and fixtures. Keep [`Primitive::Ptr`](../../vir/src/ast.rs#L317)
and [`raw_ptr::PtrData<T>`](../../vstd/raw_ptr.rs#L91) unchanged. Use
`info` for the whole record and `tag` for the dynamic identity within it.
Use this exact record for a pointer with established allocation provenance.

```text
PtrInfo {
    tag: Loan, alloc: Loan,
    lo: int, hi: int, alo: int, ahi: int,
    below_loan: bool, below_protector: bool
}
```

| Component | Who chooses it | Stability |
| --- | --- | --- |
| `tag` | Allocation or retag event | Same dynamic name for this occurrence in a shared execution. |
| `alloc` | Allocation event | Stable across projection. Reuse of an address needs a fresh identity. |
| `[lo,hi)` | Referent offset and layout including dynamic length | Changes with the designated place. |
| `[alo,ahi)` | Backing allocation | Survives a subslice or field projection within the allocation. |
| `below_loan`, `below_protector` | Interpretation of the path for the fixed watch I | May differ across watches of the **same** reference. |

There are three different logical objects. `Loan` names a node. The public
`Tag` is an opaque observation consumed by checked clauses. `PtrInfo` is
the internal evidence for that pointer under I. Do not store a second Tag
beside the record. Compile `below_tags(tag(c),tag(p))` from the two original
paths before ordinary value simplification. The internal ancestry predicate
needs more information than the two name fields alone.

For one execution, fix shared branch choices, names of visible allocations
and loans, ordinary values, geometry and metadata. Then quantify over
`I = (A, B, L, P)`. Here A names the allocation, B the byte, L the watched loan and P the watched protector. In each instance the wrapper contains
`info_I`. For a child k derived from q on the same designated range,

```text
child.info_I.tag             = k
child.info_I.below_loan      = q.info_I.below_loan      || k == L
child.info_I.below_protector = q.info_I.below_protector || k == P
```

Membership includes the node itself. A strict ancestor of L is foreign
to L, just like a sibling. For an ordinary access that hits the watched
byte, the two bits answer separate questions.

| L on the access path | P on the access path | Effect on L | Effect on P's history |
| --- | --- | --- | --- |
| Yes | Yes | Own | Record the access |
| Yes | No | Own | Unchanged |
| No | Yes | Foreign | Record the access |
| No | No | Foreign | Unchanged |

For example, if L and P are siblings, a write through P can disable
an unprotected L and record a write in P's history in the same step.
If L is below P, an access below L is own for L and also contributes
to P's history. If the access misses the watched byte, neither changes.
Creating a tag and ending a protector have their own rules below.

This is a relation between executions of the encoding. A solver query for
one watch needs no global map of all watches. Shared outputs must still have
a common witness. The contract cannot select an allocation, a returned branch
or a stored origin by testing a local bit. Permissions, protector flags and
histories live in the changing `Mon`. Copies of a reference must consult
the current monitor on each use.

### What a pointer can prove

Represent allocation identities by the name of their root loan. Names are
fresh across dynamic invocations, loop iterations and storage reuse. A site
number alone is insufficient. Keep the [current name encoding](../../vstd/loans.rs#L28)
behind the freshness interface. Neither an address nor a local binding
identifies an allocation. For a root a of size n, initialize

```text
tag = alloc = a                       alo = lo = 0
ahi = hi = n                          below_loan = (a == L)
                                      below_protector = (a == P)
```

A copy of a pointer record retains all fields. A retag uses the child rule
above. An access to a subplace first projects its range. Projection alone
does not mint a loan. If Rust also creates a reference there, retag the
projected path. A load of a stored reference retrieves the stored evidence,
which can identify a completely different allocation from the slot.

The local ancestry test for `below(c,q)` is

```text
c.alloc == q.alloc
&& (q.below_loan      ==> c.below_loan)
&& (q.below_protector ==> c.below_protector)
```

For a genuine descendant both implications hold for every watch. Conversely,
select L equal to q's tag. The first implication then forces q onto c's
path. This argument depends on correct root and child construction. A
single watch where both antecedents are false cannot prove ancestry alone.
Equal spans plus ancestry still allow a fresh child. Exact identity requires
equal dynamic names from validated producers.

### Span, extent and metadata

Use mathematical byte offsets relative to the allocation base. Keep
`span = (alloc, lo, hi)` and `extent = (alloc, alo, ahi)` half open. Both
intervals are shared across watches. Keep the logical count with the
ordinary wide value. Never reconstruct it by dividing the span width.
Validate the cached endpoints against independent type and value data.

| Operation | Required geometry |
| --- | --- |
| Sized referent | `hi = lo + size_of::<T>()` using target layout, including padding. |
| Project field f | Add the actual field offset to lo, use the field width, retain extent and allocation. Verify the active variant first. |
| Unsizing array to slice | Use the array count for metadata and preserve the full byte interval. |
| Slice of n elements | `hi = lo + n × stride`. For a string use its byte length and enforce the source operation's boundary rules. |
| Subslice `i..j` | Prove `0 ≤ i ≤ j ≤ n`. Use `lo + i × stride` and `lo + j × stride`. Count becomes `j − i`. |
| Raw pointer cast | Preserve path for a provenance-preserving cast. Recompute the designated width if the target type or metadata changes. Never read the target to obtain metadata. |
| Raw pointer arithmetic | Apply the specific Rust operation's arithmetic and provenance rules. Retain extent. Refuse an unsupported provenance or layout transformation. |

For example, a four-element `u32` array has extent [0,16). Its slice
`1..4` spans [4,16) with count 3. Taking `1..2` of that slice spans [8,12)
with count 1 and the same extent. With zero-sized elements both spans
would be empty, but the counts would still be 3 and 1. Index 1 of the
second slice is invalid in either case.

Require `alo ≤ lo ≤ hi ≤ ahi` for the range of a borrow or access even
when the selected byte misses. Validate machine arithmetic, alignment,
initialization, liveness and disposal authority separately where required.
An empty range suppresses byte events only. Raw formation may admit
out-of-range addresses. For a raw value without a known allocation, keep
the ordinary representation and mark its pending evidence unsupported.
Reject a required decorated transfer or observation before it can obtain a
fabricated `PtrInfo`. In particular a null pointer cannot acquire an owner
by treating address zero as a fresh allocation.

### Where the bounds come from

Size queries always use the original Rust type on the compilation target.
The verifier must distinguish three widths. In `&mut &u32`, the outer
reference designates a slot of width `size_of::<&u32>()`. The inner
reference designates four bytes. The backing allocation of either can
be larger. Ghost fields contribute zero bytes to all source layouts.

* **Root.** Establish the allocation identity and extent from the storage
  event or the allocator contract. A local occupying N bytes starts with
  span and extent [0,N). A caller supplies the extent for a borrowed
  subobject. The callee cannot infer it from the referent type.
* **Projection.** Use the target field offset and width. Preserve the
  allocation identity and extent. Size alone cannot determine offsets
  when fields can move or padding can intervene.
* **Dynamic width.** For slices, use the original element type and the
  count in the wide value. For raw wide pointers, preserve metadata
  without dereferencing. Missing layout or metadata blocks an access
  whose range cannot be justified. Never default an unknown size to zero.

The frontend layout collector (`rust_verify/src/rust_to_vir_adts/loan_layout.rs`)
pairs rustc types with source VIR types during translation. For concrete,
sized types it queries the compilation target for byte width, alignment and,
for structs or tuples, field offsets in declaration order. Erasing a free
lifetime for this query never changes the original signature. Conflicting
observations of one source type invalidate the fact. An imported provider's
[stored layout](../../rust_verify/src/rust_to_vir_adts.rs#L126) is separately
rechecked before its field accesses may be replayed.

Inspect `crate-loan-layouts.txt` alongside `crate-loan-types.vir`. Each
reference layout (`vir/src/loan_check/source_layout.rs`) associates a
source type and its translation with separate slot and pointee widths. For
the recursive fixture on a 64-bit target, `&mut Node` and `*mut Node` both
occupied eight-byte slots and designated 24-byte objects. The reference to
an array of four references to unit designated 32 bytes. A slice of unit
occupied a 16-byte slot and designated zero bytes regardless of length.
These measurements are target-specific.

The [physical checker](../../vir/src/loan_check/physical.rs#L378) cross-checks
its supported concrete widths against these facts. A known width alone
grants no permission and does not authorize a new operation. The
[slice check](../../vir/src/loan_check/physical/reference_value.rs#L1276)
uses the actual count and source element width. For a symbolic slice element,
Rust supplies the Sized constraint and the checker instantiates
[`element_size<T>`](../../vstd/loans.rs#L373) with the original element type.
[`vstd::layout::size_of::<T>()`](../../vstd/layout.rs#L22) is uninterpreted.
Prove concrete values and arithmetic bounds separately. For a general
`T: ?Sized`, a conditional size recipe cannot be used without a Sized
witness. Unavailable dynamic layouts, including unsupported trait-object
metadata, remain unknown. Layout facts never supply an allocation extent.

### Monitor state and its connection to pointer values

A borrow tree has one node per dynamic loan. An access through that node
or its descendants is an own access. Other accesses are foreign. Each byte
can have a different permission at the same node. A protector imposes extra
rules for an invocation and can cause an implicit access on return.

A single monitor follows two roles. L is the loan whose permission may be
damaged. P is a potential source of damage when its protector ends. P's
subtree may have written byte B before L was created at another byte.
The release must still remember that write. Choose the roles independently,
including equal names and future names. Other watches account for other
loans and releases. Keep the same watch through every nested call.

#### Target ghost layout

```text
Protection       = None | Weak | Strong
LoanState        = NotYet | Open(Perm) | Ended
Perm             = Res | ResC | ResIM | Act | Frz | Cel
ProtectorHistory = Nothing | Read | Written

Mon {
    allocation: Loan, byte: int, loan: Loan, protector: Loan,
    loan_permission: LoanState,
    loan_accessed: bool,
    loan_protection: Protection,
    protector_created: bool,
    protector_active: bool,
    protector_history: ProtectorHistory,
    protector_is_cell: bool,
    protector_above_loan: bool
}
```

The first four fields are read-only I. The [current record](../../vstd/loans.rs#L49)
uses `loan_protection: Protection`. Ordinary access rules test
`loan_protection != Protection::None`. Disposal checks strength separately. Set strength at
protected retag and clear it on release. While active, strength cannot
change. P needs activity and history. The disposal guard tests strength on
L, so another strength field for P is unnecessary. When L equals P, their
active flags must agree and strict ancestry must be false.

`docs/loans/lean/Deallocation.lean` distinguishes weak and strong
protection for ordinary bytes. Its examples show that a free through a
weakly protected path can succeed while a free through its parent fails
the foreign write check. [Protectors.lean](lean/Protectors.lean) treats
strong reference protectors. The [physical transfer pass](../../vir/src/loan_check/physical/flow.rs)
requests weak protection for supported by-value Box transfers with no
in-frame disposal. The new recursive event pass currently emits strong
protection for supported reference arguments. Box entry and disposal
still require integration there.

`NotYet` denotes a future name. `Ended` denies use of an existing loan.
Storage liveness and resource ownership remain shared facts. Ending one
loan does not kill its allocation. An isolated initial state starts with
`NotYet`, no protection, empty history and false flags. A modular provider
takes the incoming monitor subject to the interface invariant. It cannot
reset that state. Keep the frame's ordered list of protected paths outside
the monitor so a release has both a name and its path.

#### Event semantics

For a concrete pointer q, a hit means `q.alloc == A && q.lo ≤ B < q.hi`.
Each operation takes the same saved operands for its guard and successor.
An operation that changes M leaves previously stored pointer records intact.
An observation such as `RefInfo` changes neither M nor the value.

| Event | Required transition for the selected watch |
| --- | --- |
| Root allocation | Check freshness. Selecting the new root as L opens it Active and accessed. Selecting it as P records creation without protection. Initialize root bits as above. |
| Retag | Check freshness and bounds. Apply the required creation read through the parent before opening the child. Initialize a selected L even on a miss, with its accessed bit set only by an actual creation read. Record `protector_above_loan` from the parent's P bit. If the new name is P, initialize creation, activity, Cell status and history. |
| Read or write | Check the complete range. On a hit use `below_loan` for L's own or foreign transition. Independently update P's history on `below_protector`. Written dominates Read. |
| End access | For a releasing tag equal to P, use its history at B. For a competing open L apply the foreign effect when required. Test L's own protection before committing the change. End accesses precede all unprotections in the frame. |
| Unprotect | Clear L's protection or P's activity when its name matches. Handle both when they coincide. Preserve unrelated state. |
| Free | Check disposal rights and the entire allocation's write. Use the post-write accessed bit for strong protection. Retire the allocation and affected loans, consume ownership and skip later releases on the dead tree. |

For ordinary bytes, `Res` is a reservation, `ResC` a conflicted reservation,
`Act` active write permission and `Frz` frozen read permission. An own write
can activate a reservation. A foreign read can freeze an unprotected active
loan or conflict a protected reservation. A foreign write can disable L.
Disabling a protected, accessed L is an error. Use the [full access rules](../../vstd/loans.rs#L197)
and [initial permission selection](../../vstd/loans.rs#L272) for the exact
guards. `ResIM` and `Cel` require interior-mutability layout evidence.

For protected reference arguments use strong protection. For a protected
Box argument use weak protection. Both enforce the ordinary write guard.
Only strong protection adds the disposal veto on accessed non-Cell bytes.
A zero-length reborrow may first touch B during disposal itself. Conversely
a legal own free of a Box must remain possible. The disposal model (`docs/loans/lean/Deallocation.lean`)
separates these cases for ordinary bytes. Its proof assumes the correct
paths, strength and authority. General Box disposal, Cell rules, address
reuse and equivalence of the release traversal on ancestors require
separate implementation evidence. Reject unvalidated cases.

## 3. Required VIR interface

Write `V(S)` for the recursive translation of executable source type S and
`O(S)` for its ordinary Verus interpretation. Keep the source type available
for layout, erased observations, trait resolution and raw pointees. An
unresolved type parameter may contain a reference.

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

`MutCurrent` and `MutFuture` extend the [existing projections](../../vir/src/ast.rs#L533).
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
fork's [`DerefValue`](../../vir/src/ast.rs#L1497) until the corresponding
access has been classified. Distinguish a pure spec projection from a
Rust load through the same syntax.

### Constructor and projection laws

Use the declared fields as projections. The equations below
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

### How a producer becomes usable

The pass that builds typed values runs before the physical pass knows the
next fresh tag. Resolve that ordering with explicit producer obligations.
A producer records a unique occurrence ID, source span, decorated type,
saved operands, place or result path, evaluation point and operation kind.
The ID identifies a proof obligation. It never substitutes for a dynamic
loan name.

| Producer | Evidence source | Failure condition |
| --- | --- | --- |
| Formal or imported result | Explicit checked boundary input, including any required delivery event | Missing, stale or incompatible contract |
| Borrow or reborrow | Pending child of a saved owner or projected parent path | Missing parent, unjustified range or incomplete retag |
| Copy, move or qualifier cast | Entire saved wrapper, with any additional mandated retag represented separately | Lost payload evidence or use after a move |
| Field, index or variant | Corresponding component of the active, initialized wrapper | Wrong variant, invalid index or uninitialized path |
| Branch or loop | Same control edge for ordinary value and evidence, plus loop invariant and fresh-name discipline | Unmatched predecessor or unsupported backedge |

A pending producer has a type, but supplies no arbitrary solver value.
The physical pass discharges it with a checked construction. Each use
must be dominated by its definition on that path. At joins, select whole
wrappers. At loop headers, bind both components in the same invariant.
Reject an unresolved, duplicated or out-of-order event before solver
lowering. Reusing a completed value is permitted. Replaying its producer
would repeat a memory event.

For example, take `let r = &s.field`, where the field is an ordinary
shared scalar and the address of s is available. The notation below
expands a single borrow. The monitor pass fills the pending producer at
the original evaluation point.

```text
before instrumentation
  q = project_place(saved_s, field_layout)
  r : SharedRef<u32> = PendingSharedBorrow(site, q)
  later_info = RefInfo(r)

after instrumentation
  k = fresh_dynamic_name(site, invocation, iteration)
  assert borrow_ok(M, q.info, k, Frz)
  child_info = child(M, q.info, k)
  M' = borrowed(M, q.info, k, Frz, false)
  r = SharedNew(q.saved_value, child_info)
  later_info = RefInfo(r)
```

The saved scalar is the logical value of the place. The creation read is
already included in `borrowed`. A later executable read through r uses
`RefInfo(r)` against the monitor at that later point. A spec projection
itself emits no read. If another path wrote the same scalar in between,
the later read can fail even though the wrapper still contains the same
ordinary value.

### Modular boundary and snapshots

Write `(V, M) → (V', M')` for one normal invocation. Here V stands for
the shared values, stores and resources. The type notation `V(S)` above
always takes a source type S. The caller evaluates actuals and saves the
incoming wrappers and M before parameter retags. The provider performs
those retags to obtain the paths used in its body. A returned or stored
pointer carries its actual outgoing path, including any required retag.
Prepare the return under protection. M' is after end accesses and release,
before caller delivery. A delivery retag belongs to the continuation.

The contract constrains one joint exit. A result from branch one cannot
take the evidence or monitor of branch two. Public `old` refers to a saved
input. `final` follows the existing reference prophecy and may concern a
later instant. A current entry or exit permission is a query against M or
M' respectively, never a field of the prophecy. The provider must justify
each prefix, including a path that diverges. A caller that drops a result
still installs its store and monitor effects.

## 4. Recursive verification datatypes

Apply V to the executable fields of every variant and to each executable
signature, result, binding, pattern, temporary, expression and place. Keep
the original declarations for ordinary observations and raw pointer types.

```text
V(scalar)     = scalar
V(&T)         = SharedRef<V(T)>    { value: V(T), info: PtrInfo }
V(&mut T)     = MutRef<V(T)>       { current: V(T), future: V(T), info: PtrInfo }
V(*mut T)     = RawMut<T>          { pointer: *mut T, info: PtrInfo }
V(*const T)   = RawConst<T>        { pointer: *const T, info: PtrInfo }
V((A, B))     = (V(A), V(B))
V([T; N])     = [V(T); N]
V([T])        = [V(T)]
V(Option<T>)  = Option<V(T)>
V(Result<T,E>) = Result<V(T), V(E)>
```

Reserve a private nominal identity for each translated declaration before
visiting fields. A raw pointer to Node keeps Node as its source pointee.
A field containing a reference directly gets its own wrapper even when
the containing struct has no type parameters. An enum has a single
discriminant selecting the complete translated payload. A move transfers
that payload, including every embedded tag.

For a forwarding declaration such as Option, instantiate its field binder
with V(T). A generic declaration such as `Mixed<T> { item: T, ptr: *mut T }`
needs both T and V(T). Its verification declaration takes parameters
`T, VT` and stores `item: VT, ptr: RawMut<T>`. Use the same substitution at
every constructor, pattern, projection and call. Preserve proof and spec
fields in source types. See the recursive fixture (`rust_verify_test/tests/loans/fixtures/reference_values/v_recursive.rs`).

A mutable wrapper has exactly one outer PtrInfo. Its current and future
each contain the entire translated pointee. A write changes only current.
Replacing a reference inside the pointee can change that inner tag and
span. Reassigning the outer reference replaces the entire wrapper.
Keep the [existing update rules](../../vir/src/prelude.rs#L258) and
[resolution point](../../vir/src/resolve_axioms.rs) over the translated
pointee. Resolution requires equality of the complete current and future
values. Preserve the original second phase of two-phase borrowing.
Private constructors cannot manufacture an independent future or let
ordinary equality imply tag equality. The type pass alone proves none
of these semantic obligations.

### How a conditional raw origin crosses a call

Consider a provider (`rust_verify_test/tests/loans/fixtures/reference_values/guarded.rs`)
that returns `if b { p as *const u32 } else { q }`. Its caller may
know that p and q compare equal. The two operands can still carry
different tags. The ordinary postcondition alone cannot select the tag.

```text
select(p, q, b)                 reverse(p, q, b) = select(p, q, !b)
   b                                  b
   ├─ true  → (cast(p), info(p))      ├─ true  → (q, info(q))
   └─ false → (q, info(q))            └─ false → (cast(p), info(p))
```

The typed origin (`vir/src/loan_check/physical/flow/origin.rs`)
uses a tree with an input slot at each leaf and a shared Boolean
parameter at each fork. The parameter index counts **all** formals.
The slot index counts **pointer leaves** in declaration order. For
`pick(b, p, q, c)`, b and c are parameters 0 and 3, while p and q are
slots 0 and 1. The provider proves exact pointer information for the
selected slot. Copying a raw pointer creates no loan or access to its
target. A qualifier adjustment preserves the pointee and its metadata.

At a call, substitute the actual arguments into the relation. In the
forwarder (`rust_verify_test/tests/loans/fixtures/reference_values/guarded_client.rs`)
the argument `!b` exchanges the alternatives. Forwarding a previously
selected pointer substitutes its entire source tree. Each guard uses
the same saved input for every watch.

For a tuple permutation (`rust_verify_test/tests/loans/fixtures/reference_values/raw_tuple.rs`),
the chosen arm constructs one tuple of decorated fields. Reconstruct
the returned tuple from the payload projections. A joint result such as
`if b { (q, p) } else { (p, q) }` permits two permutations. Independent
choices for its fields would also allow `(q, q)` and `(p, p)`.

The operand examples (`rust_verify_test/tests/loans/fixtures/reference_values/raw_args.rs`)
distinguish two other cases.

```rust,ignore
select(if b { p } else { q }, if b { q } else { p }, c)
(if b { p } else { q }, if c { q } else { p })
```

The call evaluates its operands once in source order. Each conditional
produces a separate decorated temporary. The callee takes the first
payload when c is true. Its result therefore carries p's evidence exactly
when b equals c. The tuple has two distinct input guards, so all four
combinations are possible. Each watch sees the same b and c.

Plan each producer before lowering. Use the original expression node to
match an unbound operand to its plan. Two macro arguments can share a
source location. For raw copies, reconcile the actual guard and copied
payload with the source nodes, allowing a checked qualifier adjustment.
This check still leaves the general proof of evidence provenance open.

This implementation covers pure raw copies, tuple constructors, Boolean
formals, negation and Boolean constants in the transfer fragment.
A guarded raw origin cannot justify a reference retag, Box transfer,
pointer dereference or an arbitrary effectful branch.

## 5. Erasure is the compatibility test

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

## 6. Follow one nested update end to end

Take `m: &mut Slot` with a field `item: Option<&u32>` and a counter. The
old and new referenced integers are both 7. S denotes the outer PtrInfo.
X and Y are the actual stored paths after the relevant retags.

```text
                                  current: SlotV
before                            (0, Some(SharedRef(7, X)))
m.count = 1                       (1, Some(SharedRef(7, X)))
m.item = Some(b)                  (1, Some(SharedRef(7, Y)))
m.item = None                     (1, None)

outer info throughout             S
future: SlotV                     unchanged by each update
```

For a plain assignment evaluate the RHS first, then resolve the destination
place once. Preserve the actual evaluation order for compound assignments.
Check the slot write through S over the field's byte interval. Rebuild
the complete selected field and enclosing current payload in the same
step. A later match checks the slot through S and selects the corresponding
evidence arm. A read through the loaded path uses Y or its justified child.
The `None` arm cannot project a path. An alias of the old payload keeps X,
subject to the current monitor. Equality of the two integers is irrelevant.

For recursive datatypes, reserve the verification declaration before visiting
recursive fields. Preserve indirection at recursive edges. Do not expand a
raw pointee. For generics pass a translated type parameter alongside
the unchanged source parameter, instantiate it consistently and preserve
it through boxing and unboxing. An opaque imported type needs a certified
transfer interface. Missing evidence blocks dependent verification.

### Current coverage for local records

The two-field control (`rust_verify_test/tests/loans/fixtures/reference_values/stored_pair.rs`)
exercises a simpler instance. Both fields initially point at 7. The source
constructor lists second before first. The code replaces first only when
b is true, then writes to whichever target first no longer uses.

| Guard | first | second | Write before the reads |
| --- | --- | --- | --- |
| b | y | x | a |
| !b | a | x | y |

The pre-pass plan names the holder and declared field, its reference type
and each direct replacement site. The compiler evaluates operands in
source order and uses declaration order for the field retags. It checks
that each pair takes its payload from the intended projection at creation
and replacement. After the join, direct shared dereferences use the
payload and PtrInfo from the same current pair. A write to x instead
invalidates second on both paths. The negative control catches the read.

The test uses loan checking without lifetime checking. Rust rejects the
correlated writes before this proof when its lifetime checker runs.

### Replacing a shared field through a local mutable reborrow

The reborrow example (`rust_verify_test/tests/loans/fixtures/reference_values/alias_chain.rs`)
uses a local holder whose field r initially points at 7.

```rust,ignore
let alias = &mut holder;
let inner = &mut *alias;
if c { inner.r = &b; }    // b contains 9
let first = *inner.r;
let second = *alias.r;
let third = *holder.r;
```

All three reads must give 9 when c is true and 7 otherwise. Each borrow
has its own path to the record. All paths reach the **same field slot**.

```text
holder ───► alias ───► inner      distinct tags for the record
   │          │           │
   └──────────┴───────────┘
              ▼
      holder.r at the join         one stored product
         ├─ payload                selected reference value
         └─ PtrInfo                selected path to the integer
```

Before instrumentation, trace stable local reborrows back to their
storage owner. Keep the actual receiver of each store. At the assignment,
evaluate the right side and check the write through inner's tag at the
field offset. The normal mutable update preserves inner's future.
Project r from **inner's updated current value** and pair it with the
new field retag. Only this branch replaces the product. The original
resolution operations still connect the successive mutable values.
Each read checks the slot through its own receiver and the target through
the saved field path.

Two failures distinguish these responsibilities. A competing
slot write (`rust_verify_test/tests/loans/fixtures/reference_values/alias_slot.rs`)
can invalidate the alias before the replacement. A
target write (`rust_verify_test/tests/loans/fixtures/coverage/aliased.rs`)
can invalidate the new reference after a successful replacement.
The first must fail at the assignment and the second at the final read.

This implementation covers stable mutable reborrows of a local record
with a shared scalar reference field. Moving the mutable alias, choosing
between storage owners, replacing a mutable reference through the alias,
the nested Option example and exported store effects remain separate
obligations.

## 7. Pass order and migration gates

1. **Rename and baseline.** Rename the existing pointer record to PtrInfo and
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
5. **Lower and compare.** Lower the typed operations over the declared fields
   before ordinary solver lowering. Check [SST updates](../../vir/src/ast_to_sst.rs#L4364),
   [AIR reconstruction](../../vir/src/sst_to_air.rs#L2269), nested resolution
   and the original source-level equality. Verify no executable fields,
   extra executable calls or ABI changes.
6. **Retire migration paths.** [Stored fields](../../vir/src/loan_check/physical/stored.rs)
   and [variants](../../vir/src/loan_check/physical/variants.rs) use specialized
   shape analysis. Check aggregate reconstruction and replacement recursively.
   Temporary solver variables are fine. Reconstructing a reference's identity
   from a local name is forbidden on migrated paths.

Require a VIR dump **before** physical instrumentation showing a typed
producer and projection for each supported kind. Require SST and AIR after
lowering to demonstrate preservation. Seeing a tuple in final SST alone
does not meet this gate. Run the [reference regressions](../../rust_verify_test/tests/loans/reference_values.rs)
and [independent review checks](REQUIREMENTS.md#reference-representation-gate)
before expanding entry syntax. Record unsupported operations explicitly.

### Required acceptance evidence

| Pair | Evidence to inspect |
| --- | --- |
| Two equal integers and distinct borrowed owners | Ordinary equality succeeds. Invalidating one path leaves its neighbor usable and rejects the stale read. |
| Fresh child versus pointer copy | The child has the selected ancestry bits and fresh tag. A plain copy retains the parent's record. |
| Mutation through a reference versus replacement of the reference | Mutation preserves the outer info and the complete future. Replacement installs the new record. |
| Nested variant and index, including a temporary | A selected initialized payload has the matching evidence. Inactive or moved payloads cannot supply it. |
| Narrowed slice and zero-sized slice | All length and extent checks survive in the solver. A bad index fails even when no byte is hit. |
| Raw cast and raw access | Qualifier conversion preserves the path. A subsequent illegal use still fails. |
| Cross-crate argument and result | Remove checked transfer evidence and the dependent proof must fail. |
| Monitor update and release | Track L and P independently, including equality, a missed release and protected disposal. Compare against the modeled transitions. |

For each pair, retain the typed producer and consumer in the pre-pass VIR,
the guard and successor in instrumented VIR, and the projections, updates
and equality obligations in SST and AIR. Confirm that a missing event
blocks certification. Compare the ordinary Verus run and emitted executable
behavior separately. A rejected unsupported example is a coverage gap.
A successful value proof with a missing required loan check is a soundness
failure.
