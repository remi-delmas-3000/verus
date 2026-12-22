# Loan contracts and instrumentation in Verus

A helper reads one byte through a raw pointer `p`. It returns the right value
and changes no memory. Can its caller still write through a mutable reference
`r` derived from `p`?

```text
caller                           helper
r = &mut *p
*r = 1       r becomes Active
             ── peek(p) ───────► read through p
             ◄── 1 ───────────── r becomes Frozen
*r = 2       forbidden
```

On this ordinary byte the read through the parent is foreign to the loan of
`r`. Tree Borrows freezes that active, unprotected loan. A value contract for
`peek` can be perfectly accurate and still leave the caller unable to justify
the last write. The helper has never seen `r`. How could its contract mention it?

**Describe what the call can do to any one loan and protector at any one
byte.** The provider proves that statement once. Each caller uses it with
the watch it already has. The caller above needs the instance watching
the loan of `r`. The helper's public arguments need only mention `p`.

This document specifies Stage 2, modular verification of direct calls. The
long-term aim is to check aliasing in unsafe Rust and remove reliance on
rustc's borrow checker for the obligations Verus certifies. In order of
priority we want soundness, modularity and precision. We still use frontend
facts such as type and target layout. The current checker covers a fragment.

[Model](#one-byte-two-roles) · [Contract language](#what-the-programmer-writes) ·
[Examples](#from-footprints-to-contracts) · [Implementation status](#what-can-be-written-today) ·
[Acceptance checks](#how-to-audit-the-implementation)

The same three questions organize every example.

1. **Did the operation happen?** Use the actual input guard or a shared
   outcome such as allocation success.
2. **Can this watch see it?** For an access, intersect the accessed range
   with the watched byte. For creation, release and retirement, also check
   the identities and lifetime facts the operation changes.
3. **What holds afterward?** Constrain the joint state of L and P on a
   hit. Prove preservation on a miss. Relate both cases to the same
   returned values, stored pointers and ownership changes.

## One byte, two roles

A **tag** names a node in an allocation's borrow tree. A reborrow can create
a child tag. Each loan has a permission at each byte. An access through a
node or one of its descendants counts as an own access for that node.
Everything else in the tree counts as foreign. A raw pointer can carry an
existing tag. Copying its address alone loses information about the path.

For a proof, choose an arbitrary watch `I = (A, B, L, P)`. Keep it fixed
across calls, loops and branches. A is an allocation identity, B a byte
offset, L a loan whose permission we check, and P a possible source of an
implicit access at the end of protection. The choices of L and P are
independent. They can coincide or name tags that have yet to be created.
The program cannot inspect the watch. We call the choice *demonic* because
the proof must succeed for every choice.

```text
                   root of A
                  /         \
        loan L                 protected tag P
           |                          |
           x                          y
```

A write through y is foreign to L and under P. We must apply the foreign
write rule to L and record a write for P. A read through x is under L
and foreign to P. Its direct effect on L tells us nothing about what P
has done in the meantime.

### Why remember P?

A protected reference argument can cause an implicit access on return.
Consider two histories at B. In the first, P never accessed B. In the
second, P wrote B **before L was created**. Suppose L now has the same
reservation on the competing branch in both executions. At release, the
first history causes no access at B. The second can issue a foreign write
and disable L. A record of L alone cannot distinguish those histories.
The [two-byte example](examples/end_access.rs) exercises this phenomenon.

The monitor stores one view of both roles. The names below describe the
target model. See the [current record](../../vstd/loans.rs#L49) for the
implementation.

| Observation | Meaning at this watch |
| --- | --- |
| `allocation, byte, loan, protector` | Immutable A, B, L and P |
| `loan_permission` | L has yet to exist, has an open permission, or has ended at B |
| `loan_accessed` | L's subtree has accessed B |
| `loan_protection` | L's current protection, one of None, Weak or Strong |
| `protector_created, protector_active` | Whether P exists and its protection is in force |
| `protector_history` | Strongest access under P at B, one of Nothing, Read or Written |
| `protector_is_cell` | Whether the modeled release rule treats B as a Cell byte for P |
| `protector_above_loan` | Whether P was a strict ancestor of L when L was created |

For a single live mutable reference, `old` and `final` concern the
pointee. There is one stable outer `PtrInfo`. If the pointee is itself
a reference, its initial and final wrappers can carry different evidence.
Replacing the binding with another reference also changes which wrapper
the binding denotes. The state observations M and M′ describe the call's
monitor at entry and exit. A borrow's prophecy cannot supply M′.

A **retag** establishes a fresh identity and its parent. A creation read,
where required, must be safe and contributes to access history. A protected
retag also installs protection. On ordinary bytes, an own write can activate
a reservation. A foreign read can conflict a protected reservation, preventing
a later protected own write. Disabling an accessed protected loan is an error.

For the modeled end of P, use its history at B. Nothing causes no access,
Read causes a read and Written causes a write. Apply the foreign effect to
a competing L. Descendants of P are skipped. The current [release
rule](../../vstd/loans.rs#L332) also skips P and its ancestors. Equivalence
to a traversal performing own accesses there remains a proof obligation.
Process every required end access while **all** the frame's protectors
remain active. Only then remove protection. Retired trees require no later
access. A watch following another P can miss a release. The proof obligation
for the whole family of views is explained [below](#what-lean-establishes).

## What the programmer writes

Use ordinary Verus `requires` and `ensures`. The verifier supplies a
read-only ghost observation `loans::monitor()`. It refers to the same watch
at each occurrence. Write predicates on snapshots when an interface needs
an explicit monitor guarantee. The default for checked bodies should be
**zero handwritten monitor clauses**.

Except in [the implemented subset](#what-can-be-written-today), the examples
are proposed notation. They omit imports, bodies and unrelated proof
parameters. In particular, every raw access still needs suitable memory
rights, allocation validity, alignment, bounds and initialization for reads.
Loan predicates cannot manufacture any of these.

### Which state does a clause see?

Write a normal call as `(V, M) → (V', M')`. V includes shared values,
pointer identities, metadata, stores, live allocations and resources.
M is the view for I. A prime always means the exit of this call.

```text
caller evaluates arguments and any argument reborrows
                         │
                 (V, M)  │  requires
                         ▼
             parameter retags and protection
             body, nested calls and scope exits
             prepare result and outgoing resources
             frame end accesses, then unprotection
                         │
               (V', M')  │  ensures
                         ▼
caller receives the result and performs any delivery retag
```

| Expression | Meaning |
| --- | --- |
| `monitor()` in a requirement | M, after operand evaluation and before parameter retags |
| `old(monitor())` in a postcondition | That same M |
| `monitor()` in a postcondition | M', after frame cleanup and before caller delivery |
| `monitor()` in an assertion or invariant | Current view at the program point |
| `old(y)` for a mutable input | Saved incoming reference including its path and metadata |
| `final(y)` | Ordinary Verus prophecy for the mutable reference, which can outlive the call |

There is no monitor prophecy. For a loop, save a distinct, scoped ghost
snapshot before the loop if needed. Function entry remains the meaning of
`old`. A later delivery retag requires justification before transporting a
fact about the prepared result to the caller's new path.

In formulas and short contract fragments below, **M abbreviates
`old(monitor())` and M' abbreviates `monitor()` in postconditions**.
In requirements M means `monitor()`. These abbreviations introduce no
extra syntax or quantifiers. We omit the `loans::` prefix throughout.

### What the provider owes

| Part | Depends on | Question it answers |
| --- | --- | --- |
| Shared requirements | V | Are input values, layouts, lifetimes and resources valid? |
| Admission | I, V, M | What must already hold for the monitored state? |
| Shared guarantees | V, V' | Which results, stores and ownership changes are possible? |
| Origin and geometry | Input and output paths, with watched ancestry where needed | Where did each returned or stored pointer come from? |
| Monitor relation | I, V, M, V', M' | How can this call change L and P together? |
| Exit permissions | I, V', M' | Which accesses can a client justify at this boundary? |

This is a checklist for one joint contract. A provider can use arbitrary
well-typed predicates in the appropriate class. There is no fixed list of
supported function shapes. A user can specify only the facts a client needs.
The compiler must still derive a checked summary covering **every possible
effect**, including implicit operations. A sound summary can allow additional
outcomes. A weaker guarantee may lose a client proof.

An omitted clause never implies preservation. Infer the relation, use a
justified conservative abstraction, or reject the unsupported call. An
external body needs explicit evidence or a recorded trust assumption.
Prove every prefix safe even if the function diverges or fails to return
normally. An impossible postcondition cannot excuse a bad access.

## Deriving a guarded relation

### Start with a single write

Suppose the entire memory effect is a direct write of 42 through a raw
pointer p to one ordinary byte. Define `covers(p)` to mean membership in
its designated span. For an explicit range R the same test is

```text
covers(R) = R.alloc == A && R.lo <= B && B < R.hi
```

The singleton byte intersects R exactly when R contains B. For a
conditional access use `executed && covers(R)`. Include reads even when
the ordinary value is unchanged. First prove all access prerequisites,
including bounds on a miss. On a hit check the own or foreign guard for L.

Here is the complete endpoint condition for an admitted direct write.
Record update notation copies every unmentioned field from M.

```text
ensures
    M' == if covers(p) {
        Mon {
            loan_permission:
                if below_loan(p) { own_write_permission(M) }
                else { foreign_write_permission(M) },
            loan_accessed:
                M.loan_accessed || (below_loan(p) && M.loan_permission is Open),
            protector_history:
                if below_protector(p) { Written }
                else { M.protector_history },
            ..M
        }
    } else {
        M
    },
```

The L and P tests are independent. For a read substitute the read permission
rules and record Read under P unless the history is already Written. A read
through the parent in the opening example hits B, is foreign to L and changes
Active to Frozen. Skipping that case would lose the caller's error.

### Factor out the table once

The [access model](../../vstd/loans.rs#L234) already separates the
admission check from a pure function computing the successor. Define the
following reusable library predicates using that function. Here `info` is
the compiler's private projection of a pointer's evidence.

```text
spec fn write_effect(p, before, after) -> bool {
    after == after_access(before, info(p), true)
}

spec fn read_effect(p, before, after) -> bool {
    after == after_access(before, info(p), false)
}
```

Both predicates include the miss case. They make a statement about two
states. They perform no operation and prove no prefix safe. The entire
explicit monitor guarantee for the direct write becomes

```text
ensures write_effect(p, old(monitor()), monitor()),
```

If only one fact about P matters, a user can instead define

```text
spec fn same_history(before: Mon, after: Mon) -> bool {
    before.protector_history == after.protector_history
}

ensures !covers(p) ==> same_history(old(monitor()), monitor()),
```

This leaves L's permission unconstrained by that clause. Equality of whole
snapshots is stronger. Neither equality rules out changes between snapshots.

### Decide when the frame is valid

For each possible execution collect guards covering every way this
observation can change. For ordinary effects take the union of accessed
ranges whose execution guards hold. Include structural changes separately.

| Event | Relevant case |
| --- | --- |
| Direct read or write | Execution guard and containment of B in the accessed range of A |
| Allocation | Fresh allocation and root identity, plus initialization of storage |
| Retag | Creation read where applicable, or creation of the selected L or P |
| Protector end | Selected releasing P, its history at B, byte kind and ancestry of L |
| Removal of protection | Selected protected identity belongs to the departing frame |
| Deallocation | Disposal guard, allocation extent and retirement of the allocation |
| Store of a pointer | Access to the slot plus transfer of the stored pointer and its dependencies |

Call the disjunction of sufficient guards `affected`. It can depend on M,
on inputs, on the shared outcome and on saved execution choices. Prove

```text
!affected ==> M' == M
 affected ==> allowed_outcome(V, M, V', M')
```

The first implication is a theorem to prove. A fresh tag can acquire a
latent permission outside the span of its creation read. A zero-byte path
can carry a live resource. A guard based only on modified program bytes
misses both cases. For a narrower frame such as preservation of L's
permission alone, include exactly the dependencies of that observation
or a safe overapproximation. See [pointwise framing](POINTWISE-FRAMING.md).

### When many accesses reduce to one

For a nonempty segment of ordinary accesses at B with fixed ancestry bits
for L and P, use Write if any access writes and Read otherwise. An empty
segment preserves M. `docs/loans/lean/AccessSummary.lean` proves
equality of admission and final view for the nonempty case. No retag,
release, allocation or other relevant event may intervene. Values,
arithmetic and resource obligations still require their own proofs.

Order matters across paths. From an unprotected reservation, an own write
followed by a foreign read leaves Frozen. Reversing those accesses leaves
Active. From an accessed protected reservation a foreign read can block
a later own write that an own read would allow. Both counterexamples are
checked in the same file. A set of accessed bytes alone cannot describe
these outcomes.

If necessary define a predicate with a private intermediate witness.

```text
spec fn write_read_overlap(c, q, before, after) -> bool {
    exists |mid: Mon|
        write_effect(c, before, mid) && read_effect(q, mid, after)
}
```

This formula relates endpoints. The provider separately proves that the
read is legal in every reachable intermediate state. The witness cannot
select a different visible result or source pointer at each watch.

## From footprints to contracts

These examples translate the intent of Felipe Monteiro's Kani footprints.
Each starts from the externally visible call boundary defined above.
An explicit effect predicate stands for the complete endpoints only when
there are no additional unaccounted effects. Otherwise infer the full
relation or prove the stated weaker property against it.

### 1. Read through a raw pointer

```text
unsafe fn peek(p: *const u8, Tracked(perm): Tracked<&PointsTo<u8>>) -> (v: u8)
    requires perm.ptr() == p, perm.is_init(), readable(p),
    ensures v == perm.value(),
            read_effect(p, M, M'),
```

The raw argument itself gets no reference retag. Assume the tracked proof
parameter is erased and the body performs precisely a direct raw read.
A temporary reference can add a retag and invalidate this exact summary.
A checked inferred relation can supply the same fact without the last line.

### 2. Increment through a mutable reference

```text
fn incr(y: &mut u8)
    requires readable(old(y)), writable(old(y)),
    ensures *final(y) == (*old(y)).wrapping_add(1),
```

The body read and write through one path reduce to a write for the ordinary
byte. The complete call also includes a protected argument retag, its
creation read, any end access and removal of protection. The compiler must
include them in the inferred relation. A single raw write through the
incoming path would give the wrong contract. A useful additional frame
for this scalar example is

```text
ensures
    M.loan_permission is Open && !covers(old(y))
        ==> M'.loan_permission == M.loan_permission,
```

This speaks only about an existing L. It permits creation of private tags.

### 3. Conditional read after a write

`maybe_read(c, q, b)` writes 1 through c, then reads through q if b is true.
For two direct raw accesses, a simple sufficient interface is

```text
requires
    writable(c),
    b ==> readable(q),
    b ==> disjoint(c, q),
ensures
    !b ==> result == 0,
    if covers(c) {
        write_effect(c, M, M')
    } else if b && covers(q) {
        read_effect(q, M, M')
    } else {
        M' == M
    },
```

The same saved b controls the returned value and every watch. A false b
makes q irrelevant even if it points into c. Disjointness is sufficient
but excludes some legal calls. To remove that restriction, define two
local facts and cover all four possibilities.

```text
C = covers(c)
Q = b && covers(q)

ensures
    !C && !Q ==> M' == M,
     C && !Q ==> write_effect(c, M, M'),
    !C &&  Q ==> read_effect(q, M, M'),
     C &&  Q ==> write_read_overlap(c, q, M, M'),
```

In the last row the write can change permission to read. Prove admission
for the read in the state **after** the write. Entry readability alone
does not suffice. For example, a write foreign to q's loan can disable
it. If q and c are the very same path on an ordinary byte, the fixed-path
lemma above reduces that row to the write effect. Equal addresses alone
do not establish the lemma's ancestry hypotheses.

The value contract must likewise use the byte read after the write.
For a valid direct read of the same byte, b true implies the result is 1.
On disjoint bytes the read returns the saved value at q. These facts
depend on shared inputs and memory, never on C or Q.

### 4. Field paths and replacement

For a by-value `Slot { ptr: *mut u8 }` and body `*s.ptr = 4`, the loan
fragment is

```text
requires writable(s.ptr),
ensures write_effect(s.ptr, M, M'),
```

The outgoing memory permission must also record 4. Reading the pointer
from a borrowed slot may require a separate enclosing access. Replacing
the pointer field itself writes the slot. For `slot.ptr = p`, constrain
the outgoing field's value, exact tag, metadata, span, extent and retained
dependencies to those of p, and account for destruction of the old field.
An access through p would describe a different byte.

### 5. Range writes and loops

For a direct raw loop clearing the first n elements, let `r` be a checked
typed view of that range through p's tag. Forming this ghost view introduces
no retag. Suppose the loop has no other monitor effects.

```text
requires n <= capacity, writable(r),
ensures write_effect(r, M, M'),
```

At iteration i use the same predicate for the prefix `[0,i)` relative
to a saved loop-entry snapshot. The empty prefix gives equality. Extend
the prefix by one checked write on every backedge. Check bounds, machine
arithmetic, initialization and the value invariant separately. A second
loop incrementing one byte n times has the monitor guarantee
`if n == 0 { M' == M } else { write_effect(p, M, M') }` under the fixed
path assumptions above.

### 6. Keep a borrow of the first element

`first(p: *mut [u8; 2])` forms `&mut (*p)[0]` and casts it to a raw result r.

```text
requires readable(element(p, 0)),
ensures
    fresh_child(r, p),
    span(r) == span(p).elems(0, 1),
    extent(r) == extent(p),
    reborrow_effect(p, r, M, M'),
```

Here `fresh_child` needs a creation witness and the immediate parent.
`reborrow_effect` for this particular mutable creation relates the creation
read, initial permission and ancestry of the fresh child to the incoming
state. It initializes the appropriate fields if L or P is that child.
The raw cast preserves the child tag. Prove the ordinary address separately.
Add `writable(r)` only when justified. A creation read alone is insufficient.

For a result field use `fresh_child(result.0, v)` with the corresponding
geometry and resources. A promised Frozen permission concerns the selected
loan at the relevant bytes and boundary. For an unchanged pointer require
exact tag identity plus the ordinary pointer value, geometry and metadata.
Reflexive ancestry and equal spans also allow a distinct child.

### 7. Origins, guards and discarded results

Define `from(r, x)` as `below(r, x) && span(r) == span(x)`. These are
origin clauses only. Each provider also owes its call effects.

| Provider | Guarantee and remaining work |
| --- | --- |
| `identity(x)` | `from(result, x)` |
| `project(x, y)` | Same origin. Account for y's entry and release too. |
| `forward(x)` | Derive the same origin through the nested call and delivery. |
| `max_ref(a, b)` | `if *a >= *b { from(result, a) } else { from(result, b) }` using saved input values and the implementation's tie rule |
| `find(p, k)` | Match the result. In Some constrain the selected subspan and ancestry. In None there is no result tag. |
| `touch(x, y, b)` | Returning x and preserving y's final value can still permit writing the same value back through y. Retain the conditional effect even when the caller discards the result. |

A lifetime bound restricts how long the result can be used. It cannot
establish which input supplied it or exclude a different source such as a
static. For a direct raw read of a static use `read_effect(root(S), M, M')`
with S's stable allocation identity and actual path. Include any extra
reference creation in the relation.

### 8. Allocate and return storage

For a successful fresh scalar allocation returned in b, a possible
interface is

```text
ensures
    fresh_allocation(b),
    *b == 42,
    initialized_allocation_effect(b, M, M'),
```

Choose the new allocation, root identity, layout and transferred ownership
once in V'. The relation describes root creation, initialization and any
result preparation for that implementation. The view selecting the new
root as L initializes its permission and access state. The view selecting
it as P initializes its history and activity. Establish preservation for
unaffected identities. A private allocation still needs a fresh name and
a justified lifetime even if its pointer never escapes. Reusing an address
must not revive a retired allocation. A fallible allocator needs a separate
failure branch tied to the shared result.

For example, consider a helper taking only a Boolean flag. It either
returns a fresh initialized owner or immediately returns None without
touching storage. Suppose allocation on the true branch is infallible.

```text
ensures
    result.is_some() == flag,
    match result {
        Some(b) => fresh_allocation(b) && *b == 42
                   && initialized_allocation_effect(b, M, M'),
        None => M' == M,
    },
```

The discriminant selects one outcome for all watches. An allocator that
tries and rolls back may return None after creating and retiring a private
identity. That implementation must prove or weaken the None guarantee.

### 9. Free storage and release protection

For `consume(b: Box<u8>) { drop(b) }` use a full call predicate such as

```text
ensures
    retired(old(b)),
    consume_box_effect(old(b), M, M'),
```

Here `old(b)` denotes the saved owner before transfer. The predicate must
include the actual Box entry policy, trivial destruction, allocation-wide
disposal and cleanup. A nontrivial destructor contributes its own accesses.
At disposal, use the **extent** of the allocation, even if the designated
span is smaller. Check the write first. Then inspect the resulting
protection and accessed state before ending the loans. Consume the rights
and retire the allocation exactly once. Reject any subsequent use.

To isolate the disposal itself, let D and D' be snapshots immediately
before and after the free. Let e be the disposing path with its range
widened to the saved allocation extent. The [ordinary disposal model](../../vstd/loans.rs#L388)
requires `dealloc_ok(D, path)`. Its local endpoint equation expands to

```text
!covers(e) ==> D' == D
 covers(e) ==> exists |written: Mon|
     write_effect(e, D, written)
     && D' == end_open_loan(written)
```

Here `end_open_loan` changes an open L to Ended and preserves other fields.
The snapshot written can have its accessed bit set for the first time,
even through a zero-sized path into nonempty storage. A strong protector
can therefore block this free. Allocation liveness changes in shared state
even for a watch that misses e. The equation alone cannot grant disposal
authority or summarize a destructor.

For conditional disposal the same shared decision must select the liveness
and ownership outcome and the monitor relation. In the retaining branch
describe how ownership is returned or stored. It may still have entry and
release effects. Only a branch proved to have no effects can promise M' = M.

#### Why weak protectors matter

An owner can legitimately free its allocation during a call. It can also
need protection from competing accesses before the free. On an accessed
ordinary byte, assuming all other checks pass, the distinction is visible
in two tests.

| Operation | None | Weak | Strong |
| --- | --- | --- | --- |
| Foreign write disabling this loan | May disable | Reject | Reject |
| Permitted own write followed by disposal through this loan | Allow | Allow | Reject |

Follow the [Miri retag policy](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/mod.rs)
for the modeled fragment. Protected references use strong protection and
protected Box arguments use weak protection. Classify in-place storage
separately from the pointers contained in it. A raw argument alone requests
no reference protection.

Under [Miri's disposal policy](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/tree.rs),
the extra veto concerns an accessed, strongly protected non-Cell loan after
the write. A zero-sized reborrow may have had no creation read at B. The
free itself can be the first access. Testing only the incoming bit misses
the error. Consult L's protection even when P is different. The
[PLDI Rocq artifact](https://doi.org/10.5281/zenodo.15002703) in
`tree_borrows/bor_semantics.v` gives `memory_deallocate` a stronger second
check that can reject an untouched off-path strongly protected child.
Keep the two policies distinct in proofs and tests.

## Language rules

### Which facts can be combined?

The same clause is a proof goal at one boundary and an assumption at
another. Classify each top-level conjunct before lowering it.

| Class | Examples | Permitted use |
| --- | --- | --- |
| Shared expression | Ordinary values, lengths, `span`, `extent`, `same_alloc`, `disjoint` | Ordinary Verus logic and shared branch decisions |
| Opaque tag | `tag(p)` | Operand of checked tag operations. Its watch bits cannot choose a shared outcome. |
| Universal clause | `readable(p)`, `writable(p)`, `below(r,p)`, `below_tags(tag(r),tag(p))` | Positive conjunctions, shared antecedents and shared case splits |
| Local formula | `covers(p)`, `below_loan(p)`, `below_protector(p)`, comparisons of snapshots | Full logical formulas inside one fixed watch. Universally close the whole clause. |

A path must denote an initialized reference or pointer at the selected
snapshot. A variant field is available only under its discriminant.
`below` includes self. It entails neither equal span nor current permission.
`readable` and `writable` query permission without executing an access.

```text
g      ::= shared Boolean
p      ::= universal atom
public ::= g | p | public && public | g ==> public
         | if g then public else public
         | match shared_value { pattern [if g] => public, ... }
local  ::= formula over shared data and observations of this watch
clause ::= public | local | clause && clause
```

Inside a local formula the author may negate a membership test, split on
L's permission or quantify private snapshots. A local condition can select
a constraint on M'. It cannot choose which pointer the program returned.
Keep universal atoms out of local formulas. A local Boolean cannot escape
into a shared variable, executable control flow or a public guard. Inspect
dependencies through helper definitions, macro expansion, generic
instantiation and imported summaries. Reject hidden observations, escaping
witnesses and residual unclassified syntax with a source diagnostic.

### Why positivity alone is insufficient

For a public clause C and its pointwise translation c we need
`C iff ∀ I, c(I)` on related families with common shared inputs. One
direction justifies proving C, the other lets a caller assume it.

| Watch | Local p | Local q |
| --- | --- | --- |
| First | true | false |
| Second | false | true |

Every watch satisfies the local disjunction, yet neither universal claim
holds. Negating universal p is true, while assuming local negation at the
first watch yields a contradiction. An implication guarded by p can fail
for the same reason. A locally chosen existential result can pick a
different winner at each watch. These are logical counterexamples to a
translation, independent of whether a Rust trace realizes this table.

Conjunction commutes with universal checking. A shared guard picks one arm
for the entire family. This is why `b ==> readable(q)` works for a shared b
while `readable(p) || readable(q)` is rejected by this grammar. Ordinary
logic inside a single local relation remains available because universal
closure occurs **outside** that formula.

## Pointer values and ranges

The [VIR design](TYPE-AND-VALUE-DECORATIONS.md) specifies a verification-only
`TypX::LoanValue(source)`. Keep the original Rust type decorations. Associate
one private `PtrInfo` with each pointer occurrence, recursively through data.

| Source | Logical contents |
| --- | --- |
| `&T` | Shared payload and info |
| `&mut T` | Current payload, future payload and info |
| `*mut T`, `*const T` | Ordinary address and metadata, qualifier preserved, plus info |

The opaque Tag projects from the same record as the ancestry bits.
`(alloc, lo, hi)` is the designated half-open span. `(alloc, alo, ahi)`
is the backing allocation extent. These and slice lengths are shared.
The two ancestry bits depend on I. Ordinary equality ignores private
evidence. Equal payloads can have different origins. Never load a raw
pointee to obtain its metadata.

For each formed place prove `hi = lo + width` in mathematical byte offsets.
Check target arithmetic and layout. For allocated accesses prove
`alo <= lo <= hi <= ahi` even if this watch misses. Pointer formation has
its own rules and supplies no permission to dereference.

| Place | Width and source |
| --- | --- |
| Sized T or array | Target size including padding, or element count times target stride |
| Slice or str | Metadata length times element stride, or string byte length |
| Field | Add its layout offset to the parent start and use the field width |
| Stored pointer | The slot has its own range. Recover the pointee range from the stored wrapper. |
| Vector's initialized slice | Use length for the span and the backing allocation for the extent, including spare capacity |

For `s[i..j]` prove `0 <= i <= j <= s.len()`. With stride w set endpoints
to `s.lo + i*w` and `s.lo + j*w`. Preserve extent and set length to j − i.
Apply any retag separately. An unsized array view retains the array count.
Zero-sized elements can give different lengths for the same empty byte
interval. Never divide byte width by stride to recover count. Resolve
`.elems` on a typed observation retaining count and stride. An invalid
range supplies no bounds proof. Reject unavailable dynamic layouts.

For example, let s₀ be the saved incoming mutable slice and n its length.

```text
// subslice
requires i <= j <= n,
ensures r.len() == j - i, span(r) == span(s₀).elems(i, j),
        extent(r) == extent(s₀), below(r, s₀),

// split_at_mut
requires k <= n,
ensures left.len() == k, right.len() == n - k,
        span(left) == span(s₀).elems(0, k),
        span(right) == span(s₀).elems(k, n),
        extent(left) == extent(s₀), extent(right) == extent(s₀),
        below(left, s₀), below(right, s₀), disjoint(left, right),
```

These fragments constrain geometry and origin. Include ordinary values,
prophecies, resources and call effects in the same contract.

## How the compiler must instrument a call

1. **Plan typed producers.** Before physical checks, identify each reference
   occurrence, including temporaries, parameters and aggregate fields. Keep
   source paths and spans. Resolve each producer once at its evaluation site.
   A mutable write updates the current payload while preserving its outer
   identity and prophecy. Replacing an inner pointer replaces its evidence.
2. **Evaluate and admit.** Evaluate operands once in source order, including
   implicit reborrows. Save the incoming values and monitor together.
   Instantiate requirements on those actuals. A callee can start under a
   protector it never received. An empty initial tree would erase it.
3. **Prove the provider.** Check every reachable prefix from every admitted
   state. For a nested call establish the next guard for every outcome
   allowed by the preceding summary. Prove loop initiation, preservation,
   break and exit cases. Account for moves, drops, early returns and
   supported unwind paths. Reject any unmodeled exit.
4. **Prove the joint exit.** Prepare the result while protected and finish
   the frame in the specified order. Prove the exported relation on each
   actual exit. Hide private snapshots and fresh names. Preserve shared
   decisions across the value, stores, retained resources, liveness and
   both monitor roles. Check any adapter for a different calling convention.
5. **Use the summary.** At a direct call choose one shared outcome and
   constrain its monitor projection for each watch. Verify the continuation
   for every allowed outcome. Check delivery retags. Discarding the result
   leaves the call's effects intact. The client never needs the body.
6. **Lower and erase.** Inspect VIR, SST and AIR for typed projections,
   snapshots, guards and successors. Erase all ghost state from executable
   code. Ordinary equality, raw metadata and current/future behavior must
   survive unchanged.

### What Lean establishes

[ModularLoans.lean](lean/ModularLoans.lean) gives the abstract call argument.
`Implements` requires safety on every admitted input and inclusion of every
actual exit in the published relation. An empty admission proves nothing
about an unrestricted safe API. Under provider implementation and invariant
assumptions, `modular_sound` transfers verification at every watch to
safety of the modeled caller. `modular_exact` adds reverse refinement.
`Agree` characterizes equality of permitted shared output sets across
watches. Equal sets alone can still lose the correlation of an output
with its monitor state.

[Protectors.lean](lean/Protectors.lean) relates the real permission of L to
a family of views indexed by P. It bounds discrepancies from missed releases
and retains at least one exact view. A release can change which view is
exact while each individual watch stays fixed. `docs/loans/lean/Deallocation.lean`
treats one allocation of ordinary bytes with shared liveness, a supplied
path, fixed strengths and disposal authority. It proves a reduction for
both modeled policies. These proofs leave Rust event extraction, full
traversal equivalence, general heap reuse and compiler correctness open.

## What can be written today

With `--check-loans`, the [scalar reader](../../rust_verify_test/tests/loans/fixtures/clauses/reader.rs)
uses an implemented entry clause.

```rust,ignore
pub fn read(p: &u32) -> (v: u32)
    requires loans::readable(p),
    ensures v == *p,
{ *p }
```

This form supports a selected monomorphic shared scalar parameter alongside
by-value scalars and ordinary conjuncts. The [boundary proof](../../rust_verify_test/tests/loans/fixtures/clauses/reader_boundary.rs)
connects the admitted scalar domain to the requirement. A stale client
can already fail at an implicit argument reborrow.

The [provider](../../rust_verify_test/tests/loans/fixtures/clauses/provider.rs)
and [client](../../rust_verify_test/tests/loans/fixtures/clauses/client.rs)
exercise reusable origin clauses.

```rust,ignore
macro_rules! from {
    ($r:expr, $x:expr) => {
        verus_proof_expr!(loans::below_tags(loans::tag($r), loans::tag($x))
            && loans::span($r) == loans::span($x))
    };
}

pub fn project<'a>(x: &'a u32, y: &u32) -> (r: &'a u32)
    ensures from!(r, x), loans::readable(r),
{ x }
```

The [surface checker](../../vir/src/loan_check/surface.rs) handles selected
assertions, invariants, geometric observations and return clauses. General
admission, raw observations, snapshot syntax, user-defined local relations
and general summary inference remain proposed. The [reference lowering](../../vir/src/loan_check/physical/reference_value.rs)
has an initial typed path for selected local and transfer leaves. Other
paths still use separate evidence. Selected raw pointer transfers already
preserve a Boolean choice of input across calls, including a
tuple permutation (`rust_verify_test/tests/loans/fixtures/reference_values/raw_tuple.rs`).
This checks origin transport only. Recursive coverage is incomplete.
The [free guard](../../vstd/loans.rs#L388) checks the post-write accessed
bit over the allocation extent. It distinguishes weak and strong protection. [Box transfer](../../vir/src/loan_check/physical/flow.rs)
requires the owner to leave exactly once. General protected disposal remains
unsupported.

## How to audit the implementation

A successful loan verdict requires evidence for every event in scope.
Report ordinary verification separately. The [body gate](../../rust_verify/src/verifier.rs#L2970)
checks selected executable bodies with and without lifetime checking.
It rejects [sites](../../vir/src/loan_check.rs) marked `unsupported_call`.
A missing site can still escape this check. The independent inventory and
reconciliation below remain necessary.

| Gate | Required evidence and negative control |
| --- | --- |
| Inventory | Independently enumerate explicit and implicit events before erasure, with site, substep, guard and exit kind. Every no-effect case needs a reason. Reject unknown forms. |
| Reconciliation | Match order, multiplicity, branches and ranges to checked guards and successors or a proved equivalent. Delete or duplicate an event in a test build. Neither may pass. |
| Resource and lifetime coverage | Test stale reads beside an unrelated Box, PCell and PPtr writes through mutable tokens, moves, replacement, drops, trait-only lifetime expansion and coercions. Reject missing dependencies even for zero-byte tokens. |
| Representation | Test nested subslices, stale field origins, swaps, joins, equal payloads, raw metadata and zero-sized lengths. Reject out-of-bounds operations on watch misses and inconsistent widths. |
| Heap and release | Contrast weak and strong frees, own and foreign accesses, first access by free, untouched siblings, Cell bytes, double free and all frame exits. |
| Trust | Check imports, proxies, intrinsics, statics, external bodies, generic instantiations and generated code. Record every explicit trust assumption. |
| Publication | Bind evidence to signature, layout, versions, dependencies and proof scope. Reject missing, stale or failed providers, skipped proofs, unknown results and timeouts. Early ordinary crate metadata carries no verified loan certificate. |

Report the earliest affected source operation. Distinguish an unsupported
construct, missing evidence, failed proof, rule violation and Rust rejection.
A fail-closed rejection does not demonstrate implemented support. For example,
the stricter gate rejects [observe](examples/observe.rs) and can preempt the
expected resource diagnostic in [moved lender](../../rust_verify_test/tests/loans/fixtures/dropped_bounds/moved_lender_direct.rs).
Preserve those expectations until the underlying paths are supported.

From `verus/source`, run `python3 docs/loans/check.py --lean` for proofs and
the axiom audit. Use `--miri` for concrete schedules and `--verus` with a
built verifier for document probes. Compare [regressions](../../rust_verify_test/tests/loans/README.md)
with the pinned baseline. The [implementation guide](IMPLEMENTATION.md)
orders compiler changes. The [requirements](REQUIREMENTS.md) define
acceptance for an independent audit.

### Beyond Stage 2

A wrapper invoking a function pointer must be verified polymorphically in
the supplied callable contract. Carry that contract through coercions,
assignments, stores and calls. Propagate it to an unconstrained destination.
At an already constrained destination prove admission contravariantly and
guarantees covariantly, including monitor effects. At a join preserve a
shared selector, or require both admissions and allow either whole outcome.
Request an annotation if the abstraction is inadequate. Specialized callback
support should implement this general mechanism. Stage 2 direct calls must
stand on their own before this extension.
