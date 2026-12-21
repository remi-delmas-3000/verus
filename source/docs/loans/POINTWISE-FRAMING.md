# Framing by monitoring an arbitrary observation

**Question.** Suppose I care about one byte of an array. A function can
read the array, change an element, call a callback and return a reference.
What can I still say about my byte when control comes back?

Choose the byte before the call, let the callee reason with the same
choice, and require the answer to hold for every choice. This gives a
pointwise way to express both preservation and change. It also works
when the observation is a small history, such as “has anyone written here
since the checkpoint?” The central question is which properties of a
whole execution can be recovered from these local proofs.

The accompanying [Lean development](lean/Pointwise.lean) establishes
sufficient conditions for finite event traces. The [Verus guide](README.md)
applies the idea to a proposed Rust verifier. This note states the
mathematical relationship independently of that implementation. It makes
no priority claim about the technique.

## 1. Start with one store

Imagine a store to `a[i]` in an array of four-byte elements. Assume bounds
and layout have been checked. For a watched location `w = (allocation, b)`,
let `hit` mean that the allocation matches and the byte lies within
`[base + 4*i, base + 4*(i+1))`.

```text
                    element i
                 ┌─────────────┐
array   ...      │  0  1  2  3 │       ...
                 └─────────────┘
watch X    ↑           ↑           ↑
         misses       hits       misses
```

For a write-history observer starting with a Boolean seen, the entire
transition of this event is

```text
seen' = seen OR hit(w, store)
```

For a value observer it could instead be

```text
byte' = if hit(w, store) then encoded_byte(value, b) else byte
```

The observations answer different questions. Writing the same bytes back
preserves the value and changes a previously clear write-history bit.
Preserving the final value therefore does not imply freedom from writes.
A loan-permission observer can change even when both the value and the
ordinary write history are unchanged, for example on a protected read.

A footprint asks where effects may occur. A pointwise contract answers
what may happen at a chosen index. Separation logic can justify keeping
an independently owned resource across a local action. A pointwise
preservation proof needs its own premise that the observed component is
unaffected. It gives no permission to duplicate, split or transfer
ownership. The techniques can be used together.

## 2. An event model

Let S be a global state, E an event, I an index type, and L the local
state for one index. The state can include ghost history. The index
might identify a byte, an allocation generation, a lock, a token or a
tuple of related objects. An event contains the information needed for
the transition, including actual addresses and resolved choices.

A machine supplies a guard `ok(s,e)` and a transition `step(s,e)`.
A trace is safe if every guard holds at the time of its event.

```text
Safe(s, [])       = true
Safe(s, e :: es)  = ok(s,e) AND Safe(step(s,e), es)
```

Use `run(s, trace)` for the iterated transition. In Lean the transition
is total so that ordinary induction works. Its result after a failed
guard has no safety interpretation. Proofs that consume a result also
need the safety premise.

Each i selects a local machine with its own guard and transition.
The index remains fixed for the trace. Operational nondeterminism is
represented by different feasible traces. The observer is ghost state
and must not influence which real branch the program executes.

A non-relational property in this note decomposes into a conjunction
over independently observed indices for a **common concrete trace**.
Events may carry facts derived from global computations. Their correctness
must be established elsewhere. Recording the answer to the original
safety question in every event would make the projection theorem
vacuous as a verification method.

## 3. Exact monitoring

Give each index a projection `view(i,s)`. Two local obligations suffice.

**Guard decomposition.** A global event is permitted precisely when all
local checks permit it.

```text
ok(s,e) ↔ for every i, ok_i(view(i,s), e)
```

**Transition commutation.** Projecting after a global step gives the
same local state as updating the projection directly.

```text
view(i, step(s,e)) = step_i(view(i,s), e)
```

The second law makes this diagram commute for each index.

```text
           step e
    S  ──────────────▶  S'
    │                   │
    │ view i            │ view i
    ▼                   ▼
    L  ──────────────▶  L'
          step_i e
```

Induct on the trace. The empty trace preserves every view. On a nonempty
trace decompose the first guard, commute the step and use the induction
hypothesis on the tail. This proves both projection of the final state
and equivalence of safety judgments.

```text
Safe(s, trace) ↔ for every i, Safe_i(view(i,s), trace)
```

There is a stronger diagnostic consequence. Given a safe prefix followed
by a forbidden event, **some fixed index** accepts the prefix and rejects
that very event. Decompose the failed guard at the end of the prefix,
choose a failing index, and project the entire prefix to that index.
This is an existence theorem. It does not give a solver a method for
constructing a feasible program path.

See [Projection, project_run, exact_safe and first_failure](lean/Pointwise.lean#L64-L102).
The index type need not be finite. If there are no indices, guard
decomposition forces every global guard to hold. A potentially failing
whole-access check cannot disappear into an empty range. Keep it as a
separate assertion or provide a dedicated observer for that obligation.

## 4. Sound but conservative monitoring

Sometimes a local state approximates a concrete one. Replace equality
by `rel(i,s,l)`, meaning the local state l at index i is consistent
with the concrete state s. Require two facts for related states.

1. When every local guard passes, the global guard passes.
2. Given permitted global and local steps, the relation still holds.

Start from a related family of local states. Induction on the trace
then proves

```text
(for every i, Safe_i(local_initial[i], trace)) implies Safe(s, trace)
```

This is [Simulation and sound](lean/Pointwise.lean#L43-L60). It permits
extra rejections. It gives no reverse implication, earliest alarm
guarantee or way to explain every failure as concrete UB. The definition
uses a relation per index and a family-level detection premise. More
specialized reductions may need a stronger invariant relating the family
as a whole.

For a program, quantify over all feasible traces as well as all legal
watches. A front end must show that those traces are represented.
Under-approximating the possible targets of an indirect call breaks
that separate obligation even if each individual local transition is
perfectly modeled.

## 5. Recovering a frame and a footprint

Select a component `read(l)` of the observer. Suppose every event in a
trace preserves it for every local state at index i. Then

```text
read(view(i, run(s, trace))) = read(view(i, s))
```

This is [frame](lean/Pointwise.lean#L105-L113). The premise is deliberately
strong and easy to reuse. A proof restricted to reachable states can
instead carry an invariant. The theorem permits other fields of the
monitor to change. A component can also be restored on return despite
intermediate changes, but proving that needs a richer summary than this
per-event lemma.

For write history, let each event describe the region it writes, as a
predicate over indices. Empty and overlapping regions are allowed. A
one-bit observer takes the disjunction of its old state and membership.
[Writes.recorded and Writes.no_write](lean/Pointwise.lean#L151-L172)
prove that an initially clear bit is set exactly when at least one event
writes the index. Thus we may define a semantic footprint by

```text
MayWrite(f, s, i) = there exists a feasible trace of f from s
                    whose write observer at i ends set
```

To prove exclusion from this footprint, prove the bit stays clear for
every feasible trace. A may-effect overapproximation can prove exclusion
when it rules out the write. Its permission to write is not evidence
that a real execution writes. A summary of final memory alone cannot
recover this history.

For repeated calls, distinguish “ever since program entry” from “during
this call”. Start a fresh observation interval or use an event counter.
Comparing an already set bit before and after a call cannot establish
that the call performed no new write.

### Replacing an explicit or implicit dynamic frame

Consider `bump(a, i)`, which increments one cell of a mutable array. The caller
knows that `a[j] == 7` and that i and j are distinct valid indices. What
allows it to keep that fact across the call? Assume ordinary initialized
storage, disjoint element representations, a stable array base and length,
and no other interference. Include everything done by callees in the proof.

| Approach | What the provider establishes | How the caller keeps the fact |
| --- | --- | --- |
| Explicit dynamic frame | A modifies set computed from the entry state bounds the writes. Here it contains the bytes of element i. | Prove that the bytes of j are outside that set. |
| Implicit dynamic frame | The contract describes the permissions needed for i. Its accessible footprint follows from the permissions. | Keep the disjoint permission and valid assertion for j across the call, under the logic's framing rule. |
| Demonic pointwise monitor | For arbitrary w outside the bytes of i, the call leaves the observed byte unchanged. | Instantiate the guarantee at every byte of j and reconstruct the same value. |

Derive the third row directly. Save the incoming array pointer and index. Let
R be their selected byte interval in the original allocation. For one
arbitrary w, start an independent write bit at false. Instrument every
write, including writes through aliases and callbacks. Prove the following
for all admitted executions.

```text
w outside R  implies  seen_at_exit(w) = false
w outside R  implies  byte_at_exit(w) = byte_at_entry(w)
```

For this derivation assume that the block stays live and all changes to its
bytes are represented by write events. The first line then suffices for
the second. A value-only contract can prove the second directly even if a
temporary store was restored. If j is reached through an alias, prove
disjointness in allocation coordinates. Different variable names prove
nothing. If the buffer can be freed and reallocated, also watch identity
and lifetime. If j is read through a loan, separately prove permission for
that later read.

This construction can replace a separate modifies set for that preservation
proof. The provider can even describe conditional writes by a relation on
the saved inputs and each observation without materializing a set. We can
recover the semantic may-write set afterwards as above. To justify a
read footprint, record reads too. A write observer alone cannot establish
which inputs a result depends on.

The comparison concerns the framing obligation. Exclusive ownership,
permission transfer, interference and the validity of the memory encoding
still require rules of their own. The Lean development proves projection,
history and preservation lemmas for the supplied machines. Full translations
of explicit and implicit dynamic-frame logics would require further proofs.

## 6. Composing specifications

The follow-up [Does one demonic watch suffice across a call?](lean/ModularLoans.lean)
models callers that branch on a result. It gives the exact condition under
which checking one watch agrees with conjoining all instances of a call
contract for every pointwise continuation. It also separates that question
from agreement with the callee's actual execution.

For a fixed watch, a checked contract has an entry predicate P and an
outcome relation F. For every admitted input and every possible trace,
the provider establishes prefix safety and F on its final state. Its
implementation may be hidden. For two sequential calls with contracts
`(P,F)` and `(Q,G)` the caller owes

```text
for every s,t, P(s) AND F(s,t) implies Q(t)
```

This is a universal obligation over allowed intermediates. After proving
it, the combined exit relation is

```text
H(s,u) = there exists t with F(s,t) AND G(t,u)
```

The intermediate is the **same** t at both occurrences. The outcome
can package visible stores, value, returned tags, hidden resources and
control outcome. In the simple model the machine state carries these
components. [compose and modular_safe](lean/Pointwise.lean#L117-L148)
prove preservation of relational coverage and safe sequencing respectively.
The latter covers two normally completing finite traces and explicitly
requires the bridge to Q. Recursion, unwinding and concurrent interference
need additional rules.

For a loop, carry a local invariant `J(i, s, l)` through entry and every
backedge. For a prefix initialization loop over an array, a suitable
instance is “if my index is below the cursor, my slot is initialized”.
The loop control and its bounds come from the ordinary value proof.
Proving the backedge for an arbitrary fixed i avoids enumerating the
indices. The Lean file proves finite trace results, not an automatic
invariant inference algorithm or termination.

## 7. A checked model of lifetime and initialization

[Memory](lean/Pointwise.lean#L175-L237) models a fixed arena indexed by
any type with decidable equality. Each slot can be dead, live but
uninitialized, or ready to read.

| Event | Guard at the selected slot | New state |
|---|---|---|
| Allocate | Dead | Uninitialized |
| Write | Live | Ready |
| Read | Ready | Unchanged |
| Free | Live | Dead |

The global step updates a function from indices to cells. The local
machine stores one cell. On a miss its guard is true and its step is
identity. On a hit its guard and step are exactly those of the addressed
slot. The proof of `Memory.projection` discharges the decomposition laws.
`Memory.arena_safe` derives the safety equivalence and `Memory.untouched`
derives a frame for any absent index.

Three checked examples distinguish a valid allocate/write/read/free
trace, a read after free, and a read before initialization. This arena
has slot identities, no pointers. Reuse after free does not distinguish
stale references from new ones. To capture that property introduce
generation-bearing handles and prove the guard checks the supplied
generation. Whole-span bounds, alignment, provenance, multi-byte atomicity
and well-formed typed values are outside this example.

## 8. Where independence fails

A function chooses a bit b, then sets exactly cell b of a two-cell array.
Initially both cells are false. There are exactly two possible outcomes.

```text
branch false     (true, false)
branch true      (false, true)
```

At either individual index there exists a branch making it true. There
is no single branch making both true. [lost_correlation](lean/Pointwise.lean#L239-L247)
proves this finite counterexample.

```text
for every i, there exists b, result(b,i) = true       holds
there exists b, for every i, result(b,i) = true       fails
```

There is no contradiction with exact safety on a fixed trace. Loss occurs
when we independently hide a shared choice. Preserve a common symbolic
selector, observe a tuple of cells, or prove the relational property in
the value logic. In a callback the same issue arises when selecting the
result tag separately from the outgoing monitor.

## 9. Applying the method to a new property

| Candidate | Observer | Remaining argument |
|---|---|---|
| Initialization or lifetime of one arena slot | Slot state | Exact for the model above. |
| Read or write history | One monotone bit per observation interval | The write theorem applies to a correct region trace. Justify extraction of regions. |
| Token ownership | One token's owner, generation and outstanding loans | Justify transfer, uniqueness, legal borrows and the connection to the protocol. |
| Tree Borrows | Loan, protector, allocation and byte, plus ancestry bits on pointers | Establish a witness despite skipped protector-end effects, model all relevant retags and match the chosen execution semantics. |
| Race freedom | Location, conflicting events and synchronization history | A location alone does not encode happens-before. Prove schedule and synchronization coverage separately. |

For each candidate, first write down a forbidden finite prefix. Identify
its smallest witness. Specify how initial state is related, which events
are supplied, whether observations influence execution, and why the
projected guards suffice. Then prove the local transition law, the call
rule and a negative control that loses needed information. Bound the
size of the observer separately from the number of program variables,
the size of event payloads and the cost to the solver. A proof about
one index does not guarantee a cheaper implementation.

### What the result means for the loan checker

A chosen protector can tell us why a sibling loan is disabled on
return. An observer following a different protector can miss that effect.
The exact per-index commutation hypothesis must therefore **not** be
assumed for the existing monitor. The [modular model](lean/ModularLoans.lean)
allows an invariant on the entire family of watches. The
[protector proof](lean/Protectors.lean) uses that freedom to keep a
witness even when other watches skip a release. It treats supplied
events for ordinary bytes. [The release argument](README.md#why-a-missed-release-does-not-defeat-the-proof)
explains which steps remain between that result and the native checker.
The validity of Verus's value abstraction and unrestricted safe Rust
client compatibility are separate questions.

### Reproduce

From `source/` with the indicated toolchain installed, run

```sh
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true docs/loans/lean/Pointwise.lean
```

The file imports Lean's `Init` only. It includes 14 named theorems and
three checked examples. No project axioms or admitted proofs are needed.
For an independent check of dependencies, append `#print axioms Pointwise.sound`,
`#print axioms Pointwise.first_failure` or the corresponding qualified
name to a copy. The first-failure witness uses classical reasoning.
