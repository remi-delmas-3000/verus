# Writing contracts and invariants

Start with the ordinary contract a client cares about. For a wrapper
that forwards a shared reference, that might be value equality and
permission to read the result in a loop. Let the verifier infer a
candidate loan effect from the body. A useful interface then lets an
author inspect the inferred contract and strengthen the part the
caller needs. Each strengthening of a checked provider is a proof
obligation.

## What works today

**Replayed.** The [loop example](../02-demonic-monitoring/instrumentation.md#put-the-monitor-in-the-loop-invariant)
uses two different kinds of observation.

```rust,ignore
{{#include ../../examples/read_loop.rs:5:18}}
```

`span(r)` comprises the allocation and half-open range designated by r.
`extent(r)` gives the allocation's extent. `disjoint(p,q)` compares
geometry. The fork supports selected projections through
`span(s).elems(first,end)` for arrays and slices. Equal geometry alone
carries no proof of ancestry.

`readable(r)`, `writable(r)` and `below(child,parent)` are pointwise
observations. The supported uses are positive conjuncts of checked
assertions and loop invariants over references the pass can resolve.
For instance, `below` checks implications between corresponding
ancestry bits at each watch. Rejection of an assertion does not
establish its negation.

| Change to the example | Result on this fork |
|---|---|
| Use `!readable(r)` in the invariant | Rejected by the positive-conjunct check |
| Publish `ensures readable(r)` on the provider | Rejected by the current public postcondition checker |

## Which formulas survive a change of watch?

Consider one execution at a fixed program point. Hold the ordinary
values fixed. Write `p(i)` for the check of one permission at watch i,
and `P` for `forall i. p(i)`. Include all required loan and protector
watches. Whole-span validity must also be established. For this argument
take the span checks as true. The same reasoning applies to an ancestry
clause with its own local test.

Suppose the compiler simply replaces each public atom by its test at
the current watch, leaving the surrounding formula F unchanged.
A reusable contract needs two implications.

1. **Proving a goal.** From `forall i. F(p(i), q(i))` we must obtain
   `F(P, Q)`. Otherwise a provider could publish a false guarantee,
   or a caller could pass a failed precondition.
2. **Using a premise.** From `F(P, Q)` we must obtain the local formula
   at the current watch. Otherwise a caller could assume a false fact
   after a call, or a provider could rely on a false entry fact.

A loop invariant needs both directions too. This is a condition on
*this translation*. A richer encoding could retain explicit quantifiers.

### Try two watches

Take P and Q to mean permission to read through a and b respectively.
This is a logical countermodel for the translation. A claim that some
combination is unreachable would need a separate invariant.

| Watch | p | q | p or q |
|---|---|---|---|
| First | true | false | true |
| Second | false | true | true |

**Disjunction fails for goals.** Each watch approves one read. Neither
read passes both watches. Publishing `P || Q` would promise that at least
one whole read is permitted. Even two positive occurrences can lose
meaning. The reverse implication does hold for this disjunction.

**Negation fails for premises.** The public fact `!P` holds because the
second watch objects. Assuming `!p(i)` at the first watch contradicts
its true local permission. As a goal, requiring every watch to object
would be sufficient but would reject this true fact. Failure to prove P
alone supplies no witness against P.

**Implication fails for premises.** The promise `P ==> Q` is true
because P is false. At the first watch `p(i) ==> q(i)` is false.
A local proof could wrongly use permission for a to obtain permission
for b there. A function with separate `requires P` and `ensures Q`
has a different proof rule. Its caller must establish P for all watches
before the provider can use any instance.

**Existential choice fails for goals.** Let a witness select a or b.
Each watch can supply a successful witness. There is no single successful
choice. Bind a promised shared witness once outside the watch quantifier
and check that same choice everywhere. A private intermediate monitor
state can depend on the watch.

### What the compiler may admit

Conjunction works in both directions by distributing the universal
quantifier. A shared guard g also works. If g is false, `g ==> P`
is vacuous everywhere. If true, the check is exactly P. Thus a saved
comparison or a shared enum discriminant can select a clause. A local
ancestry bit cannot. Lower a conditional to two guarded obligations.
Even `g || P` can be written as `!g ==> P` for such a guard.

Universal quantifiers commute when their domains are shared and the
terms are well defined. The first implementation can conservatively
omit these binders and require explicit guards. The existing
conjunction-only checker is a smaller fragment still. For any extension,
justify both directions or give distinct proof and use rules.

A local transition relation can use Boolean logic within its watch.
A union there admits either transition locally. A client must handle
every admitted transition. To promise a shared alternative, bind its
selector once and guard the entire result, stores and monitor effects.
Never extract a public disjunction from the local union.

## A possible contract language

**Proposed syntax.** The [design decisions](../decisions.md) fix the
representation and meaning. The declaration below illustrates Stage 3
and remains unimplemented.

```rust,ignore
#[verifier::call_contract]
fn ForwardU32<'a>(x: &'a u32) -> (r: &'a u32)
    ensures
        *r == *x,
        loans::span(r) == loans::span(x),
        loans::below(r, x),
        loans::readable(r);

fn use_forward<'a>(f: fn(&u32) -> &u32, x: &'a u32) -> (r: &'a u32)
    requires
        f.requires((x,)),
        loans::refines(f, ForwardU32),
    ensures loans::below(r, x),
{ f(x) }
```

The declaration would bind a reusable contract template. It would add
no axiom that any implementation satisfies it. `refines` requests the
two proofs at a conversion or a transfer. A static-returning provider
can satisfy a weaker consumer that needs a readable result but cannot
meet this universal ancestry demand for arbitrary x.

For a harder routine, allow a named relation over read-only projections
of the monitor at entry and exit. For example, the write-back provider
might publish a guarded effect on y. Preserve all the possible
transitions of the call even when the visible clause states only one
component. Omitted effects cannot silently become preservation.
Instrumentation owns the actual monitor update.

For a tracked dependency we could write `loans::retains(r, perm)`.
A separate clause could require a new, live allocation for the result,
written `fresh_allocation(r)`. A lifetime residual needs an explicit
binder, as in the schematic form below, with scope checked by the frontend.

```rust,ignore
#[verifier::call_requires(for<'a> loans::outlives::<'a, 'env>())]
let f: for<'a> fn(&'static &'static (), &'a T) -> &'env T = translator;
```

Prefer inference when the mapping is unambiguous. Writing the condition
explicitly would retain it. Every invocation would still have to prove it.

## What should an author have to supply?

| Situation | Default to aim for | Useful extra fact |
|---|---|---|
| Simple direct helper | Infer and verify its effect. | Publish an origin a separate client requires. |
| Opaque callback | Use a justified default for the admitted providers. | Request a stronger proved contract. |
| Cursor into a slice | Preserve bounds, tag and freshness. | State which prefix is done and which suffix remains writable. |
| Private branches | Hide internal identities and summarize all exits. | Keep the input selector that explains an outcome. |
| Unsupported operation | Identify where coverage stopped. | A compiler rule is required before annotations can repair the proof. |

A human or a coding agent should be able to inspect exactly what was
inferred, what was proved, and what remains unknown without manually
naming compiler temporaries.
