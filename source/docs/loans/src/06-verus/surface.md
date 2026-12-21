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

The restriction has a logical motivation. The negation of a universal
permission asks for a counterexample. Negating the current watch's
predicate under a universal proof would instead demand failure at
every watch. More expressive source syntax needs an explicit
interpretation for that change in quantification.

## A possible contract language

**Proposed syntax.** These examples describe a design for discussion.
The current fork does not implement the declaration below.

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
