# Replacing a callee by a summary

Suppose `f` may return either of two references and the caller branches
on the result. We cannot pick a single trace before asking what the
contract allows. We need a model in which the continuation can depend
on the returned value.

## A caller and an opaque operation

[`ModularLoans.Action`](../appendix/modular.md#actions-and-control) has two components.
Its ordinary state V is shared across all watches. M is either the
full loan state G or one local monitor L.

```lean
{{#include ../../lean/ModularLoans.lean:15:22}}
```

For the actual operation, `ok` means that executing it is safe and
`post` describes possible normal exits. For a summary, `ok` is the
precondition and `post` the allowed outcome relation. V can contain
visible values, a permission view and a return selector. M can contain
projected result tags and access history. A single exit is a pair
`(u,n)` of the new ordinary state and new loan state.

Read `wp` as the obligation for calling f and then establishing q.
The caller proves the entry condition and handles **every** pair the
postcondition admits. This is a safety and partial-correctness rule.
With no normal exits the second part is vacuous. The safety obligation
remains, so a summary cannot hide an unsafe internal instruction by
omitting its return.

`Body` is a well-founded control tree. A node names an operation and
contains a continuation selected from the shared output. Individual
paths are finite, with no single bound needed on their lengths. An
environment interprets operation names as actions. The same body can
therefore use full implementations in one proof and summaries in
another.

## What the provider proves

For each watch i the local body must implement the advertised contract.

```text
for every admitted (v,l)
    the body is safe
    every body exit (u,m) satisfies Postᵢ(v,l,u,m)
```

This is [`Implements`](../appendix/modular.md#checking-a-provider). To
relate this verification to the full semantics we also need
[`Covers`](../appendix/modular.md#coverage-and-exactness). From inputs
related by R, it requires two facts.

1. If all local entries succeed, the full operation is safe.
2. For each actual exit `(u,h)` on such an input, there exists one
   family b with `R(u,h,b)` and
   `∀ i, Postᵢ(v,a[i],u,b[i])`.

The same u occurs throughout the second clause. Start with coverage of
the instrumented body. A local verification of its summary supplies the
body's entry checks and admits every local exit. Keep the original family
of witnesses. It now satisfies the published contract. This proves
`Covers.summarize`.

## Why the call rule composes

Take any real exit. Coverage supplies b. At watch i the caller already
proved its continuation for every permitted exit, hence in particular
for `(u,b[i])`. Every watch therefore accepts the continuation from a
related family. Apply induction to the rest of the body. The code for
[`Covers.bind`](../appendix/modular.md#sequencing) also carries the
final outcome through the composition. This lets a verified consumer
become a provider for its own callers.

**Lean checked.** [`sound`](../appendix/modular.md#body-theorems) lifts
coverage from operations to arbitrary bodies. If all watches accept,
the full body is safe. Its contrapositive, `failure_witness`, gives a
fixed rejecting watch for an unsafe body. It might reject earlier than
the actual failure if a contract is conservative.

## When can we prove the reverse?

Suppose a local summary also permits a pair the real callee could never
produce. Handling that pair may require the caller to prove a false
assertion. For equality with the full semantics we use the stronger
condition `Exact`.

* Every safe full entry must pass every local entry check.
* Given one local exit at i on a safe input, we can find a full exit
  **from that same input**, with the same u, and a related family b
  satisfying every postcondition whose component at i is the given one.

The proof of `Exact.bind` lifts the particular local exit, applies full
safety at the resulting continuation, then lifts the next exit. This
does not require every combination of local exits to coexist. Different
indices may use different real executions to justify their local choices.

[`same_verdict`](../appendix/modular.md#body-theorems) gives the
equivalence for the entire caller. Proving the body implements its
summary usually gives just the forward safety argument. Mutual
refinement of the local body and summary is one sufficient way to keep
exactness when the underlying step model is exact.

There is another comparison worth making. Even when a contract is
imprecise, can we check it with a single arbitrary index as effectively
as by keeping every instance of that same contract together?
