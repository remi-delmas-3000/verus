# The last read

*From Tree Borrows to modular verification of function-pointer contracts in Verus.*

```rust,ignore
let r = f(&x);
do_something();
*r
```

Suppose the prover knows that the call returned a reference to a 7.
**What gives us permission to read through it now?**

Maybe `f` returned its argument. Maybe it returned a reference to a
static that also contains 7. Maybe the intervening code wrote 7 back
through another path. An equality about values survives all three
possibilities. The right to perform the last read can depend on which
one happened.

This book develops a design for the experimental Verus fork at
`626abfcc4`. The idea is to select an arbitrary loan and byte before an
execution and ask every operation, including an opaque call, what can
happen to that observation. One more tag lets us track a protector
whose release may change the answer. A proof has to work for **every**
selection and **every** admitted outcome.

## How to read it

Start with [a pointer and a byte](01-tree-borrows/provenance.md).
The six parts build one argument.

| Part | Question |
|---|---|
| [I · Tree Borrows](01-tree-borrows/provenance.md) | How can an unchanged value become illegal to read? |
| [II · Demonic monitoring](02-demonic-monitoring/forest.md) | What must a fixed observation remember? |
| [III · Lean](03-mathematical-foundations/machine.md) | When does checking one watch agree with checking them all? |
| [IV · Contracts](04-function-pointer-contracts/resources.md) | What does a caller get from an unknown provider? |
| [V · Deferred obligations](05-deferred-obligations/implied.md) | Where did a lifetime requirement go in rustc #25860? |
| [VI · Verus](06-verus/surface.md) | What can an author write, and what does the fork check? |

For a shorter route, follow [a write across a return](01-tree-borrows/traces.md),
[the second watch](02-demonic-monitoring/release.md), [the reduction](03-mathematical-foundations/reduction.md),
[the joint contract](04-function-pointer-contracts/effects.md) and
[the last read through a coerced pointer](05-deferred-obligations/case-study.md).

## What counts as evidence?

**Model** identifies a rule we chose to study. **Lean checked** means
Lean verifies a theorem about its stated model. **Implemented** describes
a path in this checkout. **Replayed** reports a particular experiment.
**Proposed** identifies a design or syntax still to be implemented.
**Open** identifies a proof or engineering obligation. The distinctions
matter most when the verifier exits successfully while a body lacks loan
coverage.

The strongest mechanized result here covers a restricted per-byte
permission machine with protector release and modular calls. We supply
the events and ancestry. Connecting every supported Rust operation to
those events remains an open part of the design.

Rust readers can work through the examples before reading Lean.
[Glossary](glossary.md) and [reproduction instructions](appendix/reproduce.md)
are available throughout. The tables and text carry the full argument
when scripts are disabled or the book is printed.
