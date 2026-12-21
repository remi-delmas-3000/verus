# What counts as an execution?

A phrase like “one arbitrary byte suffices” needs a model of computation.
We will use two. The first is a machine that reads a finite list of
events. The second is a control tree whose calls can return different
values and influence which instruction comes next.

The first model is useful when someone has already fixed a path.
The second lets us reason about replacing an entire callee by a
nondeterministic summary.

## An event machine

The following declarations come directly from `lean/Pointwise.lean`.
In Lean, `S → E → Prop` is a predicate taking a state and an event.
`∧` means both conditions must hold. The empty list is `[]` and
`e :: es` puts e at the front of es.

```lean
{{#include ../../lean/Pointwise.lean:14:27}}
```

`ok` checks the guard in the state *before* the event. `step` computes
the next state. `Safe` checks the guard and then the suffix in that
new state. `run` ignores the guards, which makes it a useful total
function for induction. Only interpret its result as a legal execution
when you also have the corresponding safety proof.

The event supplies resolved choices such as the actual branch, address
and access width. For a fixed event the transition is deterministic.
Different choices give different possible traces. To state program
safety, quantify over every feasible trace from every admitted initial
state. The observer must never select which real branch to execute.

## Run a three-state machine

Consider one slot with states Dead, Uninitialized and Ready. A larger
arena maps slot names to states. Each event names one slot.

| Operation | Required state | New state |
|---|---|---|
| Allocate | Dead | Uninitialized |
| Write | Either live state | Ready |
| Read | Ready | Ready |
| Free | Either live state | Dead |

Start all slots Dead. The list `allocate(3), write(3), read(3), free(3)`
passes. Swap the last two operations and the final read fails. Remove
the write from the original list and the read fails for a different
reason. [Lean checks all three traces](../appendix/pointwise.md#the-slot-machine).

The slot machine deliberately forgets identities across reuse. It
cannot diagnose a stale handle to a newly allocated incarnation of slot
3. A more faithful machine must include allocation generations and
check them on every access. Precision depends on what the state and
events record.

## What “non-relational” means here

For a **common** execution, a property is pointwise in the chosen
representation when its safety condition decomposes into a conjunction
over observations that can be updated independently from the supplied
events. Typical observations include a slot's initialization, a location's
write history, or a pair of related tags at one byte. Choosing a larger
index can bring more properties into scope, at a cost.

Suppose a branch sets exactly one of two bits. At each location there
exists a branch that sets that bit. No single branch sets both. In
symbols, these are different propositions.

```text
∀ i, ∃ branch, set(branch, i)
∃ branch, ∀ i, set(branch, i)
```

[`lost_correlation`](../appendix/pointwise.md#lost-correlation)
checks this counterexample. Quantifying universally over every
fixed execution is straightforward. Hiding which execution produced
an output is the subtle operation we will encounter at calls.

## Trust in the event stream

A theorem about a supplied trace cannot show that a Rust frontend
emitted the trace. An event that already contained the global verdict
would make a reduction easy to prove and useless for verification.
We want local steps using information the implementation can maintain,
such as ancestry bits. Later we will see exactly where the Lean
development assumes this information is available.
