# Exact projection and first failure

Take the slot machine from [chapter 11](machine.md). If the store is
a map `s` from indices to slots, the simplest observer at i remembers
only `s[i]`. When an event targets a different slot it does nothing.
When it targets i it uses the same guard and update as the full machine.

There are two things to prove about this choice.

## The projection laws

Let `view(i,s)` be the local state obtained from global state s. Write
`okᵢ` and `stepᵢ` for the observer's guard and transition.

**Guard decomposition** says that every way the event can fail is
visible locally, and every local rejection is justified globally.

```text
ok(s,e)  ↔  ∀ i, okᵢ(view(i,s), e)
```

**Commutation** says that projecting after the full step and taking the
local step after projection agree.

```text
             step e
     s ─────────────────► s'
     │                    │
     │ view i             │ view i
     ▼                    ▼
     l ─────────────────► l'
             stepᵢ e
```

In the slot machine distinguish `i = target` from a miss. On a hit
both computations apply the same transition. On a miss the full step
leaves this slot intact. For the guard, the observer at the target
enforces the full condition and the others accept. This discharges
both laws in [`Memory.projection`](../appendix/pointwise.md#the-slot-machine).

## Lift one step to a trace

**Lean checked.** For any machine with these laws, any state s and
any finite event list xs,

```text
Safe(s, xs)  ↔  ∀ i, Safeᵢ(view(i,s), xs)
```

Induct on xs. At the empty list everything is safe. For `e :: tail`,
decompose the first guard and apply the induction hypothesis to the
tail at `step(s,e)`. Commutation lets us replace each projected next
state with the observer's own next state. Both the first check and the
tail check are now quantified over the same i. Pair them.

Here is the entire Lean proof.

```lean
{{#include ../../lean/Pointwise.lean:77:86}}
```

[`project_run` and `first_failure`](../appendix/pointwise.md#projection-and-first-failure)
add a useful diagnostic consequence. Suppose the prefix xs is safe but
the next event e fails. At the end of xs some index must fail the next
guard. Pick that index. Projecting the whole prefix shows the same
fixed watch accepts everything before e and fails *there*. This proves
existence of an explanation. Finding a feasible path from a failed
solver query is a separate task.

## Recover a frame

Often a client needs just one component `read(l)` of an observation.
Suppose every event preserves that component at i for every local state.
By induction, so does their composition. Applying commutation recovers
the corresponding fact about the full final state. See
[`frame`](../appendix/pointwise.md#frames).

For write history, [`Writes.recorded` and `Writes.no_write`](../appendix/pointwise.md#write-history)
prove that a clear initial bit stays clear exactly when no event writes
the watched location. A may-write footprint can be recovered by asking
at each location whether *some* feasible execution finishes with the bit
set.

The slot theorem cannot simply be applied to the monitor that skips
protector releases. In the write-back trace, one watch projects the
final permission as Disabled and its own transition leaves it Reserved.
Commutation has failed. What information is still sufficient?
