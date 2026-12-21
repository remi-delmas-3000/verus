# Move a write across a return

Two functions receive the same arguments. Both read a shared integer and
return the mutable reference. One writes the value it just read.

```rust,ignore
fn keep<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 {
    let _v = *s;
    m
}

fn keep_write<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 {
    let v = *s;
    *m = v;
    m
}
```

Imagine both arguments reaching one scalar through separate paths.
After the call, the caller writes 2 through the result. Which execution
first breaks the rules?

The direct calls with `&mut x` and `&x` conflict in safe Rust. The
[plain Rust mirror](../appendix/reproduce.md#miri) constructs both
arguments from the same raw pointer. That creates an execution to
study in Miri. Use the interpreter for these intentional UB examples.

## Follow the protected argument M

<div id="loan-trace" class="loan-demo" hidden></div>

```text
                  x
            /           \
     mutable path      shared path
           M                S
           |
           R    returned along the mutable path
```

| Event | M | S | Explanation |
|---|---|---|---|
| Enter `m` | Reserved, protected | Future | Creating M reads the scalar. |
| Enter `s` | ResC, protected | Frozen, protected | The creation read on the other path conflicts with M. |
| Read `*s` | ResC, protected | Frozen, protected | A further read changes neither permission. |
| Attempt `*m = v` inside `keep_write` | Forbidden | Still protected | Activating a protected ResC fails. Stop here. |
| Instead, return `m` in `keep` | ResC, protected | Frozen, protected | Prepare a descendant R. No write occurs. |
| End the call | ResC, unprotected | Frozen, unprotected | The two end reads complete before protection is cleared. |
| Write via the delivered reference | Active | Disabled | The write is own for M. S is unprotected and never used again. |

These are two branches after the shared read. There is no continuation
of the forbidden write. The table suppresses intermediate mutable
reborrow and delivery names.

**Replayed.** Miri's error on `ub_write_during_call` points to `*m = v`.
Its history attributes the transition to a conflicted reservation to
the reborrow at argument `s`. That occurs *before the first statement*.
The neighbor `ok_write_after_return` finishes and returns 2. A change
in the timing of an access matters even when its input and output values
are equal.

**Implemented scope.** At `626abfcc4` both mode B callers have
`missing_call_contract`. Their providers have
`returned_reference_needs_lowering`. A successful Verus process exit
here provides no physical-loan proof for either caller.

## Three more pairs to predict

Keep the four-state table from [chapter 2](tags.md) in view. In each
pair start again from fresh storage.

| Change | Why the first order works | Where the other fails |
|---|---|---|
| Parent reads before or after a mutable child writes | A read leaves an unwritten child Reserved. | A read after activation freezes the child. Its next write fails. |
| Parent writes before or after the last shared-child read | After the read, disabling an unused child is allowed. | An earlier write disables the shared child before its read. |
| Write to a sibling field or to the whole record | The sibling store misses the borrowed field. | The record store includes the field. The child's next write fails. |

The mirror calls these `parent_access` and `field_parent` cases. The
replay checks the actual failing sites. The whole-record variant is
also a useful reminder that an incomplete checker can miss the event.

## What would a verifier have to remember?

We needed two different kinds of history. To decide the write inside
`keep_write` we needed the current state of M and its protection flag.
To determine what a returning argument does to another loan we also
need to know what happened through that argument earlier in the call.

An interpreter can keep the full tree for the execution it is running.
What should a verifier put in a proof that has to cover arbitrarily many
loans, including loans its caller created?
