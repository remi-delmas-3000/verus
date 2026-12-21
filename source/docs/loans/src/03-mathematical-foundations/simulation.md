# When individual watches miss events

Consider the watch on W that chose the wrong protector in
[the two-byte experiment](../02-demonic-monitoring/release.md). Its
local state is more permissive than the full state. It might accept an
illegal access. That looks dangerous until we remember that a verifier
has to satisfy every watch.

There are two ways of weakening projection that help here.

## A one-way simulation

Replace equality with `rel(i,s,l)`, meaning local observation l at i is
consistent with full state s. For a family a of local states related to
s, require these implications.

* **Detection.** If every local guard accepts, the full guard accepts.
* **Advance.** After permitted steps, an individual related observation
  remains related to the new full state.

Induct on the event list. At the head, use detection to obtain the full
guard and advance to recover the relation for the tail. The result is

```text
(∀ i, Safeᵢ(a[i], xs))  ⇒  Safe(s, xs)
```

This is the Lean theorem [`Pointwise.sound`](../appendix/pointwise.md#conservative-simulation).
It allows extra rejections. For instance, a summary that forgets why
the next read is legal may make the caller fail. A failed proof is
then evidence that the premises were insufficient.

## A condition on a whole family

Now fix one byte and loan W. Write down the permission that each
possible choice of T remembers. Each row below describes one full
execution at one instant.

| Real W | Watch T₁ | Watch T₂ | Watch T₃ | Some watch is exact? |
|---|---|---|---|---|
| Reserved | Reserved | Reserved | Reserved | Yes |
| Disabled after T₂'s release | Reserved | Disabled | Reserved | Yes |
| Disabled | Reserved | Reserved | Reserved | No |

A separate condition saying only “the local state might have missed
damage” admits the last row. Yet in that row all watches can agree
to a forbidden write. We must also rule it out. The relation in our
second Lean model has room for this.

```text
R(v, g, a)
    v    shared values
    g    full loan state
    a    family of local states indexed by watches
```

For our protector fragment R records that all local histories are
accurate, local permissions can lag in specific ways, and for each W
at each byte **some** choice of T knows its exact permission. This last
condition has the shape `∀ W, ∃ T`. The particular witness can change
as the trace advances.

## Do we change the watch during a proof?

No. Every member of the family tracks its original tuple for the
entire execution. The *mathematical argument* can point to a different
member after a new release. For the proof of a failing access, take
the member that witnesses the failure at that instant. It already has
a history stretching back to the initial state.

The distinction is useful for implementation. The proof reasons about
a mathematical family, possibly infinite. The instrumented verifier
needs just one symbolic member. A program that could branch on which
member was selected would break the argument.

We return to the concrete invariant in [chapter 16](reduction.md).
First we need to explain how it can survive a call whose implementation
is hidden.
