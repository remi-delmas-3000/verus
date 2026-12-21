# Following one loan

Choose a loan W and an allocation-byte pair b. W can name a loan
that will be created on iteration 300, or one that is never created.
The monitor starts with `NotYet` for such a loan. At the event that
creates it, the monitor learns its initial permission. Thereafter it
tracks permission changes at b, including a possible transition to
`Ended`. Reusing W for a later unrelated loan would destroy the history.

## One ancestry bit

For every pointer value P, keep a ghost bit `P.under`. It is true
exactly when W occurs on P's path from the root, including P itself.
When a child named N is created, update the bit by

```text
child.under = parent.under OR (N = W)
```

Why does this work? An allocation root has a path of length one. Test
its own name. Each child extends the parent's path by its fresh name.
The membership test for the extended path has precisely the two cases
above. A pointer copy that carries the same tag keeps the bit. A chosen
pointer from a branch must carry the bit of the chosen value.

For a fixed W, computing this bit takes no walk through the accumulated
tree. In a full proof the compiler must preserve it through variables,
temporaries, stores, projections, arguments, results and captures.
Looking up just the last variable assigned is insufficient.

## One access

Give P its allocation, designated span `[lo,hi)` and allocation extent
`[alo,ahi)`. For the watched byte `b = (la,l)` the fork computes

```text
in_bounds(P) = P.alo ≤ P.lo ≤ P.hi ≤ P.ahi
hits(b,P)    = P.alloc = la AND P.lo ≤ l < P.hi
```

At a hit, `under` selects the own or foreign column of the permission
table. An own read through an ended loan fails. A legal access updates
that loan's permission and relevant history. A miss leaves the
byte-specific permission unchanged. Birth and destruction can still
require bookkeeping independent of the accessed range.

## A stale read from beginning to end

Consider the following **event sketch**. Assume for now that `first`
returns a descendant of its argument with the shared scalar effect.
A later chapter will explain why the caller needs evidence for that
assumption.

```text
x = 5
r = first(&x)
x = 6
read through r
```

Fix b at byte zero of x. Choose W to be the shared borrow created at
`&x`. All fresh names below are distinct.

| Event | Path bit for W | W at b afterwards |
|---|---|---|
| Create owner X | X has false | NotYet |
| Create W through X | W has true | Frozen |
| Enter argument A below W | A inherits true | Frozen |
| Make return R and deliver D | Both inherit true | Frozen |
| Owner X stores 6 | False, a foreign write | Disabled |
| Read via D | True, an own read | Forbidden |

The shared argument's protection ended before the owner store. The
store can thus disable W. Reading through D subsequently requires W.
Remove the owner store and the same last read succeeds. A watch on
the owner alone would miss the failure.

**Implementation detail.** `vstd/loans.rs::initial_state` returns a
particular witness in its proof body. Its contract constrains only the
shape of the initial monitor, leaving the identity fields arbitrary to
a modular caller. An isolated scalar body can start there. A callee
borrowing caller storage must receive the caller's state and keep the
chosen identities fixed.

The one-bit argument explains path membership. It leaves a harder
question. How can we update W if an event depends on what happened
through a completely different tag?
