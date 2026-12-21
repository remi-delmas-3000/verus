# The cost of a borrow forest

An interpreter can keep a tree per allocation. At a store it walks the
tree and asks, for each affected node and byte, whether the store is
legal and how the permission changes. The verifier has to consider many
executions at once.

Suppose a method repeatedly reborrows a cursor into a slice. Each
iteration creates a fresh node. A malicious caller might already have
made unrelated loans on the same allocation. A function verified once
must accommodate all the caller states admitted by its interface.

A direct mathematical representation might look like this.

```text
parent       : Tag → Option Tag
permission   : Allocation × Byte × Tag → Permission
protected    : Tag → Bool
history      : Allocation × Byte × Tag → { untouched, read, written }
```

Symbolic maps can represent arbitrarily many entries. The hard part
is proving properties of their updates. One symbolic store changes
arbitrarily many entries according to ancestry and overlap. A loop
invariant may have to describe the changing tree and relate old nodes
to new ones. An opaque call poses the same problem at its boundary.

## Look for a witness

Return to the failed shared-child read. To explain the failure we can
point to a specific byte, a particular shared tag S and the intervening
write. With a different choice, say the owner tag, the read might look
perfectly legal. That is fine if we can make the proof cover **all**
choices.

For the moment, try factoring the full check into local checks.

```text
Full permission guard = for every (allocation, byte, tag),
                        the local permission guard holds
```

The local guards can depend on common inputs. The address of the store,
the value of a branch selector and the actual width of an element need
to be known to all observers that use them. A failed alignment check or
an out-of-bounds range is a separate whole-operation failure.

This suggests two questions.

* **Detection.** If the execution fails, is there a fixed observation
  that exposes a failure?
* **Evolution.** Can we keep the information that observation needs
  through every earlier step, using only the state we chose to retain?

Detection alone is insufficient. Choosing S *after* the last read does
not restore the information that a write disabled S six calls earlier.

## What we hope to save

The proposed reduction keeps a fixed number of fields per monitor and
a fixed amount of extra information per live pointer. The number of
pointer variables, distinct symbolic expressions and verification
conditions still depends on the program. Fresh identifiers may be
unbounded mathematical integers. The goal is to avoid building the full
dynamic forest in each proof. This is a representation argument.
Solver cost has to be [measured separately](../06-verus/evaluation.md).

Before asking whether the technique works for borrowing, try it on a
property whose witness is obvious.
