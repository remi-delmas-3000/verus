# Values, prophecies and ownership

The Lean argument left one large parameter unexplained. What belongs
in the ordinary state V? In Verus this can include a logical view of a
value, information about the eventual result of a mutable borrow, and
tracked authority to use a resource. These play distinct roles at the
same call.

## An ordinary mutable borrow

Imagine returning the first field of a mutable pair. A useful contract
relates the outgoing pair to the returned reference.

```text
initial value of the result = first component of the old pair
final pair = (final value of the result, old second component)
```

The caller can change the first field after the function has returned.
Consequently the second line relates values that may still be unknown
at the return point. This is a use of **prophecy**. For `r: &mut T`,
`*final(r)` denotes the value when that borrow expires. A contract can
relate this future value to other observations without letting the
program inspect future choices.

The distinction matters for a verifier. Before the mutable path writes,
a foreign read under Tree Borrows can see the original value while the
path is Reserved. Resolving a prophecy too early could replace that
observation by the later value. The aliasing theorem in part III
supplies no rule saying when an ordinary value has resolved. See the
fork's [guide to mutable references](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/docs/guide/src/mutable-references.md).

## Permission to act

A raw-pointer `PointsTo<T>` in `vstd/raw_ptr.rs` has a specification
view containing a pointer and `MemContents<T>`. That distinguishes an
initialized value from an uninitialized location. A write through the
primitive `ptr_mut_write` requires the old permission to match the
pointer. Its postcondition fixes the final pointer and contents. Such
facts can be available to a caller at **every** watch.

A different API, `vstd::cell::pcell::PCell<T>`, associates its own
`PointsTo<T>` with a cell ID. Equal contents in another cell do not
satisfy the ID check.

| Operation | Authority needed | What the call does |
|---|---|---|
| `borrow` | A shared loan of the matching token | Returns a shared reference dependent on the loan. |
| `borrow_mut` | An exclusive loan of the matching token | Relates the token's final value to the mutable result. |
| `into_inner` | Ownership of the cell and token | Consumes them and returns the value. |

**Model.** For a permission-governed operation, possessing the required
authority is a necessary safety condition. An actual unauthorized use
violates the resource rules even when a physical check alone would
succeed. The implementation may erase the token. A resource violation
does not establish Miri UB in that erased execution, and a failed proof
alone does not establish a reachable violation.

## A reference can depend on two things

`PCell::borrow` returns a reference into the cell. Its validity also
depends on a live loan of the matching token. The trusted primitive's
`#[verifier::trusted_loan_dependency(perm)]` annotation identifies
that second dependency. A checked wrapper must carry it forward.

```text
read through r
├── the access through r's tag is physically permitted
└── the matching permission still authorizes this use
```

Suppose a guard holds a token. Reading before release can be legal.
Releasing the guard and then reading with the old loan can violate the
protocol even if no writer runs. Acquiring a new guard does not, by
itself, revive a borrow from the old one.

**Replayed.** In `dropped_bounds/moved_lender_direct.rs` a reference
`a` borrows `perm`, then `let moved = perm` moves that binding. The
same function still owns the token. Mode B rejects `a.borrow_mut()` at
the write. The function has physical status `no_local_owner_selected`.
This is evidence about the tracked dependency.

These ordinary and tracked facts can stay in their own proof systems.
A modular call still needs to tie the resulting facts to the same
behavior that produced the outgoing monitor.
