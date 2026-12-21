# A checked reduction for protector release

We can now answer the question raised by the
[two-byte experiment](../02-demonic-monitoring/release.md). The watch
that missed a release can still say Reserved. How do we know that
another watch will remember enough to reject an illegal continuation?

**Lean checked for a restricted machine.** [`Protectors.lean`](../appendix/protectors.md)
instantiates the modular model. It proves the reduction for ordinary
bytes, strong reference protectors, resolved access paths and an explicit
sequence of permission events. We can expose the result as a contract
theorem for callers of hidden providers.

## What gets compared?

At one byte the full machine maps each tag to a permission and a log.
The log has three bits. Is the tag protected? Has the byte been touched
through the tag or any descendant? Has it been written that way? A local
view for (W,T) stores the logs for W and T and a single permission for W.
Storing both full logs simplifies this model. The fork uses a smaller
selection of fields plus information about ancestry and cells.

```lean
{{#include ../../lean/Protectors.lean:175:180}}
```

An [ordinary event](../appendix/protectors.md#permission-events)
specifies an action for each tag. Examples include a new name, an own
access, a foreign access and clearing protection. The event labels can
encode a creation read followed by a fresh child. A name selected before
its creation has permission `future`. The creation action requires a
fresh name. The compiler must supply the correct event order and
membership tests.

An end event names a source and a predicate selecting the incomparable
tags affected by its release. The full machine reads the source's log.
A view consults the history of its own T, and applies this access only
when T is the source. The two machines share the permission table but
**disagree in general about which end accesses a view processes**.

## The invariant that pays for skipped releases

Fix W and a byte. Write q for the true permission and `p(t)` for the
permission remembered by the view (W,t). We require both clauses below.

```lean
{{#include ../../lean/Protectors.lean:112:114}}
```

`behind h p q` allows equality and exactly these ways to lag.

| Monitor p | Full q | Condition |
|---|---|---|
| Reserved | Conflicted | A competing read may have been missed. |
| Active | Frozen | W is unprotected. |
| Any created state | Disabled | W is unprotected or has not touched the byte. |

The last row excludes silently losing an accessed, protected loan.
The [family invariant](../appendix/protectors.md#a-whole-family) also
requires that both logs in every view are exact. Regular actions update
these logs from the common event. The special end access changes
permissions of competing branches without adding an own access to their
histories.

Initially all views can copy the relevant components of the full state.
For a newly started isolated execution these can be empty or future
entries. For an already running caller we carry the existing family
relation through the call.

## Why a witness survives

The [finite transition lemmas](../appendix/protectors.md#order-and-transition-lemmas)
check the cases over the permission enumeration and the log bits. Read
`behind` as “could have missed damage.” The important facts are these.

**Ordinary step.** If q allows the action, every p behind it also
allows the action and remains behind after the update. The view with
`p(t) = q` has the exact guard and takes the same transition. It still
witnesses equality. If q disallows the action, that exact view rejects.

**End access by U.** An affected W sees a foreign read or write. The
view with `T = U` knows which one from U's log. The foreign guard agrees
for permissions related by `behind`. That view can therefore catch a
failure even if it was previously behind. On a legal step, all the
other views may skip the damage and remain behind.

There are two cases for equality after a legal release.

1. If q stays the same, a previous exact view stays exact. Either it
   skipped the access or the access was a no-op for q.
2. If q changes, the view with `T = U` **catches up**. For example, an
   unprotected Active permission may already have become Frozen in the
   full machine. A subsequent foreign write disables both. The finite
   lemma proves the statement for every permitted case.

That is the induction behind [`ordinary` and `release`](../appendix/protectors.md#preserving-a-witness).
The rest of the proof assembles all columns and shows guard equivalence
and preservation of the relation. Selecting a different mathematical
witness after a transition never changes the identity in a running view.

## Put all bytes back

[`Bytes.Op`](../appendix/protectors.md#arbitrary-bytes) gives an operation a
whole-operation guard, a per-byte event description and a shared result
function. Byte identities can include allocation generations. The
chosen index is either a triple (byte,W,T) or a distinguished check of
the common guard. The latter handles obligations even when the byte
domain is empty. The native code can repeat a whole-range check at
every watch instead when there is always a legal watch.

At each byte the previous theorem applies. The operation chooses its
ordinary result independently of the watch. Given a full step, update
the whole family. Given a particular local step on a safe input, the
deterministic full step and that updated family realize it. This proves
`Bytes.exact_op`. Applying the body theorem yields

```lean
{{#include ../../lean/Protectors.lean:443:446}}
```

## Hide the providers

Let `impl n` be a provider body and `spec i n` its contract at watch i.
Use `implements` in the sense of [chapter 14](calls.md). The following
theorem takes two proofs as inputs. Each provider implements its summary
at every watch, and the caller verifies against those summaries. Its
conclusion is safety for the caller using the full provider bodies.

```lean
{{#include ../../lean/Protectors.lean:457:464}}
```

The [next theorem](../appendix/protectors.md#callers-of-hidden-providers)
adds reverse refinement and gives equal verdicts. This is a sufficient
condition for precision. A provider can give up precision and still
supply a sound contract.

## Check the running example

[`Example.sole_witness`](../appendix/protectors.md#the-two-byte-experiment)
uses just two names at element 1. It begins after T's entry read. In
the write variant exactly the view tracking the new sibling W and the
releasing T rejects. In the read variant all four views accept.
`Example.computes` connects the executable Boolean check of each schedule
to the semantics used in the theorem.

## Scope of the result

The theorem is about the supplied events. It assumes the compiler
knows the right own/foreign classification and release mask. It permits
abstract schedules and does not construct the parent tree from Rust,
check the stack discipline of every call, or validate retag insertion.
The release rule here targets incomparable branches. The proof does
not establish equivalence to every Miri rule. It omits interior
mutability, deallocation and name reuse from this permission machine.
The slot machine's separate proof of allocate and free cannot fill
that gap automatically.

The theorem also leaves open the connection to Rust values, erasure,
prophecies, tracked resources, arbitrary loops, unwinding and compiled
code. That is why the next part starts with what an ordinary Verus
contract already has to say about a call.
