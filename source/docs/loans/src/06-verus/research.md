# Outstanding proof obligations

A fixed arbitrary watch can answer a surprisingly broad question.
For the permission machine in [chapter 16](../03-mathematical-foundations/reduction.md),
there is no loss in the safety verdict from tracking one loan, one
possible releasing protector and a byte, with a separate common guard.
A body checked at every watch can publish a conservative summary that
is safe for callers to use in that model.

The remaining work is to connect that theorem to the real program and
the guarantees clients receive. The following steps are ordered by
what each enables a reviewer to conclude.

## 1. Prove the transition used by a residual-bearing call

Start with the live and written lenders. Require provider evidence
for the entire transition used by the caller. Introduce a variation
that keeps the result origin and changes an unrelated monitored
permission by writing the old value back. Remove the evidence again
and require the call to lose the corresponding proof. Check the
discarded-result case too.

A stronger test keeps a valid provider and strengthens only the promised
effect. A proper refinement check must fail at conversion. A type-based
constructor incapable of seeing the provider difference cannot justify
the extra promise.

## 2. Give a residual one meaning from conversion to use

Preserve a nonempty implied requirement with its binders. Check both
directions of refinement, transport the restriction, then verify a
separate consumer from its imported contract. Exercise two invocations
with distinct incoming states, including an unmet requirement on a
discarded call. Account for every use. Rejection of all transfers
would be safe but would leave the intended supported case missing.

Provide separate evidence for A and B. The bounded-duration rule needs
a theorem relating a retained obligation to every use allowed by the
provider, including stores and escapes.

## 3. Relate the monitor to execution

| Remaining claim | Evidence to seek |
|---|---|
| Correct input events | A correspondence for evaluation order, retags, spans, fresh names, copies, stores, destruction and exits |
| Complete aliasing semantics | Extend the transition proof to cells, deallocation, relevant protector variants and the intended Miri release rules |
| Faithful implementation | Prove the two ancestry bits and release mask are correct at each use, including joins and stored pointers |
| Loops and recursion | An inductive invariant or recursive call rule that preserves the family relation and name freshness |
| Ordinary values | A justification for lifetime and prophecy resolution at reads, moves and reborrows |
| Ghost resources | A semantics of retained authority through partial moves, erased tokens, guards and interference |
| Runtime preservation | Show ghost instrumentation and proof-only conversions preserve observable execution and ABI |

Keep each claim separate. More finite comparisons are useful for
finding mistakes in an event extractor. They cannot establish
correspondence for every supported program.

## 4. Specify the public boundary

For the first milestone, establish a complete collection of possible
targets at each call. Then ask what guarantees the full Rust type can
supply for **arbitrary safe implementations and clients**, including
code outside Verus. A possible statement quantifies over clients that
satisfy a stated safe typing judgment strengthened with the coercion
check. Prove they can meet the API entry requirements, preserve any
restricted callable evidence and safely use the exported results.
Identify where that judgment is enforced across crates. This theorem
is open.

The external-body boundary remains the one in
[chapter 21](../04-function-pointer-contracts/boundaries.md). A checked
client can depend on declared trusted guarantees. Any stronger use must
be justified on the checked side.

## The next experiment beyond borrowing

Try another property whose violation has a small witness, such as
access through an expired generation of a tracked token. Define the
full transition first. Choose a candidate observation and look for two
prefixes with identical observations but different answers to the next
guard. If one exists, identify which history is missing. Repeat the
exercise across a call that hides its implementation.

That is how we arrived at the second watched tag. The reusable part of
the design is the question a verifier asks of each operation and opaque
call. Given the particular observation I have carried here, **what
could happen to it, and what may I still rely on afterwards?**
