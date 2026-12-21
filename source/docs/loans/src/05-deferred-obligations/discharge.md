# A short use and a long promise

Compare three uses of the suspicious pointer. In all three, x is a local
integer and the pointer's written result type says `&'static u32`.

| Intended use | What has to be justified |
|---|---|
| Read immediately and keep the integer | The call is admitted, the returned loan is valid through the read, and no remaining obligation escapes. |
| Write x and then read through the old result | The intervening write must preserve the old loan for the read to be legal. |
| Return the reference to an unrestricted caller | The reference must meet the full promised duration, including uses after the local dies. |

A local observation can be harmless even in a program containing a bad
type conversion. Reading a live value now cannot prove that a local
reference is valid forever. Equally, checking that the result is never
read would miss a callee that violates a requirement during the call.

## Two ways to discharge a requirement

**Type-level discharge.** Instantiate the *complete* provider
signature at the call. Establish the required outlives facts from
available bounds. An actual static lender can satisfy a genuine static
requirement. A local lender cannot. Rejection is the safe outcome if
that longer lifetime really is required.

**Proposed bounded rule.** For a restricted, checked value, establish a
separate provider theorem for a justified local duration. A possible
first case is a shared reference to an identifiable lender, with no
escape beyond the current scope. A sound rule needs all of the following.

1. Identify the provider's assumptions, including any use inside the
   provider that could require a longer duration. Prove the contract
   we want to apply under the proposed instantiation. A caller cannot
   unilaterally shorten what the provider relies on.
2. Identify every place the result can reach. Include returned fields,
   captures, reborrows, callbacks, stores, drops and transfers to
   unchecked code. Bound the required interval, or reject the case.
3. Establish the entry conditions for the actual arguments and incoming
   monitor. Check the resource loans as well as the physical tags.
4. Prove that every allowed continuation preserves the required validity
   for that interval. This can require a capability and explicit
   preservation obligations on intervening operations. Check dependent
   uses against their current state.
5. At the boundary, establish that nothing still depends on the local
   justification. Any longer-lived claim needs a proof of its own.

A single `readable(r)` assertion is a point-in-time fact. A genuine
duration proof has to cover what happens next. A callee could retain
a pointer elsewhere even when its immediate result is discarded.

**Open.** The book's Lean theorems show how to compose valid summaries.
They do not derive this bounded rule from Rust's lifetime semantics.
Until the interpretation of the residual is justified on both sides,
require a stronger existing proof or block the call.

## What would count as evidence?

For the same provider, compare two invocations. Establish a reachable
admitted call under the retained condition. Then choose an input that
violates it and discard the result. A failure *at the second invocation*
shows that the checker required the premise without waiting for a
dereference. For a separate stale-use example, require the violation
at the later access. The two tests ask different questions.

Checker A in this fork can enlist rustc by exposing a corresponding
direct call to the actual target. Checker B must use its own reasoning
with `--check-loans --no-lifetime`. It may use typed signature facts,
but its independent claim cannot borrow rustc's inferred-region verdict.
The following chapter traces where that separation works and where
evidence is missing.
