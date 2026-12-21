# Does one demonic watch suffice across a call?

Suppose a caller hands a permission to a callee and later reads through a
reference. We want to check the caller once with an arbitrary fixed watch.
Could it matter that a watch looking elsewhere learned less about the call?

**Yes, for precision.** The [Lean development](lean/ModularLoans.lean)
separates three questions. Each comparison concerns the mathematical
safety verdict, independent of solver timeouts.

| What are we comparing with one watch universally checked? | Result |
| --- | --- |
| The actual provider running with full loan state | Every real failure has a rejecting watch under the coverage and safety obligations below. |
| The same provider, asking for exactly the same verdict | We get equivalence if the entry checks are exact and every local joint exit can be realized from the same full input. |
| All watches using the same modular contract together | For every pointwise continuation, equivalence holds exactly when the watches agree on the possible shared outputs. |

The last two comparisons can give different answers. Even an analysis
that tracks every loan can lose information by using a weak contract.

## 1. Two loans and one permission

Imagine two loan names, 0 and 1, both initially readable. A callee picks
a bit, writes it to an initialized cell at the same address and leaves
only the selected loan readable. These are the two possible exits.

| Permission after the call | Loan 0 | Loan 1 |
| --- | --- | --- |
| (address p, value 0) | readable | disabled |
| (address p, value 1) | disabled | readable |

The caller reads through the loan selected by the stored bit. At watch
`i`, the callee can give this summary.

```text
address' = address
readable' = (i = value')
```

The continuation needs `i = value' → readable'`. If the watch looks
elsewhere, that implication holds. If it watches the chosen loan, the
second clause proves the read legal. Reading through the opposite loan
fails. [TwoLoans.callers](lean/ModularLoans.lean#L253-L340) proves agreement
with a separately defined two-loan semantics for every caller in this
little language, including repeated calls and branching on the bit.

Now weaken the postcondition to just `address' = address`. Both values
are possible, and at each watch both permission states are possible.
The weakened contract is verified. But it permits value 0 with loan 0
disabled. Lean proves the safe caller fails with either one arbitrary
watch or all watches together in
[loose_verified, loose_together and false_alarm](lean/ModularLoans.lean#L342-L368).
The loss came from forgetting which outcomes belong together.

This example models the address and initialized value of one permission.
Its two loan transitions are illustrative. It contains no Rust aliasing
rules or proof of linear ownership.

## 2. The computation model

[Action and Body](lean/ModularLoans.lean#L12-L41) give a relational
semantics for function bodies. Each control path is finite. A primitive
or a call has an entry safety obligation `ok` and a relation `post` on
normal exits. A call can have multiple outcomes. A safety failure inside
a callee cannot be hidden by dropping its return from the relation.
The provider must prove safety separately, even for an empty exit set.

* `V` carries facts shared by all watches, such as arguments, results,
  permission views and any choice the continuation must see.
* `G` is the full loan state. No concrete heap representation is required.
* `I` indexes watches. Each has state `L`, possibly including projected
  pointer tags. The checker keeps the same index through every call.
* `R(v,g,a)` relates the full state to an entire family `a : I → L`.
  Direct projection is one possible invariant. A family may instead
  contain approximations that collectively witness every violation.

The next instruction can depend on the shared result. For a continuation
with safety condition Q, the call obligation at watch i is

```text
ok_i(v, a[i]) AND
∀ u l, post_i(v, a[i], u, l) → Q_i(u, l)
```

The pair `(u,l)` is quantified together. For example, a returned pointer
may have a common address in u and ancestry bits specific to l. A
function-pointer call must cover every possible target. The target can
be hidden when the relation retains the consequences of its choice.

## 3. Sound replacement and equality with the provider

Start with related inputs. [Covers](lean/ModularLoans.lean#L43-L85)
requires two facts about each primitive or call.

1. If all local entry checks pass, the full operation is safe.
2. For every real exit `(u,h)` on such an input, there is a family b
   satisfying `R(u,h,b)` and every `post_i(v,a[i],u,b[i])`.

For a checked provider, prove its local body safe from the advertised
precondition and prove the postcondition on every exit. This is
`Implements`. Given coverage of the body, `Covers.summarize` derives
coverage of the published contract. This step can be repeated up the
call graph. An external provider's corresponding guarantee is trusted.

**Why the proof composes.** Pick any real exit. Coverage supplies the
same shared u for every watch. Each local caller already checked the
continuation on its particular `(u,b[i])`. The family invariant now
holds at the continuation's entry. Apply induction to the rest of the
body. [sound and failure_witness](lean/ModularLoans.lean#L145-L176)
give acceptance in the full semantics and, contrapositively, a fixed
rejecting watch for every unsafe body. The latter need not reject at the
same instruction if an earlier conservative check already failed.

For the reverse direction, [Exact](lean/ModularLoans.lean#L60-L67)
also requires that safe full inputs pass all local entry checks and
that each allowed local exit `(u,l)` at i extends to a real exit from
**that full input**, with a related family b satisfying all posts and
`b[i] = l`. To prove a local continuation safe, take this real exit and
apply the full caller's safety guarantee there. Different choices of i
may use different real exits. We never need every combination of local
outputs to coexist in one execution.

[Exact.bind and same_verdict](lean/ModularLoans.lean#L119-L168) lift
these facts to entire bodies. [Exact.summarize](lean/ModularLoans.lean#L86-L102)
gives one sufficient way to retain this precision when publishing a
summary of an already exact local body. Prove refinement in both
directions. Ordinary provider verification establishes only one.

## 4. The watch that looks elsewhere

Now compare two ways of using **the same contract**. The all-watch
version takes a single shared u and a family b with

```text
∀ i, post_i(v, a[i], u, b[i])
```

The one-watch version takes only its own pair `(u,l)`. At an input
where all entry checks pass, let

```text
Outputs(i) = { u | ∃ l, post_i(v, a[i], u, l) }
```

The all-watch version can continue on the intersection of these sets.
A single watch must handle every u in its own set. This explains the
exact criterion proved by [agree_iff_wp](lean/ModularLoans.lean#L193-L245).
For every pointwise continuation Q, the two verification conditions
are equivalent if and only if all watches have equal output sets on
every admitted input.

* **Sufficiency.** Given any local pair, keep its l. For each other watch
  choose an exit with the same u. These form a joint exit, so the
  all-watch proof establishes Q for the original pair.
* **Necessity.** Choose Q to demand that every watch can produce u.
  Every joint exit satisfies Q. If a single watch can produce an extra u,
  its local proof fails.

[modular_verdict](lean/ModularLoans.lean#L246-L251) applies this test
per operation to obtain equivalence for a whole body. A particular caller
might need less. The necessity result quantifies over **all** pointwise
continuations. The joint semantics here conjoins the local contracts.
Additional cross-loan constraints require the more general argument in
section 3.

[Elsewhere](lean/ModularLoans.lean#L383-L421) checks a minimal version of
the suspected frame problem. A shared bit y starts true. The postcondition
is `i = true → y' = y`. The caller demands `y' = true`. The watch at
true allows only true. The watch at false also permits false. Checking
both posts together succeeds, whereas a single arbitrary watch fails.
Putting `y' = y` in the ordinary value contract repairs the proof.
This reproduces a logical failure mode without assuming how any earlier
CBMC experiment was implemented.

## 5. What this suggests for Verus

The fork's [PointsToData](../../vstd/raw_ptr.rs#L169-L184) carries a
pointer and possibly uninitialized contents.
[ptr_mut_write](../../vstd/raw_ptr.rs#L579-L591) constrains the final
pointer and value, and [ptr_mut_ref](../../vstd/raw_ptr.rs#L638-L650)
relates final contents to the final referent. These facts can stay in
the shared part of the contract at every watch. Prophecy or final-value
constraints must still be justified by the value semantics.

Verus can introduce fresh values. For example, the
[call translation](../../vir/src/sst_to_air.rs#L2018-L2045) emits a havoc
for a reused destination and assumes the callee's ensures. What matters
here is which joint outcomes remain feasible after applying the contract.
The example in section 4 needs only one unconstrained bit.

A useful contract form chooses an allowed case using shared inputs,
computes the ordinary result, and uses the same case to update the
monitor and projected tags. [choice_agree](lean/ModularLoans.lean#L370-L381)
proves agreement for this form when the local update is total.
[shared_callback_result](../../vstd/loans.rs#L534-L566) already uses a
common choice for the monitor and result tag. This pattern alone proves
neither coverage of all actual providers nor admissibility of every
choice. In particular, [pointer_call_effect](../../vir/src/loan_check/physical.rs#L363-L387)
selects an effect from type and layout information. The provider still
owes the full joint effect.

**A checked instance.** [Protectors.lean](lean/Protectors.lean) applies
the modular theorem to ordinary bytes with strong protectors. For
each watched loan at each byte, every local permission can differ
from the true one only in specified ways, and some choice of the
second tag has the exact permission. The proof maintains this relation
across skipped releases. [Chapter 16](src/03-mathematical-foundations/reduction.md)
explains how the result lifts to hidden providers.

**Remaining proof obligation.** Instantiate R for the native
[watch and pointer state](../../vstd/loans.rs#L38-L61). Prove detection
and preservation for real events, especially when a watch skips a
protector release and another watch witnesses the damage. Establish
initialization, trace coverage and correct call lowering. The Lean model
does not establish these facts, the semantics of prophecies or tracked
permissions, or a rule for unbounded loops, recursion or unwinding.

## Reproduce

From `source/` run

```sh
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true docs/loans/lean/ModularLoans.lean
```

The file imports only Lean's Init. The construction of an arbitrary
family of exits uses classical choice. Run
`python3 docs/loans/check.py --lean` to check the complete development
including the protector instance.
