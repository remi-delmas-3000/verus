# When a watch can look elsewhere

A callee leaves the ordinary bit y unchanged. Initially y is true.
Suppose the only frame fact we publish depends on the watch.

```text
Post(i,y,y') = (i = true implies y' = y)
```

The caller needs `y' = true`. An analysis conjoining the postconditions
at every index knows that fact from the instance at true. A proof with
one arbitrary index also has to succeed at false, where the summary
allows y to change.

| Observation | Allowed values of y′ |
|---|---|
| Watch false | false, true |
| Watch true | true |
| Both constraints together | true |

[`Elsewhere.elsewhere`](../appendix/modular.md#the-watch-elsewhere)
checks this example. It is a minimal model of what can go wrong when
a call introduces fresh values and filters them with assumptions. It
makes no claim about the details of a particular earlier experiment
with CBMC.

## The quantifiers change at an assumption

For a watch-independent demand Q,

```text
∀ i, (P(i) → Q)    is equivalent to    (∃ i, P(i)) → Q
```

This can be much harder to prove than `(∀ i, P(i)) → Q`. An index where
P is easy to satisfy can make Q hard to justify. This is why a demonic
assertion about every store can work even when using the resulting
pointwise fact to justify an ordinary value assertion fails.

## A sharp test for a given contract

Fix one input `(v,a)` satisfying all the local entry checks. For each
watch define the set of possible **shared** outputs after hiding just
its local monitor.

```text
Outputs(i) = { u | ∃ l, Postᵢ(v,a[i],u,l) }
```

The joint checker uses one u and a family b satisfying
`∀ i, Postᵢ(v,a[i],u,b[i])`. The set of possible u is the intersection
of all the output sets. A local checker at i has to handle everything
in `Outputs(i)`.

**Lean checked.** [`agree_iff_wp`](../appendix/modular.md#the-agreement-criterion)
says the two rules agree for **every pointwise continuation** precisely
when all watches allow the same set of shared outputs at every jointly
admitted input. Their monitor states may differ.

* If they agree, keep the requested local pair at i. Choose an exit with
  the same u at every other index. The resulting family is a joint
  exit. Apply the joint proof to recover the local continuation at i.
  The other direction just instantiates each local proof on its part of
  a joint exit.
* For necessity, take the demand “every watch can produce this u.”
  Every joint exit satisfies it. An extra output allowed locally at
  some index would refute that local obligation.

This compares two ways to use **the same summary**. It does not compare
the summary with an implementation, or cover an additional relational
constraint between different loan states. A fixed client may also need
less than equality for every possible continuation.

## Two different repairs

**Keep common facts common.** Publish `y' = y` at every watch. All
output sets now agree. [`repaired`](../appendix/modular.md#the-watch-elsewhere)
checks the fix. An ordinary contract about a returned permission's
address and contents can play precisely this role in Verus.

**Keep outcomes paired.** Imagine instead a provider that chooses a bit
and stores it in a permission, leaving only the corresponding loan
readable. Both loans must be readable at entry.

| Stored bit | Loan 0 | Loan 1 |
|---|---|---|
| 0 | Readable | Disabled |
| 1 | Disabled | Readable |

At each watch the local exit relation says `readable' = (i = bit')`
and the address stays fixed. A client reading the selected loan
succeeds. The opposite choice fails. Drop the equation, retaining just
the address. Both individual sets of ordinary outputs are still
`{0,1}`. But a legal value and a legal local state can now be paired
in an impossible way. **Even the joint checker with this weak contract
loses the safe client.** See the [checked two-loan example](../appendix/modular.md#two-loans)
and [weakened summary](../appendix/modular.md#clients-and-a-weakened-summary).

One useful design is to choose a case from shared inputs and compute
the shared output and the local transition from the same case. A total
local update gives [`choice_agree`](../appendix/modular.md#a-common-choice).
We still owe independent evidence that the choices cover the provider.
