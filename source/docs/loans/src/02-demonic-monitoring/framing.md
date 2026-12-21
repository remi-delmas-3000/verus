# Framing with one arbitrary observation

Suppose a loop initializes an array of length `n`. We would like to
show that every element is zero on exit. Pick an arbitrary in-bounds
index `k` before the loop and keep it fixed.

```text
i = 0
while i < n:
    a[i] = 0
    i = i + 1
```

For this k the invariant can be as small as

```text
0 ≤ i ≤ n  and  (k < i implies a[k] = 0)
```

At entry the implication holds vacuously. If `k = i`, the store supplies
the new fact. If `k < i`, it preserves the old fact. Otherwise the
obligation for k has not yet arisen. At exit `i = n`. Since k was
arbitrary, every element is zero. If `n = 0`, there are no element
claims and the separate bound on i still matters.

This is **demonic** choice. The proof has to survive the least
convenient legal index. Randomly sampling a few indices cannot establish
this claim. In a verification condition an unconstrained ghost parameter
can stand for k. One witness to failure defeats the proof.

## Ask about a write, even one that changes no value

Imagine a caller that forbids its callee to write outside a region F.
Start the call with one watched location b and a clear history bit.

```text
seen₀(b) = false
seen'(b) = seen(b) OR b belongs to the current write range
```

At return require `b outside F ⇒ !seen(b)`. If the callee performs
`*y = *y` outside F, the watch on a byte of y exposes the violation.
A postcondition about equality of final contents would miss this write.

For an array of four-byte elements, a store to element j hits b exactly
when the allocations agree and

```text
base + 4·j ≤ offset(b) < base + 4·(j+1)
```

This checks inclusion of the **bytes written** in F. A specification
that requires the entire store to fit one particular declared object
would need an additional whole-access check. Start a new history bit
at a new checkpoint. Comparing an already set bit before and after a
call cannot tell us whether that call wrote again.

## Framing as a question about one observation

A frame describes what we can safely carry across an operation. Choose
the observation the client needs. The answer can be stronger or weaker
depending on that choice.

| Question about b | State to remember |
|---|---|
| Are its final contents unchanged? | Initial and final value or a preservation relation |
| Did anyone write b during this interval? | An initially clear history bit |
| Can I still read b through W? | The permission of W at b and evidence needed for transitions |
| Is this the same allocation? | An allocation identity that changes on reuse |

A method can offer a relation for any chosen b. The client can recover
a frame by proving that the component it uses is preserved. Existing
proofs about ownership and separation can justify which accesses are
possible. Pointwise monitoring by itself supplies no rule for splitting
or duplicating resources.

A property about *two* bytes can require more. If a branch changes
exactly one of them, each byte separately may have changed. Recombining
two independent possibilities can suggest that both changed. Preserve
the branch selector, observe a pair, or prove the joint fact in the
ordinary value logic.

## Checking a property and using it

The forbidden-write example checks a universal fact by **asserting**
the condition for an arbitrary b. Using a callee's contract reverses
the direction of reasoning. The caller **assumes** a postcondition and
must establish the next assertion. If the postcondition only constrains
a shared result when the watch happens to hit, a watch elsewhere may
know too little. We will [derive the exact condition](../03-mathematical-foundations/agreement.md)
under which these two ways of using all observations agree.
