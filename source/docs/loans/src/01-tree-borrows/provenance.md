# Memory, pointers and provenance

Two pointers read the same bytes. Can a write through one make a later read
through the other illegal, even if the write puts back the same integer?

Start with a program that needs no unsafe code.

```rust
let mut x = 7_u32;
let r = &x;
let saved = *r;
x = 7;
assert_eq!(saved, x);
```

Now change the last line to `assert_eq!(*r, x)`. The borrow checker rejects
the assignment. The original program can finish using `r` before the
assignment. The edited one still needs the borrow afterwards. Both
assertions seem obvious if all we tell a prover is that the value is 7.

Our ultimate goal is a verifier that can explain the second program's
problem even if `r` came back from an indirect call and the usual lifetime
evidence was lost. Start by separating three questions.

1. **Where are the bytes?** The address tells us where an access would go.
2. **Which storage is this?** An allocation has an identity and a lifetime.
   A later allocation may reuse the address.
3. **Through which path may we access it?** Two live pointers into the
   same allocation can have different permissions.

## Give storage an identity

Imagine an eight-byte array at address 1000, with allocation identity A.
Use offsets relative to its base. A half-open range `[lo, hi)` includes
`lo` and excludes `hi`.

```text
address       1000                1004                1008
offset           0   1   2   3   |   4   5   6   7   |
allocation A    [      a[0]      |      a[1]         )
```

An access to `a[1]` as a `u32` occupies `(A, [4,8))`. It touches byte
`(A,6)`. An access to `a[0]` misses that byte. A new allocation B at the
same address also misses it. Reading four bytes starting at offset 6
overruns A, even if the particular byte we were watching lies at offset 0.

These distinctions give us two kinds of check. Validate the whole access,
then ask what happens at a particular byte. This separation will matter
again for zero-sized objects, where there may be no byte to witness a
failed condition.

## What travels with a pointer?

Rust uses **provenance** for information about how a pointer may access
storage. The [standard library's account](https://doc.rust-lang.org/std/ptr/index.html#provenance)
explains why reusing an address cannot repair a use after free. In this
book we use a model in which an allocation and a **tag** identify a path
of derivation. A **loan** is the authority associated with a node on that
path. Its permissions can change during execution. A reference to a slice
also carries metadata such as length.

Treat the following as a drawing convention. The extra information is
ghost state in the model. No extra machine words are required in a
compiled Rust reference.

```text
r ──► (allocation A, bytes [4,8), tag R)
s ──► (allocation A, bytes [4,8), tag S)
```

A raw pointer can survive in a variable long after its authority to
access the bytes is lost. Dereferencing it still requires a justification.
This makes raw pointers useful for experiments that expose the dynamic
effect of a particular access. The ordinary examples in this part stay
within safe Rust unless explicitly identified as trace sketches or Miri
experiments.

## Three judgments

| Question | Evidence |
|---|---|
| Does this Rust source pass the static borrow checker? | A compiler run for this source and toolchain |
| Is this execution permitted by the chosen aliasing model? | A derivation in the model, or evidence for a concrete path from Miri |
| Does a Verus proof cover every relevant use? | The verifier's obligations, their discharge, and the scope of instrumentation |

The [Rust Reference](https://doc.rust-lang.org/reference/behavior-considered-undefined.html#undefinedalias)
leaves the precise aliasing rules open. We study [Tree Borrows](https://plf.inf.ethz.ch/research/pldi25-tree-borrows.html),
an operational proposal. We will explicitly identify the smaller machine
we prove results about in Lean. Alignment, initialization, valid bit
patterns and concurrency require further rules.

For the rest of this tutorial, start with one ordinary initialized scalar
and ask how R and S are related. The answer requires a tree.
