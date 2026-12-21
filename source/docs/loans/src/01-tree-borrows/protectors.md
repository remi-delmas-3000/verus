# Protectors and function calls

Consider a shared argument to a function that calls unknown code.

```rust,ignore
fn read_once(x: &u32) -> u32 {
    let a = *x;
    opaque();
    a
}
```

Imagine a compiler moving the load below `opaque()`. Under the rules
we have seen so far, unknown code with access to an old raw pointer
might write the integer. That would disable the unprotected shared
loan. The original function never uses it again. Moving the load would
introduce a forbidden access into an execution that our simplified
rules had allowed.

This thought experiment motivates a stronger rule for arguments. It
does not establish that a particular compiler performs the optimization.
The [Tree Borrows paper](https://plf.inf.ethz.ch/research/pldi25-tree-borrows.html)
studies the optimization guarantees of the model.

## A promise for one invocation

On entry, retag an ordinary reference argument as A and mark A
**protected**. A protector belongs to the dynamic invocation. For a
strong reference protector, an access that would disable A at a byte it
has accessed is itself forbidden. Deallocating the protected referent is
also forbidden. Creation already reads the referent in our scalar
example. The conflicting write inside `opaque` would therefore be UB
even if the original function never consulted `x` again.

Protection persists through nested calls. A nested reborrow can get
another tag with a protector that ends earlier.

```text
outer enters     A protected
  inner enters   A protected    B protected, child of A
  inner exits    A protected    B unprotected
outer exits      A unprotected  B unprotected
```

Losing a protector ends that invocation's extra guarantee. A node can
remain the ancestor of a perfectly usable returned reference.

## A read can prevent a later write

For a protected mutable argument at an accessed byte, we must account for
two possible orderings of conflicting accesses. Suppose a sibling path
reads the same byte.

* After an own write the tag is Active. The foreign read conflicts
  immediately with the protection.
* Before any own write the tag may still be Reserved. Record the foreign
  read by changing it to **Reserved Conflicted**, or `ResC`. An own
  write while the protection remains in force is forbidden.

| Permission while protected | Own read | Own write | Foreign read | Foreign write |
|---|---|---|---|---|
| Reserved | Reserved | Active | ResC | Forbidden |
| ResC | ResC | Forbidden | ResC | Forbidden |
| Active | Active | Active | Forbidden | Forbidden |
| Frozen | Frozen | Forbidden | Frozen | Forbidden |

This table assumes an ordinary byte already accessed through the
protected loan, including its creation read. For a byte outside the
creation span, the model tracks whether the loan actually touched that
byte. Once the protector is removed, the conflict flag no longer
prevents activation. Other loans can still forbid the operation.
See [the motivation for protectors](https://perso.crans.org/vanille/treebor/protectors.html).

## Walk a reference over a call boundary

Consider `fn first(x: &u32) -> &u32 { x }`. Focus on the current fork's
shared scalar return summary. Give the caller's input the tag P.

```text
P   caller input
└── A   argument, protected on entry
    └── R   callee's return place
        └── D   reference delivered to the caller
```

| Phase | Event at the scalar |
|---|---|
| Entry | Check the parent read. Create protected A below P. |
| Return value | Materialize R as a shared descendant of A. |
| Exit | Check and apply the protector end access. Remove protection from A. |
| Delivery | The caller creates D below R. |
| Later use | Check D against the permissions that hold at the use. |

The retags give the path fresh identities within one allocation. A
result from another root would have different ancestry even if it
denoted the same integer.

## Return can affect other branches

At a relevant byte the fork records the strongest access through an
argument tag or a descendant during the call.

| History through the protected path | Effect on a competing branch at release |
|---|---|
| No access | None |
| Reads only | Foreign read |
| At least one write | Foreign write |

This access changes permissions without storing a value. It spares
returned descendants. The fork applies it to incomparable branches.
[Miri's end-access implementation](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/tree.rs)
also walks the source and ancestors. [Chapter 16](../03-mathematical-foundations/reduction.md)
formalizes the fork's narrower rule.

Apply all end accesses in a frame before clearing its protectors.
Clearing one early could hide a conflict between arguments. Enclosing
frames keep their protectors.

Now try moving a single write from the callee to its caller.
