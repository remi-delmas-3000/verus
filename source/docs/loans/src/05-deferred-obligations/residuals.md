# Carrying a deferred obligation

A conversion that cannot establish all of the provider's requirements
has two defensible outcomes. Reject it, or produce a **restricted**
callable whose contract retains the missing requirement. A condition
carried in that second way is a **residual**.

## Give the condition a scope

For the running example the destination precondition gains a conjunct
at *each invocation*.

```text
Pointer binder       for<'a>
Captured region      'long
Inherited condition  Outlives(BoundRegion(0), CapturedRegion(0))

Pre_restricted(args, 'a) =
    Pre_pointer(args, 'a) AND ('a outlives 'long)
```

A binder position is stable under renaming. Two lifetimes printed with
the same spelling in different scopes may be unrelated. The type of a
stored residual must identify the binder it refers to, how the
surrounding region is captured and which argument or projection will
supply evidence. A printed condition is useful in a diagnostic. Parsing
the diagnostic cannot recover this information reliably.

## Follow one restricted value

| Operation | Static obligation in the proposed design |
|---|---|
| Form `f` | Map every source requirement. Prove both refinement implications for the restricted interface. |
| Copy `g = f` | Preserve the contract and its captured regions. |
| Choose `if c { f } else { k }` | Preserve guarded alternatives or prove both providers satisfy a common contract. |
| Pass `g` to `apply` | Show the actual pointer meets the interface the consumer uses, including any restriction. |
| Invoke `g` | Instantiate the binder and discharge the actual requirement in the incoming state. |
| Invoke `g` again | Recompute the instantiation and check the new incoming state. |
| Discard a result | Still check admission and account for every effect of the invocation. |
| Store or export `g` | Carry a checkable contract or prove any restriction redundant for the destination. |

If an exposed interface promises arbitrary calls with no residual,
a restricted pointer can cross that boundary only when the recipient's
premises already suffice. A private table keyed by a local expression
cannot by itself enforce that rule across a crate boundary.

## An obligation does not reveal the return path

Replace `lifetime_translator` by a provider with the same nested-reference
shape that returns a static.

```rust
fn constant_translator<'out, 'inp>(
    _proof: &'out &'inp (),
    _val: &'inp u32,
) -> &'out u32 {
    &7
}
```

The signature still contains the implied bound. The result need never
point at the second argument. A rule that converts an outlives edge into
a definite return path will give the wrong explanation for this provider.
The fork's `static_target` control refuses the unsupported origin.

There is a second independent failure mode. A provider really can
return the indicated argument and still change the watched state
through another path. Remember [`observe`](../04-function-pointer-contracts/effects.md).
A checked origin therefore cannot manufacture the effect either.

## Where the implementation stops

The fork retains typed signature information. Its mapped coercion
record also contains diagnostic conditions and argument indices.
`mapped_conditions` in `rust_verify/src/loan_signature.rs` currently
needs a local target. The native paths restrict certain escapes rather
than exporting a general typed restriction. These are meaningful
limits on what the present tests can demonstrate.

The next design step is to give the condition a meaning strong enough
for the provider and usable by the caller. Even a successfully typed
residual can be discharged by the wrong proof rule.
