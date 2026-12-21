# How rustc #25860 loses the bound

Put the provider from [the previous chapter](implied.md) next to this
conversion. The enclosing function takes a short borrow and promises a
result for an independently chosen lifetime.

```rust,ignore
{{#include ../../examples/translator.rs:9:13}}
```

**Replayed.** `rustc 1.100.1` type-checked this library on our baseline.
The probe emits metadata only. We never need to execute a call that
would produce a dangling reference to see the typing problem. This is
the higher-ranked variant of
[rust-lang/rust#25860](https://github.com/rust-lang/rust/issues/25860).
Use the exact toolchain and shape when comparing results.

## Calculate the missing premise

In the source signature use inference variables `?inp` and `?out`.
For an arbitrary call lifetime `'a`, compare the source with the
pointer's promised interface. [Function inputs are contravariant and
results are covariant](https://doc.rust-lang.org/reference/subtyping.html#variance).
Inputs offered by the destination caller must be accepted by the source.
The source result must meet the destination's demand. For the shared
references in this example the lifetime comparisons give

| Position | Source | Destination | Required comparisons |
|---|---|---|---|
| First input | `&'?out &'?inp ()` | `&'static &'static ()` | `'static: ?out` and `'static: ?inp` |
| Second input | `&'?inp T` | `&'a T` | `'a: ?inp` |
| Output | `&'?out T` | `&'long T` | `?out: 'long` |

The metavariables in this table are schematic. Taking `?inp = 'a`
and `?out = 'long` meets the positional comparisons. But the provider
also relied on the well-formedness of its nested input. Include that
edge and the whole chain becomes visible.

```text
'a  ──outlives──►  ?inp  ──outlives──►  ?out  ──outlives──►  'long
                         missing premise
```

By transitivity we need `'a: 'long`. The constant `&&()` and its
static lifetimes do not supply this fact about the second argument.
Take `T = u32` to isolate the issue from other type bounds.

In the language of [refinement](../04-function-pointer-contracts/refinement.md),
the destination precondition fails to imply the source precondition.
The body of `lifetime_translator` can be perfectly well justified in
isolation.

## How a false value proof becomes possible

Add a value guarantee `*r == *val` to the provider. A caller that can
use the guarantee at an unjustified instantiation might reason as
follows.

```rust,ignore
{{#include ../../../../rust_verify_test/tests/loans/fixtures/dropped_bounds/expand_fnptr.rs:17:31}}
```

The box owns the storage for 7. It is dropped when `dangling` returns.
The proposed result type still promises a static reference. Reading
through a freed allocation violates safety. An allocator reusing the
address cannot repair its provenance.

The [earlier experiment](../appendix/sources.md#the-design-record)
reported a proof of 7 and an execution observing 99. Once there is UB,
no particular value is guaranteed. The counterargument needs only the
lost lifetime requirement and the invalid read. It does not depend on
allocator reuse.

**Current fork.** The regression `dropped_bounds/expand_fnptr.rs`
is rejected by both checker configurations. A rejects the lifetime at
the call inside `expand`. B diagnoses use of the returned local at
`*r` through a dedicated dependency check. This is not a demonstration
of the general modular reduction for that program. We will separate
those proof paths in [the case study](case-study.md).
