# One contract for the whole outcome

Consider two providers with the same Rust function-pointer type.

```rust
fn first(x: &u32) -> &u32 { x }
static SEVEN: u32 = 7;
fn second_static(_: &u32) -> &u32 { &SEVEN }

let x = 7;
assert_eq!(*first(&x), *second_static(&x));
```

Both results can contain 7. The first path derives from the argument.
The second points into a static. Even proving that the address of a
result matches an input address would leave a question about ancestry.

Three facts travel separately through our design.

* **Duration and authority.** The provider's lifetime and resource
  requirements must hold at the call. A retained dependency may also
  constrain later uses.
* **Result origin.** A result can be derived from an argument, a
  projection, a stored pointer reached through an argument, an existing
  root such as a static, or a fresh allocation. A fresh child tag alone
  proves no allocation freshness.
* **Transition.** The call can affect a completely different loan from
  the one used to produce its result.

## Same origin, different effect

```rust,ignore
{{#include ../../examples/observe.rs:4:10}}
```

Assume x and y are in distinct allocations. Choose the first byte of y
and an unprotected Reserved ancestor W of the pointer passed as y. The
callee's mutable argument descends from W. The entry read and ordinary
read are own reads for W. The optional write is an own write too.

| `write_back` | Result origin | Contents of y at exit | W |
|---|---|---|---|
| false | x | Unchanged | Reserved |
| true | x | Unchanged | Active |

The same result and the same final values fit both executions. To see
the difference later, let another path read y, then try writing through
W again. An intervening foreign read freezes the Active case. The
Reserved case can still write, subject to all other guards.

**Replayed.** We checked this local consequence against the fork's
actual scalar summary.

```rust,ignore
{{#include ../../examples/watch_y.rs:5:15}}
```

This is a lemma about `mut_scalar_exit` under stated premises. Proving
that the entire body of `observe` implements an effect containing this
step is additional work. Mode B currently reports
`returned_reference_needs_lowering` for `observe`.

## What the caller can assume

**Proposed.** The author usually sees a conventional contract. Its
meaning includes a relation over a fixed watch i. For an invocation,
bundle together all visible parts of an outcome.

```text
input  = (arguments, resources, environment, input tags, M)
output = (result, resources', environment', stores', result tags,
          retained dependencies, M')

Preᵢ(input)
Postᵢ(input, output)
```

Include old and final values wherever the ordinary proof needs them.
The caller supplies M. The provider proves safety at entry and
`Postᵢ` on every normal exit. The caller proves its continuation for
each admitted output. A unit result or a discarded result still carries
the resource and monitor effects. Public contracts should hide internal
loan names and private control flow, while retaining the facts clients
need.

For a restricted collection of two providers the answer can be a
disjunction over **whole outcomes**.

```text
Post(i, input, output) =
    Post_first(i, input, output)
    OR Post_static(i, input, output)
```

Projecting out the result tag and monitor independently can invent an
impossible pair. Keeping just the pair that helps the proof can erase
a real failure. If the caller knows which branch selected the function,
it may need a correlation with that selector too.

This answers the framing question in its most useful form. For the
byte and loan selected by the caller, the callee describes **all
possible effects of this invocation**. It never gets to change the
watch to one that makes its postcondition easier.
