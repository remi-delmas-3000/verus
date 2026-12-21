# What can a callable say about itself?

A function can take an argument f and promise its caller that the
result satisfies f's own postcondition. It need not know f's source.
This form of reflection is already available for ordinary callable
contracts in the fork.

## Calling a contract by name

In a Verus specification, `f.requires((x,))` abbreviates
`call_requires(f, (x,))`. The companion `f.ensures((x,), r)` is the
predicate `call_ensures(f, (x,), r)`. The argument list is a tuple.
Use `()` for no arguments, `(x,)` for one, and `(x,y)` for two.

The specification speaks about the callable's behavior. It cannot
inspect the syntax of the provider's clauses. Mentioning f in the
predicate does not invoke it or consume a closure.

```rust,ignore
{{#include ../../examples/callables.rs:4:12}}
```

The caller of `apply_once` must show the requirement for **that** f
and x. The body can call f and forward its result relation unchanged.
For `inc` on 5, the requirement follows from `5 < 1000`. The result
relation implies the answer is 6.

The [guide on function signatures](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/docs/guide/src/reference-signature-fnonce.md)
gives the useful directions of implication.

```text
provider's written precondition   ⇒  f.requires(args)
f.ensures(args, r)                ⇒  provider's written postcondition
```

Treating these as logical equivalences can strengthen a proof without
evidence. An allowed output also need not be produced by an actual run.

## Require every allowed answer to work

```rust,ignore
{{#include ../../examples/callables.rs:14:24}}
```

`run_at_five` asks for two things. The call must be permitted, and
every answer allowed on 5 must equal 6. Asking only for
`f.ensures((5u64,), 6u64)` would leave open the possibility that 7 is
allowed too. This is exactly the universal continuation obligation in
[the call rule](../03-mathematical-foundations/calls.md).

A getter can make a promise about the pointer it returns, for example
`ensures forall|y: &u32| #[trigger] r.requires((y,)),`. The trigger
suggests when the SMT solver should instantiate the quantifier.
Universal ordinary callability alone gives no specific guarantee about
which allocation a returned reference will designate.

## Three receiver disciplines

The extension trait `FnWithRequiresEnsures` in `vstd/pervasive.rs` has
a blanket implementation over `FnOnce`. The other two call traits also
meet that bound. These [Rust traits](https://doc.rust-lang.org/reference/types/closure.html#call-traits-and-coercions)
specify how the callable can be invoked.

| Trait | Receiver | Consequence for a future loan contract |
|---|---|---|
| `FnOnce` | `self` | Account for consumed captures and anything transferred to the result. |
| `FnMut` | `&mut self` | Relate incoming and outgoing environments before the next invocation. |
| `Fn` | `&self` | Shared access to the callable alone does not imply purity. |

**Replayed.** These clients and the preceding definitions are compiled
as one example in ordinary Verus mode.

```rust,ignore
{{#include ../../examples/callables.rs:26:38}}
```

The closure passed to `via_mut` leaves its environment unchanged. The
fork restricts mutation of captured state. A bound saying `FnMut` does
not establish general support for stateful closure proofs. A mutable
explicit argument is a different path. Extending these predicates to
carry loan effects, retained dependencies and residual lifetime
requirements uniformly is a design goal.
