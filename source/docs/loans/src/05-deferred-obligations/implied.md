# An obligation hidden in a type

Try to implement a function that takes a shared reference for one
lifetime and returns it for another. The input must last at least as
long as the promised output.

```rust
fn shorten<'input, 'output, T>(x: &'input T) -> &'output T
where
    'input: 'output,
{
    x
}
```

Read `'input: 'output` as “input outlives output.” It is a relation
between two lifetime parameters. It establishes no equality between
addresses and says nothing about which input a function returns.

## Evidence inside a nested reference

Here is the provider used throughout this part.

```rust
{{#include ../../examples/translator.rs:2:7}}
```

There is no written outlives clause. Why is the body justified?

Read the first parameter from the outside in. For the duration of
`'out` a caller can access an inner reference of type `&'inp ()`.
That inner reference type must remain valid throughout `'out`.
The [implied-bound rules](https://doc.rust-lang.org/reference/trait-bounds.html#implied-bounds)
therefore supply `'inp: 'out`. The body can return `val` at the
requested lifetime. Ignoring the run-time argument discards none of
the type-level evidence.

A function with lifetime and type parameters can rely on well-formedness
of its inputs. Each caller owes a well-formed instantiation. At a
**direct call**, this transfer of responsibility is easy to see.

```text
caller instantiates the signature     provider checks its body
    prove the input types valid   ──►     assume their implied bounds
    use the result                ◄──     prove the promised result
```

What if the caller receives a function pointer after a conversion?

## Who chooses the lifetime?

`for<'a> fn(&'a u32) -> &'a u32` lets a caller choose an admissible
`'a` at each invocation. This is a higher-ranked function pointer.
Below, the surrounding function fixes `'long` once. The caller still
chooses `'a` at each call.

```text
for<'a> fn(&'static &'static (), &'a T) -> &'long T
```

The nested input now requires only `'static: 'static`. What connects
`'a` to `'long`? Set `'long` to `'static` and pass a local as the
second argument. The pointer promises a reference that survives the
entire program. How could the provider keep that promise?
