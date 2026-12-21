# From Rust to a proof obligation

The monitor lives in verification code. For a read `let y = *r`, let
P be the shadow pointer paired with the actual value of `r`, and M the
incoming monitor. Conceptually the compiler emits the following steps.

```text
evaluate r once and recover its shadow P
assert in_bounds(P)
assert hits(M,P) implies
       (if P.under then own_ok(read,M) else foreign_ok(read,M))
perform the source read
M = after_access(M,P,read)
```

The real predicates are `access_ok` and `after_access` in
`source/vstd/loans.rs`. The first combines both checks. The second
updates the watched permission, the flag saying W has accessed the
byte, and the history of T when applicable. A write uses the same
structure with different guard and transition rules. Evaluating a
pointer expression can itself involve earlier accesses.

## Test the extent separately

Suppose P designates `[3,7)` in an allocation with extent `[0,4)`.
A watch at zero misses that access, but the first assertion still
fails. Omitting it would leave an even worse hole for an empty region
with no byte at all. Non-nullness, alignment and arithmetic overflow
also need the correct obligations wherever the language requires them.

## Which bytes did the operation touch?

Consider a field holding a reference.

```rust,ignore
struct Entry<'a> { link: &'a u32 }
fn load(e: &Entry<'_>) -> u32 { *e.link }
```

One operation reads the **slot** for `link` in the struct. Another
reads a **referent** through the stored pointer. The first needs the
struct's path and field layout. The second needs the stored path and
its own allocation. Deriving the second pointer's ancestry from the
address of the slot would be wrong.

For a reborrow, use the actual width and projected place. A slice
element needs the slice's length and element layout. A loop creating
new references needs fresh identities on every relevant iteration,
even after a previous reference becomes unusable. A call may add
argument retags, protected accesses, return-place retags and end
accesses. A pointer conversion alone cannot substitute for any of them.

## Put the monitor in the loop invariant

For a stable shared reference, the intended invariant says that the
tag we still hold permits the next read at every watch. Here is a
complete Verus example that we exercised on this fork.

```rust,ignore
{{#include ../../examples/read_loop.rs}}
```

`span` is geometric. `readable` is a permission observation at this
program point. Prove the invariant on entry, then through an arbitrary
iteration that starts with it. On exit it must justify the last read.
The same watch goes around the loop. A failed backedge proof may
reflect an invariant that forgot information needed for induction.

**Replayed.** Mode B reports `shared_scalar_return_instrumented` for
`forward` and `local_frame_instrumented` for `read`. In this example the
loop carries a stable tag. A cursor that moves to another subrange
will need a stronger argument. The [author interface](../06-verus/surface.md)
distinguishes the supported clauses from proposed ones.

## What theorem do we need?

For each real path, the compiler must preserve the order and meaning
of events. For each such event sequence, an invalid execution must be
detectable at some fixed watch. For an opaque callee we must be able
to replace its body by the effects its contract allows. These are
three obligations. The next part formalizes the latter two relative
to a supplied model of events and calls.
