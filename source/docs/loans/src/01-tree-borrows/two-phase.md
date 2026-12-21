# Two-phase borrowing

Why does this work?

```rust
{{#include ../../examples/two_phase.rs}}
```

The receiver of `push` needs a mutable borrow. The argument needs a
shared one. The [evaluation order for operands](https://doc.rust-lang.org/reference/expressions.html#evaluation-order-of-operands)
puts the receiver first.

A plausible translation fails to compile.

```rust,compile_fail,E0502
{{#include ../../examples/explicit.rs}}
```

Rustc points at `v.len()`. We asked explicitly for a mutable reference,
then used the owner to obtain a shared reference while the mutable one
was still needed for the call.

## Rustc's two phases

The compiler can assign a special kind to certain **implicit** mutable
borrows. In pseudocode, the receiver follows this schedule.

```text
reserve a mutable receiver for v
    evaluate v.len() through a shared borrow
    finish using that shared borrow
activate the receiver at the call to Vec::push
    execute the method
```

The reservation behaves like a shared borrow for conflict checking until
activation. At activation the compiler checks that the mutable use is
compatible with the other live borrows. It also imposes restrictions at
reservation. A reservation gives no general license to write through
another path while evaluating arguments.

The [rustc guide to two-phase borrows](https://rustc-dev-guide.rust-lang.org/borrow-check/two-phase-borrows.html)
lists mutable method receivers, certain implicit mutable reborrows in
function arguments and implicit borrows in overloaded compound assignment.
Writing `&mut` explicitly in the source does not request this rule.

## Tree Borrows asks a different question

The previous chapter's permission machine takes an execution and checks
its accesses. For ordinary mutable references it starts a reservation
at each relevant byte. **An own write activates that byte.** A method
can be entered and return without ever writing that byte.

| | Rustc's two-phase analysis | Tree Borrows in this tutorial |
|---|---|---|
| What is being classified? | A compiler-generated borrow | A tag at a byte |
| When does activation occur? | At its designated use, commonly a call | At an own write |
| What is the output? | A static check of a program | A permission judgment for an execution |

This explains a practical trap in a verifier. If we activate every
mutable loan as soon as we see `&mut`, we reject useful executions. If
we keep it Reserved forever, we overlook transitions out of Active.

## A method whose argument freezes its parent

The fork uses a scalar version of the receiver puzzle.

```rust,ignore
trait Ops {
    fn bump(&mut self, v: u32);
    fn get(&self) -> u32;
}
impl Ops for u32 {
    fn bump(&mut self, v: u32) { *self = self.wrapping_add(v); }
    fn get(&self) -> u32 { *self }
}
```

Consider `m.bump(x.get())` where `m` is a mutable path to `x`. To study
dynamic behavior separately, the Miri mirror obtains `m` via a raw pointer.
The ordinary direct borrow version conflicts statically. Trace the
unprotected parent M of the receiver reborrow.

| At the byte of M | No earlier write | Earlier `*m = 2` |
|---|---|---|
| Before evaluating the argument | Reserved | Active |
| `x.get()` reads through a different path | Reserved | Frozen |
| `bump` writes through a descendant of M | Active | Forbidden |

The receiver's own new tag can be Reserved in both cases. Its parent can
veto the write. A checker that looks only at the most recent tag misses
this distinction.

**Replayed.** On the [composed mirror](../appendix/reproduce.md#miri),
`ok_two_phase` and `ok_reserved_receiver` returned 2. Miri reported UB
inside `bump` in `ub_active_receiver`. Verus in mode B reports the
corresponding unproved entry requirement at the call. The provider's
summary puts the obligation there.

## What about interior mutability?

[`UnsafeCell`](https://doc.rust-lang.org/std/cell/struct.UnsafeCell.html)
allows mutation of its contents through a shared path under suitable
rules. It supplies no general exemption from mutable-reference uniqueness
or data-race rules. A record can contain cell bytes and ordinary bytes.

The experimental fork uses `Cel` for shared access to such a byte and
`ResIM` for an unprotected mutable reservation there. Its `for_ws` leaves
these states unchanged on a foreign access. An own write activates
`ResIM` and leaves `Cel` unchanged. A protected mutable argument uses
the ordinary reservation rule. The Lean protector proof later in the
book restricts itself to ordinary bytes. Adding cells requires proving
the additional transitions and creation rules.
