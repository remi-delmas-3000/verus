# Function-pointer contracts and demonic loan monitoring in Verus

Start with a single read, `*r`. Verus may know that the value behind `r` was 7
when a function returned it. **What justifies reading through that reference
now?** To answer, we need to know where the reference came from, what has
happened to the memory since then, and what the function was entitled to
promise in the first place.

This is a guide to the experimental `loan-checker-fnptr-wip` implementation at
`626abfcc`. Examples use Rust or Verus syntax. Diagrams and pseudocode omit
compiler temporaries unless they matter to the argument. The borrow trees
describe a proposed execution model. A separate question throughout is which
parts of that model the compiler actually checks.

**Demonic loan monitoring (DLM)** asks what an operation can do to one
arbitrarily selected observation. **Function-pointer contracts (FPC)**
let a caller ask the same question about code it cannot see. The provider
answers for every legal watch. The caller must handle every allowed
answer. A trusted external implementation is responsible for honoring
its interface. Checked code must justify everything it uses beyond that
interface.

## Reading path

The [book](src/SUMMARY.md) begins with Tree Borrows and builds up to
the compiler issue in part V. It includes worked traces, the modular
call proof and [instructions for the HTML and PDF editions](README.md).

For concrete syntax and error messages, see the [tested examples and
proposed author interface](CONTRACTS-AND-DIAGNOSTICS.md). For the general
reduction and its proof, see [pointwise framing](POINTWISE-FRAMING.md).

1. [How a function pointer loses a lifetime requirement](#1-how-a-function-pointer-loses-a-lifetime-requirement)
2. [Why a functional proof can go wrong](#2-why-a-functional-proof-can-go-wrong)
3. [Tree Borrows, from addresses to permissions](#3-tree-borrows-from-addresses-to-permissions)
4. [Retags, from caller to callee and back](#4-retags-from-caller-to-callee-and-back)
5. [Protectors and the meaning of return](#5-protectors-and-the-meaning-of-return)
6. [Demonic loan monitoring](#6-demonic-loan-monitoring)
7. [From a Rust operation to a proof obligation](#7-from-a-rust-operation-to-a-proof-obligation)
8. [When the lender is a tracked resource](#8-when-the-lender-is-a-tracked-resource)
9. [What a function must prove about its effects](#9-what-a-function-must-prove-about-its-effects)
10. [Callbacks and contract refinement](#10-callbacks-and-contract-refinement)
11. [Recovering the missing lifetime condition](#11-recovering-the-missing-lifetime-condition)
12. [What the fork checks today](#12-what-the-fork-checks-today)

## 1. How a function pointer loses a lifetime requirement

### A nested reference carries evidence

In Rust, `'long: 'short` means that `'long` outlives `'short`. A shared
reference valid for the longer duration can be used for the shorter one.

```rust
fn shorten<'long, 'short, T>(x: &'long T) -> &'short T
where
    'long: 'short,
{
    x
}
```

Remove the bound and the body no longer has a reason to promise that the
input remains valid for the requested output lifetime. Sometimes Rust infers
such a reason from another parameter.

```rust
fn lifetime_translator<'out, 'inp, T>(
    _proof: &'out &'inp (),
    val: &'inp T,
) -> &'out T {
    val
}
```

Read the first parameter from the outside in. For as long as the outer
reference is usable, we can retrieve the inner reference. Its type therefore
has to remain valid throughout `'out`. This gives the body the **implied
bound** `'inp: 'out`. The compiler uses that fact to justify returning
`val`, even though the program never reads `_proof`.

A direct caller owes the other half of this argument. It has to supply
arguments at a well-formed instantiation of the signature. This makes the
bound an assumption for the body and an obligation at the call.

See the Rust Reference on [implied bounds](https://doc.rust-lang.org/reference/trait-bounds.html#implied-bounds).

### A coercion changes the interface

A named function such as `inc` has its own function item type. In
`let f: fn(u32) -> u32 = inc;`, Rust converts the item to a function pointer.
The pointer type can represent many implementations. Later callers use the
interface they see on the pointer.

The binder in `for<'a> fn(&'a u32) -> &'a u32` lets the caller choose a
lifetime at each call. One pointer must support every admissible choice.
That is what *higher-ranked* means here.

Now follow the conversion in the branch's
[expand_fnptr.rs](../../rust_verify_test/tests/loans/fixtures/dropped_bounds/expand_fnptr.rs),
with the Verus clauses removed for clarity.

```rust
fn expand<'short, 'long, T>(x: &'short T) -> &'long T {
    let f: for<'a> fn(&'static &'static (), &'a T) -> &'long T
        = lifetime_translator;
    f(&&(), x)
}
```

The enclosing function has a particular `'long`. The pointer caller is free
to choose `'a`. What happens when `'a` is shorter than `'long`?

| | Original item instantiated at this call | Pointer visible to the caller |
|---|---|---|
| First argument | `&'long &'a ()` | `&'static &'static ()` |
| Second argument | `&'a T` | `&'a T` |
| Result | `&'long T` | `&'long T` |
| Bound from the first argument | `'a: 'long` | `'static: 'static` |

The implementation still relies on the left-hand bound. The caller only
sees the right-hand one. Supplying the constant `&&()` says nothing about
how long the second argument lives.

### Why the ordinary variance checks can miss it

Function inputs are contravariant. Every argument that a pointer caller
can supply must be acceptable to the implementation. Results are covariant.
Every result the implementation returns must be usable as advertised.

Take the source lifetimes to be inference variables `?out` and `?inp`.
For shared references, a longer lifetime can be shortened. Comparing the
positions gives these constraints.

| Position | Constraint |
|---|---|
| Nested input | `'static: ?out` and `'static: ?inp` |
| Value input | `'a: ?inp` |
| Output | `?out: 'long` |

The substitution `?out = 'long`, `?inp = 'a` satisfies every row. It
still has to make the source signature well formed. That extra check gives
`?inp: ?out`, precisely the missing `'a: 'long`.

This is the higher-ranked form of
[rust-lang/rust#25860](https://github.com/rust-lang/rust/issues/25860).
The issue distinguishes this case from the fix for non-higher-ranked
pointers. For the subtyping rules see the
[Rust Reference on variance](https://doc.rust-lang.org/reference/subtyping.html#variance).
For the original experiment see [the coercion note](FNPTR-COERCION-25860.md).

## 2. Why a functional proof can go wrong

Here is what an unchecked lifetime extension would let a caller claim.

```rust
fn dangling() -> (r: &'static u32)
    ensures *r == 7,
{
    let b = Box::new(7u32);
    expand(&*b)
}

fn example_a() -> (v: u32)
    ensures v == 7,
{
    let r = dangling();
    let _other = Box::new(99u32);
    *r
}
```

1. The box owns an allocation containing 7.
2. The function borrows its contents. The contract of `expand` says the
   returned reference observes the same value.
3. The box is dropped on return from `dangling`. Its allocation is freed.
4. The caller still has a reference whose type advertises `'static`.
5. Reading through it uses freed memory. Reusing the address for a new
   allocation cannot restore the authority of the old reference.

The [historical experiment](FNPTR-COERCION-25860.md#summary) recorded an
earlier function-pointer branch proving 7 and an executable returning 99.
Once the execution has undefined behavior (UB), no particular value is
guaranteed. The present fork has regression tests rejecting this program.

Why did the logical reasoning look so convincing? For ordinary value proofs,
Verus can reason about a shared reference to a frozen scalar through its
value. For a mutable borrow it can reason about a current value and the
value at the end of the borrow. This saves the solver from reconstructing
the heap for each proof. It relies on memory staying live and on the
borrowing discipline making those observations valid.

Two failures are worth separating.

- **Lifetime of storage.** The allocation disappeared. This is the box example.
- **Authority to access storage.** The allocation can still exist at the same
  address while an intervening operation invalidates a particular reference.
  This is the example we will follow through the monitor.

Even a complete aliasing check would leave a further proof obligation.
Verus must justify when it can use a mutable reference's eventual value.
A reserved mutable borrow can coexist with an intervening owner read under
Tree Borrows. The owner might still see the old value. The design history
calls this [example C](TREE-BORROWS-IN-VERUS.md#6-rustcs-borrow-checker-hole).
Keep the operational safety claim separate from the value-model claim.

## 3. Tree Borrows, from addresses to permissions

The borrow checker reasons statically about a program. [Tree Borrows](https://perso.crans.org/vanille/treebor/)
is a proposed aliasing model that defines constraints on executions.
Miri can interpret a particular execution under that model. A successful
Miri run gives evidence about the path and configuration exercised. Our
verification goal ranges over all feasible paths of a supported program.

### One allocation, several ways to reach it

```rust
let mut x = 42;
let a = &mut x;
let b = &mut *a;
let c = &*b;
```

Draw the derivation of the references, suppressing intermediate events.

```text
allocation of x
└── A    mutable borrow through the owner
    └── B    mutable reborrow through A
        └── C    shared reborrow through B
```

A **tag** names a node in this tree. A **loan** is the borrowing authority
represented by that node. The reference value carries provenance that
identifies the path through which an access is made. The letter `B` names a
dynamic node, while `b` is a program variable. Repeating the same source
expression in a loop can create a fresh node every iteration.

A pointer needs more information than its numerical address. Consider
a second branch of the tree.

```text
         owner
         /   \
        W     Z
       / \
      A   B
```

Relative to W, an access through W, A or B is an **own** access. It uses
authority derived from W. An access through the owner or Z is **foreign**
to W. The owner is an ancestor of W, yet its access is foreign to W. The
direction matters. A write through A is own for W and foreign for B.

### The state belongs to a loan at a byte

For an ordinary scalar without interior mutability, start with these four
states. The table describes the effect **on a single unprotected loan** at
a byte touched by the operation. Another loan may independently forbid the
operation.

| Before | Own read | Own write | Foreign read | Foreign write |
|---|---|---|---|---|
| Reserved | Reserved | Active | Reserved | Disabled |
| Active | Active | Active | Frozen | Disabled |
| Frozen | Frozen | UB | Frozen | Disabled |
| Disabled | UB | UB | Disabled | Disabled |

A shared borrow of a plain `u32` starts Frozen. In the fork's model an
ordinary mutable borrow starts Reserved. Its first own write activates it.
This distinction lets us reason about a read during argument evaluation,
as in `v.push(v.len())`. Rust's static two-phase borrowing rules and these
dynamic transitions answer different questions.

For a concrete stale read, imagine that a shared reference `r` to `x` is
still reachable when the owner overwrites `x`. The foreign write can
disable the unprotected shared loan. Reading through `r` afterwards is
forbidden. If `r` is never used again, disabling it alone need not be UB.

Now suppose the object is a pair with this layout.

```text
offset          0              4              8
                ├──────────────┼──────────────┤
Pair            │     left     │    right     │
r = &p.left     └──────────────┘              │
p.right = 3                    └──────────────┘
```

A write to the right field misses every byte of the left field. A write
of the entire record touches both. That is why we need allocation identity
and a half-open byte range. Interior mutability adds another distinction.
A byte inside `UnsafeCell` can have different permissions from a neighboring
byte. The fork has special states `Cel` and `ResIM` for those cases.

## 4. Retags, from caller to callee and back

### What changes when a reference is retagged?

Imagine passing a reference to a function that returns exactly its input.

```rust
fn first<'a>(x: &'a u32) -> &'a u32 { x }

let value = 7u32;
let p = &value;
let r = first(p);
let n = *r;
```

All the references in this example can designate the same four bytes
and observe 7. Yet the callee needs an identity for the authority it
receives, and the caller needs one for the reference it gets back.

A **retag** gives a reference a fresh identity derived from its parent.
It preserves the referent's address in this example. It neither copies
the four bytes nor allocates a new `u32`. The new identity lets the model
distinguish actions through the callee's argument from actions through
aliases already held by the caller.

For ordinary frozen data, the fork's borrow event has three parts.

1. Check that the fresh name is available and the span is in bounds.
2. Check and apply a read through the parent over the borrowed range.
   This can affect other loans. A disabled parent cannot be used to
   manufacture a fresh valid reference.
3. Create the child with its initial permission and record whether this
   event protects it. The child inherits the relevant ancestry.

The creation read is a semantic access. There need be no machine load.
For `Cel` bytes the monitor treats creation differently. See
[`borrow_ok` and `borrowed`](../../vstd/loans.rs#L228-L252).

### A complete round trip

The diagram follows the fork's shared scalar return summary. P is the
incoming tag supplied at the call. Argument evaluation can create
additional tags before P. We show the ones needed to understand the
contract.

```text
owner of value
└── P   caller's incoming reference
    └── A   callee's argument, protected for this invocation
        └── R   reference materialized in the return place
            └── D   delivery to the caller's destination r
```

| When | Event | What the next step can rely on |
|---|---|---|
| Before entry | The caller supplies P. | A read through P must be allowed. |
| Entry | Retag P to A and protect A. | A is a fresh frozen child. The protection belongs to this call. |
| Body | Evaluate `x`. | The value is reached through A. |
| Return place | Create R through A while A is still protected. | R carries the ancestry of A and P. |
| Exit | Perform the required protector-end access, then remove A's protection. | A may still be an ancestor of a usable reference. |
| Delivery | The caller retags the returned reference as D. | D still depends on the original derivation. |
| Later read | Check `*r` with D and the current state. | Intervening events count, even after a successful call. |

A **return place** is where the callee materializes its result. The
callee's summary ends before the caller's delivery retag. Compare
[`shared_return_tag` and `shared_return_exit`](../../vstd/loans.rs#L371-L387).
They compute two views of the same events. Evaluating the two spec
functions does not execute the call twice.

**Removing a protector is different from disabling a loan.** If return
automatically disabled A, even the ordinary `first` example would lose the
ability to use its result. What ends at return is the special restriction
on interference during this call.

### Where do retags come from?

Explicit borrows, implicit reborrows, function entry and transfers of
reference values can all matter. Counting ampersands in the source misses
events. Conversely, inventing a child for every move of every pointer can
create spurious events. For instance, a raw pointer derived from a
reference can carry the existing tag. A reference subsequently formed
through that raw pointer needs its own borrowing check.

For a field storing a reference, distinguish **reading the pointer slot**
from **borrowing its referent**. The slot can be in a record on the stack
and its contents can point to a heap object with a different tree. The
child for the referent derives from the stored pointer's tag. The tag used
to access the record justifies reading the slot.

Exact placement depends on the operation and compiler version. The fork
instruments typed VIR. It has to justify correspondence with the relevant
execution events, including compiler-generated adjustments. See the
[instrumentation design](INSTRUMENTATION-DESIGN.md#4-pointers-stored-in-memory).

## 5. Protectors and the meaning of return

### Why bother protecting an argument?

Imagine a function that reads a shared argument, invokes a callback and
never reads the argument again.

```rust
fn observe_then_call(x: &u32, callback: fn()) -> u32 {
    let saved = *x;
    callback();
    saved
}
```

Suppose the callback has an independent way to overwrite the same bytes.
For this thought experiment we are describing an execution. Safe Rust does
not ordinarily give the callback that authority.

With an ordinary unprotected shared loan, the foreign write could disable
the loan. No later read would catch the conflict. Yet an optimizer can
rely on restrictions on aliasing **throughout the call**, including the
part after the last explicit use of `x`. Moving the load across the callback
could otherwise change the answer.

Tree Borrows attaches a **protector** to the argument tag on entry. During
the invocation, an access that would disable that protected loan at a byte
it has accessed is itself forbidden. In our example, the entry retag already
accesses the frozen scalar. The callback's conflicting write is the error.
No subsequent dereference is needed.

A protector is a dynamic rule on a particular tag. It has no runtime
locking protocol, and the programmer does not acquire or release it by
hand. A nested call can create its own protected child while the outer
protector remains in force. The outer protector lasts until the outer
call exits.

See [Introducing Protectors](https://perso.crans.org/vanille/treebor/protectors.html)
for the relationship to compiler aliasing assumptions.

### The access history matters

At one ordinary byte, compare these transitions with the unprotected
table in section 3. Assume the protected loan has accessed the byte.

| Starting permission | Event | Unprotected | Protected |
|---|---|---|---|
| Frozen | Foreign write | Disabled | UB at the write |
| Reserved | Foreign read | Reserved | Conflicted reservation (`ResC`) |
| Reserved | Foreign write | Disabled | UB at the write |
| Active | Foreign read | Frozen | UB at the read |
| Active | Foreign write | Disabled | UB at the write |

A **conflicted reservation** captures a conditional problem. The mutable
argument has yet to write. A foreign read occurred while it was protected.
The two reads can coexist, but activating that mutable loan with a write
during the same call would violate the aliasing restriction. In the fork,
`own_ok` permits a write through `ResC` only after protection ends.

Why track which bytes have been accessed? A tag can have a potential
permission at a byte outside the region it has touched. Treating every
byte in the allocation as protected would make independent arguments into
disjoint fields interfere. The monitor records this distinction in
`wacc`. For an ordinary shared `u32`, the creation read touches all four
bytes. Special rules apply to interior mutability and deallocation.

Miri also distinguishes strong protection for ordinary reference arguments
from weak protection for certain owning pointers such as `Box`. Strong
protection adds a restriction on deallocating the protected storage.
The distinction matters when ownership includes the right to free storage.
The fork's `wprot` is a boolean. Do not infer full support for all such
pointer kinds from these examples. See Miri's
[retag policy](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/mod.rs)
and [tree transitions](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/tree.rs).
These are moving references. The following traces use the fork's ordinary
reservation semantics.

### Worked example A — move one write across a return

The [protector fixture](../../rust_verify_test/tests/loans/fixtures/composed/protector_end.rs)
compares these functions.

```rust
fn keep<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 {
    let v = *s;
    m
}

fn keep_write<'a>(m: &'a mut u32, s: &u32) -> &'a mut u32 {
    let v = *s;
    *m = v;
    m
}
```

Imagine passing aliases of the same scalar, then writing through the
returned reference. Rust's borrow checker rejects both direct source calls.
The [Miri mirror](../../rust_verify_test/tests/loans/fixtures/composed/miri/composed_miri.rs)
constructs the arguments through a raw pointer so the dynamic rules can
be studied separately.

```text
                   owner of x
                  /          \
         mutable path       shared path
               │                  │
         M, protected       S, protected
```

1. **Entry for m.** The mutable argument retag M starts Reserved and
   protected. It has accessed the scalar during creation.
2. **Entry for s.** Creating S reads the same bytes through the other
   path. Relative to M, that is a foreign read. M becomes `ResC`.
   The explicit read of `*s` is also foreign to M. The conflict can
   already exist before the first statement in the body.
3. **Inside keep_write.** The write through M would activate a conflicted
   protected reservation. It also conflicts with the protected shared
   argument. The operation fails even though it stores the very value
   just read. Permission depends on the access, not the numerical change.
4. **Inside keep.** There is no such write. The function prepares a
   returned mutable descendant of M. That derivation is still subject
   to the protected argument's rules during the call.
5. **After keep returns.** The argument protectors are gone. A write
   through the returned descendant can activate the formerly conflicted
   path and disable the unprotected shared loan. The caller does not use
   that shared loan again.

The fixture records Miri allowing the post-return write and reporting UB
at `*m = v` in the other execution. The current fork does **not** yet
prove this distinction. Under mode B both callers have
`missing_call_contract`. The [current regression](../../rust_verify_test/tests/loans/composed.rs)
and the [desired behavior](../../rust_verify_test/tests/loans/known_gaps.rs)
are recorded separately.

### Return is an event in its own right

It is tempting to model exit as `protected = false`. That would lose an
effect on other branches of the tree. The model includes an **implicit
end access** for the protected argument at relevant bytes. Think of it as
making the argument's access visible to competing loans created during
the call. It is a permission transition. It does not store an extra value
into the Rust object.

For an ordinary non-cell byte, the fork records the strongest access
through the protected tag or its descendants.

| History at this byte | Effect considered at release |
|---|---|
| No access | No end access |
| Read only | Implicit read |
| At least one write | Implicit write, even if the last operation was a read |

For the shared scalar in section 4, the argument creation read already
counts. The return-place tag R descends from A. The end of A's protection
does not act like a competing foreign write against its own returned child.

The fork separates the exit into three operations.

1. `leave_ok` checks that the end access is permitted.
2. `end_access` applies its effect on the watched loan if relevant.
3. `unprotect` clears the corresponding protection flags.

For a single protector, `after_leave` composes the last two steps. For
several protected arguments in one frame, **perform all end accesses
before removing any of that frame's protectors**. Otherwise one end
access could miss a conflict because another argument was unprotected
too early. The enclosing frames keep their own protectors.

See [the exit helpers](../../vstd/loans.rs#L266-L294) and
[multi-argument operations](../../vstd/loans.rs#L707-L746).

### Worked example B — why watching one loan is insufficient at exit

The design notes describe two traces called C7 and C8. Focus on a byte
of the **second** element of an array. T is a protected argument. W is
a separate branch created during the call after T's earlier access. W
originates at the first element and is later used to reach the second.
Just before return W has the same Reserved permission at our byte in both
traces. W and T are incomparable in the tree.

```text
               array allocation
                /            \
    T, protected              W, unprotected
    changed history           same state before return
```

| Trace | Earlier access through T | At T's release | W afterwards | Later write through W |
|---|---|---|---|---|
| C7 | Wrote the byte | Foreign write to W | Disabled | Forbidden |
| C8 | Only read the byte | Foreign read to W | Reserved | Allowed |

If the entire monitor were just W's current permission, the two inputs
to the exit operation would be identical. No deterministic update of
that state alone could produce both correct answers. We need the access
history of **another** tag. This is why our monitor watches a protector T
as well as a loan W.

C7 and C8 are historical examples in the
[instrumentation note](INSTRUMENTATION-DESIGN.md#why-watch-a-loan-and-why-also-watch-a-protector).
They illustrate the effect of release on a sibling. Example A illustrates
the restriction on a protected reservation during the call. These are
different mechanisms.

## 6. Demonic loan monitoring

### Start with the full problem

A direct encoding might keep a map from every allocation, tag and byte
to a permission, plus every parent edge and protector. Each write can
affect many entries. A loop making a fresh borrow on every iteration
can grow the tree without a fixed bound. Asking an SMT solver to reason
about the whole map would also make loop invariants difficult to express.

Compare a simpler proof. To show that a loop sets every array element
to zero, pick an arbitrary in-bounds index k. After i iterations maintain
the invariant `k < i implies a[k] == 0`. At the end, k was arbitrary,
so the result holds for every index.

The word **demonic** means the proof must survive the least favorable
legal choice. There is no random sampling. A single choice that exposes
a violation is enough to defeat a universal proof.

### Pick the watch once and carry it through the trace

The monitor chooses a tuple `(w, t, la, l)`.

- `w` names the loan whose permission we follow. It may be created later.
- `t` names the protector whose end access we will follow.
- `la` identifies the allocation containing the watched location.
- `l` is the byte within that allocation.

The same choice must flow through calls, branches and loop iterations.
Changing the watched loan halfway through would lose its history.
The isolated-frame constructor [`initial_state`](../../vstd/loans.rs#L338-L342)
has a concrete witness in its proof body, but its contract leaves all
four choices free to the caller's proof.

The [monitor definitions](../../vstd/loans.rs#L38-L62) contain these fields.

| Fields | Meaning |
|---|---|
| `ws` | W is not created yet, open with a permission, or ended at this byte. |
| `wacc`, `wprot` | W has accessed this byte, and W is currently protected, respectively. |
| `ta` | T's history here, one of `Nothing`, `Read`, `Written`. |
| `tmade`, `tprot`, `tcell` | T has been created, is protected, or has cell permission here, respectively. |
| `tabove` | T is a strict ancestor of W. |

### Two ancestry bits per pointer

For the chosen watch, a shadow pointer carries two booleans, an allocation
identity, its designated span `[lo, hi)` and the allocation extent
`[alo, ahi)`. The two booleans answer whether W and T respectively lie on
the pointer's path, counting the pointer's own tag.

Creating a child named N reduces to the following ancestry update.

```text
child.under   = parent.under   || N == w
child.under_t = parent.under_t || N == t
```

The rule follows by induction. The child's path is its parent's path
extended by N. No traversal is needed. If W is created under T,
`tabove` records that fact. At T's exit, T's pointer tells us whether
W is above or equal to T. Together these tests let
[`end_reaches`](../../vstd/loans.rs#L269-L277) recognize unrelated
branches for the fork's foreign end access.

The monitor record has constant size and each pointer needs a fixed
amount of shadow data. The number of pointers, solver terms and proof
obligations can still grow with the program.

### What has to be proved about the reduction?

For a supported trace the desired correspondence is

```text
the full model rejects the trace
    if and only if
some legal choice of (w, t, la, l) makes the monitor reject it.
```

The forward direction is essential for safety. A bad execution must have
a witness. The reverse direction rules out additional alarms caused by
the reduction itself. A failed SMT proof can still reflect insufficient
invariants, an overapproximate contract or a resource limit.

A subtlety with protectors is that a particular watch accounts for the
end access of its chosen T. It can skip other protectors' end effects on
W. We do not require every watch to have the exact full-tree state after
every step. We need a witness to every rejection. C7 shows why the choice
of T matters for that witness.

The [model history](TREE-BORROWS-IN-VERUS.md#7-function-calls) reports
Lean results for a restricted event model. Its proof archive is outside
this checkout. A [separate local Lean proof](lean/Protectors.lean)
now establishes the witness argument for supplied events on ordinary
bytes, with strong protectors and a release mask for incomparable
branches. [Chapter 16](src/03-mathematical-foundations/reduction.md)
explains the invariant and its scope. Relating that rule to all of Miri's release
behavior, justifying compiler event placement and proving the value
abstraction are separate [soundness obligations](INSTRUMENTATION-DESIGN.md#what-would-establish-soundness-beyond-the-fixtures).

## 7. From a Rust operation to a proof obligation

### A stale read, one event at a time

Return to the lost bound in section 1. In
[exec_lender_written.rs](../../rust_verify_test/tests/loans/fixtures/dropped_bounds/exec_lender_written.rs)
the object is still on the stack when the read occurs.

```rust
let mut x = 5u32;
let f: for<'a> fn(&'static &'static (), &'a u32) -> &'static u32
    = lifetime_translator;
let r = f(&&(), &x);
x = 6;
*r
```

Choose W to be the shared borrow created by `&x`, and watch byte zero
of x. For this trace assume that the call really returns a descendant
of W with the shared return effect. Section 11 will revisit why the
compiler must justify that assumption.

| Operation | Relationship to W | State at the watched byte |
|---|---|---|
| Allocate x | W has yet to be created. | `NotYet` |
| Form `&x` | Create W through the owner. | `Open(Frz)` |
| Retag the callee's argument | Child of W, protected during the call. | `Open(Frz)` |
| Return and deliver r | The tag of r descends from W. The argument protector ends. | `Open(Frz)` |
| Write `x = 6` | Foreign write through the owner, with W unprotected. | `Ended` |
| Read `*r` | Own read through a descendant of W. | Permission check fails. |

Remove the write and the read succeeds. Compare
[exec_lender_live.rs](../../rust_verify_test/tests/loans/fixtures/dropped_bounds/exec_lender_live.rs).
The address, access width and function-pointer type are the same in both
cases. The monitor state **at the later read** makes the difference.

### How Verus asks the question

A simplified instrumentation sequence for a read looks like this.

```text
assert access_ok(m, tag_r, false)
y = *r
m = after_access(m, tag_r, false)
```

The compiler adds the check and the ghost transition to the verification
copy of the program. They introduce no runtime monitor. The actual
[`access_ok` predicate](../../vstd/loans.rs#L176-L180) expresses two
separate requirements.

```text
in_bounds(r)
and
hits(m, r) implies
    (if r.under then own_ok(write, m) else for_ok(write, m))
```

First check the whole span, even if the watch misses. An access to
`[3, 7)` in an allocation of extent `[0, 4)` is out of bounds even for
a watch at byte zero. Then, if the allocation matches and the watched
byte is in the span, check its permission. For two in-bounds ranges
`[0, 4)` and `[3, 8)`, a watch at byte 3 sees both. Moving the second
range to `[4, 8)` leaves no overlap witness.

### Where the compiler inserts the checks

```text
Rust / Verus source
    ↓  rustc type checking and typed frontend facts
HIR / THIR
    ↓  retain binders, implied bounds, coercions, layouts and places
VIR    Verus intermediate representation
    ↓  mode checking, resolution inference, loan instrumentation
SST    statement-oriented representation with proof assertions
    ↓  verification conditions
AIR    interface to automated reasoning
    ↓
SMT solver
```

The order of the operations matters. A source expression can evaluate
a receiver, reborrow a field, evaluate an argument with side effects,
invoke a callback and retag a result. A proof of a reordered trace need
not establish safety of the original program. In a loop the compiler
also needs fresh dynamic identities and inductive invariants, for example
that a cursor remains in bounds and its current tag is readable. A failed
invariant proof does not by itself exhibit a reachable memory error.

## 8. When the lender is a tracked resource

So far the watched location was a physical byte. Verus also reasons
about **tracked** values whose ownership is significant even though they
are erased from the executable. Think of a read guard that lends access
to a protected object.

```text
guard = acquire_read(lock)
r = borrow_through(guard)
release_read(guard)
use_reference(r)
```

The allocation can still exist. Its contents may even be unchanged. But
the reader has surrendered the permission that justified its access.
Another thread may now be able to acquire a write guard.

One way to understand the retained dependency is to imagine a generation
counter. The borrow records generation 12 of a resource. Releasing it
advances the generation. A later use requires the recorded generation to
match the current one. The point of this illustration is that the proof
must remember **which resource** justified the borrow and whether that
authority survived.

An executable reference can depend on both its physical tag and a tracked
permission. The compiler must follow the dependency through returns and
calls, including indirect ones. A move or release can matter even for a
zero-byte resource. Pure specification observations do not constitute
ownership transfers.

The code is split across [resource instrumentation](../../vir/src/loan_check.rs),
[retained dependencies](../../vir/src/loan_check/retained.rs) and
[returned dependencies](../../vir/src/loan_check/returned_dependency.rs).
Miri can check an executable mirror of a physical access. A ghost-only
resource violation needs a separate control that exercises the resource
rule. Neither result by itself establishes a concurrent protocol or
data-race theorem.

## 9. What a function must prove about its effects

### The caller chooses the watch

> Here is the byte we are watching, the loan and protector we are
> following, and their current state. What can your call do to them?

This is the question a caller asks of every callee, including an
indirect one. The choice is arbitrary in the proof and fixed across
the call. The program cannot inspect the watch to choose its behavior.
The provider proves one summary for **every legal watch**. At each
call the verifier instantiates it with the caller's watch, current
monitor and actual argument tags.

Write W for the fixed watch tuple and M for the changing state. The
implementation stores both in `Mon`. A schematic contract is

```text
Requires   Pre_f(W, M, arguments, argument_tags)
Ensures    Effect_f(W, M, arguments, argument_tags, M', result, result_tag)
```

Include any visible stores and tracked resource changes in the outcome
as well. For each admitted input, the provider must establish that each
intermediate operation is permitted and that **every possible normal
outcome** satisfies the relation. A final state cannot excuse an earlier
forbidden access. Other supported exits need their own treatment.

The caller must be able to continue from every outcome the contract
allows. A sound overapproximation can lose precision. Omitting a feasible
outcome can make the proof unsound. A deterministic state transformer
is the special case where the summary determines a unique next state.

### Framing from the caller's point of view

Suppose the caller wants to keep using a loan after updating array
element i. Take an arbitrary byte b in the same allocation. For the
store alone, if b lies outside the span of element i, the store leaves
the permission at b unchanged. If b is inside, apply the write rule
using the actual tag. In either case a single symbolic byte suffices
for the question. Quantifying over b recovers the frame for all
unaffected bytes.

That reasoning must cover the **whole call**. Passing the entire array
by reference can retag more than the one element. A protector can have
an effect on exit. A store of the original value can count as a write.
The useful frame may concern just one observation, such as permission
to read a disjoint field. Claiming that every component of the monitor
is unchanged would require a stronger proof.

For two successive calls, keep the same W. Feed the first permitted
outcome into the second call, including its precondition check.

```text
          g(W)                  h(W)
M0 ----------------> M1 ----------------> M2
```

This composes temporal effects. Reading and then freeing a location can
be legal where freeing and then reading it fails. Merely listing the
two operations' footprints would hide the order. The proof must also
preserve shared choices. If a branch updates exactly one of two cells,
the separate sets of possible final values of each cell cannot establish
that exactly one changed. Keep the selector in the value proof or use a
joint observation when that fact matters.

The [general framing note](POINTWISE-FRAMING.md) states the reduction,
its limits and the accompanying Lean results. The working
[implementation audit](FPC-DLM-AUDIT.md) and [nightshift goal](NIGHTSHIFT.md)
separate current coverage from the checks still needed.

### Same returned reference, different effect on the watch

```rust
fn observe<'a>(x: &'a u32, y: &mut u32, write_back: bool) -> &'a u32 {
    let saved = *y;
    if write_back { *y = saved; }
    x
}
```

Take x and y in distinct allocations. Watch byte zero of y and a
Reserved, unprotected mutable loan through which y is passed. The
argument retag is a descendant of that loan. The read through y is an
own read. The optional write through y is an own write, even though it
stores exactly the value just read.

| `write_back` | Returned origin | Final contents of y | Watched loan after return |
|---|---|---|---|
| false | x | Unchanged | Reserved |
| true | x | Unchanged | Active |

A precise contract relates the outgoing permission to `write_back`.
If the caller cannot determine that flag, it must allow both outcomes.
Discarding the result changes neither obligation. A watch on x instead
would follow the relevant retags of x. We never select the watch by
first inspecting the returned reference.

The following lemma verifies the **y part** of this calculation directly
against [the scalar summary](../../vstd/loans.rs#L684-L698). Here `p` is
the incoming tag for y and `arg` names the callee's fresh argument loan.

```rust
proof fn watch_y(m: Mon, p: Ptr, arg: Loan, write_back: bool)
    requires
        m.ws == W::Open(Perm::Res),
        !m.wprot,
        p.under,
        hits(m, p),
        mut_scalar_entry(m, p, arg, 4, write_back),
    ensures
        mut_scalar_exit(m, p, arg, write_back).ws
            == W::Open(if write_back { Perm::Act } else { Perm::Res }),
{}
```

Use `vstd::prelude::*` and `vstd::loans::*` inside a Verus source file
with the lemma in `verus! { ... }`. The lemma proves a property of
`mut_scalar_exit` under the stated premises. The separate obligation to
derive the entire summary from the body of `observe` remains open. At
this revision mode B reports `returned_reference_needs_lowering` for
that function.

### A normal call needs a summary

Suppose a function increments an integer.

```rust
fn increment(x: &mut u32)
    requires *old(x) < u32::MAX,
    ensures *x == *old(x) + 1,
{
    *x += 1;
}
```

The value contract explains the arithmetic. The caller also needs to
know whether the call may happen and what permissions remain afterwards.
The argument retag, read, write and protector release can affect loans
held by the caller. Inlining the body everywhere would undermine separate
verification.

For `increment` the summary describes the permitted entry, the argument
retag, the read, the write and the protector release. There is no
reference result, but the caller still needs the outgoing monitor.
Section 10 adds a result tag to the same relation for a callback that
returns a reference.

### When a tracked permission is necessary for safety

Suppose a function has a shared reference to a cell containing 7. It
knows the cell is live, knows its address, and can prove that the bytes
have not changed. May it read the contents?

For a permission-governed operation, **our safety rules require authority
over the matching tracked permission**. Using the resource without that
authority is UB under the resource rules, even on a trace where the
physical access alone would pass. A failed proof of authority leaves
safety unestablished. It does not by itself exhibit an unauthorized
execution or Rust UB after erasure.

Consider [`vstd::cell::pcell::PCell<T>`](../../vstd/cell/pcell.rs#L137-L201).
Creating a cell also creates a tracked `PointsTo<T>` token for its unique
cell ID. The protocol determines what the token authorizes. The operation
determines whether the caller must own it outright or can use a live
loan from its owner.

| Operation | Authority the caller must supply | What happens to the authority |
|---|---|---|
| `borrow` | A shared borrow of the matching token. | The returned `&T` depends on that loan. |
| `borrow_mut` | An exclusive borrow of the matching token. | The returned `&mut T` depends on that loan. The final token value reflects the mutation. |
| `into_inner` | Ownership of the cell and its matching token by value. | The call consumes both and returns the contents. |

For `into_inner`, even a live shared borrow of the right token is too
weak. For `borrow`, requiring the reader to take ownership would be too
strong. A lock can keep ownership in a guard and lend the permission to
a reader. A token for another cell containing the same 7 fails the ID
check in all three cases.

The entry condition is only half the contract. For `borrow`, the result
points into the **cell** and retains a loan of the **permission**. The
primitive's trusted annotation `#[verifier::trusted_loan_dependency(perm)]`
identifies that second dependency. A wrapper returning the reference
must preserve it. At a later dereference the caller owes both checks.

```text
read through r
    ├── physical access through r's current tag is permitted
    └── the retained loan of the matching permission is still live
```

To see why ownership at entry alone cannot suffice, compare two orders
of the same events. Assume no other physical access to the cell.

| Order | Resource verdict |
|---|---|
| Borrow through the guard, read through r, release the guard. | The guard still lends the permission at the read. |
| Borrow through the guard, release the guard, read through r. | The read uses an expired loan, even if no writer ever runs. |

The release can transfer the token without writing any cell byte. Someone
may still own that token, but the old reader has lost its authority.
Likewise, reacquiring permission can justify a fresh borrow without
reviving the old one. A function summary that records only the returned
value and physical tag cannot distinguish these traces.

The [moved-lender regression](../../rust_verify_test/tests/loans/fixtures/dropped_bounds/moved_lender_direct.rs)
isolates this distinction within one function. After `let moved = perm;`,
the same function still owns the token through `moved`. Its old reference
`a` into `perm` no longer authorizes the write. The
[test](../../rust_verify_test/tests/loans/dropped_bounds.rs#L506-L537)
expects mode A to reject the move and mode B to reject `a.borrow_mut()`.
This tests the tracked obligation. It leaves the physical proof of the
whole body open.

For a callback, include any required authority in its safety precondition
and describe consumption, transfer and retained loans in its postcondition.
An implementation that needs a token cannot be substituted at an interface
that supplies no way to obtain it. A public safe API must establish such
internal requirements from its inputs and invariants for every admitted
caller. See [the ghost resource rules, especially GR6–GR12](IMPLEMENTATION-DESIGN.md#ghost-resources-and-verified-clients-of-concurrency-primitives).

### Three facts that are easy to confuse

Consider two implementations of the same signature.

```rust
fn first<'a>(x: &'a u32) -> &'a u32 { x }

static SEVEN: u32 = 7;
fn second_static<'a>(_x: &'a u32) -> &'a u32 { &SEVEN }
```

Give them an argument containing 7. Both results read as 7. Both can
be used for the promised lifetime because a static reference can be
shortened. Only the first result is derived from the argument.

| Question | Kind of evidence |
|---|---|
| What value does the result observe? | Functional postcondition such as `*r == *x`. |
| For how long must a dependency remain valid? | A lifetime or other validity obligation at the required extent. |
| Which authority permits this access? | A proved origin, tag, span and any retained resource dependency, checked against current state. |

Overwriting the argument after the call can affect the first result
without affecting the static. Inferring ancestry from a lifetime edge
or value equality would give the wrong answer. Even an established
origin tells us only part of what the body did. Another implementation
could return the same argument after making additional calls.

### What should a result tag tell the caller?

For each possible outcome, identify the root allocation of the result,
the parent path from which the result derives, and the byte range it
designates. **A fresh loan name and a fresh allocation are different
guarantees.** Returning `x` can create a fresh child tag while keeping
the allocation, span and ancestry of the input.

| How the provider obtains the result | What the caller needs to know |
|---|---|
| Returns `x` or a projection such as `&x.left` | The tag descends from the input tag. The result stays in its allocation and may cover only a subrange. |
| Loads a reference stored in `x.link` | The slot is accessed through x. The returned tag derives from the reference in the slot, which can point into a different tree. |
| Returns `&SEVEN` | The tag derives from an existing static root. Two invocations can return references to the same bytes. |
| Allocates a new object and returns a reference into it | The contract establishes a fresh allocation identity, its extent, the result's derivation within that tree and why the object stays live after return. |

For the last case, imagine `Box::leak(Box::new(7u32))` in ordinary Rust.
Leaking the box keeps the allocation alive. Merely creating a local box
and borrowing it would repeat the error in section 2. This is an example
of the intended contract, not a claim of native lowering for this operation.

The distinction matters even if the only question is whether two results
can alias. Two calls returning the same static and two calls creating
separate live `u32` allocations can all produce fresh reference tags and
the value 7. Only the allocation guarantee in the second case proves
the two objects are distinct.

For a restricted interface we can summarize the alternatives as
**derived from a supplied root or created under a new allocation root**,
provided the supplied roots include the relevant stored pointers,
captures and global state. Looking only at the explicit argument tags
would miss `second_static`. An opaque provider can hide the exact root
while preserving the properties its clients need. Unknown origin alone
never establishes freshness or disjointness.

For the arbitrary watch, an input-derived child inherits its parent's
ancestry bits. A fresh root has no pre-existing ancestors, but its own
name can be the watched loan. Compare [`owner`](../../vstd/loans.rs#L344-L346)
with [`child`](../../vstd/loans.rs#L208-L210). The fresh allocation and
retags also affect the outgoing monitor. Return the tag and monitor from
the same choice of origin, as in the callback contract below.

## 10. Callbacks and contract refinement

### Verify a consumer once

Here is the central example from
[apply_opaque_v2.rs](../../rust_verify_test/tests/loans/fixtures/acceptance/apply_opaque_v2.rs).

```rust
fn apply(f: fn(&u32) -> &u32, x: &u32) -> u32
    requires f.requires((x,)),
{
    let r = f(x);
    *r
}
```

The consumer knows the interface of f. It may be compiled before the
provider exists. The ordinary `f.requires((x,))` clause states a
value-level call requirement. To justify the read, the loan checker
needs the callback's entry condition and a guarantee about what comes
back. This is the role of a **function-pointer contract (FPC)**.

Imagine a restricted interface C whose providers have been proved to
either return the argument with its prescribed effect or return an
immutable static with its prescribed effect. For an incoming state M
and argument P the answer is a disjunction over **whole outcomes**.

```text
Post_C(M, P, M', R) =
    Post_first(M, P, M', R) OR Post_static(M, P, M', R)
```

Both alternatives use the same incoming state, argument and watch.
If the two behaviors produce `(M1, R1)` and `(M2, R2)`, independently
choosing a state and a tag would also admit `(M1, R2)` and `(M2, R1)`.
These combinations can be impossible. Overapproximating this way can
lose valid proofs. Assuming only a convenient combination can hide a
real failure.

The fork's [callback predicates](../../vstd/loans.rs#L522-L568) use the
same ghost choices `returned` and `root` for both components. The
consumer checks the entry of `f(x)`, continues with the selected pair,
retags delivery, and checks `*r` in that resulting state.

This interface is a restricted demonstration. The Rust type by itself
does not exhaust possible behaviors. Other providers might return a
stored reference or a freshly allocated object, or access additional
reachable state. To rely on a narrow interface we must establish that
every incoming value satisfies it.

### How can a specification talk about another function's specification?

Verus exposes two **logical predicates on a callable value**. In a
specification, `f.requires((x,))` abbreviates `call_requires(f, (x,))`.
It is the obligation to establish before calling f on x.
`f.ensures((x,), y)` abbreviates `call_ensures(f, (x,), y)`. It describes
a result allowed by f's contract on normal return. The argument list is
a tuple, so use `()`, `(x,)` or `(x, z)` for zero, one or two arguments.

This is a limited form of reflection. A specification can quantify over
inputs and outputs and reason about a particular callable's behavior.
It cannot inspect the syntax of the clauses or run a precondition test
at runtime. Calling the spec method does not execute or consume f.

For instance, the getter in
[x03](../../rust_verify_test/tests/loans/fixtures/rules/x03_extbody_getter.rs)
has the following postcondition on its result r.

```rust
ensures forall|y: &u32| #[trigger] r.requires((y,)),
```

For every admissible y, the returned callable's ordinary precondition
holds on y. The trigger helps the solver instantiate the quantifier
when it encounters the corresponding predicate. It adds no safety
assumption. The clause says nothing specific about whether the output
comes from the argument, an immutable static or another allocation.

### Passing a contract through a higher-order function

The following example verifies in plain mode on this fork. Put it
inside `verus! { ... }` with `use vstd::prelude::*;` in scope.

```rust
fn inc(x: u64) -> (r: u64)
    requires x < 1000,
    ensures r == x + 1,
{ x + 1 }

fn apply_once<F: FnOnce(u64) -> u64>(f: F, x: u64) -> (r: u64)
    requires f.requires((x,)),
    ensures f.ensures((x,), r),
{ f(x) }

fn run_at_five<F: Fn(u64) -> u64>(f: F) -> (r: u64)
    requires
        f.requires((5u64,)),
        forall|y: u64| f.ensures((5u64,), y) ==> y == 6,
    ensures r == 6,
{ f(5) }

fn via_mut<F: FnMut(u64) -> u64>(mut f: F, x: u64) -> (r: u64)
    requires f.requires((x,)),
    ensures f.ensures((x,), r),
{ f(x) }

fn demo() {
    let p: fn(u64) -> u64 = inc;
    let a = apply_once(p, 5);
    assert(a == 6);
    let b = run_at_five(p);
    assert(b == 6);
    let c = |x: u64| -> (y: u64)
        requires x < 1000,
        ensures y == x + 1,
    { x + 1 };
    let d = via_mut(c, 5);
    assert(d == 6);
}
```

There are two ways to use the interface here.

- **Forward a contract.** `apply_once` asks for exactly what it needs to
  call f on x and passes f's guarantee back to its caller. It can be
  verified without knowing `inc`. At the concrete call, 5 is below
  1000, and the result relation of `inc` implies that a equals 6.
  Substituting 1000 for 5 fails the entry check.
- **Require a behavior.** `run_at_five` needs a stronger fact about f.
  Every output y allowed at 5 must equal 6. Merely requiring
  `f.ensures((5u64,), 6u64)` would leave other outputs possible. With
  that weaker clause, the fork fails to prove `r == 6`.

In general a provider's declared precondition **implies** its
`call_requires` predicate, and `call_ensures` **implies** its declared
postcondition. Do not assume the converses. The predicates capture
the usable contract without promising an exact description of all
executions. See the [signature reference](../guide/src/reference-signature-fnonce.md)
and the [higher-order function tutorial](../guide/src/exec_funs_as_values.md).

### Which callable types support these predicates?

The [vstd extension trait](../../vstd/pervasive.rs#L87-L140) has a blanket
implementation for callables satisfying `FnOnce`. Both `FnMut` and `Fn`
imply that bound. A trait bound specifies how a caller may invoke a
value. The contract of that value specifies what the invocation requires
and guarantees. Two pointers of type `fn(u64) -> u64` can have different
contracts.

| Callable | Receiver used by the trait | Consequence |
|---|---|---|
| `FnOnce` | `self` | One call can consume the callable. A postcondition can still describe that call. |
| `FnMut` | `&mut self` | Repeated calls require exclusive access to the callable. Rust permits stateful captures. |
| `Fn` | `&self` | Repeated calls can use shared access. This does not imply purity or a unique output. |

The closure passed to `via_mut` satisfies the bound without changing
its environment. **This fork rejects a closure that increments a captured
counter**, even with a `move` capture. Mutating an explicit `&mut`
argument is a different operation and is supported in tested cases.
The [mutable closure tests](../../rust_verify_test/tests/mut_refs_closures.rs)
and [SST lowering](../../vir/src/ast_to_sst.rs#L1531-L1544) explain the
current assumption about the callable during a call reborrow. General
stateful closures would need a way to relate the incoming environment
to the outgoing one for the next call.

The fork also exercises [function pointers](../../rust_verify_test/tests/fn_pointers.rs),
[`&dyn Fn`, `Box<dyn Fn>` and `Box<dyn FnOnce>`](../../rust_verify_test/tests/traits_dyn.rs#L596-L634).
These are ordinary callable contracts. Extending the same interface to
all residuals, loan transitions and retained dependencies is still work
under requirement 23.

### A coercion is a proof of substitutability

For `let f: C = first;`, let K be the provider's checked contract and C
the destination contract. The verifier must establish two implications
for every admissible instantiation, input, state and watch.

```text
Pre_C                         implies Pre_K
Pre_C and Post_K              implies Post_C
```

The first says a caller obeying C will satisfy K. The second says that
each outcome K can produce on those inputs fulfills C's promises. A
provider requiring extra permission fails the first check. A provider
returning a static fails the second if C promises descent from the
argument.

A useful implementation model is a proof-only wrapper with C's binders
and assumptions. Invoke K by its proved contract, then prove C's
guarantees. The conversion itself must add no runtime adapter or
fictitious retag. The proof must cover functional conditions, lifetime
obligations, monitor effects, return tags and relevant stores together.

### Preserve the contract when the value moves

```rust
let f: fn(&u32) -> &u32 = if c { first } else { second_static };
let r = f(&x);
if !c { x = 2; }
*r
```

This is a simplified [join example](../../rust_verify_test/tests/loans/fixtures/rules/v06_join_correlated.rs)
used to study the dynamic rules independently of rustc. There are two
correlations to preserve.

1. The outgoing monitor and tag must come from one behavior.
2. The chosen behavior must stay connected to the selector `c` when
   the program still has that information.

The fork keeps the first correlation in the supported join. It loses
the second. The verifier can then consider a write to x followed by a
read of an argument-derived result, even though the write is executed
only when the static was selected. This is a precision gap.

Copies, fields, captures, returned pointers and crate boundaries raise
the same general question. What establishes the contract of the value
at this use? In the initial **closed-world** milestone, checked
construction and transfer must account for all possible targets. A list
of providers seen in tests is insufficient. If the evidence runs out,
the checker must block a use that depends on it.

## 11. Recovering the missing lifetime condition

Apply the first refinement implication to `lifetime_translator`. The
implementation needs `'a: 'long`. The unrestricted pointer's precondition
does not imply it. This explains the original defect in contract terms.

One sound response is to refuse the conversion. Another design is to
retain the missing condition as a **residual**, a typed requirement on a
restricted pointer value. In schematic notation,

```text
Pre_restricted = Pre_pointer AND ('a outlives 'long)
```

The contract needs to preserve which lifetime is bound at each invocation
and which belongs to the surrounding environment. Every invocation must
justify its own instantiation before relying on the provider's guarantees.
A copy preserves the condition. A transfer to an unrestricted destination
must prove that the destination already implies it or fail. Calling twice
or discarding the result cannot make a precondition disappear.

### A short use versus a long promise

Compare these two demands on the result of the suspicious pointer.

```rust
// Local observation
let x = 5u32;
let r = f(&&(), &x);
let y = *r;
```

```rust
// Result escapes to a caller promised a static reference
fn escape() -> &'static u32 {
    let x = 5u32;
    f(&&(), &x) // schematic, with f in scope
}
```

In the first trace the lender survives the observation. In the second,
a caller can exercise the promise after x is gone. A literal requirement
that the local live forever rules out both. Conversely, checking only
the first successful dereference says nothing about an escaped result.

The design problem is to justify when the true instantiation can be
shortened, establish all invocation requirements, and preserve any
remaining validity obligations for later uses or escape. A shorter use
needs a rule that makes it sound. It cannot silently weaken a provider's
precondition. The [inherited residual milestone](FPC-DLM-REQUIREMENTS.md#milestone-for-an-inherited-residual)
lays out the required demonstration.

### Which effect did the provider actually prove?

Revisit section 7. Mode B rejects the stale read in the written case
and verifies its live neighbor. Look at the live case's coverage.

```text
lifetime_translator    returned_reference_needs_lowering
reader                 local_frame_instrumented
```

The caller uses a specific shared argument-return summary, including
retags and protector release. To justify that choice, the provider must
prove that the summary covers all its possible effects on the caller's
watch, as in section 9. The target lacks that physical proof here.
The open obligation is to establish the effect relation at this call.
The returned dependency answers a separate question about the result. The [test](../../rust_verify_test/tests/loans/dropped_bounds.rs)
pins both the status and the caller's emitted operations.

The longer-term design puts residuals and effects into the existing
Verus `call_requires` and `call_ensures` machinery. The compiler may use
internal metadata, but direct calls, pointers, closures and dynamic
dispatch must consume the same contractual meaning. The current
`effect_aliases` and `interface_calls` tables implement only part of that
design. See [requirement 23](FPC-DLM-REQUIREMENTS.md#independent-checkers-precision-and-compatibility).

## 12. What the fork checks today

### Follow the proof across three crates

| Boundary | Required evidence | What to inspect |
|---|---|---|
| Provider | Prove the entry condition is sufficient and the exit relation holds for arbitrary admitted states. | The provider body, emitted checks and exported effect in the verified metadata. |
| Conversion | Show both refinement implications at every relevant construction or transfer. | Which source targets were found, which binders were instantiated and which obligations were discharged or retained. |
| Consumer | Verify `apply` once from the callback interface. | In the lowered statements, find the callback entry check, the joint outcome, delivery and the permission check at `*r`. |
| Client | Use the compiled consumer and provider interfaces without their bodies. | Check the client's own frame as well as any refinement assertions. |

The [cross-crate tests](../../rust_verify_test/tests/loans/cross_crate.rs)
exercise separate compilation. The fork can export selected provider
effects and verify the opaque read. But `apply` can itself lack an
exported frame effect. Its client may therefore prove the conversion
assertions while its own body has `missing_call_contract`. A green check
on one link of the chain cannot establish the rest.

### Where responsibility changes at an external body

The verifier checks the code on its side of the boundary **assuming
that each trusted implementation honors its complete interface**.
That includes the safety obligations of the Rust signature, the stated
Verus clauses and any documented trusted loan effects. The author of
`#[verifier::external_body]` is responsible for the excluded body, including
any unsafe operations, hidden coercions and callbacks it supplies. A
checked caller still has to establish the preconditions of each call.

In [x03_extbody_getter.rs](../../rust_verify_test/tests/loans/fixtures/rules/x03_extbody_getter.rs)
both `get` and its target `trusted` have external bodies. The target
advertises `fn(&'a u32) -> &'a u32` but returns a reference to a dead
local. That violates the trusted signature even without an explicit
postcondition about liveness. The design history records UB at the
result retag. This execution cannot by itself demonstrate unsoundness
of the checked client under valid trust assumptions.

There is still a separate question about the checked side. The ordinary
`r.requires` promise does not entail the restricted two-outcome summary
in section 10. If the interface includes a trusted guarantee of that
summary, the verifier may use it without inspecting the implementation.
Otherwise the verifier needs to justify the stronger fact, use a weaker
sound contract, or decline a proof that needs the missing fact. This
also applies when a checked function forwards the callback to `apply`.

| Situation | Responsibility |
|---|---|
| An external target returns a dangling reference in violation of its safe signature. | The trusted implementation's author. |
| A checked caller fails to meet an external function's precondition. | The verifier must reject the unproved call. |
| A checked caller assumes a specific result origin from callability alone. | The verifier must justify that assumption or withhold it. |
| A checked provider advertises an effect or converts to a stronger interface. | The verifier must check the provider and the conversion. |

A useful test for the last two rows keeps **all trusted promises true**.
For example, allow a callable returning a valid immutable static, then
ask a checked client to prove that the returned loan descends from a
distinct local argument. Without a stronger guarantee that conclusion
must be unavailable. Pair it with a checked identity provider that
establishes the required ancestry.

At this revision mode B reports two verified functions for x03, with
`apply` marked `shared_frame_body_instrumented` and `uses` marked
`missing_call_contract`. Neither status audits the external body.
The [ignored x03 test](../../rust_verify_test/tests/loans/known_gaps.rs)
records the earlier, stricter closed-world experiment that required a
checked construction even here. Its expected rejection is historical
under this trust boundary. Compare [x04](../../rust_verify_test/tests/loans/fixtures/rules/x04_checked_getter.rs),
where the getter is checked and the verifier must justify the pointer
conversion in its return expression.

### Reading the test suite

| Mode | Flags | Question |
|---|---|---|
| A | Default | What does the fork's rustc-assisted path establish? For supported traced calls it exposes the original target signature to lifetime checking. |
| B | `--check-loans --no-lifetime` | What do the instrumented checks establish without the ordinary Verus lifetime-checking path? Typed frontend facts remain available. |
| C | B plus `--loan-pointer-control` | Does dropping the returned tag while keeping the monitor outcome break a proof that needs the tag? |
| L | `--check-loans` | What verifies with both mechanisms enabled? This is the mode that exports proved loan effects. |

The contrast between A and B is visible in the
[dropped-bound regressions](../../rust_verify_test/tests/loans/dropped_bounds.rs).

| Fixture | Mode A | Mode B |
|---|---|---|
| `exec_lender_live.rs` | Accepts the local use. | Accepts, with the provider effect gap in section 11. |
| `exec_lender_written.rs` | Rejects the assignment at line 17. | Rejects the read at line 18. |
| `expand_fnptr.rs` | Rejects the lifetime at the pointer call on line 14. | Rejects the read of the freed local's result on line 30. |

The lifetime check can reject an earlier operation because a conflicting
later use is present. The monitor can permit invalidation and reject
the later use. In the protected case in section 5, the invalidating
operation itself can already be UB. Always identify **which rule failed
at which operation**.

From `source/` in a configured development checkout, run the pinned
regressions and the intended outcomes separately.

```sh
source ../tools/activate
vargo test -p rust_verify_test --test loans
vargo test -p rust_verify_test --test loans -- --ignored
```

At `626abfcc` the local baseline passed all 152 active tests. All 12
ignored tests failed when run explicitly against their recorded expectations.
The x03 expectation predates the trust clarification above.
The active suite deliberately records unsupported cases as well as
successful proofs. See the [test guide](../../rust_verify_test/tests/loans/README.md)
for the modes, fixtures, Miri comparison and expected failures.

For a new program, inspect `func-details[..].physical_loans.status`
in `--output-json`. A successful exit with `unsupported_body`,
`missing_call_contract` or a `*_needs_lowering` status leaves the
corresponding physical proof open. Conversely, a solver timeout gives
no concrete execution. Check the lowered assertions and their actual
results before assigning credit to a particular call.

### A map for reading the implementation

| Start here | Question to follow |
|---|---|
| [vstd/loans.rs](../../vstd/loans.rs) | Which watch, permission, creation and exit rules implement the traces above? |
| [loan_signature.rs](../../rust_verify/src/loan_signature.rs) and [rust_to_vir_expr.rs](../../rust_verify/src/rust_to_vir_expr.rs) | Where are lifetime facts and the actual target recorded before lowering loses them? |
| [loan_check.rs](../../vir/src/loan_check.rs) | Where does instrumentation run and which coverage status is assigned? |
| [fn_pointer.rs](../../vir/src/loan_check/fn_pointer.rs) | Which targets can `plain_sources` trace? What do `uses` and `check` do if evidence is missing? |
| [physical.rs](../../vir/src/loan_check/physical.rs) | Which provider effects or callback predicates reach an indirect call? |
| [verifier.rs](../../rust_verify/src/verifier.rs) and [import_export.rs](../../rust_verify/src/import_export.rs) | Which proved effects cross a crate boundary? |
| [acceptance.rs](../../rust_verify_test/tests/loans/acceptance.rs) and [known_gaps.rs](../../rust_verify_test/tests/loans/known_gaps.rs) | Which proof paths have controls, and which intended outcomes still fail? |

### Three questions to keep separate

1. **Semantic adequacy.** Which memory and resource properties justify
   the functional abstraction that Verus uses?
2. **Instrumentation and reduction.** Does every violating execution
   produce the right sequence of events and a legal watch exposing the
   failing operation?
3. **Modularity.** When a reference or a callable crosses a boundary,
   which checked interface carries its obligations and justifies its
   guarantees?

The opening question about `*r` needs all three answers. The reference
must have a justified origin, the intervening events must preserve its
permissions, and the caller must have evidence for every assumption it
used to establish those facts.

For author-facing examples continue with the [user guide](VERUS-LOANS-USER-GUIDE.md).
For the scope and acceptance criteria use the [25 requirements](FPC-DLM-REQUIREMENTS.md).
For prior alternatives, evidence and retractions consult the
[implementation history](IMPLEMENTATION-DESIGN.md#function-pointers-in-the-native-checker-shift-of-2026-12-19).
