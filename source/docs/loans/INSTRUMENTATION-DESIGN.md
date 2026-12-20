# Checking Tree Borrows by instrumentation: design for Verus and for MIR

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

The design checks each memory operation in two steps. First establish which bytes the
operation may access. Then establish that the pointer’s loan permits that access.
The opt-in upstream Verus pass checks these two obligations on supported places in typed VIR. For example, an author can assert that two named references to equally valued record fields are disjoint. A shared copy can occupy the same bytes as its parent while having its own loan. The pass can check their ancestry separately. It also checks selected tracked dependencies of executable references, where the permission token has no runtime bytes. The full-language rules and the theorem for safe callers remain open. [Compiler design](IMPLEMENTATION-DESIGN.md) · [Worked source examples and commands](VERUS-LOANS-USER-GUIDE.md) · Measured coverage

## 1. What the instrumentation checks

Rust lets several pointer values name the same bytes. Knowing the address and the size
of the value answers where a load or store will go. Knowing which borrow produced the
pointer answers whether it can still read or write there. We want a verifier to check
both for every execution, including across function calls and loops.

### From a place to a checked access

Take `s[i] = 7`, where `s: &mut [u32]` is a slice of two elements starting eight
bytes into a live, aligned 32-byte allocation `A`. The intervals below include their
start and exclude their end. Section 2 shows when field and index projections let us
decide the same overlap question without computing byte offsets.

1. **Identify the storage.** Keep the allocation identity `A`, its extent `[0,32)`,
   and the offset of the slice’s data pointer, `8`. With typed places in Verus we can
   name a field by its owning place and projection. For a byte access through an alias,
   the projections must resolve to comparable locations in the same storage. Reuse of
   an address by another allocation gives a new identity.
2. **Recover the view.** A slice pointer carries its length in elements. Its length
   here is `2`. The layout of `u32` gives a stride of `4` bytes, so the view covers
   `A[8,16)`. For a field, derive the offset and layout from its enclosing type. For
   a thin raw pointer, the pointee type supplies a layout and the verifier also needs
   evidence for the backing allocation. A raw `*mut u32` alone supplies no length.
3. **Compute the requested bytes.** Check the slice index `i < 2`. For `i = 1`, the
   destination starts at `8 + 1 × 4 = 12`. Storing one `u32` requests `A[12,16)`.
   Reading `s[1]` requests the same interval. A read-modify-write checks both accesses
   in order. For a copy of several elements, use the operation’s count and element layout.
4. **Validate that request.** Check address arithmetic under the operation’s overflow
   rules, the applicable view bounds, allocation liveness and extent, and the required
   alignment. A typed read also requires a valid, initialized value as required by
   its type. A write may initialize previously uninitialized storage. `s[2]` takes
   Rust’s bounds-failure path even though `A[16,20)` fits in the allocation. A slice
   of zero-sized elements still has an index bound even though an element occupies
   zero bytes. Raw-pointer arithmetic and raw dereferences use their own rules. A
   raw pointer can legally point one past an allocation, but a one-byte read there
   fails the extent check.
5. **Check the loan on the requested bytes.** Choose any byte `l` of any allocation
   and any loan `w` in its tree. If `l` lies in `A[12,16)`, apply the Tree Borrows
   read or write rule at `l`. The other bytes keep their permissions. For a successful
   write, also update the value and the metadata of any pointer stored there. A verifier
   must establish the check for every choice. The extent check in step 4 is essential.
   A request entirely outside `A` touches no watched byte of `A`.

For a raw pointer derived from a reference, an offset changes the requested address
and carries the pointer’s tag forward. The range on which a loan was first created
and the range of the present access can differ under Tree Borrows. A thin raw pointer
does not inherit a Rust slice-index check. Any additional range imposed by a callee’s
contract or permission token is checked where that capability is used. Other fat
pointers need their own layout rule. For example, a trait object supplies a vtable
from which its dynamic size and alignment can be obtained.

**What the prototypes do today.** The monitor library used for the interior-mutability,
raw-pointer and nested cases records, in each pointer, its allocation and that
allocation's extent. Every access and every borrow must stay inside the extent, whether
or not it touches the watched byte. A read one byte past a one-byte allocation is
rejected at the read, as in Miri. Forming the one-past pointer without using it
verifies. With the bounds term removed from the library, the read verifies again. The
older libraries (`verus/tbmon_calls.rs`, `verus_tb/tbfp.rs`) do not have the check: in
the review fixture the read at offset `1` verifies with them, and comparing the request
with the saved allocation extent rejects it. The PR 3059 Verus build independently
rejects the actual raw dereference with a `PointsTo<u8>` for the base byte. All of this
is on a one-byte allocation. Steps 1–5 specify the compiler design for general places
and dynamic layouts. Library (`evidence/tbmon/interior/tbim.rs`) · Cases C5 and C5p (`evidence/tbmon/rawptr/contrast.rs`) · Alias fixture (`evidence/tbmon/review_cases/bounds.rs`) · Token fixture (`evidence/tbmon/review_cases/native_bounds.rs`)

## 2. The monitor

### Which reads and writes reach the monitor?

A write to `A[12,16)` overlaps a monitored span `A[11,14)` at bytes `12` and `13`.
Byte `11` keeps its old permission. A later read of `A[10,13)` must check byte `12`,
even though it starts at `10`. Comparing just the starting addresses, or requiring
the whole access to fit inside the monitored span, misses this case.

For a monitor that tracks a span `S` and an access to `R`, the rule is

```text
S.alloc == R.alloc && max(S.lo, R.lo) < min(S.hi, R.hi)
```

Apply the permission transition on the intersection. Updating one permission for all
of `S` after a partial overlap can give the wrong answer for the untouched bytes.

**The proposed implementation watches one byte.** Choose `l = (A, b)` once. At each
read or write through `p` compute its half-open range `R` and test

```text
R.alloc == A && R.lo <= b && b < R.hi
```

When the test succeeds, apply the read or write transition to the watched loan at `b`,
using `p`’s ancestry bit. When it fails, this access has no effect on that byte’s
permission. When the allocation or offsets are symbolic, keep the membership test as a
symbolic condition. Skip the update unconditionally only when disjointness is proved.
In the example the choice `b = 12` observes both operations, `b = 13` sees
only the write, and `b = 11` sees only the read. Verification covers *every* choice
of `A` and `b` for the whole execution. The byte stays fixed across accesses, calls,
and loop iterations so its permission retains the effects of earlier operations.

The two range tests agree because a nonempty intersection has a common byte. Its first
offset is `max(S.lo,R.lo)`. Empty intervals, adjacent intervals and intervals in different
allocations have no common byte. The small Lean lemma proves this for arbitrary nonnegative
byte offsets. The extent and typed-view checks in Section 1 still run independently.
Interval lemma (`evidence/tbmon/review_cases/SpanOverlap.lean`)

#### Safe field and index accesses

Suppose we watch a location in `p.samples[j]`, where `samples` is an array of
`u16` and `j` is in bounds. For accesses through the same `p`, the instrumentation
can simplify the membership test as it walks the Rust place.

| Access | Guard for this watched location | Reason |
|---|---|---|
| Write `p.kind` | `false` | `kind` and `samples` are distinct struct fields with disjoint storage. |
| Read `p.samples[j]` | `true` | The read covers the whole watched element. |
| Write `p.samples[i]` | `i == j`, after the bounds check | Distinct elements occupy disjoint storage. |

Here `j` is the index saved when the location was chosen. The pass builds the guard
during instrumentation. The verifier uses the value of `i` at the access. For a
subslice `p.samples[a..b]`, local index `i` denotes element `a + i` of the original
array. These comparisons require a common storage origin. If a reference comes back
from a call, its shadow or the callee’s contract must identify where it points.
Different variable names alone cannot establish disjointness.

The safe-code generator implements this idea with logical slots. It assigns one slot
to a `u32`, sums slot widths for a struct, and multiplies the index by the element’s
slot width for an array. A whole element can stand for its bytes while every relevant
access treats those bytes alike. Generator (`evidence/tbmon/gen_safe/Gen.lean`) · Generated indexed access (`evidence/tbmon/gen_safe/shapes_gen.rs`)

#### Slices and subslices

For `s: &[T]` or `s: &mut [T]`, the data pointer identifies the first element and
`len` counts elements. The shadow also needs the backing storage origin and where
that first element sits in it. A subslice borrows from the parent and inherits that
origin. `s.len()` observes length metadata without reading the elements.

```rust
fn set_window(s: &mut [u32], a: usize, b: usize, i: usize) {
    let window = &mut s[a..b];
    window[i] = 7;
}
```

Forming `window` requires `a <= b && b <= s.len()`. Its start is parent element
`a` and its length is `b - a`. Its mutable reborrow has its own loan over that view.
The later store first requires `i < b - a`. For a watched byte inside parent
element `j`, the store reaches the monitor exactly when `a + i == j`.
A function returning `window` must preserve its origin, start, length and reborrow
ancestry so its caller can apply the same rule.

Take a six-element `s` starting at byte 8 of allocation `A`, and `a = 2`, `b = 5`.
The window covers `A[16,28)`. With `i = 1`, the store goes to parent element 3,
`A[20,24)`, and reaches watched byte 21. With `i = 3`, indexing fails before any
store, even though the parent still has an element at `A[28,32)`. An empty window
permits no element index. A slice of zero-sized elements still uses the element
bounds check and an in-bounds element access requests zero bytes.

With Miri Tree Borrows, the concrete `set_window` body wrote the expected element
for all 56 valid `(a,b,i)` triples of a six-element slice. Index 3 in the three-element
window produced the expected Rust bounds panic.

The existing `walk_none` fixture uses `split_at_mut(1)` on `u32` slices. Its loop
invariant records the cursor’s start as the original end minus the remaining length,
in logical slots. The generator’s slice-length and split formulas currently assume
one slot per element. For wider elements the split needs `k * element_width` in the
chosen units. Mixing raw accesses into the same storage requires the byte stride
from rustc. Generated cursor and invariant (`evidence/tbmon/gen_safe/infer_gen.rs`)

#### Hand trace from a typed field to a raw load

```rust
#[repr(C)]
struct Packet {
    kind: u8,
    samples: [u16; 2],
}

fn inspect(p: &mut Packet, i: usize, k: usize) -> u16 {
    p.kind = 7;
    p.samples[i] = 9;
    assert!(k <= 2);
    let bytes = p.samples.as_ptr().cast::<u8>();
    // Both samples are initialized. Two bytes at k fit in their four bytes.
    unsafe { bytes.add(k).cast::<u16>().read_unaligned() }
}
```

On `aarch64-apple-darwin`, rustc places `kind` at byte 0, one byte of padding at
1, and `samples` at 2. The element stride is 2. Let `p` point to the start of
allocation `A`. Watch its loan `w` and byte 4, the first byte of `samples[1]`.
Take `i = 0` and `k = 1`. The three explicit data accesses give this trace.

| Access | Requested bytes in `A` | Effect on the monitor at byte 4 |
|---|---|---|
| `p.kind = 7` | `[0,1)` | Skip the write. The field is disjoint. |
| `p.samples[0] = 9` | `[2,4)` | Skip the write. Byte 4 is the exclusive end. |
| Raw load at `bytes + 1` | `[3,5)` | Check a read through a descendant of `w`, since `3 <= 4 < 5` and `bytes` derives from `p`. |

Change `i` to `1` and the second row becomes an own write to `[4,6)`, activating
`w` at byte 4. Change `k` to `0` and the last row reads `[2,4)`, missing byte 4.
With `k = 1`, the raw load takes one byte from each element. Even within
`samples[1]` it touches byte 4 and misses byte 5. This is where the distinction
between a whole element and a byte matters.

When typed and raw accesses mix, the proposed pass keeps the same watched
`(allocation, byte offset)` across both. It takes field offsets, element stride and
load width from rustc’s layout for the concrete type and target. The pointer shadow
or MIR memory model supplies the allocation and current offset. In the trace the
pass knows `samples` starts at 2 and the raw load reads two bytes. It emits the guard
`access_alloc == A && 2 + k <= watched_offset && watched_offset < 4 + k`.
At `k = 1`, this reduces to `3 <= watched_offset < 5` in `A`. The assertion
`k <= 2` establishes that the **entire** read fits in the four initialized sample
bytes. This bounds check applies even when the load misses the watched byte.

The layout and the return value of `inspect` were checked with rustc 1.93.0 on
`aarch64-apple-darwin` for both valid indices and all three valid byte offsets.
The monitor column is a hand simulation of the proposed pass. The existing safe-code
generator uses logical slots.

### Which loan does the access use?

One run of the monitor watches three things, all chosen arbitrarily:

| Name | What it is |
|---|---|
| `l` | one location: a byte of one allocation |
| `w` | one loan: one pointer tag, in the tree of the allocation that contains `l` |
| `t` | one protected argument (needed only for the access that happens when a protector ends) |

The monitor state is the permission of `w` at `l`, plus a few bits (was `l` accessed
through `w`, is `w` protected, what was done through `t`). Every pointer value carries
two bits:

| Bit | Meaning |
|---|---|
| `under` | `w` is this pointer's tag or one of its ancestors |
| `under_t` | the same for `t` |

That is all the monitor knows about the tree. It is enough because Tree Borrows only
asks one question at an access: for each tag, is the accessing pointer below it or not.
For the watched tag, the `under` bit answers it.

| Event | When | What it does |
|---|---|---|
| `alloc` | a local, a heap allocation | a new tree; its owner is a loan |
| `borrow_mut`, `borrow_shr` | `&mut *p`, `&*p` | a read through the parent (not for a `Cel`), then a new loan below it; the new pointer's bits are the parent's, or-ed with "this is `w`" and "this is `t`" |
| `enter_mut`, `enter_shr` | a reference argument at function entry | the same, and the loan is protected |
| `leave` | the function returns | the protector ends; if it is `t`, one more access is applied |
| `read`, `write` | a read or write of any place, including a direct owner access | validate the requested bytes. If the access contains `l` in its allocation, apply the own or foreign transition given by the accessing pointer’s ancestry |
| `dealloc` | the allocation ends | a write to every byte; forbidden while a protected loan has accessed the byte |

A verified program is correct for every choice of `w`, `t`, `l`. So every loan at every
location is checked, although each proof obligation mentions one. The loan is picked once
and never changes during a run.

Interior mutability adds two permission values (`Cel` for a shared reference to bytes
inside an `UnsafeCell`, `ResIM` for an unprotected `&mut` to such bytes) and one
argument to the borrow events: which bytes of the pointee type are inside an
`UnsafeCell`.

### Why watch a loan, and why also watch a protector?

**An ordinary loan.** Suppose `r` borrows `x` mutably and a raw pointer `p` is derived
from `r`. Watch `w = r`’s loan and one byte of `x`. A write through `p` goes through
`w` and activates it. A direct store to `x` reaches the same byte through the owner,
which disables `w`. A later write through `p` now fails. If both writes through `p`
happen before the owner store, they succeed. The address and access width are identical
in the two runs. The order and the loan distinguish them. Miri and the hand-instrumented
Verus fixture distinguish both orders. `n5_ref_to_raw` in the older fixtures (`evidence/tbmon/verus/nested.rs`)

**A protector at return.** A reference argument receives a protected loan `t` for the
call. In cases C7 and C8 the callee accesses the second element of an array through
that argument, then saves a pointer with a separate loan `w` derived at the first
element. The caller later uses the saved pointer to write the second element. Watch
`w`, `t`, and one byte of the second element. Just before return, `w` is Reserved at
that byte in both runs. The difference is recorded on `t`.

| What the callee did through `t` | Implicit access at return on that byte | What the caller sees |
|---|---|---|
| Wrote the argument (C7) | A write, foreign to `w` | `w` becomes Disabled. The caller’s write is rejected. |
| Only read the argument (C8) | A read, foreign to `w` | `w` stays Reserved. The caller’s write is allowed. |

Both accesses are inside the array allocation. Tracking only `w`’s current permission
loses the distinction. The monitor also records what happened at this byte through the
chosen protector. The Lean theorem says a rejected event in its model has a witness
`(w,t,l)`. This is why the verifier quantifies over the choice of protector. Miri and
Verus distinguish the two callers. C7/C8 contracts and callers (`evidence/tbmon/verus/calls.rs`) · Lean theorem (`evidence/tbmon/lean/ProtReduction.lean`)

## 3. One tree per allocation

Every allocation has its own tree: each local variable, each heap block, each static. A
tag belongs to exactly one tree. So do `w` and `l`: choosing `l` chooses an allocation,
and `w` is a tag of that allocation.

Consequences:

- A pointer into another allocation never has `w` above it and never touches `l`. For
  this run its accesses do nothing. They are checked in the runs that pick a location in
  that other allocation.
- The two bits of a pointer are relative to the tree of the allocation it points into.
- There is no "tree of trees". When one pointer is stored inside another allocation, the
  stored value belongs to the tree of what it points to, and the bytes that hold it
  belong to the tree of the allocation that stores it.

### References to references

```rust
let mut x = 0u8;                 // allocation X, tree TX
let p = &raw mut x;
let mut slot: &mut u8 = &mut *p; // allocation SLOT, tree TS. Its 8 bytes hold a pointer into X
let rr = &mut slot;              // a pointer into SLOT, a tag of TS
```

| Pointer | Points into | Its tag is in | Its bits talk about |
|---|---|---|---|
| the value stored in `slot` | X | TX | a loan of TX, a byte of X |
| `rr` | SLOT | TS | a loan of TS, a byte of SLOT |

`**rr = 5` is two accesses in two trees:

| Step | Access | Tree | Through |
|---|---|---|---|
| load the pointer stored in `slot` | read of the 8 bytes of SLOT | TS | `rr` |
| write the `u8` | write of the byte of X | TX | the loaded pointer |

A run that watches a byte of X checks the second step and ignores the first. A run that
watches a byte of SLOT checks the first and ignores the second. Both kinds of run exist,
because `l` is arbitrary. Measured on Miri:

| Program | What goes wrong | Tree | Miri |
|---|---|---|---|
| N2: `let c = &mut **rr; *p = 1; *c = 2;` | `*p = 1` disables `c`, a child of the stored pointer | TX | UB at `*c = 2` |
| N2p: `*c = 2; *p = 1;` | nothing | | accepted |
| N3: `let ps = &raw mut slot; let rr = &mut *ps; *ps = &mut y; **rr = 5;` | overwriting the slot through its owner disables `rr` | TS | UB at `**rr = 5`, a **read** of the slot |
| N3p: `**rr = 5; *ps = &mut y; **ps = 6;` | nothing | | accepted |

The depth does not matter. `&mut &mut &mut T` is three allocations and three trees, and
each dereference is a read in one tree followed by an access in the next.

## 4. Pointers stored in memory

**Rule: the two bits belong to the pointer value. Where the value goes, the bits go.**

A pointer value can be in a local, in a field, in an enum payload, in a `Box`, in a
`Vec`, in a `RefCell`, at any depth. Three operations move it:

| Operation | Tree Borrows | Monitor |
|---|---|---|
| **store** a pointer into a place | a write of the place's bytes, in the tree of the place's allocation | `write` on the place; the stored value's bits go into the shadow of the place |
| **load** a pointer from a place | a read of the place's bytes; a reference that is moved out is retagged, so it gets a **new** tag below the stored one (measured for a move out of a struct field only, Section 8) | `read` on the place; then, for a reference, a borrow event whose parent bits are the shadow of the place; for a raw pointer, the bits are copied |
| **overwrite or drop** the place | a write of the place's bytes | `write` on the place; the old shadow is forgotten |

The second row is measured (N1): after `let r3 = s.r;`, a write through a raw pointer
that has the field's tag disables `r3`, so `r3` has its own tag below the field's.

For `fn get(p: &Links) -> &u32 { p.first }`, the checked callee reads the pointer slot through the tag of the record, then creates a child of the shared reference stored in that slot. The returned reference can designate another allocation. Its incoming ancestry bits may name only loans that existed when the call began. Otherwise a pointer already in the record could claim to descend from the protector the callee is about to create. Three separately compiled callers prove this entry condition. [Implementation rule and regression](IMPLEMENTATION-DESIGN.md#pointers-stored-in-data)

### The shadow of a type

The shadow `Sh(T)` of a type says where the bits of the pointer values inside a `T`
are. It is defined by induction on `T`, so it covers every nesting:

| `T` | `Sh(T)` |
|---|---|
| integer, `bool`, `char`, float | nothing |
| `*const U`, `*mut U` | two bits |
| `&U`, `&mut U` | two bits |
| `Box<U>` | two bits (a `Box` is a pointer with a tag; as an argument it is protected weakly) |
| tuple, struct | the shadows of the fields |
| enum, `Option<U>` | for the current variant, the shadows of its fields |
| array, slice, `Vec<U>` | one `Sh(U)` per element |
| `UnsafeCell<U>`, `Cell<U>`, `RefCell<U>` | `Sh(U)`; the content can change through a shared reference, so this shadow must be reachable from shared references too (Sections 5 and 6) |
| `Rc<U>`, `Arc<U>` | two bits for the pointer to the shared block |
| type parameter `X` | `Sh(X)`, supplied at instantiation |
| closure | the shadows of the captured variables |
| integer obtained from a pointer, `transmute` | the bits are lost; the pointer is "exposed" (Section 8) |

What a pointer points to is not part of its own shadow. The pointee is a place of
another allocation, and that place has its own shadow. For `Box<Box<S>>` with
`S { r: &mut u8 }` there are three heap or stack places and three shadows: the outer box
pointer, the inner box pointer stored in the outer block, the reference stored in the
inner block.

Measured on Miri, a reference stored in a struct, in a `Box`, in an enum, in a `Box`
(N4), and a reference stored in an `Option` in a `RefCell` (N5):

| Program | Miri |
|---|---|
| N4: store, then write through the stored reference | accepted |
| N4u: store, write through the owner's raw pointer, then write through the stored reference | UB at the write through the stored reference |
| N5: store in the `RefCell`, `borrow_mut`, write through the stored reference | accepted |
| N5u: the same with a write through the owner's raw pointer in between | UB at the write through the stored reference |

In both failing cases the loan that dies was stored several levels deep and never moved.
The run that catches it watches that stored loan: `w` is the stored reference's tag, `l`
is the byte of `x`. The monitor does not need to know how deep the reference is stored;
it needs the stored bits when the reference is loaded.

## 5. Realisation in Verus

Verus reasons about values, not memory. A `Box<T>` is its content, a `&mut T` is a
current and a final value. So the shadow is a ghost component of the **value**.

### Where the bits are

| Pointer | Where its bits are |
|---|---|
| reference in a local | a ghost `Ptr` next to the variable |
| reference in a field, enum payload, `Vec`, `Option`, any datatype | a ghost `Ptr` in the same position of the value |
| raw pointer | the PR 3059 fixtures use owner-derived raw pointers and reconstruct their bits with `raw_spec(m, root, lo, hi)`. A pass supporting raw pointers derived from references must carry the source loan’s ancestry through casts and offsets |
| content behind a raw pointer, `PPtr`, `PCell` | with the permission token of that memory: the token already carries the value, and the shadow of the value goes with it |

### Wrapper types, and the `&mut` prophecy does the rest

A reference becomes a wrapper that pairs it with its bits:

```rust
pub struct M<'a, T> { pub r: &'a mut T, pub p: Ptr }   // &'a mut T
pub struct S<'a, T> { pub r: &'a T,     pub p: Ptr }   // &'a T
```

The wrapper is an ordinary struct. It can be a field, an enum payload, the content of a
`Box`, an element of a `Vec`, or the pointee of another wrapper, to any depth. The bits
of a stored pointer are then part of the **value** of whatever holds it. Nothing else has
to be designed for nesting, because Verus already knows how to reason about values of
nested types.

The important case is a pointer stored or replaced **through another reference**.
Verus models `&mut T` as a current value and a final value (a prophecy), and gives the
final value back to the borrowed place when the reference is finished. With wrappers,
the "value" of a slot that holds a pointer includes that pointer's bits, so the prophecy
carries them:

```rust
let mut slot = M { r: &mut x, p: p1 };            // slot holds a pointer to x, bits p1
{
    let rr = M { r: &mut slot, p: prr };          // &mut &mut u8
    *rr.r.r = 5;                                  // **rr = 5: read slot via rr.p, write x via rr.r.p
    *rr.r = M { r: &mut y, p: p2 };               // *rr = &mut y: the stored pointer is replaced
}
assert(slot.p == p2);                             // proved: the owner sees the new pointer's bits
*slot.r = 6;                                      // checked with p2, in y's tree
```

No shadow memory, no map from places to bits, and no rule for "pointer written through
a pointer": the existing encoding of `&mut` does it. Measured (`nested/wrap_inst.rs`,
real references, checked by the installed Verus and by the verus#3059 build):

| case | program | result |
|---|---|---|
| w1 | reference stored in a struct, moved out, used | verifies |
| w2 | the program above: reference to a reference, write through, replace the stored pointer, use it from the owner | verifies, including `slot.p == p2` |
| w4 | reference in a struct in an `Option` in a `Box`, taken out, used | verifies |
| w3 | as w4, but the owner is written after the reference was stored (rustc accepts it through the lifetime hole of #25860) | rejected at the load of the stored reference |

`ensures false` added to w1, w2, w4 is rejected (3 of 3).

How the wrapper is introduced:

- **Prototype: in the source.** Each reference type is replaced by its wrapper,
  including in struct fields and type arguments. This is what the measured files do.
- **In the compiler (proposed).** A pass rewrites each reference type to a library wrapper
  datatype in VIR, before the lowering to SST, so that the back end is unchanged (option
  E2 in "Implementation proposal" below). The alternative (E1) puts the bits in the type
  encoding: Verus's `&mut T` already is a wrapper there, a `MutRef` value with two
  projections, and the bits would be a third; `&T` and `Box<T>` are encoded as `T` today
  and would need a sort of their own. vstd already has such a stop-gap for shared references,
  `raw_ptr::SharedReference<'a, T>`, introduced "to keep track of not just the `T` value
  but the pointer as well".

Two things the wrapper does not give by itself:

- **Content that changes through a shared reference** (`Cell`, `RefCell`, `PCell`): a
  shared reference's value is fixed in Verus, so the bits of a pointer stored in a cell
  cannot live in the value seen through `&`. They go with the cell's permission token,
  as the content does.
- **Raw pointers.** A raw pointer made from an allocation's owner needs no wrapper: its
  bits are a function of the allocation. That is the only kind the verus#3059 build
  accepts today. A raw pointer made from a reference carries that reference's bits, and
  needs a wrapper as a reference does.

### What is added to a program

| Program element | Added |
|---|---|
| function | one ghost parameter: the monitor state (`Tracked<&mut Mon>`). `w`, `t`, `l` are universally quantified |
| reference parameter | `enter_mut` / `enter_shr` at entry, `leave` at each return |
| `&mut *p`, `&*p`, a method call's receiver | `borrow_mut` / `borrow_shr` with the pointee type's cell layout |
| read or write of a place behind a pointer | `read` / `write` with the bytes accessed |
| loading a reference from a place | `read` of the place, then a borrow from the stored bits |
| function contract | the monitor state after the call as a function of the state before (derived from the callee's footprint: which arguments it accesses, in which order) |
| loop invariant | the state of `w` if it is a loan the loop uses; "a loan not created yet is `NotYet`" for the loans the loop creates |
| allocation, deallocation | `alloc`, `dealloc` |

With permission tokens (verus-lang/verus#3059) the token and the monitor check
different things, and both are kept: the token says the memory is allocated and
initialised and what it contains; the monitor says the pointer used for the access is
still allowed to make it. Today the second is delegated to rustc's borrow checker on the
token.

### What a caller needs from a contract

Take `fn id_mut(y: &mut u32) -> &mut u32 { *y = 1; y }`. The caller executes
`let r = id_mut(a); *r = 7;`. A postcondition saying that the value is `1` explains
the value returned by a read. To justify the write of `7`, the caller also needs two
facts about this particular `r`.

- **Where `r` came from and what it covers.** The verified body returns a reborrow
  of `y` covering the same `u32`. The result carries the ancestry bits of that child
  and the caller can identify its allocation and four-byte footprint. Other functions
  can return a field, a subslice, a static, or one of several inputs. Their contracts
  must describe the origin and view on each possible return path. A lifetime shared
  by an input and the result does not establish that origin.
- **What permissions are left.** For the same arbitrary `w,t,l` on entry and exit,
  the body enters the protected argument, writes through it, creates the returned
  child, and releases the argument’s protector. The precondition checks that sequence
  is legal. The postcondition describes the resulting monitor and the returned pointer.
  The caller applies `write` to that pointer in that state. C6 verifies the callee
  and caller separately. Its ghost fixture treats one `u32` as one logical location.
  C6 contract and caller (`evidence/tbmon/verus/calls.rs`)

There is now a compiler example for the shared case. In `fn forward(p: &u32) -> &u32 { p }`, Miri identifies two new loans on return. The return expression creates a child of the protected parameter, and the call expression creates a child of the returned reference. The callee checks the tag it returns and the state it leaves. The caller receives that checked contract from the compiled crate, creates the delivery loan and checks its subsequent `*r` using that loan. A provider with the same type that returns a static needs a different contract. Three callers have been checked after the provider source was removed. [Lowering rule](IMPLEMENTATION-DESIGN.md#instrumentation-of-a-function-body-with-reference-parameters) · Separate-compilation regression (`evidence/tbmon/modular/check_shared_return.py`)

The prepared `&pair.left` provider shows what a caller needs when the result covers only a field. Miri places the protected input across all 24 bytes of this record, including padding. The returned field and the loans created when the reference is copied on return cover bytes 8 through 11. The compiler verifies the tag and exit state for that four-byte range. A source-free client checks a read using the exported offset after confirming the provider’s type layout with its own rustc. [Field rule](IMPLEMENTATION-DESIGN.md#instrumentation-of-a-function-body-with-reference-parameters) · Source, Miri and native SST comparison (`evidence/tbmon/modular/check_field_return.py`)

The same rule applies to a shared result used for a read, a raw pointer loaded from
an output slot, or a mutable reference used for a write. A summary relates the incoming
and outgoing monitor, reports the view and ancestry of any escaping pointer, and states
which other storage and pointer metadata the callee preserves. If the callee only
changes one field, callers can reuse the established facts for disjoint storage. If
it may replace a pointer in that field, callers must use the outgoing pointer metadata.
The access precondition still depends on which operation the caller performs.

### What survives a loop

In B10c a pointer `p` denotes the owner’s byte and `r` is a mutable borrow of that
byte before the loop. The body writes through `p` and increments `i`. The first use
after the loop is a write through `r`. For `w` equal to `r`’s loan and `l` equal to
that byte, the invariant keeps two cases.

| At the loop head | Permission for `r` at `l` | Reason |
|---|---|---|
| `i == 0` | Reserved | The borrow has been created and the loop has performed no writes. |
| `i > 0` | Disabled | The first owner write disabled the loan. Further owner writes leave it disabled. |

The initial state establishes the first row. One iteration establishes the second
from either row. At exit, `n == 0` justifies the later write through `r`. Allowing
`n > 0` makes that write unverifiable, and the fixture also proves it is forbidden
whenever `n > 0`. Miri accepts `n = 0` and reports UB at the later write for `n = 3`.
The pointer denotes the same byte throughout. A bounds invariant alone would accept
both paths. B10c and its zero-iteration control (`evidence/tbmon/verus_tb/loops.rs`)

A loop invariant should retain the facts the next access needs. B10b keeps the shared
loan Frozen so the next read succeeds. B10d reassigns a mutable reference to a fresh
reborrow each iteration. Its invariant says every open watched loan lies on the current
pointer’s ancestry path and every watched loan on that path is Reserved or Active. It
also tracks freshness for the next iteration. These facts justify the write after the
loop for every `u8` iteration count. With a moving slice cursor the invariant must
add the cursor’s allocation, its offset as a function of the index, and the remaining
length needed for the next access. The verifier checks initialization, preservation
on each backedge, and that the invariant and each exit condition justify subsequent
uses. B10b and B10d (`evidence/tbmon/verus_tb/loops.rs`)

### Interior mutability in Verus

Verus rejects `Cell`, `RefCell`, `UnsafeCell` and the other standard cells. Its own
cells (`PCell`, `PPtr`) keep the content in a token, so the shadow of the content goes
in the token and is available to whoever holds the token, shared reference or not. The
monitor rules for cells (`Cel`, `ResIM`) are implemented and tested on ghost events;
they would apply as written if Verus accepted the standard cells.

### Where the pass runs in Verus

The pass must run on a representation that still has places, borrows and pointer
kinds. Verus's pipeline is: rustc HIR/THIR, then VIR (`vir::ast`), then simplified VIR,
then SST (`vir::sst`), then AIR. Looked at with the logs of a small program
(`--log vir-simple`, `--log vir-sst`, build of verus#3059):

| Source | Simplified VIR | SST |
|---|---|---|
| `let rm = &mut s.a;` | `BorrowMut (Place Field a (Place Local s))` | a fresh `tmp: MutRef`, `assume HasType`, `s.a := MutRefFuture(tmp)`, `rm := tmp` |
| `*rm = 3;` | assignment to `Place DerefMut (Place Local rm)` | assignment to `Loc(MutRefCurrent(rm))`, then `assume HasResolved` |
| `bump(&mut s.b)` | argument `TwoPhaseBorrowMut (Place Field b ..)` | the same value-level encoding as `&mut` |
| `*a = 20` (raw, with its token) | `Place DerefRaw (Place Local a) (Place Local m)`: the pointer and the token used | calls on the token |
| `let rs = &s.b;` | `ReadPlace (Place Field b ..)` with read kind `ImmutBor` and type `Ref u8`: the shared borrow is marked, as a kind of read | a copy of the value |
| `*rs`, `*bx` (shared reference, `Box`) | `ReadPlace (Place Local rs)`: the dereference is not a node | a copy |
| types | `Decorate Ref`, `Decorate Box`, `MutRef`, `Primitive Ptr`, `Decorate ConstPtr` | `MutRef`, `Primitive Ptr` remain; `Ref` and `Box` decorations are ignored by the encoding |

So:

- **SST is too late.** It is already value-level: a mutable borrow has become a prophecy
  value and two assignments, a shared borrow has become a copy, and there are no places
  apart from assignment destinations.
- **VIR after `resolution_inference` and before `ast_to_sst` is the layer.** It has
  `PlaceX` (`Local`, `Field`, `Index`, `DerefMut`, `DerefRaw`, `Temporary`), `BorrowMut`,
  `TwoPhaseBorrowMut`, `ImplicitReborrowOrSpecRead`, `ReadPlace` with move or copy, and
  the pointer kinds in the types. Temporaries are named and the points where a `&mut`
  dies (`has_resolved`) are known. Verus already runs passes of this kind there:
  `resolution_inference` (inserts the resolution assumptions), `place_preconditions`
  (field and bounds checks on places), `points_to` (finds the token for a raw
  dereference), `inv_masks` (the invariant mask).
- **Shared borrows are marked** (`ReadPlace` with kind `ImmutBor`; the other kinds are
  `Move`, `Copy`, `Unused`, `Spec`, `SpecAfterBorrow`).
- **What is erased is the dereference** of a shared reference or a `Box`: `*rs` is a read
  of `rs`. Every place node carries its type, so "this projection goes through a `Ref` or
  a `Box`" can be recovered from the `Ref` / `Box` decoration on the sub-place. I did not
  check this on nested places. Raw borrows (`&raw mut`) and reference-to-pointer
  casts are rejected today; when they are accepted they must be nodes too.

### Built in, not written by the user

The transformation threads a ghost parameter through every function, adds bits to
every pointer, and needs contracts and loop invariants about that ghost state. None of
it should appear in the source. It should behave like the ghost state Verus already
manages by itself: the prophecy of a `&mut` (`final`, `has_resolved`), the invariant
mask (`opens_invariants`), unwinding.

| Ghost item | How it appears to the user | How the pass provides it |
|---|---|---|
| the monitor state | not at all | an implicit proof-mode parameter of every exec function, added by the pass and flagged so that it is never shown |
| `w`, `t`, `l` | not at all | implicit ghost parameters, universally quantified |
| the two bits of a pointer | not at all | the wrapper datatype that the pass substitutes for the reference type |
| monitor events | not at all | inserted at borrows, place reads and writes, function entry and return |
| function contract on the monitor | an optional clause can specify accesses through arguments, e.g. `accesses(read *p, write *r)`, when the default is too coarse | the signature can suggest a summary. Check the access effects, returned origin and range against the body. Represent alternatives when several origins are possible |
| loop invariant on the monitor | nothing by default. Optional clause for the range of a pointer the loop moves | inferred from the loop body and what is live after it; the generator prototype does this for 13 loops, with a hint needed for 4 moving-pointer ranges |
| a failed check | an error in source terms: "this write through `r` is not allowed: `r` was invalidated by the write at line N" | the failing event's span, and the event that changed the watched loan's state |

Because the bits are in the wrapper, nested data needs no surface syntax either: a
`Vec<Option<&mut T>>` carries its bits wherever it goes.

What the user can still write, for the cases the defaults do not cover: the access
clause on a function, and an invariant about a pointer's range in a loop. Everything
else is derived.

### Surface syntax for the ghost state (proposed)

Design only: none of these builtins exist. Every quantity below is a field of the
monitor or pointer records the prototypes use today, except `loan`.

Principle:

- Surface types do not change. The user writes `&T`, `&mut T`, `*mut T`, `Box<T>`.
- In the IR each of them is a wrapper with one ghost field, the **tag**. The user never
  constructs or assigns it; only the inserted events do.
- Spec-only builtins read the ghost state, as `final(x)` reads a prophecy. They are
  erased and cannot be used in exec code.

The tag:

| Field | Meaning | In the prototypes |
|---|---|---|
| `below_watched` | the watched loan is this pointer's loan or an ancestor; "foreign" is its negation | yes (`under`) |
| `below_protector` | the same for the watched protector | yes (`under_t`) |
| `alloc`, `range`, `extent` | the allocation, the bytes designated, the allocation's bounds | yes |
| `loan` | the identity of this pointer's own loan (borrow site, loop counters, call frame) | no: the name is compared when the loan is created and then dropped. Proposed, so that an invariant can say "if the watched loan is this reference's loan, then ..." |

Builtins, level 1 (what a user normally writes; the watched loan and location are hidden):

| Builtin | Meaning |
|---|---|
| `readable(r)`, `writable(r)` | an access through `r` on its range is allowed now |
| `below(r, p)` | `r` was derived from `p` |
| `range(r)`, `disjoint(p, q)` | the bytes designated; no common byte |
| `accesses(read *p, write *r, ...)` | function clause: what the callee does through its arguments, in order |

Builtins, level 2 (the implicit state by name; for lemmas, hard invariants, an agent):

| Builtin | Meaning |
|---|---|
| `tag(r)` | the ghost field of a reference, a pointer or a `Box` |
| `foreign(r)` | `!tag(r).below_watched` |
| `loan(r)` | `tag(r).loan` |
| `monitor()` | the implicit monitor state; `old(monitor())` in a postcondition |
| `watched()`, `watched_loc()` | the watched loan and location |
| `loan_state()` | not created, open with a permission, or ended |
| `protector()`, `protector_did()` | the watched protector, and what was done through it (nothing, read, written) |

```rust
// Default: nothing written. Derived from the signature: accesses(write *r).
fn set(r: &mut u8, v: u8) { *r = v; }

// An explicit clause when the default is too coarse.
unsafe fn bump(r: &mut u8, p: *const u8) -> u8
    accesses(write *r, read *p)
{ *r = 1; *p }

// A returned reference: where it comes from and what it covers.
fn left(p: &mut Pair) -> (r: &mut u32)
    ensures below(r, p), range(r) == range(p).field(a)

// A loop that carries a reference (B10d): level 1, then level 2.
invariant
    writable(r),
    loan_state().is_open() ==> !foreign(r),     // every open watched loan is on r's path

// A lemma needs no new syntax: the monitor is an ordinary spec value.
proof fn lemma_own_write_keeps_active(m: Monitor, t: Tag)
    requires m.state == Open(Active), t.below_watched
    ensures after_write(m, t).state == Open(Active)
```

Lowering:

| Surface | VIR |
|---|---|
| `tag(r)` | projection of the wrapper's ghost field |
| `monitor()`, `old(monitor())` | the implicit parameter, post-state and pre-state |
| `readable`, `writable`, `below`, `disjoint` | library spec functions over tags and the monitor |
| `accesses(...)` | one new header variant, expanded to a `requires` and an `ensures` on the monitor |

Rules that keep it sound: the builtins are read-only (no user code, proof code included,
can assign the monitor or a tag), and a clause that mentions them is checked like any
other (a callee's `accesses` is proved against its body).

Not decided: whether level 2 is available everywhere or gated; the names; whether level 1
is enough for most loops (the 13 generated loop invariants are the test set and have not
been rewritten in this vocabulary).

### Implementation proposal, checked against the Verus source

Proposal: (1) give VIR functions a list of monitor ghost parameters, (2) represent
shared borrows so that they can carry monitor state, (3) insert the nodes that operate on
the ghost state and lower them to SST and AIR where existing constructs do not suffice,
(4) let users, or an agent, state monitor invariants.

Read in the source of the verus#3059 build (`vir/src/ast.rs`, `sst.rs`,
`rust_verify/src/verifier.rs`, `rust_to_vir_expr.rs`):

| Part | What exists | What it means |
|---|---|---|
| (1) parameters | `FunctionX.params` is a list of `ParamX { name, typ, mode, user_mut, unwrapped_info }`. A proof-mode `&mut` parameter is already supported and lowered (pre and post state) | The monitor can be an ordinary proof-mode `&mut Mon` parameter. A flag on `ParamX` ("implicit") is enough to keep it out of what the user sees and out of checks that compare with the Rust signature. A second list would have to be taught to every consumer of `params` |
| (2) shared borrows | `ReadPlace(place, ImmutBor)`, typed `Ref T` | No new node is needed to *find* shared borrows. What is needed is a place for the bits in the resulting value (below) |
| (3) events and contracts | every event and contract of the prototypes is a call to a library function with `requires`/`ensures` over a datatype, verified by stock Verus | No new SST or AIR construct is needed for the monitor itself. The events can be `Call` nodes to functions of a vstd module, inserted by the pass |
| (3) where the pass goes | `rust_to_vir`, then mode checking and resolution inference, then `ast_simplify::simplify_krate` (a crate-to-crate rewrite, `verifier.rs:2107`), then pruning, then `ast_to_sst` | A crate-to-crate pass next to `simplify_krate` sees typed places, borrows and the resolution nodes, and its output goes through the unchanged back end |
| (3) bits on references | `&mut T` is `TypX::MutRef` with projections `MutRefCurrent` / `MutRefFuture` (53 uses of the type in 21 files, 26 uses of the projection in 13 files). `&T` and `Box<T>` are decorations that the encoding ignores | Two ways, next table |
| (4) surface clauses | function and loop clauses are `HeaderExprX` variants (`Requires`, `Ensures`, `Invariant`, `InvariantExceptBreak`, `OpensInvariantMask`, `NoUnwind`, ...), produced by the `verus!` macro | A monitor clause is one more variant, handled like `OpensInvariantMask` |
| (4) writing VIR directly | VIR is serialisable (crate metadata), but there is no reader for a textual form; `--log vir` only prints | An agent cannot hand VIR to Verus today. Surface clauses are the practical input |
| other crates | imported crates, vstd included, arrive as VIR and are merged before `simplify_krate` | The pass can add the implicit parameter and a default contract to imported and external functions too |

Two ways to put the bits on references:

| | E1: in the type encoding | E2: elaborate to wrapper datatypes in VIR |
|---|---|---|
| What changes | `MutRef` gets a third projection; `Ref` and `Box` stop being ignored by the encoding | the pass rewrites `MutRef(T)` to a library datatype `M<T> { r: MutRef(T), p }`, `Ref T` to `S<T>`, `Box<T>` to `B<T>`, and every expression, pattern and specification that mentions them |
| SST, AIR, the SMT encoding | changed, in the core of the encoding | unchanged |
| Evidence | none | this is the form of `nested/wrap_inst.rs`, written by hand at source level: it verifies, and the `&mut` prophecy carries the bits of a replaced stored pointer |
| Main cost | every place that assumes "a `Box` or a `&` is its content" | a complete type-directed rewrite: user specifications (`*r == 5`, `old`, `final`), patterns, closures that capture references, the resolution nodes inserted earlier, and the signatures of imported functions |

E2 is the proposal with the back end left alone, which answers "lowered to SST and AIR in
case it cannot be expressed in existing VIR constructs": on the evidence so far, it can.

Open questions the source reading raised, none answered yet:

- **Calls through traits, closures and function values.** The callee is not known, so the
  implicit parameter needs a contract derived from the signature alone, and every
  implementation must meet it.
- **Functions without a body** (`assume_specification`, `external_body`) need an explicit
  trusted specification or a conservative summary of possible effects and origins.
- **What a user-facing invariant looks like.** The monitor quantifies over `w`, `t`, `l`,
  which the user should not see. `access_ok(mon, bits(r), write)` reads as "`r` may still
  be written" and is a candidate for a built-in predicate. The loop invariants of the
  prototypes need more than that (which loans can be open, which are not created yet);
  the clause vocabulary the generator infers for its 13 loops is the starting point, and
  it has not been turned into surface syntax.
- **An escape hatch for an agent**: a clause in which the implicit monitor state can be
  named directly, so that an invariant can be stated in the library's own terms and
  refined from Verus's error messages.
- **Resolution.** Resolution inference proposes sites for `HasResolved`. Before using a
  child’s final value at the parent, establish the resolution condition from the incoming
  monitor and the permitted accesses. Using the inferred assumption as its own proof
  would make this check circular. The general correspondence remains open.
- **Cost.** One more ghost parameter and its conditions in every exec function; solver
  time is unmeasured beyond small programs.

## 6. Realisation in MIR

MIR reasons about memory. So the shadow is shadow memory, and the monitor state is
global.

### Ghost state

| What | How |
|---|---|
| `l` | a global (allocation id, offset), nondeterministic, fixed at start |
| `w`, `t` | chosen lazily: at each retag, `if !chosen && nondet() { this tag is w; chosen = true }`. No tag names are needed |
| monitor state | a few global bytes |
| bits of a pointer held in a MIR local whose address is not taken | two ghost locals per pointer-typed local (or per pointer field of an aggregate local) |
| bits of a pointer stored in memory | **shadow memory**: two bits for every pointer-sized slot, addressed like the memory itself by (allocation, offset) |

### Why nesting costs nothing here

Shadow memory has the layout of memory. A struct in a `Box` in an enum in a `Vec` is
bytes at offsets, and the pointer stored at offset 24 has its bits at shadow offset 24.
`Sh(T)` of Section 4 is never computed as a type: it is "the shadow bytes of the bytes
of a `T`". Copying a value of any type copies its shadow bytes. A `RefCell` needs
nothing special for storage: its content is bytes of the allocation, and a write through
a shared reference writes those bytes and their shadow.

The MIR pass uses rustc’s type and target layout for these operations.

- **Computing an access footprint.** A field projection adds the field offset. An
  array projection adds the index times the element stride. A raw load or store
  uses the width of the accessed type. The current pointer offset and any dynamic
  size metadata enter the guard described in Section 2.
- **Retagging an aggregate.** When a value that contains references is retagged (a
  struct argument with a reference field), each reference inside is retagged. The walk
  over the fields follows the type, as Miri's does.
- **Cell layout.** A borrow event needs to know which bytes of the pointee are inside an
  `UnsafeCell`. This comes from the type's layout. It is a predicate on offsets; a
  fixed-width mask limits the size of the types that can be handled.

### Instrumentation points

| MIR | Added |
|---|---|
| function entry, for each argument that is or contains a reference or a `Box` | `enter_*`, protector recorded; at each `Return`, `leave` |
| `_x = &mut (*p).f`, `_x = &(*p).f` | `borrow_*` on the bytes of the place, bits of `_x` set |
| `_x = &raw mut (*p).f`, pointer casts, offsets | bits copied |
| `_x = copy/move (*p).f` of pointer type | Check the read through `p` and load the stored tag. Apply the retag specified by the MIR operation when materializing the reference. In pinned rustc a `Use` rvalue carries a `WithRetag` flag. |
| Copy of a frozen shared scalar reference, including a return | Create the child tag at the copy. At a function boundary, apply the checked return effect and retag delivery to the caller. The safe `forward` trace locates both creations. |
| `(*p).f = _y` of pointer type | `write` of the place through `p`; bits of `_y` stored to shadow memory |
| direct local or projected owner access, including `_x = value` after `_x` has been borrowed | compute the bytes of the place and emit `read` or `write` through its owner tag |
| any other read or write of `(*p).f` | validate the typed access range, then `read` / `write` through `p` |
| `_a = _b` for an aggregate, `copy_nonoverlapping`, `ptr::read`, `ptr::write`, `swap` | `read` of the source, `write` of the destination, shadow bytes copied with the data |
| `StorageDead`, `dealloc`, `drop` of a `Box` | `dealloc` |
| call to a function with a contract | the monitor globals and the shadow of what the callee may write are updated from the contract |
| loop with a contract | the shadow slots the loop may write are havoced with the rest of the loop's write set |
| pointer to integer, integer to pointer, `transmute` | the tag is marked exposed; the new pointer is a wildcard (Section 8) |

### The same thing in both hosts

| | Verus | MIR |
|---|---|---|
| model of data | values | memory |
| bits of a stored pointer | ghost component of the value | shadow memory at the same address |
| nesting | by wrapper datatypes: the bits are part of the value | by the memory layout |
| choice of `w`, `t` | universally quantified ghost parameters, named by site | lazy nondeterministic choice, no names |
| monitor state | ghost parameter threaded through functions | globals |
| content behind raw pointers | with the permission token | shadow memory |
| contracts | pre and post on the monitor parameter | the same, on the globals |
| who loads a stored reference's bits | the value is at hand | read from shadow memory at the load |

## 7. Two modes

- **Exact mode** follows Tree Borrows as Miri implements it (Sections 2 to 6). It is the
  mode for unsafe code and for comparing with Miri.
- **Mode S** is stricter, for safe code in Verus, where the goal is also to justify
  Verus's value model: a `&mut` is active from its creation, and a write through a
  stored `&mut` also counts as a write of the place that stores it. The second rule is
  not a Tree Borrows rule (in Section 3, `**rr = 5` only *reads* the slot). It is needed
  because, in Verus, the value of the slot includes the value of what the stored
  reference points to.

## 8. Not designed yet

| Topic | State |
|---|---|
| Exposed pointers (pointer to integer and back) | In Verus-verified code only allocation owners can be exposed, so an exposed pointer is treated as the owner's pointer. In general MIR a wildcard pointer may act as any exposed tag; the monitor has no rule for it |
| Which loads retag | Measured for a move out of a struct field (N1). Copies of shared references, loads through `ptr::read`, and aggregates were not measured; the instrumentation must follow rustc's retag pass and Miri's field walk exactly |
| Shadow of a type parameter in Verus without changing the compiler | The wrapper prototype handles concrete types. A generic function over `X` that stores values of `X` needs `Sh(X)` as a ghost type parameter |
| Shadow of content behind tokens | Stated in Section 5, not built |
| Threads, data races | Not covered |
| Reuse of an address by a later allocation | In `interior/tbim.rs` a location is now (allocation, address) and a pointer names its allocation. `verus_tb/tbfp.rs` and the safe-code library `tbs.rs` still use an address alone. No test exercises address reuse |
| Cost | Annotation counts exist for small programs only; no solver-time measurements on large ones |

### What would establish soundness beyond the fixtures?

First, relate the Lean full-tree semantics to an independent Tree Borrows semantics
for a named fragment and revision. One concrete obligation is that the cousin-only
protector-release rule used in the theorem and the Miri-style release rule agree on
the verdict for every reachable state in that fragment. Second, prove that lowering
each supported MIR operation emits the checks for its actual allocation, byte interval,
accessing tag and call effects. This includes direct owner stores. Third, prove that
summaries preserve those facts at calls and loop exits. For the Verus value encoding,
a separate proof must justify substituting a resolved reference’s final value. The
existing Lean value-agreement proof covers direct owner borrows at depth one. General
reborrows and calls remain open. Release rules (`evidence/tbmon/lean/ProtCheck.lean`) · Scope of the value proof (`evidence/tbmon/lean_safe/proof_c2/README.md`)

## 9. What is measured

| Claim | Evidence | Kind |
|---|---|---|
| In the modeled fragment, a rejected trace has a watched loan and byte witnessing rejection. With protectors the witness also includes a protected loan | `lean/` (`WL.reduction`, `WLP.reduction`) | proved in Lean, for the model without cells |
| The executable Lean model agreed with the pinned Miri on the recorded corpus | `miri_safe/`: 2,888 generated programs, 0 disagreements | tested |
| Exact mode, function contracts, loops, recursion | `verus_tb/`: 32 programs verify, 12 fail at the marked line, all as Miri | tested |
| Interior mutability rules (`Cel`, `ResIM`, lazy permissions, protector end) | `interior/`: 20 programs (`Cell`, `UnsafeCell`, `RefCell`), same verdict as Miri on each; with the rules removed all 20 are rejected | tested, ghost events written by hand |
| The monitor can be added in place to programs with raw pointers and tokens | `rawptr/`: 7 programs verified by the build of verus#3059 with tokens and monitor together | tested |
| The monitor does not depend on rustc's borrow checker | `rawptr/contrast.rs`: rust-lang/rust#160598 verifies in the verus#3059 build (`before == after`), returns 1 and 2 when run, is UB in Miri, and is rejected by the monitor | tested |
| In the verus#3059 fragment, raw pointer bits are a function of the allocation | probes of verus#3059 (`pr3059/`): `&raw mut *r` and `r as *mut T` are rejected | tested for those two forms; argued in general |
| Facts about nested pointers in Sections 3 and 4 (N1 to N5) | `nested/miri/`: 9 programs under Miri | Miri only. **The monitor has not been run on these 9 programs yet** |
| Wrapper types that pair a reference with its bits, nested, with bits carried by the `&mut` prophecy | `nested/wrap_inst.rs`: 3 programs verify, 1 stale stored reference is rejected at its load; `verus_safe/paired_safe.rs` (mode S, one level) | tested, real references, events written by hand |
| Mode S on safe code, and its generator | `verus_safe/`, `gen_safe/`, `lean_safe/` | tested; one inclusion theorem proved |
| Read coverage and bounds | `interior/tbim.rs` checks every access and borrow against the allocation extent: `rawptr/contrast.rs` C5 (read one past the end) is rejected, C5p verifies, and without the bounds term C5 verifies. `review_cases/`: the same read with the older library, with and without an explicit extent check, and PR 3059 `PointsTo` | tested on a one-byte allocation. `tbfp.rs` and the safe-code library do not have the check. General allocation and typed-view propagation is proposed |
| Partial overlap is equivalent to existence of a common byte | `review_cases/SpanOverlap.lean` | proved for half-open byte intervals with allocation identity; deriving those intervals from MIR remains open |
| Section 6 (MIR) | none of ours. The lazy choice of the watched tag and shadow memory for tags exist in Kani's aliasing work (model-checking/kani#5120), which I read but did not run | designed |
| Section 5, compiler encoding | The vanilla Verus candidate inserts checks in typed VIR. The nested call `let r = project(pair); *r` checks the provider contract and reads the result while the caller's argument protector is active. A separate permission-backed vector example follows an erased lender through `last().unwrap()` to the executable read. | Compiler and native SST tests for these operations. See nested shared calls (`evidence/tbmon/modular/check_shared_frame.py`), permission through an Option (`evidence/tbmon/modular/check_option_element.py`) and the [current implementation design](IMPLEMENTATION-DESIGN.md). |
| Section 5, which Verus layer has places and borrows | VIR and SST logs of one program with the verus#3059 build (`vir_probe/`), and the definitions of `PlaceX`, `ExprX`, `StmX` in the source | read and observed on one program |
| Section 5, implicit state, default contracts and inferred invariants | The compiler checks selected scalar and record call contracts and derives invariants for some scalar and reference loops. The separate generator (`gen_safe/`) supplies broader reference examples. | Tested per rule. Compiler coverage and outstanding families (`evidence/tbmon/corpus/README.md`). The theorem connecting a signature contract to every well-typed safe caller is open. |
