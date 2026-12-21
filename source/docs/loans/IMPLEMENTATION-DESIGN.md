# Loan checking for Verus: instrumentation design

Start with the [design decisions](src/decisions.md) for the implementation requirements and their regression cases.

**Implementation priority.** [Stage 2 of the roadmap](ROADMAP.md) focuses on modular verification of direct calls in Verus. The next step is the [contract language and tag-bearing VIR wrappers](LOAN-CONTRACTS.md). The function-pointer design below belongs to Stage 3.

## Why an applier needs a polymorphic contract

The hard part of adding function-pointer contracts to Verus shows up in a one-line function.

```rust
fn apply<'a>(f: fn(&u32) -> &u32, x: &'a u32) -> &'a u32 {
    f(x)
}
```

One callback returns x. Another returns a reference to an immutable static. Both have the same Rust type, and both might return a reference to the value 7. Yet a later write to x can invalidate the first result while leaving the second untouched. How can we verify `apply` once and still let its callers use that distinction?

**The contract of the applier must be polymorphic in the callback's contract to preserve that precision.** Verify `apply` once for an abstract contract K. At each call site, instantiate K with the contract carried by the actual function pointer. If the caller selected the pointer conditionally, K can retain the saved selector. A fixed contract allowing either origin is sound for these two callbacks, but loses the information needed to justify the write in the static case.

K includes the callback's lifetime and permission requirements, its value guarantees, and the joint effect on the loan monitor, protectors and returned tag. The wrapper also performs operations of its own. Its contract describes their composition in execution order.

```text
apply(K) = enter apply  ;  invoke f under K  ;  return from apply
```

For each fixed watch, entry must establish K's preconditions after any argument retags and protector creation. Every outcome K permits must then support the wrapper's remaining operations, including protector release and delivery of the result. Thread the same watch and the evolving monitor through all three steps. This is why forwarding the ordinary value postcondition alone is insufficient.

## The contract travels with the function pointer

**Design rule (requirements 1, 2, 6–10 and 23).** A function pointer carries a logical callable contract through coercions, assignments, storage, arguments and returns. Verus tracks this information in the proof. The runtime pointer representation stays unchanged. Specialized callback rules implement the same `call_requires` and `call_ensures` semantics as other callables. A specialized rule must justify every guarantee it supplies to a caller.

**At each assignment, first ask whether the destination already imposes a contract.** A Rust function signature alone can leave the logical contract open.

| Situation | Compiler obligation |
|---|---|
| Destination open to inference | Propagate the source contract with the value. For a function item, start with its proved contract. Map binders and actual paths, retaining any undischarged lifetime requirements as typed call preconditions. |
| Destination already constrained | Prove that the source refines the destination. This includes an annotated slot, a formal parameter or return interface, and an unrestricted boundary with a required default contract. |
| Different values reach the same use | Merge the incoming contracts as described below, or check each incoming value against a supplied annotation. |
| Invocation | Instantiate the carried contract and prove all requirements for this call before using its guarantees. Repeat at every invocation, including calls whose result is discarded. |

For a source S and destination D, prove `Pre_D ⇒ Pre_S` and `Pre_D ∧ Post_S ⇒ Post_D` under the same binder substitution, input and watch. An inferred local may carry a different contract after reassignment. A declared storage contract applies to every write. Reject a conversion if a required condition can neither be proved nor carried across the boundary.

**At a join, preserve the choice made when the pointer was selected.** For `f = if c { a } else { b }`, let k be the saved value of c. With both contracts expressed over the same inputs and outputs, use

```text
Pre_f  = (k ⇒ Pre_a) ∧ (¬k ⇒ Pre_b)
Post_f = (k ∧ Post_a) ∨ (¬k ∧ Post_b)
```

When the choice is genuinely unknown, a conservative contract is `Pre_a ∧ Pre_b` and `Post_a ∨ Post_b`. Each disjunct constrains a whole outcome, including the ordinary result, its proved origin, the outgoing monitor, stores and tracked resources. Discarding a result leaves its effects in force. A lifetime condition alone cannot establish origin. If inference cannot represent the join, request a common contract and check both incoming assignments against it.

If a required effect is unavailable, report incomplete loan verification.

## Scope and history

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

Draft 5, with compiler findings through December 17, 2026. A rule marked **(open)** is not settled. A rule marked **(untested)** is settled
but has no run behind it. Background and measurements: `INSTRUMENTATION-DESIGN.md`.
Evidence index at the end.

For function-pointer contracts and demonic loan monitoring, the 25 requirements and their acceptance procedure govern implementation and review. The first native claim is limited to known target sets with independently proved providers and checked conversions. The safe-client theorem remains open. [FPC/DLM requirements](FPC-DLM-REQUIREMENTS.md)

## Motivation

Verus today has these limitations:

* it trusts rustc's borrow checker: a program that rustc accepts by mistake is verified,
  and Verus can prove a result the compiled program does not give (rust-lang/rust#25860,
  #160598);
* in normal verification, a rustc borrow-check error stops the proof even when Verus
  has already built VIR for the function;
* raw pointers are checked through permission tokens (verus-lang/verus#3059), whose
  discipline is again enforced by rustc's borrow checker on the token;
* nothing checks Tree Borrows, the aliasing rules that unsafe code must respect.

This design adds ghost code that checks the aliasing rules themselves:

* each read, write and borrow is preceded by a ghost call whose precondition is the Tree
  Borrows rule for that access;
* the ghost state is one small record, not a tree, so contracts and loop invariants about
  it stay small;
* the compiler inserts the ghost code. For a public safe API, the goal is to derive
  the guarantees available to any safe caller from its Rust type. A Verus proof that
  uses a particular field, access order or loop cursor can need a stronger contract
  or an invariant from the author;
* the inserted checks can use path conditions and values. The aim is to justify ownership and aliasing independently. The current compiler still relies on upstream resolution for functional uses of `final`.

Current limitations:

* the opt-in `--check-loans` pass on upstream revision `3c691b2` checks selected tracked resources and physical accesses through scalar locals, record fields, arrays and slices. The December 17 concrete-method build matches the native SST event sequence for 12 of 83 gallery inputs. Eleven also verify at the default solver limit. The twelfth, `nested_bump`, verifies with `--rlimit 40` after the compiler retains the two distinct allocation sites in both loop invariants. Fifteen inputs match part of the timeline and 56 await lowering or comparison. Each case records the proof verdict separately from its event sequence. Corpus runner (`evidence/tbmon/corpus/README.md`)
* for threads, the native pass checks selected by-value transfers of tracked permissions. A global physical loan monitor for conflicting accesses across threads and a soundness proof over thread schedules remain open. Pointers made from integers and the general standard cell types also remain open;
* the span of a pointer that a loop moves must be stated by the author;
* The real basic lock (4 functions), FIFO (18), reader-writer lock module (24), and enclosing cuckoo table (51 including that module) verified with rustc lifetime checking disabled. Verus supplies their existing protocol and invariant rules. The individual checks at token transfers and in clients with actual threads are described under GR9. Original examples (`evidence/tbmon/runs/2026-12-17-guard-contracts/resources/results.json`) · Thread clients (`evidence/tbmon/concurrent/check_threads.py`)

## Goals

Derived from the discussion with Travis Hance. Each goal has a status and the section
that treats it.

| # | Goal | Status | Section |
|---|---|---|---|
| G1 | **Do not trust rustc's borrow checker for exec code.** A program that rustc accepts by mistake is rejected (rust-lang/rust#25860, #160598) | shown on hand-instrumented programs. With function-pointer support ported, rules FP1 to FP8 carry the rust#25860 condition with the pointer: Verus with rustc rejects the misuse inside the forwarder, and the monitor alone rejects it at the stale read or fails closed at the call (worktree, uncommitted) | Usage example; Relation to rustc; [Function-pointer coercions](#function-pointer-coercions-rule-fp) |
| G2 | **Accept correct programs that rustc rejects**, because the checks are path- and value-sensitive | shown for verification with `verus --no-lifetime` plus the monitor; compilation still runs rustc's borrow checker and refuses them | Relation to rustc |
| G3 | **Modular verification.** A callee proves its monitor contract for every admitted entry state | the compiler checks shared and mutable scalar callees, including repeated reads or writes. Source-free clients use exported scalar effects and body-proved effects for fixed shared and mutable field returns. For supported shared and mutable results, authors can also export a checked spatial postcondition. The [worked example](#a-public-postcondition-on-the-returned-span) shows where the provider proves it and how the client obtains it. An isolated caller can create a fresh reborrow and protector on every iteration of `bump_n`. The pass also proves the range and permission of a loop-carried reference selected from known local places. Recursive effects and loop-carried references of unknown origin remain open | Function contracts on the monitor, Loops |
| G4 | **Signature contracts.** Derive the Tree Borrows guarantees of each public function type. A verified safe API must establish those guarantees for every input its type admits | four hand-instrumented bodies satisfy one shared `Pair` contract. The generator proposes contracts for a subset of safe code. Derivation for arbitrary signatures is open | Modularity |
| G5 | **Safe APIs.** An ordinary, well-typed safe Rust client can use a verified API without running Verus on the client | **open.** We need to show that safe typing establishes the call precondition and that the postcondition preserves every use the client's typing permits | Modularity |
| G6 | **Verified callers may rely on more than the signature**, with a stronger hand-written postcondition (which field is returned, the order of the callee's accesses) | the physical gallery has examples requiring a more precise field or ordered-access guarantee. The candidate also reports missing dependencies for some well-typed tracked or mixed-mode callers | Modularity |
| G7 | **Ghost resources without rustc.** The move and lifetime discipline of tracked tokens (permissions, lock and reader tokens, state-machine tokens) is checked by the monitor: a move consumes, a tracked borrow is a loan, passing a tracked reference to a proof function is a use, a spec mention is not | the candidate checks the tracked reductions with rustc lifetime checking disabled for those verification tests | Ghost resources |
| G8 | **Concurrency primitives built from ghost tokens** (basic lock, reader-writer lock, FIFO). Verus proves the protocol and the monitor checks the token at each supported use | the examples verify with rustc lifetime checking disabled. The checker also tracks selected moves into real threads, including a child that only reads through its token. Atomic specifications and invariant opening are trusted boundaries for the loan check. Soundness for arbitrary schedules remains open | Ghost resources, GR9 |
| G9 | **Exec references tied to ghost borrows** (`PCell::borrow`, `PPtr::borrow`, `ptr_ref2`) are checked in both worlds | the candidate rejects the expired permission at the executable `PCell` read. The physical-only control is from the hand-instrumented suite. Full physical and ghost coverage remains open | Ghost resources, rule GR10 |
| G10 | **Keep Verus's back end unchanged.** The pass is VIR to VIR; SST, AIR and VC generation are as today | Lean checks emitted scalar operations, the tracked `release` call, the location of a repeated move, byte bounds, freshness and the equivalence between span overlap and a common watched byte. Interpreting a complete physical frame remains open | Lowering to SST |

## Overview

### What is checked

Tree Borrows gives each allocation a tree of loans and, for each byte, a permission per
loan. An access is undefined behaviour when the loan of the pointer used, or one of its
ancestors, forbids it at an accessed byte.

One run of the ghost code watches a single case, chosen arbitrarily and fixed for the run:

⟨w, t, l⟩

* `w`: one loan;
* `t`: one protected function argument (needed for the access made when a protector ends);
* `l`: one location, in the allocation of `w`.

The ghost state is the **monitor**: the permission of `w` at `l`, plus a few bits. Each
pointer carries a **tag**: is `w` on its path, is `t` on its path, which locations it
designates, and the extent of its allocation.

For a covered body, the generated loan obligations quantify over the watch choice. At a modular call they apply to every incoming monitor and tag satisfying the checked entry condition. During implementation a function can verify its ordinary Verus contract while its physical coverage report still says `unsupported_body`. Count a case as covered only when the relevant operations have checked obligations.

To see why a single watched byte suffices for **overlap**, consider reads of bytes `0,4)` and `[3,8)` in one allocation. Watching byte 3 detects both. Moving the second read to `[4,8)` leaves no byte that detects both. The same numeric offsets in different allocations also have no common watch. Lean checks this for arbitrary allocation identities and integer endpoints using the compiler's SST for `hits`. A common watch exists exactly when the allocations agree and the larger start is strictly below the smaller end. The rule includes empty spans. A separate obligation checks whether the whole access fits inside its allocation. Correctly computing the span for each Rust operation and updating its permission are additional obligations. [Theorems (`evidence/tbmon/corpus/sst/Footprint.lean`) · Upper-endpoint control (`evidence/tbmon/corpus/sst/footprint_import.py`)

### Signature extension

Every exec function gets two kinds of implicit ghost parameter: the name of the loan each
reference parameter receives at entry, and the monitor. Pointer values carry their own
tags. The VIR form is in "VIR extensions". For proof functions that use tracked
resources, the monitor contract must also describe those uses (see "Ghost resources").

## Usage example

```rust
fn pick(c: bool) -> (res: u32)
    ensures res == (if c { 1u32 } else { 2u32 }),
{
    let mut x = 0u32;
    let r = &mut x;
    if c  { x = 1; }
    if !c { *r = 2; }
    x
}
```

* The author writes exactly this. No annotation about loans.
* rustc rejects it (E0506). It is correct: the owner is written only when `c` holds, the
  reference is used only when it does not.
* With the ghost code added, Verus verifies it, postcondition included.
* If `*r = 2` is moved out of the `if`, Verus rejects the program at that line. Miri
  reports undefined behaviour there when `c` holds. Verus without the ghost code proves
  `c ==> res == 1`; the compiled program returns 2.

`evidence/tbmon/beyond/inplace.rs` uses a trusted helper for the borrow.
`inplace_nolifetime.rs` writes `let r = &mut x` directly. The verification and
compilation results for that version appear under “Relation to rustc's borrow checker”.

## Front-end updates

The proposed vocabulary lives in `vstd::loans`. Its eventual inputs include Rust references, boxes and raw pointers. The candidate has started implementing the vocabulary for named references.

For example, an author can write the following assertion with `--check-loans`. For arbitrary in-bounds `i` and `j`, Verus proves it even when every element holds the same integer.

```rust
let a = &x[i];
let b = &x[j];
assert(loans::disjoint(a, b) == (i != j));
```

At the assertion, the VIR pass resolves each argument to its Rust binding and the tag that binding currently carries. An implicit shared reborrow of a named reference observes its referent. Taking the address of the reference slot would designate different storage. The emitted SST applies `span_of_tag` to the corresponding shadow local. The result contains only allocation, start and exclusive end. The SMT value of `*a` has no bearing on that interval. Different allocations are disjoint. Within one allocation either interval can be empty, and two nonempty intervals must share a byte to overlap. Bounds and access permission have their own obligations. Indexed source and zero-width lemma (`evidence/tbmon/modular/span_array.rs`) · [Compiler lowering](../../vir/src/loan_check/surface.rs)

If an immutable binding holds a direct borrow of a known local, an isolated loop can lose the equality between their spans even when both tags survive. The compiler adds this equality as an invariant and Verus checks it at entry and the backedge. A slot that can be rebound needs its own path-dependent invariant. In the cursor regression it selects between two identically valued locals. The wrong selector fails at loop entry. The compiler’s indexed-array predicate also has an independent theorem. `SpanDisjoint.no_common_watch` proves from native SST that `disjoint` holds exactly when no allocation and byte hits both intervals. Deleting the empty-interval clause breaks the case of an empty span strictly inside another span. Cursor and indexed results (`evidence/tbmon/modular/check_surface_spans.py`) · Lean proof (`evidence/tbmon/modular/SpanDisjoint.lean`)

For a named reference `r`, the compiler lowers a positive `readable(r)` or `writable(r)` clause to `access_ok(m, tag(r), write)` using its current monitor and the requested access kind. The clause introduces no access or state change. `assert(readable(r) && writable(r))` verifies for a mutable scalar. A claim that its frozen shared neighbor permits a write fails at the assertion. The checker accepts positive conjuncts in assertions and loop invariants and diagnoses negation, disjunction and use as an implication premise. These connectives can otherwise conflate permission for the current watch with permission for every watch. The first grammar also rejects an implication with an ordinary Boolean guard and a permission as its consequent. For an assertion, placing the clause inside the corresponding program branch works today. A conditional loop invariant needs a rule that verifies the guard is independent of the watch. Programs and emitted checks (`evidence/tbmon/modular/check_surface_permissions.py`)

For `assert(below(child, parent))`, compare the allocation and test the ancestry bits in this order. If the parent descends from the watched loan, the child must descend from it too. Apply the same implication to the watched protector. Checking every choice includes the parent's own loan. That choice distinguishes a child from a sibling or an ancestor. In the copy regression, `grandchild` derives from `child`, which derives from `parent`. The assertion in the reverse direction fails even though both references designate the same bytes. `SurfaceAncestry.every_watch` checks the exported predicate in Lean. It assumes each bit faithfully records ancestry for that watch and that ancestry is reflexive and transitive. The theorem establishes what the clause means under that premise. Proving every compiler event maintains the premise is further work. Source and direction controls (`evidence/tbmon/modular/check_surface_ancestry.py`) · Independent theorem (`evidence/tbmon/modular/SurfaceAncestry.lean`)

The bounds check applies even when the watch lies outside the current access. From the native SST for `access_ok` and `dealloc_ok`, Lean proves that an out-of-range span returns false for any incoming monitor and tag ancestry. For `borrow_ok`, no such span can yield true. The mutation removes the first bounds test. With the monitor watching byte 3 of an eight-byte allocation, the altered guard admits a read and a write of `7,9)`. The actual guard rejects both. A read of `[7,8)` succeeds under the same watch. Generating the correct span for an arbitrary Rust pointer expression remains a distinct compiler obligation. [Guard theorems (`evidence/tbmon/modular/AccessBounds.lean`) · Mutation and neighbor (`evidence/tbmon/modular/check_access_bounds.py`)

A flag-disabled use, a direct observation in a standalone spec function, or a reference without a usable tag gets a diagnostic. A closure that captures a reference and observes its span later needs the tag at its own observation point. Lowering a surviving surface call as an ordinary spec function would equate the spans of distinct, equal-valued referents. In executable bodies the compiler binds an observation to the tag at the assertion or loop invariant. In a supported public `ensures`, the compiler binds a shared `span(p)` or a mutable `span(old(p))` to the incoming argument tag and `span(r)` to the returned reference tag. An ordinary spec function can accept these two `Span` values, including when its definition is private to the provider. Public preconditions and permission predicates still need binding rules. [Public contract rule](#a-public-postcondition-on-the-returned-span) · Body observations (`evidence/tbmon/modular/span_client.rs`)

| Function | Type | Meaning, on the full borrow tree |
|---|---|---|
| `loans::span(r)` | `Span` | the allocation of `r` and the locations it designates |
| `loans::disjoint(p,q)` | `bool` | no byte belongs to both referents |
| `loans::extent(r)` | `Span` | the whole allocation of `r` |
| `loans::below(r, p)` | clause | the loan of `r` is the loan of `p` or a descendant. Per watch it is `tag(p).under ==> tag(r).under`, and the same for the protector bit; two bits per pointer cannot define it as an unrestricted Boolean |
| `loans::readable(r)`, `loans::writable(r)` | clause | the access through `r` on `span(r)` is allowed: every loan on the path of `r` permits it, **and** it ends no protected loan elsewhere that has accessed those locations. Per watch this is the library's `access_ok`, which has both parts |
| `loans::state()` | `Monitor` | the current state of the watch |
| `loans::tag(r)` | `Tag` | the tag of `r` |

Rules:

* they appear only in `requires`, `ensures`, `invariant`, `assert` and proof code;
* treat `readable`, `writable` and `below` as universal clauses. Apply the [two directions of the admission rule](src/06-verus/surface.md#which-formulas-survive-a-change-of-watch) before introducing a connective or binder;
* the author cannot assign the monitor or a tag. Keep watch-dependent projections inside checked local relations;
* the current checker accepts positive conjuncts in checked assertions and loop invariants. Implement exported clauses and shared guards as specified in [Stage 2](LOAN-CONTRACTS.md).

The proposed gallery view asks the author to give the origin of a moving slice cursor:

```rust
while s.len() > 0
    invariant
        loans::span(s) == loans::span(v).elems(v.len() - s@.len(), v.len()),
```

Five of the 83 gallery inputs contain this hint, including one that calls the hinted function. The annotation poses two distinct implementation problems.

1. **Interpret element indices.** Recognize the resolved vstd method on `span(r)` while typed VIR still carries the referent of `r`. For a named array or slice with a known tag, read its allocation and base byte offset, the array constant or dynamic slice length, and the element width. Translate `[a,b)` into `[lo + a*width, lo + b*width)` in the same allocation. The domain is `0 <= a <= b <= length`. The native proof term uses an unspecified result outside this domain. A zero-byte stride still requires both index bounds. `extent(r)` reads the allocation limits already present on the tag. Neither observation inserts an access. A saved plain `Span` holds only byte geometry. A saved element view needs its length and stride as well. [VIR lowering](../../vir/src/loan_check/physical.rs) · [Spec operations](../../vstd/loans.rs)
2. **Prove how the cursor moves.** At the call to `split_at_mut(k)`, bind both returned tags to the same source allocation and split the source range at `lo + k*width`. Carry the right tag into `s = b` and prove the user invariant again at the backedge. This needs fresh reborrow identities at each call. For a cursor created by `v.as_mut_slice()`, capture the initial buffer view while that slice is available. `span(&v)` would observe the vector header. A direct call to the executable `v.as_slice()` in an invariant fails Verus mode checking. The two vector gallery inputs currently spell the base as `span(v)`, which rustc rejects. Author programs (`evidence/tbmon/gallery/AuthorInputs.lean`) · [User examples](VERUS-LOANS-USER-GUIDE.md#carry-a-moving-slice-through-a-loop)

Incoming slice tags also need the length carried by the Rust value. An unconstrained ghost upper bound allowed ordinary source assertions to see a slice whose byte length disagreed with its metadata. Build the incoming tag with `hi = lo + count*width` while preserving the arbitrary base, allocation, extent and ancestry bits. The vstd lemma `slice_parent_preserves_input` states that this transformation preserves every parent already satisfying the incoming size equality. The permission and freshness obligations keep their own entry condition. An author's ordinary assertion receives no assumption about either. [Entry rule and lemma](../../vstd/loans.rs)

For the next cursor test, start with six `u32` elements at byte offset 8 in an allocation. The starting slice spans `[8,32)`. After `split_at_mut(1)` the head spans `[8,12)` and the suffix spans `[12,32)`. The assignment `s = b` installs the suffix tag and its length of five. At the next loop head the same invariant must establish `[12,32)`. A one-element error in the asserted start should fail at that backedge. The geometry accounts for the write to the head. Its aliasing obligation still requires permission through the head's loan on the accessed bytes. For a zero-sized element both byte intervals are empty, while the returned lengths are still one and five.

**(open)** Whether this vocabulary states the 13 generated loop invariants and the
exact-mode contracts. They have not been rewritten in it.

## Ghost representations

Use the existing ghost `loans::Ptr` for the wrapper field. The [span, extent and slice metadata rules](LOAN-CONTRACTS.md#span-extent-and-slice-metadata) govern construction, projections and call boundaries. The sketch below shows the fields of that record.

```rust
pub tracked struct Monitor {
    w: Loan, t: Loan,            // the watched loan and protector
    la: Loan, l: int,            // the watched location: allocation, address
    ws: W,                       // NotYet | Open(permission) | Ended
    wacc: bool,                  // was l accessed through w
    wprot: bool,                 // is w protected
    ta: TA,                      // done at l through t: Nothing | Read | Written
    tmade: bool, tprot: bool, tabove: bool, tcell: bool,
}

pub ghost struct Ptr {
    tag: Loan,               // dynamic loan identity
    under: bool,                 // is w on my path
    under_t: bool,               // is t on my path
    alloc: Loan,                 // my allocation
    lo: int, hi: int,            // the locations I designate
    alo: int, ahi: int,          // the extent of my allocation
}
```

| Library function | Requires | Effect |
|---|---|---|
| `alloc(name, lo, hi)` | `name` is new | a new tree; its owner is active |
| `borrow_mut(p, name, ty)`, `borrow_shr(p, name, ty)` | `p` in bounds; a read through `p` is allowed (not for a cell permission) | a new loan below `p`; the result tag has `p`'s bits, or-ed with `name == w`, `name == t` |
| `enter_mut(p, name, ty)`, `enter_shr(p, name, ty)` | as a borrow | the same, protected |
| `leave(name, y)` | the access made when the protector ends is allowed | the protector ends |
| `read(p)`, `write(p)` | `p` in bounds; if `l` is designated by `p`, the access is allowed for `w` | the permission of `w` at `l` |
| `dealloc(p)` | a write is allowed; no protected loan accessed `l` | every loan of the allocation ends |
| `part(p, a, b)` | | the tag of a field or element: same bits, narrower locations |

* **A1. Width of an access.** A read, a write or a borrow of a place of type `T` designates
  exactly the locations of a `T`: its size in bytes from rustc's layout, or its number of
  logical slots in the older safe-code model. The whole span must fit in its allocation for every watch choice. A genuine zero-sized type can have an empty span. Replacing the span of a nonempty type with an empty one would omit permission checks. The hand-written library lets its caller choose the range. The compiler now obtains the spans of scalar fields, fixed arrays and nested fields of supported local structs from their types and rustc layout. Source and native layout checks (`evidence/tbmon/corpus/record_layout.py`)

`ty` says which bytes of the pointee are inside an `UnsafeCell`. A location is a byte when
permission tokens give a layout, a logical slot (one per scalar) in safe code.

## VIR extensions

*Step 1 of the review.* VIR syntax below is the one `--log vir` prints.

### Types

Today only `&mut T` has a representation of its own in VIR. Every pointer type gets one,
and each carries a ghost tag.

| Rust | VIR today | VIR proposed | Projections (`UnaryOp`) |
|---|---|---|---|
| `&mut T` | `(Typ MutRef T)` | unchanged | `MutRefCurrent`, `MutRefFuture`, **`PtrTag`** |
| `&T` | `(Typ Decorate (TypDecoration Ref) None T)`, encoded as `T` | **`(Typ SharedRef T)`** | **`SharedRefValue`**, **`PtrTag`** |
| `Box<T>` | `(Typ Decorate (TypDecoration Box) .. T)`, encoded as `T` | **`(Typ BoxPtr T)`** | **`BoxValue`**, **`PtrTag`** |
| `*mut T` | `(Typ Primitive (Primitive Ptr) (T))` | unchanged | the existing view (address, provenance, metadata), **`PtrTag`** |
| `*const T` | `ConstPtr` decoration on the above | unchanged | the same |

`PtrTag` exposes an opaque `Tag` backed by the ghost `loans::Ptr`. Both raw pointer kinds keep their underlying VIR pointer and metadata inside the tagged wrapper.

* **T1. Ghost.** The tag is erased. Exec code cannot read it. Spec code reads it only
  through `loans::tag(r)`, which becomes `PtrTag`.
* **T2. Spec code is unchanged.** Where a `T` is expected and a `SharedRef T` or `BoxPtr T`
  is given, `SharedRefValue` or `BoxValue` is inserted, as `MutRefCurrent` is for `*r`
  today.
* **T3. Only the pass builds tags.** A pointer value comes from a borrow, a cast or offset
  of a pointer, a call, or a read of a place that holds one. The pass supplies the tag in
  each case (Section "VIR function instrumentation").
* **T4. Nesting needs no rule.** `Vec<SharedRef T>`, a struct field of type `SharedRef T`,
  `MutRef (SharedRef T)` are ordinary types. The current and future values of an outer
  `MutRef` include the tags of the pointers stored in its pointee, so a pointer replaced
  through the outer reference reaches the owner with its tag. Checked by hand in source:
  `evidence/tbmon/nested/wrap_inst.rs`.
* **T5. Lowering.** At the end of the pass the wrappers become library datatypes, and
  the projections become field accesses. SST and AIR are unchanged.

```
(Typ SharedRef T)                      -->  (Typ Datatype loans::S (T))      ; { value: T, tag: Ptr }
(Typ MutRef T)      with a tag         -->  (Typ Datatype loans::M (T))      ; { r: (Typ MutRef T), tag: Ptr }
(Typ BoxPtr T)                         -->  (Typ Datatype loans::B (T))      ; { value: T, tag: Ptr }
(Typ Primitive Ptr (T))  with a tag    -->  (Typ Datatype loans::P (T))      ; { ptr: (Typ Primitive Ptr (T)), tag: Ptr }
```

* **T6. Two equalities.**
  * *Source equality* is what `==` means in a specification. It ignores tags, so a
    specification means what it means today. On a type that contains a pointer, the pass
    rewrites `a == b` to compare the tag-free views of `a` and `b`. The view is derived
    from the type: the value of a `SharedRef` or `BoxPtr`, the current and future values
    of a `MutRef`, the existing view of a raw pointer, and field by field for a datatype.
  * Exec `==` is the user's `PartialEq`. Tags are erased, so it cannot observe them; its
    specification is stated with source equality.
  * Use `below` for ancestry and `span` or `extent` for geometry. Reject public equality
    on opaque tags because the underlying record includes watch-dependent bits.
  * **(open)** Inside generic code, `==` at a type parameter is the solver's equality on
    the whole value. When the parameter is instantiated with a pointer type it compares
    tags. It is still a congruence, so generic lemmas stay true, but a caller who must
    prove `a == b` at such an instantiation has to prove the tags equal. Needs a
    prototype on `Vec` of references before the rule is fixed.

### Nodes

| Purpose | Today | Proposed |
|---|---|---|
| mutable borrow | `(BorrowMut place)`, `(TwoPhaseBorrowMut place)` | unchanged |
| shared borrow | `(ReadPlace place (ReadKind ImmutBor))`, typed with the `Ref` decoration | **`(BorrowShared place)`**, typed `(Typ SharedRef T)` |
| place behind `&mut` | `(Place DerefMut p)` | unchanged |
| place behind `&`, behind a `Box` | implicit in upstream VIR | the candidate emits `DerefValue(Shared, target_type, place)` or `DerefValue(Box, target_type, place)` |
| place behind a raw pointer | vanilla Verus supports permissioned raw-pointer library operations. Some fixtures use the PR #3059 frontend | preserve the pointer, permission and accessed type for the bounds and access checks |
| the tag of a pointer | none | **`(Unary PtrTag e)`**, spec only |
| implicit parameter | none | **`:implicit true`** on `Param` |

* **N1.** Preserve the identity and place of each shared borrow through mode checking. The current pass identifies it by the resolved `ImmutBor` kind on `ReadPlace` and builds the child tag from that place. This works for the explicit and implicit shared borrows in the scalar tests. A future wrapper representation can introduce a dedicated expression node if it needs to construct the tag and value together. [Borrow and argument lowering](../../vir/src/loan_check/physical.rs)
* **N2.** Preserve each explicit or implicit shared and box dereference at Rust-to-VIR lowering. The candidate uses one place node with a kind and the target type of that particular dereference. Passing `x: &&u32` through needs zero projections. Reading `**x` needs two, with targets `&u32` and `u32` in evaluation order. The check also covers the implicit dereference in `x.field`. Visit declaration initializers as well as `ReadPlace` expressions. In `let value = *r`, the read can be represented by the initializer place itself. VIR regression (`evidence/tbmon/corpus/lifetimes/check_places.py`)
* **N3.** Retain the box projection wherever it occurs. The compiler can preserve this operation before implementing the separate allocation, provenance and ownership rules for `Box::into_raw` and `Box::from_raw`.

### Signature extension

```
(Function :name f :mode Exec
  :params (
    (Param :name y :typ (Typ MutRef T) :mode Exec)
    (Param :name s :typ (Typ SharedRef U) :mode Exec)))
----
(Function :name f :mode Exec
  :params (
    (Param :name y :typ (Typ MutRef T) :mode Exec)            ; carries the caller's tag
    (Param :name s :typ (Typ SharedRef U) :mode Exec)         ; carries the caller's tag
    (Param :name loan%y :typ (Typ Datatype loans::Loan) :mode Spec :implicit true)
    (Param :name loan%s :typ (Typ Datatype loans::Loan) :mode Spec :implicit true)
    (Param :name mon% :typ (Typ MutRef (Typ Datatype loans::Monitor)) :mode Proof :implicit true)))
```

* **G1.** One `loan%` parameter per reference parameter: the name of the loan it gets at
  entry. One `mon%` parameter: the monitor.
* **G2.** Tags are not parameters: each pointer argument carries its own.
* **G3.** A function that returns a pointer returns it with its tag; no extra result.
* **G4.** Implicit parameters are not shown in messages and are skipped by checks that
  compare with the Rust signature.
* **G5.** Spec functions get no implicit parameter. A proof function that takes or returns
  a tracked value gets `mon%` and the `loan%` parameters, like an exec function: a tracked
  borrow passed to it is a use, and a tracked reference it returns is a loan (Ghost
  resources). A proof function with only spec parameters gets none.
* **G6. Dependencies.** A pointer value carries its own tag and the tags of the ghost loans
  its validity depends on (GR10): the result of `PCell::borrow` carries a tag in the cell's
  memory and a tag in the permission's ghost allocation. An access through the pointer is
  checked on every tag it carries. The dependency is part of the callee's contract, so it
  survives the return.

For a call with a fixed input/output relation on the monitor, G1 and G2 can be encoded without changing the public VIR parameter list. The callee takes arbitrary logical inputs in its proof and checks the relation on each return. The caller uses its own monitor and operand tag to establish the domain and apply the result. The shared-scalar regression exercises this encoding across crates. A general function may return fresh tags, modify pointers inside aggregates, or transfer ghost resources. The fixed shared-scalar relation provides none of those outputs. The full interface must account for them as well. [Modularity and the checked example](#modularity-signature-contracts-and-safe-callers)

### Lifetime signature

The signature contract (rule SC) needs information that upstream VIR drops from ordinary value types. The candidate records the polymorphic rustc signature alongside those types and exports it in the crate's VIR. A source-free client distinguishes a result bound to the first parameter from a result bound to the second, and recovers the tested declared and implied outlives bounds. Unknown components are represented explicitly. General derivation of the safety contract from this record remains open. Lifetime export regression (`evidence/tbmon/corpus/lifetimes/check.py`)

* **L1.** Rust-to-VIR records, on each function item, its lifetime signature: the lifetime
  binders, which binder each reference in a parameter or result type carries (at any depth
  in the type), and the outlives constraints (declared and implied).
* **L2.** The record is exported with the crate's VIR, so imported functions have it.
* **L3.** This record and the VIR types are the inputs to the proposed signature rule.
  A more precise guarantee about a returned reference is exported with the function's
  checked contract or supplied by an explicit trusted specification.
* **First regression:** the two signatures above, with a caller that uses the result after
  writing the other argument; it must verify for one and be rejected for the other.

## VIR function instrumentation

*Step 2 of the review: the blocks below are still in source syntax and will be rewritten
in VIR syntax, with tags carried by pointer values as in "VIR extensions", once step 1 is
agreed.*

The pass runs on VIR after mode checking and resolution inference, before the lowering to
SST. Its output contains existing VIR only (T5). In the blocks below, the original code is under the
`----` line when ghost code goes before it, above when it goes after.

### Instrumentation of a local declaration

A local that is borrowed somewhere in the function is an allocation.

```rust
let mut x = 0u32;
----
let x_tag = alloc(Ghost(loan_x), Ghost(lo), Ghost(hi), Tracked(mon));
```

Other locals are unchanged.

**What the compiler emits for a local scalar.** In the gallery function `tiny`, the address of `x: u32` is taken. Its owner tag covers bytes `[0, 4)` of a fresh local allocation. The compiler initializes one ghost monitor for this activation. The proof helper that returns its initial state has a checked body and a public postcondition that leaves the watched loan, protector, allocation and byte arbitrary. A direct caller of that helper must prove each access for every choice its contract permits. An isolated frame is sufficient here because the function has no reference inputs, calls, escaping allocations or loops. A callee that can access its caller's memory must receive the caller's monitor as specified under Signature extension. [Physical VIR pass](../../vir/src/loan_check/physical.rs) · [Monitor definitions](../../vstd/loans.rs)

The compiler uses specification values. A borrow binds the child tag, asserts `borrow_ok`, and assigns `borrowed` to the monitor. For `*c = 1`, it asserts `access_ok(m, tag_c, true)` and assigns `after_access(m, tag_c, true)`. The assertion and update occur during evaluation of the destination place. Upstream SST evaluates the right-hand side first. In `tiny`, the emitted sequence is allocation of `x`, borrow of `x` into `a`, reborrow of `a` into `c`, write through `c`, borrow of `x` into `b`, write through `b`, read of `x`, then deallocation of `x`. All seven gallery events have matching source operations and pointer operands. The eighth event closes the outer scope. The gallery uses one logical slot for this scalar. Agreement on the events checks their placement and operands. Byte width comes from the scalar type. Native SST comparison (`evidence/tbmon/corpus/sst_events.py`)

**A reference declared before its first assignment.** The reference slot exists at `let p: &u32;`. Its loan and tag first become available when `p = &x` evaluates its operand. Represent the slot's initialization separately from the identity of its current referent. An assignment must store the tag computed for that operand, including when it copies an existing reference. A branch can initialize the slot on just one path. An unused slot creates no borrow of a referent. This rule belongs to declaration and assignment lowering. The initial pass stopped on `let p: &u32;`, even for an unused slot. The updated rule declares a ghost tag and a Boolean initialized flag at that declaration. A supported assignment computes the operand tag, performs the original assignment, installs the tag and sets the flag. A dereference checks the flag before its loan permission. In `s = q` with shared references, the pinned rustc can insert a reborrow of `*q`. The assignment takes the tag of that actual operand. In the branch example one path retains the tag for `a` and the other installs the reborrow from `b`. Verus checks the selected read on both paths. A by-value transfer of a mutable reference whose initialization is tracked this way still needs an explicit source move rule. Source cases (`evidence/tbmon/false_alarms/reference_declarations.rs`) · SST, MIR and executable checks (`evidence/tbmon/false_alarms/check_declarations.py`)

### Instrumentation of the end of a scope

```rust
dealloc(&x_tag, Tracked(mon));
----
}   // x goes out of scope
```

When a block returns a scalar, evaluate its tail once into a temporary, end its local allocations in reverse declaration order, and return the saved value. This puts the final read of `x` before its deallocation. In the gallery's `scoped` example, the inner `x` ends at the inner brace. The outer function continues and returns `y`. The compiler also handles explicit returns through nested blocks of scalar locals and address-taken by-value parameters. In `early`, the short path reads through `s`, then ends the inner `y` and the parameter `x` at the return. On the fallthrough path it ends `y` at the brace, reads through `r`, then ends `x`. The upstream VIR can wrap a return in a read of an unused temporary. That temporary must still be evaluated. Loop jumps, unwinding and values with destructors need their respective cleanup edges. Source and exact operation checks (`evidence/tbmon/corpus/physical_candidate.py`)

A tail that constructs a tuple of scalars or scalar arrays follows the same rule, recursively for nested tuples. Instrument each operand in source order, save the completed tuple and then end local storage. The gallery's `swap_two` reads `x` and `y` after the call to `swap` and before either owner dies. The tuple regression checks the order even when a later operand changes a value an earlier operand read. A borrow of the tuple's storage still needs its own layout and tag. Tuple evaluation and cleanup regression (`evidence/tbmon/modular/check_tuple_results.py`)

### Instrumentation of `BorrowMut(place)` and `ReadPlace(place, ImmutBor)`

```rust
let r_tag = borrow_mut(&<tag of place>, Ghost(loan_r), Ghost(ty), Tracked(mon));
----
let r = &mut <place>;
```

`&<place>` is the same with `borrow_shr`. The tag of a place is built by walking it:

| Place | Tag |
|---|---|
| `Local(x)` | `x_tag` |
| `Field(f, p)` | `part(<tag of p>, offset of f, offset of f + size of f)` |
| `Index(p, i)` | `part(<tag of p>, i * width, (i + 1) * width)`, after the existing bounds check |
| `DerefMut(p)`, or `p` of `Ref` or `Box` type | the tag carried by the pointer `p` |
| `DerefRaw(p, token)` | the tag of the raw pointer `p`; the token gives its allocation |

**Fixed-array index.** In `let r = &mut a[i]` for a local `[u16; 3]`, the owner spans six bytes. The tag for `r` covers `[2*i, 2*i + 2)` in that allocation. A later `a[i]` reads the same two-byte span. The compiler reuses Verus's array bound assertion before the monitor event, so an unproved `i < 3` produces the ordinary Rust indexing obligation. The original index operation retains its upstream bounds check. For this lowering the index is a literal or an unborrowed scalar local, so observing it twice cannot repeat an effect. A general index expression needs a single evaluated temporary shared by the original place and its tag. The shared-slice rule below uses the runtime length. Raw pointer layouts remain open. Source controls (`evidence/tbmon/corpus/sst/physical_scalar.rs`) · [Verified monitor formulas](../../vstd/loans.rs)

**Shared slice index.** For `fn nth(s: &[u16], i: usize) -> u16 { s[i] }` with `requires i < s.len()`, the incoming reference has a tag and an executable element count. At entry the caller proves `tag.hi - tag.lo == 2 * s.len()` and permission to make the protected shared borrow over that span. The callee checks the same contract for arbitrary incoming monitor states. At the read it checks the Rust element bound and checks permission for the whole interval `[tag.lo + 2*i, tag.lo + 2*(i+1))`. For a three-element slice starting at byte 4 of a 16-byte allocation, element 2 occupies bytes 8 and 9. Element 3 would start at byte 10, outside that slice although still inside the allocation. For `&[[u8; 0]]`, every element spans zero bytes. An index equal to the length still fails its Rust bound. The compiler cannot reconstruct the element count from the byte span. Callee and controls (`evidence/tbmon/corpus/sst/shared_slices.rs`) · Source-free clients (`evidence/tbmon/corpus/lifetimes/slice_client.rs`)

For `let s: &[u16] = &a;`, MIR takes an array reference, reborrows it, and stores the result of `PointerCoercion(Unsize, Implicit)`. Miri gives all three references separate tags. The first two designate the array. The third designates the slice and retains the same allocation and byte interval. Copying the second tag through the coercion omitted the third loan. The same three caller-side tags occur in `set_first(&mut a, 23)`. The callee then creates a fourth, protected tag. Mark the coercion from rustc's type adjustment in the frontend. A source-level call to the vstd helper still needs its own call contract. MIR, Miri ancestry and SST regression (`evidence/tbmon/modular/check_mutable_slices.py`) · Shared slice clients (`evidence/tbmon/corpus/slice_boundary.py`)

**Mutable slice index.** In `s[j] = s[i]`, read element `i` before writing element `j`. Capture each index argument when Rust evaluates it. At a call, the ghost contract describes those two operations in order. At entry the callee knows the element count from the slice and independently checks the body against the contract on arbitrary admitted monitor states. For an element of width `W`, require `0 <= i < len`, check the full accessed range inside the view and allocation, and apply the transition on bytes in `[base + W*i, base + W*(i+1))`. For a four-element `u16` buffer and the view `&mut data[1..]`, copying element 0 to element 2 reads bytes 2–3 and writes bytes 6–7. Miri reports the argument loan reserved on bytes 2–5 and active on bytes 6–7. The verifier checks that transition for an arbitrary view base and watch. At width zero, an index equal to the count still fails its ordinary Rust bound. The compiler currently infers ordered straight-line accesses with literal indices or usize parameters, including repeated indices. Separate-crate clients cover coercions from fixed arrays, empty slices and arrays of zero-sized elements. The Miri subrange example supplies a reference for the callee. Lowering general range construction, split returns and a moving slice cursor remains open. Author programs (`evidence/tbmon/modular/mutable_slices.rs`) · Native SST and controls (`evidence/tbmon/modular/check_mutable_slices.py`) · Pointwise proof (`evidence/tbmon/modular/mutable_slices_watch.rs`)

**Fields, padding and empty spans.** Take a local `#[repr(C)] Packet { kind: u8, value: u32, tail: [u16; 2] }`. On the tested target rustc gives `Packet` twelve bytes. Its fields occupy `[0,1)`, `[4,8)` and `[8,12)`. A read of `packet.value` observes byte 7. A read of `packet.tail[0]` starts at byte 8 and misses it. The proof control also checks a proposed two-byte access starting at byte 7. It overlaps the last byte of `value`. For a nested field the pass adds each rustc field offset to the *current base*. In the native-layout fixture rustc places the first declared `u8` field at offset 10 and the second declared `u64` field at offset 0. A zero-length array field in the enclosing record has span `4,4)`. Its bounds are checked and no byte is hit. The regression obtains the expected offsets independently with `offset_of!` in the stock executable and compares them with the operations in native SST. [Types and proof controls (`evidence/tbmon/corpus/sst/record_layout.rs`) · [Layout query](../../rust_verify/src/rust_to_vir_adts.rs) · Native comparison (`evidence/tbmon/corpus/record_layout.py`)

For a shared borrow of a sized frozen record, the input span includes the padding between fields and at the end of the record. In the prepared `Pair<'stored>`, Miri attributes the argument protector to all 24 bytes. The later borrow of `pair.left` covers four bytes. A lifetime parameter on a stored reference changes neither width nor field offsets. The compiler queries rustc for the current target. When a client imports a record, it compares the provider's size and every field name, offset and width with its own rustc layout before using the contract. For `&p.pair.left`, checking the outer record alone would miss a changed offset inside `Pair`. The certified effect names both contributing records. The client requires a matching local layout for each one. The nested-provider regression checks that both dependencies appear in the compiler output. [Compiler layout query](../../rust_verify/src/rust_to_vir_adts.rs) · Layout, Miri and source-free comparison (`evidence/tbmon/modular/check_field_return.py`)

The local `padded`, `padded_inside` and `tail_padding` functions now verify their shared borrows. Their owner spans are eight bytes. Their reads cover only the selected four-byte field. The mutable whole-record rule still requires disjoint supported fields whose widths fill the record. In `mutable_pair` the parent covers eight bytes and the children cover `0,4)` and `[4,8)`. Empty records have an allocation with an empty span. The stored-pointer rule below covers direct shared fields of immutable records. By-value copies of padded records, packed fields, enums, destructors and polymorphic layouts still need lowering rules. [Source examples (`evidence/tbmon/nested/record_borrows.rs`) · [Field operations](../../vir/src/loan_check/physical.rs)

### Instrumentation of `TwoPhaseBorrowMut(place)` (call argument)

As `BorrowMut`. With the safe-code rules the loan is reserved until its first write.

### Instrumentation of a read: `ReadPlace(place, Copy | Move)`

If `place` goes through a pointer or a tracked local:

```rust
read(&<tag of place>, Tracked(mon));
----
let v = <place>;
```

Reading a reference value has two places to consider. If the reference is stored behind another pointer, reading its storage needs permission. Materializing the reference value can also create a child loan on the **referent**. For a frozen shared scalar, `let alias = p; *alias` demonstrates the second operation even when the storage is an ordinary local. With Tree Borrows enabled, Miri reports a fresh frozen child of `p` at the copy. The previous VIR rule copied the ghost tag as an ordinary value. Its SST then read through `alias` without creating the loan that the watch could have selected. The revised lowering checks the shared borrow on `p`, creates a child tag covering the same bytes, and uses that tag at `*alias`. A by-value mutable-reference move must also consume the source place. Pure spec reads emit no ownership events. Source (`evidence/tbmon/modular/shared_copies.rs`) · Native SST and Miri comparison (`evidence/tbmon/modular/check_shared_copies.py`)

### Instrumentation of a move of a tracked value

A move of a tracked value that is not `Copy` transfers ownership: the source place ends
(every loan of it ends, and it cannot be used again), and the destination is a new
allocation.

```rust
dealloc(&<tag of source>, Tracked(mon));
let dst_tag = alloc(Ghost(loan_dst), .., Tracked(mon));
----
let tracked dst = src;        // also: passing `src` by value, returning it
```

This holds whatever read kind the front end gives the move. A discarded tracked value is
still consumed; the review of this document reports that the front end labels such a move
`Unused` (not checked here), so the pass must look at the mode and type, not only at the
read kind. **(untested: the ghost fixtures model the source side only)**

### Instrumentation of an assignment

If `place` goes through a pointer or a tracked local, the right-hand side is evaluated
first, once, in Rust's order, with its own events. The `write` is emitted at the store:

```rust
let tmp = e;                              // the events of e; e may read memory or exit early
write(&<tag of place>, Tracked(mon));
----
<place> = tmp;
```

The operands of the place (an index, a dereferenced pointer) are evaluated where Rust
evaluates them. A direct assignment to a tracked local is such a write, through the
owner's tag.

**Copying an entire struct.** In `let saved = p.from; p.to = saved;`, both fields have type `Pair { a: u32, b: u32 }`. rustc MIR copies a complete `Pair` from the source and stores the value at the destination. The access width at each operation is eight bytes. Use one checked read of `0,8)` and one checked write of `[8,16)`. A store of `*p = Pair { ... }` uses the full width at offset zero. Callee and caller use the same widths in the exported ordered effect. On Miri the read leaves the mutable argument reserved in both halves of the allocation. The store activates all eight destination bytes. A watched-byte control that shortens the write to four bytes loses the second field. [Provider, including the padded neighbor (`evidence/tbmon/modular/record_transfers.rs`) · MIR, imported client and Miri (`evidence/tbmon/modular/check_record_transfers.py`)

The compiler now retains rustc's `Copy` result along with the type size and field offsets. For a whole struct transfer, check that the concrete type is frozen, contains only supported plain fields, has no padding at any level and implements `Copy`. Recheck imported layouts in the consuming rustc invocation. Field projection still works for other supported layouts. Whole transfers that have padding, own a resource or contain a reference require further rules. [Layout query](../../rust_verify/src/rust_to_vir_adts.rs) · [Mutable record effect](../../vir/src/loan_check/physical/record_effect.rs)

### Instrumentation of a function body with reference parameters

#### Rule for any function boundary

A function has a monitor precondition `Pre(args, tags_in, M_in)` and a relational postcondition `Post(args_old, args_final, result, tags_in, tags_out, M_in, M_out)`. The tags include dependencies of returned references on tracked resources. The monitor ranges over an arbitrary watched loan, protector and location. By-value functions, methods, functions with several references, and generic functions use the same proof rule. A function returning no reference still has an outgoing monitor. A function returning an aggregate may have several outgoing tags.

* **Definition.** Pick arbitrary well-formed arguments, input tags, monitor and fresh call identities satisfying the precondition and the type constraints. Instrument the actual operations in the body. Prove each access obligation and, at every reachable normal return, prove the postcondition for the result, its tags and the monitor after releasing the call's protectors. A branch may establish a different disjunct about the result's origin. A loop needs an inductive invariant. An unwind that can resume in the caller needs its own exit relation and cleanup obligations.
* **Call.** Evaluate each operand once in Rust order, retaining its value and tag. Prove the precondition after operand evaluation. The continuation must verify for every result, outgoing tag and monitor admitted by the postcondition. When the postcondition uniquely determines those values, the pass can assign the corresponding expressions. Callee temporaries and body nodes are unavailable to this rule. Same-crate calls and separately compiled calls have the same contract; a same-crate proof may depend on a local contract only when the provider proof is also required for the verification to succeed.
* **Obtaining the contract.** Start with the guarantees justified by the types and lifetimes. A more precise return origin or access effect can be proposed by inference at the definition or written by the author. In both cases Verus must prove it before a verified provider can export it. An unsupported operation in the provider leaves the summary uncertified. A weak but proved summary can leave a particular caller's obligation open. These are different failures.
* **Type parameters.** Represent layout-dependent quantities as parameters of the contract. Prove the provider for every admissible layout and instantiate the parameters from the actual types at a call. Each contract scheme must state its domain, including how interior mutability changes permissions. A field projection, a static return and a reference loaded from inside an argument can require different return relations even when their lifetime signatures agree.

The rule describes the intended language coverage. The implementation below has encodings for particular relations. A case reaches a physical verdict only when its required rules and call contracts have been checked. Adequacy of the default contract for arbitrary safe, rustc-typed clients remains a separate obligation.

#### A record field that holds a reference

For `*c.r += 1`, keep two tags. The protected argument's tag describes the record. Project it by rustc's offset and pointer width to load `r`. The tag stored in `r` describes the referent. Use that tag and the width of the pointee to check the read and the write of the integer. The two tags can refer to different allocations. Writing the integer preserves the pointer in the record. At construction, evaluate the fields in source order and retain the tag supplied to each reference field. Retag the references in the completed aggregate in declaration order.

The provider checks its ordered accesses for arbitrary incoming field tags and proves its exit monitor. At the call, supply the tags from the actual record, establish that each access is permitted in order, and use the proved exit relation. The consumer rechecks field offsets and widths against its own rustc layout. Replacing a pointer field would also require updating its tag along the same path. Calls that do that need a postcondition describing the new field tag. [Stored reference implementation](../../vir/src/loan_check/physical/stored.rs) · Separate-crate test (`evidence/tbmon/modular/check_stored_accesses.py`)

In the safe `tick` fixture, rustc also loads the pointer field for an overflow diagnostic and loads it again for the store. On the successful arithmetic path, these consecutive loads use the same tag. The first permitted read leaves the second permitted and repeating it produces the same monitor state. Verus proves this for every monitor and slot satisfying the first permission check. Unwinding on overflow has a separate control path. Compiled Rust MIR (`evidence/tbmon/runs/2026-12-17-parameter-frames/counter_safe.mir`) · Repeated-load proof (`evidence/tbmon/modular/parameter_loop_step.rs`)

#### A loop after a private reborrow

In `let r = retain(&mut *x)`, both the creation of the operand and delivery of the result can change the monitor. Snapshot the monitor after these steps, immediately before the loop. For a loop that only writes through subranges of one stable tag, a watched byte can see no writes or at least one write. At that byte, the latter has the same monitor effect as one write. A constant element projection can use its own footprint. A varying index uses the enclosing range. The actual write still checks its own bounds and permission. When a pure entry guard is false, carry the unchanged monitor across the zero-iteration path. Verus must establish these clauses at entry and on every backedge.

Within this parameter frame, the watch may select the protected argument or a private reborrow. A fresh name per static site works only where that site executes at most once per activation. A loop that can create fresh loans on a backedge needs dynamic names. Before such a body can serve as a modular provider, it must also prove the transition promised to its callers. Closing the private protectors alone supplies insufficient information about the caller's loans. [VIR loop rule](../../vir/src/loan_check/physical/parameter_loop.rs) · Scalar and array controls (`evidence/tbmon/modular/parameter_loops.rs`)

#### A saved local reference used across iterations

Consider a loop that writes through a saved reference and then overwrites its owner. With one iteration both writes are allowed. With two iterations the next write through the saved reference is forbidden. The compiler checks permission at the dereference. Putting that same condition on every backedge would also reject the one-iteration case. One-iteration control (`evidence/tbmon/runs/2026-12-17-parameter-frames/at_most_one.rs`)

For a stable reference into one known local place, retain its allocation, span and ancestry at each loop head. Save the monitor on entry. If the body uses the reference, also save the integer `decreases` value. When the measure still equals its entry value, a permission that held on entry must still hold. On later iterations, carry that permission on paths where a competing access to the owner could not have happened. Each dereference must establish its own permission. Verus checks the inferred clauses and the upper bound on the measure at entry and on each backedge. [VIR rule](../../vir/src/loan_check/physical/loop_history.rs) · [Origin and permission definitions](../../vstd/loans.rs)

For example, if the only competing write occurs inside an unsigned loop with `j < m`, that write requires `m > 0`. The outer loop can retain the permission when `m == 0`, even if it executes many times. A branch on an immutable flag similarly contributes its condition. With a strictly increasing index `i`, an earlier write guarded by `i + 1 == end` implies that the current mathematical value of `i + 1` exceeds `end`. The subsequent loop guard can then exclude a stale access. Executable addition still checks overflow. Nested control (`evidence/tbmon/runs/2026-12-17-parameter-frames/no_inner_writes.rs`) · Path controls (`evidence/tbmon/modular/check_loop_history.py`)

The rule handles a single integer measure, a stable reference slot and an identifiable owner write or mutable borrow. A loop body that uses the reference may need its enclosing scalar facts to check a dereference. For those simple loops, Verus checks the induction in the enclosing query. If the reference is used only after the loop and the entry guard is a supported pure comparison, save the guard's entry value. Prove that a false initial guard stays false and that the saved permission survives this zero-iteration path. Scalar preconditions over immutable parameters can be carried into the isolated query as ordinary checked invariants. Missing path or alias facts can leave an access obligation unproved. An archived execution reaching the same failing access is evidence of reachable UB.

#### Private helpers and exported safe entry points

For an internal function whose callers are all verified, the author may write a stronger monitor precondition and a more precise postcondition. Every call site must establish the stronger precondition, and the definition must prove the promised postcondition. Apply the entry-point rule to a callback that can escape to unverified code, even if its definition is private. For example, an internal helper may require two writable spans to be disjoint. A public wrapper can call that helper after proving disjointness from the arguments it actually passes.

For an exported safe entry point, use the public contract derived from the Rust signature and the semantic interpretation of its types. A safe Rust client may call it without Verus. Let `P_sig` and `Q_sig` be that public precondition and postcondition. If verification of the implementation uses an internal contract `P_impl, Q_impl`, the entry proof must establish `P_sig ⇒ P_impl` after constructing any private ghost state. On every return from such an entry, it must establish `Q_impl ⇒ Q_sig` for the caller-visible state. Equivalently, verify a public wrapper directly under `P_sig` and check its call to the private helper. A stronger postcondition may describe additional behavior proved on the full public domain. A requirement that callers establish extra disjointness, a particular return origin, or an application-specific invariant cannot be added to the safe entry's domain. Ordinary functional preconditions also need independent justification before the public *safety* proof can use them.

The existing exported loan metadata serves separately verified callers that explicitly check its precondition. Its presence does not certify a safe entry point for unverified Rust clients. That certificate would require the definition-side proof on the full signature domain **and** the language-level result that well-typed safe clients supply admissible states and may continue from every promised public post-state.

```rust
fn f(y: &mut T, ..) {
----
let y_tag = enter_mut(&y_in, loan_y, Ghost(ty), Tracked(mon));
```

and at each return, after the returned value is evaluated: `return *y` reads through `y`
while `y` is still protected.

```rust
let tmp = e;                              // the events of e
leave(loan_y, &y_tag, Tracked(mon));
----
return tmp;
```

For a **reference-valued** result, consider `fn identity(p: &u32) -> &u32 { p }`. Verus represents the tail `p` as a `ReadPlace` copy of the parameter. In the reference execution Miri identifies two new frozen loans on the same four bytes. It attributes the first to `p` in the callee, a child of the protected argument. It attributes the second to the call expression in the caller, a child of the first. The protector is active inside the function and has ended by the caller's first read. If the watch selects the first new loan, forwarding the parameter's tag would report that this loan was never created. Same source in both tools (`evidence/tbmon/modular/shared_copies.rs`) · Miri creation sites and compiler SST (`evidence/tbmon/modular/check_shared_copies.py`)

The compiler recognizes a direct copy of a protected, shared fixed-width scalar parameter with the same recorded lifetime as the result. The caller supplies distinct fresh names for the argument and the return copy. The callee checks the copy and protector release, then proves the returned tag and monitor effect for every admitted entry state. A separately compiled caller instantiates both, retags the delivered value, and uses its tag at the first read. The Miri observations leave the order of release relative to the delivery retag undetermined. For this frozen shared case, `frozen_result_release_order` proves in Verus that either order permits both operations, gives the same monitor and tag, and permits the caller's read. The equality control that drops both retags fails for a watch on the return copy. The rule is a checked refinement for this body shape. Returning a projected field follows the rule below. A reference loaded from a field follows the stored-pointer rule below. Static and newly leaked results still need separate derivations. The reference Miri build is `b90dc1e597`, while this Verus compiler uses rustc `20ddd01716a`. [Compiler rule](../../vir/src/loan_check/physical/shared_return.rs) · Order proof and control (`evidence/tbmon/modular/shared_return_order.rs`) · Separate compilation (`evidence/tbmon/modular/check_shared_return.py`)

**Returning a field.** In `fn project<'a>(p: &'a Pair<'_>) -> &'a u32 { &p.left }`, the resolved VIR identifies the field and both shared-reference operations at the return expression. The first creates a child over the projected field. Copying the result creates a child of that loan on those same bytes. The caller's delivery retag creates the third child. For the two original providers, Miri reports a protector on `[0,24)` and all three descendants on `[8,12)` for the left field or `[12,16)` for the right. The callee proves both the returned tag and the monitor state. The caller supplies fresh names and uses the exported field offset to instantiate both together. Code that returns a nested field adds each projection offset to its parent. Two callers verified after removal of the provider source. [Compiler rule](../../vir/src/loan_check/physical/shared_return.rs) · Miri traces, emitted SST and separate compilation (`evidence/tbmon/modular/check_field_return.py`)

**Returning a field chosen by the body.** Consider `if p.choose_left { &p.left } else { &p.right }`. On this provider the compiler used to report `returned_reference_needs_lowering`. One fixed offset cannot describe both returns. The callee now checks the executable read of the Boolean field once, takes the corresponding branch, and checks the actual borrow, tag and exit state on that edge. Its exported offset is `if p.choose_left { 8 } else { 12 }`. The input retag still covers 24 bytes and each result retag covers four. Two Miri executions identify the four-byte ranges on the two paths. The caller evaluates each source operand once and instantiates the same selector on those saved values for call entry, returned tag and monitor update.

The selector can use a Boolean parameter or a public Boolean field on the protected frozen record. Nested choices work when every leaf projects a supported field of the same width. A private deciding field currently yields `returned_reference_needs_lowering`. A cross-crate contract for that case could expose a body-proved observation or allow either result and preserve the relationship between the chosen tag and state. Current coverage includes a private-field control, three separate clients of conditional providers, and the original selected provider on both Miri paths. Provider and clients (`evidence/tbmon/modular/field_return_api.rs`) · Native SST checks and Miri traces (`evidence/tbmon/modular/check_field_return.py`)

Lean checks the offset argument taken directly from the compiler's SST assignment for `shared_field_entry`. In the separate `#[repr(C)]` fixture, `LoanSelector.selected_offset` proves the field offsets are 4 and 8 for all field values and both Boolean inputs. `nested_offset` checks the nested decision. `selected_hit` feeds the chosen offset, an arbitrary base and the measured four-byte width to the imported `hits` predicate and proves the exact result for every watched allocation and byte. Swapping just the two offsets changes the result even when both Rust fields contain 7. This checks the selector and byte predicate. Interpreting the entire call, including monitor transitions, remains a separate Lean obligation. Lean theorems (`evidence/tbmon/modular/SelectedSpan.lean`) · Native import and swapped-offset control (`evidence/tbmon/modular/check_selected_span.py`)

A watch on a byte of the returned field distinguishes a write to that field from a write to a disjoint sibling. In the monitor proof the sibling write preserves the subsequent read. Writing through the owner to the same field makes that read fail. Claiming that the returned reference covers the whole input also fails. A second proof checks the ordering of release and delivery for an arbitrary admitted monitor, including watches outside the field. These are proofs about the emitted contract's vstd operations. Connecting the rule to every well-typed Rust client remains Q3. Monitor proofs and control (`evidence/tbmon/modular/field_return_watch.rs`)

### Instrumentation of a call

For `read(&mut x)`, the explicit borrow of `x` creates a loan. Rust then reborrows that temporary for the operand, and the callee protects a child of the operand on entry. All three can be selected by the watch. For `read(r)` where `r` is already a mutable reference, the operand creates one child of the existing `r` before callee entry. At `read(&mut *r)`, the explicit reborrow creates another link. In the scalar regression, the native loan parents and protected parameter agree with Miri in all three cases.

The previous pass missed the first loan in the explicit forms. During HIR lowering, `borrow_mut_vir` cancels a dereference of a borrowed temporary because the simpler place has the same Rust value. Record the canceled borrow under the outer VIR expression ID before mode checking. At instrumentation time, use its span and the evaluated place tag to create the missing loan, then make the operand a child of that loan. This preserves operand evaluation order and evaluates the Rust place once. A watch selecting the explicit borrow sees a reserved loan. Omitting that borrow leaves the watch uncreated. Cancellations across intervening field projections require the intermediate footprint. This implementation leaves those cases open. Author source (`evidence/tbmon/modular/mutable_operands.rs`) · SST parents and Miri creation sites (`evidence/tbmon/modular/check_mutable_operands.py`) · Watch distinguishing omission (`evidence/tbmon/modular/mutable_operand_watch.rs`)

For a mutable scalar argument, keep upstream's `TwoPhaseBorrowMut` directly under the call. Verus evaluates the place at reservation, evaluates the remaining arguments, performs the delayed phase of the mutable borrow, and then runs its `post_args` operations. The checker attaches the reborrow and tag capture to evaluation of the place. It appends the callee's monitor entry obligation to `post_args`. In `update(target, *source)`, this orders the reborrow of `target` before the read through `source`, and checks the contract after both. On normal return the checker applies the exported relation to the caller's monitor. Existing resolution operations retain their place. Independent justification for the functional uses of `final` is still R4. Mutable callers (`evidence/tbmon/corpus/lifetimes/mutable_client.rs`) · Checked SST (`evidence/tbmon/corpus/mutable_boundary.py`)

```rust
let tmp_tag = borrow_mut(&<tag of place>, Ghost(loan_tmp), Ghost(ty), Tracked(mon));
----
f(&mut <place>, .., &tmp_tag, Ghost(loan_y), Tracked(mon));
```

The caller evaluates each operand in Rust order and preserves the tag it computed there. It checks the callee's monitor precondition before the call. At each normal return it applies the checked effect to the same incoming state. For the shared-scalar interface above, the emitted SST contains an entry assertion, the original call, then an assignment of the exit relation to the caller's monitor. A verified body must justify that assignment before the relation can be exported. Source-free call regression (`evidence/tbmon/corpus/physical_import.py`)

For a return that forwards a shared or mutable argument of type `&T` or `&mut T`, the provider proof can quantify over the pointee width. The exported relation records both the argument index and the type-parameter index. The caller looks up the checked relation, substitutes the concrete width, checks its domain, and applies its returned tag and exit monitor. The current instantiation rule requires a supported, frozen, sized layout; mutable record spans must also be free of padding. This covers the direct return body with additional scalar parameters. A function with several reference origins or a different borrow sequence needs its own proved relation. Provider proof, source-free clients and missing-contract control (`evidence/tbmon/modular/check_generic_returns.py`)

For a mutable fixed-size array of primitive elements, a write can miss the watched byte. The compiler may propose two possible exit states for that byte, one with a write and one without. Verus checks the indexed accesses, the loop invariant where applicable and the exit relation in the definition. The caller must handle both permitted exits. A caller that relies on a particular index being untouched may need a more precise footprint contract. The built-in lowering of `[value; N]` for a primitive value checks the evaluation of `value` once. Repeating those bits introduces no reference operations.

Consider a caller that already holds a shared reference when it calls another function.

```rust
fn read_after_return(pair: &Pair<'_>) -> u32 {
    let result = project(pair);
    *result
}
```

On entry, protect `pair` over the whole record. Reborrow it for the call to `project` and check that the saved operand meets the imported provider's entry condition. The provider creates its own argument protector, makes its result loan and releases its protector. At the call site, apply that checked effect and retag the delivered result. Check the four-byte read through `result` while the outer protector is still active. Then release the outer protector. Miri shows both protectors during the call, only the outer protector immediately after the call and after the read, and neither after the outer return. For a provider returning `pair.stored`, the inner protector covers the record while the result tag follows the stored reference to its referent. Reference trace (`evidence/tbmon/modular/nested_shared_trace.rs`) · Native SST comparison (`evidence/tbmon/modular/check_shared_frame.py`)

Check this body for arbitrary incoming tags and monitor state satisfying its entry condition. For this loop-free case, reserve a fresh frame key and give each retag site a distinct name within it. An existing tag cannot descend from an uncreated watch. An uncreated watch has no active protector, and an active watched permission records a prior access at the watched byte. Without the last fact, the prover can start from a protected active permission whose access flag is false. The outer reborrow changes the flag and the subsequent load through a stored reference can then fail on a state the monitor cannot reach. The proof checks these three monitor facts at initialization and through allocation, access, retag with the computed initial permission, release and deallocation. Entry also requires a readable, correctly sized tag for each incoming stored reference the nested provider uses. Deriving that premise for every safe typed caller remains part of Q3. [Entry and exit predicates](../../vstd/loans.rs) · Transition proofs and control (`evidence/tbmon/modular/shared_frame_watch.rs`)

The Lean theorem `LoanFrame.consistent_exact` evaluates the compiler's SST for the entry consistency predicate for every permission and every combination of the watched flags. Removing the access-history requirement admits the impossible active state above. The Verus transition proofs establish preservation of the predicate. A proof for the entire nested call in the independent SST interpreter is still open. Lean comparison and changed-predicate control (`evidence/tbmon/modular/check_frame_permissions.py`)

At return the checker proves that this activation released its protectors and preserved the protection flags of earlier loans. A watch can select the **inner** protector. Its creation remains recorded after both protectors have ended. Consequently, a caller of `read_after_return` needs a contract that includes nested creations. The current implementation records `shared_frame_body_instrumented` for the checked body and exports no physical effect for a third crate to apply. Counterexample to the leaf summary (`evidence/tbmon/modular/shared_frame_watch.rs`)

The original one-call client verifies with the default solver limit for all four providers. The two-call control uses `--rlimit 120` and chooses between reading the first result and calling again and reading the second. Both paths verify against each provider. The same gate requires the deliberately false source postcondition to fail and all six monitor proofs to pass. In a third crate, the ordinary call to the wrapper verifies while the physical report identifies the missing contract at that call. This distinguishes a verifier precision limit from a violation on an executable path. Reproduce the comparison (`evidence/tbmon/modular/check_shared_frame.py`)

### Instrumentation of spec and proof code

Use the mode Verus assigned to the operation. A pure spec observation emits no loan
event. Borrowing a tracked token creates a loan on its ghost place. Passing that
reference to a proof function uses the loan even if the function erases to a no-op.
Moving a non-`Copy` token consumes the value at its source. These distinctions must
survive until instrumentation. GR8–GR11 give the hand-instrumented examples.

### Loan names

The independent check imports the actual SST definition of `fresh_ok` and its nominal datatype declarations. `LoanFresh.name_eq` proves that comparing two loan values compares their site and both coordinates. For any values of those names and any monitor exposing the four fields this predicate reads, `LoanFresh.fresh_exact` checks the resulting Boolean. If the event creates the watched loan, its state must be `NotYet`. If it creates the watched protector, `tmade` must be false. The two conditions can both apply. A control replaces `tmade` with `tprot` in that SST. The changed predicate admits reuse of a previously released protector. The original rejects the same state. The theorem covers the freshness predicate. Relating every dynamic Rust retag to a unique monitor name is an additional obligation. Theorems (`evidence/tbmon/corpus/sst/Fresh.lean`) · Control (`evidence/tbmon/corpus/sst/FreshControl.lean`) · Reproduction (`evidence/tbmon/corpus/sst/fresh_import.py`)

Every dynamic loan creation needs a fresh identity. Consider the loop in `bump_n` that calls `incr(&mut x)`. The same source expression creates a new reborrow of `x` on every visit. The callee also protects its reference argument on every entry. Reusing a loan name could make a later creation look like an earlier loan that has already ended.

The gallery represents an identity with a frame, a site and enclosing loop counters. The compiler implements the same freshness requirement in an isolated local frame with one unbounded ghost integer, `next`. Each allocation, reborrow or protected argument gets the current serial, then increments `next`. The serial and a static site identify the creation. The compiler saves the protected argument's serial after operand evaluation and uses that same name on return. The source program supplies no induction variable for naming loans. The recursive case still needs a namespace or an allocator shared across live frames. Resetting a private counter on each recursive entry can give two live loans the same name. [Compiler rule](../../vir/src/loan_check/physical.rs) · Repeated-call regression (`evidence/tbmon/corpus/dynamic_loans.py`)

## Function contracts on the monitor

### Checking a function

A monitor contract relates the state before a call to its possible states on return.
For `bump`, the contract describes the effect of a particular sequence of allowed
events. A public contract shared by several implementations can allow several sequences.

```rust
fn bump(y: &mut u64, y_in: &Tag, loan_y: Ghost<Loan>, Tracked(mon): Tracked<&mut Monitor>)
    requires bump_pre(*old(mon), *y_in, loan_y@),
    ensures  *final(mon) == bump_post(*old(mon), *y_in, loan_y@),
```

The body is verified against it from every monitor state that satisfies the
precondition. No harness builds pointers.

Consider two functions of type `fn(u32) -> u32`. One computes a number using scalar arithmetic. The other takes `&local`, reads through it and returns the number. Both signatures expose the same Rust values. An arbitrary watch can select the local loan created by the second body. The first body can promise that the physical monitor on return equals its entry state. Granting that promise to both bodies from their type would erase the second body's borrow from the caller's reasoning.

The pass checks that promise for a monomorphic, statically resolved scalar function. It starts with an arbitrary incoming monitor, instruments the body, carries equality with the saved state through loops, and asserts equality on every normal return, including an explicit early return. A nested call needs an available contract. A full successful provider verification can export the checked equality in its VIR metadata. In `classify(*p)`, the caller checks the read through `p` first, invokes `classify`, then continues with the state left by the argument evaluation. The caller preserves that state across the call itself.

Previously both `classify(*p)` and `touches_local(*p)` stopped physical instrumentation at the call. The source-free regression now verifies callers of three checked bodies arranged as a scalar helper, a nested call and a loop with an early return. Its two client functions import the nested and loop contracts. The internally borrowing body and an opaque function of the same scalar type still require an effect. A skipped, partial or failed provider verification exports no checked equality. This result concerns the physical monitor. The tracked-resource pass still checks proof operations independently. Provider (`evidence/tbmon/modular/value_call.rs`) · Source-free clients (`evidence/tbmon/modular/value_client.rs`) · Regression (`evidence/tbmon/modular/check_value_call.py`)

### What a caller may assume

At a call, the verifier may use the guarantees of the public function type. It may also
use a stronger contract checked against the implementation or supplied by an explicit
trusted specification. An unavailable body supplies no additional guarantee.

* **From the type.** The goal is to express the Tree Borrows guarantees of any function
  type as a monitor contract. The general signature rule is open.
* **From a checked implementation.** The generator can propose a result origin or an
  effect, and an author can write one with `loans::`. The callee must prove the guarantee
  before callers may use it. Its effects can include accesses through arguments, captures
  and globals.
* **From a trusted specification.** An external API can declare additional guarantees
  explicitly. Caller proofs then depend on the implementation honoring that specification.

For example, `*y = y.wrapping_add(1)` reads through `y`, calls the integer primitive on two values, and writes back through `y`. On the pinned rustc, both signed and unsigned `wrapping_add` implement the operation with `intrinsics::wrapping_add(self, rhs)`. Their vstd `assume_specification` declarations explicitly use `#[verifier::trusted_loan_preserves_monitor]`. The front end attaches the relation to the resolved external function and records `TrustedExternal` in the exported signature. A body that Verus verifies receives `Checked`. Ordinary bodies and specifications with reference parameters cannot use this attribute. A different function named `wrapping_add` that borrows a local still requires its own contract.

Before adding the external specification, the physical pass stopped at the integer call. The regression now finds the protected argument, read, write and release in native SST. A client verifies the unsigned wrap at `u32::MAX` and the signed wrap at `i16::MAX` with the provider source removed. The arithmetic primitive's physical effect is a stated assumption. The caller's operand accesses and the increment function's monitor contract are verified. [vstd declarations](../../vstd/std_specs/num.rs) · Provider (`evidence/tbmon/modular/wrapping_api.rs`) · Client (`evidence/tbmon/modular/wrapping_client.rs`)

### Using a contract at a call

The caller proves the precondition in its own state and continues from the postcondition.
It can use a separately compiled function's exported contract without seeing the body.
For a trait method, closure or function pointer with several possible targets, a caller
may use an effect or result origin only if the contract covers every possible target.
A coercion that drops an implied bound of its target also leaves an obligation at each
call through the pointer ([rule FP](#function-pointer-coercions-rule-fp)).
If a proof needs a fact missing from that contract, the verdict is “cannot prove from
this contract”. Summarizing a callee that stores a pointer in a data structure remains open.

**Calls to a concrete trait implementation.** In `x.bump(x.get())` the outer mutable receiver is reserved first. Evaluating the argument borrows the same scalar as shared and calls `get`. Its protector ends before `bump` starts. In the native SST, keep the original trait declaration at the executable call and obtain the loan effect from rustc's separately recorded `resolved_method`. Two implementations of the same trait can have different effects even on scalars of equal width. The test's unsigned implementation writes and activates the reserved bytes. Its signed implementation leaves them reserved. The same caller syntax produces both observations in Miri. The candidate verifies four concrete method bodies and three clients with their provider source removed. A skip-verification export supplies no evidence for a concrete method. Generic dispatch still needs a public trait-wide contract established for every implementation. Trait bodies (`evidence/tbmon/modular/trait_operands.rs`) · Compiler, imported methods and Miri (`evidence/tbmon/modular/check_trait_operands.py`)

**Calling a function that itself makes mutable calls.** In `incr2(y: &mut u32) { incr(y); incr(y); }`, the first call protects a new child of an operand reborrow. The outer protector remains live across both calls. At the second call's entry Miri shows the first child frozen. The second write disables it. On return, both children have been created, even though their protectors have ended. A contract saying only “writes through `y`” loses this observation. Ordinary source and Miri checkpoints (`evidence/tbmon/modular/nested_mutable_calls.rs`) · Watched inner protector (`evidence/tbmon/modular/nested_mutable_watch.rs`)

For a straight-line wrapper over one fixed-width mutable scalar, read its resolved leaf calls in order. Record the unprotected reborrows for each operand, its protected argument, and each access through the outer reference between calls. Explicit `idle(&mut *y)` has two operand reborrows in the pinned lowering. Give the provider arbitrary distinct names for these loans. At each actual borrow and leaf call, consume the corresponding name. Prove that the frame at return equals the state obtained by replaying those steps under the outer protector. Export the effect once its body has been checked. A source-free caller allocates fresh names from its own serial, computes the domain and post-state after argument evaluation, checks the domain before the call, and installs the saved post-state on return. Missing leaf effects are retried after other bodies have been analyzed. A recursive cycle cannot authorize itself. [VIR rule](../../vir/src/loan_check/physical/nested_mut.rs) · Five provider bodies, three clients and two changed-assertion controls (`evidence/tbmon/modular/check_nested_mutable_calls.py`)

### Recursive functions

The intended proof uses the function's contract at the recursive call. That contract must describe what a nested call can do to the caller's watch. Consider `count(1, acc)`. It reads and writes through `acc`, reborrows it, and calls `count(0, acc)`. Choose the inner call's protector as the watch. After both calls have returned, its protection has ended and its creation flag is still set. Applying the current scalar leaf summary to the outer call leaves the same creation flag clear.

A Verus proof executes those monitor transitions, checks each permission, and establishes the difference. Changing the last assertion to equality fails at that assertion. The concrete-method gallery run reports `parameter_needs_lowering` for `count`. The straight-line nested-call rule above handles independently summarized leaf callees. The recursive function still has no checked physical effect. Supporting this case requires fresh identities across live frames and an exported relation that accounts for watched loans created inside a call. A proof for source-free clients must also justify any abstraction of those internal identities that the caller is allowed to observe. Monitor witness (`evidence/tbmon/modular/nested_call_effect.rs`) · [Current compiler rule](../../vir/src/loan_check/physical.rs)

## Loops

A loop can occur inside `EvalAndResolve(value, resolution)` after Verus resolution inference. Visit `value` when computing which tracked fields remain initialized on the backedge or exit. Visit the resolution action after normal completion of the value. In the cuckoo table an unrelated vector `path` causes Verus to wrap a loop entered with a freshly acquired `lock1x`. The old pass skipped the loop and reported an uninitialized token on its first use. The compiler now emits a checked initialization invariant for the token. The small reproduction verifies with both stock Verus and the candidate. Moving the handle and using the token afterwards fails at the proof use with rustc lifetime checking isolated. The change concerns ownership facts across a loop. Justifying Verus's assumption about the final value of a mutable reference is a separate obligation. Source (`evidence/tbmon/modular/resolved_loop.rs`) · Wrapped VIR, SST invariant and controls (`evidence/tbmon/modular/check_resolved_loop.py`)

The pass adds to each loop invariant:

```rust
invariant
    mon.w == w, mon.t == t, mon.la == la, mon.l == l,   // the watch is the same
    <for each pointer used in the body or after the loop: it is still usable>,
    <for each borrow in the body: the loans of later iterations do not exist yet>,
```

In the `bump_n` loop, the generated invariant keeps the watch fixed and records a freshness condition for each watched identity. If the watched loan's serial is at least `next`, the loan has yet to be created. If the watched protector's serial is at least `next`, its creation flag is clear. Releasing a protector leaves its creation flag set, so a later call cannot reuse its name. At this loop head all call-argument protectors have returned. For each owner already live on entry, the invariant also preserves its extent, ancestry and permission at the watched byte. Verus must establish these clauses on entry and preserve them after the call. The author's existing `x == i` and `i <= n` establish the functional result. [Monitor predicates](../../vstd/loans.rs) · Freshness controls (`evidence/tbmon/corpus/sst/fresh_names.rs`)

A loop can keep a reference assigned by a function call. In the original generated functions `f8325` and `f25676`, the slot `s1` holds `fst(&p0)`. The loop reads through `s1` and also reads `p0.a`. An invariant limited to direct borrows lost the origin at `get(s1)`. When the provider proves a fixed returned field, the call now contributes the exact byte projection of its argument as a possible origin for the slot. The loop retains the initialization fact and checks read permission for that projected place. Both original roots verify with `--rlimit 40`. Their emitted invariant selects bytes `0,4)` of the specific `p0` owner. The original Rust programs run under Miri. A lifetime parameter alone supplies no such field equality. [Exact generator inputs, SST checks and Miri (`evidence/tbmon/false_alarms/check_returned_loop.py`)

**Reborrowing through a saved reference.** In generated function `r1_14/f7224`, the loop assigns `s0 = &*s1`. The earlier pass could enumerate fixed owner paths, but it discarded the loop facts for `s1` when an assignment came through another reference slot. Verus then failed at the shared borrow on a program that runs under Miri. A direct assignment `s0 = &owner.field` needs a different fact from a borrow through whatever tag `s1` currently holds.

For a definitely initialized reference needed at the loop head, use the existing exact projection when its possible origins are known. If a reborrow through another slot prevents that enumeration, generate the following clauses over the reference's **current** tag. Prove them on entry and on every backedge.

- A separately declared slot has its initialization bit set.
- The monitor permits the next required read or write through the tag.
- For each live local owner with the same allocation as the tag, any watched loan or protector above the owner is also above the reference. A read through this reference is then an own read for that watched ancestor. This is what lets the proof preserve the owner's permission through the loop.

The original `f7224` and its reduced `s = &*parent` loop verify without an author-written loan clause. The induction control removes the ancestry premise and fails to prove that the owner can still be used after the read. A separate source saves a reference to `a`, changes its source slot to point at `b`, and repeatedly reborrows through the saved reference. All twelve Miri inputs return `a`, including when `a == b`. The author can prove which span the cursor occupies with a spatial invariant. Changing the final assertion to identify it with the new source slot fails at that assertion. The general rule supplies permission and conditional ancestry. An exact field or a particular parent identity still needs separate evidence. [VIR inference](../../vir/src/loan_check/physical/loop_refs.rs) · Original source, emitted invariants, stock and Miri checks (`evidence/tbmon/false_alarms/check_indirect_loop.py`) · Induction control (`evidence/tbmon/false_alarms/indirect_loop_step.rs`)

Lean imports `local_owner_ancestry` from the SST generated for `f7224`. Assuming each ancestry bit accurately describes its watch and ancestry is reflexive and transitive, `OwnerAncestry.every_watch` proves what the clause means for every choice of loan and protector. When the two allocation IDs coincide, the owner must be an ancestor of the saved reference. When they differ, the clause imposes no ancestry constraint. The theorem allows arbitrary byte endpoints. Establishing that every compiler transition maintains faithful ancestry bits is a separate proof obligation. Lean theorem (`evidence/tbmon/modular/OwnerAncestry.lean`)

**An assignment after the loop.** In `assigned_after`, the loop reads `*cursor` and asserts that it designates the same span as `original`. Only after the loop does `cursor = &*other` change the slot. A whole-function scan sees both origins. If the indirect-reborrow rule replaces the exact incoming projection at the earlier, read-only loop, the spatial assertion fails there. Keep the locally known projection at that loop alongside the permission and conditional ancestry clauses. The solver checks both on entry and at the backedge. The shared-reference tests here exercise reads. A loop that transfers a mutable reference or invalidates it on one path needs its own checked evidence. Two assignments at different program points (`evidence/tbmon/false_alarms/rebound_parent.rs`)

In `shared_then_write`, the loop reads both `*s` and `x` after `let s = &x`. After the loop the program reads `*s` once more, then assigns `x = 2`. The first compiler rule carried the owner's permission alone. Verus could neither justify the shared read nor re-establish the owner's permission at the backedge. For a straight-line read-only loop, the pass now inspects its generated read events. For an immutable binding created directly from an owner and read inside the loop, it records two facts at entry and exit. The read through the child is permitted. If the owner descends from the watched loan, the child also descends from it. The read then preserves the owner's active permission. The original source now verifies. Removing either fact from the separate induction proof fails at the corresponding assertion. Miri returned 2 for zero, one and two iterations. Loops that replace the reference or conditionally invalidate it need a path-dependent invariant. Induction proof (`evidence/tbmon/corpus/sst/shared_loop.rs`) · Compiler and Miri regression (`evidence/tbmon/corpus/dynamic_loans.py`)

**Assigning to a reference local.** `let mut r = &mut a;` creates one mutable child. In a later `r = &mut b;`, evaluate the written borrow of `b`, create its adjusted child and perform the Rust store once. The store in `r` creates a third child at the left-hand binding. Record that last tag beside `r`. The previous implementation copied the adjusted tag to `r`. A watch selecting the destination then observed a loan that had never been created. The rule applies to the first assignment of a split declaration as well. Rustc can emit fewer RHS adjustments when it infers the type at that assignment. Recover those adjustments from the typed expression. Count the destination store independently. A shared copy `r = s` has a child for the operand and a child at the destination. Same Rust bodies under Miri and Verus (`evidence/tbmon/modular/assigned_refs.rs`) · Nine traces, pinned MIR, native SST and controls (`evidence/tbmon/modular/check_assigned_refs.py`)

For `t = mutable(t)` with `fn mutable(x: &mut u32) -> &mut u32 { x }`, the pinned MIR reborrows the argument. Function entry protects it. Inside the function the tail reborrows the protected parameter and transfers the result to the return place. The caller retags delivery, reborrows the resulting temporary and retags the store to `t`. Miri records seven new loans. HIR-to-VIR's `borrow_mut_vir` returns a call temporary directly when simplifying `&mut *temporary`. The opt-in frontend records the lost reborrow on that call's compiler-local expression identity. The VIR pass recreates it after evaluating the call. The mutable scalar identity body now proves its entry and exit relation for arbitrary admitted states. The checks cover ordinary frozen scalars and direct reference slots. A move of a mutable reference into a different owner still needs the consumed-place rule. [Frontend](../../rust_verify/src/rust_to_vir_expr.rs) · [Body proof and compiler rule](../../vir/src/loan_check/physical/shared_return.rs)

When a loop replaces a reference, prove the facts that the next use needs, for both zero iterations and a returning iteration. In generated safe function `f20661`, `s0` refers to `x1` on entry. The loop reassigns `s0 = &x1` and reads a different field. The final `get(s0)` used to fail on initialization and on permission for the implicit reborrow. It now verifies with the original references, calls and loop body. The other three previously failing generated sources checked individually were `f1683`, `f13769` and `f20662`. Keyed source corpus (`evidence/tbmon/false_alarms/README.md`)

For a separately declared reference slot, work backwards from accesses in the condition, body and continuation. A later assignment kills the demand on the previous value. On an unconditional continuation retain a requirement shared by both branches. At the loop head include the requirements of exiting and taking another iteration. If the slot is definitely assigned on entry and its assignments draw from known local owners or fields, emit two checked invariants. The slot is initialized. For at least one possible source place, its current tag has that allocation, range, extent, and ancestor relationship, and permits the required read or write. The name of the current loan can change. When the source is an indirect reborrow, the rule above can retain the necessary permission without an exact projection. Other unrecognized assignments leave origin inference open. Both clauses must hold on entry and at exit from every completed iteration. [VIR inference](../../vir/src/loan_check/physical/loop_refs.rs) · [Monitor predicate](../../vstd/loans.rs)

In `select_source`, zero iterations retain `&a` and every positive iteration assigns `&b`. The native loop contains the disjunction over the tags of `a` and `b`. In `overwrite_before_use`, the assignment after the loop replaces the old reference before its next read, and the loop carries no permission clause for it. In `write_after_loop`, the post-loop store requires a write permission. The compiler, stock Verus and seeded Miri agree on the return values for loop lengths zero, one and two in all four reference-slot loop examples. Source (`evidence/tbmon/false_alarms/reference_declarations.rs`) · SST and execution regression (`evidence/tbmon/false_alarms/check_declarations.py`)

Consider `r = &p.b; while i < n { if take { seen = *r; } i += 1; } r = &other;`. Only one branch reads the reference, and the assignment after the loop changes its origin. The original backwards analysis dropped the conditional demand and used all assignments in the function when trying to identify the origin. Verus then failed both the initialization check and the read inside the loop on a safe program. The compiler now remembers a direct borrow of a live local or field at the point of assignment. If the loop only reads through these tags, it carries the initialization bit, the reference's actual origin and its read permission through the loop. Every clause is checked on entry and on each backedge. A potential write or an effectful call before the loop discards the recorded facts. A store or retag inside the loop requires a different induction rule. The rule also handles the generated function `f6272`, which reads a field reference and a mutable scalar reference in one branch. [Compiler rule](../../vir/src/loan_check/physical/loop_refs.rs) · Generated case, native SST and twelve executions (`evidence/tbmon/false_alarms/check_conditional_reads.py`)

For an arbitrary unprotected watch, `read_keeps_reference` proves that a read preserves the incoming reference fact even when it goes through a different pointer. The write control takes the same entry fact, writes through the owner, and fails the claim that the shared loan stays readable. This explains why classifying the loop's emitted effects is part of the rule. Preservation proof and write control (`evidence/tbmon/false_alarms/conditional_read_watch.rs`)

A loop moving a slice cursor may need the author to specify its current span. A failed induction step identifies a missing proof obligation. Classifying it as an invalid access requires a reachable execution. [Moving slice example](VERUS-LOANS-USER-GUIDE.md#carry-a-moving-slice-through-a-loop)

The initializer also supplies an origin when the author writes `let mut r = &mut a`. In `pick_loop` the body can assign either `&mut a` or `&mut b` to `r`. The first pass skipped the loop invariant for a reference initialized at its declaration. Verus then failed the write through `r` and the owner read after the loop. The compiler now records the initializer along with subsequent assignments, marks the slot initialized, and proves the alternatives at loop entry and exit. A second case assigns only `&mut b` inside the loop. Zero iterations still require the `a` alternative. Both functions verify, and their six results for zero, one and two iterations agree with stock Verus and seeded Miri. [VIR inference](../../vir/src/loan_check/physical/loop_refs.rs) · Original case and control (`evidence/tbmon/false_alarms/check_initialized_loop.py`)

**Distinct owners at a loop head.** In the gallery's nested addition loop, `x` and `y` are separate locals. Each iteration calls `add_to(&mut x,&y)`. Giving the loop only each pointer's width, bounds and ancestry admits an induction state in which the two allocations coincide. In that state protection of the source prevents the destination write. Record each live local owner's allocation site in the loop invariant. Distinct sites then imply distinct allocations using one equality per owner. The induction proof checks both arguments, the write, both releases and preservation of the two owners. Removing the separation premise fails precisely at the write. The complete nested loop verifies with `--rlimit 40`. At the default budget the solver can still time out in its inner loop. Miri returns the product for all nine tested combinations of zero and nonzero loop bounds. Gallery regression (`evidence/tbmon/modular/check_loop_owner_sites.py`) · Induction step (`evidence/tbmon/modular/loop_owner_sites.rs`)

## Pointers stored in data

A pointer stored in a field, an enum payload, a `Vec`, or behind another pointer must keep
its tag.

**Representation decision.** Extend VIR's existing mutable-reference wrapper with a `Tag` field alongside its current and future values. Introduce tag-bearing VIR wrappers for `&T`, `*mut T` and `*const T`. These compose through the existing struct and enum representations. Every raw pointer has a tag projection, including one derived directly from an owner. Preserve Rust layout and the existing meaning of `old` and `final`. See the [contract primitives and examples](LOAN-CONTRACTS.md).

* Content that changes through a shared reference (cells) keeps its tags with the cell's
  permission token **(untested)**.

**A reference loaded from a record.** Consider `fn project<'a>(p: &'a Pair<'_>) -> &'a u32 { p.stored }`. On the measured target the record occupies 24 bytes, the slot containing the reference occupies eight bytes at offset zero, and the referenced `u32` occupies four bytes. Resolved VIR represents the return as a shared dereference of the reference-valued field. The callee checks the slot read through the protected record tag. It then creates the return loan from the tag carried by the *stored reference*. The caller creates its delivery loan on the same referent. Miri shows the protected loan on the record allocation and both new result loans on the original scalar allocation. A proof that substitutes the slot's allocation for the result's fails even when the inline and referenced numbers are equal. [Native VIR rule](../../vir/src/loan_check/physical/shared_return.rs) · Source-free regression and Miri trees (`evidence/tbmon/modular/check_stored_return.py`)

For an immutable local record, a separate ghost tag for each direct shared-reference field suffices. Evaluate its constructor operands once in source order. Then materialize the record and create the field loans in declaration order. In `Links { second: &y, first: &x, inline: x }`, the two borrows for the second operand precede those for the first. The completed record carries fresh children for `first`, then `second`. A shared borrow of the record carries those same field tags through the call. The implementation admits frozen records containing directly stored shared references to supported fixed-width scalars and other supported plain fields. Replacing a record field through a mutable reference, moving the record by value, and loading references through generic containers still need rules. [Constructor lowering](../../vir/src/loan_check/physical/stored.rs) · Author-facing clients (`evidence/tbmon/modular/stored_return_client.rs`)

**What an incoming tag may say.** The first version gave the callee an arbitrary stored tag and allowed it to claim ancestry from a protector that this call would create later. With that impossible input, Verus failed the generated obligation at protector release. The revised entry relation requires that a set watched-loan ancestry bit implies the loan has been created and a set watched-protector ancestry bit implies that protector has been created. Three source-free callers establish these conditions from the actual constructor loans. The callee proves release for every state satisfying the entry relation. The `not_yet_a_protector` proof reconstructs the previously admitted state, and `stored_release_order` checks the ordering of release and delivery under the revised relation. [Entry relation](../../vstd/loans.rs) · Verus model proofs (`evidence/tbmon/modular/stored_return_watch.rs`)

Lean also checks the entry condition that the compiler actually emitted. `LoanStored.existing_exact` evaluates its native SST for all values of the two ancestry bits, the watched loan's state and the protector's creation flag. The control changes the protector-created test to `true`. For a tag that claims ancestry from a protector before its creation, Lean evaluates the original predicate to false and the changed predicate to true. This covers that entry condition. The proof of the callee's full return and release still runs in Verus. Lean theorem (`evidence/tbmon/modular/StoredAncestor.lean`) · Import and mutation (`evidence/tbmon/modular/check_stored_ancestor.py`)

## Lowering to SST and verification conditions

The compiler inserts the checks in VIR. Verus lowers them to SST assertions and calls through its ordinary back end. The independent check starts from the SST that this compiler actually emits.

Consider a proof function that takes an owned token and calls `release(t)`. The token parameter and local can have type `Tracked<Tok>` in their declarations while the argument occurrence at the call has type `Tok`. For this monomorphic record passed by value, the interpreter compares the underlying nominal type and passes the value in a fresh callee slot. It preserves the assertions that check the token's initialization at each move. A control changes just the nominal operand type and must fail to import. This rule covers this by-value representation. A shared reference to a token needs a rule for borrowing its storage. Token gate (`evidence/tbmon/corpus/sst/tracked_import.py`) · Interpreter adapter (`evidence/tbmon/corpus/sst/tracked-value.patch`)

Lean checks `TrackedValue.one_release` and `TrackedValue.second_release_fails` on the compiler's caller and its actual `release` body for an arbitrary token payload. One release returns unit. Two releases reach an assertion failure. To localize it, the runner relabels the error at the second move in a separate copy, preserving that check's condition. The interpreter reports the new error for every payload in `TrackedValue.second_release_site`. Three scalar theorems cover initialization and conditional reads, including a weakest-precondition proof using `vcgen`. Equivalence between the whole compiler pass and Tree Borrows remains open. Token theorems (`evidence/tbmon/corpus/sst/TrackedValue.lean`) · Scalar theorems (`evidence/tbmon/corpus/sst/TrackedScalar.lean`)

For physical bounds, `LoanSpan.in_bounds_exactly` evaluates the emitted spec body of `vstd::loans::in_bounds`. For arbitrary integer endpoints it returns true exactly when `alloc_lo ≤ lo ≤ hi ≤ alloc_hi`. An empty span at the allocation end passes. A span crossing that end by one byte fails. Changing just the final comparison from `≤` to `<` makes the empty-end control fail. This establishes the bounds predicate. Establishing that every access calls it with the right pointer and width still requires a statement-level proof. Importer and control (`evidence/tbmon/corpus/sst/span_import.py`) · Bounds theorems (`evidence/tbmon/corpus/sst/Bounds.lean`)

An isolated frame calls `vstd::loans::initial_state`. Its contract allows every choice of loan, protector, allocation and byte. Its proof body constructs one particular choice to witness that the contract is satisfiable. Running that body concretely tests only that choice. To establish an all-watches result, quantify over the four choices, initialize the monitor with them, and show that this is precisely the family allowed by the exported contract. A negative example can give one concrete choice and show which check fails. [Initial state and contract](../../vstd/loans.rs)

The complete SST for `physical_scalar::read_param` reaches a proof-mode `Stm::Call` before the first access. Its destination is the caller's monitor. The compiled vstd supplies a bodyless declaration with the postcondition `m == mon0(m.w, m.t, m.la, m.l)`. The Shift importer stops there with `expected a direct executable call`. The regression saves the whole function and a reduction containing just this original statement, its declarations and the postcondition. Both give the same diagnostic. Extending the importer requires a rule for reasoning about every result satisfying that postcondition. Whole function and single-statement reproducer (`evidence/tbmon/modular/probe_physical_statement.py`)

The normal-return contract of this one proof call now has an independent interpretation. `InitialWatch.post_exact` reads the actual exported postcondition, follows its call into the native definition of `mon0`, and compares the entire result with the initial monitor for its own four watch choices. `every_watch` proves that every choice meets the contract. `continuation_iff` shows that proving a continuation for all those choices suffices for every admitted result with well-typed watch fields, provided the continuation respects structural equality. A control that substitutes the protector for the watched loan still passes an all-zero test and excludes a valid choice with different names. The next two checks apply this contract to the allocation and shared read in the enclosing function. Proof (`evidence/tbmon/modular/InitialWatch.lean`) · Typed importer and controls (`evidence/tbmon/modular/check_initial_watch.py`)

Lean now checks the next five native statements in `read_param`. They construct the owner's eight-byte tag, evaluate `fresh_ok`, assert it, repeat the condition as an SST assumption, and update the monitor with `after_alloc`. The importer checks the assign destinations and their types, expands the native definitions and resolves struct fields by name. A struct update can list its fields in a different order from the declaration. `AllocationWatch.admits` proves the resulting tag and every monitor field for arbitrary choices of loan, protector, allocation and byte. `from_contract` composes this with the proof-call postcondition for continuations that respect structural equality. Changing the root assigned by `after_alloc` is observable when watching that root. Replacing the assertion with an assumption fails import. Native allocation prefix and tests (`evidence/tbmon/modular/check_allocation_prefix.py`) · Lean theorems (`evidence/tbmon/modular/AllocationWatch.lean`)

For the ordinary Rust body `let r = &x; *r`, the native export contains 22 statements. After allocation, the child tag inherits the parent’s ancestry and also matches its own loan identity. `ChildWatch.after_allocation` proves this for every watched loan, protector, allocation and byte, using the owner and monitor destinations in the same export. The extended importer also executes the shared borrow, read, deallocation, return and functional postcondition using the parallel interpreter’s state and statement semantics. Five concrete choices exercise the first byte, last byte, exclusive upper bound, another allocation and an unrelated loan. Reusing the owner's name for the child fails the borrow assertion. Changing the shared read to a write fails its access assertion on the last byte. A false functional postcondition fails after return. At the shared borrow itself, `BorrowWatch.after_allocation` proves that the compiler's actual assertion succeeds for every watched loan, protector, allocation and integer byte. It checks freshness, the complete bounds and the parent's permission against the emitted SST. The complete scalar execution has concrete witnesses. The parallel interpreter still rejects the bodyless proof call through its original entry point. Native body, controls and diagnostics (`evidence/tbmon/modular/check_physical_read.py`) · Child-tag proof (`evidence/tbmon/modular/ChildWatch.lean`) · Borrow assertion (`evidence/tbmon/modular/BorrowWatch.lean`) · Complete scalar execution (`evidence/tbmon/modular/PhysicalRead.lean`)

## Modularity: signature contracts and safe callers

Travis Hance asked whether an ordinary safe Rust client can call an API we verify
without being verified itself. We can already check a callee on its own against a
declared monitor contract. Travis's question is what the client's Rust type checking
alone entitles it to assume about that call.

### Signature contract (rule SC)

* **SC1.** For any safe function type, the goal is a contract that captures what
  well-typed clients may do across the call. For `fn f<'a>(x: &'a X) -> &'a Y`, on
  normal return the client may use the result as a shared reference to a valid `Y`
  for `'a`.
* **SC2 (open).** Derive that contract from the full public type, including reference
  kinds, parameter and result types, lifetime binders and outlives bounds. The rule
  must account for references stored inside arguments, mutable references, multiple
  lifetimes, generics and interior mutability.
* **SC3.** The same lifetime relationship permits several origins. An implementation
  can return a field of `x`, follow a longer-lived reference stored inside `x`, or
  return a reference into a global cache. All three support the client's read.
* **SC4.** A proof that needs a particular origin or effect, such as “`r` points into
  `x`” or “the call writes only to this field”, needs a checked or explicitly trusted
  guarantee covering that call.

* **SC5 (public safety and refinements).** For a safe API, write `P_sig` for the public admission condition and `Q_sig` for the safety guarantee on return. If verification uses an implementation contract `P_impl, Q_impl`, check that every `P_sig` state satisfies `P_impl`, and that returning from such a state with `Q_impl` establishes `Q_sig`. A conditional guarantee with an extra premise can help a verified client. The safety of other typed clients must still follow whenever `P_sig` holds. An ordinary functional precondition, for instance a bound needed to prove a particular result, may have a narrower domain than this safety guarantee.

The tested client reads the result of a separately compiled `fn(&Pair) -> &u32` after the call returns. To prove its last byte is adjacent to the beginning of the right field, the client uses the provider’s body-proved field selection. Replacing that provider by one that can choose either equally valued field makes that assertion fail for an unknown selector. That failure asks for information about the result's location. It supplies no evidence of a reachable invalid read. Extending the first sentence to **every** safe client without verifying the client's body requires a semantic typing proof for the complete supported fragment and a correspondence between the compiler's events and the model. Source-free field clients and controls (`evidence/tbmon/modular/check_surface_spans.py`)

#### A public postcondition on the returned span

Consider a `#[repr(C)] Pair` with two `u32` fields. A library can give a verified client a name for the first field's range. Here the client can name `first_range`. Only the defining module can unfold it.

```rust
pub closed spec fn first_range(r: Span, p: Span) -> bool {
    r.alloc == p.alloc && r.lo == p.lo && r.hi == p.lo + 4
}

pub fn fixed(p: &Pair, _left: bool) -> (r: &u32)
    ensures *r == p.left && first_range(span(r), span(p)),
{ &p.left }
```

1. **At the provider**, keep the ordinary value conjunct in the value contract. In the spatial conjunct, resolve observations by the identities of the formal parameter and return binding. For each normal return, evaluate the result, carry its tag through release of the argument protector, and emit an assertion in typed VIR. Its native SST condition is `first_range(span_of_tag(return_tag), span_of_tag(incoming_tag))`, guarded by admission of the incoming monitor when necessary. A body returning the second field on one branch fails at the author's `ensures`. Checking the first branch alone would certify a false contract.
2. **At export**, publish the typed spatial clauses under the provider's resolved function identity when the whole-crate verification with lifetime checking has certified its physical return effect. Keep them separate from the ordinary exported value contract. An initial export, an unchecked provider, or a provider failing its proof supplies no certified spatial clause. The test replaces a previously successful export at the same path to check that failure cannot leave the old clause available.
3. **At the caller**, evaluate the arguments once in Rust order, save their values and tags, and establish the protected call's entry condition. After normal return, instantiate the clause with the saved argument tag, saved scalar operands and transferred result tag. Emit an SST assumption under the caller's admission condition. Observing either span introduces no Rust borrow. With equally valued fields the importing client proves `assert(first_range(span(r), span(base)))`. Removing just that conjunct from the provider leaves the executable code, value contract and inferred field effect intact. The same client then fails at that assertion. Provider (`evidence/tbmon/modular/public_span_api.rs`) · Client (`evidence/tbmon/modular/public_span_client.rs`) · Checks with the provider source removed (`evidence/tbmon/modular/check_public_spans.py`)

The implemented fragment covers statically resolved, monomorphic executable functions with one reference parameter, a reference result and optional Boolean or integer operands, when the physical pass establishes the return tag on every path. Shared providers can select a field using a saved Boolean. Mutable providers can return the incoming referent or a supported fixed field. General spatial preconditions, public read/write permissions and multiple reference inputs need additional rules. Lean checks the emitted body of `first_range` for arbitrary allocation identities and offsets. Correct binding at the function and call, and the theorem about every safe Rust client in SC2, are separate proof obligations. [Contract binding](../../vir/src/loan_check/public_spans.rs) · Lean theorems (`evidence/tbmon/modular/PublicSpan.lean`)

**Mutable return.** In `second(offset, p: &mut Pair) -> (r: &mut u32)`, the author can state both `field_at(span(r), span(old(p)), offset as int)` and `final(p).right == *final(r)`. The first identifies a byte interval. The second describes the value in the owner when the caller finishes using the returned reference. The implementation must preserve both facts across the same call.

* In typed VIR, the operand of `span(r)` reads the place `DerefMut(Local(r))` in spec mode. In `span(old(p))` the base of that dereference is a temporary holding `Old(ReadPlace(Local(p)))`. Check the resolved local and the pointee type. Bind the result to the returned tag and the entry observation to the saved incoming tag. Observing `span(&r)` would ask about the slot holding the reference. Observing `span(final(p))` would ask for a binding at a different time. Both receive an unsupported-observation diagnostic. The ordinary value and prophecy conjuncts continue through the standard Verus lowering.
* At the call, keep the mutable borrow at its existing evaluation point, including two-phase reservation when present. Save the incoming tag there. Capture scalar operands used by the spatial contract at operand evaluation, so the contract can use the same values after the call. Check the entry condition, invoke the callee, apply its proved return effect, and instantiate the spatial clause on the transferred tag and saved input. The caller may use the returned reference for a subsequent write. Provider (`evidence/tbmon/modular/public_span_mut.rs`) · Caller (`evidence/tbmon/modular/public_span_mut_client.rs`)
* With both fields initially equal, the caller proves the closed field predicate, writes through the result, and proves which value the owner contains afterward. Dropping the exported spatial clause leaves the field effect and ordinary prophecy clauses intact. The two clients then fail at their respective field assertions. A separate control claiming the old value after the write fails at the value assertion. The native entry checks encode byte offsets 0 and 4. Lean evaluates the compiled predicate at both offsets for arbitrary base addresses and rejects the first-field promise for the second offset. Source-free regression (`evidence/tbmon/modular/check_mutable_public_spans.py`) · Lean proof (`evidence/tbmon/modular/MutablePublicSpan.lean`)

**Conditional mutable returns carry the reborrows on the selected path.** Compare `&mut p.left` with `if choose { &mut p.left } else { &mut p.right }`. Counting the explicit borrow in the source gives one on every path. Unoptimized MIR contains three mutable borrow operations in the direct provider. The conditional contains three on the left arm and two on the right arm, followed by two more between the join and the return place. Each access through a returned reference may therefore have a different set of ancestor loans even when the selected field is the same. For this source, both pinned rustc and the Miri nightly produce counts of 3, 5 and 4. In three identically shaped callers, Miri shows 4, 6 and 5 new tags between function entry and delivery to the caller. Every write reaches the intended field. These counts describe the tested compiler output.

When `borrow_mut_vir` forwards `DerefMut(Temporary(e))`, record the reborrow on the surviving VIR expression's compiler-local ID. This applies to calls, blocks and conditionals. A borrow elided inside a surviving `BorrowMut` executes *before* it. A reborrow attached to the value of a block or an `if` executes *after* the selected operand. Mode checking can wrap the same expression in `EvalAndResolve` using the same ID. Consume that history once and preserve the resolution of the Rust value.

The recorded histories explain the unequal paths. Each arm has a projected field borrow and an adjustment. The left arm has a further adjustment on its block. The `if` and the function-body block each contribute one more. The outermost adjustment is the transfer into the return place. Allocating another loan for that transfer would count it twice. The public effect needs the selected sequence, the returned extent and the released argument protector. A summary that exports only the selected offset loses the ability to watch an intermediate ancestor. Candidate 13 diagnosed the missing path before certifying the spatial clause.

The implemented rule handles a tail conditional whose guard copies a Boolean parameter and whose leaves reborrow fixed-width scalar fields of the same frozen record. The provider checks each selected reborrow, starting with the projected argument tag. It checks the public range clause and the exit state after releasing the argument protector. The caller saves the guard when that argument is evaluated. Its imported effect selects a field offset and an ordered sequence of distinct fresh loan names. It replays that sequence on the incoming state, releases the argument protector, and retags delivery to the caller. Only the selected path needs fresh names. A field read or a call used as a mutable-return guard needs its own event at the point of evaluation.

On candidate `7af4a731bbe6`, the native transitions match the 5/4 branch counts, the parent of every reborrow, its byte range and the released protector. The provider verifies the spatial and value clauses. After removal of the provider source, a caller verifies the selected span, the write through the reference and both owner fields after the loan ends. Changing the right arm's advertised offset from 4 to 0 fails at the provider clause. A separate Verus proof checks an admitted watch on an intermediate loan. Omitting that loan preserves the returned interval and changes the ancestry bit. Conditional source (`evidence/tbmon/modular/conditional_mut_return.rs`) · Reference and compiler test (`evidence/tbmon/modular/check_conditional_mut_return.py`) · [Frontend](../../rust_verify/src/rust_to_vir_expr.rs)

**Leaking a box.** Compare `Box::leak(b)` for an incoming box with `Box::leak(Box::new(value))`. Both return the boxed value by reference. Only the second program allocates new storage during this call. The physical rule must consume the box at its source, transfer the tag and extent of the existing allocation to the result, and keep that storage live after return. Whether it is fresh depends on where the box came from. The candidate's trusted vstd specification states the value relationship `&*result == &*b`. Verus uses it to check the provider's value postcondition. Its caller cannot infer physical identity or freshness from that equality. In the original six-provider fixture, `Box::leak(Box::new(pair.left + pair.right))` now reaches the addition's overflow check. At a bounded sum it verifies the value. The pinned rustc MIR reads both fields, checks the sum, calls `Box::new`, moves that box into `Box::leak`, and converts the mutable result to a shared reference. In the pinned Miri build, each of two calls returned a fresh four-byte allocation. Its root had 19 reserved descendants followed by two frozen descendants, including delivery to the caller. The creation sites include code inside the allocation library. A third call leaked an incoming box and preserved its existing root. A physical contract for `Box::leak` must account for a watch selecting an internal ancestor that survives return, or prove that hiding such ancestors preserves the observable checks. Hard-coding this nightly's sequence would give no justification for a different library build. These runs establish the reference behavior. The compiler's physical effect for this operation is still open. Two fresh calls and an incoming box (`evidence/tbmon/modular/check_box_origin.py`) [Value specification](../../vstd/std_specs/smart_ptrs.rs) · Incoming and fresh boxes (`evidence/tbmon/modular/box_return.rs`)

**Several shared arguments may designate the same bytes.** In `sum(a: &u32, b: &u32)`, evaluate both operands in Rust order. Keep each tag, create a distinct protector for each formal parameter, then check the body reads in order. Calling `sum(&x,&x)` creates two sibling branches over the same four bytes. Miri shows two simultaneously protected leaves. A callee that only reads `b` still protects `a` on entry. A callee taking `(&u8,u8,&u16,&u32)` can read its three referents in a different order or read one twice. The compiler derives that sequence from unconditional reads in typed VIR and checks it against the body. The exported contract retains the Rust argument positions, widths and read order. A caller checks it after all its arguments have been evaluated. Source (`evidence/tbmon/modular/shared_parameters.rs`) · Three separately compiled clients (`evidence/tbmon/modular/shared_parameters_client.rs`)

Multiple protectors change the return rule. Miri's `on_stack_pop` performs the end access for each live allocation in creation order. Only after all those accesses does `end_call` remove the frame's protector tags. Repeating the previous single-argument operation would clear the first protector too early. The compiler now checks each end access with the protector flags still set, then clears the flags. The one-protector operation composes these two steps. A watcher selecting the first protected loan and the second protector distinguishes the intermediate states. Deleting the second end access from the SST contract fails the trace check. The arbitrary-state callee proof and source-free callers cover multiple frozen scalar references with straight-line bodies. A returned argument chosen from several inputs, branch conditions that read through a reference, and unwind cleanup need additional rules. [Miri stack-pop rule at the inspected revision](https://github.com/rust-lang/miri/blob/c12096bae69a1c531cc4f995a01174170230cc1c/src/borrow_tracker/mod.rs#L347-L380) · Compiler, Miri and controls (`evidence/tbmon/modular/check_shared_parameters.py`)

**Mixing mutable and shared scalar arguments.** For `add(d: &mut u32, s: &u32) { *d += *s; }`, the expanded VIR reads `s`, reads `d`, then writes `d`. In `*d = d.wrapping_add(*s)` it reads the receiver first. Preserve both orders in the exported effect. The caller evaluates operands in Rust order, saves each actual tag there, then creates and checks the argument protections after operand evaluation. Keep mutable operands under the original call so Rust's two-phase adjustments still apply. The callee proves the effect for an arbitrary admitted incoming monitor. The argument's mutability determines the entry protection. The body determines whether it writes. Source (`evidence/tbmon/modular/mixed_parameters.rs`) · [Compiler rule](../../vir/src/loan_check/physical/shared_group.rs)

For `add(&mut p.left, &p.right)` on two adjacent four-byte fields, watch the mutable argument's loan at a byte in `right`. Creating the shared argument reads that byte. Miri changes the mutable loan's lazy reservation there to a conflicted reservation, even though no access through the mutable argument touched that byte. At a byte in `left`, the later store activates the mutable loan. Apply the watched-byte test to the **current access** and carry the loan state at that byte. Filtering by the watched loan's original field would miss the first change. The Verus regression checks both halves for every byte of this record. A swapped field predicate fails. Four providers and five calls in separately compiled clients pass. Nested loops that repeat such calls need enough invariant information about the owners and newly created protectors. A failed call obligation in a loop is insufficient evidence to report UB. Bytewise proof (`evidence/tbmon/modular/mixed_parameters_watch.rs`) · Source-free clients and Miri (`evidence/tbmon/modular/check_mixed_parameters.py`)

**A guard can depend on a Boolean argument.** In `copy_if(flag,dst,src,last)`, the shared and mutable arguments receive protectors on either path. Reading `src` and writing `dst` occur only on the true path. Record the source parameter and its required Boolean value on each access. Nested conditions form a conjunction. Save each actual guard value **when its Rust operand is evaluated**. In `copy_if(flag, &mut x, &y, { flag = !flag; flag })`, re-reading the caller's variable at callee entry would choose the other path. Resolution inference sometimes represents a test as `if c { true } else { resolve(...); false }`. The pass recognizes this Boolean identity when both arms contain only the generated resolution assumptions, and preserves them in the verification body. This treatment still relies on Verus's resolution for functional reasoning. The compiler checks the post-state against each actual branch. Miri observes a reserved destination on the skipped path and an active destination after the store. Three source-free clients exercise nested branches and two shared arguments that alias. A guard reassigned inside the callee or loaded through a reference needs a separate value-flow rule. Guarded bodies (`evidence/tbmon/modular/guarded_parameters.rs`) · SST, separate callers and Miri (`evidence/tbmon/modular/check_guarded_parameters.py`)

The same rule applies to a single mutable scalar. In `store_if(x,take,value)`, `take == false` still protects and releases the argument. The caller needs no permission for a body write on this path. An incoming protected shared reader on the same four bytes distinguishes the two contracts. Entry succeeds on the skipped store and fails on the taken store. Miri observes a reservation through return when the store is skipped and activation when it executes. In `if *x == 0 { *x = 9; }` the condition observes a referent value. The current fallback requires permission for a possible write on entry. Author inputs and independent checks (`evidence/tbmon/modular/check_conditional_scalar.py`)

**Returning a mutable field.** For `fn right(p: &mut Pair) -> &mut u32 { &mut p.right }`, the protected argument covers all eight bytes. The written field borrow, the adjustment on the tail expression and the reborrow into the return place each create a fresh unprotected mutable child on bytes `4, 8)`. The pinned rustc's unoptimized MIR has all three assignments. Upstream VIR folds the first two into one `BorrowMut(Field(..))`. Recover the written borrow from the compiler-local adjustment identity, evaluate the field once, and check the three creations in parent order. Retain the enclosing `EvalAndResolve` in Verus's value program. Check the returned tag and monitor after releasing the argument protector. The serialized effect includes the field offset, width and contributing record layouts. The caller checks entry after operand evaluation, applies this effect, retags delivery and checks each use through the delivered tag. The result's lifetime alone gives no field offset. [Provider and contracts (`evidence/tbmon/modular/mutable_fields.rs`) · [VIR return lowering](../../vir/src/loan_check/physical/shared_return.rs)

Three independently verified providers select the left, right or nested right field. After removing their source, three callers verify a read, a write through the result and the preserved sibling value. A Miri run on the same provider bodies with tag garbage collection disabled confirms each parent and byte interval. A read leaves the field reserved. A write activates the selected bytes and leaves the adjacent bytes of the argument reserved. A Verus control watches the intermediate loan and distinguishes its omission. The current rule requires one mutable input, matching represented lifetimes, a concrete padding-free frozen record, a fixed projection and the observed tail adjustment. The functional assertions using `final` still rely on upstream resolution. Independent justification remains R4. Source-free clients (`evidence/tbmon/modular/mutable_fields_client.rs`) · MIR, SST and Miri comparison (`evidence/tbmon/modular/check_mutable_fields.py`) · Byte and ancestry controls (`evidence/tbmon/modular/mutable_field_watch.rs`)

**Reading and writing fields through a mutable argument.** For `fn copy(p: &mut Pair) { p.right = p.left; }`, establish the argument protector over the whole pair. Read the four bytes of `left`, write the four bytes of `right`, then release the protector. For `p.left += p.right` the right-hand side is read first, the previous left value is read next, and the left field is written last. The compiler derives this ordered sequence from the typed places in the body. It serializes each projection, byte offset, width and access kind together with the rustc layouts it used. A client importing the effect checks those layouts. [Compiler rule](../../vir/src/loan_check/physical/record_effect.rs) · Three provider bodies (`evidence/tbmon/modular/record_accesses.rs`)

The caller must establish `record_entry` for the ordered accesses and protector release. At each access check the entire projected span against the argument, including bytes outside the chosen watch. An argument into a larger allocation can end before the allocation does. The callee proves the advertised final monitor for every admitted initial state. The test removes the providers before checking two clients. In Miri, copying left to right leaves the argument's left bytes reserved and activates its right bytes. A control that allows a field just past the argument fails even when the allocation is large enough. This rule currently covers straight-line reads and writes through one mutable, concrete, padding-free frozen record, with a scalar or unit result. Branch-dependent effects and multiple pointer arguments need further rules. Reproduction and controls (`evidence/tbmon/modular/check_record_accesses.py`)

**Returning an immutable static.** In `fn get<'a>(_p: &'a u32) -> &'a u32 { &GLOBAL }`, the lifetime permits returning a reference to the static. Its physical origin comes from the resolved `StaticVar` in the body. For a concrete immutable scalar, identify the item by rustc's crate and item portions of its `DefPathHash`. Keep its allocation identity in the exported effect. A second static with the same spelling in another module and the same value has a different allocation. In the pinned rustc's MIR the address constant, the shared reborrow and the assignment to the return place form a chain. Emit a frozen child of the static root for the constant and one child of its predecessor for each reborrow. Releasing the argument protector uses the argument tag. Delivering the result creates a fourth child at the caller. Source with two statics (`evidence/tbmon/modular/static_returns.rs`) · Miri creation sites (`evidence/tbmon/modular/check_static_origin.py`)

For `a = get(&local); b = get(a)`, initialize the named static once in a frame that starts from the empty monitor. At entry to a function with an arbitrary incoming monitor, require that the static already exists and its bytes admit a shared read. Preserve the existing tree across both calls. On the second call the protected argument descends from `a`, and the result starts a fresh chain from the same root. A reachable active permission has already accessed its watched byte. Without this invariant the abstract entry condition admits a protected active loan with no prior access, and the solver can produce a spurious failure at the static borrow. The caller must establish the invariant as part of `static_world`. This rule covers named, immutable, non-thread-local fixed-width scalars with positive extent. [Monitor relation](../../vstd/loans.rs) · Source-free callers (`evidence/tbmon/modular/static_return_client.rs`) · Compiler, rustc MIR, Miri and negative controls (`evidence/tbmon/modular/check_static_returns.py`)

**Where the entry condition belongs.** Consider a public safe `fn observe(x: &u32) -> u32 { *x }`. A safe Rust caller may pass a reference to zero. With `--check-loans -V check-api-safety`, Verus accepts the ordinary value postcondition `ensures r == *x`. Adding `requires *x > 0` produces a safe-API error at the declaration. With the safe-API check disabled, the same body verifies under that extra assumption. The compiler's loan check must therefore give the callee a separate internal premise about the incoming monitor and parameter tags. For a verified call, generate an obligation establishing that premise from the caller's actual state. For an ordinary safe caller, the open theorem must establish it from typing. Adding a user-facing `requires readable(x)` would merely transfer that obligation to an unverified client. Upstream's safe-API check also checks some trait declarations and implementations. Its checks do not establish the typing theorem for our monitor. [Upstream implementation](../../vir/src/safe_api.rs) · [Upstream regression cases](../../rust_verify_test/tests/safe_api.rs)

**A shared scalar passed to a leaf function.** For `observe`, let `m` be the caller's monitor, `p` the tag of its argument and `n` the new call's loan name. Entry requires a four-byte span and permission to take the fresh protected shared borrow. The compiler introduces arbitrary values for all three in VIR. Each generated loan obligation is an implication from this entry condition. The function's own functional proof has no extra assumption. On entry the compiler checks and creates the protected argument. At `return *x` it checks the read through the child tag, saves the value, checks release of the protector, and checks the final monitor against `shared_scalar_exit(m, p, n)`. An early return performs the same checks on its own edge. [Compiler pass](../../vir/src/loan_check/physical.rs) · [Argument and return relations](../../vstd/loans.rs)

The entry borrow itself reads the bytes of this frozen type. For this monitor, further reads through the same protected argument leave that state unchanged. The callee must still check each read. A loan already active at the watched byte can become frozen when the argument is passed, even if the body is empty. The concrete witness in `foreign_read` satisfies the entry condition and proves this permission change. An added assertion that the old permission survives fails. The native SST regression also checks zero, one and two body reads, a conditional early return, and that adding `ensures false` to the source fails. This implements the callee side for a leaf with one shared, fixed-width frozen scalar reference and supported scalar operations. The mutable-scalar extension is described below. Returned references, interior mutability at this boundary, and the ordinary safe-client theorem are further obligations. Source (`evidence/tbmon/corpus/sst/shared_boundary.rs`) · Native SST and controls (`evidence/tbmon/corpus/shared_boundary.py`)

**What the caller proves.** In `let r = &value; observe(r)`, Rust evaluates an implicit reborrow of `*r` for the operand. The compiler checks that reborrow, saves its tag, and proves the callee's entry condition on the caller's current monitor. After normal return it updates that same monitor with the checked exit relation. In `observe(&value)` the pinned rustc's unoptimized MIR has two borrows, first of `value`, then through the temporary reference. The candidate emits both before the protected call. Two consecutive calls get distinct fresh loan names. This implementation requires a direct static call, a frozen scalar referent, supported argument expressions, and a caller that can account for its local allocations. Source-free callers and operations (`evidence/tbmon/corpus/lifetimes/shared_client.rs`) · Check on the compiled crate (`evidence/tbmon/corpus/physical_import.py`)

**When a caller can use the effect.** Upstream writes the ordinary exported VIR before borrow checking and SMT verification. An exported file can therefore exist after a proof failure. The candidate publishes the shared-scalar effect after a successful whole-crate verification with lifetime checking. The exported fact identifies the argument position and byte width and selects the entry and exit relations checked on the body. The four client functions have been verified after removing the provider source. Their SST contains a declaration with no executable proof body, a call-entry obligation and a monitor update after the call. Repeating the import after skipped verification, a partial verification or a failed proof gives `missing_call_contract` at the call. The ordinary functional postcondition can still verify in these experiments. This coverage status identifies a missing physical proof. It does not diagnose a reachable invalid access. [Export timing](../../rust_verify/src/verifier.rs) · Provider controls (`evidence/tbmon/corpus/physical_import.py`)

**When a mutable scalar argument needs write permission.** In `idle(x: &mut u32) {}` the argument retag reads the frozen scalar and creates a protected reservation. In `set_two(x: &mut u32) { *x = 2; }` the store must also be permitted. The `protected_reader` control constructs a monitor state from allocation and a protected shared borrow. In that state another protected mutable reservation can read the scalar. A write would invalidate the protected reader. Requiring write permission for both functions would reject the idle call in the model. Requiring only the reservation for both would miss the obligation at the store. Source and concrete witness (`evidence/tbmon/corpus/sst/mutable_boundary.rs`)

For a leaf with one mutable reference to a frozen scalar the compiler proposes one of three effects. A read-only body needs a permitted reservation. A body that writes needs a permitted reservation and write. Every normal exit must establish the specified relation on the incoming monitor. For this restricted type, further reads after entry leave the pointwise state unchanged. After one write, further reads and writes through that same argument leave the state reached by the first write unchanged. If a write is conditional and its condition is absent from the exported contract, the caller must allow either result. This default can require write permission even on a path that skips the store. That is a precision limit when a verified caller needs a path-specific effect. The ordinary-safe-client theorem and returned-reference rules remain open. [Monitor definitions](../../vstd/loans.rs) · Callee and caller regressions (`evidence/tbmon/corpus/mutable_boundary.py`)

**An early return changes which accesses a caller must admit.** In `if done { return *x; } *x = v; *x`, the first read belongs to the `done` path. The store and last read belong to `!done`. While walking typed VIR, collect the Boolean input conditions on each continuing path. At a return, first visit the return operand under that condition, then remove that path from the paths that reach later statements. At a branch join retain the paths that can continue. Function exit still checks the end accesses before releasing the protectors. The exported effect applies the same guards to the caller's saved argument values. A nested branch regression checks the functional result, one source-free client and all four Boolean inputs under Miri. A shared reader can exclude the path that stores while permitting the early-read path. Conditions outside the supported Boolean fragment need a coarser effect or a different contract. Native effect and controls (`evidence/tbmon/modular/check_early_returns.py`) · Protected read and optional write (`evidence/tbmon/modular/check_conditional_scalar.py`)

**What survives an isolated loop.** Consider `fill_scalar(x, n)`, which writes 6 through the same protected `&mut u32` on each of `n` iterations. If `n` is zero, the monitor still has its state just after entry. After the first write, further writes through this argument leave the same pointwise state. These are the two possibilities in the generated loop invariant. For a shared scalar read repeatedly, entry already read the argument and one state suffices. In both cases the invariant also carries the argument tag and the admitted entry condition. Verus checks the invariants on entry and on every backedge. The author supplies only the ordinary value invariant and termination measure. A loop that creates fresh borrows or changes the referent needs a different invariant. Programs (`evidence/tbmon/corpus/sst/scalar_loops.rs`) · Loop and call checks (`evidence/tbmon/corpus/scalar_loops.py`)

The client `fill_scalar(&mut value, n)` exposed a separate lowering error. The pass initially reported `no_local_owner_selected` even though Verus proved the client's functional postcondition. This call reaches VIR with a `TwoPhaseBorrowMut` operand. The scan that selects local allocations must visit this form as well as `BorrowMut`. With that change the native caller allocates a tag for `value`, checks the argument borrow and applies the loop function's exported effect. Both the shared and mutable clients verify after removal of the provider source. Source-free clients (`evidence/tbmon/corpus/lifetimes/loop_client.rs`)

### Worked example with `Pair`

The fixture gives `any_f` an explicit contract and checks clients against that
declaration. Its Rust signature is `fn f<'a>(x: &'a Pair) -> &'a u32`, where `Pair`
contains two `u32` fields. The table gives the fixture's contract for one arbitrary
watched loan, protector and location. The model assumes its designated immutable
static stays readable.

| Part | Says |
|---|---|
| requires | a read through `x` is allowed; the loans the call will create do not exist yet |
| ensures, loans the caller had | they saw reads through `x`, nothing else |
| ensures, the result `r` | `r` is in bounds and designates exactly one `u32` (A1); and it covers part of what `x` covers and sits below `x`, or it points to a static, or it points into an allocation that the call created and did not free |
| ensures, loans the call created | none is still protected |

Here is a safe implementation of the same Rust type that falls outside the fixture's
three origins. When `CACHE` was initialized before the call, the returned `u32` lives in
the box's existing heap allocation. The static holds the box.

```rust
static CACHE: std::sync::OnceLock<Box<u32>> = std::sync::OnceLock::new();

fn lookup<'a>(x: &'a Pair) -> &'a u32 {
    CACHE.get().map_or(&x.a, |value| value.as_ref())
}
```

A caller that reads the result can use either branch. A caller that needs the result
to overlap `x.a` would need the API to guarantee that fact.

### Status

| Question | Status | Evidence |
|---|---|---|
| Q1. Can we check the callee on its own? | The candidate checks five shared scalar, four mutable scalar and three shared-slice callees for arbitrary admitted monitor states. Four hand-instrumented bodies verify against the `Pair` contract (left field, right field, choice by a flag, immutable static). Verus rejects the invalid write through `x`. The positive `fresh` case still fails at the shared borrow after allocation. | Hand-instrumented bodies (`evidence/tbmon/modular/sig.rs`) |
| Q2. What can a verified caller use? | Four source-free caller functions verify using the certified shared-scalar effect and three use certified mutable-scalar effects. Four source-free callers use the shared-slice contract with different lengths, including zero-sized elements. Two reference-returning clients verify using only the explicit contract on `any_f`. A client that writes the owner and then uses the result fails its check. Other examples need a checked refinement giving the exact returned field or the order of accesses. | Declaration and clients (`evidence/tbmon/modular/sig.rs`) · Ordered effects (`evidence/tbmon/verus_tb/cases.rs`) |
| Q3. Does ordinary safe Rust typing suffice for every client? | **Open.** An ordinary Rust client has run against six implementations under native Rust and Miri. The 32,316-function experiment checks whole programs with their callee events. The theorem must show that a safe client's typing establishes the precondition and that the postcondition permits every use its typing allows afterward. | Separately compiled clients (`evidence/tbmon/corpus/README.md`) · Whole-program experiment (`evidence/tbmon/false_alarms/README.md`) |

For Q1 and Q2 the candidate also checks a physical reference across separate compilation. Two providers directly return a shared scalar parameter, one in the first argument position and one in the second. Three clients read the returned reference, including through a separately declared slot and before overwriting the owner. They verify using the exported tag and monitor effect. A fourth safe client calls a provider with the same shared-reference type that returns a static. Its value postcondition verifies, while the physical pass reports a missing call contract. This tests a particular refinement of the type. The theorem in Q3 stays open. Provider, client and export controls (`evidence/tbmon/modular/check_shared_return.py`)

Q1 and Q2 now have compiler evidence for five of the six prepared provider bodies with the same shared-reference signature. They return the left field, the right field, a field chosen by a Boolean, a reference stored inside a field, or a named immutable static. Each body establishes its own refinement. In a separately compiled fixture, five client functions read results from fixed, nested and conditionally selected fields. Three additional source-free clients use the tag carried by a directly stored reference. Two private statics have been tested with the same scalar value. Repeated calls preserve each static’s identity across source-free imports. A separate caller with an incoming shared reference proves the two-call case at a solver limit of 30. The leaked-box provider still needs a checked heap-allocation effect. Its ordinary Rust signature permits that origin. Providers, client imports, and physical coverage (`evidence/tbmon/modular/check_field_return.py`)

The original `read_after_return` takes an already-borrowed `Pair`. Its body now passes the physical checks against each of the five compiled providers above with normal lifetime checking and the default solver limit. The nested caller has its own argument protector. The [call rule](#instrumentation-of-a-call) explains the order of release. This gives evidence for verifying a caller against a separately confirmed provider refinement. A third crate calling that wrapper still needs a contract for the wrapper's combined effects. The original `call_twice` encounters an unsupported pointer-equality conversion. The unbounded leaked-box provider fails arithmetic overflow before an artifact can be exported. Its bounded neighbor and the client that supplies the bound both pass ordinary verification. Original clients and providers (`evidence/tbmon/corpus/safe_calls.py`) · Nested-client regression (`evidence/tbmon/modular/check_shared_frame.py`) · Six-provider matrix (`evidence/tbmon/corpus/provider_candidate.py`)

The current compiler can also ask a well-typed Verus caller for information its own implementation has lost. In `read_unknown`, a verified accessor chooses one of two fields of a borrowed tracked value. The compiled interface currently exports a single field path. An unconditional tracked use of the result reports a missing dependency, even though ordinary lifetime checking accepts the caller. In `read_known_branch` the caller uses the result only on the branch with a known accessor and verifies. This is a Q2 limitation on resource summaries. Q3 concerns ordinary safe Rust clients of executable APIs. For Q3 we need a theorem that the typing rules establish the public call's precondition and license every subsequent use from its postcondition. Provider and source-free clients (`evidence/tbmon/corpus/lifetimes/check_resources.py`)

### What Tree Borrows itself provides

* Tree Borrows guarantees, for an execution that obeys its rules, the behaviour the
  compiler relies on: for example, a reference argument is protected until the call
  returns, and a write that invalidates it during the call is UB. The paper proves in
  Rocq that a set of optimizations is correct under these rules.
* It does not prove that well-typed safe Rust obeys its rules. According to the paper
  (§7, as reported to us; not re-read here), this is extensively tested with Miri and not
  formally proven. It also gives no rule from a signature to a contract for an unsafe
  implementation behind a safe API.
* Q3 concerns this monitor's proposed signature rule. It requires a connection between
  safe typing, Tree Borrows executions and the monitor states allowed at a call.

### Ghost resources and verified clients of concurrency primitives

A permission can pass through ordinary Rust library calls. In the cuckoo table, `let cur_place = path.last().unwrap();` reads an element from an independently owned `Vec<PlaceToFree>`. The same expression on a vector obtained from `cell.borrow(Tracked(&perm))` must retain `perm`. The standard library returns `Option<&T>` between the two calls. The candidate records three trusted operations on the external vstd specifications. Viewing a vector as a slice retains its lender. The reference in the `Some` returned by `first` or `last` retains the slice's lender. On normal return `unwrap` transfers the payload's lender to the result. The frontend checks the declared Rust types and regions. The contract attached to the resolved external item supplies the provenance claim. Identical Rust types on an opaque function give the caller no such claim. Author programs and controls (`evidence/tbmon/modular/option_element.rs`) · [Typed dependency transfer](../../vir/src/loan_check/retained.rs)

The implemented rule covers the standard allocator and plain elements, including records of scalars. A directly borrowed owned vector has no local tracked lender. A vector obtained from a cell carries its caller's permission generation through these operations. The pass can save that generation in an immutable local `Option<&T>` and copy it to another binding. On a branch, the selected payload supplies the saved generation. The executable read in the permission-backed example succeeds before the permission is moved and fails at the read after it is moved in the verification-only comparison. The first implementation also rewrote a conditional `Option` inside a pure assertion. Verus rejected the generated assignments there. Mode checking now marks the control-flow expressions that can carry an ownership obligation. The pass consults that compiler-local mark before introducing a shadow variable. The `logical_use` control can still mention the reference in a pure assertion after returning the permission. This establishes a local resource dependency. Physical vector aliasing, references stored inside elements, and the safe-client theorem remain separate obligations. Comparison with ordinary Verus (`evidence/tbmon/modular/check_option_element.py`)

Verus permissions and resources are ghost values. Their soundness rests on lifetime and
move discipline that rustc checks on the ghost code, and their operations touch no
memory, so Tree Borrows says nothing about them. vstd has 32 such lifetime ties in 12
files. Two kinds:

| Kind | Example | What must hold |
|---|---|---|
| ghost to ghost | `Resource::weaken<'a>(tracked &'a self, ..) -> (tracked out: &'a Self)` | `out` is not used after `self` is consumed or changed |
| exec to ghost | `PPtr::borrow<'a>(self, Tracked<&'a PointsTo<V>>) -> &'a V`, `PCell::borrow_mut`, `raw_ptr::ptr_ref2` | the exec reference is not used after the permission is moved or changed |

The sequential reductions below isolate ownership and lifetime rules. The original basic lock, the reader-writer lock in its enclosing cuckoo-table crate, and FIFO have also been exercised with the compiler's tracked checks enabled and rustc lifetime checking disabled. Their Verus protocol proofs still supply the meaning of each token.

* **GR1. Ghost places are allocations.** A tracked local or tracked field is an allocation
  of a ghost address space. Borrowing it is `borrow_mut` or `borrow_shr`; changing it
  through `&mut` is `write`; moving or consuming it ends every loan of it (as `dealloc`).
* **GR2. Ghost primitives need resource contracts.** When a primitive has no verified
  body, its trusted contract must identify the resource borrowed or consumed and any
  dependency retained by the result. That dependency can be specific to the primitive.
* **GR3. An exec reference can depend on a tracked loan.** Record which tracked
  argument the returned reference borrows. GR10 represents that dependency with a
  second tag in the permission's own allocation. Each allocation has its own tree.
* **GR4. Safe-code rules.** Ghost code has no unsafe operations, and the goal is Verus's
  value reasoning about tokens, so ghost allocations use the stricter safe-code rules.
  There is no Miri ground truth for ghost places.
* **GR5. Only verified callers.** Every caller of a ghost axiom is ghost or exec code that
  Verus verifies. Q3 (typed callers) does not arise for ghost resources; Q1 is trusted
  per axiom and Q2 applies.

The transfer regression adds one empty proof function that borrows a tracked token. In the real lock release, the reader-handle release and the FIFO enqueue operation, place its call immediately before the existing token transfer and then immediately after it in a separate version. The former must verify. In the latter the instrumented caller must fail at the new proof-call argument. These pairs test the caller's ownership at those three program points. Sound transfer between threads and the semantics of the atomic primitives still need justification. Original-program runner (`evidence/tbmon/corpus/resource_examples.py`) · Three transfer pairs (`evidence/tbmon/modular/check_protocol_transfers.py`)

A separate test exercises the lifetime that Travis asked about. Starting with an executable `ReadHandle`, the client calls `let tracked r = h.borrow()`. Releasing a different handle should leave `r` usable. Releasing `h` should invalidate a subsequent tracked use of `r`. A pure spec mention can still read its mathematical value. This tests a different operation from using the consumed token inside the release function. Reader client and ordinary lifetime control (`evidence/tbmon/modular/check_read_guard.py`)

The implemented contract connects the guard, its wrapper and the client.

1. The state-machine property `have reader; guard storage` lends the stored value while its reader token is borrowed. The macro records that token parameter in the contract of the generated external guard. The primitive is trusted. The rule applies to a property with one borrowed token input and one borrowed output.
2. In the provider, `ReadHandle::borrow` passes `self.handle.borrow()` to the guard. The VIR pass checks that the returned reference forwards the guard result and records its lender as the `handle` field of argument zero. This is a structural check on the typed provider body. The provider exports that relation.
3. In the caller, `let tracked r = h.borrow()` saves the generation of the field named by the imported contract. Consuming `h` ends that generation. Passing `r` to a proof function checks that the saved generation is still live. Releasing another handle changes its own generation. A spec observation emits no ownership event.

For the vstd reader-writer lock the result is an executable reference. The provider borrows its reader token, obtains a guarded permission and passes that permission to the cell's borrow operation. The cell wrapper calls `MaybeUninit::assume_init_ref`. Its std specification now says the initialized payload preserves the existing borrow of the storage. The lower-level `PCell::borrow` and the generated single-token `read_guard` already specify which permission lends the result.

The compiler follows static calls in straight-line provider code using those contracts. It follows shared reborrows, inline fields and single assignments to immutable reference bindings, including temporaries introduced by the Verus macros. When a guard lends a value in another allocation, the lender path ends at the guard's token. Fields of the lent value belong to that value's storage. Calls can depend on wrappers declared later in the crate. The pass iterates until it can derive no more contracts. A cycle needs an independently justified lender. An unresolved opaque borrow stays unknown. A completed, fully verified provider with ordinary lifetime checking publishes the derived relations. The reader-writer lock publishes argument zero, field `handle`. A separate client uses that metadata. [Provider rule](../../vir/src/loan_check/returned_dependency.rs) · Checked and incomplete exports (`evidence/tbmon/concurrent/check_guard_exports.py`)

These rules cover one tracked lender. A guard that depends on several tokens must retain every required dependency. General outlives constraints and a theorem for all safe, well-typed clients remain open. Separate-crate reader regression (`evidence/tbmon/modular/check_read_guard.py`)

| Example | Shared memory | What makes it safe | Checked today by |
|---|---|---|---|
| `basic_lock1.rs` | a `PCell` (an `UnsafeCell`) and an atomic, behind `&self` | the cell's `PointsTo` is moved out of an atomic invariant by `acquire` and back by `release`; it is never duplicated | linearity of the token: rustc's move checker; opening the invariant: Verus's masks |
| `cuckoo_hash_table/rwlock.rs` | the same pattern | in addition, `ReadHandle::borrow<'b>(tracked &'b self) -> (tracked val: &'b V)` gives a ghost reference to the protected value (through `read_guard`); it must be dead once `release_read(self)` has consumed the handle, or a writer could take `V` while a reader still holds `&V` | the lifetime `'b`: rustc's borrow checker on the ghost code |
| `state_machines/tutorial/fifo.rs` | cells of a ring buffer | `PointsTo` tokens move between producer, consumer and the state machine (`produce_start`/`produce_end`, `consume_start`/`consume_end`); `self.producer.borrow_mut()` borrows a tracked field | linearity and `&mut` of tracked fields: rustc |

* **GR6. Physical and ghost permissions.** In the `PCell<u32>` example the physical
  read uses a shared `&u32`. Moving the tracked permission produces no write to those
  bytes. The monitor checks the permission loan to distinguish the two orderings.
* **GR7. Two properties must be checked without rustc**: (A) linearity, a tracked value
  that is moved is not used again; (B) a ghost reference made from a tracked value is not
  used after that value is moved or changed (the `&'b V` of the reader). (B) is GR1 to
  GR3. (A) needs an initialisation check on tracked places (a moved-out place is
  uninitialised; a tracked use of it fails), which Tree Borrows does not provide.
* **GR8. Uses that count.** Passing a tracked reference to a proof function counts as
  using the loan. A pure spec mention in the same position in the example emits no
  ownership event. Verus still checks the legality of the spec expression.
* **GR9. Transfer across threads.** During HIR-to-VIR lowering, read rustc's resolved captures for each executable closure. For each by-value capture whose selected type is non-`Copy`, save the binding and its field path. Verus's mode information identifies which captures have an executable or tracked use. A pure spec observation transfers no ownership.
* For a non-`Copy` capture such as `permissions.sent`, check the initialization flags for that field's owned parts and verify the worker with the permission available. Once the closure value exists, clear those flags in the sender and advance the generations observed by outstanding borrows of that field. This happens before the call to `spawn`, even when the worker only reads the cell. The sender can still use `permissions.kept` and references it borrowed from that sibling before spawning. The pass uses the same rule for named fields, tuple positions and inline fields of type `Tracked<T>` in an executable struct. Two-thread source (`evidence/tbmon/concurrent/field_capture.rs`)

**What crosses the thread boundary.** In the direct handoff example, the child receives `PointsTo<u32>`, writes 42 and returns the token. The closure postcondition gives its cell ID and value. The `Ok` arm of `join` receives a new binding for the returned token and can read the cell. The parent cannot use the old binding or a borrow from it, even after the join. The `Err` arm receives no token. Verus uses the existing vstd contracts for `spawn` and `join`. Rust's type checker supplies the `Send` and `'static` constraints. Handoff client (`evidence/tbmon/concurrent/points_to_join.rs`) · Read-only use in a move closure (`evidence/tbmon/concurrent/move_capture.rs`) · [Thread primitive contracts](../../vstd/thread.rs)

**Two threads acquiring the same lock.** The parent and a spawned worker share an `Arc<Lock<u32>>`. Each calls `acquire`, replaces the cell's value, reads it back using its permission and calls `release`. Each proves its read returns its own write. The lock's existing atomic invariant holds the cell permission while the lock is free. Successful compare-and-exchange transfers that permission to the acquiring thread. Release returns it to the invariant. Both operations use vstd's sequentially consistent atomics. The loan pass checks supported uses of the permission. Verus's invariant rules and the atomic specifications justify the critical section. [Lock implementation](../../../examples/basic_lock1.rs) · Client (`evidence/tbmon/concurrent/basic_lock_client.rs`)

**What both lock writers observed.** The cell starts at zero. The child replaces it with one and the parent replaces it with two. Each takes a write lock, gets the cell's `PointsTo` permission and records the old value in its own ghost receipt before releasing the lock. After a successful join, the parent takes a read handle and uses the borrowed permission to read the final value. Verus proves that the tuple `(child's old value, parent's old value, final value)` is either `(0, 1, 2)` or `(2, 0, 1)`. That conclusion uses the lock invariant, both receipts and the join contract. The monitor checks that the read handle still lends the permission at the final access. Complete program (`evidence/tbmon/concurrent/lock_history.rs`)

Moving `release_read()` before that final use invalidates its tracked permission. Ordinary Verus reports E0505 at the release. With rustc lifetime checking disabled, our monitor reports a stale borrow at the cell read. Both writes have already finished by this point. This tests a permission-lifetime obligation even on executions where the erased physical read has no competing writer. The `Send` bound is a separate Rust type check. A worker can take `PointsTo<T>` when `T: Send + 'static`. Substituting `Rc<u32>` fails at `spawn` even with lifetime checking disabled. Verdict pairs (`evidence/tbmon/concurrent/check_threads.py`) · Thread transfer with a generic payload (`evidence/tbmon/concurrent/send_permission.rs`)

**Two workers updating one counter.** Each worker owns a distinct protocol token and increments the same atomic. The protocol invariant equates the counter to the sum of two completion bits. At the atomic increment each worker sets its bit and returns its token. Once both joins succeed, those tokens establish that both bits are set. An atomic load therefore yields two in either order. The Verus proof uses the state-machine and atomic specifications for that conclusion. The loan pass checks that the sender cannot reuse either transferred resource. [Upstream counter](../../../examples/state_machines/tutorial/counting_to_2.rs)

**Borrowing through a strong handle.** If a worker borrows `&*a` from a local `Arc<T>` carrying tracked state, the originating handle supplies a witness that the allocation stays alive. The monitor records its generation and checks its scope on use. Losing that witness gives an unknown lifetime when another clone could still own the allocation. Proving more would require a rule for allocation identity and live clones. The ghost tokens inside the allocation continue to follow their own protocol. Handle test (`evidence/tbmon/concurrent/arc_borrow.rs`)

**What Lean checks for a field handoff.** On the sender side, the emitted initialization guard fails if the selected field was already consumed. If it was available, the emitted assignment clears that field and preserves every other slot. This is checked from three SST fragments for arbitrary incoming states. The proof covers those flag operations. Lean proof (`evidence/tbmon/concurrent/CapturedField.lean`) · SST inputs (`evidence/tbmon/runs/2026-12-17-projected-captures/lean-fields/results.json`)

Lean also imports the actual guard used at the final cell read and the generation increment issued at release. For any saved nonzero generation, the live handle passes that guard. Release advances the generation by one, so the old snapshot fails. The runner checks the order of the read and release calls in the emitted SST for both programs. This lemma concerns the two generation slots checked at this access. Proof (`evidence/tbmon/concurrent/ReadHandle.lean`) · SST inputs and results (`evidence/tbmon/runs/2026-12-17-joined-lock/lean-handles/results.json`)

**What would establish concurrent soundness.** For every allowed interleaving, relate the monitors in the threads and the resources inside shared invariants to one global ownership and permission state. Prove that spawn transfers each captured resource exactly once, invariant operations transfer it at the corresponding atomic event, and a successful join transfers only resources actually returned by that child. The relation must also preserve outstanding references, the physical permission of the watched byte, and the synchronization required for conflicting physical accesses. The examples exercise these boundaries. Captures through dereferences, borrowed captures across threads, shared physical monitor state, weak-memory orderings and the interleaving theorem remain open. A successful verification run with an unsupported physical body gives no whole-body Tree Borrows guarantee.

Measured (`evidence/tbmon/ghost/`). The plain programs in `plain/` reproduce the patterns
of the three examples with a minimal token type and with vstd's `PCell`; rustc's verdicts
are the same with the installed Verus and the verus#3059 build. `ghost_cases.rs` holds the
monitor events for the same programs, on ghost allocations:

| Case | Pattern | rustc on the plain program | Monitor |
|---|---|---|---|
| `rw_ok` | ghost borrow from the handle, used, then the handle is released | accepts | verifies |
| `rw_bad` | handle released, then the ghost borrow used | E0505 | rejected at the use |
| `rw_spec` | ghost borrow only mentioned in a spec expression after the release | accepts | verifies |
| `lock_ok` | token released once | accepts | verifies |
| `lock_bad` | the same token released twice | E0382 | rejected at the second release |
| `fifo_ok` | token borrowed for a proof call, then deposited (spec mention, then move) | accepts | verifies |
| `fifo_bad` | token deposited, then borrowed | E0382 | rejected at the borrow |
| `cross_ok` | `PCell::borrow` gives an exec reference; read; permission given back | accepts | verifies |
| `cross_bad` | permission given back, then the exec reference read | E0505 | rejected at the read, on its ghost tag |
| control | `cross_bad` with the physical tag only | | verifies: Tree Borrows on the cell's memory alone misses it |

Adding `ensures false` to each of the 7 verified functions is rejected (7 of 7).

* **GR10. Two tags for an exec reference tied to a ghost borrow.** The result of
  `PCell::borrow` points into the cell's memory and depends on a ghost borrow of the
  permission, which is another allocation. It carries one tag in each, and an access
  through it is an access in both. With the physical tag alone the error is missed
  (control above).
* **GR11. A move is the end of the place.** Moving a tracked value out of its place is
  `dealloc` of that place: every loan of it ends, and a second move or a later borrow
  fails. The compiler also tracks the receiving binding in an irrefutable record or tuple declaration. Moving a noncopy field through such a pattern invalidates references that retained that field. Moves through `Option::tracked_take`, refutable patterns and general aggregates containing references still need rules.
* **GR12. What stays with Verus.** The protocol proofs (this token grants this slot) are
  unchanged. The monitor only decides whether the caller still owns, or may still borrow,
  the token where it uses it.

**A tracked map entry.** In the cuckoo table, `other_r = lock2x.rows.tracked_borrow(k)` borrows an entry in the second lock's logical map. Passing `&other_r.token` to a transition requires that the map owner is live and the entry remains available. Moving the owner advances its generation. An exclusive map operation also advances a separate generation for the entries of that map. An operation on the first lock's map leaves the second map's generations alone. Replacing an entry and obtaining a fresh borrow takes a new snapshot. These checks run on proof and executable uses of a tracked reference. A mathematical observation of its old value introduces no ownership use. Tracked map fixtures (`evidence/tbmon/modular/map_entry.rs`) · [VIR implementation](../../vir/src/loan_check/retained/map_entries.rs)

The compiler reads explicit trusted contracts on the vstd map lookup, insertion and removal axioms. A lookup supplies a lender for directly owned storage. A same-signature opaque lookup supplies no lender. An exclusive call on the same map leaves the stability of an existing entry unestablished, including when the keys differ. The compiler reports this missing guarantee at the later use. Moving the map owner gives a definite expired loan. A mutable reference that escapes the supported local operations requires an alias-effect contract. A standard-allocator vector of plain executable values cannot hold a reference to the tracked map. Treating the cuckoo table's vector of candidate positions as a possible alias previously blocked the parent proof. These are ghost-resource obligations. Verus erases the tracked operations before executable code reaches Miri. Stock and isolated verification comparison (`evidence/tbmon/modular/check_map_entries.py`)

**Compiler implementation of GR2, GR3 and GR11.** A result can designate one allocation and depend on a resource in another. Record the retained resource as a parameter index and a field path in the exported function metadata. Also record how the guarantee was established. For the checked body `{ &x.a }`, the compiler follows the returned borrow to parameter `x` and field `a`. For the trusted `PCell::borrow` primitive, `#[verifier::trusted_loan_dependency(perm)]` on its external body names the tracked argument. The public lifetime describes how long the reference can be used. Its physical origin needs separate evidence. [Compiler implementation](../../vir/src/loan_check.rs)

For covered local resources the caller keeps an initialization bit per tracked field and a generation for each field a reference may depend on. Borrowing saves the field's current generation. Copying the reference copies this dependency. Moving or replacing the resource advances its generation. Using the reference checks the saved generation against the current one. A replacement can therefore support a fresh borrow while an older reference still fails. A borrow of a disjoint field remains usable. This implements the ghost dependency in GR10. Checking the physical loan, protector and byte footprint is a separate obligation at the same executable access. Tracked fixtures and operation checks (`evidence/tbmon/corpus/tracked_candidate.py`)

**A pattern can move a resource.** In `let tracked Book { a, .. } = book;`, upstream VIR places `Local(book)` in a declaration with a constructor pattern. There is no separate move expression for `book.a`. The pass walks the resolved pattern fields. For each tracked binding it checks the source, clears the selected source fields on a noncopy move, and initializes the destination binding. It increments the moved field’s generation so that a reference previously taken from that field fails at its next tracked use. A wildcard leaves the sibling available. A copyable scalar retains its source. The same rule handles a field of a record nested inside a tuple.

Before this rule the candidate verified all six defective proof-only functions with lifetime checking isolated. With the change it rejects each at the repeated use or the use of a reference to the moved field. All six legal neighbors verify, including reuse of the sibling, reinitialization and a copied field. Adding `ensures false` to each legal function produces a failed proof. Stock lifetime checking rejects the same six defects. For the saved-reference case rustc points to the move and the candidate points to the later use. These checks concern erased resources. Pattern fixtures (`evidence/tbmon/corpus/sst/tracked_patterns.rs`) · Candidate checks (`evidence/tbmon/corpus/tracked_candidate.py`) · Stock reference (`evidence/tbmon/corpus/pattern_reference.py`)

**Stores through a retained reference.** A store also uses the reference's resource permission. In the proof-only control `store_through_stale`, the program takes a mutable reference to `pair.left`, consumes that field, then assigns through the saved reference. The previous checker accepted the assignment. The new rule checks the captured generation when evaluating the destination, after the right-hand side. It rejects the assignment at `*r`. Consuming the disjoint `pair.right` permits the same assignment. These checks concern the ghost resource lifetime. Tracking the effect of the store on every other loan is a separate Tree Borrows obligation. Passing and failing stores (`evidence/tbmon/corpus/sst/retained_resources.rs`)

**Evaluation order.** A reference-valued `if` or `match` chooses its resource dependency on the branch that produces the value. For a call with a retained argument, take its snapshot when evaluating that operand. A later argument can move the resource. Resampling the generation after the call could incorrectly validate the older reference. Revalidate the captured dependency after evaluating all arguments, immediately before the call. In `keep_first(&pair.left, pair.left)`, the second operand consumes the field borrowed by the first. The old checker first reported an error at a later use of the returned reference. The compiler now reports the stale first operand at the call. Passing `pair.right` as the second operand verifies. This implementation handles the operand named in a checked or explicitly trusted retained-result contract. General call-entry protection still needs the physical call rule. Branch regressions (`evidence/tbmon/corpus/sst/retained_resources.rs`)

The separate-compilation test verifies two field accessors, removes the staged provider source, and imports the compiled artifacts into a client. After consuming `x.a`, that client can use the result of `get_b(&x)`. Using the result of `get_a(&x)` fails at the proof call. The client tests isolate the VIR check with `--no-lifetime`. General return-origin inference, unresolved calls, captured borrows across all scope exits, aggregate transfers and arbitrary thread interleavings remain open. Imported-contract regression (`evidence/tbmon/corpus/lifetimes/check_resources.py`)

**An unknown returned dependency needs a contract.** A verified provider can return either field of `Bag`. The current export format represents a single projection, so the caller receives no field guarantee for that function. The caller tracks a separate bit for an unknown dependency. A reference copy carries the bit, and a conditional assignment sets it only on the branch with missing information. At a use, the checker first proves that the dependency is known. It then checks the generation of each possible retained resource. A zero snapshot means that a known result has no dependency on that particular resource. It cannot clear the unknown bit.

The separately compiled client chooses between the imprecise provider and `get_b`. Using the result unconditionally produces “the contract does not establish the tracked dependency” at `inspect(r)`. Restricting that use to the `get_b` branch verifies. Both functions pass ordinary rustc lifetime checking, and both bodies are safe. The diagnostic asks for a stronger return contract. For a previously established field that has since moved, the separate liveness diagnostic identifies the stale use. This distinction is implemented for local tracked resources and the direct, copied and branch-selected references covered by the regression. General interprocedural resource aliasing remains open. [Snapshot construction](../../vir/src/loan_check/retained.rs) · Source-free regression (`evidence/tbmon/corpus/lifetimes/check_resources.py`)

**Borrowing a field through an existing reference.** For `let queue = &*self.queue` in the real FIFO, resolving the shared borrow encounters the inline `Arc` field of `*self`. Verus elides the built-in `Arc::deref` call in the value encoding. The local resource analysis follows the reference to the containing storage when borrowing that field. Loading a reference previously stored inside a field needs the stored value's own tag. Treating every field borrow as an opaque call produced two false alarms on FIFO. Following the enclosing reference allows both uses. The separately compiled branch with an unknown provider remains the control for an actual missing summary. [Resource analysis](../../vir/src/loan_check/retained.rs) · Real examples (`evidence/tbmon/corpus/resource_examples.py`)

**Borrowing executable storage in a function that owns a token.** In `let owned = x; let p = &owned; proof { consume(t); } *p`, the lifetime of `p` depends on the storage of the executable integer `owned`. It has no dependency on `t`. The checker used to report an unknown tracked dependency at the read. For a direct borrow of an integer or Boolean local, it now uses the resolved local or parameter mode to establish that the storage is executable. When one branch returns this direct borrow and the other calls an opaque provider, the latter still has unknown provenance. A read confined to the direct branch verifies. An unconditional read asks for a return contract. Stock Verus accepts all three programs. This rule concerns the retained ghost dependency. The physical loan of the executable location requires its own checks. Three programs (`evidence/tbmon/modular/exec_local_resource.rs`) · Compiler comparison (`evidence/tbmon/modular/check_exec_local_resource.py`)

First tests to write: the proofs of `false` in the audit of rustc's unsound issues that
extend the lifetime of a tracked `&PointsTo` (rust-lang/rust#164416, #100051, #84591) and
that alias a tracked `PointsTo` through a two-phase borrow (#160598).

Not looked at: invariants (`open_atomic_invariant!`, `open_local_invariant!`), atomics
with ghost state, threads. Invariant masks are checked by Verus, not by rustc.

### What would close Q3

* **SC for every signature** (SC2), as a function of parameter kinds, lifetimes and types.
* **Callee.** Prove memory safety and SC's postcondition on every input SC admits.
  A verified caller can use a stronger guarantee. An extra precondition needed for
  memory safety must follow from SC and the type's invariants for every safe caller.
* **Precondition.** Safe typing establishes SC's precondition at every call.
* **Postcondition.** SC's postcondition preserves everything the caller's typing lets it
  do next. In the example: read `r` after the protector of `x` has ended.
* The two caller obligations require a theorem relating safe typing to the contract
  scheme. The experiments in the status table check individual instances.
* **State the theorem for a specified type system.** "Every client that rustc accepts"
  adds the assumption that this rustc release implements that type system, which is the
  assumption G1 removes. The Tree Borrows optimization proofs do not give the theorem. The
  review of this document reports that the VerusBelt semantic typing theorem does not give
  it for this monitor either (not checked here).
* **Verdicts.** When a caller needs a fact its callee's contract omits (which field is
  returned), the verdict is "cannot prove from this contract", not undefined behaviour. A
  report of undefined behaviour needs a feasible violating execution.

## Relation to rustc's borrow checker

In `rust_verify/src/verifier.rs` the order is: rustc's front end and type checking; VIR is
built from HIR and THIR (`crate_to_vir`); then rustc's borrow checker runs on the MIR that
Verus builds for verified items (`run_lifetime_checks_on_verus_aware_items`), and an error
stops Verus before verification. VIR does not depend on the borrow checker's result.

Verus already has `--no-lifetime`, which replaces the borrow checker by a function that does
nothing. Measured on the program of the usage example, written naturally
(`evidence/tbmon/beyond/inplace_nolifetime.rs`):

| Command | Program | Result |
|---|---|---|
| `verus` | correct program | E0506 |
| `verus --no-lifetime` | correct program, with the monitor | verifies, postcondition included |
| `verus --no-lifetime` | erroneous twin, with the monitor | rejected at the offending write |
| `verus --no-lifetime` | erroneous twin, without the monitor | verifies a wrong result |
| `verus --no-lifetime --compile` | correct program | verifies, then E0506 at compilation |

Rules:

* **R1. Verification.** VIR is built whatever the borrow checker says. Measured: with the
  borrow checker off, one hand-instrumented program verifies and its erroneous twin is
  rejected. Not established: that an automatic pass enforces every rule the borrow checker
  enforces, for exec and for tracked code. Without the monitor, turning the checks off is
  unsound (fourth row).
* **R4. Resolution (open).** The pass runs after resolution inference, which inserts
  `assume(HasResolved(..))` for each `&mut` it judges finished. With rustc's check on, that
  judgement is backed by the borrow checker. With it off, each such assumption must follow
  from the monitor state and the accesses made, before a proof uses the reference's final
  value. Using the inferred assumption as its own justification is circular.
  Consider `*x = 1; /* here */ *x = 2;` with postcondition `*final(x) == 2`.
  A write through `x` is allowed at the comment. An assertion there that
  `*final(x) == 1` fails. The old gallery's `resolve` checks write permission.
  Justifying `HasResolved(x)` also requires a reason why later uses through that
  borrow or a dependent reborrow cannot change the value being committed. At a
  function boundary, the reasoning must account for any borrow returned to the caller.
  Gallery resolution rule (`evidence/tbmon/verus_safe/tbs.rs`) · [Upstream inference](../../vir/src/resolution_inference.rs)

  In the compiler regression for this example, Verus wraps the source assertion
  in a unit-valued `ExprX::Ghost` proof block. Both the physical pass and its search
  for executable borrows skip that block. They preserve it for Verus and for the
  subsequent tracked-resource checks. The emitted SST contains a physical write
  check and a store for each assignment, followed by upstream's `HasResolved(x)`
  and protector release. The proof-only read between stores contributes zero
  physical accesses. The ordinary reference check remains enabled in this test.
  Source (`evidence/tbmon/corpus/sst/mutable_boundary.rs`) · Operation order and controls (`evidence/tbmon/corpus/mutable_boundary.py`)
* **R5. Independent checking is a separate acceptance criterion.** Milestones 1 to 4 run
  with rustc's checks on. Turning them off needs R2, R4, and the tracked rules of Ghost
  resources in the pass.
* **R2. Granularity (open).** `--no-lifetime` is global: it also turns off the lifetime
  checks of ghost code. Until G7 is implemented, the setting must be per function, and only
  for exec code under the monitor.
* **R3. Compilation (open).** Code generation runs rustc's borrow checker again and refuses
  programs it rejects. Running such a program needs that step relaxed for functions under
  the monitor. Not measured: that the compiled code is then correct. The argument is that
  rustc's and LLVM's optimizations rely on aliasing rules that Tree Borrows was designed to
  justify, and the monitor checks Tree Borrows.

### Function-pointer coercions (rule FP)

**Historical prototype.** FP1–FP8 describe the experiment (then uncommitted, now on branch `loan-checker-fnptr-wip`) based on upstream `3c691b2`, our loan checker and the function-pointer port from Michael Tautschnig's branch. The December 18 audit below retracts the FP5/FP7 origin inference. Use the [pointer-carried design](#the-contract-travels-with-the-function-pointer) and the 25 FPC/DLM requirements to implement and review new work. [Requirements](FPC-DLM-REQUIREMENTS.md) · [Writeup for the branch author](FNPTR-COERCION-25860.md) · Runs before FP (`evidence/tbmon/runs/2026-12-17-fnptr-hole/summary.txt`) · Runs with FP (`evidence/tbmon/runs/2026-12-17-fnptr-fp/summary.txt`)

Upstream Verus at `3c691b2` rejects the coercion of a function item to a function pointer ("does not currently support casting a pointer"). A program that needs the rust#25860 lifetime extension must place the coercion behind `external_body`. The liability for the resulting contract then lies with the person who writes the annotation. Commits `3a4c236b` and `0bc472f9` of the branch model `fn(A) -> R` as `&dyn Fn(A) -> R`, lower the coercion to `ToDyn` and delegate lifetime checking to rustc. Both commits are ported onto our checkout. The ported `dyn_fn_unit_supported` test only lacked `use vstd::prelude::*`. With FP1 to FP8 the worktree passes `fn_pointers` 5 of 5, `traits_dyn` 56 of 56, `safe_api` 35 of 35 and `closures` 12 of 12 (run of December 18).

Without FP, the port verifies the rust#25860 program with no `external_body`:

```rust
fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> (r: &'out T)
    ensures *r == *val,
{ val }

fn expand<'short, 'long, T>(x: &'short T) -> (r: &'long T)
    ensures *r == *x,
{
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator;
    f(&&(), x)
}
```

**What rustc drops.** The body of `lifetime_translator` returns `val: &'inp T` at type `&'out T`. rustc accepts the body under the bound `'inp: 'out`, which is implied by the well-formedness of the parameter type `&'out &'inp ()`. A direct call proves that bound: the caller must show that the instantiated parameter types are well formed. The coercion checks only subtyping, with `'out := 'long` and `'inp := 'x`. The pointer type has the parameter `&'static &'static ()`, which is well formed for every `'x`. rustc checks neither at the coercion nor at a call through `f` that `&'long &'x ()` is well formed, which would require `'x: 'long`. The implied bound is therefore an obligation deferred from the declaration to each use site, and the coercion discards it. The branch makes Verus accept this construct, which upstream rejected, and adds no check of the deferred obligation.

Measured on the port before FP:

| Program | `verus` | `verus --check-loans --no-lifetime` | Execution |
|---|---|---|---|
| `expand_fnptr.rs`: `dangling` returns `expand(&*b)` for a local `Box`; `example_a` claims 7 | verifies | verifies; physical status `returned_reference_needs_lowering` for `expand`, `missing_call_contract` for `example_a` | returns 99; Miri reports use after free at `let r = dangling()` on 4 of 4 seeds |
| `stale_reader_fnptr.rs`: the reader keeps `expand(reader.borrow())` after `release_read`; claims `before == after` | verifies | rejected at `stored.borrow()`, line 88: "the contract does not establish the tracked dependency" | prints "before 1, after 2"; Miri reports a data race on 4 of 4 seeds |

Before FP the loan monitor rejected the second program at the wrong line: `expand` had no derived contract, so its result had an unknown lender. The earlier detections of rust#25860 made the opposite assumption. The hand-instrumented examples and the gallery generator (`gen_safe/Gen.lean`) treat `expand` and `expand_mut` as trusted functions that return their argument. They catch the misuse at the call sites only because of that contract (`RUSTC-HOLE-25860-DETECTED-BY-INSTRUMENTATION.md`, section 5). On the first program the monitor accepted the false postcondition: the physical pass reported coverage statuses and was not fail-closed. FP7 now makes it fail closed.

**The pending obligation.** Let `g` be the target, `B` the bounds that the coercion drops, and `P` the pointer type. Lining up the signature of `g` against `P` position by position maps each region of `g` to the regions of `P` that it meets. A bound of `B` then becomes a condition over the pointer's own regions. For `expand` the bound `'inp: 'out` becomes `for<'x> 'x: 'long`: `'inp` meets `'x` at parameter 1 and `'out` meets `'long` at the result. The condition is the pointer's use-site obligation. It is stored with the coercion, follows the pointer through copies, and is checked at every call through the pointer. Two checkers check it. Checker A is Verus with rustc: at each call it hands rustc a call that carries the obligation. Checker B is the loan monitor run with `--check-loans --no-lifetime`: it never consults rustc's regions and reads the condition as a provenance edge, "the result derives from argument 1".

**Representation.**

| Level | Content | Location | Extent |
|---|---|---|---|
| coercion site | `PointerCoercion { target, dropped, conditions, edges }` | `ResolutionInfo::pointer_coercions`, keyed by the `AstId` of the `ToDyn` expression | one function; not exported |
| pointer value | the coercion `AstId` of each immutable local that holds the pointer | `fn_pointer::check_uses` (VIR), `fn_pointer_source` (rustc HIR) | one body |
| call result | `LoanDependency { parameter: i, through_pointer: Some(coercion) }` for each call through the pointer | `fn_pointer::Checked::edges` | one body |
| function result | `through_pointer` on the `LoanDependency` of a function that returns such a result | `LoanSignature` | exported with the crate |

`ResolutionInfo` already carries `elided_mut_borrows` and `closure_moves`, both keyed by `AstId` and recorded by the frontend for the loan pass. The coercion table follows the same path: `ErasureInfo::pointer_coercions` is filled in `fn_pointer_coercion_to_vir` and copied in `query.rs` with and without `--check-loans`.

* **FP0. Release gate.** Function-pointer support is not released while a call through a pointer whose coercion dropped a bound can reach verification without a check of the mapped condition by checker A. The worktree satisfies the gate on every program of the run. The soundness argument for both checkers is informal.
* **FP1. Map the dropped bounds onto the pointer.** `loan_signature::dropped_bounds` computes the target's implied bounds that the coercion drops (the computation of the previous version, unchanged). `loan_signature::mapped_conditions` liberates the late-bound regions of the target's signature and walks it against the pointer signature. The pointer type is the type annotated on the `let` (`user_provided_types`), which keeps `'static` and named regions; without an annotation the adjusted type is used, whose free regions are erased. An input position records an upper bound for a region of the target, an output position a lower bound, and a `&mut` pointee both. A bound `a: b` of the target yields `u: l` for every upper bound `u` of `a` and lower bound `l` of `b`. A condition with `u == l` or `u == 'static` is discharged at the coercion. A condition on an erased region is rejected: "annotate the pointer type on the `let`". A type bound `T: 'r` is discharged when `T` has no region or type parameter, or when a pointer reference of region `l` has a pointee that contains `T`. The only accepted form of a remaining condition is a region bound by the pointer's binder at parameter `i`, outliving the result's region; it becomes edge `i`. Any other condition is rejected at the coercion. Regressions: `expand_fnptr.rs` maps to `for<'x> 'x: 'long`, edge 1. `local_pointer_call.rs` maps to `for<'x> 'x: 'static`. `dst_target.rs`, whose target stores through `dst: &mut &'out T`, is rejected at the coercion, line 11: "the condition `for<'x> 'x: 'long` is not a dependency of the result on one argument". `pointer_join.rs` is rejected at the coercion, line 16, because the coercion inside `if` has no annotated type: "the condition `for<'x> 'x: '_` mentions a region the coercion does not name".
* **FP2. Record the conditions at the coercion.** The entry stores the target, the dropped bounds, the conditions and the edges. Without `--check-loans` the coercion is no longer an error. Regression: the five `fn_pointers` tests, whose coercions drop nothing, keep their verdicts under both checkers.
* **FP3. Carry the conditions with the pointer.** A pointer local is immutable, bound by value, and initialized by a coercion with an entry or by a copy of a pointer local. A call through a pointer local is a use site. Any other use (passing, returning, storing, borrowing, capturing, a join) is an error at the coercion that names the condition: "the function pointer from this coercion carries the side condition `for<'x> 'x: 'long` (rust#25860), which is checked only where the pointer is called; it may only be called or copied to an immutable local binding". The check (`fn_pointer::check_uses`) runs in both modes. Regressions: `pointer_passed.rs` and `pointer_returned.rs` are rejected at the coercion by both checkers; `stale_reader_copied_pointer.rs` calls through the copy `let g = f`.
* **FP4. Checker A: inject the condition into the MIR given to `mir_borrowck`.** For a call whose callee is a pointer local, `fn_pointer_source` follows `let` initializers in the HIR back to the expression with the `ReifyFnPointer` adjustment. The call is then resolved as `ResolvedCall::NonStaticExecDirect(source)`, erased as `CallErasure::DirectTarget(source)`. In the `rustc_mir_build` fork, `direct_target_call` lowers the THIR call as a call of the `FnDef` (a `ZstLiteral` of the source's type) with the original arguments. rustc's borrow checker then checks the target's real signature at the call, including its implied bounds, at the instantiation it infers there. The VIR body keeps the call through the pointer. This works without `--check-loans`. Regressions: `expand_fnptr.rs` is rejected inside `expand`, line 14: "lifetime may not live long enough … consider adding the following bound: `'short: 'long`". `stale_reader_fnptr.rs` is rejected inside `expand`, line 19. `local_pointer_call.rs` and `honest_reader.rs` verify.
* **FP5. Checker B: an edge at each call.** `fn_pointer::check` gives each call through a pointer local the dependency `{ parameter: i, through_pointer: Some(coercion) }` of its entry's edge. A coercion with more than one edge is rejected. The derivation of returned dependencies (`returned_dependency.rs`) reads a call through a recorded pointer by its edge; it does not consult the target's body. A function whose result is such a result gets `through_pointer`, and its callers apply FP6 and FP7 at their calls. A function whose result is such a result with an argument that borrows one of its own locals (through fields and `Box` dereferences) gets `LoanSignature::freed_lender` in place of a dependency: the local is freed at return. At a caller, the first use of the result of a call to such a function is an error; returning the result forwards `freed_lender` again (`fn_pointer::use_of_freed`). Regressions: `expand` in `stale_reader_fnptr.rs` receives parameter 0 with `through_pointer`; `expand_mut_tracked.rs` (the target's ensures do not matter to the edge) verifies; `dangling` in `expand_fnptr.rs` receives `freed_lender` at `&*b`, and the program is rejected at the read `*r` in `example_a`, line 30: "this use reads the result of `expand_fnptr::dangling`, which borrows one of its locals, freed when it returned".
* **FP6. Checker B, tracked layer.** A call through a pointer, or a static call to a function with `through_pointer`, whose edge argument is a direct borrow of a local tracked owner is discharged by the retained-borrow analysis: `retained.rs` samples the owner's generation at the call (for a pointer call, tuple field `i`) and checks it at every use of the result. A single-operand two-phase `&mut` borrow is sampled as a plain borrow, since no other operand is evaluated between reservation and activation. Regressions: `stale_reader_fnptr.rs` is rejected at the stale read, line 93: "the tracked borrow retained by `state` must still be live"; `local_pointer_call.rs` and `reader_uses_before_release.rs` verify; `expand_mut_tracked_moved.rs` is rejected at the use after the move, line 24. The last needed a fix of the existing check: `Tracked::borrow_mut(a)` borrows `ModeUnwrap(*a)`, which the use check did not look through. `moved_lender_direct.rs`, with no pointer, verified on the main-tree binary and is now rejected at line 13.
* **FP7. Checker B, physical layer, fail-closed.** A call through a pointer whose edge argument is not a tracked owner is lowered before the physical pass to a call of a fresh function with the effect of `Model::pointer_call_effect`: `SharedReturnCopy` or `MutableReturnArgument` on argument `i`. That is the effect of a generic identity at the instantiated pointee, so the result's Tree Borrows tag is a reborrow of the argument's tag and every use is checked against it. The lowering is reversed after the physical pass. The physical pass treats a function-pointer binding as storage-free. A function with such a call, or with a static call to a `through_pointer` function on executable storage, must come out of the physical pass instrumented; any coverage status is an error at the call: "its lender is not a tracked resource, and the physical layer does not instrument this function (…)". Regressions: `exec_lender_live.rs` verifies; `exec_lender_written.rs` is rejected at the read `*r`, line 18: "read must be permitted"; `example_b.rs` is rejected at the caller's call, line 19, because `expand_mut` has no physical effect for a type-parameter pointee; `coercion_in_closure.rs` is rejected at the call in the closure, line 14 ("no local owner is monitored").
* **FP8. Fail closed.** Each table entry must be found at a `ToDyn` expression of the checked body, with and without `--check-loans`, or the function is rejected. The check found every entry on all 24 programs of the run; no program reaches the report, so it has no rejecting regression.

Measured verdicts (`evidence/tbmon/runs/2026-12-17-fnptr-fp/run.sh`, `verdicts.txt`; checker A is `verus`, checker B is `verus --check-loans --no-lifetime`):

| Program | Sound | Checker A | Checker B |
|---|---|---|---|
| `expand_fnptr.rs` | no | rejected inside `expand`, line 14 | rejected at the read of the freed `Box`, `*r` in `example_a`, line 30 (FP5) |
| `stale_reader_fnptr.rs` | no | rejected inside `expand`, line 19 | rejected at the stale read, line 93 (FP6) |
| `stale_reader_copied_pointer.rs` | no | rejected inside `expand`, line 20 | rejected at the stale read, line 94 |
| `example_b.rs` | no | rejected inside `expand_mut`, line 12 | rejected at `expand_mut(&mut x)`, line 19 (FP7) |
| `expand_mut_alias.rs` | no | rejected at the write through `x`, line 15 (E0506) | rejected at the call, line 14 (FP7) |
| `expand_mut_tracked_moved.rs` | no | rejected inside `expand_mut`, line 15 | rejected at the use after the move, line 24 (FP6) |
| `coercion_in_closure.rs` | no | rejected at the call, line 14 (E0515) | rejected at the call, line 14 (FP7) |
| `exec_lender_written.rs` | no | rejected at `x = 6`, line 17 (E0506) | rejected at `*r`, line 18 (FP7) |
| `honest_reader_stale.rs` | no | rejected at `release_read`, line 92 (E0505) | rejected at the stale read, line 94 |
| `honest_expand_mut_tracked_moved.rs` | no | rejected at the move, line 24 (E0505) | rejected at the use, line 25 |
| `pointer_passed.rs`, `pointer_returned.rs` | no | rejected at the coercion (FP3) | rejected at the coercion (FP3) |
| `pointer_join.rs` | no | rejected at the coercion (FP1) | rejected at the coercion (FP1) |
| `dst_target.rs` | no | rejected at the coercion (FP1) | rejected at the coercion (FP1) |
| `exec_lender_live.rs` | yes | verifies | verifies |
| `honest_reader.rs` | yes | verifies | verifies |
| `honest_expand_mut_tracked.rs` | yes | verifies | verifies |
| `local_pointer_call.rs` | yes | verifies | verifies |
| `reader_uses_before_release.rs` | yes | rejected inside `expand`, line 19 | verifies |
| `expand_mut_tracked.rs` | yes | rejected inside `expand_mut`, line 15 | verifies |
| `honest_expand_exec.rs` | yes | verifies | rejected at `expand(&x)`, line 22 (FP7) |
| `fn_pointers` tests (`fn_pointers_tests/`) | | 2 verify, 3 fail at the expected assertion or precondition | identical to checker A |

The evidence runners give the same results on the main-tree and worktree binaries. Run directly, 72 runners: 50 pass and 2 fail on both (`runners.tsv`). Run through `corpus/check_compiler.py`, which wires the other 20 with their Lean and interpreter inputs, on a copy of the main checkout and on the worktree: 120 phases with identical exit codes, 9 failing on both (`compare_full.txt`). The phase outputs differ only in temporary paths, build logs and the lock-order counts of a threaded test. The generated corpus (93 crates) was still running; the 26 crates finished on both sides, 5714 functions, have identical verdicts. For each of the four programs that verify under both checkers, the version with a false postcondition fails under both (`ensures_false_controls/verdicts.txt`). Tree Borrows Miri is clean on seeds 0 to 3 for those four and for `honest_expand_exec.rs` (`miri/verdicts.txt`). `ensures_false.rs` keeps its three false postconditions failing under checker B.

Final count of the `check_compiler.py` comparison, measured 2026-12-20 (`compare_full.txt`). The 120-phase partial output cited above is kept as `compare_full.2026-12-18-partial.txt`. 123 phases have identical exit codes; the three new phases run after the generated corpus. Ten fail on both: the nine above and `synthetic-positive`. All 93 generated crates finished on both sides, and their 32316 functions have identical verdicts, coverage and diagnostics. `synthetic-positive` fails identically on both builds: 9813 of 32316 functions verify. Of the 19094 proof failures, 19028 report the solver resource limit (default rlimit, `--check-loans`). The comparison therefore measures parity between the two builds, not the false-alarm rate on that corpus. Physical coverage is complete: 32205 functions are instrumented and 111 are value callees that preserve the monitor. The last complete corpus run in the archive (`runs/historical/verus-loan-corpus-run26`) verified 31974 functions but instrumented only 7555. That the added instrumentation causes the resource-limit failures is inferred, not measured. Each run used its own candidate copy, and its 10 files still match the recorded hashes, so the 2026-12-19 worktree rebuilds did not reach it (summary (`evidence/tbmon/runs/2026-12-17-fnptr-fp/summary.txt`)).

Three programs get different verdicts from the two checkers:

* `reader_uses_before_release.rs` and `expand_mut_tracked.rs`. Checker A rejects both inside the forwarder. Checker B accepts both after checking the uses in the caller with the dependency supplied by FP5. The honest-signature versions (`honest_reader.rs`, `honest_expand_mut_tracked.rs`) verify in both modes. Four archived Miri runs of the reader fixture reached both reads and printed `before 1, after 1` without a UB diagnostic. The archived mutable Miri control uses the honest signature. Miri observes the executable paths after erasure. Evidence for the tracked permission lifetime and the forwarder's general contract remains open under requirement 17. Archive review (`evidence/tbmon/runs/2026-12-18-r17-r24/README.md`)
* `honest_expand_exec.rs`. Checker B fails closed: `expand<T>` returns a pointer call whose pointee is a type parameter, which has no physical effect, so the caller's call on executable storage cannot be instrumented. Known gap; Miri is clean on 4 of 4 seeds. Closing it needs a `GenericArgumentReturn` physical effect for a lowered pointer call inside a generic forwarder.

Before `freed_lender`, checker B rejected `expand_fnptr.rs` at the call `expand(&*b)` in `dangling`, line 21 (fail-closed: `expand` has no physical effect). That was the wrong operation: `dangling` returning the borrow is not itself a memory access, and a caller that never reads the result has no undefined behavior.

Five alternatives were rejected. Each names the program that decided against it.

* **The body-derived discharge**, the previous version of this rule. The target's `retained` dependency, derived from its body, was applied at calls through the pointer. The body had to pass shape checks on its parameters and result, and a call through the pointer had to be forwarded to the enclosing function's result or borrow a tracked owner. The deciding programs are `local_pointer_call.rs` and `expand_mut_tracked.rs`. Both are sound. The body-derived version rejected the first at the call, line 16 (a pointer call had to be forwarded), and the second at the call, line 22 (the two-phase limit). Both now verify under checker B, and `local_pointer_call.rs` also under checker A. The body-derived version had no check without `--check-loans` except rejecting every coercion.
* **An outlives witness around the result** as the checker A injection, for example a call of `fn witness<'x: 'l, 'l>(r: &'l T) -> &'l T` per mapped condition. Not implemented. The deciding program is `local_pointer_call.rs`: its condition is `for<'x> 'x: 'static`, and a witness would require the borrow of the local `perm` to be `'static`. The direct call checks `'inp: 'out` at the instantiation rustc infers, where `'out` is the region of the uses of `r`, and the program verifies. This is inferred from the instantiation, not measured.
* **A decoration on the pointer type.** Not implemented. The deciding program is `stale_reader_fnptr.rs`, line 18: the annotation fixes the VIR type of `f` to the undecorated pointer type, so a decorated initializer would not have the binding's type. `fn_pointer_in_struct_and_generic` stores pointers in a field and a `Vec<fn(u64) -> u64>` whose declared types carry no decoration; it verifies 5 of 5 under both checkers.
* **An attribute on the `let f` binding.** Not implemented. The deciding program is `stale_reader_copied_pointer.rs`: `let g = f; g(&&(), x)`. An attribute on `f` does not reach `g`. Measured on the build before copies were followed, which behaves as the attribute would, the program was rejected at the call, line 20, in place of the stale read, line 94.
* **The table-free draft.** The loan pass resolved every `ToDyn(ExecFnByName(g))` from the VIR alone. The deciding program is `stale_reader_fnptr.rs` without `--check-loans`: the draft verifies it (4 verified, the measurement before FP); checker A rejects it inside `expand`. The loan pass sees no regions and cannot tell a coercion that drops a bound from one that does not.

**(open)** A target with several parameters on the long side of a bound yields several edges; `LoanDependency` has one parameter, so FP5 rejects the coercion. Pointers that escape the body, joins, and coercions without an annotated `let` type are rejected at the coercion. The soundness argument for both checkers is informal: checker A relies on rustc's checking of the direct call; checker B relies on the retained-borrow rule (GR3, GR11) and on an edge that no rule establishes (see the corrections below).

**Corrections (audit of 2026-12-18).** Retracted, do not cite: "the physical identity effect [is] an over-approximation of what the target returns, which the mapped condition guarantees for the accepted form". An outlives condition bounds how long the result must stay valid; it does not identify the allocation or loan the result points to. A target with the signature of `lifetime_translator` may return a shared reference to an immutable static. FP5 and FP7 nevertheless give the call the edge "the result derives from argument `i`" and the identity effect on argument `i`, and `returned_dependency.rs` uses that edge in place of the target's contract. The modular design (Obtaining the contract, above) requires the opposite: the mapped condition is an obligation of the coercion; the return origin and the access effects are guarantees of the target, proved against its body and carried in its contract, which a caller may then use through the pointer. Every target in the run returns its argument unchanged (`{ val }`), so no measurement covers a target that returns anything else. The recorded diagnostics (`stale_reader_fnptr.rs`, line 93; `expand_fnptr.rs`, line 30) were produced under the assumed edge.

Three further claims of FP4, FP7 and FP8 are narrower than stated. FP4: `fn_pointer_source` follows at most 64 `let` initializers, while `check_uses` follows copies to a fixed point, and no check confirms that every call accepted by `check_uses` was lowered as a direct call. FP7: the per-call lowering skips a call for which `pointer_call_effect` returns no effect; only the enclosing function's coverage status is checked, so the set of calls that needed an effect is not compared with the set that received one. FP8: the check confirms that each table entry has a `ToDyn` node, not that each entry's obligation was discharged. FP1: `dropped_bounds` does not compare the pointer's own implied bounds with the target's, so it may report a bound as dropped that the pointer type still implies (which rejects more, never less).

**Implementation update (2026-12-19, measured on the rebuilt worktree).** The worktree implements the corrections' demand. All 24 earlier programs keep their verdicts (`verdicts.txt`; the assumed-edge build's file is kept as `verdicts-2026-12-18-assumed-edge.txt`), and the four suites pass (fn_pointers 5/5, traits_dyn 56/56, safe_api 35/35, closures 12/12, `suite-logs-2026-12-19/`). Reviewer dispositions are recorded below (2026-12-19).

* R8: both assumed-edge sites take a call's return origin from the target's proved contract (`fn_pointer.rs::check` via `cx.contracts`, and the nonstatic arm of `returned_dependency.rs`); the mapped condition stays a residual. A coercion whose target has no proved return origin is rejected at the coercion.
* R19: each skip in the physical lowering is a blocking error at that call (`Lowering::lower`); `fn_pointer_source` errors at its 64-step bound instead of returning silently.
* R15: rust_verify records every call lowered as a direct call (`ErasureInfo::direct_calls`); `check_uses` reconciles its accepted calls against that set in both modes.
* R24: `check_uses` and `check` return without walking a body that has no recorded coercion (and, for `check`, no imported pointer obligation), removing the idle walks the 2026-12-18 source inspection counted.
* New regressions in the run directory: `static_target.rs` (promoted-constant origin), `box_leak_target.rs`, `arg0_target.rs` (requirement 21's covering-set case, now exercised rather than inferred), `first_second_pair.rs` (join), `write_before_read.rs`. Expected verdicts are stated in each file's header comment; measured verdicts follow the rerun.
* R17 evidence recorded: seeded Miri is clean, 8 of 8, on `expand_mut_tracked.rs` and `reader_uses_before_release.rs` (`miri/verdicts.txt`, 2026-12-19).
* Runner parity on the proved-origin build: all 72 runners agree between the main-copy binary and the worktree binary (50 rc=0 on both, 2 pre-existing rc=1 on both, 20 same-reason skips; `runner-parity-2026-12-19.log`). No runner changed verdict between the assumed-edge and proved-origin builds.
* Separate caller, measured (`evidence/tbmon/runs/2026-12-19-separate-caller/`): the provider crate is verified once with `--check-loans` (3 verified) and exported; `export_verified_loan_effects` re-exports the proved contracts. A caller crate verified with only `api.vir` and the rlib, no provider source, proves the first/second join's value postcondition (1 verified, 0 errors in both modes). Correction (audit of 2026-12-19): the earlier wording "both watch choices" is retracted; `choose(c)` selects the target, not a watch, and the caller's own JSON report gives `choose` the physical coverage status `unsupported_body`, so the monitor did not instrument the read. The same statuses hold in-crate (`first_second_pair.rs`: `choose` unsupported_body, `second` returned_reference_needs_lowering), so the gap is the join and the static-returning provider, not crate separation. What the run demonstrates is value-contract modularity and fail-closed rejection; the modular-callback acceptance criterion (each provider proves the callback's loan contract, then an instrumented caller justifies the read for an arbitrary watch) stays open. A residual-bearing cross-crate coercion fails closed at the coercion in both modes: `mapped_conditions` requires a local DefId for `assumed_wf_types`, so an imported target's residual is not mapped. The use-site discharge of a residual therefore stays an in-crate demonstration; the lift (map the exported `implied_outlives` through the same region walk) is recorded in the run's README with its deciding programs (`caller_stale.rs`, `caller_sound.rs`).

**Second audit (2026-12-19), findings and applications.** A read-only audit replayed the provider, the separate passing caller, the same-file callback example and two gallery positives on the current compiler. Applied here: the "both watch choices" retraction and `unsupported_body` coverage correction (above); the binary-hash attribution fix (0a78975d is `rust_verify`, 10d28bdc is the `verus` driver). Findings recorded as open evidence gaps: the full gallery and the generated corpus figures were produced on the 2026-12-18 compiler, so the full gallery was rerun on the current compiler with a preregistered expectation manifest (`evidence/tbmon/runs/2026-12-19-gallery/preregistration.json`; inputs and inventory copied unchanged from the archived run and frozen by hash first). Measured: per-case identical to the 2026-12-18 compiler on all 83 cases in both phases (0 field differences) and a byte-identical UB summary; the gallery exercises no residual-bearing pointer coercion, so this is parity evidence for the R8 change, not coverage of it. The "19/19 corroborated" UB count uses the disjunctive rule (gallery mark or same Miri access); at Miri's primary access alone it is 9/19, and the comparison measures downstream access diagnostics, not validation of the original coercion. The running corpus comparison is pinned to the older snapshot binaries and is recorded with that lineage. The 2026-12-19 fixtures' expected verdicts were written in header comments but not frozen in a hashed manifest before the run; the two line-number corrections are measured observations with that preregistration gap, closed for subsequent runs by `fixture-hashes.txt` and the gallery preregistration. R24's cost criterion stays open on the current compiler: the idle body walks are removed in source, the bookkeeping maps are still built, and timing is unmeasured. Three modular-callback gaps from the same audits stay open: the physical call effect is still synthesized from the proved parameter's index and the pointee type rather than taken from the provider's exported effect; the coercion refinement proof (R6 wrapper) is unimplemented; and reconciliation of each accepted call against the checks actually emitted for it (as opposed to against the direct-lowering set, which R15 now has) is not performed.

**Reviewer dispositions (2026-12-19).** An independent reviewer with no implementation context checked the claims against FPC-DLM-REQUIREMENTS.md on the candidate binary (release rust_verify built Dec 19 10:17 from the worktree source, nothing newer than the binary; sha256 prefix 0a78975d for `rust_verify`, the compiler; the `10d28bdc` prefix quoted in the reviewer archive is the `verus` driver wrapper, built Dec 17, from the same build tree). Archive with logs, variation sources and hashes: `evidence/tbmon/runs/2026-12-19-reviewer-1/README.md`. Its dispositions, verbatim:

1. "R8 proved-origin rule — CONFIRMED (code path)." The `origins` map is built solely from `cx.contracts[target].retained`; `PointerCoercion::edges` has exactly two consumers, both inside the multi-edge rejection count, and no `LoanDependency` is ever built from it; `retained` is assigned only by body derivation or the `trusted_loan_dependency` attribute (external_body required, flagged trusted). Caveat, verbatim: "'proved' = checked static derivation over the provider's VIR body or an explicitly trusted declaration, not an SMT-discharged ensures."
2. "Two demonstrations — CONFIRMED." Rerun on the candidate binary: `stale_reader_fnptr.rs` rejected at 93:43 (the post-release stale-permission read); `expand_fnptr.rs` rejected at 30:5 (the freed-Box read). Both match `verdicts.txt`.
3. "R21 arg0_target — CONFIRMED." The provider returns `*proof`, which the derivation refuses, so rejection precedes edge construction; the condition's argument-1 edge is never assigned. Reviewer note, verbatim: "this is fail-closed rejection, not a computed covering set (R21's full row stays open per the register)."
4. "R19 — CONFIRMED." All seven unsupported branches in `Lowering::lower` return a blocking error anchored at the individual call. Measured: the reviewer's `chain_70.rs` (70 chained lets) errors at the 64-step bound in both modes; `chain_10.rs` behaves normally. Caveats: the body-not-instrumented rejection emits one error per body at the first affected call; six lower branches confirmed by inspection only.
5. "R15 — CONFIRMED (code-inspected; mismatch branch untriggerable from source)." Recording, unconditional reconciliation in both modes, and the blocking check were each verified in the source; the accepting side is exercised by all reruns.
6. "R17 Miri — CONFIRMED." 8 of 8 seeds clean with expected stdout and zero undefined-behavior lines; the miri-crate bin sources are byte-identical to the fixtures. Scope, verbatim: "4 seeds, executed paths only, as the summary itself states."
7. "R24 verdict half — CONFIRMED with one caveat": the suites pass 5/5, 56/56, 35/35, 12/12, but vargo ran them on a debug-profile rebuild of the same source state, not the literal release binary.

Reviewer variation, chosen independently: `var_a_identity_origin.rs` (provider body `{ val }`, provider renamed) is accepted at the coercion and fails closed at the use (25:13); the rename changed nothing, so there is no helper-name recognition. `var_b_static_origin.rs` (identical type, residual and consumer; body `{ &7 }`) moves the verdict to the coercion (20:70, "no proved return origin"). The retracted assumed-edge rule would have given both programs the argument edge; this pair is the controlled comparison the 2026-12-18 correction demanded. Supplementary variation: `chain_10.rs`/`chain_70.rs` for the 64-step bound.

Reviewer finding, applied: `static_target.rs` and `write_before_read.rs` were edited after the archived run (header comments recording measured verdicts were added), so `verdicts.txt` carried stale line numbers for them. The four entries were refreshed by a rerun on the same binary (static_target 20:5 and 19:70; write_before_read 17:5 and 23:13; operations and reasons unchanged) and the fixture and binary hashes are pinned in the run directory's `fixture-hashes.txt`. Cosmetic finding recorded for the next rebuild: the 64-step diagnostic contains an embedded whitespace run.

### Demonic nondeterminism (primer)

Demonic nondeterminism is an encoding that turns a universally quantified property into a single symbolically chosen witness plus the ghost state needed to judge it. To prove `forall i. P(i)` over the locations a program touches, the instrumentation does not assert `P` at every location. It introduces one unconstrained variable `i` (a nondeterministic value in Kani/CBMC, an arbitrary ghost parameter in Verus), tracks only the state needed to evaluate `P` at that one `i`, and asserts `P(i)`. If no choice of `i` yields a counterexample, the universal property holds; if some location violates `P`, the solver picks the exposing choice and the trace names it. The term comes from the semantics of nondeterministic programs: a demonic choice is resolved against the program, so a proof must survive every resolution.

The point of the encoding is where the quantifier is grounded. Shadow-memory instrumentation grounds the forall statically: one tracked copy per byte, cost proportional to the footprint, fixed before the solver runs. The demonic encoding keeps the quantifier symbolic through instrumentation and hands it to the solver, which grounds it lazily during its search: an existential search for a falsifying witness in bounded model checking, a proof over an arbitrary witness in deductive verification. One ghost cell replaces the shadow map. The encoding is complete for pointwise properties: when every violation is exposed by some single witness, monitoring one witness suffices (R11 states this for the loan monitor).

The illustrated guide (J. Salzberg, R. Delmas, "Demonic non-determinism for property instrumentation") builds the encoding in four steps on arrays: pick one cell demonically and assert its property at the end; add ghost state (a write counter) for history properties; interleave the assertions with execution so the failure is reported at the violating statement; drop to byte granularity by testing whether each written range covers the monitored byte before updating the ghost state.

DLM is that fourth step applied to Tree Borrows. The demonic choice is the watch: one loan, its allocation, one byte, and the protector state. The ghost state is the monitor: the borrow-tree fragment relevant to that watch and the tracked-permission generations. Each access checks its full bounds, then whether its footprint covers the watched byte, then classifies the hit by tag ancestry (R12), and the assertion runs at the access, so a violation is reported where it commits. Contracts extend the demon across call boundaries: a callee is verified for an arbitrary incoming watch and monitor, and at an indirect call the demon additionally picks any target and any return origin the contract admits (R2, R5). Demonic throughout means the same thing: every choice left open is resolved against the verifier.

### Requirements for the unified FPC+DLM design (recorded 2026-12-18)

The canonical statement of the requirements and of the acceptance procedure is [FPC-DLM-REQUIREMENTS.md](FPC-DLM-REQUIREMENTS.md) (its items 1 to 25 subsume the list below); this section records the register as discussed and the statuses measured on the worktree. FPC is function-pointer and contract support; DLM is demonic loan monitoring (see the primer above). The design must answer three questions at every indirect call: is this target legal to call with these arguments and lifetimes; what can the call do to the caller's watched loan and protector; what can the caller prove about a later access through the result.

Each requirement carries a status against the current worktree implementation: **met**, **partial**, **violated**, or **open**. Scope of the first implementation: it claims the closed-world fragment (known target sets, checked conversions, fail-closed everywhere else) and does not claim the universal default contract of R3 and R5, which is the open theorem. A demonstration on examples must not be reported as that theorem.

**Callable contracts and modular verification**

* **R1. One contract for direct and indirect calls.** The caller establishes requires; the callee proves safety and ensures once, for every admitted input and watch. A separately compiled caller uses the exported contract without the body. *partial: `returned_dependency.rs` derives contracts and pointer calls now consume them (R8); a separately compiled caller is measured for the no-dropped-bound case at the value level only (first/second join, 1 verified with only `api.vir` and the rlib, `evidence/tbmon/runs/2026-12-19-separate-caller/`; the caller's physical coverage is `unsupported_body`, so the monitor did not instrument the read), while a residual-bearing cross-crate coercion fails closed at the coercion.*
* **R2. Monitor effect and returned tag constrained jointly.** The caller supplies watch, incoming monitor and argument tags; the postcondition constrains the outcome pair (monitor_after, result_tag) jointly. For a multi-target pointer the ensures is a disjunction over whole pairs; no proof may mix one target's monitor with another's tag. A call whose result is discarded still has monitor effects. *open; proved by hand for the two-target ghost model (5 verified, 0 errors; archived at `evidence/tbmon/modular/callback_loan_contracts.rs`).*
* **R3. Default contract derived from the full Rust type.** Ordinary safe code needs no loan annotations. The rule covers shared and mutable references, several lifetimes, generics, stored references, interior mutability and dynamic extents. For `fn(&u32) -> &u32`, both `return x` and `return &GLOBAL` must fit; the signature alone justifies neither `below(result, x)` nor "the call reads only through x". *partial: one supported form.*
* **R4. Proved refinements.** A target may prove which place it returns, which permission its result retains, or its access order; internal functions may require more when every call site proves it; a public safe API establishes safety for every call its Rust interface admits. *partial.*
* **R5. The safe-client criterion.** A well-typed safe caller establishes the default precondition by Rust typing alone and stays safe on the default guarantee, in both crate directions. The theorem's typing judgment is rustc's plus our coercion check: the system enforces its own hypothesis class by rejecting the rust#25860 witnesses at the coercion or carrying the residual, and the theorem states this. *open (G4).*

**Function-pointer coercions and higher-order calls**

* **R6. Check the conversion itself.** At `let p: C = f`, verify a proof-only wrapper with C's signature, binders and precondition, whose body calls `f` on `f`'s proved contract; it must establish `f`'s requirements and deliver every outcome C promises, adding no executable call and no retag of its own. *open.*
* **R7. Preserve every residual obligation.** A bound the destination does not imply is proved at conversion or carried in the pointer's contract and proved at each instantiation; unrepresentable or undischargeable means the conversion is rejected. *partial: table keyed by coercion AstId, local copies only.*
* **R8. Outlives and provenance stay independent.** A residual (`'call: 'env`) is a requires; "the result derives from argument i" is an ensures needing a target proof. Turning the former into the latter was the recorded soundness error of the 2026-12-18 implementation (corrections of 2026-12-18); the 2026-12-19 worktree removes both sites. *met on the closed-world fragment: reviewer disposition 1, CONFIRMED (code path), with the caveat that "proved" means a checked static derivation over the provider's VIR body or an explicitly trusted declaration, not an SMT-discharged ensures.*
* **R9. Contracts travel with pointer values.** Copies, joins, fields, returns, captures and cross-crate flows preserve the obligation or pass a checked conversion; target, monitor effect and tag stay correlated at joins; an unverified Rust caller never receives an apparently unrestricted pointer whose safety rests on a hidden precondition. *violated: FP3 bans escape instead. Measured 2026-12-19: contracts do cross crates for targets named at the coercion (the separate-caller run), but pointer values still may not escape, and a residual-bearing cross-crate coercion fails closed.*
* **R10. Verify `apply(f, x)` once.** An opaque consumer uses the declared contract; a forwarding function may carry an abstract contract K refining C and instantiate it at its call sites; the rule survives the callback being called twice, skipped, or stored. *open.*

**Demonic loan monitoring and the Verus interface**

* **R11. The monitor's claim, stated precisely.** For each supported feasible violation some legal watch exposes it; a successful proof covers every legal watch; a concrete counterexample has a feasible source execution; insufficient contract, failed induction and unsupported construct are distinct verdicts. *partial.*
* **R12. Right bytes, right order.** Bounds of the whole access first, then footprint against the watched byte, then classification by tag ancestry; projections, slice lengths, raw layouts, pointer slots versus referents, two-phase borrows, moves, drops and protector release preserved; covered exits stated, including unwinding where supported. *partial.*
* **R13. Tracked permissions and concurrency before erasure.** Moves, partial moves, reinitialization and proof-call uses affect ownership; pure spec mentions do not; a returned reference may depend on a physical loan and a borrowed permission at once; lock and FIFO examples exercise cross-thread transfer. Detecting a stale permission and proving a protocol are distinct claims. *partial.*
* **R14. Usable surface.** Authors write callback requirements, residuals, provenance and effects with ordinary Verus contracts and `span`, `below`, `readable`, `writable`; lemmas and loop invariants read the implicit state; event IDs, monitor parameters and routine retags are generated. *partial: `span` public; `below`, `readable` assertion-only.*
* **R15. Preserve what checking needs.** Typed binders, implied bounds, modes, places and call identities captured before lowering loses them; instrumentation in VIR on the existing SST/AIR pipeline; executable ABI unchanged; each accepted indirect call has evidence its obligations were discharged or validly forwarded. *met for the reconciliation half (2026-12-19): rust_verify records every direct-lowered call identity and `check_uses` blocks any accepted call outside that set, in both modes; reviewer disposition 5, CONFIRMED (code-inspected; mismatch branch untriggerable from source). The capture-before-lowering half is unchanged.*
* **R16. Success measured by the method.** Author source in, compiler-inserted checks, provider proved, caller verified with provider source unavailable; positive and negative neighbors across the corpus; ingestion, lowering, coverage, proof success and failure-at-expected-operation reported separately; rustc-assisted, standalone DLM, Miri and hand-model results distinguished (`corpus/README.md`, "What counts as a result", line 170). *partial (2026-12-19): the FP5/FP7 construction that violated this is removed (R8), and "caller verified with provider source unavailable" is measured for the first/second join at the value level (`evidence/tbmon/runs/2026-12-19-separate-caller/`; the caller's physical coverage is `unsupported_body`); the residual-bearing cross-crate case fails closed at the coercion, so its use-site half is in-crate only.*

**Additions from the implementation record**

* **R17. Two independent checkers.** Checker A uses rustc lifetime checking without `--check-loans`. Checker B must justify its checks under `--no-lifetime` without reading rustc's inferred regions. A disagreement qualifies as a precision difference only with safety evidence for the behavior in dispute. *Partial. Both modes ran. Four archived Miri logs cover the reader's executable path. The archived mutable runs cover the honest-signature control. Those observations leave the tracked obligation and the correctness of FP5's assumed origin open.* Appended 2026-12-19: FP5's assumed origin is removed (R8), and seeded Miri on the two disagreement programs is clean, 8 of 8 (`miri/verdicts.txt`); reviewer disposition 6, CONFIRMED, scoped to 4 seeds per program on executed paths only. The tracked obligation stays open. Evidence (`evidence/tbmon/runs/2026-12-18-r17-r24/README.md`)
* **R18. Contract stability.** A ghost interface never depends on the body's retag count; event names are existentially quantified or monitor-allocated. *violated by the two-target ghost model's caller-supplied names.*
* **R19. Fail closed per call.** A result with a pending obligation fails closed in the physical layer at that call, never a coverage status; bounded searches (the 64-step source lookup) reach a fixed point or error at the bound. *met (2026-12-19): every unsupported case in the physical lowering is a blocking error at that call, and the source lookup errors at its bound (measured with the reviewer's `chain_70.rs`); reviewer disposition 4, CONFIRMED, with its two caveats (one error per body for the not-instrumented case; six branches confirmed by inspection only).*
* **R20. Residual discharge precision.** The wrapper decides legality and names the residual at the pointer type's regions; discharge happens per call at the regions rustc infers from the uses. Deciding program `local_pointer_call.rs` (`for<'x> 'x: 'static`): its acceptance under use-region discharge is measured (2 verified under both checkers); its rejection under type-region discharge is inferred, since that alternative was never implemented. *partial: discharge met (FP4), wrapper open.*
* **R21. Covering set.** Derived dependencies range over every argument whose type and regions admit the output. The counterexample inside the accepted form is now measured: `arg0_target.rs` instantiates `lifetime_translator` with a provider returning `*arg0`; the derivation refuses it, the coercion is rejected, and the argument-1 edge is never assigned. *partial: the wrong edge is unreachable and the failure is closed (reviewer disposition 3, CONFIRMED), but no covering set is computed; a multi-argument origin is rejected rather than represented.*
* **R22. Symbolic widths and layouts.** Contracts parametric in pointee width; type-parameter pointees supported or reported distinctly (closes the `honest_expand_exec.rs` gap once). *violated.*
* **R23. One callable mechanism.** Function pointers, closures and `dyn Trait` methods are callable values with contracts on Verus's `call_requires`/`call_ensures`, not a parallel system. *open.*
* **R24. No regression, no idle cost.** The recorded worktree suites pass (fn_pointers 5/5, traits_dyn 56/56, safe_api 35/35, closures 12/12). The common runners have matching exit codes for the 120 recorded phases. *Partial. The source shows four FPC body walks in Checker A and at least ten in Checker B for eligible bodies without relevant coercions or imported obligations. Checker B also builds FPC bookkeeping maps. The idle compiler-work requirement therefore fails on this worktree. The archived scalar-loop and record-layout fixtures have matching SST assertion and loan-spec call counts. The timing comparison awaits corpus completion.* Appended 2026-12-19: the counted idle walks are removed (`check_uses` and `check` return before walking a body with no recorded coercion and, for `check`, no imported pointer obligation); the suite half is reviewer disposition 7, CONFIRMED with the caveat that the suites ran on a debug-profile rebuild of the same source state. The timing measurement still awaits the gated run. Evidence (`evidence/tbmon/runs/2026-12-18-r17-r24/README.md`)
* **R25. Negative results are first-class.** Every rejected alternative names its deciding program and whether its verdict was measured or inferred; retractions stay visible. The method has already caught the FP5/FP7 edge and the line-21 misplacement. *met.*

The open design problem is R3 with R5: a default contract weak enough for every safe implementation and strong enough for every safe caller, with everything stronger flowing only through proved refinements (R4, R6). The two-target model shows the mechanism; no example can establish the universal claim.

### Pointer-carried contracts (proposed, 2026-12-18)

**Scope of the first native demonstration.** Verify a closed-world fragment with complete, known target sets. Prove each provider once, check every conversion, and verify a separate consumer using only the exported callable contract. Fail closed elsewhere. The earlier worktree and two-target ghost proof do not establish this milestone. Deriving default contracts sound for every safe implementation of a Rust type and proving adequacy for arbitrary unverified clients remain open. For that theorem the typing hypothesis is rustc's safe typing judgment augmented by our enforced coercion check, including across crate boundaries. [Normative requirements and review criteria](FPC-DLM-REQUIREMENTS.md)

* **Default contract per callable type (goal).** Derive it from the full Rust type. The caller passes its watch, monitor state and argument tags. The postcondition relates the outgoing monitor and result tag jointly to those inputs and admits every allowed origin and effect. The Verus implementation has monitor predicates in `vstd/loans.rs`. For all callable forms, expose the contract through `call_requires` and `call_ensures`. Existing predicates alone do not establish this default.
* **Checked two-target model.** For `first(x) { x }` and `second(_) { &GLOBAL }` under `for<'a> fn(&'a u32) -> &'a u32`, the model requires both targets' preconditions and allows either postcondition over the whole (monitor, tag) pair. Its caller proves an immediate read from that disjunction. The recorded run reported 5 verified, 0 errors. The model fixes the width at four bytes and makes the caller supply event names specific to the static branch. It leaves the target-independent interface and generic layout requirements open. Model source (`evidence/tbmon/modular/callback_loan_contracts.rs`)
* **Coercion check as a proof-only wrapper.** At `let p: C = f`, check a wrapper with C's binders and contract using the provider's independently proved contract K. Prove that C admits only calls allowed by K, including all implied bounds, and that K's possible outcomes under C's precondition satisfy C's postcondition. A missing precondition may be carried in a restricted C′, then both checks must be repeated. A claimed origin or effect still requires a provider guarantee. Leave an undischarged obligation unverified. Check completeness against the target's full requirements independently of the residual-proposal routine.
* **Residuals ride the pointer's contract.** A residual is a requires clause over the pointer's call lifetimes, owed at every call; it supplies no return-provenance fact. Passing, storing or returning the pointer demands that the destination's declared contract subsume C' (today's FP3 rejection, restated as a contract mismatch the user can fix by declaring the parameter's contract).
* **Instantiation at use.** The wrapper names the residual at the pointer interface. Checker A must discharge it for the regions instantiated at each call, taking its uses into account. The direct-call prototype accepted `local_pointer_call.rs`. Its region instantiation was not recorded. The competing witness at the pointer type's declared output region was never implemented. Its rejection of this program is a prediction. Checker B must independently justify the corresponding uses and escapes without consulting rustc's inferred regions. Recorded outcomes and alternatives (`evidence/tbmon/runs/2026-12-17-fnptr-fp/summary.txt`)
* **Stable names, layouts and origins.** Hide target-specific event names by existential quantification or monitor allocation. Carry symbolic widths and dynamic metadata through the contract. Compute every possible argument dependency, including stored references. Other origins allowed by the full type, including statics and fresh allocations, remain possible too. The proposed `*arg0` case challenges a single argument edge by reasoning and still needs a measured verdict. Membership in the set alone proves no particular origin.
* **Acceptance criterion for the native demonstration.** Verus instruments the author's source, verifies the callee independently, and verifies a separate caller through the exported contract; rustc rejection, monitor rejection at the expected operation, missing coverage and an unproved obligation are reported as distinct outcomes. A hand-instrumented model, a trusted identity rule, or a matching exit code does not establish it. The current FP5/FP7 edge fails this criterion by construction; the ghost model passes the callee and caller steps by hand and the compiler steps not at all.

**Measured gap on the current compiler (third audit, 2026-12-19).** The first missing step is applying a provider's proved loan contract through an ordinary function pointer. Four safe callers reading a u32 through a returned shared reference, all with zero residual obligations, verify at the value level under `--check-loans --no-lifetime`. The caller's physical coverage is local_frame_instrumented for the direct call `first(&x)`; missing_call_contract for `let f: fn(&u32) -> &u32 = first; f(&x)`; unsupported_body for a join of two providers that both return x; and unsupported_body for a join of `first` with a static-returning provider whose effect is itself verified (shared_static_return_instrumented). The second program isolates the gap: the compiler has proved `first`'s return contract, and the pointer assignment loses it at the call. The causes in the source: the frontend records a pointer-coercion entry only when it finds a dropped bound; an ordinary indirect call lowers to `exec_nonstatic_call`, whose contract carries only the value-level arguments and result; the physical pass looks up a return effect by callee name and recognizes pointer bindings only from named items and local copies, so an `if` initializer is not lowered; and when lowering fails Verus keeps the original body for functional verification and records the coverage failure. Programs and statuses (`evidence/tbmon/runs/2026-12-19-pointer-contract-gap/README.md`)

**The design suffices for the modeled read (measured).** The archived two-target ghost model proves 5 of 5. Removing only `callback_post` from the opaque caller's assumptions leaves 4 of 5 and fails exactly `access_ok(after, r, false)`. The read's loan proof therefore depends on the callback postcondition and on nothing else; the native demonstration must exhibit the same dependency. The model's four-byte pointee and caller-supplied event names keep the general interface (R18, R22) and the safe-client theorem (R5) open. Ablation (`evidence/tbmon/runs/2026-12-19-pointer-contract-gap/callback_ablation.rs`)

**Effect justification (design error in historical FP7, still present).** Retracted as a soundness basis, do not cite: the physical lowering's construction of an identity effect from a retained dependency. The corrected checker takes the retained dependency from the provider (R8); `Lowering::lower` then takes the argument index and the pointee type and constructs the effect of an identity function. A proved return origin ("the result derives from x") does not establish what else the provider did before returning: it may have accessed another argument or created a borrow the watch observes. The lowering needs a proof of the whole effect it applies. The audit found the missing justification in the source and did not establish an unsafe acceptance through it; the status is an unproved step, not a measured unsoundness.

The following three rules are added to the pointer-carried design. They refine the bullets above and do not replace FPC-DLM-REQUIREMENTS.md.

1. **Every callable value used in a loan proof carries its checked loan contract.** Assigning `first` to a pointer preserves its certified effect even when the coercion has zero residual obligations. A residual adds a typed precondition and supplies no evidence about return origin or monitor effects. The ghost inputs and outputs are exposed through `call_requires` and `call_ensures`. Deciding program: `row2_pointer.rs` (missing_call_contract today; must become instrumented with the read justified from `first`'s exported effect).
2. **Each conversion is proved from the provider's exported contract.** For every admitted input and watch, the pointer precondition implies the provider precondition, and every outcome the provider can produce satisfies the pointer postcondition. A known target keeps its proved precision. At a join, the selected target stays correlated with its whole outcome: monitor, result tag, tracked dependencies and visible stores. An identity effect is applied only when the provider established it. Residuals are discharged at conversion or carried through every call and escape. Deciding programs: `row3_join_same.rs`, `row4_join_static.rs` (unsupported_body today).
3. **The native acceptance test depends on the loan guarantee.** Verify `apply(f, x)` once with only the callback interface available. At `*r`, identify the emitted permission check using the monitor and tag delivered by `f`. Removing the guarantee needed for that read must make the loan proof fail, as in the ablation. Missing coverage blocks a claim of loan safety at the affected operation; the ordinary value verdict is reported separately. The separate-caller `choose(c)` run establishes cross-crate value reasoning and is reported as that.

**Gallery failures with separate causes.** Three gallery failures need different changes and keep separate verdicts. `count_to` needs an inductive physical contract for recursion (its root reports missing_call_contract). `nested_bump` verifies on the archived compiler with a higher solver limit, so its failure is a resource bound. `m_other_field` is an information limit: a caller that knows only "the result is somewhere in the pair" cannot establish disjointness from `p.b`, and a provider-proved field guarantee closes that proof. These three are recorded from the audit and were not rerun here.

#### Typed residuals at indirect calls

When the destination's Rust pointer type leaves a provider requirement unexpressed, the checked callable interface must either establish it at conversion or carry it as a typed precondition. A residual is the latter case. It is a requirement on each invocation. The provider's postcondition specifies the resulting monitor state and any returned tag and tracked dependencies under that precondition.

```text
provider proof K
    │  function-to-pointer coercion proves C admits only calls K allows
    │  and every outcome of K on those calls satisfies C
    ▼
pointer value with checked contract C and its inherited condition
    │  checked transfer preserves C
    ▼
opaque call p(args)
    │  instantiate C.requires with the actual argument loans and demanded extent
    │  DLM proves the invocation obligation in the incoming state
    ▼
apply C.ensures to the outgoing monitor and any returned tag and dependencies
```

The consumer can verify the call from the exported interface. Proofs at construction and transfer establish that every provider reaching the opaque callback parameter implements that interface. [Acceptance evidence for the inherited residual](FPC-DLM-REQUIREMENTS.md#milestone-for-an-inherited-residual)

**Gap in the c4 paths.** `LoanSignature` stores typed lifetimes and bounds, but the mapped residual in `PointerCoercion` is diagnostic text plus argument indices, keyed by the coercion expression. Ordinary `call_requires` and `call_ensures` concern value arguments and results. The fixed shared callback path proves an entry condition and couples the outgoing monitor with the result tag through separate loan lowering. The residual path takes the provider's retained dependency and synthesizes an identity effect. A provider can return a reference derived from an argument and change the monitor through other operations. [Typed signature](../../vir/src/ast.rs#L1862) · [Coercion record](../../vir/src/resolution_inference.rs#L312) · [Indirect call](../../vstd/pervasive.rs#L122) · [Synthesized effect](../../vir/src/loan_check/physical.rs#L361)

**Callable interface.** Keep residuals as typed predicates in the callable precondition. For example, `Outlives(BoundRegion(0), CapturedRegion(0))` binds the first region afresh at every call and fixes the second when the interface is formed. Preserve binder identity, scope and substitutions before Rust-to-VIR lowering erases them. For each supported residual, retain the information that identifies its evidence at invocation, such as a reference in an argument or a projection from it. Expose the ordinary contract, residuals and loan effects through `call_requires` and `call_ensures`. The following pseudocode gives their proof inputs. Instrumentation supplies the ghost arguments. Authors can use existing observations such as `span`, `below`, `readable` and `writable` where applicable.

```text
context = (args, region_instantiation, watch, monitor_in, arg_tags, arg_dependencies)
call_requires(f, context) = value_precondition ∧ residuals ∧ loan_entry_conditions
outcome = (result, monitor_out, result_tag, result_dependencies, visible_changes)
call_ensures(f, context, outcome) = provider-proved relation over the whole outcome
```

**Coercion and transfer.** Use the provider's checked contract `K` and the destination contract `C` in a proof-only wrapper. For every admissible substitution, initial state and watch, prove `Pre_C => Pre_K` and, for every provider outcome, `Pre_C && Post_K => Post_C` after mapping the inputs and outputs. Compare against the provider's complete requirements, including declared and implied bounds, independently of the routine proposing the residual. Prove a remaining premise at coercion or carry it as part of a restricted destination precondition and check refinement against that interface. An unsupported mapping blocks conversion. Evidence must apply to the pointer value that reaches the call. For example, verification of a pointer-returning function must establish the callable contract on its result, and an import must preserve that guarantee. The executable representation and event sequence are unchanged by the refinement proof.

**Invocation.** Evaluate the callee and arguments in program order. Bind the call regions, resolve the argument tags and tracked permissions, and prove the instantiated precondition at the call before using the provider's guarantees. Apply the postcondition to an arbitrary allowed outcome, then verify the continuation for every allowed outcome. Install the monitor, tags and dependencies from that same outcome. A repeated invocation proves its own precondition against its own incoming state. An unmet call precondition fails at that call. Perform the call proof and apply its effect even when the result is ignored, including any retags or drops required by the semantics. Use the state at each later access to check the returned tag and dependencies. Account for each residual-bearing call by its operation ID in the emitted proof or blocking diagnostic.

**DLM rule for a bounded local extent.** Give each supported residual a lowering rule with a soundness argument. For a first rule, choose a reference whose lender is identifiable and a demanded extent bounded by a statically known local scope. Instantiate the predicate with the actual lender and demanded extent. Establish the provider's entry requirements and prove that the lender supports the uses that the contract permits over that extent. An observation such as `readable` establishes permission for an access in the current monitor state. Duration requires additional evidence, such as a verified capability covering the scope and a proof of preservation under actual accesses, calls, moves and drops. The provider and caller use the same interpretation of the residual. Any deferred preservation check needs a soundness argument covering all relevant operations and boundaries. A reference that escapes the supported scope needs a contract that justifies its longer demand, including any genuine `'static` promise. Checker B uses declared frontend facts and its own proof of validity. Checker A discharges the same call condition with rustc at the actual use-site instantiation.

**Implementation order**

1. Add the typed callable precondition and joint outcome in VIR and expose them through the existing callable predicates. Use an explicit, nonempty permission precondition for the first opaque-parameter control.
2. Generate both refinement obligations at coercion and carry the checked evidence through the supported local value paths. Gate admission at boundaries on evidence for the particular callable value.
3. Lower the call to its precondition assertion and joint effect, including a call with an ignored result. Replace the synthesized identity transition on the residual path with a provider-proved effect.
4. Generate one inherited, typed outlives residual at coercion and discharge it using the bounded local extent rule at each invocation. Record the instantiated residual and the DLM proof in Checker B, and the separate discharge in Checker A.
5. Export and import the checked interface and evidence for the pointer crossing the crate boundary. The current effect export gate excludes `--no-lifetime`. A Checker B export needs evidence from the standalone proof for the contracts it certifies. Verify the opaque consumer with the provider's body unavailable, then extend the rules to joins, stores, captures and longer-lived results. Preserve the selected target's correlation with its whole outcome. [Current export gate](../../rust_verify/src/verifier.rs#L2921)

**Evidence for gallery claims.** First validate the mechanism with sound Rust callbacks and proof controls that remove a required condition at coercion or leave it unproved at invocation. For each applicable gallery result, identify the original condition, the proof of refinement, the checked interface that reaches the call, the instantiated DLM obligation and the provider guarantee used by the continuation. Report the expected operation and the actual reason for the verdict. A diagnostic at a later access can establish a failed access check given the delivered tag and state. Credit deferred-condition checking only when the invocation obligation itself is established or rejected. Record unsupported coercions and calls separately. [Gallery acceptance procedure](FPC-DLM-REQUIREMENTS.md#milestone-for-an-inherited-residual)

### Function pointers in the native checker (shift of 2026-12-19)

This section records what the shift of 2026-12-19 (19:25 to 03:20 on 2026-12-20) added to checker B for calls through function pointers: each rule, the claim it retracts, its deciding program, and the evidence. It is not a status page. The final candidate is c4: `rust_verify` sha256 `2c86deaf22fe6dee1f5bda133fb83f2f2180c474b8b9251f288cc8011bbad1a8`, `vstd.vir` `45ea5893af1cb8287eeed55c8e2fba82139bee85318afba628ccebdabfb66002`, source 3c691b20 plus the staged patch (`git diff --cached`, sha256 `79854bdb…`, unchanged during the shift) plus the unstaged shift changes (`candidates/c4/shift-changes-vs-staged.diff`, sha256 `b113b776…`). c4 differs from the previous candidate c3 (`rust_verify` `eadee113…`, shift changes `03828493…`) only in `fn_pointer.rs`, by rule 11 (`candidates/c4/c3-to-c4/fn_pointer-c3-to-c4.diff`). Results measured on c3 keep their label; every stage was rerun on c4 (tables below). Every number below names the run that regenerates it; "measured" means a run on c3 unless stated, "inferred" means reasoning from the source. Results and commands (`evidence/tbmon/runs/2026-12-19-apply-demo/`)

**One command.** `evidence/tbmon/runs/2026-12-19-apply-demo/replay.sh <new-label>` checks that the worktree is the c4 source (revision, staged patch and shift-change hashes), rebuilds it only when no process uses the worktree binary, runs `run_candidate_v2.sh <new-label>`, and compares the binary hashes and verdicts with c4. `run_candidate_v2.sh` checks the two frozen manifests (`preregistration.json` 69c17a36…, `preregistration-addendum.json` 2704c57f…), snapshots the worktree compiler with its hashes and diffs, and runs every frozen input in modes A, B and C, the cross-crate chain, and the unchecked-provider negative. Its output for c3 is `candidates/c3/verdicts.txt` and for c4 `candidates/c4/verdicts.txt`; the two are identical line for line. `replay.sh c4-replay`, run once after the c4 regression, rebuilt the worktree with no source change, reproduced the c4 `rust_verify` and `vstd.vir` hashes and gave 39 verdict lines identical to c4 in 1 min 43 s (`candidates/c4-replay.replay.txt`).

**Progression (measured, mode B).** Zero residuals in every program of this table.

| Stage | Program | Shift start | c3 and c4 (identical) |
|---|---|---|---|
| Direct call | `row1_direct.rs` | read local_frame_instrumented | unchanged |
| Single-target pointer | `row2_pointer.rs` | read missing_call_contract | read local_frame_instrumented; the call asserts `first`'s entry and assumes `first`'s proved exit |
| Joined pointer | `row3_join_same.rs`, `row4_join_static.rs` | read unsupported_body | read local_frame_instrumented; every target's entry asserted, outcome a disjunction over whole (tag, monitor) pairs |
| Opaque consumer, one crate | `inputs-v2/apply_opaque_v2.rs` | not lowered | `apply` shared_frame_body_instrumented, 5 verified; `uses` carries four refinement assertions, all verified |
| Opaque consumer, three crates | `providers.rs` → `apply_lib_v2.rs` → `caller_v2.rs` | not lowered | providers export proved effects; `apply` instrumented with no provider in scope; the caller verifies from `.vir` files and rlibs with four refinement assertions built from the imported effects |

Certifying modes: providers certify under `--check-loans` with rustc lifetimes on, because effects are exported only then (`verifier.rs`, `pending_loan_export`); `apply` and the callers certify in mode B (`--check-loans --no-lifetime`). Mode A (plain Verus) verifies every positive program. For residual-bearing pointer calls the shift changed nothing: the 29 rule-FP fixtures of `evidence/tbmon/runs/2026-12-17-fnptr-fp/` give 58 of 58 verdict lines (both checkers) identical to the recorded `verdicts.txt` (`candidates/c3/regress/fp29/`).

**The deliverable at `*r` (measured).** In `apply(f: fn(&u32) -> &u32, x: &u32) -> u32 { let r = f(x); *r }` the emitted SST asserts, in order: the protected retag of `x`, the reborrow passed to `f`, `shared_callback_entry` at `f(x)` ("the call must establish the callback interface of the pointer type"), the retag of the returned reference, `access_ok(monitor, tag of r, false)` at `*r` ("read must be permitted"), the end of the argument protector, and `shared_frame_closed`. The monitor and the tag at `*r` are `shared_callback_exit` and `shared_callback_tag` of the call, for fresh `returned` and `root` constrained only by `shared_callback_choice`; the watched loan, protector and byte are the frame's unconstrained incoming watch. No provider enters `apply`'s proof: in `apply_lib_v2.rs` none is in scope, and in `apply_opaque_v2.rs` the SMT query of `apply` mentions neither `first`, `second_static` nor `SEVEN` (0 occurrences each, `debug/smt-c3/root.smt2`). Under `--loan-pointer-control`, which leaves the returned reference's tag unconstrained, `apply` fails with two loan errors (the retag at `f(x)`, 22:13, and the protector end, 21:1) and no value error; the frozen addendum named "the call's delivered retag or the read". A literal `&7` provider (promoted constant) is recorded separately: `promoted_constant.rs` reads missing_call_contract and its provider returned_reference_needs_lowering, unchanged.

**Obligation chain across crates (measured).** The provider `providers::first` is verified once; its effect (shared_scalar_return_instrumented, parameter 0, width 4) is exported in `providers.vir`. The conversion at `caller_v2.rs:10:31` passes it to `apply_lib::apply`. The caller's query therefore asserts two facts: `shared_callback_entry` implies the provider's `shared_return_entry`, and the provider's exit and tag equal `shared_callback_exit` and `shared_callback_tag` with `returned = true`. `second_static` gets the same assertion with `returned = false` and its own static root; the join `if c { first } else { second_static }` gets one per source. The imported contract is the interface the compiler derives from `apply`'s parameter type in `apply_lib.vir`; it carries no annotation. Inside `apply` the obligation `shared_callback_entry` is asserted at `f(x)`. The chain stops at the caller's frame: `apply` exports no loan effect, so the caller's own call of `apply` is not instrumented (missing_call_contract). The chain covers only conversions performed in a checked body: a pointer value returned by an unchecked callee reaches `apply` with no assertion (first missing compiler rule, below).

**Rules added.**

1. **Obligation-free coercions are recorded.** Under `--check-loans` the frontend records the target of every coercion of a non-generic free function that drops no implied bound (`rust_to_vir_expr.rs`). A call whose callee is an immutable local with a complete recorded source set takes the targets' own proved effects through `Model::effect_aliases`. Deciding program: `row2_pointer.rs`.
2. **Joins assume whole outcomes.** A call through a joined local asserts every target's entry and assumes the disjunction over the targets' (tag, monitor) pairs. The selector is not kept (requirement 9's correlation clause is unmet): reviewer-2's `v06_join_correlated.rs`, safe at run time, is rejected at `*r`.
3. **Only an immutable local callee is traced.** Retracts the c2 behavior that admitted an inline callee expression: lowering removed the callee and restored it uninstrumented after the arguments, so reviewer-2's `v18a`, `v18d` and `v18f` (undefined behavior under Miri with Tree Borrows) were accepted with an instrumented status on c2. On c3 their reading functions are missing_call_contract. Deciding program: `v18f_inline_write_cond.rs`.
4. **Trait methods and generic items are not recorded.** The recorded path names the trait declaration or omits the instantiation (reviewer-2 F2). At a pointer type with a callback interface such a coercion is rejected under `--check-loans`; elsewhere its calls stay uncovered. Deciding programs: `v08_trait_default.rs`, `v14_generic.rs` (rejected on c3).
5. **Callback interface derived from the pointer type.** For `for<'a> fn(&'a T) -> &'a T` with a frozen plain `T` of positive width, a call through a parameter or an untraced local asserts `shared_callback_entry` and continues with `shared_callback_result` selected by `shared_callback_choice`: the provider returns its argument, or it returns an immutable static of `T`'s width. Other pointer types have no interface and their calls stay uncovered. Deciding program: `apply_opaque_v2.rs`.
6. **Every conversion that escapes proves refinement (requirement 6).** A recorded coercion whose value leaves the traced local flow (passed, returned, stored or captured) to a type with a callback interface emits a closed assertion over fresh state, argument tag and names: the interface entry implies the target's entry, and the target's outcome is the interface outcome for an explicit witness (`returned` for an argument-returning provider, the provider's own static root otherwise). A target with no proved effect is a blocking error at the coercion. Deciding programs: `apply_opaque_unproved.rs` (rejected at `trusted`, 26:20) and the providers crate compiled without `--check-loans` (caller rejected at 10:31). Retracted for c3, do not cite: "every conversion that escapes proves refinement". On c3 the escape walk listed escaping forms (a read of the local, `Var`, `VarAt`) and treated a shared borrow of a traced local as a copy, so in reviewer-3's `p01_borrow_dangle.rs` (`let g: fn(&u32) -> &u32 = dangle; let rg = &g; apply(*rg, &x)`) the conversion of `dangle`, which has no proved effect, reached `apply` with no assertion: mode B rc 0, and Miri with Tree Borrows reports a dangling reference at `let r = f(x)` inside `apply`. Rule 11 replaces the walk. Post-freeze probes on c4 (`debug/refine-negative/`, not in a manifest): a provider that reads its argument before returning a static, and one that returns the reborrow `&*x`, have no proved loan effect and are rejected at the conversion (33:20, 34:20). No proved provider was found whose refinement assertion fails, so the failing direction of the assertion is not measured (reviewer-4 lists the same gap).
7. **Closures are rejected at interface types.** A closure coerced to `fn(&T) -> &T` under `--check-loans` has no recorded target and is rejected. Deciding program (added 2026-12-20, reviewer-5 finding 5; until then this rule cited none): reviewer-5's `v6_closure.rs`, `apply(|y| y, &x)`, on c4 gives mode A rc 0 with 2 verified and mode B rc 1 at 16:20 with "a closure coerced to a function pointer of type `fn(&T) -> &T` has no conversion proof for the pointer's callback interface" (`evidence/tbmon/runs/2026-12-20-reviewer-5/`, `runs/var/`).
8. **The control drops only the returned tag.** Retracts the c2 control, which removed the whole (tag, monitor) outcome and so also failed reads of the caller's own locals (reviewer-2 F4, `v12_discard.rs`). On c3 the flag keeps the monitor outcome and leaves the result's tag unconstrained; `v12` fails only at the two retags of returned references. That holds for `v12`, not in general: checks at frame exit that depend on the returned tag also fail under the flag (the argument protector at 21:1 in `apply`, the deallocation at 12:1 in reviewer-3's `w01n`; reviewer-3 finding 3).
9. **Outcome encoding (measured).** The interface outcome is assumed in skolemized form: fresh `returned` and `root`, `shared_callback_choice` assumed, the selected pair assigned. A disjunction inside one spec function, the first encoding, cost 99.7M rlimit units on a harness replica of `apply`'s query against 27.0M for the skolemized form; the two single outcomes cost 6.6M and 9.9M. The replica and every variant are in `evidence/tbmon/runs/2026-12-19-apply-demo/debug/harness/` (`*.c3.out` on c3). On the real query the first encoding needed 275M (Z3 alone, 112 s).
10. **Solver limit for interface calls.** `apply` alone costs 36.75M units in `apply_lib_v2.rs` against the default limit of 30M (rlimit 10); in `apply_opaque_v2.rs` the whole crate costs 27.0M. A body with k interface calls therefore gets 3k times the default limit unless it sets its own. The limit bounds effort and does not change what is proved. Run behind the 36.75M figure (added 2026-12-20, reviewer-5 finding 5; until then the figure appeared only in a source comment), measured on c4 in `evidence/tbmon/runs/2026-12-19-apply-demo/debug/rule10-c4/`: `apply_lib_v2.rs` in mode B costs 36,752,895 rlimit-run units and verifies. The same file with `#[verifier::rlimit(10)]` on `apply`, which sets the default limit and so disables the scaling, fails with the resource limit exceeded; with `rlimit(13)` it verifies. The scaling is not enough for two calls (reviewer-5 finding 4): `p1a_twice_alone.rs`, which calls `f` twice, fails mode B at 10:1 with the resource limit exceeded, and the same body with `rlimit(300)` (`p1b_twice_rlimit.rs`) verifies.
11. **Escapes are the complement of the traced positions (c4).** Every occurrence of a traced pointer local, in an expression or in a declaration's initializer place, is an escape unless it is the callee of a call through the immutable local or the initializer of a traced local (a copy `let h = g;`, a coerced item, or a join of traced values); every coercion outside those positions is an escape. A shared borrow is not a copy. Borrowing `&g`, `match g`, `let mut h = g`, a spec read, passing, returning and storing therefore all require the conversion to prove refinement, and a target with no proved effect is rejected. A closure that only calls a captured pointer makes a traced call through the immutable local, which takes the targets' proved effects or stays uncovered: in reviewer-4's `x08` the conversion of `trusted` is not checked, `uses` is unsupported_body, and no value reaches code that sees only the pointer type (reviewer-4 finding 2; the comment on `PointerUses::escaping` in the c4 source still lists "captured" and is inaccurate for this case). The same occurrence rule now enforces FP5 for locals carrying a dropped bound, which on c3 missed declaration initializers such as `let mut h = g;`. Deciding programs, all accepted on c3 and rejected at the conversion on c4: reviewer-3's `p01_borrow_dangle.rs` (23:31), `p02_borrow_deref_copy.rs` (21:31), `w04l_escape_borrow.rs` (25:31) and the cross-crate `caller_borrow.rs` (10:31). In `w04p_escape_positive.rs`, `u_borrow` now carries one refinement assertion for the proved `first` (0 on c3) and still verifies. Of reviewer-3's 50 single-crate programs only those three change; reviewer-2's 43 programs (modes B and C), the 29 rule-FP fixtures and the frozen inputs are unchanged (`debug/rv3-replay/summary-c3-c4.txt`, `debug/rv3-replay/p06/`, `debug/rv2-replay-c4/`, `candidates/c4/regress/fp29/`).

**Trust and scope.** The interface relies on a closed world: a value of an interface pointer type created in code that is not loan-checked (another crate built without `--check-loans`, an `external_body` function) is assumed to refine the interface. Retracted as a sound boundary, do not cite as meeting the requirements: reviewer-4 measured undefined behavior through it on c4 (first missing compiler rule, below), and the requirements' first milestone ("unknown targets, missing evidence fail closed") and requirements 5, 9 and 19 forbid it. The refinement of a static-returning provider assumes `static_world` for its own static at the call, the fact frames already use when they allocate statics at entry. The consumer (`apply`) is a frame body and exports no loan effect, so each caller of `apply` is missing_call_contract (requirement 18): the refinement assertions in the caller verify, and the caller's own frame is not instrumented.

**First missing compiler rule (measured on c4).** A value of an interface pointer type that enters a checked body from code with no checked conversion is accepted; it must fail closed. Smallest exposing case: reviewer-4's `x03_extbody_getter.rs`, one crate. An `external_body` getter `get() -> fn(&u32) -> &u32` returns `trusted`, an `external_body` function that returns a dangling reference through a raw-pointer round trip, and `uses` runs `let f = get(); apply(f, &x)`. On c4, mode B gives rc 0 with 2 verified, `apply` shared_frame_body_instrumented and `uses` missing_call_contract with no loan assertion (`debug/rv4-x03/summary.txt`). Miri with Tree Borrows reports a dangling reference at `let r = f(x)` in `apply` (`evidence/tbmon/runs/2026-12-20-reviewer-4/miri/m_x03.out`). The cross-crate forms are accepted the same way: a provider crate exported with `--check-loans` whose getter is `external_body` (`callerx_neg`), and a provider crate exported without `--check-loans` whose getter is an ordinary function (`callerz_neg`), both with 0 loan assertions in the caller (`evidence/tbmon/runs/2026-12-20-reviewer-4/runs/xc/`). Cause (inferred from the source): coercions are recorded only under `--check-loans` and only in bodies the checker reads, so the conversion inside the getter is never checked, and a call result carries no obligation. The rule needed (inferred, not implemented): in a checked body, a call result or static read whose type contains a pointer type with a callback interface is admitted only from a callee whose own conversions were checked, that is, a verified body under `--check-loans` or an imported function whose export records that check; an `external_body` or `assume_specification` callee and a crate exported without `--check-loans` are rejected. In the goal's order this is part of "prove conversions"; it precedes requirement 23 because it is a soundness gap in the delivered chain.

**Open requirements, in the goal's order.**

1. Requirement 23, the first unmet requirement in the goal's order. Monitor effects of callable values travel through private tables (`effect_aliases`, `interface_calls`), not through `call_requires` and `call_ensures`; the requirement allows private metadata but not a private exposure. Smallest exposing case: `row2_pointer.rs`. On c3, `read`'s SST asserts `shared_return_entry` and assumes `shared_return_exit` at `f(&x)` from the alias table, while the value-level `call_ensures` of the same call carries no monitor relation.
2. The identity effect at residual-bearing calls is still applied without a proof of the target's whole effect ("Effect justification", above). Unchanged this shift.
3. Join correlation (rule 2). Smallest exposing case: `v06_join_correlated.rs`.
4. Residuals across crates: a residual-bearing cross-crate coercion still fails closed at the coercion, because `mapped_conditions` requires a local `DefId`. Unchanged this shift.
5. Requirement 18 for consumers: export an effect for frame bodies such as `apply`, with internal names existentially bound.
6. A completeness gap of the static outcome (reviewer-3 finding 2): mode B rejects a safe write through `&mut` after `&*m` was lent to a static-returning provider, even when the result is dead (`w02f_direct_static_write.rs` by a direct call, `w02c_write_live_unused.rs` through the interface; mode A accepts both, Miri finds no undefined behavior). Inferred cause: `static_world` does not exclude the static root being an ancestor of the caller's `&mut` loan, and `shared_static_result` lets the argument alias the static. The loss is precision, not soundness.
7. A call through the interface whose result is discarded is not lowered (appended 2026-12-20, reviewer-5 finding 3). The goal's work item 2 asks for such calls to be exercised and for a blocking diagnostic where the evidence runs out. Smallest exposing case: reviewer-5's `p2_discard_alone.rs`, whose consumer runs `let _ = f(x); *x`. On c4, mode B gives rc 0 with 3 verified, `apply_discard` unsupported_body and 0 loan assertions. The program is safe, so the loss is coverage, not soundness; the call has no residual obligation, so requirement 19's blocking error at the call does not apply. The missing compiler rule: lower a discarded call result like a bound one, or issue a blocking diagnostic at the call (`evidence/tbmon/runs/2026-12-20-reviewer-5/runs/pf/`).

Smallest cases for open requirements 2, 4 and 5 (appended 2026-12-20, from the check of the handoff against the goal's section 5, `evidence/tbmon/runs/2026-12-19-apply-demo/HANDOFF-SECTION5.md`). Requirement 2: the missing proof is that the target's whole proved effect equals the identity transition at the retained argument. The smallest program that takes the unproved step is `source/rust_verify_test/tests/loans/fixtures/dropped_bounds/local_pointer_call.rs`, one residual-bearing call that verifies under both checkers on c4 (`candidates/c4/regress/fp29/`) [retracted the same day, see the correction after this note]. No program in which the identity effect misstates the target has been constructed. Requirement 4: the missing compiler rule maps an imported target's implied bounds from the exported `implied_outlives`. The smallest case is `evidence/tbmon/runs/2026-12-19-separate-caller/clean/caller_stale.rs`: on c4 it is rejected at the coercion (14:70) in both modes, where it should be rejected at the read on line 22, and `caller_sound.rs` verifies in both (`debug/open-reqs-c4/verdicts.txt`). Requirement 5: the missing rule exports an effect for a frame-body consumer. The smallest case is `inputs-v2/apply_opaque_v2.rs`, whose `uses` is missing_call_contract on c4 although its four refinement assertions verify (`candidates/c4/verdicts.txt`).

Correction to the note above (reviewer-5 finding 2, 2026-12-20). Retracted, do not cite: "the smallest program that takes the unproved step is `local_pointer_call.rs`". On c4 its `local` is no_local_owner_selected and its SST has no monitor operation, so no physical effect is applied at the call, and its verdict cannot depend on the identity effect. The fp29 verdict lines cited for it carry no coverage status. The smallest case that takes the step is `source/rust_verify_test/tests/loans/fixtures/dropped_bounds/exec_lender_live.rs`. There `reader` is local_frame_instrumented while its target `lifetime_translator` is returned_reference_needs_lowering, so the target has no proved effect. At the pointer call the SST still uses `shared_return_entry`, `shared_return_tag` and `shared_return_exit`, then asserts "read must be permitted" at `*r`. Mode B gives rc 0 with 2 verified; its negative neighbor `exec_lender_written.rs` fails at line 18 with "read must be permitted" (measured on c4, `evidence/tbmon/runs/2026-12-19-apply-demo/debug/openreq2-c4/verdicts.txt`).

**Register notes (appended 2026-12-20; the statuses in the register above are left as written).** R2: the joint (monitor, tag) outcome is now native at single-target, joined and interface calls (rules 1, 2, 5; reviewer-2 claims 1 and 2 confirmed on c2). R6: the conversion check is native for interface types (rule 6), with the static-world premise trusted; on c3 it missed escapes through a borrow or a declaration (retracted under rule 6), and since c4 every occurrence outside a traced position is an escape (rule 11). R9: pointer values may now escape to interface-typed parameters through a proved conversion; correlation at joins is still unmet. R10: `apply(f, x)` is verified once from the interface, in one crate and across crates, relative to the closed world that the first missing compiler rule would enforce; called twice, skipped and stored are not exercised by the frozen inputs. R18: the interface's internal names are allocated by the caller, and a frame-body consumer exports no effect, so R18 stays violated. R23: unmet (open requirement 1). R24: idle cost measured as zero solver work on c3 and on c4 (tables below). R5, R9, R19 and the first milestone's fail-closed clause: violated by the unenforced closed world (first missing compiler rule).

**Corrections.** The frozen `apply_opaque.rs`, `apply_lib.rs` and `caller.rs` fail at the value level in plain Verus (3 verified, 2 errors: the call needs `f.requires((x,))`, and the sum of two results can overflow). They stay recorded with their results. `preregistration-addendum.json`, frozen at 23:45:36 before any candidate ran on the corrected inputs, adds `inputs-v2/` with only those changes. The shift-start binary was not archived before the first rebuild. It has since been rebuilt from the index (`git checkout-index`): its `rust_verify` hash equals the recorded `0a78975d…`, while its `vstd.vir` differs (`b6b3fabb…` against `44c8c9ec…`). The rebuild is the baseline of the runner and idle-cost comparisons (`baseline-rebuild/`).

**Regression denominator on c3 (measured).**

| Stage | Result | Evidence |
|---|---|---|
| Frozen inputs, modes A, B, C | every expectation of both manifests met, including the cross-crate chain | `candidates/c3/verdicts.txt` |
| Rule-FP fixtures | 58 of 58 verdict lines unchanged | `candidates/c3/regress/fp29/` |
| Reviewer-2 fixtures (43 programs) | F1 programs now uncovered; trait and generic interface coercions rejected; every other verdict as reviewer-2 expected | `debug/rv2-replay/summary-B-C.txt` (on the build that became c3) |
| Suites (debug build of the c3 source) | fn_pointers 5/5, traits_dyn 56/56, safe_api 35/35, closures 12/12 | `candidates/c3/regress/suites/` |
| Idle cost, 83 gallery programs without function pointers | 80 of 80 SMT rlimit counts identical to the baseline (3 fail before SMT in both); 83 of 83 coverage, results and exit codes identical; wall time ratio 0.994 under shared load | `candidates/c3/regress/idle/idle-summary.txt` |
| Runners (72) | 72 of 72 lines identical to the 2026-12-19 parity log (50 exit 0 and 2 exit 1 on both binaries, the rest skipped on both) | `candidates/c3/regress/runners.tsv` |
| check_compiler stages | 122 phases: 111 exit 0; the 9 stages that fail on both 2026-12-18 compilers fail with identical output (gallery, gallery-independent, incoming-shared-frame, stored-return, slice-boundary, providers, lean-frame-permissions, lean-stored-ancestor, lean-physical-import); synthetic-positive not run (-1), so generated-diagnostics exits 1 | `candidates/c3/regress/check-compiler/summary.json` |
| Generated corpus (93 crates) | not run on c3: about 46 hours at 2 jobs on the 2026-12-18 snapshots; blocker is time. The 83 crate sources of the 2026-12-18 run contain no function-pointer type and no closure bound (0 files match `fn(`, `Fn`, `FnMut`, `FnOnce`, `impl Fn` or `&dyn`), so the shift's paths are idle on them: inferred from the source, measured only on the gallery idle set (row above) | `candidates/c3/regress/check_compiler_no_synthetic.py` |

**Gallery and its blockers on c3 (measured).** The `gallery` stage (83 author programs, checker B) gives 46 verified, 32 frontend rejections and 5 other verification failures, with the same first diagnostics as both 2026-12-18 compilers: 27 rustc ownership errors (E0506 12, E0499 6, E0503 5, E0502 3, E0597 1), 5 rejections of the moving-slice hint (3 at the span observation in `clear`, `use_clear` and `clear_anc`; 2 E0308 in `walk_none` and `walk_read`, whose base `span(v)` rustc rejects), 3 solver limits, 1 failed assertion and 1 overflow. `gallery-independent` gives 83 of 83 verdicts identical to both 2026-12-18 compilers, 48 matching the reference; its exit status 1 is the 2026-12-18 one. The blockers keep separate verdicts, all unchanged by the shift:

| Blocker | c3 verdict | Cause |
|---|---|---|
| `count_to` | incomplete_coverage: `count` and `count_to` missing_call_contract, 3 verified | recursion needs an inductive physical contract |
| `nested_bump` | solver_limit: the `while` loop exceeds the rlimit, 6 verified, 1 error | resource bound; verified on the archived compiler with a higher limit |
| moving slice spans | 5 frontend rejections (3 span observations, 2 E0308) | lowering a moving slice cursor is open ("Mutable slice index", above) |
| `m_other_field` | both outcomes kept, below | information limit of the signature contract |

`m_other_field` writes `p.b` while `r = left(expand_mut(&mut p))` is live and then writes `*r`; Miri accepts it. With the weak signature contract, the generated contract of `left` that places the result anywhere inside the pair, Verus rejects it at the `write_ok` before `*r = 5` (`mutants_gen.rs:462`), `left` verifies, and `m_field_stale` is rejected. With the field guarantee added as one clause (`final(g_ret).lo@ == g_p.lo@`, the probe of `gallery/run.sh`), `left` still verifies, `m_other_field` verifies and `m_field_stale` is still rejected. In checker B, where `left` proves its own field effect (mutable_field_return_instrumented), `m_other_field` is local_frame_instrumented with 4 verified and 0 errors; mode A rejects it with E0506, as rustc does. All on c3: `candidates/c3/regress/m_other_field/summary.txt`, regenerated by `run.sh` there.

Gallery denominator by stage on c3, identical case for case (result, coverage status, verified count) to both 2026-12-18 compilers (`candidates/c3/regress/check-compiler/gallery/results.json`):

| Stage | Programs in | Outcome classes |
|---|---|---|
| Ingestion (rustc frontend under `--check-loans`) | 83 | 51 pass; 32 rejected: 27 ownership errors, 5 moving-slice hint |
| VIR and SST | 51 | 51 emit SST |
| Physical coverage | 51 | 35 instrumented; 16 uncovered: missing_call_contract 6, parameter_needs_lowering 4, unsupported_body 3, returned_reference_needs_lowering 2, no_local_owner_selected 1 |
| Verdict | 51 | 32 verified with physical checks; 14 verified at the value level only (uncovered, no loan credit); 5 failed: 3 instrumented at the solver limit (`pick`, `nested_bump`, `use_counter`), 2 unsupported_body at the value level (`incr_all`'s assertion, `bump`'s overflow) |

**Regression denominator on c4, the final candidate (measured).** Every stage above was rerun on c4.

| Stage | Result on c4 | Evidence |
|---|---|---|
| Frozen inputs, modes A, B, C | identical to c3 line for line; every expectation of both manifests met | `candidates/c4/verdicts.txt` |
| Rule-FP fixtures | 58 of 58 verdict lines identical to c3 and to the recorded `verdicts.txt` | `candidates/c4/regress/fp29/` |
| Reviewer-2 fixtures (43 programs, modes B and C) | 86 of 86 results identical to the build that became c3 | `debug/rv2-replay-c4/` |
| Reviewer-3 fixtures (50 single-crate programs, one cross-crate caller) | 47 unchanged; `p01_borrow_dangle`, `p02_borrow_deref_copy`, `w04l_escape_borrow` and the cross-crate `caller_borrow` rejected at the conversion (all four accepted on c3) | `debug/rv3-replay/` |
| Suites (debug build of the c4 source) | fn_pointers 5/5, traits_dyn 56/56, safe_api 35/35, closures 12/12 | `candidates/c4/regress/suites/` |
| Idle cost, 83 gallery programs without function pointers | 80 of 80 SMT rlimit-run counts identical to the baseline (sum 462,145,234; 3 fail before SMT in both); 83 of 83 coverage, results and exit codes identical; wall time not compared, the baseline ran under different load | `candidates/c4/regress/idle/idle-summary.txt` |
| `m_other_field`, both outcomes | identical to c3 | `candidates/c4/regress/m_other_field/summary.txt` |
| Gallery stages | `gallery` and `gallery-independent` 83 of 83 cases identical to c3 | `candidates/c4/regress/check-compiler/` |
| Runners (72) | 72 of 72 lines identical to c3 and to the 2026-12-19 parity log | `candidates/c4/regress/runners.tsv` |
| check_compiler stages | 122 phases with exit codes identical to c3: 111 exit 0, the same 9 failures, synthetic-positive not run (-1) and generated-diagnostics 1; 239 of 242 stage outputs identical to c3, and the other 3 differ only in a temporary directory name (six-providers-reference), the lock orders observed by the contended-lock run (thread-transfer: 10 and 6 against 8 and 8, verified in both) and build times | `candidates/c4/regress/check-compiler/summary.json` |
| Generated corpus (93 crates) | not run, as for c3 (time); the change is in `fn_pointer.rs`, whose walk returns at once on a body with no recorded coercion and no function-pointer parameter (requirement 24), and the 83 crate sources contain none: inferred | none |

Generated corpus, appended 2026-12-20. The run on the c4 snapshot started at 10:16 that day, after the shift (`candidates/c4/regress/generated-corpus/`: `run.sh`, `inputs.txt` with the binary and reference hashes, `compare.py`). Until `inputs.txt` records its exit, the row above stands. The 2026-12-18 builds, the lineage of the shift start, completed the corpus with 0 of 32316 functions differing between them; on both, 9813 functions verify and 19028 fail at the solver resource limit (FP section above, "Final count"). That result is not evidence for c4.

Generated corpus dropped, appended 2026-12-20. The c4 run was stopped at about 12:35 by the user's decision, after 8 of 93 crates: 1751 functions, 0 differing from either 2026-12-18 build (`candidates/c4/regress/generated-corpus/compare-partial-stopped.txt`). The corpus is removed from the regression set for two reasons. On the 2026-12-18 builds, 19028 of its 32316 functions stop at the solver resource limit, so it does not measure the false-alarm rate. It contains no function-pointer type, so it does not exercise the shift's paths. The composed scenarios below replace it. The stopped run's files stay in the archive as its record.

**Composed scenarios (appended 2026-12-20).** The loans test target has a module `composed.rs` with 8 fixtures in `tests/loans/fixtures/composed/`. Each fixture pairs safe and undefined-behavior functions that differ in one statement and exercise one Tree Borrows interaction: a parent access to a reborrowed child, a mutable method receiver whose argument reads the same place, a protected argument read through an aliasing shared argument, per-byte field permissions under a parent write, a loop that reads the owner of a Reserved loan, a branch-correlated write, and a function-pointer result read after a field write or in a loop. Miri with Tree Borrows decides each of the 23 functions, over 33 runs that cover each argument value tried, on a plain-Rust mirror that creates rustc-rejected references from raw pointers with the same parent (`fixtures/composed/miri/composed_miri.rs`; outputs in `evidence/tbmon/runs/2026-12-20-branch-tests/composed/miri/miri-2.txt`). On the c4 sources, mode B agrees with Miri, with a loan proof, on 16 functions. Two safe functions are rejected, and 5 functions have no loan proof. No function with undefined behavior verifies with a loan proof. The tests pin these outcomes; five ignored tests (`known_gaps::gap_composed_*`) state the intended ones. Each was measured to fail for its stated reason (`evidence/tbmon/runs/2026-12-20-branch-tests/composed/assert-ignored-1.log`).

- Composed finding 1. A reference returned through a function pointer and read in a later loop is rejected in modes L and B. Smallest case: `pointer_loop.rs`, `ok_reads_then_owner_write`, rejected at the read `*r` in the loop (37:13) and at the loop invariant (32:5). rustc accepts it, and Miri reports no UB. The same loop after the direct call `first(&a)` verifies in modes L and B, and so does the loop after the local borrow `&a` (`evidence/tbmon/runs/2026-12-20-branch-tests/composed/variants/direct_loop.rs` and `local_loop.rs`). Cause (inferred, not measured): the loop invariant the compiler infers does not retain the tag and permission that the pointer call's effect installs. The deliverable at `*r` holds straight-line; it does not yet extend across a loop.
- Composed finding 2. An unwritten mutable loan kept across a loop that reads its owner is rejected at the write after the loop. Smallest case: `loop_reserved.rs`, `ok_reads_then_write` (36:5); Miri reports no UB for n = 0 to 3. The loop without the owner reads and the owner reads without the loop verify (`evidence/tbmon/runs/2026-12-20-branch-tests/composed/variants/loop_shared.rs`). Cause (inferred): the inferred invariant does not keep the loan Reserved under foreign reads. In the unsafe loops the checker also reports an owner access that Tree Borrows permits (`loop_reserved.rs:52:13`, `pointer_loop.rs:57:9`). The verdict is right; the extra site is pinned.
- Composed finding 3. A function that returns its mutable argument and reads a second, shared argument (`keep`, `keep_write` in `protector_end.rs`) reports `returned_reference_needs_lowering`, and its callers report `missing_call_contract`. Mode B therefore succeeds on `ub_write_during_call`, which has undefined behavior at the write in `keep_write` (Miri).
- Composed finding 4. A reference selected by an `if` expression (`let r = if c { &a } else { &b }`) is `unsupported_body`. With `r` assigned in each branch, mode B decides both functions of `branch_correlated.rs` as Miri does and keeps the correlation between the two tests of `c`.
- Composed finding 5. A whole-record store through a mutable reference (`*mp = Pair { a: 3, b: 3 }` in `field_parent.rs`) is `unsupported_body`, so `ub_record_write` has no loan proof. The field stores of the same fixture are decided as Miri decides them.

**Reviewer dispositions.** Reviewer-2 (fresh agent, candidate c2, report `evidence/tbmon/runs/2026-12-19-reviewer-2/report.md`), verbatim:

> Claim 1: confirmed: For apply_single.rs and row2_pointer.rs the c2 SST asserts `first`'s entry condition at the call through `f`, assumes only the `shared_return_tag`/`shared_return_exit` outcome that `first`'s own body proves for every admitted state (the terms a direct call uses; no effect is synthesized), and checks `access_ok(state, tag of r, false)` at `*r` (15:5); the credit covers these programs only, because the same lowering accepts UB when the callee is an inline expression (F1).
>
> Claim 2: confirmed: For apply_join.rs, row3_join_same.rs, and row4_join_static.rs the call asserts every target's entry condition and assumes only a disjunction that pairs each target's proved tag with the same target's exit state; a stale read through the branch that returns its argument is rejected (v05, v16, v20), an unproved third target leaves the caller uncovered (v07), and the credit covers joins bound to a local only (inline joins fall under F1; the selector correlation is dropped, F3).
>
> Claim 3: confirmed: `--loan-pointer-control` removes only the assumed call outcome (for joins the SSTs with and without the flag differ in that one assume), mode A verifies with and without the flag, and with the flag in mode B the only failures are loan checks while a false value postcondition is still reported (v17); the failing checks are the retag at the call and the deallocation at exit, not the read the preregistration named for apply_join (F4).

Dispositions of its findings: F1 fixed by rule 3; F2 fixed by rule 4; F3 open (open requirement 3); F4 fixed by rule 8, and the first failing check remains the retag at the call, recorded as a deviation from the preregistered "at the read" for `apply_join.rs`; F5 recorded (requirement 23 is open requirement 1).

Reviewer-3 (fresh agent, candidate c3, report `evidence/tbmon/runs/2026-12-20-reviewer-3/report.md`), verbatim:

> Claim 4: confirmed: replayed on c3 for `apply_opaque_v2.rs`. B returns rc 0 with 5 verified, and `apply` is shared_frame_body_instrumented. The SST of `apply` uses only the interface: shared_callback_entry is asserted at 22:13, shared_callback_choice is assumed for an uninitialized root and returned flag, the tag and state come from shared_callback_tag and shared_callback_exit, and borrow_ok and access_ok (23:5) are asserted over a havocked incoming monitor state. No provider name appears. This SST does not change when the providers are renamed or re-originated (w09a, w09b: identical modulo spans). The four refinement assertions in `uses` (28:20, 29:20, 30:38, 30:53) verify. C fails only with loan errors (22:13, 21:1), and `apply_opaque_unproved` is rejected at its conversion (26:20). The rejection does not generalize: the same kind of unproved conversion reaches the same instrumented `apply` through a borrow of a pointer local with rc 0, and Miri reports UB in `apply` (Finding 1).
>
> Claim 5: confirmed: providers were exported with `--check-loans` and rustc lifetimes on. `apply_lib` B returns rc 0 with apply instrumented in a directory holding only `apply_lib_v2.rs`, and C returns rc 1 with loan errors only (11:13, 10:1). `caller_v2` B returns rc 0 in a directory holding only `caller_v2.rs`, two `.vir` files and two `.rlib` files, and its SST has the four refinement assertions (10:31, 11:31, 12:38, 12:64). The caller is rejected at 10:31 when the providers are exported without `--check-loans`, with `--check-loans --no-verify` (w07a), or with `--check-loans --no-lifetime` (w07b), and also for an imported external_body provider (w07c). The cross-crate form of Finding 1 (P06) is accepted.
>
> Claim 6: confirmed: v18a, v18d and v18f return B rc 0 with the reading function missing_call_contract, and v15d and v18g are still rejected (21:34, 21:13). Trait-method and generic coercions to `fn(&T) -> &T` are rejected at the coercion in v08 (22:31) and v14 (13:31, 20:31), and in five new shapes: a trait method, a generic function, a generic impl method, an inherent-path trait method and a const-generic function (w05a/b/d/e/f). A trait method coerced to another pointer type leaves its call uncovered (w05c: read=unsupported_body).
>
> Claim 7: confirmed: v12 B returns rc 0. C returns rc 1 with errors only at the retags of returned references (19:5, 21:5) and none at the read of local x. The B-to-C SST diff of `apply` is one line, the shared_callback_tag binding. On w01n under C, the write to a local keeps its state. Under C, checks at frame exit can also fail (Finding 3).

Dispositions of its findings: finding 1 (high, Miri shows undefined behavior) fixed by rule 11 on c4, with the four deciding programs rejected and the claims of rule 6 retracted for c3; finding 2 (low, completeness) recorded as open requirement 6; finding 3 (information) recorded under rule 8.

Reviewer-4 (fresh agent, candidate c4, report `evidence/tbmon/runs/2026-12-20-reviewer-4/report.md`), verbatim:

> Claim 1: confirmed: on c4, mode B returns rc 0 with 5 verified and `apply` shared_frame_body_instrumented; `apply`'s SST takes the post-call state and the tag of `r` from shared_callback_exit and shared_callback_tag at 22:13, asserts "read must be permitted" at 23:5 under the incoming watch of shared_frame_entry, and names no provider; `uses` has four proved refinement assertions; mode C fails only the loan checks at 22:13 and 21:1; and `assert(false)` after the callback and after a conversion still fails (x07), so the added loan assumptions are not vacuous.
>
> Claim 2: confirmed: in clean directories that hold only the source, `.vir` and `.rlib` files, apply_lib returns rc 0 in mode B and fails only loan checks in mode C (11:13, 10:1), caller_v2 returns rc 0 in mode B with the four refinement assertions, and the same caller is rejected at caller_v2.rs:10:31 when the providers are exported without `--check-loans`, though this boundary covers only conversions that the caller itself performs (Finding 1).
>
> Claim 3: confirmed: within its stated scope of recorded conversions, my new shapes x01 (deferred `let h; h = g;`), x02 (`loop { break g }`), x05 (a join copied into another local) and x09 (a spec read as the only use) are all rejected at the conversion of `trusted`, as are p01, p02, w04l and P06, and `fn_pointer.rs` computes escapes as the complement of the two traced positions over every local occurrence; however, conversions inside external_body bodies and in crates built without `--check-loans` are never recorded (Finding 1).
>
> Claim 4: confirmed: I reran fp29 on both snapshots (the 58 verdict lines are identical, and identical to the recorded c4 file), reviewer-2's 43 programs in modes B and C (0 of 86 differ; both recorded replays match mine) and reviewer-3's 50 single-crate fixtures in mode B (exactly p01, p02 and w04l differ); P06 is rejected on c4 at caller_borrow.rs:10:31, and the recorded c3 and c4 verdicts of the frozen inputs are identical.

Dispositions of its findings: finding 1 (high, Miri shows undefined behavior) is recorded as the first missing compiler rule, with the closed world retracted as a sound boundary; it is not fixed on c4. Finding 2 (low) is recorded under rule 11, whose list of escapes no longer names capture. Finding 3 (information): `debug/rv2-replay/` ran the worktree build that became c3, not the `candidates/c3/bin` snapshot; reviewer-4 reran reviewer-2's programs on both snapshots, with 0 of 86 results differing.

Reviewer-5 (fresh agent, candidate c4, review of the eight-hour exit and of `evidence/tbmon/runs/2026-12-19-apply-demo/HANDOFF-SECTION5.md`, report `evidence/tbmon/runs/2026-12-20-reviewer-5/report.md`), verbatim:

> Claim 1: confirmed: The paragraph "First missing compiler rule (measured on c4)" in IMPLEMENTATION-DESIGN.md states the rule (a value of an interface pointer type that enters a checked body from code with no checked conversion is accepted and must fail closed), its inferred cause, the rule needed, and the smallest case, reviewer-4's `x03_extbody_getter.rs`. I copied that fixture (byte-identical to `AD/debug/rv4-x03/x03_extbody_getter.rs`) and ran it with the c4 snapshot: mode A rc 0 with 2 verified; mode B rc 0 with 2 verified and 0 errors, `apply` shared_frame_body_instrumented, `uses` missing_call_contract, and no loan assertion in the SST of `uses`, exactly as `AD/debug/rv4-x03/summary.txt` records. The recorded cross-crate form `callerz_neg` (provider crate exported without `--check-loans`) also gives mode B rc 0 with 0 loan assertions in the caller. I did not rerun Miri; reviewer-4's `miri/m_x03.out` reports a dangling reference at `src/main.rs:12:13` (`let r = f(x)` in `apply`), and its mirror matches `mirrors.sha256`. A post-freeze probe of mine that calls the pointer from the `external_body` getter directly in `uses` (P6) is uncovered (missing_call_contract, no loan assertion) rather than accepted with an instrumented status, so `x03` remains the smallest case for the rule as stated.
>
> Claim 2: unverified: I re-measured what HANDOFF-SECTION5.md cites: the c4 and worktree hashes, the two manifest hashes and every file hash in them, the file times (preregistration 19:40:26 before c1's hashes at 23:22:40; addendum 23:45:36 before the first run on `inputs-v2/`), the c4 verdict lines of the demonstration, the chain, the unchecked-provider negative, the control and `&7`, the 7 loan assertions of `apply` and the 4 refinement assertions of each `uses`, `check_compiler` (122 phases, exit codes identical to c3), the gallery (83 of 83), the runners (72 of 72), fp29 (58 of 58), idle (80 of 80) and `m_other_field` (both outcomes); each matched. The status of item 5's last row, "held after this check", is not supported for open requirement 2, because the case it adds, `local_pointer_call.rs`, does not take the identity-effect step on c4 (Finding 2). Five other statuses are stronger than their evidence: item 3 "every result pinned" (the suites ran on an unhashed debug build, Finding 6), item 4 idle cost (solver work only, wall time not compared on c4 by the record's own table, Finding 7), item 4 full denominator (its generated-corpus figures come from the 2026-12-18 builds, Finding 8), item 5 "every changed rule ... deciding example and the evidence" (rule 7 has neither and rule 10 cites no run, Finding 5), and item 5's command (the cited replay rebuilt nothing, Finding 9). I found no section 5 clause that the file omits; the goal's request to exercise calls whose result is discarded (section 1, work item 2) is not addressed and exposes an uncovered acceptance (Finding 3).
>
> Claim 3: confirmed: Using the c4 snapshot and the exact commands of `run_candidate_v2.sh`, the positive case `apply_opaque_v2.rs` gives A rc 0 (5 verified) and B rc 0 (5 verified, `apply` shared_frame_body_instrumented, `first` shared_scalar_return_instrumented, `second_static` shared_static_return_instrumented, `uses` missing_call_contract). The SST of `apply` has the 7 recorded loan assertions in order, takes the monitor and the tag of `r` from shared_callback_exit and shared_callback_tag after assuming shared_callback_choice for fresh `returned` and `root`, starts from a havocked incoming frame, and names no provider (0 occurrences of `first`, `second_static`, `SEVEN`). The control C fails `apply` only at the loan checks 22:13 and 21:1 (4 verified, 1 error, no value error), and the B-to-C SST difference of `apply` is the removal of the shared_callback_tag binding in both body copies. The rejection `apply_opaque_unproved.rs` fails B at 26:20. In the three-crate chain, each crate in its own directory and the caller in a directory holding only its source, two `.vir` files and two `.rlib` files, the providers export gives rc 0 (3 verified), `apply_lib` gives B rc 0 and C rc 1 (11:13, 10:1), `caller_v2` gives A and B rc 0 with 4 refinement assertions while the imported functions have no body in the caller's SST, and the caller fails B at `caller_v2.rs:10:31` when the providers are exported without `--check-loans`. Every line equals `AD/candidates/c4/verdicts.txt`. My variations, with expectations frozen before they ran, also behave as the design predicts: renaming both providers across crates (V1) leaves the caller's SST token-identical after renaming; swapping the two providers' return origins under the same type and consumer (V2) changes only the form of the four refinement assertions; a stale read through the interface (V4, V4b) or under one pointer type with two origins (V3) is rejected at the read; and `u8` and `u64` pointees (V5, V5b) behave as `u32`.
>
> Claim 4: unverified: Five of the six listed open requirements name their missing proof or rule and a case that behaves on c4 as recorded. Requirement 1: in `row2_pointer.rs` the SST of `read` asserts shared_return_entry at 16:13 and takes shared_return_tag and shared_return_exit from the alias table, while the value-level call is `exec_nonstatic_call` with no monitor relation (the record cites c3; I measured c4). Requirement 3: `v06_join_correlated.rs` gives A rc 1 (E0506 at 20:13) and B rc 1 only at 21:5. Requirement 4: `caller_stale.rs` is rejected at 14:70 in A and B, and `caller_sound.rs` verifies in both. Requirement 5: in `apply_opaque_v2.rs`, `uses` is missing_call_contract and its four refinement assertions verify. Requirement 6: `w02f_direct_static_write.rs` and `w02c_write_live_unused.rs` give A rc 0 and B rc 1 at the write (16:5). For requirement 2, the dated note names `local_pointer_call.rs` as "the smallest program that takes the unproved step", but on c4 it does not take that step: mode B gives rc 0 with `local` no_local_owner_selected and no `vstd::t%loans` operation in its SST, so no physical effect is applied at the call (Finding 2). `exec_lender_live.rs`, from the same fp29 set, does take the step. I scored only the six listed items, as the claim states; the register's other open items (for example R10, whose subcases I exercised in Findings 3 and 4) have no named smallest case.

Dispositions of its findings: finding 1 (high) is the recorded first missing compiler rule, reproduced on c4; it is not fixed. Finding 2 (medium) retracts the case named for open requirement 2 and replaces it with `exec_lender_live.rs`, measured on c4 (correction after the note under "Open requirements"). Finding 3 (medium) is recorded as open requirement 7. Finding 4 (low) is recorded under rule 10. Finding 5 (low): rule 7 now cites `v6_closure.rs` and rule 10 cites `debug/rule10-c4/`. Findings 6 to 10 (low and information) lower the corresponding statuses in `HANDOFF-SECTION5.md` to "held, scoped" (its revision note lists each). Findings 11 to 16 (information) stand as reported; finding 11 restates the gap recorded under rule 6. Claims 2 and 4 are unverified, so the exit claim is not confirmed until a fresh reviewer confirms them on the revised record.

## What holds and what does not

In the completed 55-phase run on December 17, 50 phases passed. Five reported outstanding work in the gallery comparisons, public return providers, enclosing cuckoo table, Lean import of a whole physical body and the generated safe corpus. Of 32,316 generated safe functions, 32,182 passed ordinary verification. For 6,061 the runner also confirmed the expected physical coverage. A function can pass ordinary verification while its JSON identifies an unsupported loan operation. The four-provider nested-call result above uses a newer compiler snapshot. Reproduce the full run (`evidence/tbmon/corpus/check_compiler.py`) · Generated-corpus verdict criteria (`evidence/tbmon/false_alarms/check_native.py`)

With `--check-loans --output-json`, each analyzed body's `func-details` entry records its physical instrumentation coverage independently of Verus's proof result. After including two-phase operands in the owner scan, the 83-input gallery run reported three instrumented local frames, four instrumented mutable scalar callees, 27 functions whose parameters need lowering, 41 unsupported bodies, two missing call contracts and one function with no selected local owner. Five inputs had no entry for the selected function. Previously the scan selected no owner on 32 inputs. Recognizing the owner exposes the next missing operation on those paths. These categories describe what reached the pass. A compiled function can have a coverage record even when rustc subsequently rejects the crate. A function that needs a caller's monitor must establish its contract for an arbitrary admitted input state. Resetting to the isolated frame's initial state would discard caller loans and protectors. Compiler reports (`evidence/tbmon/corpus/gallery_candidate.py`) · [Signature and modularity rules](#modularity-signature-contracts-and-safe-callers)

| Claim | Status |
|---|---|
| Watching one loan, one protector and one location loses nothing | proved in Lean, model without cells |
| The Lean tree model is Tree Borrows | tested against Miri on 2,888 programs; its protector-release rule differs from Miri's and is tested equal, not proved |
| The Verus library is the Lean monitor | transcribed by hand; tested by verdicts |
| Cell rules and bounds | The hand-written fixtures exercise 20 programs with a one-byte allocation. Lean independently checks the native bounds predicate for arbitrary endpoints. The compiler's physical coverage for interior-mutability operations remains open. |
| The rules above emit the right event for each VIR node | On the December 17 concrete-method build, 12 of 83 gallery inputs match the timeline, including the implicit return and store retags. Eleven verify at the default solver limit. The focused `nested_bump` test also verifies with `--rlimit 40`, using both owners' allocation sites. Fifteen more timelines match in part and 56 await lowering or comparison. The parameter cases still require an independent resolution check. Separate ordinary-source fixtures cover shared and mutable scalar borrows, a conditional store, RHS-before-store ordering, nested return cleanup and a variable index into a fixed array, rustc field offsets for nested records, and calls using exported scalar effects. Three shared-slice and five mutable-slice callees check runtime element counts and access widths. Whole-record copies of frozen padding-free `Copy` data are covered in separate checked fixtures. Whole copies with padding or embedded loans, arbitrary subslice construction, and general call summaries remain open. |
| Deriving contracts and invariants | The source generator produced annotations for 83 functions. Thirteen include loops and four needed cursor hints. The native pass has separate tests for its supported call contracts. These experiments leave the general signature rule and safe-client theorem open. |
| Every safe program passes the monitor | a model accepts 32,316 generated functions that rustc accepts. In the first native campaign, all 93 crates verified with checked loop measures. The physical pass reported 32,205 unsupported bodies. The other 111 contain only scalar operations with optional branches or loops. A second campaign, with reference-slot assignments instrumented, reached 2,325 local monitor bodies. The rest comprised 6,088 missing call contracts, 23,792 unsupported bodies and the same 111 scalar-only cases. Some instrumented loops had proof failures. The general safe-client theorem remains open |
| A function verified against its signature contract is safe for typed callers | open (section "Modularity") |
| A finished reference's final value may be used | assumed from Verus; open under the monitor |

## Staging

| Milestone | Adds | Verifies, from our examples |
|---|---|---|
| 1 | signature extension; local declarations, borrows, reads, writes on locals | straight-line gallery programs |
| 2 | calls with contracts from body and signature; function entry and return; loops | the generated corpus |
| 3 | wrappers for stored pointers | the nested cases |
| 4 | raw pointers with tokens; cell rules; byte locations | the in-place raw-pointer programs |
| 5 | establish independent ownership checking for the covered functions and modes | the verification-only experiment accepts `good` with hand-written events and a direct borrow. The candidate independently checks the tracked cases described under GR11. Coverage of executable Tree Borrows and the general soundness argument remain open. |

First two acceptance tests for the pass, one per kind of call boundary:

* **Checked call boundary:** the `Pair` signature. It exercises the lifetime record (L1),
  the width of the result (A1) and the order of events at a return.
* **Tracked call boundary:** `PCell::borrow`, then the real `ReadHandle::borrow` followed
  by a use and a release. It exercises the dependency of an exec reference on a ghost loan
  (G9) across a return.

## Evidence index

| Topic | Where | Command |
|---|---|---|
| Reduction proofs | `evidence/tbmon/lean/` | `./run.sh` |
| Tree model against Miri | `evidence/tbmon/miri_safe/` | `./run.sh` |
| Exact rules: calls, loops, recursion | `evidence/tbmon/verus_tb/` | `./run.sh` |
| Cells | `evidence/tbmon/interior/` | `./run.sh` |
| Raw pointers with tokens, bounds, rustc hole | `evidence/tbmon/rawptr/` | `./run.sh` |
| Stored pointers, wrappers | `evidence/tbmon/nested/` | `./check.sh wrap_inst.rs` |
| Programs rustc rejects | `evidence/tbmon/beyond/` | `./check.sh inplace.rs`, `./check.sh beyond_cases.rs` |
| Generated corpus and derived annotations | `evidence/tbmon/gen_safe/`, `evidence/tbmon/gallery/` | `./run.sh` |
| Synthetic safe functions, model only | `evidence/tbmon/false_alarms/` | `./run.sh` |
| Design review cases | `evidence/tbmon/review_cases/` | `bash check.sh` |
| VIR and SST of one program | `evidence/tbmon/vir_probe/` | see its README |
| Test corpus design and first runners (Python) | `evidence/tbmon/corpus/` | see its README |
| Function-pointer coercions and rust#25860 without `external_body` | `evidence/tbmon/runs/2026-12-17-fnptr-hole/` | see its `summary.txt` |
