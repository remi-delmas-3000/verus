# Tracking loans in Verus by extending the encoding of references and pointers

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

Design note, December 2026. Three small Verus experiments back it (Section 7). Nothing
here is implemented in Verus itself.

Continued in `TREE-BORROWS-IN-VERUS.md`, which proves the watched-loan reduction of
Section 6 in Lean, adds locations, loan names, raw pointers, nested loops and calls, and
revises Section 5: the loan state goes in one implicit ghost record, not in tokens or
per-local shadows.

## 1. The problem

We want Verus to check, at each use of a reference or pointer, that the use is still
allowed in the sense of Tree Borrows: no write through something that has been frozen,
no use of something that has been disabled. Section 2 of
`TREE-BORROWS-RULES-AND-DOMAIN.md` lists the rules.

Tree Borrows states the rules over places: each allocation has a tree of tags, and an
access updates the tree. Verus cannot say that. Its SMT encoding has values only: a
local is a value, a struct is a value, and `&T` is the same value as `T`. There is no
heap, no address of a local, and no way to ask which place a reference points to.

What Verus does have is a value for every reference and pointer, and those values can
carry more information. The idea of this note is to put the bookkeeping there:

- each reference or pointer carries the **loan** that created it, and what it needs to
  know about the loans above it;
- the state of the loans lives in ghost state that travels with the code, the way
  `PointsTo` already carries the latest value of a cell.

## 2. Loans instead of places

Take the program

```rust
let a = &mut x;      // loan 1: x lends to a
let m = &mut *a;     // loan 2: a lends to m
*m = 1;
*a = 2;              // after this, m is dead
```

Tree Borrows keeps a tree attached to `x`, with nodes `a` and `m` and a permission on
each. An access through `a` visits every node of `x`'s tree.

The same information, indexed by loans: `m` was created by loan 2, which hangs below
loan 1. A use of a reference is allowed if every loan between the owner and it is still
open. A write through `a` keeps the loans on `a`'s path open and ends every other loan.
So the write ends loan 2, and `m` is dead.

| Tree Borrows | Loan view |
|---|---|
| a tag | the loan that created a reference |
| the parent of a tag | the loan just above it on its path |
| permission of a tag (Reserved, Active, Frozen) | state of an open loan |
| Disabled | the loan has ended |
| own access (for the tag and its ancestors) | the loan is on the path of the reference used |
| foreign access (for every other tag) | the loan is not on that path |

A reference therefore needs to carry its **path**: the loans from the owner down to it.
Ancestry becomes "is on the path", and no tree is needed.

## 3. What Verus has today for each pointer kind

From the Verus source (main at 3c691b20, as checked out for PR #3059):

| Rust | Encoding in Verus | File |
|---|---|---|
| `&mut T` | its own SMT sort `MUTREF`: an opaque value with two projections, `mut_ref_current%` (the value now) and `mut_ref_future%` (the prophesied final value), and an update `mut_ref_update_current` | `vir/src/prelude.rs`, `vir/src/def.rs` |
| `&T` | the same value as `T`. `&` is only a type decoration, like `Box`, `Rc` and `Arc` | `TypDecoration::Ref` in `vir/src/ast.rs` |
| `*mut T`, `*const T` | a ghost struct `PtrData { addr, provenance, metadata }`. `Provenance` is an uninterpreted ghost type | `vstd/raw_ptr.rs` |
| memory behind a raw pointer | a linear token `PointsTo<T>` that carries the pointer, whether the memory is initialised, and its value | `vstd/raw_ptr.rs` |
| a shared reference whose pointer matters | `SharedReference<'a, T>`, a vstd wrapper with `value()` and `ptr()`, described in its comment as a stop-gap | `vstd/raw_ptr.rs` |

`ptr_ref2` in vstd already says: "the resulting reference's pointers does NOT have the
same provenance. This is because in Rust models like Stacked Borrows / Tree Borrows, the
pointer gets a new tag." So vstd's pointer model expects tags to live in provenance.

## 4. Where a loan id can go

### `*mut T` and `*const T`: in the provenance

This is the natural place. In Tree Borrows the tag is part of a pointer's provenance,
and raw pointers derived from a reference share that reference's tag. Making
`Provenance` carry a path (or, in the cheap version of Section 6, one bit) changes no
encoder code: it is a vstd change. Pointer arithmetic already keeps the provenance, so
derived pointers keep the path, which is what Tree Borrows says.

### `&mut T`: a third projection, or a wrapper

Two options:

1. **A third projection** `mut_ref_loan%` on the `MUTREF` sort, with an axiom that
   `mut_ref_update_current` keeps it. This is a change to the prelude and to the places
   that build mutable references. It makes the loan part of every `&mut` value without
   any source change.
2. **A wrapper** `LoanMut<'a, T> { r: &'a mut T, path: Ghost<Seq<Loan>> }`, in the style
   of `SharedReference`. No encoder change, but programs must use the wrapper.

### `&T`: a wrapper

`&T` cannot carry anything today: it is its value. Giving it its own sort would undo a
basic design choice of Verus, and every proof that relies on `&x == x` would change.
The realistic option is a wrapper, `SharedReference` extended with a ghost path. The
limit is data structures: a `Vec<&T>` is a sequence of values, and has nowhere to put a
loan.

## 5. Where the state of the loans goes

This is the hard part. A write through one reference ends other references' loans, so
the state of the loans is shared: it cannot live inside any one reference. Verus has no
global ghost state. Three places it could go:

| Holder | Covers | Notes |
|---|---|---|
| the `PointsTo` token of a cell | memory reached through raw pointers | The token already travels linearly to every access and already carries the latest value. It can also carry `open: Map<Loan, Perm>` for its cell. A read takes `&token`, a write `&mut token`. No heap needed |
| a shadow ghost variable per local | references into stack variables | `let mut x` gets a companion `x__loans`. Verus's intermediate representation has place expressions, so the compiler knows which local a borrow comes from, even though the SMT model has only values |
| nothing obvious | a `&mut` into a `Vec` element or a `Box` | no token, no local of its own |

The table version is `evidence/cve/deductive/loans_ghost.rs`. Each reference carries
its path, and one ghost table holds the open loans:

```rust
pub struct Ref   { pub path: Ghost<Seq<Loan>> }
pub struct Loans { pub open: Map<Loan, Perm>, pub next: Loan }

/// A reference may be read if every loan between the owner and it is still open.
spec fn can_read(ls: Loans, r: Ref) -> bool {
    forall|l: Loan| on_path(r, l) ==> ls.open.dom().contains(l)
}

/// A write through r: the loans on r's path become active, and every other loan ends.
spec fn after_write(ls: Loans, r: Ref) -> Loans {
    Loans { open: Map::new(ls.open.dom().filter(|l| on_path(r, l)), |l| Perm::Act), next: ls.next }
}
```

Its cost: every read and write is a quantified update of the whole table, and every
loop invariant must describe the whole table.

## 6. Watching one loan instead of all of them

The same check can be done with a constant amount of ghost state, in the style of a Kani
demonic monitor. File: `evidence/cve/deductive/watched_loan.rs`.

- The function gets a ghost parameter `w`, the name of **one** loan. Nothing is assumed
  about it. Verus proves the function for every `w`, so whatever is proved about loan
  `w` holds for every loan.
- One ghost variable holds the life of loan `w`: not created yet, open in some state,
  or ended.
- Each reference carries one ghost bit `under`: is `w` on its path?

```rust
pub enum W { NotYet, Open(Perm), Ended }

pub struct Ref { pub loan: Ghost<nat>, pub under: Ghost<bool> }
pub struct Mon { pub w: nat, pub next: nat, pub ws: W }
```

The rules, in Rust-like pseudocode (the file has them as contracts):

```rust
// &mut *r : a read through r, then a new loan named `next`
child.under = r.under || next == w;
if next == w { ws = Open(Res) }
next += 1;

// *r : the read must be allowed if w is on r's path
assert(r.under ==> ws is Open);
if !r.under && ws == Open(Act) { ws = Open(Frz) }      // foreign read freezes

// *r = .. : the write must be allowed if w is on r's path
assert(r.under ==> ws is Open(Res | Act));
if r.under { ws = Open(Act) }                           // own write activates
else if ws is Open { ws = Ended }                       // foreign write ends the loan
```

Why it is enough: a use of `r` is allowed exactly when every loan on `r`'s path is open
(and, for a write, not frozen). For each such loan, the run where `w` is that loan
checks it.

What the invariants become, for `stack_reverse` (`stack[k]` borrowed from
`stack[k-1]`, then used deepest first):

```rust
// build loop
forall|k: int| 0 <= k < i ==> stack@[k].under@ == (w <= k),   // w is on stack[k]'s path iff w <= k
mon@.ws == (if w < i { W::Open(Perm::Res) } else { W::NotYet }),

// consumer loop
mon@.ws == (if w >= n { W::NotYet }
            else if j == n { W::Open(Perm::Res) }               // nothing used yet
            else if w <= j { W::Open(Perm::Act) }               // loans of stack[0..j]: active
            else { W::Ended }),                                 // loans above j: ended
```

The kill relation shows up as one line: the loans above `j` have ended. Compare with the
table version, which needs quantified statements over a map.

What watching one loan costs:

- **Every reference needs one more bit, set at its creation.** For references stored in
  data, the bit must be stored with them. In the experiment `stack` is a `Vec<Ref>` of
  ghost-carrying structs.
- **Calls.** A callee does not know `w`. Its contract must say, for its reference
  arguments, what their `under` bits may be and what the call does to `ws`. A Tree
  Borrows protector fits this shape: at entry and at return, the argument's loans are
  open.
- **No tags in the SMT model.** That is the point: only one name, one state and one bit
  per reference.

## 7. Evidence

Three encodings of the same two programs, each for any length `n`:

| File | Ghost state | Build + reverse consumer | Forward consumer |
|---|---|---|---|
| `evidence/cve/deductive/tb_ghost.rs` | tags as paths, a map from tag to permission (the tree view) | verified | rejected at the read through `stack[j]` |
| `evidence/cve/deductive/loans_ghost.rs` | each reference carries its path, one table of open loans | verified | rejected at the read through `stack[j]` |
| `evidence/cve/deductive/watched_loan.rs` | one watched loan `w`, one bit per reference | verified | rejected at the read through `stack[j]` |

Controls, run on all three:

- **The reverse proof is not vacuous.** Adding `assert(n == 0)` after the reverse loop
  makes it fail.
- **The forward failure comes from the violation.** Restricting the forward function to
  `n ≤ 1`, where it has no violation, makes it verify. (A first version of this control
  failed. The cause was mine: a Verus loop does not see the function's `requires`, so the
  restriction must also be stated in the loop invariant.)

What the experiments do not show:

- They are models. The references are structs with ghost fields only, and the borrow
  events are function calls. No real pointer is involved.
- The rules are the unprotected four-state rules only (see the coverage table of
  `TREE-BORROWS-RULES-AND-DOMAIN.md`).
- The re-indexing from tags to loans is not proved equivalent, and neither is the
  watched-loan reduction.
- One program shape (a chain), with its invariants written by hand.

## 8. Open questions

- **Is it wanted?** For safe code, rustc's borrow checker already enforces a stricter
  discipline, so loan tracking only pays off against rustc bugs, such as the lifetime
  hole of `RUSTC-LIFETIME-HOLE.md`. A Verus developer's answer to an earlier proposal of
  ours was that this goes against the architecture, and that they would rather invest in
  a verified borrow checker.
- **Where it pays off is unsafe code**, at the boundary between references and raw
  pointers: a raw pointer derived from a reference must die when the reference does.
  PR #3059 gives Verus native raw-pointer dereferences, but verified code still cannot
  turn a reference into a raw pointer. The loan bit in provenance is what that
  conversion would need (see `evidence/pr3059/REVIEW.md`).
- **Data structures.** How to store the bit or path for references kept in collections
  without wrapping every element.
- **Who writes the invariants.** Here, by hand. The abstract interpreter of
  `TREE-BORROWS-STATIC-ANALYSIS.md`, or an LLM, could propose them, and Verus would check
  them.
