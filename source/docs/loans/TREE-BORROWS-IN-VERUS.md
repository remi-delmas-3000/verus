# Can Verus check the Tree Borrows rules by watching one loan?

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

December 2026. This note answers one question: can Verus be changed so that it no longer
trusts rustc's borrow checker, extends to raw pointers, and proves the absence of Tree
Borrows violations, using loan tracking, pointers that carry loan information, and a
monitor on one arbitrarily chosen loan and place?

Nothing here is implemented in the Verus compiler. The monitor is written as a ghost
library and inserted by hand in 59 Verus functions. Its soundness is proved in Lean, for
the rules without function calls and, since a later round, for the rules with them. Section 9
lists every result and Section 10 what is missing. Everything is in `evidence/tbmon/` and
re-runs with `evidence/tbmon/run_all.sh`.

It builds on `LOAN-TRACKING-IN-VERUS.md` (the first three experiments) and
`TREE-BORROWS-RULES-AND-DOMAIN.md` (the rules).

A later round is in `ALIASING-RECHECK-DESIGN.md`: the checks for safe code on real Verus
references, function contracts derived from signatures, and how loop invariants are derived.

## 1. Answer

| Question | Answer | Basis |
|---|---|---|
| Can one watched loan and one watched place replace the tree? | Yes, exactly, for the rules without calls: the tree rejects a run if and only if the monitor of some (loan, place) rejects it | proved in Lean (`reduction`, `exact`) |
| Does it stay sound when loans are named by the program, which invariants need? | Yes, with one freshness check per borrow | proved in Lean (`named_reduction`) |
| Does it stay constant-size with function calls (protectors)? | Yes, with a second watched name. The monitor is then no longer exact but still accepts and rejects the same runs | proved in Lean (`ProtReduction.lean`); also tested on 12 programs against Miri and on 4,500 random traces |
| Are the invariants convenient, including nested loops? | On the 24 functions with loops tried here: one or two lines per family of loans, linear arithmetic on loop indices, each file checked by Verus in under two seconds | Verus, compared with Miri on every program |
| Does it catch what rustc's hole lets through? | Yes: the three examples of `RUSTC-LIFETIME-HOLE.md`, on real references, each fail at the offending access | Verus |
| Does it extend to raw pointers? | Yes for the aliasing rules: a raw pointer copies the bits of its reference, and pointer arithmetic changes the range only | Verus, compared with Miri |
| What does it cost in Verus? | One implicit ghost record threaded through exec functions; one or two ghost bits in `&mut T` and in raw-pointer provenance; a carrier for `&T`, which is the expensive part | design only (Section 8) |

So the idea holds up. The open risks are engineering ones: where `&T` and references
stored in data carry their bits, and how retags are placed from Verus's representation,
which sits above MIR.

## 2. The design in one page

Tree Borrows keeps, per allocation, a tree of tags with a permission per tag and per
byte. An access through a tag is an *own* access for that tag and its ancestors, and a
*foreign* access for every other tag. Each tag then takes one step of a small state
machine. The verdict for one tag at one byte depends only on the sequence of accesses to
that byte and, for each, on whether it was own or foreign.

So fix one loan `w` and one location `l`, both arbitrary, and keep only:

```rust
// One ghost record for the whole run.
pub tracked struct Mon {
    pub ghost w: Loan,     // the watched loan
    pub ghost l: int,      // the watched location
    pub ghost ws: W,       // the state of loan w at location l: NotYet | Open(Res|Act|Frz) | Ended
}

// What every reference and raw pointer carries besides its address.
pub struct Ptr {
    pub under: Ghost<bool>,   // is w on the path from the owner to me? Set at creation, never changed.
    pub lo: Ghost<int>,       // the locations I designate: lo <= x < hi
    pub hi: Ghost<int>,
}
```

Each program event becomes a check and an update of `ws`
(`evidence/tbmon/verus/tbmon.rs`):

| Rust | Event | Check | Effect |
|---|---|---|---|
| `let mut x` | `alloc(name)` | the name is fresh | the owner's pointer has `under = (name == w)`. If `name == w`, `ws = Open(Act)` |
| `&mut *r`, `&*r` | `borrow(r, name)` | a read through `r` is allowed; the name is fresh | a read through `r`. The new pointer has `under = r.under \|\| name == w`. If `name == w`, `ws = Open(Res)` (or `Frz` for `&`) |
| `r as *mut T`, `p.add(i)`, `&raw mut (*r).f` | none | | the pointer keeps `under`; only its range changes |
| `*r` | `read(r)` | if `l` is in `r`'s range and `r.under`: `ws` is not `Ended` | if `l` is in range and not `r.under`: `Act` becomes `Frz` |
| `*r = v` | `write(r)` | if in range and `r.under`: `ws` is not `Ended` and not `Frz` | if in range: `r.under` makes `ws` `Act`; otherwise an open `ws` becomes `Ended` |
| scope exit, `drop(box)` | `kill(r)` | as for a write | if in range, `ws` becomes `Ended` whatever `r.under` says |

The function being verified takes `w` and `l` as ghost parameters and assumes nothing
about them. Verus proves it for every value, so every check holds for every loan at every
location.

### Where each thing you asked about ends up

- **Loan identifiers.** A loan gets a name when it is created. The name is compared with
  `w` once, at that moment, and is not stored anywhere. A pointer does not need to carry
  its loan identifier, nor its path. It carries one bit: is `w` on my path.
- **The kill relation.** "An access through `x` is foreign to `y`" is the relation. The
  monitor needs one column of it, the column of `w`, and that column is the `under` bit of
  the accessing pointer, negated. The relation is stored in the pointers, one bit each,
  and nowhere else. No tree is walked and no other loan's state is read.
- **The tree.** It is not represented. The `under` bits are the ancestor relation,
  restricted to `w`, and they are computed as the pointers are created.
- **The place.** `l` is the second arbitrary choice. A pointer says which locations it
  designates, and an access that does not cover `l` leaves the monitor unchanged. That is
  what makes `&mut v[i]` and `&mut v[j]` independent without any disjointness reasoning
  between references.
- **Loan state.** One scalar, `ws`, in one implicit ghost variable. Not in the pointer,
  not in a token, not per local.

## 3. Soundness

`evidence/tbmon/lean/`, Lean 4.29, no `sorry`, axioms `propext`, `Classical.choice`,
`Quot.sound`.

**`WatchedLoan.lean`.** Two models run on the same list of events (`alloc`, `retag` of
`&mut` or `&` with a range, `access` read or write with a range, `kill`):

- `Full`: every tag has a parent and a permission at every location. An access steps
  every tag. Ancestry is computed by walking parent links.
- `Mon w l`: one permission, and one bit per pointer.

```lean
theorem exact : Full.run T N (Full.init T) tr = some s' → l < N →
    ∃ m', Mon.run T w l Mon.init tr = some m' ∧
          m'.ws = (if w < s'.next then some (s'.perm w l) else none) ∧
          ∀ t, t < s'.next → m'.under t = s'.anc w t

theorem reduction (hN : 0 < N) (tr : List Ev) :
    Full.run T N (Full.init T) tr = none ↔
    ∃ w l, l < N ∧ Mon.run T w l Mon.init tr = none
```

`exact` says a monitor never raises a false alarm and holds exactly the tree's
permission. `reduction` is the refutational soundness you asked for, in both directions.
The proofs do not look inside the transition table `T`, so they cover the Tree Borrows
table and the stricter one of Section 6 at once.

**`Named.lean`.** In `WatchedLoan.lean` the k-th loan is called `k`. Invariants are much
easier to write when a loan is called after its borrow site and loop indices (Section 4).
So the k-th loan gets the name `nm k` for an arbitrary function `nm`, and a borrow under
the watched name is allowed only if the watch has not started (`fresh_ok`).

```lean
theorem named_reduction (hN : 0 < N) (tr : List Ev) :
    (∀ w l, l < N → (NMon.run T nm w l Mon.init tr).isSome) ↔
    (∃ s', Full.run T N (Full.init T) tr = some s' ∧ Uniq nm (created tr))
```

Every named monitor accepts exactly when the tree accepts and no name is used twice. Any
naming scheme is therefore sound, including a wrong one: a repeated name makes a monitor
fail.

**Tested against Miri.** `Check.lean` runs both models on 29 event traces. For the 28
that are programs run under Miri, the tree model gives Miri's verdict, with the same
access kind and the same pointer. The last one is P1 under the strict table of Section 6.
On all 29 the monitors reject at the event the tree rejects. The traces are written by
hand, one event per source-level borrow or access.

**Scope of the proofs.** The unprotected four-state rules: rules 1 to 7 of
`TREE-BORROWS-RULES-AND-DOMAIN.md`, per location, plus the end of an owner. Function calls
are Section 7. Interior mutability, two-phase borrows as a separate kind, and
integer-to-pointer casts are not modelled.

## 4. Invariants

All programs below are checked for any size. Each is compared with Miri run on the Rust
program at a concrete size.

### Naming loans by site and loop indices

A loan is named `ln(site, i, j)`: the borrow site, and the counters of the enclosing
loops. With a global counter instead, the name of the loan made at iteration `(i, j)`
would be an arithmetic expression in the loop bounds, and would have no closed form when
an inner loop runs a data-dependent number of times.

### The three shapes of clause

A chain kept in a stack, then used deepest first (`corpus.rs`, P6):

```rust
// stack[k] is the loan ln(1, k, 0), borrowed from stack[k-1]
forall|k: int| 0 <= k < n ==> stack@[k] == mk(w == root() || made(w, 1, 0, k + 1), 0, 1),
// consumer loop, j counts down: the levels up to j are active, the levels above have ended
made(w, 1, 0, n) && l == 0 ==> mon.ws == (if j == n { Open(Res) } else if w.i <= j { Open(Act) } else { Ended }),
```

One `&mut` per array element, kept, then written (P5). The location makes the elements
independent:

```rust
forall|k: int| 0 <= k < n ==> refs@[k] == mk(w == root() || w == ln(1, k, 0), k, k + 1),
made(w, 1, 0, n) && l == w.i ==> mon.ws == (if w.i < k { Open(Act) } else { Open(Res) }),
```

Temporary borrows in a loop body, here bubble sort through a raw pointer with two nested
loops (`nested.rs`, N3). This is the whole invariant of the inner loop:

```rust
w == root() ==> mon.ws == Open(Act),
(w.site == 1 || w.site == 2) && (w.i > i || (w.i == i && w.j >= j)) ==> mon.ws is NotYet,
```

What these show:

- **A clause is needed only for loans that a live pointer depends on.** The loans of
  earlier iterations of the bubble sort are never mentioned. If no pointer to a loan is
  left, its state does not matter.
- **Each kept family needs two facts**: the `under` bit of its pointers as a formula in
  `w`, and `ws` as a formula in `w` and the loop counters, guarded by the location.
- **The kill relation is one branch of an `if`** ("the levels above `j` have ended").
- **A "not yet" clause per borrow site** discharges the freshness check. A compiler that
  generates the names from the site and its own loop counters knows they are unique and
  can assume this instead of checking it.
- When only reads happen, the shape of the tree is irrelevant: P13, where each iteration
  borrows from two iterations back, has the invariant `!(mon.ws is Ended)`.

### Nested loops

| Program (`nested.rs`) | Shape | Invariant for `ws` | Miri |
|---|---|---|---|
| N1 grid, mode 0 | `r` row borrows, `c` cell borrows under each; cells written column by column, then rows | a row stays writable at its own locations; a cell is `Act` if `(w.j, w.i)` is before `(j, i)`, else `Res` | accepted |
| N1 grid, mode 1 | write a whole row through its borrow, then use one of its cells | | UB at the read |
| N1 grid, modes 2, 3 | write only the first element of each row through the row borrow, then the other cells; mode 3 then uses cell (0, 0) | a cell with `w.j == 0` has ended, the others are `Act` | accepted; UB |
| N2 nested chain, mode 0 | a chain of `r * c` levels built by two loops, written deepest first | `Act` if `(w.i, w.j)` is at or before the last level written in lexicographic order, else `Ended` | accepted |
| N2 nested chain, mode 1 | rows reversed, each row left to right | | UB at the read |
| N3 bubble sort | two fresh `&mut` per inner iteration | owner only (above) | accepted |
| N3, mode 1 | a third `&mut` to the same element written while the first is in use | | UB at the write |
| N4 `split_at_mut` by hand | two halves, interleaved writes in nested loops | each half stays writable at its own locations | accepted |
| N4, mode 1 | halves overlap by one element | | UB at the read |

The grid needs one arithmetic lemma (element `(i, j)` lies in row `a` only if `a == i`),
called once per access. Any proof about a flattened two-dimensional array needs it. The
loan names need no arithmetic.

Mode 2 of the grid shows why the place matters: a write through the row borrow to the
row's first element ends cell `(i, 0)` and leaves `(i, 1)` usable. Miri agrees.

## 5. Raw pointers

Tree Borrows gives a raw pointer the tag of the reference it was made from. In the
monitor a raw pointer is a copy of that reference's `Ptr`, with a new range after
arithmetic. Nothing else is needed. P5, P14, P20 and N1 to N5 all go through raw pointers.

N5 is the program of the PR 3059 review (`evidence/pr3059/REVIEW.md`, addendum), where a
token-based spec lets Verus prove a false fact:

```rust
let r = &mut x;  let p = r as *mut u32;   // p: the loan of r
*p = 1;
x = 5;                                    // a write through the owner: the loan of r ends
*p = 2;                                   // rejected: write through an ended loan. Miri: UB here
```

The monitor and vstd's `PointsTo` tokens answer different questions. The token says who
may access a cell and what it contains. The monitor says whether a pointer value is still
valid. Deriving a raw pointer from a reference, which PR 3059 cannot express soundly, is
the place where both are needed: the token for the value, the `under` bit in the
pointer's provenance for validity.

## 6. rustc's borrow-checker hole

`lifetime_hole.rs` takes the three examples of `RUSTC-LIFETIME-HOLE.md` on real
references, with `expand` and `expand_mut` behind a trusted boundary as before, and writes
the monitor events next to each statement.

| Example | Verus today | With the monitor |
|---|---|---|
| A: a reference outlives its `Box` | proves the read is 7; it is 99 | fails at the read: the owner was dropped, which is a `kill` |
| B: two live `&mut` to one variable | proves the result is 1; it is 2 | fails at the write through the first reference |
| C: read the owner, then write through an older `&mut` | proves 2 was read; it is 0 | fails at the write, under the strict table |

Example C is accepted by Tree Borrows, because a `&mut` is only `Reserved` until its
first write. Verus's value model is wrong on it. So for a `&mut` whose value Verus tracks
by prophecy, the loan must start `Active`, as rustc's borrow checker assumes. That is a
one-line change of the table (`borrow_mut_strict`), covered by the same Lean theorems.
Ordinary safe code passes under it (`honest`, a loop that borrows, writes and reads the
owner).

Whether "strict table, no violation" is enough for Verus's value model to be sound is not
proved. It is weaker than rustc's check: a `&mut` created while a shared reference is
live, and never written, is accepted.

## 7. Function calls

A reference argument is retagged at entry and protected until the function returns.
Protection adds undefined behaviour (a foreign write to a protected loan, a foreign read
of a protected active loan), and one rule that breaks the independence used in Section 2:
when the protector of a tag `p` ends, the locations accessed through `p` receive one more
access, a write if `p` is `Active` there. The effect on `w` then depends on the state of
another loan.

The fix keeps the monitor constant-size. Watch a second arbitrary name `t`, a protected
loan (`tbmon_calls.rs`, `Protectors.lean`):

- pointers carry a second bit, "is `t` on my path";
- the monitor also keeps what was done at `l` through `t` or below it (nothing, read,
  written), whether `t` is above `w`, and whether `w` and `t` are protected;
- when the protector of `t` ends, the implicit access is known exactly and applied to `w`;
- when any other protector ends, the monitor does nothing.

A monitor may then hold a permission less advanced than the tree's. The claim is that the
verdicts are unchanged: no monitor rejects a run the tree accepts, and a run the tree
rejects is rejected by the monitor of some `(w, t, l)`.

**Status: proved.** `lean/ProtReduction.lean` proves `WLP.reduction` (the tree rejects a run if and
only if the monitor of some `(w, t, l)` rejects it) and `WLP.reduction_at` (they stop at the
same event), with no `sorry` and standard axioms only. The tests below predate the proof.

- 12 programs with calls run under Miri (`miri/src/bin/prot.rs`): the Lean tree model
  with protectors gives Miri's verdict on each, and the monitors reject at the same event.
- 4,500 random traces (313 accepted, the rest rejected at an access, a borrow or a
  return): the first event rejected by any monitor is the event the tree rejects, on all
  of them.
- The same 12 programs in Verus (`calls.rs`): 16 functions verify, 5 fail at the marked
  call.

C7 is the case that needs `t`. The argument is written in the call, a sibling borrow is
created during the call, and after the return the sibling is used on the argument's
element. Miri reports that the sibling "transitioned to Disabled due to a protector
release". Only the monitors with `t` equal to the argument reject it. C8, where the
argument is only read, is accepted by Miri and by Verus.

**Proof sketch.** Order permissions by damage: `Res ≤ ResC ≤ Dis` and `Act ≤ Frz ≤ Dis`,
the step from `Act` to `Frz` only for an unprotected loan.
(1) Every transition is monotone, so a monitor that skipped foreign accesses is at or
below the tree and cannot fail first.
(2) For each `(w, l)` some `t` has the exact permission: when an implicit access changes
the tree's permission of `w`, the monitor that watches that protector ends with exactly
the tree's permission.
(3) A rejection by a real access is seen by the exact monitor. A rejection at a protector
end is seen by the monitor that watches that protector.

`ProtLemmas.lean` checks the facts that (1), (2) and (3) use about one step, by exhaustive
case analysis: `own_mono`, `for_mono`, `skip_ok`, `unprot_ok`, `eff_exact`, `end_fail`.
The induction over traces that combines them is not done. The invariant it needs is
written at the top of that file.

**Contracts.** A callee is verified once for all `(w, t, l)`. Its contract on the monitor
is the composition of the events of its body, for example for
`fn set_to(y: &mut u32, v: u32) { *y = v; }`:

```rust
pub open spec fn set_to_post(m: Mon, a: Ptr, name: Loan) -> Mon {
    let y = child(m, a, name);
    after_leave(after_access(entered(m, a, name), y, true), name, y)
}
```

The precondition is that those events are allowed. A violation inside a callee therefore
shows up as a failed precondition at the call. A callee with a loop needs a closed form.

`Protectors.lean` delivers the protector-end access to cousins only, as the paper does.
Miri also delivers it to the tag and its ancestors, as an own access. `ProtCheck.lean`
runs both variants and they agree on every test trace.

## 8. What changes in Verus

Verus source at `verus/source`, commit b7ad556.

| Piece | Today | Change |
|---|---|---|
| Monitor state | no implicit state | One implicit ghost record per exec function, in and out, like a heap variable in other verifiers but holding a few scalars. `w`, `t`, `l` are implicit ghost parameters. Calls havoc it according to the callee's contract. The invariant masks (`vir/src/inv_masks.rs`, checked at calls in `ast_to_sst.rs`) are an existing case of implicit state checked at call sites |
| `&mut T` | SMT sort `MUTREF` with `mut_ref_current`, `mut_ref_future`, `mut_ref_update_current` (`vir/src/prelude.rs`) | Two more projections for the bits, and axioms that `mut_ref_update_current` keeps them. Set where `ExprX::BorrowMut(Place)` and `TwoPhaseBorrowMut` are lowered (`vir/src/ast_to_sst.rs`) |
| `*mut T`, `*const T` | `PtrData { addr, provenance, metadata }`, `Provenance` uninterpreted (`vstd/raw_ptr.rs`) | The bits are functions of `Provenance`. A vstd change. The range is `addr` and the size of `T` |
| `&T` | the same SMT value as `T` (`TypDecoration::Ref`, `vir/src/ast.rs`) | Needs a carrier. Either its own sort, which changes every proof that uses `&x == x`, or a shadow value threaded beside every variable whose type contains a reference. This is the largest cost |
| Events | places are explicit: `PlaceX::{Local, Field, DerefMut, Index}`, `ExprX::BorrowMut`, `ReadPlace(place, ImmutBor \| Copy \| Move)`, `ExprX::Assign` | Emit the checks where place preconditions are generated today (`vir/src/place_preconditions.rs`). The range of an access is the place path for references and the address range for raw pointers |
| Scope exit and drop | the resolution analysis builds a control-flow graph with drops (`vir/src/resolution_inference.rs`) | Emit `kill` from it |
| Loan names | none | Generated: (site, a ghost counter per enclosing loop, a frame number). Unique by construction, so the freshness check becomes an assumption |
| Table | none | `Active` at creation for `&mut` in safe code; `Reserved` for the two-phase borrows Verus already marks and for unsafe code checked against Tree Borrows |

Three things that this note did not test and that a compiler implementation must get
right:

- **Where the retags are.** Miri retags at every MIR `Retag`: reborrows, function entry,
  returned references. Verus works above MIR. The hand instrumentation here has one event
  per source-level borrow, and it agreed with Miri on every program, including the cursor
  loop where MIR has three retags per iteration. That is evidence for these programs, not
  an argument.
- **References stored in data.** `Vec<&T>`, `Option<&mut T>`, a struct field. In the
  experiments the stored pointers are structs with ghost fields, so the bit is stored
  with them. For real references this is the carrier problem of `&T` again.
- **Generic code.** A function generic in `T` may be instantiated with a type that
  contains references.

## 9. Evidence

Toolchains: Lean 4.29.0; Verus 0.2026.08.02.b677dd5; Miri 0.1.0 (b90dc1e597 2026-03-04)
with `-Zmiri-tree-borrows`.

| What | Result | Where |
|---|---|---|
| Reduction, counter names, with ranges, `&mut`, `&`, raw pointers, owner end | proved | `lean/WatchedLoan.lean`: `exact`, `reduction`, `tb_reduction` |
| Reduction, program-chosen names | proved | `lean/Named.lean`: `named_reduction` |
| Tree model against Miri, no calls | 28 of 28 traces: same verdict, access kind and pointer. On those and one more (strict table): monitors and named monitors reject at the tree's event; a repeated name is detected | `lean/Check.lean`, `out/lean.log` |
| Tree model with protectors against Miri | 12 of 12 traces | `lean/ProtCheck.lean` |
| Reduction with protectors | proved; 4,500 of 4,500 random traces agree | `lean/ProtReduction.lean`: `reduction`, `reduction_at`; `lean/ProtCheck.lean` |
| Corpus P1 to P14 and P20, any loop bound | 12 functions verify, 6 fail at the marked line; matches Miri | `verus/corpus.rs`, `out/verus_corpus.log` |
| Nested loops and raw-pointer idioms, any sizes | 9 verify, 6 fail at the marked line; matches Miri | `verus/nested.rs`, `miri/verdicts.txt` |
| rustc hole, real references | the 4 uninstrumented functions verify; the 3 instrumented examples fail at the marked line; `honest` verifies | `verus/lifetime_hole.rs` |
| Calls | 16 verify, 5 fail at the marked call; matches Miri | `verus/calls.rs` |
| Proofs are not vacuous | `assert(false)` inserted at the end of each of the 43 functions that verify is rejected, 43 of 43 | `verus/check.py` |

A function "fails at the marked line" when its first error is a failed precondition of
`read`, `write` or a callee on the line marked `//~ UB`, and it has no other kind of
error. That shows Verus cannot prove the access allowed with the invariants given. That
the violation is real comes from Miri, and from the Lean monitors, which reject the
concrete trace at that event and name the `(w, l)` that does.

```sh
cd evidence/tbmon
./run_all.sh           # Lean proofs and tests, Verus checks; prints ALL PASS
./run_all.sh --miri    # also re-runs Miri
```

## 10. What is not done

- **No compiler implementation.** Every event was written by hand. The pointers in the
  experiments are structs of ghost fields, except in `lifetime_hole.rs`, where real
  references sit next to them.
- **The models are compared with Miri on 40 programs, not proved equal to it.** The
  traces are written by hand from the sources. I did not read Miri's source. The protector
  rules are those of `TREE-BORROWS-RULES-AND-DOMAIN.md` and what I recall of Miri's
  transition table; the 12 programs with calls agreed with Miri on the first run.
- **Missing rules.** Interior mutability (`ReservedIM`, `Cell`), weak protectors (`Box`
  arguments), deallocation while a protected tag exists, integer-to-pointer casts,
  `!Unpin` types, data races.
- **Sufficiency for Verus's value model** under the strict table is not proved
  (Section 6). It is now tested: see `ALIASING-RECHECK-DESIGN.md`, Section 5.
- **Invariants are written by hand.** The abstract interpreter of
  `TREE-BORROWS-STATIC-ANALYSIS.md` computes, for the same loops, the segments that these
  invariants state. Generating the clauses from its output was not tried.
- **Callee contracts** are exact compositions of events. A contract that
  over-approximates the damage a callee does would be simpler to write and should be
  sound by the monotonicity argument of Section 7. Not tried, not proved. For safe code,
  contracts derived from the signature alone are used in `ALIASING-RECHECK-DESIGN.md`.
- **Solver cost at scale.** The largest file here has 725 lines and verifies in 1.3
  seconds. Nothing larger was tried, and no function mixes these checks with a
  functional proof.
- **Is it wanted?** A Verus developer's answer to the earlier proposal was that tracking
  aliasing in the encoding goes against the architecture. The implicit monitor record and
  the `&T` carrier are the two points where this design does that.
