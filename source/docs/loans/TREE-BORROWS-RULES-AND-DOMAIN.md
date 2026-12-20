# Tree Borrows: the rules, what we cover, and the abstract domain as implemented

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

Companion to `TREE-BORROWS-STATIC-ANALYSIS.md`. It describes what
`evidence/cve/render/Render.lean` implements today. That file is an exploration tool:
it runs, its output is checked against Miri and against its own concrete model, and
nothing in it is proved.

## 1. Sources for the rules

- The paper (Villani, Hostert, Dreyer, Jung, PLDI 2025): Figure 1 (unprotected state
  machine), Figure 2 (protected), Sections 2.3, 2.4, 3.1, 3.2.
- The unsafe-code-guidelines note
  (<https://github.com/rust-lang/unsafe-code-guidelines/blob/master/wip/tree-borrows.md>).
  It says MiniRust is the authoritative definition, and lists what changed since the
  paper. I have not read the MiniRust definition.
- Anneal's Lean model (`trusted/lean/Trusted/MirSemantics/TreeBorrows.lean` in <https://github.com/google/anneal>),
  which mirrors Miri's implementation function by function. I used it for the details
  marked "Miri" below. I did not read Miri's own source.

## 2. The rules, and which ones the Lean model has

The state Tree Borrows keeps, per allocation:

```text
a tree of tags          the root is the allocation itself; every other tag has a parent
per tag                 a protector flag (set while the function it was passed to runs)
per tag, per byte       a permission, and whether that byte was "accessed" through the tag
```

| # | Rule | In `Render.lean` |
|---|---|---|
| 1 | **Tree.** One tree per allocation. The root tag is `Active` on every byte. | yes; the root is "the owner" and is never checked |
| 2 | **When a tag is created (a retag).** At every `&` and `&mut` expression, including reborrows; at every `Retag` statement the compiler inserts in MIR; at function entry for every reference argument. | `&mut` expressions and `Retag` statements: yes. Function entry: no (no calls) |
| 3 | **What gets no tag.** Raw pointer creation, casts and pointer arithmetic: the pointer keeps the tag of the reference it came from. Miri also skips `&mut` and `Box` to types that are not `Unpin`. | raw pointers: yes (a "handle"). `Unpin`: no |
| 4 | **Initial permission.** `&mut T`: `Reserved`. `&T`: `Frozen`. The new tag gets this permission on every byte of the allocation, not only on the bytes of `T`. | `&mut`: yes, but only on the bytes of `T`. `&T`: not in the Lean tool (it was in the Python model) |
| 5 | **Implicit read at creation.** Creating a tag acts as a read through the new tag, on the bytes of `T`. Those bytes are marked accessed. | yes, as a read through the lender, which has the same effect on every other tag |
| 6 | **Own or foreign.** An access through tag `t` is *own* (the paper says local, Miri says child) for `t` and its ancestors, and *foreign* for every other tag in the tree. Every tag of the allocation takes one step, on each byte accessed. | yes |
| 7 | **Transitions, unprotected.** See the table below. | the four states: yes |
| 8 | **Interior mutability.** `&mut` to a type with `UnsafeCell`, unprotected, starts `ReservedIM`: like `Reserved`, and a foreign write leaves it unchanged. A `&` to `UnsafeCell` bytes gets the `Cell` permission, which allows everything (the paper instead gave it no tag). Tracked per byte. | no |
| 9 | **Protectors.** A reference argument is retagged at function entry and protected until return. While protected: a foreign read makes `Reserved` *conflicted*; an own write on conflicted `Reserved` is UB; a foreign read on `Active` is UB; any step to `Disabled` on an accessed byte is UB. A protected `&mut` always starts `Reserved`, never `ReservedIM`. | no |
| 10 | **Protector end.** When the function returns, each accessed byte of the protected tag causes one more access, seen only by the tags foreign to it: a write if the tag is `Active` there, a read otherwise. | no |
| 11 | **Bytes outside the type's range.** A tag has a permission there too, not yet accessed. Foreign accesses still update it (Miri prints `?Dis`). An own access there is allowed if the permission allows it, and marks the byte accessed. Protector UB applies only to accessed bytes. | no. A borrow has state only on the bytes of `T`. Using a raw pointer derived from a reference outside those bytes cannot be expressed |
| 12 | **Strong and weak protectors.** Two forms, placed as in Stacked Borrows. I did not check which pointer gets which. | no |
| 13 | **What counts as an access.** The same places as in Stacked Borrows, according to the note. I did not check whether and how deallocation counts. | reads and writes only |
| 14 | **Integer-to-pointer casts.** Experimental in Miri (`-Zmiri-permissive-provenance`), semantics not fixed. | no |
| 15 | **Not rules.** Miri's tag garbage collection and its skipping of nodes are optimisations with no effect on the verdict. Data races are a separate check. | n/a |

The unprotected transitions (rule 7), one step of one tag on one byte:

```text
               own read     own write      foreign read    foreign write
Reserved       Reserved     Active         Reserved        Disabled
Active         Active       Active         Frozen          Disabled
Frozen         Frozen       UB             Frozen          Disabled
Disabled       UB           UB             Disabled        Disabled
ReservedIM     ReservedIM   Active         ReservedIM      ReservedIM
Cell           Cell         Cell           Cell            Cell
```

So the coverage is partial: rules 1, 2 (without calls), 3, 5, 6 and the four-state part
of 7, on programs with `&mut`, raw pointers, one allocation and no calls. Everything
that involves a function boundary (9, 10, 12), interior mutability (8), bytes outside
the type's range (11), shared references in the Lean tool (4) and deallocation (13) is
missing.

One open point in the rules themselves: the note says there is work to make `&mut`
writable from creation as an option
([unsafe-code-guidelines#584](https://github.com/rust-lang/unsafe-code-guidelines/issues/584)).
That is the "strict table" of the design doc.

## 3. What travels between the state machines

Not only kills. Every access is delivered to every tag of the allocation, as own or as
foreign, and each tag takes a step. Four effects come out of that:

| Message | Effect on the receiver | Direction in the tree |
|---|---|---|
| own read | a check: UB if `Disabled` | to the accessed tag and up to its ancestors |
| own write | a check, and activation: `Reserved` becomes `Active` | same |
| foreign read | freeze: `Active` becomes `Frozen` | to everyone else: descendants, siblings, cousins |
| foreign write | kill: becomes `Disabled` | same |

So a child's write changes its ancestors (it activates them), and a read can demote. The
"kill relation" is one column of this. What the analysis has to know between two
borrows is the full answer to: *does y see an access through x as own, as foreign, or
not at all?* The kill relation is the set of pairs where the answer is foreign.

With the rules we do not cover there are more messages: the implicit read at function
entry, the implicit read or write at protector end, and the conflicted flag.

## 4. Retags and two-phase borrows

**Retags.** rustc can print where it would insert them (`-Zmir-emit-retag`), and
`progs.mir` is generated that way. In the cursor loop, `cur = &mut *cur` becomes three
tag creations per iteration, and Miri's tree shows the same three:

```text
_11 = &mut (*_3);      new tag, child of the previous cursor
_10 = &mut (*_11);     new tag, child of _11's
_3 = move _10;
Retag(_3);             new tag, child of _10's; _3 now carries it
```

The tool treats `Retag(v)` like a reborrow of `v` into itself: a read through `v`'s
borrow, a new borrow below it, and `v` re-pointed. Function-entry retags and their
protectors are not handled.

**Two-phase borrows.** Tree Borrows does not distinguish them: every `&mut` starts
`Reserved`, which tolerates foreign reads, and becomes `Active` at its first own write.
A foreign write during the reservation still kills it. Program P1 shows it, as computed:

```text
_2 = &mut (*_3);         a: {Res}
_4 = copy _1;            a read through the owner, foreign for a: a stays {Res}
(*_2) = const 2_u32;     own write: a: {Act}       no alarm; Miri accepts and shows Res, Res, Act
```

## 5. Data structures

### Concrete model

```text
Mach     site, index (iteration that created it), lender (another Mach or the owner),
         span [lo, hi) of locations, one permission per location of the span
Handle   which Mach a pointer acts through (or the owner), and which locations it designates
C        the machines, pointer variable -> Handle, array slot -> Handle, the loop counter
```

An access through a handle steps every machine on every location of the handle: own if
the machine is the handle's machine or one of its lenders up the chain, foreign
otherwise, nothing if the machine does not cover that location.

### Abstract state

```text
ones     borrow created outside a loop  ->  its lender, and the SET of permissions it may have
fams     family  ->  Fam
vars     pointer variable  ->  the owner (at a location) | a single borrow | member (counter + c) of a family
arrs     array  ->  family            slot k holds a pointer to member k
counter  an interval [lo, hi] for the counter of the current loop

Fam      cuts, sets    segments of the index range. Boundaries are "counter + constant".
                       Each segment has a set of permissions; the empty set means "no such member".
         kind          who member k borrowed from:
                         undet           only from the root so far
                         chain (s', d)   from member k+d of family s' (d ≤ 0); from the root when k+d < 0
                         fan             always from the root
         root          the lender that is not a family member (the owner, or a single borrow)
         byIndex       member k covers location k only (otherwise every member covers the same locations)
         size          once its loop is over: the members are exactly the indices [0, size)
```

A *family* is the set of borrows one MIR statement creates in a loop, indexed by the
iteration. A concrete state is described by an abstract one when the counter is in the
interval, every single borrow's permission is in its set, every member `k`'s permission
is in the set of the segment that contains `k - counter`, and every variable points
where the abstract state says. That is exactly what the tool checks after each
statement (`covered`).

## 6. Operations

| Operation | What it does |
|---|---|
| **access** (read or write through a target) | Find the ancestors of the target from the shapes. Each single borrow: own if it is an ancestor, else foreign; replace its set by the image under the table. Each family: split its segments at the accessed index, decide own / foreign / not affected per piece, replace the set of each affected piece by its image. **Alarm** if an own access may meet a permission that forbids it. |
| **create** (`&mut`, `Retag`) | A read access through the lender. Outside a loop: a new single borrow `{Res}`. In a loop: the member at index `counter` goes from "no such member" to `{Res}`, and the shape of the family is recorded, or checked against what earlier iterations recorded. A mismatch stops the analysis. |
| **copy, raw pointer, `p.add(i)`** | Only `vars` changes. No borrow is created. |
| **store, load** | Bind an array to a family; reading slot `counter` gives a pointer to member `counter`. |
| **counter += d** | Shift every boundary and every "counter + c" by `-d`, so each still names the same index. |
| **new counter** | Re-express boundaries relative to it. The previous loop's family is closed: its size is where "no such member" began. |
| **guard** (the only meet) | Intersect the counter interval with the loop condition. Segments that then contain no index are dropped. There is no meet on permission sets and no backward step. |
| **join** | Interval hull of the counters. For each family: refine both sides to the union of their boundaries, then union the sets segment by segment; a segment that is empty on one side contributes nothing. Shapes must agree (`undet` joins with anything compatible). A variable is kept only if both sides agree on it. |
| **widening** | A counter bound that grows goes to infinity (or 0 below). A segment boundary that the previous loop-head state did not have is removed by merging its two segments. |
| **loop** | The first iteration is analysed apart. Then the loop-head state is joined with the result of the body twice, widened after that, until it does not change. One more pass without widening tightens the counter, and is kept only if the result is still closed under the body. |

The permission component needs no widening: there are four permissions.

## 7. How the kill relation is held

It is not stored as a matrix. It is derived, when needed, from the shape of the
families. To classify an access through member `a` of family `s`, the tool follows the
lender links from `(s, a)`:

- a `chain` link leads to another member; when the walk comes back to a family it has
  already visited one index lower, every family on that cycle gets a threshold: its
  members of index `≤ a + c` are ancestors;
- a `fan` or `undet` family stops the walk: only the members visited are ancestors;
- the roots of the families visited, and their own lenders, are ancestors too.

Everything else sees the access as foreign, or not at all when `byIndex` says it covers
another location. For the chain of `stack_reverse` this gives, for any number of
iterations:

```text
access through s[a], seen by s[k]:    k ≤ a: own        k > a: foreign
```

and for the cursor loop, with its three families per iteration (`out/render.txt`):

```text
access through t11[a], seen by t10[k]:   k < a: own    k = a: foreign    k > a: foreign
access through cur[a], seen by t11[k]:   k < a: own    k = a: own        k > a: foreign
```

The shape is established the way an invariant is: every creation in the loop either
records it or must match it.

## 8. What was checked, and what was not

Run `evidence/cve/render/gen.sh`. Results of the last run:

| Check | Result |
|---|---|
| Concrete model against Miri | identical permissions at all 31 points where Miri printed its tree (158 lines), and a violation at the same statement in the 3 programs Miri rejects |
| Every concrete state inside the abstract state at the same statement | all of them: 7 programs, unknown loop bound run for 0 to 6 iterations, array lengths 1 to 6 (`out/check.txt`) |
| Abstract relation against the concrete one | equal on every pair at the marked point of each program, e.g. 110 of 110 for the cursor loop |
| Verdicts | no alarm on the 4 programs Miri accepts; an alarm at Miri's statement on the 3 it rejects |

Not checked, or weak:

- No proof. The coverage check is a test on a few sizes.
- The MIR-to-event table (`specs` in `Render.lean`) is written by hand. The tool checks
  that every entry matches exactly one MIR statement and that all blocks are used, not
  that the event is the right reading of the statement.
- The fan's disjointness is assumed from `p.add(i)`: the tool takes "location =
  counter" as given. There is no offset reasoning.
- Loops are simple: one counter, constant step, no nesting, no branches in the body.
- No false alarm has been observed, on 7 programs. That says little about precision.
