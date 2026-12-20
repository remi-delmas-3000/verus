# Re-checking aliasing in Verus: instrumentation, why watching one loan is sound, and loop invariants

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

Status: design note backed by hand-instrumented experiments, a generator prototype, Lean
proofs and tests against Miri and rustc. The numbers in Section 9 describe these experiments. Subsequent compiler work covers tracked ownership and retained borrows. [Current implementation design](IMPLEMENTATION-DESIGN.md)

## 1. What this note answers

Verus verifies safe Rust with a model in which memory does not appear. A `&T` is the
value it points to. A `&mut T` is a pair: the current value and the value the place will
have when the borrow ends (a prophecy). When the borrow ends Verus *assumes* that the two
are equal, and it has already replaced the owner's value by the prophecy at the borrow.
This model is right only if no one else reads or writes the place while the `&mut` is in
use, and if no one writes it while a `&` is in use. Verus does not check that. It trusts
rustc's borrow checker.

The goal is to remove that trust: have Verus check the property itself, before each
assumption that depends on it, in a way that also extends to raw pointers and to the Tree
Borrows rules.

The three questions of this note:

| Question | Short answer | Section |
|---|---|---|
| What does the instrumentation pass insert? | One ghost check per borrow, read, write, scope end and function return; a contract on every function, derived from its signature; a name for every loan | 3, 4 |
| Why is it sound to watch one arbitrary loan at one arbitrary location instead of tracking all of them? | Tree Borrows decides each access by looking at one loan at one location at a time, and what happens to that loan depends only on whether each access comes from below it. Proved in Lean for the tree model | 5 |
| What must loop invariants say, and how are they written? | Per pointer that is still used later: "it is still usable". Per borrow site in the loop: "names of later iterations are unused". The clauses can be read off the loop body and the later uses, except the ranges of pointers the loop reassigns | 6 |

What is established and what is not:

| Claim | Status |
|---|---|
| Tree rejects a run exactly when the monitor of some (loan, location) rejects it | Proved in Lean (`WL.reduction`, `WL.named_reduction`) |
| The same with protectors, watching a second name | Proved in Lean (`WLP.reduction`, `WLP.reduction_at`) |
| A run accepted by the safe-code checks is accepted by Tree Borrows with protectors | Proved in Lean for a model (`c1`), after two corrections found by testing. The model agrees with Miri on 2,888 generated programs |
| A run accepted by the safe-code checks has the same reads in Verus's value model and in a heap | Proved in Lean for the smallest case (`c2_depth1`). Tested beyond it: 0 violations in about 88 million accepted programs, after two more corrections found by testing |
| The safe-code checks do not reject safe Rust | Tested: 0 of 32,316 generated programs that rustc accepts are rejected |
| The checks and invariants can be written on real Verus programs | 72 functions by hand: 54 verify, 18 fail where they should, none of the 54 proofs is vacuous. Includes a slice cursor and a linked-list cursor |
| The events, contracts and invariant clauses can be generated | A Lean prototype regenerates 48 of those functions from the program and its functional annotations; 4 range hints |
| The instrumentation can be inserted by the Verus compiler | Not tried |

## 2. Background in one page

**Tree Borrows.** Each allocation has a tree of loans. A new reference is a child of the
reference it was created from. At each location each loan has a permission:
`Reserved`, `Active`, `Frozen`, `Disabled`. An access through a pointer is *own* for the
loans on the path from the root to that pointer, and *foreign* for all others. Own and
foreign accesses move the permission; some moves are undefined behaviour (UB).

**The watched loan.** Instead of the tree, the ghost state holds the state of one loan
`w` at one location `l`. Each pointer carries one bit, `under`: "is `w` on my path". The
bit is set when the pointer is created and never changes. `w` and `l` are ghost
parameters with no constraint, so a function that verifies has passed the check for
every loan at every location.

**Two modes.** They differ in the permission table only.

| | Mode S (safe code, this note) | Mode TB (unsafe code) |
|---|---|---|
| Purpose | justify Verus's value model | prove absence of Tree Borrows UB |
| `&mut` at creation | `Active` (a read of the owner already conflicts) | `Reserved` |
| Two-phase `&mut` | `Reserved` | `Reserved` |
| Function arguments | checks at return, contract | protectors, second watched name `t` |
| Raw pointers | not present | share the loan of the reference they come from |
| Evidence | `evidence/tbmon/verus_safe/`, `lean_safe/` | `evidence/tbmon/verus/`, `lean/` |

Mode S is stricter than Tree Borrows: it rejects a write through a `&mut` after the place
was read through another path, which Tree Borrows accepts while the `&mut` is still
`Reserved`. That strictness is needed. The smallest program where the value model is
wrong and Tree Borrows is satisfied is:

```rust
let a = &mut x;     // Verus: x is now the prophecy of a
let r = x;          // Verus reads the prophecy; the memory holds the old value
*a = 1;             // Tree Borrows: a goes from Reserved to Active, no UB
```

## 3. The ghost state and the events

All of this is ordinary Verus ghost code. The library is
`evidence/tbmon/verus_safe/tbs.rs` (302 lines).

```rust
struct Loan { frame: int, site: int, i: int, j: int }   // a name: call frame, borrow site, loop indices
enum   Perm { Res, Act, Frz }
enum   W    { NotYet, Open(Perm), Ended }

struct Mon { w: Loan, l: int, ws: W, frames: int }       // the monitor: watched loan, location, its state
struct Ptr { under: bool, lo: int, hi: int }             // carried by each reference: the bit and the locations
```

What an access does to the watched state, when it covers `l`:

| Access | From below `w` (`under`) | From elsewhere |
|---|---|---|
| read | allowed unless `Ended`; no change | `Act` becomes `Frz`; otherwise no change |
| write | allowed unless `Ended` or `Frz`; state becomes `Act` (a `Res` loan becomes `Act` on its whole place) | an open loan becomes `Ended` |

The events:

| Event | Check | Effect |
|---|---|---|
| `alloc(name, lo, hi)` | `name` unused | if `name == w`: `ws = Open(Act)` |
| `at(p, lo, hi)` | new range inside the range of `p` | none; gives the pointer of a field or element |
| `read(p)` | read allowed | table above |
| `write(p)` | write allowed | table above |
| `borrow_mut(p, name)` | read through `p` allowed, `name` unused | if `name == w`: `ws = Open(Act)`; otherwise a read through `p`. New pointer: `under = p.under \|\| name == w` |
| `borrow_two_phase(p, name)` | same | same with `Open(Res)` |
| `borrow_shr(p, name)` | same | same with `Open(Frz)` |
| `kill(p)` | write allowed | every loan that exists at these locations is `Ended` |
| `resolve(p)` | write allowed | none |
| `resolve_shr(p)` | read allowed | none |
| `new_frame()` | | `frames += 1`; returns the frame number for loan names |

`name` is compared with `w` only when a loan is created. Everywhere else the monitor
works on the bit.


Two rules complete the table. A write through a pointer below `w` makes a `Res` loan
`Act` at every location of its place, not only at the written ones. And a place reached
through a `&mut` stored in memory (`*c.r`) has two pointers: the stored reference's own,
and the cell `c.r` that holds it. A read of `*c.r` reads the cell. A write to `*c.r`, or
a `&mut` borrow of it, also writes the cell, because it changes the value of `c`.
## 4. The instrumentation pass

### 4.1 What is inserted

| Source construct | Inserted |
|---|---|
| function entry | `let f = new_frame()`. For each reference parameter `x` with ghost pointer `px`: `let q = borrow_mut(px, (f, k))` or `borrow_shr`. The body uses `q` |
| `let mut x = ..` | `alloc((f, site), lo, hi)` |
| place expression `x.a`, `v[i]` | `at(p, lo, hi)` |
| read of a place | `read(p)` |
| assignment to a place | `write(p)` |
| `&mut place` | `borrow_mut(p, (f, site, i, j))` |
| `&mut place` as a two-phase borrow (`v.push(v.len())`) | `borrow_two_phase` |
| `&place` | `borrow_shr` |
| local leaves scope, `Box` dropped | `kill(p)` |
| function return | `resolve(q)` for each `&mut` parameter, `resolve_shr(q)` for each `&` parameter, on every return path |
| loop | a ghost counter if the loop has none; used in loan names |
| call `g(a, b)` | nothing at the call itself: the arguments were borrowed by the events above, and the contract of `g` does the rest |

`resolve` is the check that goes with Verus's assumption "the current value of this
`&mut` is the value of the memory". It is a check only: it does not change the state.

The pass also threads two things through the program: the monitor (one implicit ghost
argument, in and out, on every function) and one `Ptr` beside every reference, including
references returned, stored in an `Option`, or stored in a struct field.

### 4.2 The contract of a function, from its signature

For `fn g(a: &mut A, b: &B, c: &mut C) -> R`:

```rust
requires
    wf(mon),
    arg_mut(mon, pa), arg_shr(mon, pb), arg_mut(mon, pc),   // each argument is usable
    disjoint(pa, pb), disjoint(pa, pc), disjoint(pc, pb),   // a &mut argument overlaps no other argument
ensures
    call_post(old(mon), mon,
        ow(pa) || ow(pc),             // some &mut argument is below w and covers l
        fo(pa) || fo(pb) || fo(pc),   // some argument is not below w and covers l
        fo(pa) || fo(pc)),            // some &mut argument is not below w and covers l
    ret_mut(old(mon), mon, pa, pr),   // only if g returns a &mut derived from a
    pa.lo <= pr.lo && pr.hi <= pa.hi,  // and the result is inside a
```

`call_post` says what the call may have done to the watched loan. If the loan existed
before the call, its state moved as some sequence of reads and writes through the
arguments could move it (`may`). If it was created inside the call, the caller learns
nothing about it except through `ret_mut`: a returned reference that is below it is
usable.

The contract does not depend on the body. I first wrote tighter contracts for the five
callees that return a reference; replacing them by the form above changed no verdict.

A callee is verified once against this contract, for every `w` and `l`. A caller uses
the contract and never looks inside. This is the usual modular reasoning of Verus; the
monitor is one more piece of state.

### 4.3 A complete example

Source:

```rust
fn incr(y: &mut u32) { *y += 1; }

fn bump_n(n: u32) -> u32 {
    let mut x = 0;
    let mut i = 0;
    while i < n { incr(&mut x); i += 1; }
    x
}
```

Instrumented (from `calls_safe.rs`; lines marked `+` are inserted, the rest is the
program and its functional proof):

```rust
fn incr(y: &mut u32, py: Ptr, Tracked(mon): Tracked<&mut Mon>)                  // +
    requires
        *old(y) < u32::MAX,
        wf(*old(mon)),                                                           // +
        arg_mut(*old(mon), py),                                                  // +
    ensures
        *final(y) == *old(y) + 1,
        call_post(*old(mon), *final(mon), ow(*old(mon), py), fo(*old(mon), py), fo(*old(mon), py)),  // +
{
    let f = new_frame(Tracked(mon));                                             // +
    let q = borrow_mut(&py, Ghost(ln(f@, 0, 0, 0)), Tracked(mon));               // + the parameter y
    read(&q, Tracked(mon));                                                      // +
    write(&q, Tracked(mon));                                                     // +
    *y += 1;
    resolve(&q, Tracked(mon));                                                   // +
}

fn bump_n(n: u32, Ghost(w): Ghost<Loan>, Ghost(l): Ghost<int>) -> (r: u32)
    ensures r == n,
{
    let tracked mut mon = mon_new(w, l);                                         // +
    let mut x: u32 = 0;
    let px = alloc(Ghost(ln(0, 0, 0, 0)), Ghost(0), Ghost(1), Tracked(&mut mon)); // +
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            x == i,
            mon.w == w, mon.l == l, mon.frames >= 1, wf(mon),                    // + always the same
            arg_mut(mon, px),                                                    // + x is still usable
            w.frame == 0 && w.site == 1 && w.i >= i ==> mon.ws is NotYet,        // + later names are unused
        decreases n - i,
    {
        let pa = borrow_mut(&px, Ghost(ln(0, 1, i as int, 0)), Tracked(&mut mon)); // + &mut x
        incr(&mut x, pa, Tracked(&mut mon));
        i += 1;
    }
    read(&px, Tracked(&mut mon));                                                // +
    x
}
```

### 4.4 Loan names

A loan is named (frame, site, outer loop index, inner loop index). The frame number is
the value of a counter when the function body starts, so two activations of a function,
including recursive ones, never share a name. The site is the position of the borrow in
the function. Two loans created at the same site in the same frame differ by their loop
indices.

Each creation checks that the name is unused (`fresh_ok`). In a compiler the names are
unique by construction, and the check is still worth keeping: it costs one clause per
borrow site in a loop invariant, and it is what makes "the names are unique" a proved
fact instead of a trusted one (`named_reduction`, Section 5).

### 4.5 Where this goes in Verus

I have not tried it. From reading the Verus source at commit b7ad556:

| Need | Existing hook |
|---|---|
| events at borrows, reads, writes | places are explicit in VIR (`PlaceX`, `ExprX::BorrowMut`, `TwoPhaseBorrowMut`, `ReadPlace`, `Assign`); place preconditions are generated in `vir/src/place_preconditions.rs` |
| `kill` at scope end and drop | the resolution analysis already builds a control-flow graph with drops (`vir/src/resolution_inference.rs`) |
| `resolve` | where that analysis places the resolution of a `&mut`; the experiments only place it at function return |
| the monitor as implicit state | invariant masks are an existing case of implicit state checked at calls |
| the `Ptr` of a `&mut` | two more projections on the SMT sort of `&mut` |
| the `Ptr` of a `&` | no carrier today: `&T` is encoded as `T`. This is the largest cost |

### 4.6 A generator prototype

`evidence/tbmon/gen_safe/Gen.lean` (about 1,200 lines of Lean) does the pass of this
section on programs written as Lean data. Its input is the program, the functional
contracts and invariants as strings, and one range hint per cursor loop. It has no way
to mention the monitor. It works in three steps: walk the body and emit the events;
run two dataflow analyses on the result (which ghost pointers are used later and how
strongly, and which pointer is derived from which); print the Verus function with its
contract and invariant clauses.

Result: 48 of the hand-written functions are regenerated and pass the same checker
(43 verify, 5 fail at the same event as by hand). 16 mutants with an aliasing error
that rustc accepts are all rejected at a monitor check. Four hints were needed, all the
range of the slice cursor.

The generator found three places where the rules of this note were incomplete; they
are now in Sections 4.2 and 6.1:

- a borrow site after a loop needs its own "name unused" clause in that loop;
- a narrowed pointer needs "it stays inside the pointer it is derived from";
- the contract of a function that returns a reference must bound the result's range.
  From the signature alone the bound is "inside the argument it derives from", which is
  less precise than the hand-written "it is field `a`".

## 5. Why watching one loan at one location is sound

"Sound" here means: if every instrumented function verifies, no execution of the program
breaks the aliasing rules. The argument has five steps. Steps 1 to 3 are proved, step 4
is ordinary program logic, step 5 is tested.

### Step 1. The tree's verdict is a conjunction of independent checks

When an access happens, the tree model updates every loan at every accessed location and
rejects if any of them makes a forbidden move. Two facts make this decomposable:

- the move of loan `w` at location `l` depends only on the kind of access, on the
  current permission of `w` at `l`, and on whether the access is own or foreign for `w`;
- own or foreign is a fixed property of the accessing pointer: it is own exactly when
  `w` is on the pointer's path, and paths never change.

So the history of `w` at `l` can be computed without knowing anything about the other
loans, as long as each pointer remembers one bit. That computation is the monitor.

`evidence/tbmon/lean/WatchedLoan.lean` defines both machines, for any permission table
of this shape, with ranges, `&mut` (Reserved or Active at creation), `&`, raw pointers
and the end of an owner, and proves:

| Theorem | Statement |
|---|---|
| `WL.exact` | if the tree accepts a run, then for every `(w, l)` the monitor accepts it, and ends with exactly the tree's permission of `w` at `l` and exactly the tree's ancestor bits |
| `WL.reduction` | the tree rejects a run if and only if the monitor of some `(w, l)` rejects it |

`resolve` is not an event of the Lean model. It asks "would a write through this pointer
be accepted now", so the theorem applies to the run extended by that write.

### Step 2. Program-chosen names

In step 1 the k-th loan is called k. Invariants need names that say where a loan was
created. `Named.lean` lets the program choose names with any function and adds the
`fresh_ok` check. `named_reduction`: every named monitor accepts a run if and only if
the tree accepts it and the names are pairwise different.

### Step 3. Protectors (mode TB only)

With protectors the independence of step 1 breaks at one rule: when a protected argument
is released, the tree performs one more access whose kind depends on what was done
through that argument. The monitor then watches a second arbitrary name `t`, a protected
loan, and keeps a summary of the accesses made through it. `ProtReduction.lean` proves
`WLP.reduction` (tree rejects if and only if the monitor of some `(w, t, l)` rejects)
and `WLP.reduction_at` (they stop at the same event). Mode S does not use protectors
(Section 7).

### Step 4. From "every monitor accepts every run" to "every function verifies"

`w` and `l` are ghost parameters with no precondition. Verus proves each function for
all their values. The monitor is ordinary ghost state, its events are ordinary ghost
functions with preconditions, and callees are used through contracts they were verified
against. So if all functions verify, then on every execution, for every `(w, l)`, every
event precondition holds: every monitor accepts. By steps 1 and 2 the tree accepts.

The word "demonic" means only this: the choice of `(w, l)` is made by an adversary, and
the proof has to work for every choice. No search over loans happens at verification
time. The universal quantification of a ghost parameter does it.

What this step trusts:

- the events are placed where the program really borrows, reads and writes;
- each reference is paired with the right `Ptr`. In the experiments I pair them by hand
  and nothing enforces it;
- the contracts given to functions without a verified body (`Vec::push`,
  `split_at_mut`) are right.

### Step 5. From "the tree accepts" to what we want

Two claims connect the mode S tree to the two properties of interest
(`evidence/tbmon/lean_safe/`).

**C1. A run that mode S accepts is accepted by Tree Borrows with protectors.** So mode S
also proves the absence of Tree Borrows UB for safe code.

The first version of mode S failed this, in a test: 3,616 of 72,000 random runs were
accepted by mode S and rejected by Tree Borrows. Two corrections remove every
counterexample:

| Correction | Smallest run it removes |
|---|---|
| at return, check that each `&` parameter can still be read (`resolve_shr`) | `call(t1 := &root); write root; return` |
| a pointer is never used outside the range it was created for (`at` only narrows) | `call(t1 := &mut root[0]); write t1[1]; read root[1]; return` |

With both, C1 is **proved** in Lean (`proof_c1/Proof.lean`, `theorem c1`), for every
run in which all calls have returned, any number of locations and any call depth. The
hypothesis "all calls have returned" is needed: the two sides do not reject at the same
event (Tree Borrows rejects a forbidden access inside the call, mode S rejects at the
return).

The Tree Borrows side of that proof is a Lean model. It agrees with **Miri** on 2,888
generated programs: same verdict, and the same rejected event on the 1,385 rejected
ones (`miri_safe/`). All 1,291 runs that mode S accepts are accepted by Miri; of the
1,600 runs that the first version accepted, Miri rejects 200.

**C2. In a run that mode S accepts, every read gives the same value in Verus's value
model and in a heap.** This is the property that justifies the heapless encoding.

Proved for the smallest case (`proof_c2/Proof.lean`, `theorem c2_depth1`: one variable,
borrows taken from it directly, no call). Tested beyond it:

| Language | Accepted programs compared | Violations |
|---|---|---|
| reborrows, fields, calls, `kill` | 59,960 random; 1.27 million enumerated | 0 |
| a reference variable reassigned (a cursor) | 35,029 random; 26.5 million enumerated | 0 |
| two-phase borrows | 46,971 random; 32.6 million enumerated | 0, after the correction below |
| a `&mut` stored in a struct | 61,074 random; 27.4 million enumerated | 0, after the correction below |

The last two rows needed a correction each, found by the test:

| Case | Smallest program where the value model was wrong | Correction |
|---|---|---|
| two-phase borrow of a place with two fields | `a = &two-phase mut x; (*a).f0 = 1; r = x.f1; (*a).f1 = 2` | the first write makes the borrow exclusive on its whole place |
| a `&mut` stored in a struct | `a = &mut x; c.r = a; s = &c; *c.r = 1; r = *(*s).r` | a write, or a `&mut` borrow, through the stored reference is a write of the cell that holds it |

Both are in `tbs.rs` and in the generator. Both programs are rejected by rustc.

The same harness shows what each choice of mode S is for:

| Variation | Result |
|---|---|
| `&mut` starts `Reserved` instead of `Active` | C2 fails: `a = &mut x; r = x; *a = 1` |
| the prophecy of a two-phase borrow is taken at the borrow, not at its first write | C2 fails, same program |
| no `resolve` check at return | C2 still holds; C1 fails |

**No false alarm found.** Mode S accepts each of 32,316 generated safe programs that
rustc accepts (`false_alarms/`); a deliberately strict variant rejects 3,109 of them, so
the comparison can see one. Mode S also accepts 3,107 programs that rustc rejects: a
reference that is only read after its place was read through another path.

### The order of checks and assumptions

In an integration, the monitor's checks and Verus's value-model assumptions live in the
same proof. A check that comes after a false assumption proves nothing. Mode S places
each check before the step it justifies: the read check of a borrow before the owner's
value is replaced by the prophecy, `resolve` before the equation between current and
final value. C2 is the test that this placement is enough on straight-line programs. It
is not a proof, and the experiments do not test it inside Verus: there, rustc had
already accepted the program, except in the examples that go through the known rustc
hole (`expand_mut`), where the monitor rejects.

## 6. Loop invariants

### 6.1 What they must capture

The monitor is modified in the loop, so after the loop Verus knows about it only what
the invariant says. The checks that come later are of two kinds: "this pointer can be
read or written", and "this name is unused". The invariant has to keep enough to prove
those, and nothing else. In particular it says nothing about loans created in the loop
whose pointers are no longer used.

| Clause | When | Derived from |
|---|---|---|
| `mon.w == w`, `mon.l == l`, `mon.frames` bound, `wf(mon)` | always | fixed text |
| `arg_mut(mon, p)` or `arg_shr(mon, p)` | for each pointer `p` used in the body or after the loop | liveness at the loop head. `arg_mut` if any later use is a write, a `&mut` borrow or argument, or the check at return; otherwise `arg_shr` |
| `site == s && i >= counter ==> ws is NotYet` | for each borrow site `s` in the body | the list of borrow sites. In a nested loop the comparison is on (i, j) in lexicographic order |
| `q.under ==> p.under` | when the loop reassigns `p`, `p` is derived from `q`, and both are live | the borrow chain in the body |
| `w older than this frame && p.under ==> q.under` | same, in a function that has reference parameters | same chain |
| `w older than this frame ==> may(m0.ws, mon.ws, ..)` | in a function that has reference parameters | the signature; same arguments as in `call_post` |
| `q.lo <= p.lo && p.hi <= q.hi` | when the loop reassigns `p` to a narrower part of what `q` covers | the borrow chain |
| `site == s ==> ws is NotYet` | for each borrow site `s` after the loop, in the same function | the list of borrow sites |
| range of `p`: `p.lo == .. && p.hi == ..` | when the loop reassigns `p` | **not derived**: it is arithmetic over the loop counter |

`arg_mut(mon, p)` reads: if `p` covers `l` and is below `w`, then `w` exists and is
neither `Ended` nor `Frz`. This one sentence is the whole "kill relation" restricted to
what `p` needs.

All loops are verified with `#[verifier::loop_isolation(false)]`, so facts about
pointers the loop does not reassign (their bit, their range) are kept without a clause.

### 6.2 Evidence that these clauses are the right ones

`evidence/tbmon/verus_safe/infer_safe.rs` takes four loops. For each, one version has
the clauses of the table and verifies; another has one clause removed or weakened, on
the same program, and fails at the place the table predicts.

| Loop | Clauses beyond the fixed ones | Version that fails |
|---|---|---|
| cursor over a slice in a caller, nothing used after | cursor usable, its range, later names | |
| same, owner read after the loop | plus `arg_shr(owner)` and `owner.under ==> cursor.under` | without the two: the read after the loop fails |
| same cursor in a callee | plus `arg_mut(param)`, both directions between parameter and cursor, `may` | without the relation: "the parameter is usable" is not kept |
| `r = &mut a` or `r = &mut b` chosen in the loop, `*r` written after | `r`, `a`, `b` usable; `r` has the range of `a` with `a` above it, or of `b` with `b` above it | without the clause on `r`: the write after the loop fails |
| a `&x` and `x` both only read in the loop, `x` written after | `arg_shr(s)`, `arg_mut(x)` | with `arg_shr(x)`: the write after the loop fails |

The cursor is the case that an automatic loop-head invariant handles badly, because the
reference at the loop head is a different loan in each iteration. Here the invariant
does not name that loan. It says the cursor is usable and how it relates to the pointers
it was derived from:

```rust
// clear_anc in infer_safe.rs
// fn clear(v: &mut [u32]) { let mut s = v; while s.len() > 0 { let (a, b) = s.split_at_mut(1); a[0] = 0; s = b; } }
invariant
    0 <= i <= n, s@.len() == n - i,                       // functional
    mon.w == m0.w, mon.l == m0.l, mon.frames == m0.frames + 1, wf(*mon),
    ps.lo@ == pv.lo@ + i, ps.hi@ == pv.hi@,               // range of the cursor: written by hand
    arg_mut(*mon, ps),                                    // the cursor is usable
    arg_mut(*mon, q),                                     // the parameter is checked at return
    q.under@ ==> ps.under@,                               // the parameter is above the cursor
    m0.w.frame < m0.frames && ps.under@ ==> q.under@,     // and no older loan is in between
    m0.w.frame == f@ && 1 <= m0.w.site <= 3 && m0.w.i >= i ==> mon.ws is NotYet,
    m0.w.frame < m0.frames ==> may(m0.ws, mon.ws, ow(m0, pv), fo(m0, pv), fo(m0, pv)),
```

This verifies for a slice of any length.

### 6.3 How to write or generate them

1. Compute the pointers live at the loop head. This is the liveness the borrow checker
   already computes; here its result is a proposal that Verus then checks, not a fact
   that is trusted.
2. For each, find the strongest later use and emit `arg_mut` or `arg_shr`.
3. List the borrow sites of the body and emit one "later names" clause for each.
4. For each pointer variable assigned in the body, follow the borrows back to the
   pointers it can come from. Emit the relation to each one that is live. If there are
   several sources, emit a disjunction with one case per source.
5. In a function with reference parameters, emit the `may` clause.
6. Ask for the ranges of reassigned pointers, or take them from an abstract interpreter
   or from the functional invariant (in `clear`, the range has the length of the slice).

A wrong or missing clause cannot make the result unsound. The invariant is checked like
any other; the only risk is a verification failure.

### 6.4 Comparison with Kani's automatic invariant

Kani's `aliasing-core` branch tracks one nondeterministic byte and builds a borrow
invariant at loop heads automatically. Its stated limit is a reference carried from one
iteration to the next (`cur = &mut (*cur).next`): the tag at the loop head is unknown
and the check fails closed. The clauses above handle the carried slice cursor because
they describe the cursor by its relation to live pointers, not by its tag.

The linked-list cursor works the same way (`list_safe.rs`, `zero_all`):
`cur = &mut node.next` over a list of any length verifies, and a variant that writes
`node.next` through the previous cursor is rejected. The one new idea is how locations are
numbered. The cells reachable from the owner are numbered in the order a walk meets
them, so the part of the list after node `k` is an interval, and the invariant is the
one of the slice cursor with `2 * i` in place of `i`. The numbering is ghost: it does not
depend on addresses. For a tree or a graph it would not give intervals; that case is not
covered.

## 7. Function calls and protectors

**Mode S has no protectors.** A protector says: while the function runs, nothing else
touches the argument's place. For safe code the same is obtained with what is already
there:

- the callee can only reach memory through its parameters, and it is verified against
  `arg_mut`, `arg_shr` and `disjoint`;
- at return it checks that each parameter is still usable (`resolve`, `resolve_shr`);
- the caller gets `call_post`, which lists what the call may have done.

C1 (Section 5) is the test that this is at least as strict as protectors.

**Mode TB keeps protectors**, with the second watched name `t`
(`evidence/tbmon/verus/tbmon_calls.rs`, `lean/Protectors.lean`). The reduction theorem
for it is now proved (`ProtReduction.lean`, 1,233 lines, no `sorry`, standard axioms
only). Its two side conditions are about the bounded model: the watched location is one
of the `N` locations, and `N > 0`.

Shapes of calls covered in mode S, on real references:

| Shape | Function |
|---|---|
| `&mut` argument written | `incr`, `inc_a`, `inc_b` |
| two `&mut` arguments | `swap`, `pick` |
| `&` arguments, mixed `&mut` and `&` | `sum`, `add_to` |
| aliased arguments, rejected | `swap_aliased`, `add_self` |
| recursion | `count` |
| returns `&mut` to a field; through two calls; one of two arguments | `left`, `outer`, `pick` |
| returns `&`; returns `Option<&mut>` | `max_ref`, `find` |
| returned reference used after it was invalidated, rejected | `stale_left`, `stale_find` |
| callee with a loop; callee called in a loop; in nested loops | `fill`, `incr_all`, `bump`; `bump_n`, `left_loop`; `nested_bump` |
| two-phase borrow, and the same treated as ordinary, rejected | `push_len`, `push_len_not_two_phase` |
| reference stored in a struct field; used after invalidation, rejected | `tick`, `use_counter`; `stale_counter` |
| cursor over a slice of any length; stale cursor, rejected | `clear`; `clear_stale` |
| pointer used outside its range, rejected | `out_of_range` |
| local leaves its scope after the last use; before it, rejected | `scoped`; `dangling` |
| cursor over a linked list of any length; stale cursor, rejected | `zero_all`; `zero_all_stale` |
| two-phase borrow of a pair used field by field around a read of the owner, rejected | `two_phase_fields` |
| shared borrow of a struct used after a write through the `&mut` it stores, rejected | `stored_stale_shared` |
| reference and ghost pointer as one value, in arguments and results | `paired_safe.rs` |

## 8. How much has to be written

Lines in the six files, counted by `check.sh` (blank lines and comments excluded):

| File | Functions | Program and functional proof | Monitor events | Monitor contracts and invariants | Verus time |
|---|---|---|---|---|---|
| `calls_safe.rs` | 12 | 117 | 88 | 34 | 0.7 s |
| `more_safe.rs` | 19 | 189 | 139 | 78 | 1.0 s |
| `shapes_safe.rs` | 19 | 196 | 143 | 76 | 1.9 s |
| `infer_safe.rs` | 9 | 179 | 78 | 93 | 1.6 s |
| `list_safe.rs` | 3 | 70 | 22 | 35 | 1.0 s |
| `paired_safe.rs` | 10 | 102 | 64 | 31 | 0.7 s |

The event lines and the contract lines are determined by the program and the
signatures: a compiler would insert them. Of the invariant lines, only the ranges of
reassigned pointers needed thought (two lines in each cursor loop). Three things I got
wrong while writing them, each found by Verus as a failed invariant:

- a loan name has a loop index that can be negative for an arbitrary `w`; a clause that
  lists "the loans of earlier iterations" must say `0 <= w.i`;
- the same clause must fix the unused index (`w.j == 0`);
- in a callee, the relation between a cursor and the parameter needs both directions.

The first two went away when the exact list of loans was replaced by the relation of
Section 6 (`clear_anc` in `infer_safe.rs`; `clear` in `shapes_safe.rs` still has the list).

## 9. Evidence and how to re-run it

Toolchains: Verus 0.2026.08.02.b677dd5, Lean 4.29.0, rustc 1.93.0, Miri 0.1.0
(b90dc1e597 2026-03-04). Everything is under `evidence/tbmon/`.

| What | Command | Result |
|---|---|---|
| Mode S on real Verus programs, by hand | `verus_safe/run_all.sh` | 54 functions verify, 18 fail at their marked line, 54 of 54 vacuity controls rejected; `ALL PASS` |
| Generated instrumentation | `gen_safe/run.sh` (2 min) | 48 hand-written functions and 16 mutants regenerated; every file passes the same checker; `ALL PASS` |
| Reduction proofs (one loan, one location) | `lean/run.sh` | axioms of each theorem printed; `RESULT: PASS` |
| Mode S implies Tree Borrows with protectors: proof | `lean_safe/proof_c1/run.sh` (2 min) | `theorem c1`; no `sorry`; `ALL PASS` |
| Mode S implies the value model: proof of the smallest case | `lean_safe/proof_c2/run.sh` (2 min) | `theorem c2_depth1`; `ALL CHECKS PASSED` |
| Both implications, tested | `lean_safe/run.sh` (4 min), `--long` (13 min) | 59 result lines, same as `recorded_results.txt` |
| Value model with two-phase borrows, reassigned and stored references | `lean_safe/ext_c2/run.sh` (8 min) | 118 result lines, same as `recorded_results.txt` |
| Lean Tree Borrows model and mode S against Miri | `miri_safe/run.sh` (4 min) | 2,888 programs, 0 disagreements |
| False alarms against rustc | `false_alarms/run.sh` (2 min) | 32,316 programs accepted by rustc, 0 rejected by mode S |
| Mode TB corpus, with Miri verdicts | `run_all.sh` | `ALL PASS` |

A function "fails at its marked line" when its first error is on the line marked
`//~ UB`. The vacuity control adds the postcondition `false` to one function at a time
and requires Verus to reject it. Nine of the 72 hand-written functions have monitor
events only, with no program beside them (`push_len_not_two_phase`, `clear_stale`,
`out_of_range`, `scoped`, `dangling`, `two_phase_fields`, `stored_stale_shared`,
`pick_loop_weak`, `zero_all_stale`). The other
rejected functions are real programs: either they get past rustc through `expand` or
`expand_mut`, or (in `infer_safe.rs`) they are correct and their invariant is too weak on
purpose.

I re-ran each of these scripts myself after the sub-agent that wrote it finished.

## 10. What is not done

- **No compiler pass.** The generator is a Lean program that reads programs written as
  Lean data, in the Rust subset of the test files. It has no traits, generics, closures
  or general `match`, and it does not cover the linked-list cursor.
- **The value-model link is proved only for the smallest case** (one variable, borrows
  taken from it directly, no call). Reborrows, fields, calls, two-phase borrows and
  stored references are tested.
- **The Tree Borrows link is proved for the rules before the two last corrections**
  (whole-place activation, stored references). Both only make the checks stricter, so
  the proof should carry over; that is tested (no program accepted after and rejected
  before), not proved. The proof is about a restatement of the two machines whose
  equality with the executable model is tested on 81,423 runs.
- **False alarms were measured before those two corrections**, on programs where they
  make no difference (two-phase borrows of one location, no stored references).
- **Stored references are covered for one shape**: a struct holding one `&mut` to an
  integer. Collections of references (`Vec<&mut T>`) were not tried.
- **The pairing of a reference and its ghost pointer** holds by how the generator is
  written, and by a wrapper type in `paired_safe.rs`. Nothing checks it.
- **`&T` has no carrier in Verus.** The prototype keeps the ghost pointer in a separate
  variable.
- **`resolve` is only placed at function return.** Verus also resolves a `&mut` local
  after its last use. The value-model tests found no need for a check there.
- **Trusted specifications.** `expand`, `expand_mut`, `split_at_mut`, `Vec::push` have
  hand-written monitor contracts.
- **Mode TB with raw pointers and mode S were not mixed** in one program.
- **Missing Tree Borrows rules**: interior mutability, weak protectors for `Box`,
  integer-to-pointer casts, data races.
- **Scale.** The largest file is 569 lines. Nothing shows how the extra clauses affect
  solver time in a large functional proof.
