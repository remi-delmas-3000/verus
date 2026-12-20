# A static analysis for Tree Borrows: typestate with aliasing

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

Design draft, December 2026. Nothing described here is implemented as an analyser yet.
Section 8 lists what has been measured with exploratory scripts and what has not. The
implementation is planned in Lean only (Section 10).

## 1. Why

Tree Borrows defines which Rust programs have undefined behaviour because of aliasing.
Today the tools that check it look at some executions, or need a proof per program:

| Tool | What it checks | Limit |
|---|---|---|
| Miri | the Tree Borrows rules, exactly | one execution at a time |
| [Soteria Rust](https://arxiv.org/html/2511.08729v5) | Tree Borrows by symbolic execution | explores paths; loops of unknown length are not summarised |
| [Anneal](https://github.com/google/anneal) | a Miri-aligned Tree Borrows model in a Lean verifier (experimental) | proofs are written per program |
| [Verified Polonius](https://arxiv.org/abs/2611.06319) | borrow checking as abstract interpretation, proved sound in Rocq | safe core only; the borrow checker's discipline, not Tree Borrows; no unsafe code |

We want an analysis that answers, for all executions of a MIR program: can a Tree
Borrows rule be violated? It may raise false alarms. It may not miss a violation.

Two uses motivate it:

- **Unsafe code.** Miri finds a violation only on the inputs a test happens to run.
- **Verifiers that trust the borrow checker.** Verus reasons about references as values
  and relies on rustc for aliasing. We showed that a known rustc hole lets Verus prove
  false results (`RUSTC-LIFETIME-HOLE.md`). A static check of the aliasing discipline
  that does not go through lifetimes would remove that trust, and could let such a
  verifier accept programs the borrow checker rejects.

We found no existing abstract interpretation for Tree Borrows. That is the result of a
short search, not of a survey.

## 2. Tree Borrows in one page

Each allocation has a tree of tags. A tag is created by a borrow and is a child of the
tag it was borrowed through. Each tag has a permission per location:

```text
Reserved   a &mut that has not been written through yet
Active     a &mut that has been written through
Frozen     a shared reference, or a &mut demoted by a read from elsewhere
Disabled   unusable
```

An access through a tag is an *own* access for that tag and its ancestors, and a
*foreign* access for every other tag.

```text
own read      : error if Disabled
own write     : error if Frozen or Disabled; otherwise the tag becomes Active
foreign read  : Active becomes Frozen
foreign write : the tag becomes Disabled
creating a borrow : a read through the lender, then a new tag (Reserved, or Frozen if shared)
```

What the rules guarantee to the compiler is non-interference: what a reference can
observe cannot be changed by pointers that are not derived from it. The authors prove in
Rocq that this justifies a set of optimisations
([paper page](https://plf.inf.ethz.ch/research/pldi25-tree-borrows.html)).

The paper calls the second state `Unique`. Miri's tree dump prints `Act`, and we write
`Active`.

### 2.1 How each pointer type enters the model

The rules above talk about tags. A tag belongs to a reference. Raw pointers do not get
one. This table follows the paper (its Sections 2.3, 2.4 and 3) and Jung's blog post.

| Rust pointer | New tag when created? | Starts as | What it may do |
|---|---|---|---|
| `&mut T` | yes, a child of the pointer it is created through | `Reserved` | read; a write makes it `Active` |
| `&T` | yes | `Frozen` | read only |
| `*mut T`, `*const T` | **no**: "the creation of a raw pointer is a no-op"; it inherits the tag of the reference it is created from | the state of that reference | whatever that reference may do |
| raw pointer taken directly from a local (`&raw mut x`) | no | the local's own tag | aliases freely with direct uses of the local |
| `&mut` to a type with interior mutability | yes | `ReservedIM`: like `Reserved`, but tolerates foreign writes | as `&mut T` |
| `&` to a type with interior mutability | no in the paper: treated like a raw pointer | | reads and writes |
| a reference passed as a function argument | yes, a fresh tag at function entry, marked *protected* until the function returns | as above | as above |

Consequences that matter for the analysis:

- **Raw pointers derived from one reference alias freely.** Accesses through them "can
  be arbitrarily interleaved", because the model sees one tag.
- **They die with their reference.** When the reference becomes `Disabled`, every raw
  pointer derived from it is unusable.
- **`*const` versus `*mut` makes no difference to aliasing.** What a raw pointer may do
  is decided by the reference it came from. A raw pointer derived from a `&T` cannot be
  used to write, whatever its type says.
- **A tag is not confined to the range of its type.** A new reference gets a state at
  every location of the allocation. In the paper's Example 10, `&mut v[0]` followed by a
  raw pointer cast and `.add(1)` may write the second element. Only the range given by
  the type receives the implicit read at creation.
- **Different references still exclude each other.** The model "still ensures that raw
  pointers derived from different mutable references are only used to mutate disjoint
  parts of memory".
- **Protectors strengthen the rules for function arguments.** While a tag is protected,
  an event that would make it `Disabled` is a violation at once, and so is a foreign
  read of a protected `Active` tag. A protected `Reserved` tag that has seen a foreign
  read can no longer be written through.

Not in the model of this draft: protectors, the interior-mutability states, and
integer-to-pointer casts. Raw pointers fit the model as described next, but the offset
reasoning they need is not designed yet (Section 4).

## 3. The idea

### 3.1 A network of state machines

Read the rules as typestate. Every borrow is a small state machine with a span of
storage. A program event (a read or write through one borrow) makes a set of machines
step together:

```text
machine (one per borrow)
    lender : the machine it borrowed from          -- the channel; the tag names it
    span   : the locations it covers
    state  : Reserved | Active | Frozen | Disabled, per location

event: a read or write delivered to machine m
    1. m takes an own transition and sends foreign to all its borrowers
    2. own travels up the channel to m's lender, and on up to the owner
    3. a machine that receives own from one borrower sends foreign to its other borrowers
    4. a machine that receives foreign passes it on to its borrowers
```

A pointer value in the program is a *handle*: an allocation, an offset, and the machine
it acts through. Creating a reference makes a new machine and a handle on it. Creating
a raw pointer makes only a new handle, on the machine of the reference it came from.
Pointer arithmetic changes a handle's offset and nothing else. So raw pointers add no
machines and no edges to the network. They add handles whose offsets are computed.

This differs from textbook typestate in two ways: one event moves many machines, and
the wiring between machines is created at run time. The local transition table is a
parameter. With a `&mut` starting as `Active` we get the stricter discipline that
rustc's borrow checker enforces.

### 3.2 Three components

| Component | Holds | Changes when |
|---|---|---|
| State | per borrow, the set of permissions it may have | on every read and write |
| Topology | how each borrow sees an access through each other borrow: own, foreign, or not at all | only when a borrow is created |
| Segments | for a family of borrows built by a loop, which index ranges are in which state | on accesses to members of the family |

Topology feeds state and never the reverse: a read or a write does not change who is
derived from whom. So the expensive relational part moves only at borrow creation.

They are approximated in different directions:

| Fact | Safe direction |
|---|---|
| "y is an ancestor of x", so y sees an own access | only claim it when certain |
| "x and y overlap", so y sees a foreign access | assume it when unsure |
| "these members are still usable" | may only be under-estimated |

### 3.3 Loops create regular families, and their relation compresses

A loop creates an unbounded number of borrows, one block per iteration. Miri's trees
for three loops show the two basic shapes (`evidence/cve/miri/loop_*.tree.log`):

```text
cursor:  cur = &mut *cur          collecting:  refs[i] = &mut v[i]
  root                              root
   └ c1                              ├ r0     own state on element 0 only
      └ c2                           ├ r1     own state on element 1 only
         └ c3                        └ r2     own state on element 2 only
```

The object to abstract is the relation between members: does `y` see an access through
`x` as own, as foreign, or not at all? For the loop shapes we tried, that relation
depends only on two things: the two borrow sites, and whether the first iteration is
before, the same as, or after the second. So a matrix of unbounded size is described by
a table of at most `3 · b²` entries, where `b` is the number of borrow sites in the loop
body. For nested loops the key is the order of each index.

```text
chain:              before: later sees earlier's access as foreign
                    after : earlier sees later's access as own
fan, disjoint spans: two different members do not see each other at all
fan, same span:      two different members see each other's accesses as foreign
```

### 3.4 Inductive abstraction by forward simulation

The table is found and justified the way a loop invariant is:

1. **Simulate forward.** Run the loop body a few times on the abstract state, with
   every borrow still individual.
2. **Generalise.** Read off the relation between the borrows created so far and guess
   the table.
3. **Check the step.** Run one more iteration from the generalised state. If the result
   is described by the same table, the table is inductive and is used for any number of
   iterations.

A consumer loop that uses the members later needs one more fact: which members are
still usable. In closed form this is a segment with a frontier tied to a program
variable:

```text
chain family kept in stack[0..n), consumed in reverse:
    [0, m)  usable        [m, n)  consumed          m is the consumer loop's counter
```

Using the member at `m - 1` is an access through the deepest usable one, so the usable
segment sees only own accesses. Using a member out of order shrinks the segment, and
the next use outside it is the alarm. Miri confirms both directions
(`stack_reverse.tree.log`, `stack_forward.tree.log`).

### 3.5 Directives for agents

Choosing the abstraction for each loop is where precision is won or lost. We expose the
choices as directives in the source, so that an agent (or a person) can steer the
analyser. An agent is an untrusted oracle: a directive may cost time or cause a false
alarm, and it must never be able to produce a wrong "no violation". Section 7 gives the
two classes and how that is enforced.

## 4. What does not work directly, and what we do about it

| Problem | What goes wrong | Approach | Status |
|---|---|---|---|
| Unbounded tags in loops | a finite set of names must cover them, so older borrows share a summary | keep the `k` most recent per site exact; fold older ones into a summary | measured on a cursor loop: stable after 2 iterations |
| A summary is foreign to itself | a use of one member looks like a foreign access to the others, so a correct program raises an alarm | the relation table says members of a disjoint fan do not see each other at all | table measured; not yet used in an analyser |
| Members kept and used later | the summary must know which member a use hits | segments with a frontier | bounded segments measured for in-order consumers |
| Uses in an arbitrary order | segments multiply | when nothing kills anything (disjoint fan) a plain state set suffices; otherwise alarm or directive | measured |
| Nested loops | along a flattened index the segments grow with the size | segment per dimension | measured: 3 runs of rows and 2 inside a row for 4, 8 and 16 rows |
| Patterns that depend on more than order | borrowing from two iterations back gives two interleaved chains | tables keyed by a formula over the indices (comparisons and remainders) | not done |
| Dead borrows clutter the state | most borrows are never used after their iteration | drop machines that no pointer can still carry, as Miri's collector does; a dead lender on a live path must be kept or merged | observed in Miri; rule not written |
| Raw pointers and offsets | a raw pointer is a handle on its reference's machine, and can reach any byte of the allocation at a computed offset | the topology is unchanged; the value domain tracks, per pointer variable, which machine and which offsets; machine state is kept for every location of the allocation, in bytes; a numeric domain bounds the offsets | not done. The collecting loop in `evidence/cve/miri/loop_fan.rs` is this case: `p.add(i)` and `&mut *` |
| Disjointness that comes from arithmetic | `split_at_mut`-style code is correct because two offset ranges do not overlap | relational numeric facts, a checked summary of the library function, or a directive | not done |
| Calls | the callee's accesses and the provenance of returned references | passing a reference counts as an access; summaries state what a result is derived from | not done |
| Tree Borrows is too permissive for a value-based verifier | Tree Borrows accepts "create `&mut`, read the owner, then write"; Verus's current encoding proves a wrong result on it | the transition table is a parameter | measured on one program |

## 5. The concrete model

The concrete semantics is the network of Section 3.1 with the table of Section 2, per
location. It is the reference for soundness. Two equivalent layouts exist:

- **Per borrower** (Miri's): each tag stores its own permission. An access updates
  every tag in the tree.
- **Per lender**: each place stores which borrowers it currently lends to, grouped as
  active, reserved or frozen. A borrower in no group is disabled. An access updates
  only the places on the path from the owner to the accessor, and "disable everyone
  else" becomes "keep only this loan".

The second layout is a re-indexing of the first. It suits abstract interpretation
better, because invalidating many unknown borrowers is one strong update on one known
place. We plan to define both in Lean and prove the re-indexing once.

## 6. The abstract domain

```text
Name     = a single borrow (site, context, age 1..k)  |  a family (site, context)
State    : Name -> set of permissions                     -- for single borrows
Topology : relation table over names
             single, single  -> Own | Foreign | None
             family, family  -> (order of each loop index) -> Own | Foreign | None
Family   = { shape   : how members were created (lender: previous | fixed; spans: same | disjoint; kind)
             usable  : closed form over the index  (prefix [0,m) | all | at most one)
             state   : set of permissions of the usable members
             index   : how members correspond to program storage (array slot, stack position) }
Values   : variable -> set of (allocation, Name, offset interval)
             -- a reference and every raw pointer derived from it carry the same Name
Numbers  : loop counters, offsets, segment bounds
```

**Transfer for an access through `x`.** For every name `y`, look up how `y` sees `x` in
the topology and apply the table: own, foreign, both if unknown, nothing if they do not
overlap. For a family, the lookup is by index order, and the update moves the frontier
or shrinks `usable`. An alarm is raised when an own access may meet a forbidding state,
or when a used member may be outside `usable`.

**Join.** Pointwise union of state sets and value sets. Relation entries join to
"both". Segment bounds are joined in the numeric domain.

**Widening.** The permission component is finite and needs none. Widening happens in
three places: folding a borrow of age `k` into its family, generalising a relation to a
table (Section 3.4), and the numeric domain.

**What a function summary is.** The same family record: `iter_mut` returns a fan with
disjoint spans, `split_at_mut` two members with disjoint spans, a function returning
nested reborrows a chain.

## 7. Directives for agents

Two classes, kept strictly apart.

**Precision controls.** They only select among abstractions that are sound by
construction. A bad choice costs time or precision.

```rust
#[tb::recency(k = 2)]                         // keep the two most recent borrows of this loop exact
#[tb::family(shape = chain)]                  // summarise the borrows of this loop as a chain
#[tb::family(shape = fan, spans = disjoint)]  // ... as siblings on disjoint spans
#[tb::frontier(index = m)]                    // segment the family at this program variable
#[tb::segment(by = (i, j))]                   // segment per dimension in a nested loop
#[tb::unroll(4)]                              // unroll instead of summarising
#[tb::partition(on = cond)]                   // analyse the two branches separately
```

The spellings are a sketch. A shape directive is a guess for step 2 of Section 3.4. The
analyser still performs step 3, so a wrong shape fails its check and the analyser falls
back to the coarse summary.

**Hints with content.** Offset facts, loop invariants, function summaries.

```rust
#[tb::assume_checked(disjoint(p.add(i), p.add(j)), when = i != j)]
#[tb::summary(returns = family(fan, spans = disjoint))]
```

These are proved as obligations before they are used, or listed in an explicit trust
report. They are never taken on faith.

**Feedback.** For each alarm the analyser reports the abstract state at that point and
where the needed fact was lost: the join, the fold, the weak update or the unknown
relation. Without that an agent can only guess.

**Closing the loop.** For each alarm the agent either refines and re-runs, or writes a
test that makes Miri report the same violation. Alarms end as discharged, witnessed,
or unknown.

## 8. Evidence so far

Everything below was run. The files are under `evidence/cve/`. The model scripts are
throwaway explorations and will be redone in Lean.

| Claim | Result | Where |
|---|---|---|
| The network model agrees with Miri | same verdict on 7 programs, and the same permissions where the logs show them | `model/borrow_machines.py`, `miri/*.tree.log` |
| With `&mut` starting `Active`, "read owner then write" is a violation | yes | same |
| A cursor loop needs one summary machine | stable after 2 iterations, no alarm | `model/summary_machine.py` |
| Kept borrows used later need the order of use | alarm without it, none with it | same |
| The relation is a function of index order | 9 loop shapes: a table-only simulator agrees with the full model on 400 random read/write sequences each; for the nested shapes the table is the same for 3 and 4 rows | `model/coverage.py` |
| One shape is not a function of index order | borrowing from two iterations back | `model/kill_matrix.py` |
| In-order consumers keep a bounded number of segments | 2 or 3 for sizes 4 and 8; per dimension for nested loops up to 16 rows | `model/coverage.py`, `model/nested_runs.py` |
| A chain with a kept side borrow per level cannot be consumed level by level | the model reports a violation; at most one side borrow can be written | `model/coverage.py` |
| Miri drops tags no pointer holds | trees for the cursor loop and `iter_mut` shrink | `miri/loop_chain.tree.log`, `miri/loop_iter_mut.tree.log` |

Not shown:

- That the model equals Tree Borrows beyond those 7 programs.
- Any result for a symbolic loop count. All runs use concrete sizes.
- Anything about raw pointers, offsets, calls, protectors or interior mutability.
- That the directive mechanism works. It is a design.

## 9. Soundness plan

The statement to prove: if the analyser reports no alarm for a program, then no
execution of that program in the concrete model reaches a violation.

1. **Reference semantics.** The network model in Lean, per location. Options for
   anchoring it: Anneal's Lean Tree Borrows model
   (`trusted/lean/Trusted/MirSemantics/TreeBorrows.lean`), or the Rocq development of
   the Tree Borrows paper.
2. **Re-indexing lemma.** The per-lender layout is equivalent to the per-borrower one.
3. **Simulation.** A concretisation relation between abstract and concrete states,
   preserved by every transfer function. For the state component this is the lifting of
   a function to sets and is immediate. The work is in the topology (the table
   over-approximates the concrete relation) and in the segments.
4. **Check the result, not the engine.** A small verified checker confirms that the
   analyser's output is a post-fixpoint. The iteration strategy, the widening and every
   directive stay outside the trusted part.

The verified Polonius paper follows steps 1, 3 and a soundness theorem of this shape
for its own domain, in about 67,000 lines of Rocq with machine-generated proofs. It is
the closest template.

## 10. Plan (Lean only)

| Step | Content | Done when |
|---|---|---|
| 1 | The concrete network in Lean, executable, per location | it reproduces the 7 Miri verdicts and final permissions |
| 2 | A small borrow language: borrow, read, write, assign, loop, store and load in an array slot | the programs of Section 8 are written in it |
| 3 | Abstract state and topology for single borrows, `k`-recency, chain and fan families | cursor, fresh-borrow and misuse loops analysed for an unknown count; differential test against step 1 for counts 0 to 6 |
| 4 | Segments with a frontier; the build-then-consume pair | reverse consumption accepted, forward consumption alarmed |
| 5 | Soundness of the state lifting; the post-fixpoint checker | proved in Lean |
| 6 | Directives, with the generalise-then-check step | a wrong shape directive is rejected by the check |
| 7 | MIR front end | open: reuse Anneal's MIR syntax, or another extractor |
| 8 | Bytes, offsets, raw pointers, calls | open |

## 11. Open questions

- Is this new? A proper literature search is needed before claiming it.
- Which reference semantics do we anchor to, and under which licence terms?
- How are protectors expressed in the network model: as an extra state, or as a
  pending obligation on the call?
- What is the rule for dropping or merging a dead lender on a live path?
- How far does "relation as a function of index order" go on real standard-library
  loops? A test is to dump Miri's trees at loop heads for slice iterators, `Vec`
  growth and `split_at_mut`.
- Which numeric domain is enough for the offset facts that unsafe code relies on?

## References

- Villani, Hostert, Dreyer, Jung. Tree Borrows. PLDI 2025.
  <https://plf.inf.ethz.ch/research/pldi25-tree-borrows.html>
- Tree Borrows summary, unsafe-code-guidelines.
  <https://github.com/rust-lang/unsafe-code-guidelines/blob/master/wip/tree-borrows.md>
- Jung. From Stacks to Trees. <https://www.ralfj.de/blog/2023/06/02/tree-borrows.html>
- Wu, Wang, Chen. Verified Implementation of the Next-gen Borrow Checking Algorithm
  for Rust via Abstract Interpretation. <https://arxiv.org/abs/2611.06319>
- Soteria: Efficient Symbolic Execution as a Functional Library.
  <https://arxiv.org/html/2511.08729v5>
- Ho, Protzenko. Aeneas. <https://arxiv.org/abs/2206.07185>. Ho et al. Sound
  Borrow-Checking for Rust via Symbolic Semantics. <https://arxiv.org/abs/2404.02680>
- Anneal. <https://github.com/google/anneal>
