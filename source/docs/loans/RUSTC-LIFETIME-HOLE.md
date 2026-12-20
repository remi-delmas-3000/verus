# Independent Lifetime Tracking  for Verus

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

Verus trusts rustc's borrow checker. rustc has a known hole in it, open since 2015. This note answers three questions. What does the hole let a safe Rust program do? Does Kani or Verus notice? Can Verus be made to notice?

Every result below was run for this note. Sections 1 to 3 report measurements. Section 4 is a design proposal and has not been implemented; the runs it cites (Miri, and a third example on Verus) are measurements. Files and logs are in `evidence/cve/`, and the last section says how to re-run them.

Both examples use the trick from [cve-rs](https://github.com/Speykious/cve-rs), which exploits [rust-lang/rust#25860](https://github.com/rust-lang/rust/issues/25860).

## 1. The rustc bug

### Background

- A reference is an address. `&x` says "the value is over there".
- A value can disappear: a local when its function returns, a `Box` when it is dropped.
- Every reference type carries a lifetime, written `'a`: the stretch of the program during which the address is good. The borrow checker verifies that values are not accessed outside of their liftetimes at compile time.
- A lifetime may be shortened, never lengthened.
- `&'out &'inp ()` is an address, good during `'out`, of another address, good during `'inp`. Such a value can only exist if `'inp` lasts at least as long as `'out`. So, assuming the borrow checker works correctly, holding a value of that type proves that fact about lifetime inclusion.

### The trick

```rust
fn lifetime_translator<'out, 'inp, T: ?Sized>(
  _proof: &'out &'inp (), 
  val: &'inp T
) -> &'out T { val }
```

The body re-stamps `val` from `'inp` to `'out`. That is a shortening, provided `'inp` outlasts `'out`. The body is allowed to assume so because of the type of `_proof` , `_proof` is not used by the function, it is just used as a witness of the fact that `'inp` outlives `'out` . A caller that supplies an argument of that type in a program essentially prove the fact.

### What `for<'x>` means

`for<'x> fn(&'x T) -> U` is the type of a function that works for any lifetime `'x`, chosen separately at each call. Rust needs it because a function stored in a variable is called later, with references to things that may not exist yet when its type is written. `fn(&str) -> usize` is shorthand for `for<'x> fn(&'x str) -> usize`.

### The hole

We want to lengthen a reference from `'short` to `'long`. Three ways to try, each compiled with rustc 1.98.1:



We start by defining 

```auto
let STATIC_UNIT: &'static &'static () = &&()
```

`STATIC_UNIT` is a well-defined value and so is its type: the static lifetimes outlives itself.



Let's see if we can get `rustc` to get confused and wrongly believe that a *shorter* lifetime outlives a *longer* one.

<!-- table:ab2438de7eda4aff-0 -->
| Attempt | Code | Result |
| --- | --- | --- |
| Call the function directly | `lifetime_translator(STATIC_UNIT, x)` | Rejected: `lifetime may not live long enough` (`evidence/cve/direct.log`) |
| Store it in a variable, both lifetimes named | `let f: fn(&'static &'static (), &'short T) -> &'long T = lifetime_translator;` | Rejected: `type annotation requires that 'a must outlive 'b` (`evidence/cve/step_plain_pointer.log`) |
| Store it in a variable, input lifetime written `for<'x>` | `let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator;` | Accepted (`evidence/cve/pointer.log`) |

What goes wrong in the third attempt:

1. Storing the function under the new type says "this function may be handed a `&'static &'static ()` as its `__proof` argument".
2. The body still assumes the proof it receives means "`'x` outlasts `'long`".
3. With named lifetimes, the compiler checks that fact when the function is stored, and rejects.
4. However with a lifetime variable introduced with `for<'x>`, the fact concerns a lifetime that is not chosen yet.

   1. The problem is that `rustc` neither checks it nor records that some conditions have to be discharged later at each use.
   2. Later calls are checked against the variable's type only, which does not carry any extra side conditions.

The result is a function that lengthens any lifetime:

```rust
pub fn expand<'short, 'long, T: ?Sized>(x: &'short T) -> &'long T {
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator;
    f(STATIC_UNIT, x)
}
```

At run time `expand` does nothing. It returns the same address. Only the lifetime written on it is wrong. `expand_mut` is the same thing for `&mut`.

### Two examples

`evidence/cve/doc/rust_examples.rs`. No `unsafe`, no compiler error, no warning.

```rust
// Example A: a reference that outlives its object.
fn dangling() -> &'static u32 {
    let b = Box::new(7u32);
    expand(&*b)
}                                   // the box is freed here
fn example_a() -> u32 {
    let r = dangling();
    let _other = Box::new(99u32);   // the allocator may reuse the freed memory
    *r
}

// Example B: two live mutable references to one variable.
fn example_b() -> u32 {
    let mut x = 0u32;
    let a = expand_mut(&mut x);
    let b = &mut x;
    *b = 1;
    *a = 2;
    x
}
```

Output, identical on two runs:

```text
example A read 99
example B returned 2
```

Example A reads freed memory and finds the 99 that was stored there afterwards. Example B writes 1 then 2 through two references the borrow checker believes cannot both be live, so the variable holds 2 where Rust's rules say 1. Without `expand`, the compiler rejects both.

## 2. Kani finds both errors

Kani 0.67.0 does not trust `rustc`. It compiles the MIR program to a model of memory that actively tracks lifetimes and explores it. `evidence/cve/doc/kani_examples.rs` wraps the two examples in harnesses:

```rust
#[kani::proof]
fn example_a() {
    let r = dangling();
    let _other = Box::new(99u32);
    assert!(*r == 7);
}

#[kani::proof]
fn example_b() {
    let mut x = 0u32;
    let a = expand_mut(&mut x);
    let b = &mut x;
    *b = 1;
    *a = 2;
    assert!(x == 1);
}
```

<!-- table:307400b92b39471e-1 -->
| Harness | Kani result | Log |
| --- | --- | --- |
| `example_a` | `VERIFICATION:- FAILED`. `Failed Checks: dereference failure: deallocated dynamic object` | `doc/kani_example_a.log` |
| `example_b` | `VERIFICATION:- FAILED`. `Failed Checks: assertion failed: x == 1` | `doc/kani_example_b.log` |

Two limits:

- In Example B, Kani does not object to the two mutable references themselves. It computes the true value of `x`. With the assertion changed to `x == 2`, Kani reports `VERIFICATION:- SUCCESSFUL` with 0 of 11 checks failed (`evidence/cve/kani_alias2.log`).
- Kani checks the executions a harness covers.

## 3. Verus finds neither

### In verified code, the trick cannot be written

Verus 0.2026.08.02.b677dd5 stops at the conversion (`evidence/cve/verus_direct.log`):

```text
error: The verifier does not yet support the following Rust feature: casting a pointer (here the cast is implicit)
```

This is a missing feature. It is not a check for the bug.

### Behind a trusted boundary, Verus proves two false statements

Funcitons tagged  `external_body` , or any of their dependency can contain the trick. In `evidence/cve/doc/verus_examples.rs` the two functions are trusted, with contracts that are true of what they do at run time: they return the same reference.

```rust
#[verifier::external_body]
pub fn expand<'short, 'long, T>(x: &'short T) -> (r: &'long T)
    ensures *r == *x,
{ /* the cve-rs body */ }

#[verifier::external_body]
pub fn expand_mut<'short, 'long, T>(x: &'short mut T) -> (r: &'long mut T)
    ensures *r == *old(x), *final(x) == *final(r),
{ /* the cve-rs body */ }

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

fn example_b() -> (v: u32)
    ensures v == 1,
{
    let mut x = 0u32;
    let a = expand_mut(&mut x);
    let b = &mut x;
    *b = 1;
    *a = 2;
    x
}

fn main() {
    let a = example_a();
    assert(a == 7);
    show("example A read", a);
    let b = example_b();
    assert(b == 1);
    show("example B returned", b);
}
```

Verus reports (`doc/verus_examples.log`):

```text
verification results:: 4 verified, 0 errors
```

The compiled binary prints (`doc/verus_run.log`):

```text
example A read 99
example B returned 2
```

Verus proved `example_a` returns 7 and `example_b` returns 1. They return 99 and 2.

### Why

- Verus uses rustc's borrow checker as its lifetime check.
- In Verus's model a reference has no address. A `&T` is the value `T`. A `&mut T` is a pair of values, current and future. So "this reference points to a freed object" and "these two references point to the same object" cannot be stated, let alone checked.
- That is deliberate. Trusting ownership is what lets Verus work without a memory model.

## 4. Proposal: checking liveness and exclusivity in Verus

Not implemented. This section describes a design.

Verus's value model is sound if two things hold: every reference that is dereferenced points to a live object, and a mutable reference is exclusive while it is in use. Today rustc is trusted for both. The proposal is to keep the value model and check those two conditions inside Verus. We describe two ways to do it, which apply the same rules:

- **Ghost trackers** in the proof obligations, checked by the solver. These come first below.
- **A static loan check**, a pass over the function's control-flow graph, modelled on Aeneas's LLBC. It is described after the trackers.

The trackers use the technique CBMC and Kani use for dead objects: a single ghost variable that the solver may set, at each relevant event, to the object involved. The solver explores every choice, so one variable stands in for "all objects that died" or "all borrows".

### Shadow state for references and owners

The instrumentation does not change how values are encoded. It adds ghost variables beside them.

```rust
// For every reference-typed local, parameter or result `r`, two ghost variables:
ghost r__id:  ObjId;   // the object r points into
ghost r__tag: Tag;     // the borrow that created r

// For every owner of an allocation (a Box, a Vec, a String) `b`, one ghost variable:
ghost b__id: ObjId;    // the allocation it owns. It moves with the value.

// every time a local `x` is declared:
x__obj = fresh_object_id();

// every time an allocation is created (Box::new, Vec::new, ...):
b__id = fresh_object_id();

// every time a borrow of place p is created (&p, &mut p):
r__id  = object_id(p);          // x__obj for a local, b__id for the contents of an owner
r__tag = fresh_tag();
__parent__[r__tag] = None;

// every time a reborrow of reference q is created (&*q, &mut *q, &mut q.field):
r__id  = q__id;
r__tag = fresh_tag();
__parent__[r__tag] = Some(q__tag);

// derived_from(t, w): t == w, or w is an ancestor of t through __parent__
```

### Tracker 1: dead object

```rust
let mut __dead_object__: Option<ObjId> = None;

// every time some object is about to die (scope exit of a local, drop of an owner):
if nondet_bool() {
    __dead_object__ = Some(object_id(object_that_is_about_to_die));
}
// object dies

// every time a reference r is about to be dereferenced (read or write through *r):
assert!(__dead_object__ != Some(r__id));
// dereference happens
```

Example A with the instrumentation inlined:

```rust
fn dangling() -> &'static u32 {
    let b = Box::new(7u32);             // b__id = 7
    let r = expand(&*b);                // r__id = 7, r__tag = 1
    if nondet_bool() {                  // the allocation is about to die; the solver picks true
        __dead_object__ = Some(7);
    }
    r                                   // box freed
}

let r = dangling();                     // r__id = 7
assert!(__dead_object__ != Some(r__id)); // FAILS: Some(7) != Some(7)
let v = *r;
```

### Tracker 2: exclusivity

One ghost slot follows a single borrow, chosen by the solver, on one place. A place is an object identifier plus a field path, so `x.a` and `x.b` do not conflict. The slot holds a permission with four states, taken from Tree Borrows (next section).

```rust
enum Perm { Reserved, Active, Frozen, Disabled }

let mut __watched_tag__:   Option<Tag>       = None;
let mut __watched_place__: Option<PlacePath> = None;   // object identifier plus field path
let mut __watched_perm__:  Perm              = Perm::Disabled;

// every time a borrow r of place p has just been created:
if nondet_bool() {
    __watched_tag__   = Some(r__tag);
    __watched_place__ = Some(path(p));
    __watched_perm__  = match kind_of(r) {
        TwoPhaseMut => Perm::Reserved,   // the hidden borrow in v.push(v.len())
        Mut         => Perm::Active,
        Shared      => Perm::Frozen,
    };
}

// every time place q is about to be read or written, through a reference u or
// through its owner. Creating a borrow of q counts as a read of q.
if overlaps(path(q), __watched_place__) {
    if derived_from(u__tag, __watched_tag__) {
        // access through the watched borrow or one of its reborrows
        match (access, __watched_perm__) {
            (Read,  Reserved | Active | Frozen) => {}
            (Write, Reserved | Active)          => __watched_perm__ = Perm::Active,
            (Write, Frozen) | (_, Disabled)     => assert!(false),   // the violation
        }
    } else {
        // foreign access
        __watched_perm__ = match (access, __watched_perm__) {
            (_,     Disabled) => Perm::Disabled,
            (Read,  Reserved) => Perm::Reserved,
            (Read,  _)        => Perm::Frozen,
            (Write, _)        => Perm::Disabled,
        };
    }
}
// access happens
```

Borrow death is never an event. Rust does not say where a borrow ends, and the tracker does not ask. It records what foreign accesses did to the watched borrow, and fails when the borrow is used in a way its state no longer allows.

Example B, step by step:

<!-- table:282fdc9408574c7f-2 -->
| Code | Tracker |
| --- | --- |
| `let mut x = 0u32;` | `x` is object 3 |
| `let a = expand_mut(&mut x);` | `a` has tag 1 on place `x`. The solver watches tag 1, state `Active` |
| `let b = &mut x;` | creating `b` reads `x` through its owner: a foreign read. State becomes `Frozen` |
| `*b = 1;` | a foreign write. State becomes `Disabled` |
| `*a = 2;` | a write through tag 1 while `Disabled`: the assertion fails |

Example B with the instrumentation inlined:

```rust
let mut x = 0u32;                       // x__obj = 3

let a = expand_mut(&mut x);             // a__id = 3, a__tag = 1
if nondet_bool() {                      // the solver picks true
    __watched_tag__ = Some(1); __watched_place__ = Some(path(x)); __watched_perm__ = Perm::Active;
}

// creating b reads x through its owner: a foreign access to the watched place
__watched_perm__ = Perm::Frozen;        // (Read, Active) => Frozen
let b = &mut x;                         // b__id = 3, b__tag = 2

// write to x through tag 2, which is not derived from tag 1: a foreign access
__watched_perm__ = Perm::Disabled;      // (Write, Frozen) => Disabled
*b = 1;

// write to x through tag 1: an access through the watched borrow
assert!(false);                         // (Write, Disabled): FAILS
*a = 2;
```

Tracker 1 alone does not catch Example B, because nothing is dead there.

Both traces assume the contracts of `expand` and `expand_mut` say that the result points into the argument, which is what they do at run time. Without that statement, the default clauses described below leave the result's object unknown, and the same assertions fail for that reason.

### How tracker 2 relates to Stacked Borrows and Tree Borrows

Stacked Borrows and Tree Borrows are the two proposed aliasing models for Rust. Miri implements both. We ran Miri on the examples (`evidence/cve/miri/`), adding a third:

```rust
// Example C: read the variable through its owner, then write through the old reference.
let mut x = 0u32;
let a = expand_mut(&mut x);
let v = x;      // read through the owner
*a = 2;         // write through the reference created before the read
```

<!-- table:d80eaa8a81d74bc7-3 -->
| Example | rustc | Verus | Miri, Stacked Borrows | Miri, Tree Borrows |
| --- | --- | --- | --- | --- |
| A, dangling box | accepts | proves the read is 7; it is 99 | undefined behaviour: dangling reference | undefined behaviour: dangling reference |
| B, two `&mut` | accepts | proves the result is 1; it is 2 | undefined behaviour | undefined behaviour |
| C, read then write | accepts | proves `v == 2`; it is 0 | undefined behaviour | **accepted**, prints 0 |

For Example B, Miri under Tree Borrows explains itself in the terms the tracker uses (`example_b.tree.log`):

```text
the accessed tag <547> has state Disabled which forbids this child write access
the accessed tag <547> was created here, in the initial state Reserved
the accessed tag <547> later transitioned to Disabled due to a foreign write access
```

How the three compare:

<!-- table:6313a7a5f57d40b9-4 -->
|  | Stacked Borrows | Tree Borrows | Tracker 2 |
| --- | --- | --- | --- |
| What is tracked | every tag, in a stack per location | every tag, in a tree per allocation, with a permission per byte | one tag chosen by the solver, with a permission on one place |
| A new `&mut` | exclusive at once | `Reserved` until its first write | `Active` at once. `Reserved` only for the two-phase borrows Rust itself creates |
| Foreign read of an active `&mut` | invalidates it | makes it read-only | makes it read-only |
| Foreign write | invalidates it | disables it | disables it |
| Reference must stay valid for a whole call ("protectors") | yes | yes | no |
| Raw pointers, `UnsafeCell` | modelled | modelled | not modelled. Verus handles these with permission tokens, not references |

Tracker 2 is Tree Borrows for one tag, with one deliberate difference.

**Why one tag is enough.** In Tree Borrows each tag's permission "evolves according to a state machine, which depends on the access (read/write), the relation between accessed and affected node (local/foreign), the current state, and whether the current node is protected" ([Tree Borrows summary](https://github.com/rust-lang/unsafe-code-guidelines/blob/master/wip/tree-borrows.md)). Leaving protection aside, a tag's state depends only on the accesses made and on whether each one went through that tag. So one tag can be simulated without the others, and the solver's free choice of which tag to watch covers all of them. This is an argument, not a proof.

**The deliberate difference: a `&mut` is active at once.** Tree Borrows treats every mutable reference as a two-phase borrow, which is "more permissive than what the borrow checker accepts" ([Jung, 2023](https://www.ralfj.de/blog/2023/06/02/tree-borrows.html)). Example C shows why Verus cannot follow it there. Tree Borrows accepts Example C, and Verus proves a false statement about it (`doc/verus_example_c.log`: `2 verified, 0 errors`; the binary prints `example C read 0`). Verus's model fixes the value of `x` when the borrow is over, and reads that value at `let v = x`. A later write through `a` changes it. So tracker 2 starts an ordinary `&mut` as `Active`, as rustc's borrow checker does, and keeps `Reserved` for the two-phase borrows Verus already marks (`TwoPhaseBorrowMut` in `vir/src/ast.rs`). Example C then goes:

<!-- table:75bd52513ac64298-5 -->
| Code | Tracker |
| --- | --- |
| `let a = expand_mut(&mut x);` | the solver watches tag 1, state `Active` |
| `let v = x;` | a foreign read. State becomes `Frozen` |
| `*a = 2;` | a write through tag 1 while `Frozen`: the assertion fails |

**What tracker 2 leaves out.** Protectors exist "to justify the LLVM `noalias` annotations" and stronger optimisations (same post). We believe Verus's reasoning only depends on what happens when a reference is used, so the tracker omits them. This is not proved. Tree Borrows tracks permissions per byte; the tracker uses place paths.

### A static alternative: an LLBC-style loan check

The trackers put the check in the proof obligations. The same rules can be checked without the solver, by a pass over the function's control-flow graph. The model for this is LLBC, the Low-Level Borrow Calculus of Aeneas.

LLBC's semantics is "value-based, meaning there is no notion of memory, addresses or pointer arithmetic", and it enforces borrows "via a semantic criterion based on loans rather than through a syntactic type-based lifetime discipline" ([Ho and Protzenko, 2022](https://arxiv.org/abs/2206.07185)). That is the setting Verus is in: values, no heap, and for this purpose no trust in lifetimes.

The rules, in our terms:

```text
state at each program point:
    loans(p)   : the loans outstanding on place p, each with a kind (shared, mut)
                 and the reference that holds it
    status(r)  : Live or Dead, for each reference r

r = &mut p     : end every loan on a place overlapping p
                 add a mut loan on p held by r;  status(r) = Live
r = &p         : end every mut loan on a place overlapping p
                 add a shared loan on p held by r;  status(r) = Live
read of p      : end every mut loan on a place overlapping p,
                 except loans the read goes through
write of p     : end every loan on a place overlapping p,
                 except loans the write goes through
move or drop p : end every loan on p and on the places inside it

end a loan     : its holder, and every reference derived from it, becomes Dead
use of r       : error if status(r) is Dead

where two paths join: a reference is Dead if it is Dead on either path
```

As in the trackers, no event marks the end of a borrow. A loan ends when something else needs the place, and the error is a later use of the reference that held it.

Worked by hand, the rules catch all three examples:

<!-- table:d1c1a5b9d3404c7e-6 -->
| Example | Step that ends the loan | Step that is the error |
| --- | --- | --- |
| A | the box is dropped at the end of `dangling`, which ends the loan on its contents | `dangling` returns the reference, which is `Dead` |
| B | `let b = &mut x` ends the loan held by `a` | `*a = 2` uses `a` |
| C | `let v = x` ends the mut loan held by `a` | `*a = 2` uses `a` |

What this would take in Verus:

- **The graph and the events exist.** `vir/src/resolution_inference.rs` builds a control-flow graph of each function over places, with moves, overwrites, mutations and drops, and runs dataflow analyses on it. Borrow creation is explicit in Verus's representation (`BorrowMut`, `TwoPhaseBorrowMut`, and `ReadPlace` with kind `ImmutBor`).
- **Calls use the same clauses as the trackers.** LLBC ties a returned borrow to the arguments that share its lifetime. For a trusted function whose signature lies, as `expand`'s does, the pass needs the same statement of what the result points into.
- **Branches and loops are the hard part.** Aeneas needed a dedicated join operation to support loops ([Ho et al., 2024](https://arxiv.org/abs/2404.02680)). The "Dead on either path" rule above is the simplest choice. It is as coarse as rustc's own checker, which also ignores which path was taken.

The same 2024 paper proves that programs accepted by LLBC's symbolic semantics "do not get stuck when executed on a heap-and-addresses model of execution". That result is the template for showing that our rules are sufficient, which we have not done.

How the two approaches compare:

<!-- table:e3576da000f34c71-7 -->
|  | Ghost trackers | Static loan check |
| --- | --- | --- |
| Where the check runs | in the solver, with the proof | in a pass before the solver |
| Cost to the solver | one assertion per dereference and per use | none |
| Change to what Verus sends the solver | shadow variables, tracker updates, default contract clauses | none |
| Precision | path-sensitive; can use facts the proof establishes | path-insensitive, like rustc's checker |
| Error reported | a failed assertion, with the solver's counterexample | a use of a dead reference, with the statement that ended its loan |
| Hard part | references stored in data; contracts across calls | joins at branches and loops |

They are two evaluations of the same rules. The static check is the cheaper first line: it catches Examples A, B and C without changing the encoding. The trackers cover what a path-insensitive pass cannot decide.

### Does this break Verus's heapless encoding?

No. The encoding of contents stays as it is, and the instrumentation sits beside it.

What stays the same:

- **No memory map is introduced.** A `&T` is still the value `T`, and a `&mut T` is still a current value and a future value. Nothing maps addresses to contents, so no frame reasoning about contents is added.
- **Equality and specifications are untouched.** The identifiers and tags are separate ghost variables. They are not fields of the reference, so `r1 == r2` in a specification means what it means today.
- **The new facts are small.** They are equalities between identifiers, a parent relation on tags, and a handful of global ghost scalars.

Why the identifiers are shadow variables and not fields: in Verus's intermediate representation, `&T` and `Box<T>` are "decorations" of `T` with the same solver-level encoding as `T` (`TypDecoration` in `verus/source/vir/src/ast.rs`). Adding a field to either would end that, and would change equality between references. Shadow variables avoid both.

What does change:

- **References stored inside data need shadow state too.** A shadow variable works for a reference held in a local, a parameter or a result. A reference inside a struct field, an `Option<&T>` or a `Vec<&T>` has no variable to shadow. Either the datatype gets a shadow of the same shape, or such references are treated as having an unknown object, in which case their uses cannot be proved safe.
- **Owners need an identifier.** `Box`, `Vec` and `String` own an allocation that dies when the owner is dropped, and that moves when the owner moves. Example A needs this.
- **Death events have to be derived.** A local's storage dies at scope exit. An allocation dies where its owner is dropped, which depends on whether the owner was moved first. MIR states both explicitly (`StorageDead`, `Drop`). Verus works above MIR, but its resolution analysis already builds a control-flow graph with drop and overwrite operations and computes which places are still initialized (`vir/src/resolution_inference.rs`). The tracker updates can be placed from that.
- **Function contracts carry the shadow state.** See the next section.

So the value model survives. What is added is a second, much smaller model that tracks only which object a reference points into and which borrow created it.

The static loan check goes further in this respect. It adds nothing to the encoding and nothing to what the solver sees.

### What crosses a function call

Verus checks one function at a time against contracts, so the trackers' state has to cross calls. Reference parameters and results bring their two ghost variables with them. Two default clauses, generated automatically, would cover ordinary functions:

- A call kills only objects the callee created or was given by value.
- A returned reference points into one of the reference arguments that the signature ties it to by lifetime.

Loops need the matching invariant. Under these defaults `expand` stands out without anyone inspecting its body: its signature ties the result to no argument, so the result has no known object and its first use fails. A trusted function could override the default by stating what its result points into.

### Costs and open points

- **Trusted code needs provenance facts.** The hole only reaches Verus through code it does not verify. Contracts in vstd and on `external_body` functions that return references would rely on the default or state the fact.
- **Containers are coarse.** Kani sees `Vec` reallocate, because it compiles the real implementation. Verus sees `Vec` through specifications. Unless those say that `push` may kill the buffer, a reference into a vector is tied to the vector variable only.
- **Sufficiency is not proved.** The rules are meant to establish the two conditions the value model rests on. We have not shown that they cover every way the conditions can fail. The soundness proof for LLBC is the closest existing result.
- **Example C is a warning.** An aliasing model built to justify compiler optimisations can accept a program that breaks Verus's reasoning. The rules have to be judged against Verus's model, not only against Tree Borrows.
- **Solver cost.** The added facts are equalities on identifiers and one assertion per dereference. We expect them to be cheap. This is not measured.

### Where to start

The experiments used a clone of Verus on branch `demonic-lifetime-monitors` of `remi-delmas-3000/verus`. The unmodified build (`0.2026.12.08.3c691b2`) reproduces Section 3: `4 verified, 0 errors`, and the binary prints 99 and 2 (`evidence/cve/doc/head/`).

Proposed order:

1. Add Examples A, B and C to the clone as tests that must fail verification.
2. Build the static loan check next to `resolution_inference.rs`, for straight-line code and calls first, then branches and loops.
3. Add the dead-object tracker, then tracker 2, for the cases the static check cannot decide.

## Reproducing

All files are in `evidence/cve/`. The two examples and their logs are in `evidence/cve/doc/`.

```sh
cd evidence/cve

# section 1: the three attempts
rustc +1.98.1 --edition=2021 --crate-type=lib direct.rs              # rejected
rustc +1.98.1 --edition=2021 --crate-type=lib step_plain_pointer.rs  # rejected
rustc +1.98.1 --edition=2021 --crate-type=lib pointer.rs             # accepted

# section 1: the two examples
cd doc
rustc +1.98.1 --edition=2021 rust_examples.rs -o rust_examples && ./rust_examples

# section 2
kani kani_examples.rs --harness example_a
kani kani_examples.rs --harness example_b
kani ../kani_alias2.rs --harness aliased_mut       # the x == 2 variant

# section 3
verus ../verus_direct.rs
verus verus_examples.rs --compile -o verus_examples && ./verus_examples

# section 4: Example C on Verus, and all three examples on Miri
verus verus_example_c.rs --compile -o verus_example_c && ./verus_example_c
cd ../miri
cargo +nightly miri run --bin example_a                                   # Stacked Borrows
MIRIFLAGS=-Zmiri-tree-borrows cargo +nightly miri run --bin example_c    # Tree Borrows
```

Versions: rustc 1.98.1, Kani 0.67.0, Verus 0.2026.08.02.b677dd5 (Rust 1.97.1), Miri 0.1.0 (b90dc1e597 2026-03-04) on the `nightly` toolchain, on macOS aarch64. Example C was run on Verus 0.2026.12.08.3c691b2. The value 99 in Example A depends on the allocator reusing the freed block, which it did on every run here.