# Verifying aliasing in unsafe Rust with demonic loan monitoring

*Design and implementation in Verus · Stage 2.4a · December 2026*

Imagine a buffer library with a safe public interface. A client borrows an element for reading. Inside the library, unsafe code has kept another way to reach the same storage, a raw pointer. Before the client reads again, the implementation writes the old value back through that pointer. The length, address and contents of the buffer are unchanged. Is the client's read still permitted?

Under [Tree Borrows](https://plf.inf.ethz.ch/research/pldi25-tree-borrows.html), that write can disable the loan that justified the reference. A verifier that remembers only the value will miss the difference. Yet a separately compiled library cannot enumerate all the references its clients might hold. How can it prove that it preserves the ones that matter?

Our long-term goal is for Verus to verify unsafe Rust implementations and the safe interfaces they expose. That requires checking aliasing beyond the rules rustc enforces on safe source programs. We use Tree Borrows as our model and aim to remove rustc's borrow checker from the trusted computing base for the borrowing obligations we verify. This goal would survive a fix for every known borrow-checker bug.

**Our proposal is to let the prover challenge any loan at any byte.** A loan records the authority obtained by borrowing storage. Follow the chosen loan through the program, including calls whose bodies are hidden. A proof must succeed for every choice. We call this *demonic loan monitoring*. Verus translates code and contracts into logical claims. A satisfiability modulo theories (SMT) solver looks for counterexamples. The solver can reason about a growing borrow tree using a fixed number of monitor fields. It also gives contracts a way to describe how a call affects loans the function being verified (the *provider*) has never seen.

[Audit requirements](REQUIREMENTS.md) · [Type and value decorations](TYPE-AND-VALUE-DECORATIONS.md) · [Compiler implementation](IMPLEMENTATION.md) · [Contract language](LOAN-CONTRACTS.md) · [Pointwise framing](POINTWISE-FRAMING.md)

## Priorities

1. **Soundness.** Cover every admitted behavior. If an operation or provider effect cannot be justified, expose that gap. A value proof alone cannot certify loan safety.
2. **Modularity.** Verify a provider once. Let a separate client use its published contract without inspecting the body. The proof must account for effects on the caller's existing loans.
3. **Precision.** Within those constraints, use values and path conditions to prove more valid programs. A conservative summary can reject a safe use. Improve it by proving a stronger guarantee or preserving a relevant choice.

Our target is all of Rust. The current verifier handles a fragment. The [Rust Reference](https://doc.rust-lang.org/reference/behavior-considered-undefined.html) leaves aspects of aliasing open. Full unsafe Rust verification also requires reasoning about allocation lifetime, bounds, alignment, initialization, value validity, concurrency and trusted code.

## What an unchanged integer can hide

In Rust an *owner* controls the lifetime of storage. A reference borrows access to that storage. A shared reference `&T` normally permits reading. A mutable reference `&mut T` can also permit writing. The expression `*p` accesses the value reached through p. Two pointers *alias* when their accesses can overlap.

Consider this deliberately invalid example. It uses only safe syntax, so rustc can stop it at compile time.

```rust,compile_fail,E0506
let mut x = 7u32;
let r = &x;
x = 7;
assert_eq!(*r, 7);
```

If the last line instead reads x directly, there is no later use of r. The assignment can proceed. With the last line as written, a proof tracking only integers could conclude that the assertion succeeds. It would have skipped the obligation to justify the load used to evaluate the assertion.

### Why verify something rustc already checks?

Move the write into a library that manipulates raw pointers. A raw pointer, written `*mut T` or `*const T`, can be kept and copied without a Rust lifetime in its type. Dereferencing it requires unsafe code. The programmer must establish the preconditions for that access. A safe method can hide the unsafe implementation from its clients, so a defect can appear in a program whose client uses no unsafe syntax.

The goal is to prove that the library honors the guarantees its clients rely on. That includes effects invisible in the final bytes. The distinction also matters when a function pointer hides which implementation ran.

### Three questions before a read

| Question | Why the previous answer is insufficient |
| --- | --- |
| Is this the right storage? | An allocation is one instance of storage. Freeing it and reusing the same numeric address does not revive old pointers. |
| Are these bytes valid for this operation? | An allocation can be live while the range is out of bounds, misaligned or uninitialized. |
| Is this access permitted through this path now? | An earlier access through an alias can revoke permission even when all the bytes remain valid. |

The last question is the focus of this book. We will build its answer first for one byte, then across a function call, then for a caller that knows only a contract.

## Reading a borrow tree

Think of each allocation as having a root. Creating a reference from another pointer gives the new reference a fresh identity called a **tag**. This operation is a *retag*. The new loan is a child of the loan used to create it. Borrowing again through a reference is a *reborrow*. Its address can be identical to its parent's.

```text
            X   owner
           / \
          M   S
          |
          R
```

Fix a byte and look from M's point of view. A read through M or R is an **own** read for M. A read through X or S is **foreign** to M. An access through X is foreign even though X is an ancestor. Conversely, a write through R is own for R, M and X and foreign to S. One access therefore has several simultaneous obligations. The global operation fails if any affected loan forbids it.

### Creation is observable

For an ordinary reference the model checks a read through the parent over the new referent, then creates the child. That read can change a different loan before the new reference is ever used. A fresh ordinary mutable reference starts **Reserved**. It can tolerate competing reads until a write through it or a descendant activates the affected bytes. A shared reference to ordinary bytes starts **Frozen**.

A loan's tag identifies a path. Its permission can differ between bytes. A write to the left field of a pair need not affect a loan of the right field. A whole-record overwrite reaches both. Even when a pointer initially designates a subrange, the model must distinguish a byte outside that range from a byte already accessed through the loan.

### Unprotected permissions for one ordinary byte

| Before | Own read | Own write | Foreign read | Foreign write |
| --- | --- | --- | --- | --- |
| Reserved | Reserved | Active | Reserved | Disabled |
| Active | Active | Active | Frozen | Disabled |
| Frozen | Frozen | Forbidden | Frozen | Disabled |
| Disabled | Forbidden | Forbidden | Disabled | Disabled |

**Disabled** is a resulting state. **Forbidden** means the operation itself fails. A foreign write may lawfully disable an unprotected loan. The violation occurs if someone subsequently tries to access storage through that disabled path. A fresh child cannot repair a disabled parent because creation itself needs permission.

## How a protector changes the rules

Imagine a function reading `*x` through a shared argument, calling unknown code, then returning the saved integer. Could the unknown code overwrite x through a previously stored raw pointer? With only the unprotected rules, that write could disable x without a later read ever discovering it. A compiler moving the load past the call could then observe a different value.

A [protector](https://perso.crans.org/vanille/treebor/protectors.html) gives a reference argument a stronger guarantee for the dynamic invocation. On entry, create a fresh argument tag and protect it. A conflicting access that would disable the protected loan at a byte it has accessed is **itself forbidden**. A strong protector also forbids freeing the protected storage. The Lean fragment below omits deallocation.

### Protected permissions at an accessed byte

| Before | Own read | Own write | Foreign read | Foreign write |
| --- | --- | --- | --- | --- |
| Reserved | Reserved | Active | Conflicted | Forbidden |
| Conflicted | Conflicted | Forbidden | Conflicted | Forbidden |
| Active | Active | Active | Forbidden | Forbidden |
| Frozen | Frozen | Forbidden | Frozen | Forbidden |

The creation read counts. At an ordinary byte outside the initial range, the checker needs a separate record of whether the loan has actually touched it. Applying this table indiscriminately to the whole allocation would reject too much.

The two orders of a read and a write explain the extra state. After activation, a competing read would disable a protected active loan, so the read fails immediately. Before activation, the read can proceed. Record its occurrence as **Conflicted** so that a subsequent own write fails while protection lasts. Removing protection lifts that restriction. All other loans still get a say.

### Protectors follow dynamic calls

If an outer callee lends its argument to an inner call, both protectors can coexist. The inner one ends first. Returning from the inner call must leave the outer guarantee intact. Removing protection from a node does not erase the node or invalidate every reference descended from it.

These tables describe ordinary bytes. In the fork, `UnsafeCell` bytes can have distinct rules. An unprotected mutable reservation there can use `ResIM`, and a shared path can use `Cel`. Foreign accesses leave those two states unchanged. An own write activates `ResIM` and leaves `Cel` unchanged. Protected mutable arguments use the ordinary reservation rule. These extensions require their own proof.

## Two calls, one tree

Suppose an outer function takes a shared reference to an integer and passes it to an inner function that returns its argument. Both calls can use the same address. Why do we need two protectors? Imagine the caller also kept a raw path Q from before either call. We want to know **when a write through Q would be forbidden**, even if neither function reads the integer again.

At the selected byte, draw a star beside each protected tag. Each edge points down from a parent to a derived path. The tree omits temporary reborrows. Q denotes a route from the root outside A's subtree.

```text
While inner runs                 After inner returns to outer

root                             root
├─ Q   old raw route             ├─ Q
└─ A*  outer argument            └─ A*   still protected
   └─ B*  inner argument            └─ B    no longer protected
                                       └─ R    inner return place
                                          └─ D    delivered to outer
```

The creation reads have touched the byte. A read through B is an own read for both B and A. The same access can contribute to the histories of two calls. A write through Q is foreign to both.

| When Q tries to write | Which guarantee blocks it? |
| --- | --- |
| Before entering inner, while outer runs | A already protects the byte. |
| Inside inner | Both A and B protect it. Either suffices to reject the write. |
| After delivery to outer | A still protects it. Dropping B's protector has no effect on A's lifetime. |
| After both calls return | Neither protector blocks the write. If otherwise permitted, it disables the shared paths. |

Each row is a separate experiment. An execution stops at its first forbidden access. A write in the last row can succeed while a subsequent read through a surviving shared descendant fails.

### What the stack tells us

The call stack tells us **which protectors to remove**. The tree tells us **which accesses are own or foreign**. Popping the inner frame removes the star from B. Deleting B's entire subtree would also delete the path the caller just received. Clearing all stars would incorrectly admit the third write.

## Follow a reference through a call

For a shared identity function, the fork's scalar summary uses this path. Each arrow denotes a new tag. All four pointers can designate the same bytes.

```text
X  caller input
└─ A  protected argument
   └─ R  reference materialized in the return place
      └─ D  reference delivered to the caller
```

1. **Evaluate the argument.** Check any accesses needed to produce X. Check the parent read and create A.
2. **Run the body.** Accesses through A and its descendants update its access history. Prepare R while the argument is still protected.
3. **Finish the frame.** Check and perform the implicit end accesses for all protectors of this frame. Then remove their protection. A guarantee at provider exit refers to R in this state.
4. **Deliver the result.** The caller retags R to obtain D. A later read uses D against the monitor at that later point.

### Move just one write across the return

In the [protected-call fixture](../../rust_verify_test/tests/loans/fixtures/composed/protector_end.rs), both callees receive a mutable argument m and a shared argument s and return m. Both read s. One writes that value through m before returning. Consider the conflicting input where both paths reach the same scalar. The [Miri mirror](../../rust_verify_test/tests/loans/fixtures/composed/miri/composed_miri.rs) uses raw pointers to exercise the ordering that safe source borrowing rejects.

| Event | Mutable M | Shared S |
| --- | --- | --- |
| Enter m | Protected, Reserved | Not created |
| Enter s | The read through s makes M Conflicted | Protected, Frozen |
| Read s | Still Conflicted | Frozen |
| **Path A.** Try to write m inside the callee | Forbidden while protected | Still protected |
| **Path B.** Return m without that write | Prepare a descendant | Still protected |
| Finish path B | Conflicted, now unprotected | Frozen, now unprotected |
| Write through the delivered descendant | Active | Disabled |

The two paths diverge after the shared read. Path A ends at the failed check. Path B permits the caller's write. Miri can point to the store inside the callee. A modular verifier can instead reject the call because its arguments cannot jointly satisfy the callee's ordered-access requirement.

## The hidden access at return

Ending a protector can affect another loan even after the last explicit access in the callee. For each relevant byte, remember the strongest access through the protected tag P or a descendant.

| History during this invocation | Effect at release on a competing branch |
| --- | --- |
| No access to this byte | No implicit access |
| At least one read and no write | Foreign read |
| At least one write, even of the old value | Foreign write |

The implicit access changes permissions without executing a second value store. In the fork's ordinary-byte model it applies to **incomparable** branches. A descendant returned through the protected argument is spared. The proof takes the set of affected branches as input. Establishing that this set faithfully implements the intended semantics is a compiler obligation.

### Why the watched loan alone forgets too much

Consider the [two-byte experiment](examples/end_access.rs). The array has two elements. P protects the second element. During the call, P reads the second element and optionally writes the same value back. Only afterwards does the callee create a competing mutable loan L at the first element. A raw pointer derived from L reaches the second element. Follow the second byte.

| Moment | P only read | P wrote back |
| --- | --- | --- |
| Before L exists | P remembers Read | P remembers Written |
| L is created at the other byte | L has a latent reservation here | L has the same reservation |
| P's protector ends | Foreign read leaves L Reserved | Foreign write disables L |
| Caller tries a write through L's path | Permitted | Forbidden |

The creation read for L covers element zero only. The distinction between the allocation and the initially designated range matters here. This example exercises a specific model of raw-pointer derivation. It gives no general license to access storage outside a reference's range.

The watch for L alone sees identical prefixes from L's birth. To predict the last write, it needs information from **before** that birth. We therefore also watch one potential releasing tag P. With several arguments, apply every required end access while the other protectors are still in force. Clearing them one by one too early could conceal a conflict.

## Which branches feel the end access?

Freeze the tree just before a protected argument P returns. For one ordinary byte, suppose P has recorded a write. The branches below show possible positions for L. The diagram describes ancestry alone. Whether a particular permission is reachable depends on the earlier accesses.

```text
             X   ancestor
             │
      ┌──────┴──────┐
      P*            C   competing branch
      │             │
      R             U   below the competitor
      │
      K   below the return path
```

P's strongest access came from somewhere in its subtree. **It is not a fresh write to memory.** In the fork, the implicit effect propagates to competing paths. A second ordinary write through P would treat even R as foreign to that write and could destroy the result being returned.

### Try each position for the watched loan

The [release predicate](../../vstd/loans.rs#L332) answers two ancestry questions. Does the pointer for P have L on its path, including P itself (`below_loan`)? Was P already strictly above L when L was made (`protector_above_loan`)? Evaluate both **for the same watch**.

| L | P's path includes L | P strictly above L | Fork's end effect on L |
| --- | --- | --- | --- |
| X | Yes | No | Skip the ancestor. |
| P | Yes | No | Skip the source itself. |
| R or K | No | Yes | Spare descendants. |
| C or U | No | No | Check the foreign write for an open L. |

If L is an unprotected reservation at C, it becomes Disabled. If L is protected and already accessed this byte, a disabling write would fail the release check itself. With a read history instead, apply the foreign read rule. With no history there is no action at this byte.

First prove `leave_ok`, then apply `end_access`. Keep all protectors of this frame live until every end access has been checked and applied. Only then call `unprotect` for each of them.

This is the fork's rule for incomparable branches. [Miri's traversal](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/tree.rs) also visits the source and ancestors. Equivalence on the supported fragment needs justification beyond the Lean proof of monitoring.

## Why one loan and one protector?

Try to build a checker that tracks only the permission of L. Give it the address, the final bytes and the fact that a protector ends now. Here are the two executions from the previous example, stopped just before return.

```text
                   byte 1 of the same allocation
                      /                    \
        P  protected argument          L  competing loan
           created first                  created later

                 read-only run             write-back run
bytes                 7                         7
L at byte 1       Reserved                  Reserved
L protected?          no                        no
event now         release P                 release P
```

The input to this checker is identical in both runs. Its answer must therefore be the same. If it preserves L in both, it can approve the invalid final write. If it disables L in both, it rejects the safe one. Inspecting the value 7 more carefully cannot help. **The missing information belongs to P's past.**

One could save a history for every protector. A library can be called under arbitrarily many outer protectors, however. That solution brings back a growing table. Instead choose two names independently before execution.

- **L is the loan whose permission may be damaged.** Track whether it can still authorize the next access, whether it is protected and whether it has touched this byte.
- **P is a possible cause of that damage.** Track whether it was created, whether it is protected and the strongest access through its subtree at this byte. This history starts even if L does not exist yet.

The roles are independent. L can itself be protected. P can be anywhere in the tree. Always choosing L's parent would miss the competing branch in the picture. Choosing P only when L is born would miss the write. Tracking P alone would forget which permission to update.

### What if we pick the wrong protector?

In the write-back run the watch on L with an unrelated P can allow the final write. The watch pairing L with the releasing tag rejects it. The program has to satisfy **both**, because the proof is universal. With just the two names above, the [Lean example](lean/Protectors.lean#L374) examines all four ordered pairs. Only the pair that watches the victim and the right cause rejects.

One example establishes the need for history in this encoding. It does not prove that two names suffice for any sequence of releases. The proof below tackles exactly that question.

## One monitor with two independent roles

The fork represents both roles in **one** ghost [`Mon`](../../vstd/loans.rs#L49). Think of it as one row of the conceptual table indexed by allocation, byte, L and P. The proof ranges over all rows. A single verification condition refers to the chosen row.

| Fields | Question they answer |
| --- | --- |
| `allocation, byte` | Which allocation and byte are we observing? |
| `loan, loan_permission` | Which loan is being checked? Is it not yet created, open with a permission, or ended? |
| `loan_accessed, loan_protection` | Has L or a descendant accessed this byte? Is L unprotected, weakly protected or strongly protected? |
| `protector, protector_created, protector_active` | Which potential releasing tag are we following? Has it been created and is it still protected? |
| `protector_history` | Has P's subtree done nothing, only read, or written at least once at this byte? |
| `protector_above_loan, protector_is_cell` | Is P strictly above L? Is P a shared interior-mutable path at this byte? |

The loan name is a ghost triple of integers. Freshness matters even in loops and repeated calls. Reusing a name while its earlier meaning is still observable could make a stale pointer appear live.

### Recover ancestry without traversing the tree

Each pointer carries two Boolean facts. `below_loan` says L lies on its path to the root, including itself. `below_protector` says the same for P. When a child is created it inherits the parent's bits and sets the bit for its fresh name if selected. When L is born, record the parent's `below_protector` in `protector_above_loan`.

Now let a protector end. The [release check](../../vstd/loans.rs#L332) first asks whether the ending name equals the selected P. At an ordinary byte touched through P, the pointer for P tells us whether L is above it or equal to it. The saved `protector_above_loan` tells us whether P is above L. If neither holds, they are on competing paths. Apply the appropriate foreign action to an open L, including the check for L's **own** protection.

Only L needs the full permission state in this row. To check whether an earlier access through P was itself legal, there are also rows whose L is that tag. This division is what lets a pair of names stand in for a forest.

## What the solver checks for a read

A concrete interpreter can keep the tree for one execution. A symbolic verifier must handle arbitrary callers, loops and allocations. At function entry the caller might already hold any number of loans. How can the proof mention the one that a future write might invalidate?

Choose `I = (A, B, L, P)` with allocation A, byte B, loan L and independently selected potential protector P. Fix the choice for the entire execution. The names may refer to future loans. Prove the instrumented program for **every** legal choice. This is the demonic part of the construction. A counterexample needs only one choice that witnesses a failure.

### A read through r, step by step

1. Check the entire requested range against its allocation, together with the operation's other validity requirements. A watch on another byte cannot excuse an invalid operation.
2. Test whether r reaches the chosen allocation and byte. On a miss, this ordinary read leaves the local permission state unchanged.
3. On a hit, inspect whether L is on r's ancestry path. Use the own-read rule if it is and the foreign-read rule otherwise. Check the guard **before** updating permission.
4. Record an access through L when appropriate. Independently record a read through P when P is on the path. Never downgrade a previous write to a read.

For example, suppose L is the shared loan of x, and the final reader D descends from L. A write via the owner is foreign to L. Once L is unprotected the write can disable it. The read through D is own for L and fails. A watch on unrelated storage may pass the same program. That does not rescue the universal proof.

### What the solver sees

An SMT solver tries to find inputs and choices satisfying the path assumptions that make a check fail. The instrumented program exposes a fixed set of fields, range comparisons and Boolean ancestry tests. At a loop head the verifier must establish an invariant initially and preserve it across every backedge for the same arbitrary choice. It cannot pick a fresh convenient loan on the next iteration.

This avoids encoding a growing forest at each program point. Per-pointer metadata, verification conditions, loop invariants and solver search still cost work. The representation result motivates a scaling hypothesis. Test it by varying reborrow depth, live aliases and call depth at matched coverage, measuring solver work, memory and timeouts separately from provider reuse.

## Where precision comes from

Rustc uses [two-phase borrowing](https://rustc-dev-guide.rust-lang.org/borrow-check/two-phase-borrows.html) for selected implicit mutable borrows. We apply permission reasoning to all references in scope. In particular, ordinary mutable borrows can start reserved even when written explicitly as `&mut`. An own write activates the affected bytes. Shared references retain shared permissions.

The [loop regression](../../rust_verify_test/tests/loans/fixtures/composed/loop_reserved.rs) takes `m = &mut x`, repeatedly reads x through the owner, then writes through m. Rustc rejects the owner read. The loan checker verifies this case because m remains reserved. Moving a write through m into the loop before the owner read makes a subsequent iteration fail, because the intervening owner read freezes the active loan.

The key difference is when the verifier must establish exclusivity. The first program needs no write permission during its owner reads. Requiring immediate writability at every mutable-reference boundary would reject useful calls. The [mutable return control](../../rust_verify_test/tests/loans/fixtures/clauses/mutable.rs) makes that distinction explicit. The provider proves readability at exit. Asking for unconditional writability fails.

A second source of precision is the ability to reason about **which branch actually ran**.

```rust,compile_fail,E0506
fn read_other(c: bool) -> u32 {
    let mut a = 1;
    let b = 2;
    let r = if c { &a } else { &b };
    if !c { a = 5; }
    *r
}
```

Rustc rejects the assignment. On the only path that writes a, r points to b. The experimental verifier proves that implication. Change the guard to `if c` and the same write disables the selected loan. The [paired test](../../rust_verify_test/tests/loans/fixtures/composed/branch_correlated.rs) requires rejection at the read.

These are concrete gains in verification precision. They do not change what rustc will compile. Our target is full value and path sensitivity wherever the proof has the relevant facts. A contract that forgets the selector may lose this proof at a call boundary.

## Why checking one watch can be enough

The central objection to the whole approach is simple. If a monitor can forget some events, what prevents every monitor from forgetting the event that matters? The proof must explain **how a witness survives**. Merely observing that a bad access happens somewhere does not establish that a small monitor still knows enough to reject it.

The [framing note](POINTWISE-FRAMING.md) derives preservation and write footprints and compares explicit and implicit dynamic frames.

### Start with a fixed execution

In [Pointwise.lean](lean/Pointwise.lean), a machine has a state, a guard saying whether the next event is allowed, and a transition saying how the state changes. A trace is safe if each guard holds at the point where the event occurs. After the first failed guard there is no need to reason about later events.

Imagine the full state as a table of permissions for every loan at every byte. A local state holds one observation. We supply both machines with the **same ordered events**. In particular, branch decisions, locations and identities cannot depend on which loan we are checking.

| Proof obligation | What fails if it is missing |
| --- | --- |
| Initialization relates the full state to the collection of local states. | A monitor could start with permission that the program never had. |
| Detection says that if all local guards pass, the full guard passes. | Every monitor could approve an invalid access. |
| Preservation says that taking an allowed step keeps the states related. | A write could invalidate a loan in the full tree while all monitors forget the write. |

The [soundness proof](lean/Pointwise.lean#L50) proceeds by induction on the trace. At its head, detection establishes that the full operation is safe. Preservation restores the starting hypothesis for the tail. Equivalently, take the first failing operation in a proposed execution. All earlier operations kept the relation intact, so some monitor must object at or before this failure.

If every local step computes exactly the corresponding part of the full state and the guards agree in both directions, the verdict is exact. Protector release poses a harder problem. A monitor watching P skips end accesses issued by other protectors. Its local state can be more permissive than the real one.

## Why a missed release does not defeat the proof

[Protectors.lean](lean/Protectors.lean) fixes a byte and a loan L. Imagine one row of views, each watching L with a different possible protector P. The implementation needs one arbitrary pair. The proof can reason about the family of all such pairs.

Call the full permission q and the permission remembered by one view p. The [family invariant](lean/Protectors.lean#L231) requires exact histories for both watched names, allows only the following discrepancies, and requires **at least one P for which p equals q**.

| The view remembers | Full permission | Why this can happen |
| --- | --- | --- |
| Reserved | Conflicted | The view skipped a competing end read. |
| Active | Frozen | An unprotected active loan missed a read. |
| Any created state | Disabled | A release disabled L. L was unprotected or had not accessed this byte. |

The final qualification matters. An accessed, protected loan cannot silently disappear. Disabling it would have failed the guard.

### Who witnesses the next failure?

**Ordinary access.** All views of L receive the same own or foreign action. The exact view checks the true permission. The proof checks the permitted discrepancies case by case so that no other view rejects a step the full machine permits. On a permitted step the exact view stays exact.

**Release by S.** Only the view with P equal to S processes the end access. It knows S's history, even when its own permission for L lags. The [release argument](lean/Protectors.lean#L136) shows that the foreign-access guard agrees across the allowed discrepancies. If the full permission changes, applying the release makes this particular view exact. If it does not change, the old witness survives. The other views can lag only in the listed ways.

The proof can identify a different exact member after a release. No monitor switches identity or reconstructs history. Even when different releases cause successive changes, an exact member survives each permitted prefix.

The proof then ranges over all bytes and adds a separate check for the common guard. This last check matters even for operations of zero width. Together they give the [whole-body reduction](lean/Protectors.lean#L443) for the modeled events.

## What changes when a function body is hidden?

A fixed trace already tells us which branch a callee took. A caller using only a contract must consider **every permitted return**. Its next instruction may depend on the return value. This is why a proof about traces alone cannot establish modularity.

[ModularLoans.lean](lean/ModularLoans.lean) models an action with an entry safety condition and a relation describing normal exits. Safety includes what happens *inside* the action, even if it never produces a result. At exit, ordinary values and visible choices are shared. Each watch has its own outgoing monitor state.

### Two obligations for replacing a body

1. **Admission.** Under the invariant, if all the summary's entry checks pass, the full operation is safe. A provider must prove safety from the published assumptions. Adding an assumption privately inside the provider would invalidate this implication.
2. **Exit coverage.** Pick any actual exit. For its **one shared output**, the local postconditions must permit a family of exit states related to the real final state. They may admit extra outcomes. They may not omit the one that happened.

To compose a call and the rest of a program, pick an actual call outcome. Coverage provides a related family of monitors. The caller already had to prove the continuation for every allowed outcome, including this one. The invariant lets the argument continue with the same shared result. This is the key step in [composition](lean/ModularLoans.lean#L103).

### What the theorems buy us

[`modular_sound`](lean/Protectors.lean#L457) combines the established invariant for the modeled machine with two hypotheses. Every provider implements its summary at every watch, and the caller verifies against those summaries at every watch. The conclusion is safety of the caller executing the modeled bodies.

[`modular_exact`](lean/Protectors.lean#L466) additionally requires reverse refinement of each provider summary. This rules out the loss of precision introduced by a looser contract. A safe caller rejected under an overapproximation can be consistent with the first theorem.

The theorem starts with events and affected branches supplied by the frontend. The base instance models ordinary bytes and fresh names. The disposal extension (`docs/loans/lean/Deallocation.lean`) adds weak and strong protection and one allocation lifetime. Event extraction, interior mutability, allocation reuse and the compiler's solver translation require separate justification.

## A contract can lose the right answer twice

Suppose a function preserves an ordinary Boolean y. At entry y is true. We decide to promise that y is unchanged only when the chosen watch looks at its location. What can a caller prove?

| Proof context | Allowed values of y on return |
| --- | --- |
| Watch observing y | true |
| Watch elsewhere | true or false |
| Both constraints used together | true |

A client checked with one arbitrary watch must also succeed in the second row. The fact available to the first watch cannot rescue it. Publish the ordinary equality at **every** watch. This is the difference between checking every store in a body and assuming an exported fact after an opaque call.

[`Agree`](lean/ModularLoans.lean#L196) says that on an admitted input each watch permits the same set of shared outputs after hiding its local state. For the model that conjoins the same summary at all watches, this characterizes when an individual allowed output can also be realized jointly. It says nothing by itself about whether the provider honors that summary.

### The second loss is correlation

Now a provider chooses a bit and leaves exactly the corresponding loan readable.

| Shared result | Loan 0 | Loan 1 |
| --- | --- | --- |
| 0 | Readable | Disabled |
| 1 | Disabled | Readable |

The caller reads the loan selected by the bit. A useful summary states for each watched loan i that it is readable on exit exactly when i equals the returned bit. Both watches allow both bit values. Each still knows which local permission goes with each value.

Drop that equation but retain the same set of possible bit values. The watches still agree on the outputs. Yet even checking all watches together now permits returning 0 with loan 0 disabled. The safe client loses its proof. The [two-loan counterexample](lean/ModularLoans.lean#L343) demonstrates why a contract needs a **joint outcome**.

There are two different mistakes here. Forgetting the equation admits too much and loses precision. Letting the verifier assume the convenient pairing without proving it can hide a real failure. The provider must justify the correlation that the caller uses.

## Modular direct calls

Verus is a deductive verifier. An author can give a function a precondition (`requires`) that callers must prove and a postcondition (`ensures`) that the function must establish. A proof can mention **ghost** data, which exists for verification and adds no runtime fields to the Rust value.

Start with two [named providers](../../rust_verify_test/tests/loans/fixtures/modular/provider.rs). One returns its input. The other returns a reference to an immutable static. Give both an input containing 7. Now write to the input and read the result. The first read is stale and the second remains valid. A lifetime tells us how long a reference may be used. A value equation tells us what it contains. Neither identifies the lender.

### What crosses the crate boundary?

| Participant | Obligation |
| --- | --- |
| Provider | For arbitrary admitted inputs and a fixed watch, check the body, every access, the result origin, visible stores and protector effects. Prove the postcondition on every supported normal exit. |
| Exporter | Publish the checked relation with its binders, argument positions and layout assumptions. Keep internal fresh names private. Distinguish a verified export from a trusted declaration. |
| Caller | Evaluate the actuals once in order. Establish admission and account for all permitted exits. A discarded result can still leave a changed monitor or store. |

A third provider, [`observe`](examples/observe.rs), always returns x and preserves the final value of y. It reads y and optionally writes the very same value back. For an initially reserved mutable loan on y, the read-only path leaves it Reserved. The write path makes it Active. A subsequent foreign read can now freeze it. A caller might discover the difference only on its next write.

The [checked scalar lemma](examples/watch_y.rs) proves this distinction for the modeled transition. The general body of `observe` still reports `returned_reference_needs_lowering`. This is a concrete limit. A proof about the transition cannot certify a compiler path that has yet to establish that transition for the provider.

A contract saying only “the result comes from x” would miss this effect on y. The same counterexample applies when the provider arrives as a callback.

## The structure of a loan contract

**One language describes every provider.** A contract is a logical formula built from ordinary Verus expressions, pointer observations, permission clauses and relations on monitor states. The structure below specifies the meaning and scope of those clauses. A function can mention any number of arguments, make different promises on different branches and compose the effects of other calls. No list of function shapes determines what it can say.

A *snapshot* records the state at one observation point. Write `(V, M) → (V', M')` for a normal call from entry before argument retags to exit after protector release. V and V' are shared across watches. M and M' contain both monitor roles for the same watch `I = (A, B, L, P)`. The allocation A, byte B, loan L and potential protector P remain fixed while permissions and histories can change.

| Clause | What it says | Which information it can use |
| --- | --- | --- |
| Requirements | When may the call begin? | Actual argument values and pointer records, lifetime and layout facts, resource tokens, entry monitor M. |
| Value guarantees | What can be returned or modified? | Saved inputs, ordinary result, outgoing stores, mutable snapshots and prophecies. The same facts hold across watches. |
| Origin and dependencies | Which path produced each pointer? Which resources must remain live? | Incoming and outgoing tags, spans, extents, selected fields, allocation identities and retained resource loans. |
| Permission guarantees | Which accesses are permitted at this boundary? | Named pointers and the state at the stated observation point. The public claim must hold for every watch. |
| Transition and frame | What can change for L and P, and what is preserved? | Both snapshots, the same I, shared branch choices, pointer paths, ordered events and private intermediate states. |

The clauses constrain **one relation**. A shared branch that chooses the result also chooses its stores and monitor effects. A guarantee about a later mutable value uses the existing prophecy machinery. A guarantee about permission at exit refers to M'. It cannot by itself establish the right to read after another call.

The public contract may hide internal retag names and intermediate states. It must still describe all possible visible effects on the selected L and P, including when the selected loan belongs to a caller several frames up. An unchanged component requires a proof of preservation. Omitting a constraint leaves the caller less information.

## Building a contract from primitives

The proposed language lets an author state a useful guarantee directly and lets inference produce a formula in **the same language**. The compiler proves the formula from the implementation. For a complex function, the author can supply a stronger claim and take on its proof obligation.

Here is the intended logical form. This is logical notation. Let V be the saved arguments, input store and resources. Let V' be the shared result, output store, resources and visible choices. Pointer records also have projections relative to I.

```text
requires  SharedEntry(V)
      and LoanEntry(I, V, M)

ensures   SharedExit(V, V')
      and Origin(I, V, V')
      and Transition(I, V, M, V', M')
      and LoanExit(I, V', M')
```

Each name stands for a formula written by the author or inferred by Verus. For example, a scalar result with no outgoing pointers may need only `true` for origin. A condition over shared inputs can guard a whole conjunction spanning multiple rows. General state relations live inside the scope of the fixed watch. Public clauses use the watch-independent interpretation explained below.

### What exactly must be proved?

**Provider.** For every legal watch and every admitted entry, justify every operation, including the implicit ones. Each real normal exit must satisfy the relation for the actual shared output and the resulting local states. A provider with no normal return still owes safety up to that point. A false postcondition cannot excuse an invalid access.

**Caller.** Establish the requirement for each invocation. Then take an arbitrary allowed outcome and prove the continuation. A single helpful exit is insufficient. A discarded return hides its value but still constrains the outgoing store, resources and monitor.

**Composition.** For a call followed by a second operation, prove the second requirement for every allowed first exit. Relate entry to exit through the same intermediate state. A shared value used to select a branch must stay the same across watches. Intermediate monitor states may depend on the watch. No author can forge a tag or assign a convenient permission.

The fork still has specialized summaries. The migration is complete only when new combinations of arguments, projections and branches can be expressed by composition without adding a matching compiler case.

## A discarded result still changes permissions

The [discarded-result regression](../../rust_verify_test/tests/loans/fixtures/interactions/watch_y.rs) has a provider whose result always comes from x. The action of interest happens through y.

```rust,ignore
fn touch<'a>(x: &'a mut u32, y: &mut u32, write: bool) -> &'a mut u32 {
    let v = *y;
    if write { *y = v; }
    x
}
```

For this example, take distinct ordinary scalars. Save the incoming write flag as b. Let X and Y be the protected argument paths for x and y. Let R be the return-place pointer. These names describe private witnesses for the following composition.

```text
M  → enter both arguments in order                 → M1
M1 → read through Y                               → M2
M2 → if b then write the saved value via Y
          else leave the state unchanged          → M3
M3 → prepare R below X                            → M4
M4 → end accesses for X and Y, then unprotect     → M'
```

Each arrow includes its guard. A contract must establish that the entry requirements suffice for all these operations. The return path is below x, the written value of y equals its entry value, and the transition uses the very same b. Caller delivery happens after M'. The diagram abbreviates internal retags but preserves the order the proof must justify.

### Instantiate the arbitrary watch

Choose L as an older unprotected shared loan of y and P as Y. The caller retains that loan, discards the returned reference to x, then reads y through L.

| Effect at the byte in y | b false | b true |
| --- | --- | --- |
| History through P | Read | Written |
| L after the explicit body access | Frozen | Disabled |
| End access through P | Foreign read | Foreign write |
| P after release | Unprotected | Unprotected |
| Last read through L | Permitted | Rejected |

This time the explicit write already disables L. In the earlier two-byte example L was created later, so only the end access exposed the difference. Both tests are needed. Looking only at the returned reference would miss both. The [test harness](../../rust_verify_test/tests/loans/interactions.rs) runs the indirect call with lifetime checking off so the old shared loan can overlap the mutable argument.

## The reference values Verus needs

Verus can reason about the contents of a shared reference much like the value it points to. For a mutable reference it also needs a *prophecy*, a logical value standing for the contents when the borrow ends. That future value lets a caller reason about its owner while a callee still has the mutable reference.

Consider a function that returns a mutable reference to a field. The caller can later change the field through the result. A specification can relate `final(owner).field` to the final value of that result. A tag answers a separate question. Is the operation through that result permitted at this moment?

### Extend the existing value representation

The following are the required logical components. The [typed leaf plan](../../vir/src/loan_check/physical/reference_value.rs) identifies selected producers before instrumentation. The [target VIR design](TYPE-AND-VALUE-DECORATIONS.md#reference-values-in-vir) extends this representation to every supported occurrence. VIR is the typed Verus intermediate representation. This pass leaves Rust's executable types and calling convention unchanged.

| Source type | Components carried together |
| --- | --- |
| `&mut T` | Existing mutable wrapper with current and future projections, plus a ghost `PtrInfo`. Preserve `old` and `final`. |
| `&T` | Existing shared value and metadata, plus a ghost `PtrInfo`. |
| `*mut T` | Mutable raw pointer value, including any wide-pointer metadata, plus a ghost `PtrInfo`. |
| `*const T` | Const-qualified raw pointer value and metadata, plus a ghost `PtrInfo`. |

A write to `*m` updates the current component. It preserves m's own tag and future component. A reborrow creates a child. A raw qualifier cast preserves provenance without granting write access. A move transports the associated record. A copy follows the retag rule for that operation. Equal pointee values do not make two tags interchangeable.

### Why packaging the tag matters

Suppose `slot` contains `Some(&a)`. Replace it with `Some(&b)`, where a and b both contain 7. The outer record still lives at the same address. Its payload now has b's pointer and provenance. A load must first check access to the slot, then recover the selected payload. `None` carries no reference. Reconstructing the origin from the integer would silently select the wrong lender.

The target is composition through ordinary field and variant operations. Current coverage includes selected [local replacements and enum matches](../../rust_verify_test/tests/loans/reference_values.rs). Updating a caller-owned slot across a call additionally requires a store effect in the contract.

## Tags, spans and allocation extents

A pointer needs more than a numeric address. The ghost record, [`loans::PtrInfo`](../../vstd/loans.rs#L64), combines four facts. Its tag is a dynamic loan identity. Its two ancestry bits relate that loan to the current watch. Its span describes the referent. Its extent describes the allocation containing the referent.

| Field | Meaning | When it changes |
| --- | --- | --- |
| `tag` | Dynamic loan name | A retag creates a fresh child. |
| `below_loan`, `below_protector` | Does the path include L or P? | A child inherits each bit or sets it when its own name matches. |
| `alloc, lo, hi` | Allocation and half-open span [lo, hi) | Projecting a field or taking a subslice changes the designated bytes. |
| `alo, ahi` | Allocation extent [alo, ahi) | Preserved within the allocation. Replacing the pointer can change it. |

A half-open interval includes its lower endpoint and excludes its upper endpoint. The byte count is `hi - lo`. For sized T, use target layout including padding. The type alone supplies neither the starting offset nor the allocation size. For a slice, use its logical count and element stride. For a string slice, use the byte count.

### Follow a subslice

Let a be a standalone array of four 32-bit integers starting at offset zero. Each element occupies four bytes.

| Expression | Designated bytes | Extent | Element count |
| --- | --- | --- | --- |
| `&a[..]` | [0, 16) | [0, 16) | 4 |
| `&a[1..3]` | [4, 12) | [0, 16) | 2 |
| Second element of the slice | [8, 12) | [0, 16) | 1 |

Keep offsets in allocation coordinates. Starting the middle row again at zero would confuse it with the first two elements. Shrinking the extent to [4, 12) would lose the identity of the surrounding storage.

Preserve `hi - lo = count × stride` wherever the layout applies. With five zero-sized elements the span is empty, but splitting at index six is still invalid. Preserve the count as metadata and check the index separately. Reading raw slice metadata must not read the pointee. Check offset arithmetic, allocation bounds and the access permission independently.

## What a Verus decoration can carry

Take two independent integers x and y, both equal to 7. Borrow each through a shared reference. The types of a and b agree. In ordinary Verus the specification can also equate their values. Yet writing to x can invalidate a while leaving b usable.

```text
                       Source VIR                  Ordinary value
a = &x                 Decorate(Ref, u32)          7
b = &y                 Decorate(Ref, u32)          7

                       Loan verification value     Erase
a                      (7, info for x)         ──► 7
b                      (7, info for y)         ──► 7
```

Mainline [keeps decorations in type identifiers](../../vir/src/sst_to_air.rs#L326) where needed for generic reasoning. It can [erase a decoration from the value sort](../../vir/src/sst_to_air.rs#L178). Giving the type a new decoration would give both references the same decoration. Applying a function to the erased 7 would also give the same answer twice.

### Preserve the distinction before it disappears

In the verification copy, form one typed value at each producer. Ordinary value reasoning sees its erasure. The loan checker sees the original path. An equality proof about the two integers must never let the solver replace the information for x with the information for y.

The [recursive VIR interface](TYPE-AND-VALUE-DECORATIONS.md#reference-values-in-vir) extends the existing mutable operations and makes the shared dereference explicit for instrumentation. It keeps Verus's [raw pointer view](../../vstd/raw_ptr.rs#L91), including address, abstract provenance and metadata. A Tree Borrows loan name identifies a particular path through an allocation. Several such paths can have the same address.

### A check on the translation

Run an ordinary operation on the erased inputs. Separately run the instrumented operation on the complete inputs, then erase its output. For an admitted deterministic operation the ordinary results and stores must agree. For example, replacing a with b can leave the integer 7 unchanged while changing which subsequent write would disable the reference. The reference migration must establish this property recursively through fields, variants and mutable updates.

## Where the tag lives in VIR

**Target representation.** Give every reference and raw pointer in the instrumented verification copy a typed wrapper. Keep the original payload operations. Add one ghost field holding the complete `loans::PtrInfo`. Its `tag` field supplies the dynamic identity. The public [`loans::Tag`](../../vstd/loans.rs#L118) is an opaque view for contract clauses. Storing another independently assignable tag would allow the two identities to disagree.

V translates executable values recursively. These four datatypes live in a private verification copy. Struct and enum fields, array elements, and both mutable snapshots can themselves contain translated values.

```text
V(&mut T)   = MutRef<V(T)>  { current: V(T), future: V(T), info: PtrInfo }
V(&T)       = SharedRef<V(T)> { value: V(T), info: PtrInfo }
V(*mut T)   = RawMut<T>     { pointer: *mut T, info: PtrInfo }
V(*const T) = RawConst<T>   { pointer: *const T, info: PtrInfo }

info : loans::PtrInfo
  ├─ tag : Loan                  dynamic identity
  ├─ below_loan, below_protector  relative to L and P
  └─ alloc, lo, hi, alo, ahi     geometry
```

For raw pointers, retain the pointee type as type information. Constructing the wrapper must never load the target or assume it holds a valid T. Keep the slice length or other wide metadata in the ordinary payload. Retain shared reference semantics even where ordinary lowering can erase the reference decoration.

### Projections have different clients

- **Value reasoning** uses the original payload. Preserve the existing entry snapshot for `old` and the prophecy interpretation of `final`. Neither operation creates a new loan.
- **Instrumentation** projects the complete PtrInfo before losing the typed path. Use it with the current Mon. Putting permissions inside each copy would let an old copy keep a stale permission after a write elsewhere.
- **Contracts** resolve `tag(r)` from the same wrapper for ancestry checks. Resolve span and extent from its geometry. Do this before ordinary equality can identify equal payloads. The public token cannot expose the chosen L or P.

The four [VIR type cases](../../vir/src/loan_check/physical/reference_value.rs#L11) are `MutRef`, a `Ref` decoration, primitive `Ptr` and a `ConstPtr` decoration. These are the source types. The private wrapper belongs to the verification copy.

## Construct, project and update a wrapper

Use the same operations for a local, a function parameter and a field selected by a match. Each constructor must justify the **pairing** of payload and provenance. Only the compiler introduces the ghost component.

| Source event | Required transformation |
| --- | --- |
| Borrow a place | Resolve the parent and projected span. Check the creation access and freshness. Derive the child PtrInfo, initialize the monitor and pair the new payload with that child. |
| Reborrow through m | Use m's current path as parent. Preserve the parent's future constraints. Give the reborrow its own identity and, for a mutable child, its own prophecy. |
| Move or copy | Move the complete wrapper. For a copy, propagate the record unless the event requires a retag. Make any retag explicit. |
| Change raw const qualification | Convert the ordinary payload, retain the record. Casting back to mutable never establishes permission to write. |
| Select a branch | Select the complete wrapper under the same guard as the value. Only unpack a variant after proving its discriminant. |
| Compare | Apply the source operation to the ordinary operands, preserving its existing value or pointer semantics. Exclude all ghost fields, including those nested in aggregates. |

For a shared borrow of an ordinary field, let q be the parent's PtrInfo narrowed to that field, k the new name and v its shared payload. The [borrow operations](../../vstd/loans.rs#L286) give the following construction.

```text
assert borrow_ok(M, q, k, Frz)
M' = borrowed(M, q, k, Frz, false)
r = Shared(v, child(M, q, k))
```

The last argument to `borrowed` becomes true for a protected argument retag. The child inherits q's geometry. Its tag is k. Its L bit is `q.below_loan || k == M.loan`, and similarly for P.

### Two assignments with opposite effects on provenance

Consider `m: &mut Slot`, where Slot has a field `item: Option<&u32>` and a counter. Let S name the path to the slot, A the stored reference's path and F the final slot value. Use B for the path delivered by the replacement expression.

```text
before         Mut( current = { 0, Some(Shared(7,A)) }, future = F, S )
m.count = 1    Mut( current = { 1, Some(Shared(7,A)) }, future = F, S )
m.item = Some(b)
               Mut( current = { 1, Some(Shared(7,B)) }, future = F, S )
```

Check each store through S at the affected field's bytes. The second store replaces A even though both integers are 7. A later match reads the slot through S. Dereferencing its selected payload uses the resulting path from B. Replacing `item` with `None` removes that path from the slot. Neither replacement by itself revokes independent copies of A.

## Carry the wrapper through SST and AIR

For a scalar store `*m = v`, save the operands once. The required solver semantics preserve the existing [current and future](../../vir/src/prelude.rs#L258) rules.

```text
assert access_ok(M, m.info, true)
M' = after_access(M, m.info, true)
m'.current = v
m'.future  = m.future
m'.info    = m.info
```

Only the pointee has a prophecy. If v itself is a reference, the entire incoming wrapper becomes the new current value. The [guard and transition](../../vstd/loans.rs#L234) use the same incoming state. Reassigning the variable m replaces its entire wrapper.

### What exists in the fork

The [Stage 2.4a working implementation](TYPE-AND-VALUE-DECORATIONS.md#stable-evidence-and-changing-state) builds recursive values and computes ghost state for a subset of executable VIR. For example, on a direct call with a translated body, the provider computes the result while its arguments are protected. It performs every end access before removing any protector. The caller receives the updated monitor and fresh-name counter even when it discards the result. The new path still needs coverage checks, erasure, solver lowering and the additional access assertions.

The [physical checker](../../vir/src/loan_check.rs) still uses a separate path for its proofs. Its [reference builders](../../vir/src/loan_check/physical/reference_value.rs) lower selected leaves to private pairs. These pairs are a migration detail. A successful legacy proof does not validate the new computations.

### What must become uniform

1. **VIR.** Establish the representation at every producer, including parameters, constructors, call results and imported stores. Keep resource checks on the original Rust move paths. Adding ghost fields must never make a mutable reference copyable.
2. **SST.** Preserve both projections through temporaries, branch joins, snapshots and [mutable resolution](../../vir/src/ast_to_sst.rs#L4364). Resolve the ordinary value and nested evidence together. Preserve the outer PtrInfo. Generate a guard before committing each monitor update.
3. **AIR.** Keep the [nested update path](../../vir/src/sst_to_air.rs#L2269) through the translated fields and `MutRefCurrent`. Rebuild enclosing fields on the way out. Check boxing, generic instantiation and equality at each boundary for accidental loss or exposure of provenance.

Late packing alone cannot recover a lender discarded earlier. Require a checked producer for each consumed PtrInfo. Report missing coverage at the source operation.

## From a Rust operation to a solver obligation

Follow the last instruction in `let r = identity(&x); x = 7; *r` under the experimental mode that checks loans in place of rustc lifetimes. The store can leave the ordinary value unchanged. The key question is which tag the final read uses.

1. **Resolve the operation.** The [loan pass](../../vir/src/loan_check.rs) works on typed VIR after mode checking and resolution inference. Distinguish a read of a reference slot, a read of its pointee, a reborrow and a metadata query. Each can mention the same source variable.
2. **Find the contract.** The [provider check](../../vir/src/loan_check/physical/shared_return.rs) establishes the return effect. A successful full provider run can [export it](../../rust_verify/src/verifier.rs). A selected client cannot assume an unchecked local body. Missing evidence must remain visible.
3. **Instrument the call.** The [physical pass](../../vir/src/loan_check/physical.rs) saves actuals, establishes admission and instantiates the effect on the incoming monitor. Use the transferred tag at provider exit and create the caller's delivery tag D. Keep the reference and D together once both are initialized.
4. **Lower the write and read.** The statement representation (SST) places each check before its update. The solver-facing representation (AIR) receives the resulting expressions. Under the watch on the shared lender, the owner write ends that permission. D's ancestry bit makes its later access own. The solver cannot establish the read guard.

In simplified notation, a read of a scalar through D produces the following obligations. The first concerns the complete span. The next uses the chosen byte. A guard failure is attributed to the source access.

```text
assert the requested bytes are within the allocation
if the watched byte is in the requested range:
    assert the own or foreign read rule allows this access
    update the permission and both histories
```

### A second kind of loan

A reference into a cell may rely on a separate tracked permission token held by a guard. Releasing the guard can invalidate that dependency even when no byte is written. A new guard need not revive the old loan. The [retained-resource checker](../../vir/src/loan_check/retained.rs) must follow the actual resource as well as the physical pointer. The [copied-pointer test](../../rust_verify_test/tests/loans/fixtures/dropped_bounds/stale_reader_copied_pointer.rs) checks the failure at the retained permission use.

## Who owns the storage when a call returns?

A function can borrow the caller's buffer, create a scratch buffer, return a new buffer or destroy a buffer it received. The signature alone rarely tells us which occurred. Ask two questions separately. **Which allocation is still live? Which paths may access it?** A live buffer can have disabled loans. A pointer with perfectly plausible bounds can point into dead storage.

```text
                         call entry         return
caller lends A        A ──────┬────────────────┬────── A
callee uses scratch B         │  B ───── ×     │
callee returns C              │      C ────────┼───── C
caller gives up D     D ──────┼─────────── ×   │
```

Each line is a possible lifetime. The cross marks destruction of storage. An argument protector normally ends at return even when its allocation lives on. Conversely, a callee can destroy its scratch storage before its protectors on other allocations end.

### What the fork already instruments

Consider a local integer whose address is taken. On [supported local paths](../../vir/src/loan_check/physical.rs#L821), the compiler gives its storage a dynamic name A and constructs an owner PtrInfo. For four bytes, the root tag and allocation are both A. The span and extent are both [0, 4).

```text
p = owner(M, A, 4)
assert fresh_ok(M, A)
M1 = after_alloc(M, A)
       ... borrows and accesses ...
assert dealloc_ok(M2, p)
M' = after_dealloc(M2, p)
```

When L selects A, [allocation](../../vstd/loans.rs#L315) opens an Active root. When P selects A, it records creation without protection. These tests compare names. Ordinary byte accesses also test allocation and range. The root's initial permission says nothing about whether a typed value has been initialized.

The [scope exit pass](../../vir/src/loan_check/physical.rs#L2250) saves a result where necessary and processes departing owners in reverse order. Saving a reference cannot prolong its local referent's life. The [SST regression](../../rust_verify_test/tests/loans/rules.rs#L445) checks that two allocations have two matching deallocation checks.

These events model storage lifetime. A local holding a heap pointer and its heap block are **two allocations**. Destroying the local slot alone cannot stand in for freeing the block.

## A contract for a fresh heap result

**Design extension.** Start with the existing [Verus allocator](../../vstd/raw_ptr.rs#L910). Its trusted contract requires a valid nonzero layout and returns a raw pointer, a tracked `PointsToRaw` permission for the range and a tracked `Dealloc` permission for the allocation. This implementation aborts on allocation failure. A fallible allocator would need a separate failure branch.

The missing step is to connect those resources to the same fresh identity used by the loan monitor. Consider a function `make(v)` that allocates four bytes, writes a u32 and transfers ownership. Assume the target's u32 layout. Use the following as logical notation for a successful return.

```text
shared outcome    fresh allocation A, pointer p, ownership of A
                  p.alloc = A, extent = [0,4), initialized value = v

for each watch I  exists M1, M2.
                    Allocate(I, M, A, 4, M1) and
                    Write(I, M1, root(A), [0,4), M2) and
                    Deliver(I, M2, p, M')
```

Here M1 and M2 are private intermediate states. Delivery includes any required result retags. The caller gets the appropriate initialized storage permission and the right to dispose of the block. The provider cannot retain a duplicate right. A raw allocation without the write would give the caller no initialized u32 to read.

### One allocation for all watches

Choose A once for the successful call. Its identity must be fresh across dynamic invocations, even inside a loop. Each watch then computes its own ancestry bits. Allowing each watch to invent a different A could let every watch deny it was the one that should observe the allocation.

A watch on unrelated caller storage must see its permissions preserved if this function touches only the fresh block. A watch on the new root must see creation. A caller that stores p in a struct must carry A and the ownership obligations along with the result.

An allocator may also deliberately leak storage. A leaked reference can outlive every input. The [leaked-result control](../../rust_verify_test/tests/loans/fixtures/dropped_bounds/box_leak_target.rs) exercises a conversion with missing origin evidence. The fork rejects that conversion. General fresh-result contracts remain to be implemented.

## What a function that frees memory must prove

Consider `dispose(p)` taking ownership of the block from `make`. The caller has kept a raw copy q. Copying the address gave it no second right to free the block.

```text
before call       p ──┐
                      ├── A  [0,4)   live
                  q ──┘
after disposal    q ───── A  [0,4)   dead
after reuse       r ───── B  [0,4)   live at the same address
```

### Admission and effects

1. **Recover the whole allocation.** Establish that A is live and the provider has authority to dispose of it. Run required destructors while their storage is live and account for their calls. For [raw deallocation](../../vstd/raw_ptr.rs#L950), supply the matching base address, size, alignment, provenance, complete raw range permission and deallocation token. A pointer to a field cannot justify freeing the enclosing block.
2. **Check the implicit write first.** Apply the ordinary write guard over the full allocation. Compute the resulting state before checking strong protection. A zero-length reference may have touched no byte at entry. Freeing through it can be the first access to a byte. A check against the old accessed bit would miss this violation.
3. **Consume ownership and end loans.** On success, consume the resources, mark A dead in the shared state and retire its tree. Skip its later release events. Preserve unrelated allocations unless another effect changed them.

The caller must reject a second disposal for lack of ownership and reject a dereference through q even after address reuse. A conditional disposal must use the **same branch** for the returned ownership, liveness and watch transition. If the caller cannot establish survival, it cannot safely access the block.

### Why a Box needs weak protection

A function may drop an owning Box argument. Strong protection would reject its own legal free. Omitting protection would allow a competing write to disable a protected, accessed loan. Weak protection keeps the ordinary access and release rules and omits only the extra strong-protector check.

The Lean model (`docs/loans/lean/Deallocation.lean`) proves the reduction under two policies for ordinary bytes. The [PLDI Rocq artifact](https://doi.org/10.5281/zenodo.15002703) checks all active strong protectors on the tree. [Miri](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/tree.rs) checks accessed non-Cell bytes after the write. An untouched zero-length child off the write path separates the policies. The Verus target here is Miri. The proof assumes correct paths, strength, byte domain and authority. It leaves address reuse, interior mutability and compiler lowering open.

## The contract language today

The [provider fixture](../../rust_verify_test/tests/loans/fixtures/clauses/provider.rs) shares one whole-referent clause between `identity(x)` and `project(x, y)`. Both use `ensures from!(r, x)`. The macro expands before the checker classifies the formula.

```rust,ignore
macro_rules! from {
    ($r:expr, $x:expr) => {
        verus_proof_expr!(
            loans::below_tags(loans::tag($r), loans::tag($x))
                && loans::span($r) == loans::span($x)
        )
    };
}
```

Ancestry establishes where the result came from. Span equality rules out narrowing to a field. A field projection needs the appropriate subspan instead. In a supported guarantee, name an incoming mutable reference with `old(x)`.

| Class | What the checker admits |
| --- | --- |
| Shared facts | Ordinary logic over values and supported observations `span`, `extent`, `same_alloc` and `disjoint`. |
| Opaque tags | Use `tag` directly inside `below_tags`. The shorthand `below(child, parent)` checks ancestry. Raw watch bits cannot select a branch. |
| Universal clauses | Combine `below`, `readable` and `writable` by conjunction, implication with a shared guard or a conditional on a shared fact. Selected body matches also work. |
| Contexts | Checked assertions, loop invariants, selected return guarantees and shared scalar reader requirements. General loan preconditions and public monitor transition relations remain open. |

For example, `flag ==> loans::readable(r)` is admitted when flag is an ordinary Boolean input. In a supported return guarantee, the provider proves it at exit. Its client may use that fact at the corresponding boundary. There is no general guarantee that the permission survives later operations.

## Why positivity alone is insufficient

A public permission F means that the local permission f(i) holds for **every** watch i. The compiler would like to replace F with f(i) while checking one arbitrary watch. A formula used in contracts has to survive that substitution twice.

- **As a goal**, proving the local formula at every watch must establish the public formula. A provider proving a guarantee and a client proving a precondition both need this direction.
- **As a premise**, the public formula must justify the local instance at the current watch. A provider using a precondition and a caller importing a guarantee both need this direction.

Consider two permissions F and G. This truth table is a test of the logical translation. It does not assume a particular Rust program realizes the table.

| Watch | f | g | f or g |
| --- | --- | --- | --- |
| First | True | False | True |
| Second | False | True | True |

**Disjunction fails as a goal.** Every watch approves one read, but neither read passes every watch. A guarantee `F || G` would be false. Both occurrences were positive. Allowing an existential choice of which pointer to read makes the same mistake. Each watch can supply its own answer.

**Negation fails as a premise.** Public `!F` is true because the second watch objects. Assuming `!f` at the first watch contradicts the actual local state. Similarly, public `F ==> G` is true because F is false, but the first local implication is false. A permission cannot be an ordinary branch selector.

**Conjunction and shared guards work.** Proving both permissions at every watch is equivalent to proving each universally. A shared Boolean guard has the same value at every watch. If guard is false, `guard ==> F` holds everywhere. If true, both interpretations require F. A conditional can therefore guard two complete clauses with the same saved choice.

The [checker](../../vir/src/loan_check/surface.rs) rejects unsupported formulas, including hidden uses in Boolean bindings and helpers. The [negative tests](../../rust_verify_test/tests/loans/clauses.rs) check the reason and location. Any extension must justify both directions or provide separate rules for proving and using the formula.

## From a checked reader to general effects

This [reader](../../rust_verify_test/tests/loans/fixtures/clauses/reader.rs) is checked today. The caller proves readability after evaluating the argument and before the protected parameter retag.

```rust,ignore
fn read(p: &u32) -> (v: u32)
    requires loans::readable(p),
    ensures v == *p,
{ *p }
```

The provider proves the ordinary shared entry already implies this requirement. A stale argument can fail earlier at its implicit reborrow. The proposals below extend the language to reusable definitions and explicit transitions.

### Reusable clauses

Classify definitions after expanding aliases. Preserve their class through imports and generic instantiation so a Boolean helper cannot hide a watch-specific permission.

```text
whole(r, x)  = below(r, x) and span(r) = span(x)
part(r, x, s) = below(r, x) and span(r) = s

ensures if take_left then whole(result, left)
                     else whole(result, right)
ensures readable(result)
```

For a subslice, use `part` and prove the element bounds separately. For a maximum, save the comparison including the tie rule as `take_left`. Use it to guard both the result and the effects.

### State what survives a call

A provider can describe an effect directly in its postcondition. For a helper whose only effect is a direct raw read through p, a proposed frame clause is

```text
ensures !loans::covers(p) ==>
    loans::monitor() == old(loans::monitor())
```

Here `covers` asks whether p designates the watched byte. Both sides refer to one fixed watch. The [worked contracts](LOAN-CONTRACTS.md#from-footprints-to-contracts) show how to constrain a hit as well. The compiler checks accesses in source order and accounts for implicit retags and releases. It can infer stronger endpoint facts for a client that needs them.

## Why a function pointer can lose an obligation

A direct call names a provider. A function pointer stores a callable as a value. A **coercion** converts a named function into such a value with a chosen pointer type. If the type forgets a condition used to justify the body, ordinary type checking at a later call may have too little information to restore it.

### Read the lifetime notation

A lifetime names a duration for which a borrow must remain valid. In `&'a T` that duration is a. The relation `'a: 'b` says a outlasts b. A reference with lifetime `'static` must satisfy the longest possible demand. In `for<'a> fn(...)` the **caller** can choose a fresh a on each invocation. A lifetime already fixed when the pointer is created is a different thing.

Consider a provider that just returns its second argument.

```rust
fn translator<'out, 'inp, T>(
    _proof: &'out &'inp (), value: &'inp T,
) -> &'out T {
    value
}
```

The first parameter is a reference to another reference. For the outer reference to remain valid for `'out`, its inner reference must remain valid that long. This supplies the implied premise `'inp: 'out`. The body can rely on it without reading the first parameter.

In the [type-only probe](examples/translator.rs) the destination pointer has this shape, where `'long` is already fixed.

```text
for<'a> fn(&'static &'static (), &'a T) -> &'long T
```

The first argument now relates two static lifetimes. It says nothing about the duration a chosen for the second argument. To justify returning that argument for `'long`, we still need `'a: 'long`. Supplying a long-lived first argument cannot make a short-lived second argument live longer.

This is the [rustc #25860](https://github.com/rust-lang/rust/issues/25860) problem in the example. If we blindly accept the promise, a caller could pass a local, let it die and read the returned reference. The provider might have proved a perfectly good equality of values at return. The later read can still be invalid.

## From a conversion to two calls

A sound checker can reject a conversion whose requirements it cannot justify. To support a useful restricted pointer, retain the missing premise in its contract with the binder that tells us when to instantiate it. We call this pending obligation a **residual**.

Follow one example with a result promised for `'static`. The source function has two nested proof arguments like the previous example, one for each candidate lender. It returns the left input. The destination type has independent call lifetimes a and b.

Copying f preserves both requirements (`'a: 'static` and `'b: 'static`) and the origin (the last argument). Each call instantiates the requirements afresh.

```rust,ignore
let g = f;
let first = g(&&(), &&(), r, l); // both inputs live for 'static
let x = 7u32;
let _ = g(&&(), &&(), &x, l);    // the right input is too short
```

In the [two-bound test](../../rust_verify_test/tests/loans/fixtures/interactions/two_bounds.rs) the first invocation supplies two static borrows. Either negative variation substitutes one local at the second call and discards its result. The checker must reject the invocation even when the short argument is the one **never returned**. A set of input requirements is not a list of possible result origins.

### Three proofs that cannot substitute for one another

- **Admission.** Does the provider accept these arguments under these lifetime, resource and permission requirements? Failure belongs at the conversion or call that needed the premise.
- **Origin and effect.** Does the body establish the promised exit? A function with the same lifetime signature could return a static. Another could return the correct input and change a different loan.
- **Later use.** Did intervening operations preserve the returned loan? An admitted call can still be followed by a stale access.

A restricted local use needs a separate justification. Prove the provider works for the shorter duration, track every dependent use and store, and prevent escape beyond that duration. A single successful read cannot establish a promise of static validity. The fork has selected bounded-use paths. A general theorem permitting arbitrary shortening remains open.

[The nested-binder test](../../rust_verify_test/tests/loans/fixtures/interactions/nested_binders.rs) gives the outer call and an inner callback their own lifetime each. Both can be numbered zero in their own scope. Retaining just a number could attach the outer obligation to the inner call.

## Assignment and the choice at a join

A Rust function signature tells us the argument and result types. A logical callable contract also tells us which calls are allowed and which outcomes must be considered. Keep this contract with the value as it moves through assignments, stores, arguments and returns. A function name alone cannot identify which contract reached a particular use.

### Assignment has two cases

When the destination has no contract yet, propagate the source contract. When the destination already promises an interface C, prove the source contract K **refines** C. Under the same binder substitution, input and watch, check both directions below.

```text
Pre_C(input)                         implies Pre_K(input)
Pre_C(input) and Post_K(input, out)  implies Post_C(input, out)
```

The destination's clients can make any call admitted by C. The provider must accept each one. An increment function verified only below 1000 cannot fill an interface admitting 1500. Conversely, every possible answer from K must satisfy C. A static-returning provider cannot promise ancestry from an arbitrary input even if the values always compare equal.

### A known choice is valuable information

```rust,ignore
let f: fn(&u32) -> &u32 = if c { identity } else { constant };
let r = f(&x);
if !c { x = 9; }
*r
```

Use the value of c **saved when f was selected**. If true, require the identity contract and use its entire outcome. If false, require the constant contract and use that entire outcome. The write is then confined to the path where r has an independent origin.

If the choice really is unknown, require both preconditions and allow the union of the two complete postconditions. This is conservative for a justified set of two providers. It can lose the proof above. Ask for a common annotation if the join cannot be inferred safely. Never choose the convenient target at the call, or take one provider's tag and the other's monitor state.

This disjunction is internal to the relation over whole outcomes. It does not admit a public disjunction of two universal permission clauses. The shared choice must have the same meaning across all watches.

## Why an applier needs a polymorphic contract

An *applier* is a function that calls a supplied callback. Ordinary Verus already lets a wrapper refer to the callback's own contract. The following is from the [checked callable example](examples/callables.rs).

```rust,ignore
fn apply_once<F: FnOnce(u64) -> u64>(f: F, x: u64) -> (r: u64)
    requires f.requires((x,)),
    ensures f.ensures((x,), r),
{ f(x) }
```

The predicates describe behavior without executing f. The tuple `(x,)` is the list of arguments. The wrapper checks the actual requirement and forwards the result relation. If a caller needs the answer 6, it must show that **every** allowed answer is 6. Merely showing that 6 is an allowed answer leaves other answers possible.

Now replace the integer callback with a pointer returning a reference. If the wrapper always promises “input or static,” a caller that supplied the static provider can lose the proof that a later write is safe. If the wrapper always promises the input, it makes a false claim for the static provider.

### Verify once, instantiate with the actual contract

Let K stand for the complete contract of the supplied callback. Prove the wrapper for arbitrary admissible K. At each client, instantiate K with the contract carried by that particular pointer. The wrapper must account for its own operations as well.

```text
caller entry
  → retag and protect the wrapper's arguments
  → evaluate callback operands and establish K's requirements
  → for every joint outcome permitted by K
      prepare the wrapper result and account for its stores
      perform end accesses and remove the wrapper's protectors
  → caller delivery
```

The second invocation of a callback starts with the first one's effects. It may fail a requirement the first invocation met. The contract must carry that state even if the first result was ignored. Forwarding a pointer to a second wrapper must preserve K's binders and pending obligations as well.

The [three-crate experiment](../../rust_verify_test/tests/loans/cross_crate.rs) checks a restricted interface. General reflection of loan contracts, inference across arbitrary storage and polymorphic appliers are Stage 3 work. Specialized callback rules must implement the common mechanism.

## Current evidence and next steps

| Stage | Established | Remaining work |
| --- | --- | --- |
| 1. Whole program | Lean reduction for the restricted event machine. Miri checks concrete schedules. | Prove correspondence between Rust operations and the events supplied to the model. |
| 2. Modular direct calls | Separate provider and client checks, selected reference wrappers, readable scalar inputs and return clauses. | General entry formulas, heap lifetime and store effects, broader layouts and replacement of specialized summaries. |
| 3. Higher-order calls | Selected conversion, invocation and residual checks. | General callable contracts, refinement, inference and composition through arbitrary value flow. |

**The current trust boundary matters.** Mode B uses `--check-loans --no-lifetime` for selected clients. Verified provider exports still require mode L with lifetime checking enabled. External bodies must honor their declared safety and contract obligations. Successful verification of an uninstrumented path cannot establish loan safety. Check coverage and the generated proof obligations for each relevant function.

**Stage 2.3.** The [reader tests](../../rust_verify_test/tests/loans/clauses.rs) check a named shared scalar input, a separately verified forwarding wrapper, discarded results and missing provider evidence. An [independent proof](../../rust_verify_test/tests/loans/fixtures/clauses/reader_boundary.rs) checks the admission implication. [Stage 2.4a](TYPE-AND-VALUE-DECORATIONS.md#reference-values-in-vir) is in progress. The current priority is to complete and validate the ghost computations before generating new assertions and generalizing the entry language.

The historical Stage 2.3 run matched all **182 loan test groups**, including the 180 Stage 2.2 groups, both reader groups and normally ignored controls. The later fail-closed baseline at the start of Stage 2.4a had **142 passing and 40 failing groups**. Several tests now stop at an earlier coverage diagnostic. Count rejected positive controls separately from proved safety. Four ordinary Verus compatibility targets passed 189 tests. The tests check behavior and selected generated obligations. A later proof should give the relevant VIR and SST fragments semantics in Lean and connect the compiler to the generic results.

## Reproduce the evidence

This design update describes the development workspace. The compiler, tests and formal models are versioned separately from this documentation change. Paths printed as code identify working files that may be absent in a documentation-only checkout. For reproduction, record the implementation revision and the model and harness versions used.

Read the results in three passes. First, check that the intended body and operation were instrumented. Then identify the exact obligation the prover discharged or failed. Finally, change one relevant fact and confirm that the verdict moves for the expected reason.

| Check | What to look for |
| --- | --- |
| Rust | The implicit two-phase receiver compiles. Its explicit neighbor fails. The lifetime translator is checked without running a dangling access. |
| Lean | The five modules compile. The audit checks the axiom dependencies of 86 named theorems. |
| Miri | The script compares 33 concrete mirror executions and both protector release histories. It checks the first invalid operation on failing paths. |
| Verus | Fourteen probes plus four variations check verdicts, physical coverage and diagnostics. The full loan suite is a separate run. |

From `verus/source`, use a debug build of the fork. The [check script](check.py) supports separate `--lean`, `--miri` and `--verus` runs. The combined run uses Lean 4.35.0, nightly Miri with Tree Borrows, and the local Verus executable.

```sh
source ../tools/activate
vargo build
python3 docs/loans/check.py --all
vargo test -p rust_verify_test --test loans -- --include-ignored --test-threads=8
vargo test -p rust_verify_test --test mut_refs --test mut_refs_old --test mut_refs_slices_arrays --test raw_ptrs
```

The [test guide](../../rust_verify_test/tests/loans/README.md) explains the modes and controls. Start with [reference values](../../rust_verify_test/tests/loans/reference_values.rs), [public clauses](../../rust_verify_test/tests/loans/clauses.rs) and [modular calls](../../rust_verify_test/tests/loans/modular.rs). For each successful proof, ask which specific change should make it fail.

For a reading copy, run `python3 docs/loans/build.py --pdf` with Pandoc and WeasyPrint installed. Open `docs/loans/book/index.html` for links into the checkout or `docs/loans/book/loans.pdf` for links to the repository branch. Add `--contracts` for the standalone contract guide or `--decorations` for the VIR design. Omit `--pdf` to build only HTML.
