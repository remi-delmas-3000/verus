# Writing and diagnosing loan contracts

Start with the [design decisions](src/decisions.md) for the implementation requirements and their regression cases.

**Design proposal for the fork.** Only the first section describes current
syntax. The examples marked *proposed* are decisions to test with authors
and implementers before committing to syntax. None is an escape hatch
from proving the stated fact.

See the [Stage 2 representation decision and proposed primitives](LOAN-CONTRACTS.md). The examples below sketch author intent. Exact names and signatures remain provisional.

## What works in this checkout

This example passed mode B at `626abfcc`. The provider was
`shared_scalar_return_instrumented` and the caller was
`local_frame_instrumented`. Save the block as `loop.rs` and run
`target-verus/debug/verus --check-loans --no-lifetime --output-json loop.rs`
from a built `source/` directory.

```rust
use vstd::prelude::*;
use vstd::loans::{span, readable};

verus! {
fn forward(x: &u32) -> (r: &u32)
    ensures span(r) == span(x),
{ x }

fn read() -> u32 {
    let x = 7u32;
    let r = forward(&x);
    let mut i = 0u32;
    while i < 2
        invariant i <= 2, readable(r),
        decreases 2 - i,
    { let v = *r; i += 1; }
    *r
}
}
fn main() {}
```

Replacing the loop with `assert(readable(r));` also passed. Two small
changes to that straight-line version failed.

| Change | Observed behavior | Lesson |
|---|---|---|
| `assert(!readable(r));` | Rejected at the observation, requiring a positive conjunct. | A single watch cannot establish the negation of a universal permission. |
| Replace the provider's guarantee with `ensures readable(r),` | Rejected with “this public postcondition supports span observations”. | Body support for a predicate does not imply exported contract support. |

Current [surface validation](../../vir/src/loan_check/surface.rs) and
[spatial contracts](../../vir/src/loan_check/public_spans.rs) support
selected named references and shapes. Use `span`, `extent`, `disjoint`,
`span(s).elems(i, j)` and positive `below`, `readable`, `writable` as
described in the [user guide](VERUS-LOANS-USER-GUIDE.md#refer-to-permissions-in-a-proof).
An equal byte span alone gives no ancestry guarantee.

For an ordinary callback, `requires f.requires((x,)),` admits that call
and `ensures f.ensures((x,), r),` forwards its result relation. These
are specification predicates over the callable value. They work for
`FnOnce`, including `Fn` and the supported subset of `FnMut`.
[Checked examples and negative controls](WALKTHROUGH.md#passing-a-contract-through-a-higher-order-function)
show how to constrain every allowed output. Ordinary reflection alone
does not expose the monitor's effect.

## Proposed author workflow

Start with plain Verus. Infer candidate effects from the typed body and
prove them for all legal inputs and watches. Provide an explanation view
showing the inferred summary, required premises, all remaining obligations
and the first point where information was lost. Authors should add only
the fact their client needs, without having to restate the whole trace.

| Situation | Default | Smallest author intervention |
|---|---|---|
| Concrete direct function or known pointer | Check the body, retain its proved guarded effects, issue no extra executable operations. | Publish a stronger observation when a downstream proof needs it. |
| Library with private branches | Export a sound relation hiding private choices. | Describe a public selector, projection, preservation property or reusable lemma. |
| Higher-order function | Use only the default guarantees established for the admitted target set. | Require a verified callable refinement or forward the exact input contract. |
| Moving cursor or loop-carried token | Infer stable tags, freshness and frame facts. | Add an inductive range, permission, ancestry or resource invariant. |
| External implementation | Rely on the safe signature, declared promises and documented defaults. | Explicitly publish any stronger trusted effect. Identify it as trusted at use sites. |
| Unsupported lowering | Report the first unsupported operation and dependent proofs. | No amount of extra postconditions repairs a missing compiler event. |

An author annotation on checked code is a **goal**. A loop invariant
requires initialization and preservation. A callback precondition is an
obligation for the supplying caller. A stronger provider guarantee must
be proved on every admitted path. Safe public APIs must establish
internal safety requirements for all clients admitted by the public
type and protocol. They cannot quietly shift an extra safety premise
onto unverified callers.

## Proposed surface

Use ordinary `requires`, `ensures`, `invariant` and `assert`. Use
`loans::` for spec-only observations. All new names below are illustrative.
Keep explicit proof syntax separate from human-readable diagnostic text.
No author assigns the watch, monitor, dynamic loan names or generation bits.

### Inspect before annotating

*Proposed* · An explanation command such as
`verus --check-loans --explain-loans observe example.rs` should answer a
question about one function or source location. For the write-back example,
this is the desired presentation **after** the provider is supported.

```text
observe(x, y, write_back)                          checked body
  result       shared reborrow of x, same span
  entry        protect the shared x and mutable y arguments
  body         read y, then write y if write_back
  return       transfer the reference, end accesses, release protection
  caller       retain the result's dependency on x
  source       inferred from the body and proved on both branches
```

The first four lines summarize ordered events. They do not license a
frame for unmentioned observations unless the effect is marked complete.
For this example **today**, report the missing return lowering and the
affected return expression. Never print an unproved candidate as checked.
Distinguish inferred and proved, explicitly stated and proved, imported,
trusted, and still required. A client can request the *published* view,
which hides private branches and temporary names. An agent should receive
the same information in JSON with links to the originating clauses.

### 1. A provider and its result

*Proposed* · Let a provider publish a stronger origin when clients need it.

```rust
fn forward<'a>(x: &'a u32) -> (r: &'a u32)
    ensures
        *r == *x,
        loans::span(r) == loans::span(x),
        loans::below(r, x),
        loans::readable(r),
{ x }
```

A shared-reference return is observed at transfer, after provider exit
effects, before the caller's own subsequent actions. For a mutable input
use `span(old(p))` for its entry geometry. `final(p)` retains its ordinary
Verus meaning. It is not the outgoing monitor. For projection, use
`below` with a subspan. For a reference loaded from a field, refer to
the stored pointer's ancestry, not the field slot. A proposed
`loans::fresh_allocation(r)` means a new root since entry that remains
live on return. A new child tag on an old root cannot satisfy it.
A static is an existing root, even if unseen by the client.

A proposed `loans::retains(r, perm)` records a separate dependency on a
tracked place or field. The call must supply the right ownership or loan
and the caller checks continued validity at each dependent use. A positive
permission clause only promises the specified access at the observation
point. It does not enable permanent access or confer ownership.

### 2. Effects on an arbitrary watch

*Proposed* · Use a named, pure relation for complex effects. `loans::entry()`
and `loans::exit()` are immutable projections of the same hidden watch at
the call boundaries. In a provider's postcondition they denote this call.
Inside a nested callback specification they denote that callback's call.

```rust
ensures
    loans::below(r, x),
    observe_effect(loans::entry(), loans::exit(), x, old(y), write_back, r),
```

For the [write-back example](WALKTHROUGH.md#same-returned-reference-different-effect-on-the-watch)
the relation must allow the effect on y even though the result comes
from x. A useful *partial* author guarantee is that for a watched byte
of y reached through an initially Reserved unprotected ancestor, that
permission is Active after the write and Reserved otherwise. All other
components are constrained by the checked summary or remain unknown.
A partial clause alone cannot authorize inserting a complete identity
transition. In particular, `*final(y) == *old(y)` does not exclude writes.

Let library authors define such predicates against an abstract read-only
view exposing the watched allocation, byte, permission, protection and
ancestry observations. Bind a single watch universally over the entire
proof. A query about the current watch is local. Exported `readable(r)`
means every watch permits that read. Restrict universal observations to
positive clauses, optionally guarded by ordinary input facts such as
`take ==> loans::below(r, x)`. Never infer `!readable` from absence of a
proof. Permit ordinary Boolean operations on geometry. Only the compiler
creates transitions. An agent may propose a named relation, but the
implementation must prove it before a client can rely on it.

### 3. A function pointer and a higher-order consumer

*Proposed* · Name a reusable contract as a predicate over a callable. Keep
ordinary input and output clauses on the existing `call_requires` and
`call_ensures` interface. Here `loans::refines` is elaboration syntax for
two proof obligations, never an unconstrained predicate or a cast.

One possible declaration form is a signature with no executable body.
The marker defines a contract template. It creates neither an executable
function nor an axiom that any implementation meets the template.

```rust
#[verifier::call_contract]
fn ForwardU32<'a>(x: &'a u32) -> (r: &'a u32)
    ensures
        *r == *x,
        loans::span(r) == loans::span(x),
        loans::below(r, x),
        loans::readable(r);

fn use_forward<'a>(f: fn(&u32) -> &u32, x: &'a u32) -> (r: &'a u32)
    requires
        f.requires((x,)),
        loans::refines(f, ForwardU32),
    ensures loans::below(r, x),
{ f(x) }

let f: fn(&u32) -> &u32 = first;
proof { assert(loans::refines(f, ForwardU32)); }
```

`ForwardU32` denotes the stated guarantees universally quantified over
the lifetime and hidden watch, together with the default safety contract.
It promises no particular transition on unrelated memory. A consumer
needing such a frame must require an additional proved effect. The
compiler must retain a sound set of possible transitions even when the
template specifies only the result.
Check `Pre_interface ⇒ Pre_provider` and `Pre_interface ∧ Post_provider ⇒
Post_interface` under the same substitutions. The provider outcome
includes result, tag, stores, environment, retained loans and outgoing
monitor together. The assertion merely requests a proof. It cannot
change the pointer's authority.

Passing `second_static` should fail here because `below` is too strong.
Passing it to a consumer that needs only a readable result can succeed
with a proved weaker effect. At a join, preserve the selector when known.
For `FnOnce` account for consumed captures. For a future stateful
`FnMut`, relate the before and after environments across each call.
Do not silently reuse the current preservation assumption on new cases.

### 4. A restricted pointer carrying a residual

*Proposed grammar sketch* · The attribute below binds to a typed local.
Its lifetime names are scoped by the destination binder and the
surrounding function. They are never parsed from diagnostic strings.

```rust
#[verifier::call_requires(for<'a> loans::outlives::<'a, 'env>())]
let f: for<'a> fn(&'static &'static (), &'a T) -> &'env T = translator;
```

Normally infer this obligation from the provider. An explicit clause can
name what must be preserved. It cannot discharge the condition. Resolve
the binder by position, preserve captured regions, and attach it to
the restricted value's ordinary call precondition. Copies preserve it.
A return, store or higher-order parameter must carry the restriction in
its exported contract or prove it redundant at that boundary. A public
bare pointer cannot discard it. Check each invocation, including discard,
at the actual justified extent. Never infer a result origin from this
clause. This syntax needs frontend design and implementation. Using an
existing scoped Rust binder is preferred over inventing a lifetime logic
in ordinary spec expressions.

### 5. A moving loop cursor

*Proposed* · For a mutable byte slice, let `original` be a saved span
before a loop and `done` the number of bytes already processed.

```rust
invariant
    done <= n,
    cursor.len() == n - done,
    loans::span(cursor).alloc == original.alloc,
    loans::span(cursor).lo == original.lo + done,
    loans::span(cursor).hi == original.hi,
    loans::writable(cursor),
```

At entry prove the full span and write permission. At the backedge,
show that the new cursor excludes the byte just written and retains
the high bound, allocation and permission. At exit use the invariant
and the negated guard. Test empty slices and zero iterations. If only
the next element is written, a smaller guarded element permission may
suffice. A generator must not propose a stronger requirement blindly.
The cursor transfer and general saved-span example are design targets.
The fixed-reference loop in the first section is the current positive control.

## Proposed diagnostics

### Start with the failed operation

Each message should answer four questions in order. What did I try to
do? Which fact was needed? Where was it lost or contradicted? What
can I change? Use one primary span at the earliest unjustified operation
and short secondary labels for creation, transfer and loss of evidence.
Show a loan number or SMT term only in expanded details. Distinguish a
possible path, an induction failure and a witnessed execution.

The examples below are **target messages**, not output captured from
today's binary. Codes are proposed stable identifiers. Site names refer
to the [existing fixtures](../../rust_verify_test/tests/loans/fixtures).

```text
error[LOAN001] cannot prove that reading through r is permitted
  --> exec_lender_written.rs:18:5   *r
   16 | let r = f(&&(), &x);        r borrows x through the call result
   17 | x = 6;                      this write ends that loan
 help: finish reading r before the write, or borrow x again afterwards
```

Emit that explanation only when the origin, write and resulting loss
are established. If a summary is missing, stop at the call instead.

```text
error[LOAN002] cannot check the effects of this call
  --> exec_lender_live.rs:17        f(&&(), &x)
 note: lifetime_translator has a result dependency but no verified
       transition for this invocation
 help: verify and export the provider's effect, or use a supported direct call
 scope: the physical proof of reader is incomplete
```

```text
error[LOAN003] callback may return a reference outside its argument
  --> use_forward(second_static, &x)
 required here: ForwardU32 promises below(result, x)
 provider: second_static returns &SEVEN
 help: supply an argument-derived provider, or weaken the consumer's
       requirement if it only needs to read the result
```

```text
error[LOAN004] returned pointer would lose a lifetime requirement
  --> return f
 source: translator relies on 'inp outliving 'out
 mapped requirement: at each call, 'a must outlive 'env
 destination: this bare pointer promises calls for every 'a
 help: preserve the restriction in the receiving interface or use a
       provider that works for every permitted input
```

```text
error[LOAN005] cannot re-establish read permission for r after this iteration
  --> loop backedge in pointer_loop.rs
 note: the permission holds on entry and is needed at s = *r
 help: check writes to the lender on the backedge. If the loan is
       preserved, state readable(r) and prove it on every iteration
```

If the invariant was already present, point at its failing conjunct.
Do not suggest adding it again. If a path actually overwrites the
lender, show that write. If inference lost the tag during lowering,
report that fact instead of blaming the invariant.

```text
error[LOAN006] the permission borrowed through a was moved
  --> moved_lender_direct.rs:13:24   a.borrow_mut()
   11 | let a = id_mut(&mut perm);   a borrowed the old binding
   12 | let moved = perm;            moved now owns the token
 help: finish using a before the move, or take a fresh loan from moved
```

| Additional category | Primary location and useful detail | Action |
|---|---|---|
| LOAN007 · protector conflict | Offending access or exit, protected argument, conflicting path, call maintaining protection. | Avoid the overlap or move the operation outside the call if semantically valid. |
| LOAN008 · unsupported lowering | First skipped expression, e.g. discarded call or whole-record store. List affected functions. | Identify the missing compiler rule. Offer a rewrite only if it preserves evaluation order and was verified. |
| LOAN009 · unknown | Timed-out query, limits and source call count. | Profile or isolate the query. Never present a timeout as UB. |
| LOAN010 · contract proof | Failing provider return, source clause, input branch and guarantee. | Fix the implementation or weaken the advertised guarantee and recheck consumers. |
| LOAN011 · missing metadata | Import or first dependent use, missing field, producer mode and export requirement. | Rebuild a verified provider in L when appropriate. Never suggest silently trusting it. |

### One proof record, two presentations

Keep the normal message short. Add an expandable explanation and a
structured record in `--output-json` for tools. Preserve existing
`physical_loans.status` for compatibility. The example record is schematic.

```json
{
  "code": "LOAN002",
  "kind": "missing_effect",
  "mode": "B",
  "operation": "indirect_call",
  "site": {"file": "exec_lender_live.rs", "line": 17},
  "call_id": "reader/call/0",
  "target": "lifetime_translator",
  "obligation": "provider_transition",
  "disposition": "blocked",
  "evidence": {"origin": "checked", "effect": "absent"},
  "consequences": ["reader.physical_loans"],
  "related": [{"role": "conversion", "line": 16}],
  "suggestions": [{"action": "verify_provider_effect", "applicability": "manual"}]
}
```

Use real compiler IDs paired with stable source locations, including
macro call sites. Record the instantiated region mapping, outcome branch,
trust provenance, coverage and VC reference when available. Never
manufacture a causal chain from a solver countermodel alone. Mark
`proved`, `trusted`, `failed`, `blocked`, `unsupported` and `unknown`
separately. Report downstream obligations as not reached if an earlier
one failed. Coalesce repeats by root cause while retaining all call IDs.
Display a prominent coverage summary when value verification succeeds
but some requested loan proofs are missing.

### Acceptance tests for authors and agents

For each category pin the code, operation, primary span, secondary roles,
proof stage, coverage and evidence class, with one human-readable
snapshot per distinct explanation. Pair the original failure with a
corrected program. Reverify every proposed automatic edit and require
that it preserves or improves coverage without changing the trust
boundary. If the compiler cannot derive the cause, show the missing
fact and a manual investigation step. Never auto-insert `assume`,
`external_body`, an unchecked effect, a stronger public safety premise,
or an invariant that makes the loop unreachable.

Measure inference separately from usability. Report annotation-free,
annotated and unsupported cases, count inserted clauses, and record
whether the repair succeeds at the intended site without new failures.
An agent should be able to locate the failing clause from the JSON,
propose a candidate and rerun verification without parsing solver names.
