# Following a call through the compiler

Follow one site, `let r = f(&x)`, through the fork. A useful review
starts at the source and ends at the actual assertion or static rule
that establishes each obligation. Paths here are relative to `source/`.

## A map of the implementation

| Stage | Start here | What to look for |
|---|---|---|
| Typed frontend | `rust_verify/src/loan_signature.rs` | Binders, implied outlives requirements, mapped regions, retained evidence |
| Conversion | `rust_verify/src/rust_to_vir_expr.rs` | Function item, destination signature, coercion record and checker A correspondence |
| Verification IR | `vir/src/loan_check.rs` | After mode checking and resolution inference, select and register effects, instrument supported bodies and report coverage |
| Pointer flow | `vir/src/loan_check/fn_pointer.rs` | Sources, uses, joins, deferred conditions and call sites |
| Physical layer | `vir/src/loan_check/physical.rs` | Evaluate once, insert assertions and updates, choose whole outcomes |
| Tracked layer | `vir/src/loan_check/retained.rs` and `returned_dependency.rs` | Which loan of which place must remain live |
| Logic | `vstd/loans.rs` and `vstd/pervasive.rs` | The monitor transitions and ordinary callable predicates |
| Proof | `vir/src/ast_to_sst.rs` and `sst_to_air.rs` | Statement-level obligations, assumptions and solver queries |
| Crate boundary | `rust_verify/src/verifier.rs` | Which verified effects are actually exported and available to an importer |

VIR is the Verus intermediate representation. SST is its statement
representation. AIR is the interface to automated reasoning. A message
from an early VIR check and a failed solver obligation can point at the
same line. Trace their origins separately.

## How a slice keeps its allocation

**Stage 2 target.** The ghost `Ptr` in each wrapper carries the loan,
the watched ancestry bits and two byte intervals in the same allocation.
The span describes the referent. The extent describes the allocation.
Consider a standalone array `a = [10u32, 20, 30, 40]` with base zero.

| Expression | Count | Span | Extent |
|---|---|---|---|
| `s = &a[..]` | 4 | `[0,16)` | `[0,16)` |
| `t = &s[1..3]` | 2 | `[4,12)` | `[0,16)` |
| `u = &t[1..]` | 1 | `[8,12)` | `[0,16)` |

The second projection starts four bytes into t. Resetting its base to
zero would check the wrong bytes. Shrinking the extent to match t would
lose the allocation bounds. Even `&a[2]` needs its offset and extent
from the place, since `u32` supplies only the width.

Keep the slice length in the value's metadata. Check that the cached
span width equals the length times the element size. For zero-sized
elements every length gives zero bytes, so check indices against the
count independently. Preserve the count through a call or a stored
reference. Reading raw slice metadata requires no pointee access.

## Three paths through one call syntax

**Traced pointer.** For supported immutable sources `plain_sources`
collects potential providers. `effect_aliases` connects the lowered call
to their effects. A join can require the entries of the possible targets
and allow their joint outcomes. Forgetting a selector loses precision.
A missing provider must never silently get a no-effect summary.

**Opaque consumer.** `interface_calls` recognizes a restricted callback
interface. For `apply`, inspect the entry assertion, the choice of
forwarding or returning a static, the associated monitor and tag,
delivery and the read check. Conversion checks need to show that every
incoming provider satisfies the interface. A checked consumer still
needs a separate effect to serve its callers.

**Pointer with a residual.** Look for the lowering that calls
`pointer_call_effect(dep.parameter, &call.typ, param)`. Compare its
inputs with the actual provider proof required by
[the case study](../05-deferred-obligations/case-study.md). The
constructor selects a shared or mutable argument-return effect without
taking a proof of the complete transition. This is the first gap to
close before generalizing this path.

## Preserve the order of the executable program

The callee expression may have effects of its own. Evaluate it and
its arguments in Rust order, once each. Capture actual tags and
dependencies, check the instantiated preconditions, then take an
arbitrary supported outcome. Deliver references with appropriate
retags and preserve all effects when a result is discarded. Keep
ghost operations out of the executable representation.

Verus can introduce fresh values. For example,
`sst_to_air.rs` uses `Havoc` on a reused call destination before
assuming its ensures clauses. Loop lowering also forgets selected
modified variables. The proof issue from [chapter 15](../03-mathematical-foundations/agreement.md)
depends on which combinations remain possible after the assumptions.
There is no need for a single universal symbolic heap to encounter it.

## Proposed integration

Preserve typed lifetimes, modes, layouts and call identities before
lowering erases them. Use one verified callable interface through
`call_requires` and `call_ensures`, including the ordinary, loan and
resource parts of the contract. Private caches can accelerate lookup.
Require a justification for each use and for any imported guarantee.

At a minimum, record the disposition of every required site as proved,
statically discharged by a checked rule, blocked, or still unsupported.
A successful enclosing function cannot account for a skipped call.
Compare the generated executable against ordinary erasure separately.
Proof-only instrumentation has an ABI and behavior preservation goal
that the Lean model alone cannot establish.
