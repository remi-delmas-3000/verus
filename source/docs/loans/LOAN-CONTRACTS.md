# Loan contracts in Verus

This is the language specification for Stage 2. The [engineering instructions](IMPLEMENTATION.md)
cover representation and lowering. The [audit](REQUIREMENTS.md) defines acceptance.
The language must support arbitrary compositions of primitives. Adding a
provider with a different number of arguments or a new return shape should
require a new formula only. Author-written and inferred clauses have identical meaning.

## What can be written today

The [provider](../../rust_verify_test/tests/loans/fixtures/clauses/provider.rs)
and [client](../../rust_verify_test/tests/loans/fixtures/clauses/client.rs)
are executable references for this subset. With `--check-loans`, the provider uses

```rust,ignore
macro_rules! from {
    ($r:expr, $x:expr) => {
        verus_proof_expr!(loans::below_tags(loans::tag($r), loans::tag($x))
            && loans::span($r) == loans::span($x))
    };
}

pub fn project<'a>(x: &'a u32, y: &u32) -> (r: &'a u32)
    ensures from!(r, x), loans::readable(r),
{ x }
```

The alias is expanded before classification. The same alias works for
`identity(x)`. Their whole-referent origin guarantees agree. Their complete
effects can differ because y also crosses the call boundary. The caller can
compare equal contents and still disprove a common allocation.

Current contexts include checked assertions, selected loop invariants, spatial
ghost observations and selected monomorphic return guarantees. The [context
checker](../../vir/src/loan_check/surface.rs#L157) rejects remaining signature
observations, unsupported old-expression contexts and observations hidden
in closures. General entry requirements, user-defined clause functions,
raw pointer observations and public transition formulas below are **proposals**.
Unless explicitly identified as a fixture, snippets below use design notation.

## Which state does a clause see?

Consider one fixed watch I chosen independently of program branches.
M and N denote the state of both monitor roles. Preserve the original
expressions and their source positions through elaboration.

| Boundary | Author can name | Meaning |
| --- | --- | --- |
| Before evaluating arguments | Caller expressions | The caller proves their accesses in order under its current state. |
| Entry M, after evaluation and before parameter retags | Actual values, pointer paths, metadata, lifetime and resource facts | `requires` states what the caller must supply. Capture mutable input paths here. |
| Body | Current locals and monitor, saved inputs | An assertion holds at its program point. A loop invariant holds initially and after every backedge. |
| Normal return N, after end accesses and unprotection | Saved inputs, outgoing stores, result, resources, prophecies | `ensures` describes the provider's result path before caller delivery. |
| Continuation | Delivered result and state after any delivery retag | Transport an exit fact only when the delivery rule justifies it. Recheck later accesses. |

This is the target convention for new clauses. A current summary using a different
boundary needs an explicit adapter and proof. Keep admission separate from ordinary
partial correctness. A callee that never returns still must justify its accesses.

### Four kinds of expressions

```text
g    ::= watch-independent Verus proposition
tag  ::= tag(path)
p    ::= readable(path) | writable(path) | below(path,path)
       | below_tags(tag,tag)
c    ::= g | p | c && c | g ==> c | if g then c else c
       | match shared_value { pattern [if g] => c, ... }
rel  ::= relation on two snapshots for a single bound watch
```

A path identifies a typed reference value at one observation point. In a
variant arm it must be initialized under that arm's discriminant. A tag term
is opaque. A clause has a universal interpretation even though its spelling
in vstd uses `bool`. A local relation cannot flow back into g. A shared guard
must remain shared after substitution of actuals for formals.

| Primitive | Result and interpretation |
| --- | --- |
| `tag(r)` | Opaque Tag from the same PtrInfo used for r. No memory event. Currently use directly inside `below_tags`. |
| `below(c,p)`, `below_tags(tag(c),tag(p))` | Universal ancestry including self. The [local test](../../vstd/loans.rs#L139) checks common allocation and inheritance of each selected ancestor bit. This does not imply equal spans or current readability. |
| `span(r)`, `extent(r)` | Shared Span with allocation identity and half-open offsets. Compare spans as geometry. |
| `same_alloc(a,b)`, `disjoint(a,b)` | Shared Boolean. Empty spans are disjoint. Disjoint fields may share an allocation. |
| `readable(r)`, `writable(r)` | Universal permission for the designated access in this snapshot. Querying it neither performs the access nor supplies validity, initialization or ownership. |
| `old(x)`, `final(x)` | Preserve ordinary mutable entry and prophecy semantics. Use a saved path for entry provenance. A prophecy supplies no permission to access the future now. |

### Why restrict the syntax?

For every admitted public formula C with local translation c, require
`C iff (for every I, c(I))` for related families of states with common
shared inputs. Right to left proves a goal. Left to right supplies a
premise. A contract is used in both directions across the call.

| Watch | p | q |
| --- | --- | --- |
| First | true | false |
| Second | false | true |

Both local disjunctions succeed, yet neither universal permission holds.
Negating the universal p is true, yet assuming local negation at the first
watch gives a contradiction. An implication with p as its guard fails in
the same way. An existential pointer selected inside each watch can choose
a different winner. These are logical counterexamples to a translation,
independent of whether a concrete Rust execution realizes them.

Conjunction commutes with universal checking. A shared test selects the same
arm everywhere. Therefore a shared choice guarding a whole outcome is safe.
Arbitrary Boolean operations on g remain available. See the [worked
counterexamples](README.md#why-positivity-alone-is-insufficient).

## Span, extent and slice metadata

**Stage 2 decision.** Use `loans::PtrInfo` as the information field of all four wrappers. This is the proposed name of the current [ghost `loans::Ptr`](../../vstd/loans.rs#L56). The [VIR design](IMPLEMENTATION.md#reference-values-in-vir) defines the projections and erasure rules. Keep both byte intervals explicitly. The public `Tag` is an opaque view of this record. Do not introduce a second location record or a separate table of slice bounds.

| Information | Representation | Source of truth |
| --- | --- | --- |
| Loan identity and ancestry | `tag`, `under`, `under_t` | Loan creation and the two watched paths |
| Designated span | `(alloc, lo, hi)` | Pointer offset and referent layout, including dynamic metadata |
| Allocation extent | `(alloc, alo, ahi)` | Backing allocation, preserved by projections within it |
| Slice count | Logical slice length or raw wide-pointer metadata | The pointer value, independent of its byte width |

The two ancestry bits depend on the watch. All watches must agree on the geometry and count for the same pointer in one execution. Keep the count available through moves, stores, calls and returns. Read raw slice metadata without accessing the pointee.

### Establish the width invariant

At creation and after every operation changing the designated place, establish `hi = lo + width` in mathematical byte offsets. Preserve the equation when transporting a wrapper. At a modular boundary the producer must establish it before the consumer can rely on it. Check target layout and arithmetic bounds before converting back to machine offsets. Report unsupported layout when the required evidence is unavailable.

- For sized `T`, use rustc's target size including padding. For `[T; N]` use `N * size_of::<T>()`. A type gives neither the base offset nor the allocation bounds.
- For `[T]`, use `len * size_of::<T>()`. For `str`, use the byte count. Defer trait objects until dynamic layout evidence is available.
- For a field, add its layout offset to the parent's start and use the field's width. Loading a stored slice then recovers the stored wrapper and length. The slot and the slice data may live in different allocations.
- For a vector's initialized slice, use its length. Obtain the extent from the backing allocation, which may include spare capacity. The vector header has its own span.

Keep access validity separate. Check `alo <= lo <= hi <= ahi` for an access to allocated storage even when the watched byte lies elsewhere. A raw offset operation can change the span while preserving allocation identity and extent. Check the operation's own conditions at formation. Neither geometry nor pointer formation proves permission to dereference.

### Project a slice

For `s[i..j]`, prove `0 <= i <= j <= s.len()`. With element width `w`, the new endpoints are `s.lo + i*w` and `s.lo + j*w`. Preserve allocation and extent, set the length to `j - i` and apply the borrow's retag rule separately. Array unsizing supplies the array count and preserves the full byte interval. A plain saved `Span` lacks the count and stride. Resolve `.elems` on the typed observation or retain both explicitly in a saved typed view. An out-of-domain [element range](../../vstd/loans.rs#L147) is unspecified and supplies no bounds proof.

These proposed fragments use `base` and `n` for the entry observations `loans::span(s)` with its typed view and `s.len()`. For mutable inputs s in exit clauses denotes the saved incoming path, written `old(s)` in the current supported contexts. These clauses supplement value, prophecy and monitor effects.

```text
// subslice(s, i, j) -> r
requires i <= j <= n,
ensures
    r.len() == j - i,
    loans::span(r) == base.elems(i, j),
    loans::extent(r) == loans::extent(s),
    loans::below(r, s),

// split_at_mut(s, k) -> (left, right)
requires k <= n,
ensures
    left.len() == k, right.len() == n - k,
    loans::span(left) == base.elems(0, k),
    loans::span(right) == base.elems(k, n),
    loans::extent(left) == loans::extent(s),
    loans::extent(right) == loans::extent(s),
    loans::below(left, s), loans::below(right, s),
    loans::disjoint(left, right),
```

### Required regression pairs

- Pass a nested subslice through a separate provider. Check the [four-element trace](README.md#tags-spans-and-allocation-extents). Reject a result rebased to zero or an extent narrowed to its span.
- Split at zero, in the middle and at the end. Reject an index past the count even for zero-sized elements. Two empty byte intervals can represent different lengths.
- Replace a stored slice with an equal-length slice from another allocation. Check that the new extent follows the replacement and reject the old origin.
- Observe raw slice length without a read. Reject an out-of-bounds access even on a watch miss. Reject a nonempty byte access hidden by an inconsistent cached width.

## Proposed primitives

Classify expressions before lowering. The [watch argument and counterexamples](README.md#why-positivity-alone-is-insufficient) determine which formulas can be reused as both goals and premises. The following is the Stage 2 target grammar. The [current checker](../../vir/src/loan_check/surface.rs) accepts a smaller fragment.

| Class | Operations and composition |
| --- | --- |
| Shared facts | Ordinary Verus logic over watch-independent observations. Include `span`, `extent`, `disjoint` and `same_alloc` when their geometry and allocation identity are shared. Equal offsets alone do not establish allocation identity. |
| Tag terms | Expose `loans::tag(p)` as an opaque spec projection with no borrow or pointee read. Accept tag terms as operands of checked operations. Never derive shared equality or a branch selector from the watch's tag bits. |
| Universal clauses | Keep `loans::below(child,parent)`, `loans::readable(r)` and `loans::writable(r)` as surface forms. Elaborate ancestry on tags and access on the tag and span at the clause's program point. Allow conjunction, shared facts and shared guards, including exhaustive matches. |
| Local relations | Bind read-only `entry()` and `exit()` at one fixed watch. Permit ordinary logic over local tests and event relations inside that scope. Keep local tests such as `access_ok` private to it. |

### Enforce the boundary

1. Resolve clause aliases and propagate the expression class through named helpers, patterns and imported definitions. Reject conversion of a clause to an ordinary Boolean through a ghost binding, closure, equality or generic argument. Reject unclassified helpers in guards. A shared guard may use saved input values or a shared result discriminant.
2. In the initial public grammar reject negation of a clause, disjunction between clauses, a clause as implication antecedent and arbitrary user quantification over clauses. Diagnose the offending connective and its watch dependency. Accept a conjunction of guarded clauses. This grammar is a sufficient subset of the admission rule.
3. Check each requirement at entry and each guarantee at return. Instantiate the same checked formula with the actual arguments and snapshots at the caller. Keep one watch fixed across entry and exit. Bind shared choices outside that watch and local intermediate states inside it. Recheck loop clauses at initialization and every backedge.
4. Implement `read`, `write`, `retag`, `end_access`, `unprotect`, `allocate` and `deallocate` as relations on monitor states. Retag records a fresh child and protection as required. Allocation creates a fresh allocation and root. Perform required end accesses before clearing protectors. No author assignment to tags or monitor state. Check whole-span validity even on a watch miss.

Use compiler-checked lifetime obligations as typed preconditions. Record tracked dependencies against their actual resources. Neither establishes pointer ancestry. Keep fresh names and intermediate states private. At a call, prove entry and check the continuation for every permitted joint outcome. A missing effect cannot default to unchanged state.

## Write contracts by composition

The snippets show proposed origin clauses only. Each belongs in a **joint** postcondition with the value, monitor and store effects for that path. Define a reusable clause alias `from(r,x)` as `below_tags(tag(r), tag(x)) && span(r) == span(x)` for whole-referent returns. A field projection uses the selected subspan instead.

| Provider | Origin clause |
| --- | --- |
| `identity(x)` | `from(result, x)` |
| `project(x, y)` | `from(result, x)`. The monitor effect must still account for y. |
| `forward(x) { identity(x) }` | Instantiate the callee's contract and compose delivery, reborrow, return and release. Derive `from(result, x)` by ancestry and range preservation. |
| `max_ref(a, b)` | `if old(*a) >= old(*b) { from(result, a) } else { from(result, b) }`. Use the same guard for all branch-dependent effects. |
| `find(p, k)` | Match the result. In `Some(r)`, require ancestry from the incoming p and the range of field a. In `None`, require no result tag. Both branches describe the monitor and stores. |

For two sequential operations, the postcondition relates the input to the output through a common intermediate state. The provider must also prove that every first outcome satisfies the second precondition. For a conditional, guard each complete outcome by the saved branch decision. For a discarded result, hide the result and retain the state transition. Use local relational composition for intermediate monitor states and the public grammar for exported guarantees.

## Worked entry requirement and transition

The [scalar reader](../../rust_verify_test/tests/loans/fixtures/clauses/reader.rs)
is supported in Stage 2.3. Use a checked monomorphic direct function with
one named shared scalar input and a scalar result. Additional by-value
scalar inputs may precede or follow it. Supply the requirement alone or
as a top-level conjunct alongside ordinary value requirements. The current
entry grammar excludes `writable`, guarded permissions and multiple reference
inputs. The transition notation below remains a proposal.

```text
fn read(p: &u32) -> (v: u32)
    requires loans::readable(p),
    ensures v == *p,
```

The caller checks readability after evaluation and before the entry retag.
The [boundary proof](../../rust_verify_test/tests/loans/fixtures/clauses/reader_boundary.rs)
shows that the existing shared scalar domain implies the requirement. The
provider proves this implication on its incoming path. Thus the clause makes
an existing safety premise explicit. In the [stale client](../../rust_verify_test/tests/loans/fixtures/clauses/reader_client.rs)
the implicit argument reborrow already fails. The dead-owner control exercises
the lowered read predicate directly to isolate the failing state.

The provider must
still prove that the retag is legal, that it may read the new protected path
and that its release is safe. A scalar result needs no returned path. It
still needs the implicit effects. The absence of an explicit transition
requests inference or a sound abstraction. It cannot imply identity.

For `touch(x,y,b)` in the [discarded-result fixture](../../rust_verify_test/tests/loans/fixtures/interactions/watch_y.rs),
write the following relation under a fixed I. A and B name the protected
paths and R the prepared result. Each event includes its guard and update.
Entry and exit are read-only. The symbols are relational notation, with
local witnesses hidden from the caller.

```text
exists A, B, M1, M2, M3, M4, M5.
    Enter(x, A, M, M1) && Enter(y, B, M1, M2)
 && Read(B, M2, M3)
 && (if b then Write(B, M3, M4) else M4 == M3)
 && ReturnFrom(A, R, M4, M5)
 && ReleaseFrame([A,B], M5, N)
```

Here `Enter`, `ReturnFrom` and `ReleaseFrame` abbreviate compositions of
primitives. Expand release to all end accesses followed by all unprotections.
The provider separately proves admission at each prefix. If it could drop
a failing branch by making its relation false, it could certify unsafe code.
The saved b controls the store, output value and histories together. Any
choice visible through R or the store belongs to the shared outcome. Only
its projection and private intermediate states can vary with I.

### Fresh storage and frames

A fresh-result clause binds the allocation identity and transferred rights
once in the shared outcome. Its per-watch relation initializes the root.
A disposal clause consumes the matching rights, checks active protectors
and ends affected loans. See [heap lifetimes](README.md#what-a-function-that-frees-memory-must-prove).
For a conditional free the same guard controls both ownership and liveness.
An unchanged byte, an unwritten byte and a preserved loan are three different
promises. State the one the client needs and discharge its own proof as in
[pointwise framing](POINTWISE-FRAMING.md).

### Diagnostics and extensions

Report an invalid guard at the first connective or helper that changes the
expression class. Show the originating observation as a secondary span.
Report a false guarantee at the provider return and a missing premise at
the invocation. Distinguish insufficient metadata, unsupported syntax and
an actual failed permission check. Never recommend assuming the missing fact.

Stage 3 will abstract over this same relation through callable contracts.
At a join, guard complete outcomes by a shared selector when one is known.
Otherwise require both admissions and allow either complete outcome. This
union is a relation inside the contract. It does not legalize disjoining
universal permission clauses. Keep any residual under its original binder.
