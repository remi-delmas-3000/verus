# Stage 2 · one language for direct-call loan contracts

Start with the [design decisions](src/decisions.md) for the implementation requirements and their regression cases.

**Decision.** Extend the reference values Verus already reasons about. Give those values tag projections and use them in ordinary contract formulas. Infer and export formulas in the same language that authors use. A new combination of arguments, branches or aggregate fields should need no new effect kind.

The representation and direction are settled. The spelling and primitive signatures below are a proposal for review. The [first Stage 2 experiments](STAGE-2.md) use the earlier specialized implementation.

## Represent tags in VIR

| Rust type | Existing representation in the fork | Target verification representation |
| --- | --- | --- |
| `&mut T` | `TypX::MutRef` with current and future projections | Extend this wrapper with a ghost `Ptr` field. Preserve both existing projections. |
| `&T` | `TypDecoration::Ref` | Shared reference wrapper carrying the referent value and a ghost `Ptr`. |
| `*mut T` | Primitive pointer | Mutable raw pointer wrapper carrying the existing raw pointer value and a ghost `Ptr`. |
| `*const T` | Pointer with `ConstPtr` decoration | Const raw pointer wrapper carrying the existing raw pointer value and a ghost `Ptr`. |

Start at [VIR types and projections](../../vir/src/ast.rs) and [the mutable-reference encoding](../../vir/src/prelude.rs). Preserve the wrapper through SST and solver lowering. The tag is verification data. Rust layout, ABI and executable code stay unchanged.

- Preserve existing dereference, `old` and `final` semantics. The entry value is a snapshot. Updating the current pointee preserves the reference's own tag and future value. Replacing a reference stored *inside* the pointee changes the inner wrapper. Reborrowing constructs a child with its own tag.
- A struct field or an enum payload has its ordinary VIR type with these wrappers at its leaves. Construction, field access, assignment, move and matching transport the wrapped values. `None` has no payload tag. Loading a stored reference checks the slot using the enclosing pointer, then obtains the referent tag from the loaded value.
- Separate ordinary value equality from tag equality. Equal integers tell us nothing about their lenders. Preserve raw pointer address observations independently of provenance. Obtaining a raw pointer's tag must never require reading its pointee.
- Keep the chosen watch and its evolving permissions in the monitor. A tag identifies a pointer for the proof. It does not confer permanent access. The existing shadow locals and specialized effect summaries are migration inputs, not a second public semantics.

## Span, extent and slice metadata

**Stage 2 decision.** Use the existing [ghost `loans::Ptr`](../../vstd/loans.rs#L56) as the tag field of all four wrappers. Keep both byte intervals explicitly. The public `Tag` is an opaque view of this record. Do not introduce a second location record or a separate table of slice bounds.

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

Proposed contract fragments below use `base` and `n` for the entry observations `loans::span(s)` with its typed view and `s.len()`. These clauses supplement value, prophecy and monitor effects.

```rust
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

- Pass a nested subslice through a separate provider. Check the [four-element trace](src/06-verus/compiler.md#how-a-slice-keeps-its-allocation). Reject a result rebased to zero or an extent narrowed to its span.
- Split at zero, in the middle and at the end. Reject an index past the count even for zero-sized elements. Two empty byte intervals can represent different lengths.
- Replace a stored slice with an equal-length slice from another allocation. Check that the new extent follows the replacement and reject the old origin.
- Observe raw slice length without a read. Reject an out-of-bounds access even on a watch miss. Reject a nonempty byte access hidden by an inconsistent cached width.

## Proposed primitives

Classify expressions before lowering. The [watch argument and counterexamples](src/06-verus/surface.md#which-formulas-survive-a-change-of-watch) determine which formulas can be reused as both goals and premises. The following is the Stage 2 target grammar. The [current checker](../../vir/src/loan_check/surface.rs) accepts a smaller fragment.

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

The snippets show proposed origin clauses only. Each belongs in a **joint** postcondition with the value, monitor and store effects for that path. Define a reusable clause alias `from(r,x)` as `below(tag(r), tag(x)) && span(r) == span(x)` for whole-referent returns. A field projection uses the selected subspan instead.

| Provider | Origin clause |
| --- | --- |
| `identity(x)` | `from(result, x)` |
| `project(x, y)` | `from(result, x)`. The monitor effect must still account for y. |
| `forward(x) { identity(x) }` | Instantiate the callee's contract and compose delivery, reborrow, return and release. Derive `from(result, x)` by ancestry and range preservation. |
| `max_ref(a, b)` | `if old(*a) >= old(*b) { from(result, a) } else { from(result, b) }`. Use the same guard for all branch-dependent effects. |
| `find(p, k)` | Match the result. In `Some(r)`, require ancestry from the incoming p and the range of field a. In `None`, require no result tag. Both branches describe the monitor and stores. |

For two sequential operations, the postcondition relates the input to the output through a common intermediate state. The provider must also prove that every first outcome satisfies the second precondition. For a conditional, guard each complete outcome by the saved branch decision. For a discarded result, hide the result and retain the state transition. Use local relational composition for intermediate monitor states and the public grammar for exported guarantees.

## Implementation order and evidence

1. Extend the VIR wrappers and projections through SST and solver translation. Test preservation of current, future, entry and tag observations, including nested references and both raw pointer kinds. Check that ordinary code retains its value semantics.
2. Test the clause checker with the [two-watch counterexamples](src/06-verus/surface.md#try-two-watches), including aliases that hide the same invalid uses. Pair rejected local guards with accepted shared guards. Expose the tag projection and type-check the contract primitives. Prove provider clauses, serialize the checked formulas and instantiate them in a client with no provider source. Use the same contract for explicit and inferred clauses. Reject an incorrect origin even when values coincide.
3. Exercise `identity`, `project` and both forwarding shapes without adding a shape-specific bridge. Then test both branches of `max_ref` including ties, both variants of `find`, stored pointer replacement, repeated calls, discarded effects and protector duration.
4. For now, use paired positive and negative regression cases. Check actual coverage, generated operations and error sites. Include missing-metadata controls and compare supported execution schedules with Miri where available. Preserve unsupported cases as visible gaps.
5. Later, define semantics for the relevant VIR and SST fragments in Lean, encode Tree Borrows there and instantiate or port the generic reduction and modular proofs. Establish event extraction and lowering correspondence explicitly. The current [Lean results](MODULAR-LOANS.md) concern supplied actions. Passing regressions provide evidence without proving that correspondence.
