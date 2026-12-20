# Checking loans in Verus

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

The experimental upstream build accepts `--check-loans`. You can write `loans::span(r)`, `loans::disjoint(p,q)`, and positive clauses using `loans::readable(r)`, `loans::writable(r)` and `loans::below(child,parent)` in body assertions and loop invariants for supported named references. You can also write a public `ensures` about the spans of an incoming reference and the reference returned by a supported shared or mutable provider. A direct array or slice range can be written as `loans::span(r).elems(a, b)`. Checking a loop that repeatedly splits a mutable slice and exporting public permission clauses remain open. The gallery’s expanded programs show the corresponding checks using the earlier source generator and ghost library.

## Start with your existing Verus program

Write Rust and its ordinary Verus specifications as usual. On supported bodies the pass adds proof obligations at borrows, loads, stores and function boundaries. It tracks where a reference came from, which bytes each operation touches and whether the loan permits that access.

```rust
fn set(r: &mut u8, value: u8)
    ensures *final(r) == value,
{
    *r = value;
}
```

The author states the result. Verus can see the store in the body and derive the corresponding loan effect. If the body writes only when a flag is true, the effect must keep that condition. The `&mut u8` in the signature tells Verus that a write is possible.

For `store_if(x, take, value)`, a caller passing `false` needs permission to form the mutable argument. It can prove the call even when a protected shared reader would prohibit storing through that argument. The compiler retains the Boolean guard when it exports the contract to another crate. If the test instead reads `*x`, the current analysis requires permission for a possible write. Provider and callers (`evidence/tbmon/modular/check_conditional_scalar.py`)

Add a `loans::` clause when the verifier needs a fact about a span or a permission. These are spec observations. Evaluating them creates no Rust borrow, memory access, or loan event.

The candidate preserves ordinary proof blocks between executable operations. For example, in `*r = 1; proof { assert(*r == 1); } *r = 2;` it checks both stores. Reading `*r` inside the assertion observes its value at that point. Its final value is 2. Replacing the assertion with `assert(*final(r) == 1)` fails. Compiler regression (`evidence/tbmon/corpus/sst/mutable_boundary.rs`)

A helper such as `classify(x: u32) -> u32` needs no new clause if Verus can prove that it preserves the physical loan monitor. A separately compiled caller can then use `classify(*p)`. Verus checks the read through `p` at the call site. An opaque helper with the same signature needs a contract describing its effect. Provider (`evidence/tbmon/modular/value_call.rs`) · Four callers (`evidence/tbmon/modular/value_client.rs`)

You can write `*y = y.wrapping_add(1)` directly. The candidate checks the read and the write. Its vstd declaration for the integer operation explicitly guarantees that the operation preserves the physical monitor. Library authors can put `#[verifier::trusted_loan_preserves_monitor]` on an `assume_specification` for a statically resolved, monomorphic external function with scalar inputs and output. The exported contract identifies the guarantee as trusted. [Library declarations](../../vstd/std_specs/num.rs)

## Describe where a returned reference points

Suppose your library returns the first field of a two-field `#[repr(C)] Pair`. Both fields could contain 7. A caller that needs to know which field it received can use an explicit spatial postcondition.

```rust
pub closed spec fn first_range(r: Span, p: Span) -> bool {
    r.alloc == p.alloc && r.lo == p.lo && r.hi == p.lo + 4
}

pub fn fixed(p: &Pair, _left: bool) -> (r: &u32)
    ensures *r == p.left && first_range(span(r), span(p)),
{ &p.left }
```

Import `span` and `Span` from `vstd::loans`. Verus checks the postcondition on each return. If one branch returns the second field, the first-field guarantee fails there. In another crate the caller can write `let r = fixed(base, flag); assert(first_range(span(r), span(base)));`. The client can use that guarantee even though the predicate is closed and the provider source is absent. The checked example also shows how to write a conditional range when either field may be returned. This form supports one shared-reference parameter and a shared-reference result on a body the checker can instrument, with optional Boolean or integer parameters. Provider (`evidence/tbmon/modular/public_span_api.rs`) · Importing caller (`evidence/tbmon/modular/public_span_client.rs`)

For a mutable field return, write `span(old(p))` for the range of the incoming reference and `span(r)` for the range of the result. Keep the value prophecy if a caller needs to know what the owner contains after writing through the result.

```rust
pub fn first(p: &mut Pair) -> (r: &mut u32)
    ensures
        field_at(span(r), span(old(p)), 0),
        *r == old(p).left,
        final(p).left == *final(r),
        final(p).right == old(p).right,
{ &mut p.left }
```

Here `field_at(r, p, k)` is a library-defined closed predicate. It says that `r` covers the four bytes beginning at offset `k` of `p` in the same allocation. A verified caller can establish that fact before writing through `r` and can prove `pair.left == v` after `*r = v`. A library can also take the offset as an ordinary integer argument. The fixture checks fixed fields on a mutable input. Full definition and contracts (`evidence/tbmon/modular/public_span_mut.rs`) · Caller with equal-valued fields (`evidence/tbmon/modular/public_span_mut_client.rs`)

When a Boolean parameter selects the field, one contract can describe both results. For `if choose { &mut p.left } else { &mut p.right }`, write `span(r).lo == span(old(p)).lo + if choose { 0int } else { 4int }` on the tested eight-byte `#[repr(C)]` pair. State the allocation and width as well. Keep the ordinary value and `final` clauses for callers that need to know what a later write changes. Verus checks them on both arms and exports the spatial clause to callers. The compiler generates the intermediate reborrows. Complete function and contract (`evidence/tbmon/modular/conditional_mut_return.rs`)

For `fn forward<'a>(p: &'a u32) -> &'a u32 { p }`, you can write `let r = forward(&x); *r` in another crate. The candidate checks the reference returned by the body and exports its loan guarantee. The caller checks its read against that guarantee. No loan annotation is needed in either function. Another function with the same signature can return a static, so callers can rely on forwarding only when the provider established it. Provider and source-free clients (`evidence/tbmon/modular/check_shared_return.py`)

The same applies to `fn left(p: &Pair) -> &u32 { &p.left }`. The compiler checks which field the body borrowed and exports the result's byte range and loan ancestry. A caller can use `let r = left(&pair); *r` after the provider source is removed. For a nested field such as `&p.pair.left`, it composes the two field offsets. If the body returns `if p.choose_left { &p.left } else { &p.right }` and the Boolean field is public, the caller receives the corresponding field on each path. You can also use a Boolean argument to make the choice. A private deciding field still leaves the physical return contract open. Provider and source-free clients (`evidence/tbmon/modular/check_field_return.py`)

You can also write `fn first<'a>(p: &'a Links<'_>) -> &'a u32 { p.first }` when the field itself holds a shared reference. A caller can build `Links { second: &y, first: &x, inline: x }`, call `first(&pair)`, and read through the result. The compiler tracks the pointer-sized slot in the record and the four-byte referent in `x` separately. The implementation handles directly stored shared scalar references in immutable local records and the incoming shared-record case below. Provider (`evidence/tbmon/modular/stored_return_api.rs`) · Source-free clients (`evidence/tbmon/modular/stored_return_client.rs`)

A function with the same lifetime signature can return `&GLOBAL`. The compiler obtains the origin from that verified body and exports the static’s identity. In another crate, `let a = get(&local); let b = get(a); *b` checks even though the second argument and result point into the same static. The prototype covers named immutable fixed-width scalars. An opaque function with only the lifetime signature gives the caller no guarantee of this particular address. Example and source-free clients (`evidence/tbmon/modular/static_return_client.rs`)

A caller can itself take a shared reference. In `fn read_after_return(pair: &Pair<'_>) -> u32 { let r = project(pair); *r }`, the candidate keeps `pair` protected until it has checked the read through `r`. This works with separately compiled providers returning the left field, the right field, a field selected by a public Boolean, or the reference stored in the record. None of these callers needs a loan annotation. In the JSON report, `shared_frame_body_instrumented` describes the wrapper body. A separate crate that calls the wrapper still needs its combined monitor effect. Source and regression (`evidence/tbmon/modular/check_shared_frame.py`)

If `values` is a `Vec<u32>` borrowed from a `PCell`, `let e = values.last().unwrap();` carries the cell permission into `e`. You can keep `values.last()` in an immutable local and unwrap it later. Read `*e` before returning the permission. Later pure specification expressions can still mention `e`. In the cuckoo table the same operation on a locally owned vector of records carries no cell permission. Working source examples (`evidence/tbmon/modular/option_element.rs`)

For `let tracked r = store.rows.tracked_borrow(k)`, the candidate carries the map owner and the generation of its entries to a later use such as `inspect(&r.token)`. A mutation of a different owned map preserves that borrow. For a later use after an exclusive operation on the same map, today's contract gives insufficient information, even with distinct keys. Taking a fresh borrow after insertion or removal works. If a subsequent call operand removes the entry, the diagnostic points to the earlier argument whose reference the callee is about to receive. Author programs and both verifier profiles (`evidence/tbmon/modular/check_map_entries.py`)

`loans::span(r)` gives the allocation and the half-open byte interval designated by `r`. `loans::extent(r)` gives the bounds of the whole allocation. For example, if `word = &words[i]` points into an array of four `u16`s, its span covers two bytes and its extent covers eight.

Use `loans::span(base).elems(a, b)` to select elements `a,b)` of a named array or slice reference in a checked assertion. The compiler gets the element width from the type of `base`. For a slice it gets the length from the slice value. With `0 <= a <= b <= len`, the result has the same allocation and byte offsets `base_lo + a * width` and `base_lo + b * width`. An empty range at `len` has both offsets at the end of the span. A range outside that domain has an unspecified value. Bounds can have different Verus integer types. Write a suffix on a standalone literal, as in `elems(4int, 4int)`, when Verus cannot infer its type. [Example source (`evidence/tbmon/modular/surface_element_ranges.rs`)

The prototype already checks an indexed read through a shared slice. For `s: &[u16]`, reading `s[i]` requires `i < s.len()` and permission to read the two bytes at offset `2*i` from the start of that slice. The length comes from the slice value. Even for zero-sized elements an index equal to the length is out of bounds. Returned subslices and the cursor syntax below are still proposed. Verified slice examples (`evidence/tbmon/corpus/sst/shared_slices.rs`)

For `fn copy_between(s: &mut [u16], i: usize, j: usize)`, write the ordinary bounds `i < old(s).len()` and `j < old(s).len()`. The body `s[j] = s[i]` reads two bytes through `i`, then writes two bytes through `j`. For straight-line operations with literal indices or usize parameters the prototype derives and checks that sequence. A separately compiled caller supplies its actual indices and view length. The same contract permits `i == j`. Even when an element occupies zero bytes, the element index must be less than the count. Checked provider and callers (`evidence/tbmon/modular/check_mutable_slices.py`)

Suppose a caller needs to know that a returned slice starts one element into the input. If the inferred summary only gives a broader range, state the exact span in the postcondition.

```rust
fn tail(s: &mut [u8]) -> (rest: &mut [u8])
    requires s@.len() > 0,
    ensures
        loans::span(rest)
            == loans::span(old(s)).elems(1, old(s)@.len()),
{
    let (_, rest) = s.split_at_mut(1);
    rest
}
```

`old(s)` in this clause observes the incoming slice. Verus checks the postcondition against the returned value. The span tells the caller which bytes the result covers, so it can establish that the first element is disjoint from `rest`. The verified call summary also carries the result’s reborrow ancestry. Span equality alone gives no information about which loan a pointer uses. A lifetime shared with an argument gives no guarantee that the result came from that argument.

The call summary also describes which operations the incoming loans have to permit and what state remains when the call returns. It includes the effects of protecting reference arguments and releasing those protectors. A function whose body is unavailable needs a summary before callers can rely on these facts.

## Carry a moving slice through a loop

If a loop repeatedly calls `incr(&mut x)` on the same local scalar, the compiler creates a fresh loan for each reborrow and a fresh protector for each call. In the gallery's `bump_n`, the author writes the ordinary value invariants `i <= n` and `x == i` and the termination measure `n - i`. Each visit creates three fresh loans. They correspond to the explicit `&mut x`, the implicit reborrow for the argument, and the protected parameter inside `incr`. The compiler supplies the invariant that proves all three are fresh. Test using the gallery source (`evidence/tbmon/corpus/dynamic_loans.py`)

A loop that repeats `cursor = &*saved` can also verify with only its ordinary value invariants. The compiler proves that the saved reference stays readable. If you need to assert which of two allocations the result designates, you can carry `loans::span(cursor) == loans::span(saved)` in the loop invariant. This works even if the variable from which you originally borrowed `saved` is later assigned a different reference. Loop with inferred loan clauses (`evidence/tbmon/false_alarms/loop_shared_parent.rs`) · Loop that proves the exact span (`evidence/tbmon/false_alarms/rebound_parent.rs`)

You can also keep an immutable `s = &x` across a straight-line loop that reads both `*s` and `x`. The compiler remembers that the read through `s` is permitted and that `s` was borrowed from `x`. The gallery's `shared_then_write` uses `s` once after the loop and then assigns `x = 2`. Its only written invariant is the ordinary bound on the loop counter. Induction check (`evidence/tbmon/corpus/sst/shared_loop.rs`)

A loop may read a previously assigned reference on just one branch. For example, after `r = &p.b`, a loop can read `*r` when `take` is true and skip the read otherwise. You can reassign `r` after the loop. The compiler derives the loan invariant for this read-only loop. If your postcondition describes the value collected by the loop, write the ordinary value invariant as usual. Working examples (`evidence/tbmon/false_alarms/conditional_reads.rs`)

If you initialize `let mut r = &mut a` and the loop assigns `r = &mut b`, you can still use `*r` after the loop. The compiler checks the later access for both possible origins. The initializer covers the case where the loop runs zero times. Compiler and Miri regression (`evidence/tbmon/false_alarms/check_initialized_loop.py`)

When a loop repeatedly splits a slice, its cursor changes on the backedge. The following example shows the proposed support for a saved byte span. Each element is a `u8`, so advancing one element advances one byte. Checking this example requires the compiler to bind the original span before the loop and bind both results of `split_at_mut` on every iteration.

```rust
fn zero(s: &mut [u8]) {
    let ghost original = loans::span(s);
    let ghost n = s@.len();
    let mut cursor = s;
    while cursor.len() > 0
        invariant
            cursor@.len() <= n,
            loans::span(cursor).alloc == original.alloc,
            loans::span(cursor).lo == original.lo + (n - cursor@.len()),
            loans::span(cursor).hi == original.hi,
        decreases cursor@.len(),
    {
        let (head, rest) = cursor.split_at_mut(1);
        head[0] = 0;
        cursor = rest;
    }
}
```

The length bound and variant are ordinary Verus clauses. The three span equalities say that the cursor covers the remaining suffix of the original storage. If the original slice has six elements and the cursor has two, the cursor covers elements `[4,6)`. The next write reaches element 4. Verus must also check that the current loan permits that write.

Verus must prove the span relation before the loop and after each iteration. It can then use that relation for later checks. If a later access also depends on the cursor keeping a permission, the inferred invariant must retain it, or the author can state it explicitly.

You can pass the same `&u32` argument twice to a safe read-only helper. In `sum(&x,&x)`, each formal parameter receives its own protected shared reference to the same four bytes. Write the ordinary numeric contract for the sum. The compiler derives the reads from the straight-line body and exports that guarantee for clients in other crates. Two- and three-reference examples (`evidence/tbmon/modular/shared_parameters.rs`)

For `add(&mut pair.left, &pair.right)`, write the ordinary value contract, including the arithmetic bound if the addition can overflow. For a straight-line helper the compiler records which argument is read first and which is written. The same rule covers two mutable parameters in `exchange(&mut pair.left, &mut pair.right)`. A caller in another crate can use the verified effect. A loop containing the call may still need a stronger invariant. Provider and client examples (`evidence/tbmon/modular/mixed_parameters_client.rs`)

If a function conditionally copies `*src` into `*dst`, you can write an ordinary Boolean parameter and a value postcondition describing the two outcomes. The compiler derives the access guard from `if flag` or `if !flag` and from nested tests on input Booleans. A mutable argument still receives its entry protection when the write is skipped. For a nested loop borrowing two different locals, the compiler now carries their allocation sites across the backedge. The gallery's nested addition proof needs a solver budget of 40. Conditional clients (`evidence/tbmon/modular/guarded_parameters_client.rs`) · Loop example (`evidence/tbmon/modular/check_loop_owner_sites.py`)

You can use ordinary method notation on a concrete scalar implementation, including `x.bump(x.get())`. The caller uses the effect proved for the implementation rustc selects. A generic caller known only to satisfy a trait bound still needs a contract valid for all implementations. Trait and callers (`evidence/tbmon/modular/check_trait_operands.py`)

Assign a new reference using ordinary Rust, for example `r = &mut b;` or `r = s;`. The checker tracks the reference that reaches the binding after Rust evaluates the right-hand side. You can also use `t = mutable(t)` when the checked scalar helper returns its mutable argument. No loan clauses are needed in these examples. Examples (`evidence/tbmon/modular/assigned_refs.rs`)

A helper can also update different fields through one mutable argument. For `fn copy(p: &mut Pair) { p.right = p.left; }`, write the functional contract you need about the final values. The compiler reads the body to derive “read left, write right”, checks it, and exports that effect so a client can verify in another crate. It handles a straight-line helper on a concrete, padding-free record, including nested fields. Example with its functional contracts (`evidence/tbmon/modular/record_accesses.rs`) · Calling it from another crate (`evidence/tbmon/modular/record_access_client.rs`)

For a direct mutable projection such as `fn right(p: &mut Pair) -> &mut u32 { &mut p.right }`, the compiler now derives and exports the returned four-byte field for a concrete padding-free pair. A caller can write through the result and verify that the left field retains its old value using the ordinary functional contract. No loan annotation is required for this example. The physical checker still relies on Verus's existing resolution when a functional contract uses `final`. Author contracts (`evidence/tbmon/modular/mutable_fields.rs`) · Clients (`evidence/tbmon/modular/mutable_fields_client.rs`)

## Refer to permissions in a proof

With `--check-loans`, you can ask whether two named references designate any of the same bytes. For example, if `p.left` and `p.right` are consecutive `u32` fields in a `#[repr(C)]` record, you can write

```rust
use vstd::loans::{span, disjoint};

let a = &p.left;
let b = &p.right;
assert(disjoint(a, b));
assert(span(a).alloc == span(b).alloc);
assert(span(a).hi == span(b).lo);
```

To check what you could do through `r` at this line, write `assert(readable(r) && writable(r));`. Each clause checks the current permission without reading or writing the value. The same clauses can appear as loop invariants. A writable assertion fails for a frozen shared `&u32`. The compiler accepts these permission clauses as positive conjuncts. Working examples (`evidence/tbmon/modular/surface_permissions.rs`)

To say which reference a copy came from, write `assert(below(child, parent));`. The child comes first. After `let child = parent;`, a check of `below(parent, child)` fails even though both references contain the same address. You can use a branch to state the origin that applies to the selected reference. Copies and branch selection (`evidence/tbmon/modular/surface_ancestry.rs`)

Each assertion observes the reference at that line. A rebinding changes which span you see. Two zero-valued integers in different fields still have different spans. For array elements, `disjoint(a,b)` can depend on the two runtime indices. Inside a public `ensures`, `span(p)` for a shared parameter and `span(old(p))` for a mutable parameter observe the incoming reference. In both cases `span(r)` observes the normal return. Body observations (`evidence/tbmon/modular/check_surface_spans.py`) · Checked public clauses (`evidence/tbmon/modular/check_public_spans.py`)


| Surface syntax | What the author can use today |
| --- | --- |
| `loans::span(r)` | Observes a supported named reference in a body assertion or loop invariant. A supported return `ensures` can relate the result span to the incoming referent. |
| `loans::disjoint(p, q)` | Checks whether two supported named references designate disjoint byte ranges in an assertion or loop invariant. |
| `loans::readable(r)`, `loans::writable(r)`, `loans::below(child, parent)` | Positive clauses in checked assertions and loop invariants. The first two check access permission and the last checks ancestry. |
| `loans::span(r).elems(a, b)` | Selects an element range on supported named array and slice references. A saved byte span has no element type. |
| `loans::extent(r)` | Observes a supported reference's allocation bounds in its checked body. |
| `loans::tag(r)`, `loans::state()` | Proposed observations of a reference's tag and the current watch. |
| `accesses(...)` | Proposed syntax for describing ordered accesses at a call boundary. The compiler currently derives effects for supported bodies. |

Body assertions and loop invariants support the span, disjointness, permission and ancestry observations described above. In public contracts the implemented observation is `span` in a supported shared- or mutable-return `ensures`. Public permission clauses remain proposed. For example, `ensures loans::writable(rest)` would promise that the caller receives a result whose loan permits a write over the whole returned span. A write to a single element uses that element’s smaller access range. The loan check and the ordinary checks for bounds, alignment, and value validity are separate obligations.

The monitor follows an arbitrary loan, protector, and byte through the program. A lemma using `loans::state()` talks about that one choice. A clause such as `loans::writable(r)` requires the result for all choices. General Boolean uses of these clauses, ancestry for arbitrary raw pointers, and dedicated `accesses(...)` syntax remain design work.

## Borrow a tracked value from a reader handle

The reader lock in the cuckoo-table example exposes a tracked borrow of its protected value. A client uses the ordinary interface.

```rust
let tracked r = h.borrow();
other.release_read();
proof { observe_guard(r); }
h.release_read();
```

Here `observe_guard` is an empty proof function with a tracked reference parameter. The call uses the borrow even though it has no executable effect. The library's exported contract ties `r` to the reader token held by `h`. Releasing `other` leaves that token live. Moving `h.release_read()` above the proof call makes the checker report the expired borrow at `r`. A pure assertion about the mathematical value of `*r` after release is still allowed. The client writes no loan clauses. Same-crate and separate-crate examples (`evidence/tbmon/modular/check_read_guard.py`)

## Read a failed check

With the prototype, `--check-loans --output-json` records `physical_loans` in the function details. `local_frame_instrumented` means the compiler inserted its local monitor. `parameter_needs_lowering` means that this implementation still needs a rule for a parameter at the call boundary. Read that status alongside the verification verdict. A diagnostic should identify the access or borrow whose obligation failed. A weak call summary or missing invariant can leave the verifier unable to prove the check. For example, if a result can point anywhere in a pair according to its summary, the verifier has to consider a conflict with either field. A checked postcondition naming the actual field can resolve that failure. A UB counterexample requires a reachable execution from real inputs that reaches the failing access under the supported semantics.

A mutable scalar parameter can have status `mutable_scalar_callee_instrumented`. For a leaf that only reads, the caller proves it can make a protected mutable reservation. If the body stores through the parameter, the caller must also establish write permission. A conditional store can leave two possible post-states. A caller that depends on which branch wrote needs a more precise contract. Source examples (`evidence/tbmon/corpus/sst/mutable_boundary.rs`)

Copying an entire plain `Copy` record needs no extra annotation when its layout is known and all its bytes belong to its fields. In `p.to = p.from` each access has the width of the field's full type. A caller can use the provider's checked effect with its source removed. Padded records and records holding references still require more support for whole-value transfers. Example (`evidence/tbmon/modular/record_transfers.rs`)

For `incr2(y: &mut u32) { incr(y); incr(y); }` the author writes the ordinary Rust calls and any desired value postcondition. The compiler records both invocations in the wrapper's exported loan contract. Clients can use that effect with the provider source absent. The current rule covers an ordered sequence of proven mutable scalar leaf calls and accesses to the same incoming reference. Provider source (`evidence/tbmon/modular/nested_mutable_calls.rs`) · Client source (`evidence/tbmon/modular/nested_mutable_client.rs`)


## Try the prototype

From the project root, after building the candidate, check the program with the installed pass.

```sh
source/target-verus/release/verus \
  --check-loans --crate-type rlib --edition 2021 \
  evidence/tbmon/modular/surface_permissions.rs
```

This verifies a mutable local, a frozen shared read and a loop invariant. Add `--output-json` to inspect each function’s `physical_loans` field. On other programs a successful value proof can coexist with `unsupported_body` or `missing_call_contract`. Those functions still need a physical loan proof. Add `--cfg shared_write` to see the failure at `assert(writable(s))`. The Rust function performs no write there. That assertion asks the checker to establish permission for one. Program (`evidence/tbmon/modular/surface_permissions.rs`)

You can declare a local reference before assigning it. In `let s: &u32; if take { s = &x; return *s; }`, the compiler checks the loan of `x` on the branch that reads `s`. If a branch reassigns a shared reference, the subsequent read uses the loan selected on that path. When a loop replaces a reference with a borrow of a known local or field, the checker can retain the origins and permissions that a later use needs. In `select_source` it tracks both `a` and `b`. The author supplies the ordinary invariant about the value read through `s` and the compiler checks the loan on both paths. Moving a mutable reference out of a separately initialized slot by value still needs a compiler rule. Tested source examples (`evidence/tbmon/false_alarms/reference_declarations.rs`)

For a function such as `pub fn observe(x: &u32) -> u32 { *x }`, the compiler can now check the body with an arbitrary incoming monitor. The status is `shared_scalar_callee_instrumented`. Writing `ensures result == *x` expresses its ordinary functional contract. The checker supplies the internal conditions for borrowing the argument and releasing its protector. A safe Rust caller can still pass a reference to zero. At a supported call the checker proves these conditions and applies the effect from the compiled provider. If a provider with that signature has no certified effect, the caller’s JSON reports `missing_call_contract` and identifies the call. Shared-reference examples (`evidence/tbmon/corpus/sst/shared_boundary.rs`)

Read **What you would write** in a main gallery card to see the proposed source. Read **Everything visible** to see the generated Verus program with its ghost arguments, monitor calls, and inferred clauses. The expanded source uses the stricter Mode S monitor and models typed spans with logical element slots. The separate design review cases include hand-written Tree Borrows checks, including a byte bounds example. The candidate VIR pass handles a subset of tracked ownership and returned borrows. It inserts physical loan checks for address-taken scalar and fixed-array locals, and for fields in concrete local records. With nested fields it adds each rustc offset to the current subobject address. A shared borrow of a supported frozen record covers its full size, including any padding. A field read checks only the bytes of that field. Whole mutable borrows of padded records still need a rule. Field declaration order can differ from increasing address order. In the gallery’s `tiny` example the author writes ordinary references. Native Verus output shows which tag the compiler checks at each write and at the final read. The public permission clauses, general byte layout support and agreement with Miri across those cases remain open. [Current compiler design](IMPLEMENTATION-DESIGN.md)

[Instrumentation design](INSTRUMENTATION-DESIGN.md) · Gallery evidence (`evidence/tbmon/gallery/README.md`)
