# Function-pointer coercion and rust#25860 in verified Verus code

> This is a copy of a development note of the experimental loan checker
> (`--check-loans`); [README.md](README.md) lists the notes in this folder. Paths that
> start with `evidence/` name files of the measurement archive that produced the recorded
> numbers. That archive is not part of this repository. Programs that the loan tests run
> are in `source/rust_verify_test/tests/loans/fixtures/`, and links to them point there.
> Mentions of "the goal" or of a "shift" refer to the work plans of the development
> sessions, which are not included; reviewer-2 to reviewer-5 name independent review
> passes of that work.

This note concerns the function-pointer support in `tautschnig/verus`, branch `internal/09d09ee` (tip `4b2a8d22`, commit `0bc472f9` "Support dyn Fn(A) -> R trait objects and fn(A) -> R function pointers"; the same change is `9a0486da` on `internal/c3f0aa9`). It explains a lifetime obligation that rustc defers from a function's declaration to its call sites, how rustc loses that obligation at a function-pointer coercion (rust#25860), and why the branch, by accepting that coercion, accepts programs that are not well typed. It then proposes a way to discharge the deferred obligation with the loan monitor we have built on Verus. It is not a patch.

## Summary

rust#25860 is a soundness bug in rustc's lifetime checking. Coercing a function item to a higher-ranked function-pointer type can drop a lifetime bound that the function's body relies on, and rustc accepts the coercion. Safe code can then use the pointer to turn a short-lived reference into one with an arbitrary lifetime: it can read freed memory, or use a borrow after it has ended. rustc accepts such programs even though they are not well typed under Rust's typing rules.

Upstream Verus rejects every coercion of a function item to a function pointer ("Verus does not currently support casting a pointer"), so verified code cannot contain the coercion rust#25860 requires. A verified program can depend on the bug only through an `external_body` annotation, for example a function whose trusted lifetime signature extends a reference. The responsibility for that trusted contract lies with the person who writes the annotation, not with Verus.

The branch accepts these coercions and lowers them to VIR. VIR carries no lifetimes, so the branch leaves the lifetimes of the coercion to rustc's borrow checker, which accepts the rust#25860 coercion. The branch adds no check of its own. As a result, no stage of verification rejects a program built on the coercion, even when the program has no `external_body` annotation involved in the bug. Verus then proves postconditions about the program that its executions refute.

We measured two programs on the branch:

| Program | Claim Verus proves | Erased execution | Miri (Tree Borrows) |
|---|---|---|---|
| `expand_fnptr.rs` | `example_a() == 7` | returns 99 (3 of 3 runs) | use-after-free, 4 of 4 seeds |
| `stale_reader_fnptr.rs` | `before == after` | prints `before 1, after 2` (8 of 8 runs) | data race, 4 of 4 seeds |

Upstream Verus rejects both programs at the coercion. Changing the first claim to `example_a() == 8` makes verification fail on the branch, so the false proof is not vacuous.

## Implied bounds are an obligation deferred to the call site

rustc checks a function body under the assumption that its parameter types are well formed (WF). For a reference type `&'a T`, well-formedness requires `T: 'a`; a nested reference `&'a &'b U` is therefore WF only if `'b: 'a`. These consequences of the parameter types are the function's implied bounds. The body may rely on them without stating them.

At the declaration, an implied bound is an assumption. It becomes an obligation at each call site: the caller must supply arguments of the declared parameter types, and a value of a type exists only if that type is WF. Supplying the arguments discharges the obligation. The scheme is sound as long as every call site that reaches the body still has to supply arguments of the declared types.

The exploit uses a function that relies on one implied bound:

```rust
fn lifetime_translator<'out, 'inp, T>(_proof: &'out &'inp (), val: &'inp T) -> &'out T { val }
```

Returning `val: &'inp T` as `&'out T` requires `'inp: 'out`. The parameter type `&'out &'inp ()` implies that bound, so the body type-checks. A direct call is sound: to produce an argument of type `&'out &'inp ()`, the caller must already have `'inp: 'out`.

## How rustc loses the obligation (rust#25860)

The issue has been open since 2015-05-28 under the title "Implied bounds on nested references + variance = soundness hole". The exploit coerces `lifetime_translator` to a higher-ranked function-pointer type and calls it through the pointer:

```rust
fn expand<'short, 'long, T>(x: &'short T) -> &'long T {
    let f: for<'x> fn(&'static &'static (), &'x T) -> &'long T = lifetime_translator;
    f(&&(), x)
}
```

The lifetimes `'out` and `'inp` are late-bound, so the item's type is `for<'out, 'inp> fn(&'out &'inp (), &'inp T) -> &'out T`. rustc checks the coercion as a subtyping between the two higher-ranked types. For an arbitrary `'x`, it replaces `'out` and `'inp` by inference variables `?a` and `?b` and checks each position:

| Position | Requirement | Constraint |
|---|---|---|
| parameter 0 (contravariant) | `&'static &'static ()` <: `&?a &?b ()` | `'static: ?a`, `'static: ?b` |
| parameter 1 (contravariant) | `&'x T` <: `&?b T` | `'x: ?b` |
| return (covariant) | `&?a T` <: `&'long T` | `?a: 'long` |

The assignment `?b = 'x`, `?a = 'long` satisfies every row, so rustc accepts the coercion. The check rustc omits is the well-formedness of the source signature at that instantiation: `&'long &'x ()` must be WF, which requires `'x: 'long`. The bound is false for every `'x` shorter than `'long`.

Variance is what makes the omission possible. By covariance, `&'static &'static ()` is a subtype of `&'a &'b ()` for every `'a` and `'b`, including pairs for which the supertype is not WF. After the coercion, a call through `f` must supply an argument of type `&'static &'static ()`, which is WF unconditionally. The body of `lifetime_translator` still assumes `'inp: 'out`.

The deferred obligation is therefore lost. The declaration deferred `'inp: 'out` to the call site. The coercion replaced the parameter type that call sites must satisfy with one that no longer implies the bound. No call site discharges it. `expand` returns its argument with a lifetime its caller chooses freely, so safe code built on it can read freed memory, or hold a reference past the end of the borrow it came from.

## What the branch changes in Verus

Verus models a shared reference as its value and relies on rustc's borrow checker for the facts that make the model valid: a reference designates live memory, and no write conflicts with it while it is in use. Verus checks lifetimes by running rustc's borrow checker (`mir_borrowck`) on each verified function body, including its ghost code. The MIR comes from Verus's fork of rustc's MIR construction (`rustc_mir_build_verus`), which erases spec code and keeps exec and proof code, so tracked resources are borrow-checked together with the exec program (`rust_verify/src/verifier.rs`, `run_lifetime_checks_on_verus_aware_items`). A coercion that rustc's borrow checker accepts is therefore accepted by Verus's lifetime check.

**Upstream.** `Adjust::Pointer` is unsupported, so the coercion in `expand` is rejected before lifetimes are considered. A user can still write `expand` as an `external_body` function. The false proofs then depend on an `external_body` annotation with an incorrect lifetime signature. The responsibility for that signature lies with the person who wrote the annotation, as it does for an incorrect `ensures` on an `external_body` function.

**The branch.** Commit `0bc472f9` models `fn(A..) -> R` as `&dyn Fn(A..) -> R`, and lowers the fn-item and closure coercions (`ReifyFnPointer`, `ClosureFnPointer`, implicit or as an `as fn(..)` cast) to `ToDyn` of the callable. Three parts of the change matter here:

1. The lowering of the pointer type discards the binder (`rust_to_vir_base.rs`, line 1649): `let sig = sig_tys.skip_binder();`. VIR keeps no record that the target is higher-ranked.
2. The coercion (`rust_to_vir_expr.rs`, `fn_pointer_coercion_to_vir`, line 1715, and the adjustment at line 2133) adds no obligation for the implied bounds of the source item. After lowering, nothing records that `lifetime_translator`'s body was checked under `'inp: 'out`.
3. The new `dyn Fn` axioms (`vir/src/traits.rs`, `dyn_fn_closure_axioms`, line 1279) give a call through the pointer the `call_requires` and `call_ensures` of the target function.

The first two parts leave the coercion's lifetimes to rustc alone, and rustc accepts the rust#25860 coercion. The third part turns that acceptance into a false proof. `f(&&(), x)` receives the postcondition of `lifetime_translator`, `*r == *val`, so Verus proves `*expand(x) == *x` for a result whose lifetime the caller chooses. In `expand_fnptr.rs` that proves `example_a() == 7` for a program that returns 99 after a use-after-free:

```rust
fn dangling() -> (r: &'static u32) ensures *r == 7 {
    let b = Box::new(7u32);
    expand(&*b)
}

fn example_a() -> (v: u32) ensures v == 7 {
    let r = dangling();
    let _other = Box::new(99u32);
    *r
}
```

The program is not well typed under Rust's typing rules; rustc accepts it only because of rust#25860. Before the change, Verus rejected the construct the defect requires. After the change, Verus accepts it, the only lifetime check applied to it is rustc's, and no further check exists that could reject the program. With respect to this defect the branch is less sound than the upstream Verus it extends: a false theorem now requires no `external_body` annotation, so no annotation author carries the responsibility for it.

## The deferred obligation must be discharged somewhere

A sound treatment must account for the obligation the coercion drops. Let `F` be a function item whose parameter types imply a set of outlives bounds `B` over its late-bound lifetimes. Let the target be `for<'x..> fn(J_1..J_n) -> K`, and let `σ` be the instantiation of `F`'s lifetimes found by the subtyping check. Every call through the pointer reaches `F`'s body, which assumes `B[σ]`. The obligation is:

> For every instantiation of `'x..`, the WF of `J_1..J_n` entails `B[σ]`.

For `expand`, `B = {'inp: 'out}` and `σ = {'out := 'long, 'inp := 'x}`. The obligation `'x: 'long` for every `'x` is false. A coercion that loses no implied bound, such as `fn id<'a, T>(x: &'a T) -> &'a T` to `for<'x> fn(&'x T) -> &'x T`, satisfies the obligation trivially because `B` is empty. So do the coercions in the branch's tests (`fn(u64) -> u64`).

The obligation can be discharged at one of two places.

**At the coercion, statically.** Compute `B` from `F`'s signature with rustc's outlives-bounds query, apply `σ`, and check entailment. A conservative version rejects any coercion whose source item has an implied bound between two of its own late-bound lifetimes that the target type does not restate. Either version rejects the coercion in `expand`. Both re-implement part of rustc's region reasoning, which is the part upstream rustc has not fixed, and both cover only defects that arise through function-pointer subtyping.

**At each use of the result, with the loan monitor.** The obligation exists for one purpose: a reference returned through the pointer must not be used after the borrow it came from has ended. In `expand`, `'x: 'long` says that `x`'s borrow outlives every use of the result. Instead of proving that bound for all `'x` at the coercion, one can check, at each use of the result, that `x`'s lender is still live. That check needs no lifetimes. It needs only to know which argument the result comes from.

## Discharging the obligation with the loan monitor

We maintain an opt-in VIR pass (`--check-loans`, on upstream Verus `3c691b20`) that checks borrow validity independently of rustc. It runs with `--no-lifetime`, so it assumes no lifetime fact from rustc. A borrowed reference carries ghost state identifying its lender: a local, a field of a tracked resource, or a lock's read handle. Every event that ends or invalidates the lender (a move, a release, a write through a conflicting path) advances a ghost generation. Every use of the reference asserts that the generation it recorded is still current. A violation is reported at the use, for example `loan check: the tracked borrow retained by 'state' must still be live`.

For calls, the monitor uses a provenance contract for the callee's result: "the result borrows parameter `i`, through fields `f`". The pass derives the contract from the callee's body (`vir/src/loan_check/returned_dependency.rs`), and the caller applies it (`vir/src/loan_check/retained.rs`). The contract states where the result points. It assumes nothing about lifetimes, so it carries no obligation to a call site.

The branch's lowering makes every step of the rust#25860 program visible to this analysis:

| Step | VIR on the branch | What the monitor derives |
|---|---|---|
| declaration of `lifetime_translator` | a verified body, `{ val }` | the result borrows parameter 1 |
| coercion | `ToDyn(lifetime_translator)` | the pointer's target is `lifetime_translator` |
| call `f(&&(), x)` | a call of a `&dyn Fn` value; the branch's axioms select the target's `call_ensures` | selecting the target's contract in the same way: the result borrows `x` |
| use of the result | an ordinary read | assert that `x`'s lender is still live |

In `example_a` the asserted condition fails at the read `*r`: the `Box` that lent the reference in `dangling` was dropped when `dangling` returned. In `stale_reader_fnptr.rs` it fails at the second read through the cell permission: the permission was borrowed from a read handle that the thread has already released. Both reads are the accesses Miri reports as undefined behavior.

The deferred obligation thus becomes a monitored one. rustc assumes the implied bound at the declaration and loses it at the coercion; the monitor never assumes it, and checks its operational meaning at each use.

We have measured the use-site check on the same threaded program without the pointer (`stale_reader_direct.rs`, the borrow taken directly from `reader.borrow()`). Under `--check-loans --no-lifetime` the monitor reports the stale read at the read itself; stock Verus with `--no-lifetime` proves the false claim. The monitor accepts the correct variant that reacquires the lock before the second read (`reacquire.rs`), and Miri reports no undefined behavior for that variant on 8 of 8 seeds.

We have not measured the check on the branch. Our pass and the branch have different bases (`internal/09d09ee` is 246 commits ahead of and 315 commits behind upstream `main`). The pass does not yet propagate provenance through `ToDyn` or through calls of `&dyn Fn` values. The work required is:

1. Propagate provenance contracts through `ToDyn` of a function item, and through calls of a value whose target is a known function item.
2. Derive contracts for exec functions that return a reference derived from an exec reference parameter. The current derivation accepts tracked parameters only; for that reason it fails on the identity `fn expand<'a, T>(x: &'a T) -> &'a T { x }`.
3. Reject a use of a reference returned through a pointer whose target is unknown (a pointer received as a parameter or read from a field). The pass already rejects uses of results from any callee without a contract. The alternative is a provenance contract carried by the pointer type.
4. Reject an `external_body` function whose output lifetime appears in no input and is not `'static`, unless it states its provenance explicitly. That signature shape is the one rust#25860 produces. The lifetime signatures of other `external_body` functions remain trusted, as the rest of their specifications are.

## Recommendation

Until the obligation is discharged by one of the two methods, the branch should reject coercions that lose an implied bound. Two restrictions achieve that: the conservative static check above, or rejecting coercions of items whose parameter types imply an outlives bound between two of the item's late-bound lifetimes (for example a parameter of type `&'a &'b T`). Neither restriction affects the coercions in the branch's tests.

We would like to integrate the use-site discharge with the branch's function-pointer lowering. The monitor would then discharge the obligation without trusting rustc's lifetime check for this construct. It would also detect stale uses that arise from other defects in rustc's lifetime checking, which the static check does not cover.

## Reproduction

The files are in `evidence/tbmon/runs/2026-12-17-fnptr-hole/` (`summary.txt`, the two programs, all logs). The branch was built with `vargo build --release` on rustc 1.98.1 with Z3 4.16.0; vstd built with 2075 verified and 0 errors.

```sh
v=verus-tautschnig/source/target-verus/release/verus   # clone of tautschnig/verus, branch internal/09d09ee, 4b2a8d22
cd evidence/tbmon/runs/2026-12-17-fnptr-hole

$v --edition 2021 expand_fnptr.rs             # 4 verified, 0 errors
$v --edition 2021 stale_reader_fnptr.rs       # 4 verified, 0 errors
$v --edition 2021 control_wrong_claim.rs      # postcondition not satisfied (claim v == 8)

$v --edition 2021 expand_fnptr.rs --compile -o expand_fnptr-bin && ./expand_fnptr-bin
#   example_a returned 99
$v --edition 2021 stale_reader_fnptr.rs --compile -o stale_reader_fnptr-bin && ./stale_reader_fnptr-bin
#   before 1, after 2
```

Miri runs the erased programs from a Cargo crate that depends by path on the vstd of our loan-checker tree, not on the branch's vstd (`evidence/tbmon/runs/2026-12-17-stale-reader/miri/`). We have not rerun Miri against the branch's vstd. The binaries compiled by the branch itself (`--compile` above) show the same observable results.

```sh
MIRIFLAGS='-Zmiri-tree-borrows -Zmiri-seed=0 -Zmiri-preemption-rate=0.5' \
  cargo +nightly miri run --offline --quiet --bin expand_fnptr
#   Undefined Behavior: constructing invalid value: encountered a dangling reference (use-after-free)
#   at `let r = dangling();`
MIRIFLAGS='-Zmiri-tree-borrows -Zmiri-seed=0 -Zmiri-preemption-rate=0.5' \
  cargo +nightly miri run --offline --quiet --bin stale_reader_fnptr
#   Undefined Behavior: Data race detected between (1) non-atomic write on thread `unnamed-1`
#   and (2) retag read of type `u32` on thread `main`
```

`stale_reader_fnptr.rs` uses `external_body` only for a scheduling flag (a relaxed atomic load and store with `yield_now`). The flag imposes the order "the reader releases, the writer writes, the reader reads again". It creates no happens-before edge and has no specification. The program, the lock, the cell permission, and the lifetime-extending functions are all verified code.
