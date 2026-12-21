# What the experiments establish

**Baseline at `626abfcc4`.** We replayed the fork's loan suite,
a separate set of Rust and Verus probes, and the plain-Rust mirrors
under Miri. These answer different questions. The
[reproduction guide](../appendix/reproduce.md) records the tools,
commands and controls.

## Read a result in three passes

1. Did processing reach the intended check? Inspect the physical status
   of the provider, consumer and client, plus any tracked-resource path.
2. Which obligation failed or succeeded? Locate the operation, its proof
   inputs and whether the diagnostic came from the frontend or a solver.
3. What changes when the needed guarantee is removed? Pair positive
   examples with a failing control. A resource-limit failure cannot
   substitute for the expected failed obligation.

## Regression suite

The comparison harness passed **152 active tests** and skipped 12.
Running just the 12 ignored tests produced 12 failures. Those tests
state desired outcomes that differ from the current baseline. A
passing active test may assert a rejection or missing coverage. The
test count cannot be converted into a fraction of safe programs.

| Family of ignored expectations | Count | Current issue |
|---|---:|---|
| `v06` and `w02c/w02f` | 3 | Selector and write precision |
| `p1a`, `p2` and `apply_opaque_v2` | 3 | Repeated-call cost, discard and missing caller effect |
| Composed examples | 5 | Loop invariants, protector return, expression branches and whole-record writes |
| `x03` | 1 | Historical expectation under a stricter external-body boundary |

The [trust discussion](../04-function-pointer-contracts/boundaries.md#where-the-responsibility-changes)
explains why the last row is different. We retained the original test.
The missing proof behind `pointer_call_effect` and incomplete unified
callable mechanism are additional issues that need not change any
existing pass/fail result.

## Concrete paths under Miri

The source suite has 23 composed functions in eight families. We ran
the mirror for 33 input combinations. Some functions take a Boolean,
others a loop count from 0 through 3. Every expected return or UB site
matched the replay. In a separate two-run experiment, a read-only
protector release allowed the later store and a write-back release
disabled the new sibling.

| Mirror variant | Observation |
|---|---|
| Parent read after a child write | The next child write failed with Frozen permission. |
| Active receiver | The write in `bump` failed. |
| Write while the argument is protected | The write failed with a conflicted reservation. |
| Write after `keep` returns | The caller returned 2. |
| Repeated write then owner read | The failure needed a second iteration. |
| Write selected by the same Boolean as the borrowed branch | The failing input was true. |

The mirrors use raw pointers where rustc would otherwise reject the
source. The checks concern specific interpreter executions. They do
not prove equivalence of lowered traces, all inputs, tracked resource
validity or absence of other classes of UB.

The fork's earlier [composed comparison](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/rust_verify_test/tests/loans/README.md#composed-scenarios)
classifies **16 of 23 functions** as agreeing with a physical loan
proof, two as false alarms and five as lacking coverage. The 33 mirror
runs supply the input matrix, not 33 verified functions. A newer
nightly replay does not turn that historical classification into a
general soundness result.

## Specific checks in the fork

| Fixture | Result | What it establishes |
|---|---|---|
| `row2_pointer` | B verifies, C fails at delivery and cleanup | This client needs the returned-tag guarantee. |
| `apply_opaque_v2` | B verifies the opaque read, `uses` has `missing_call_contract` | A consumer proof can coexist with a gap in its caller. |
| `exec_lender_live` and `exec_lender_written` | B accepts one reader and rejects the other | The delivered effect distinguishes the store, with a provider proof still owed. |
| `moved_lender_direct` | B rejects the stale token loan | A tracked check can fire without a physical owner. |
| `observe` | Value proof succeeds, return lowering missing | Equal contents alone cannot establish the effect. |

## Cost and scalability

The two interface invocations in `p1a_twice_alone` exceed the configured
solver resource budget on this baseline. The higher-budget neighbor
`p1b_twice_rlimit` is a separate experiment. An extra budget can reveal
a cost issue without improving the contract.

The fresh debug runs took 104.90 seconds for the active suite and
37.96 seconds for the ignored set on one macOS arm64 machine. These
are individual harness times. No speedup follows from them. A useful
comparison needs matched configurations and several runs with the
same inputs, limits, thread count and cache policy. Record per-query
solver work, coverage and generated obligations, including functions
that never coerce a callable. Constant monitor storage does not bound
solver work.
