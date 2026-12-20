# Loan checker tests (experimental feature)

These tests cover an experimental extension that is not part of upstream Verus: the loan
checker enabled by `--check-loans`, and the loan effects it carries through function
pointers. The flags, the diagnostics and the coverage statuses may change or disappear
without notice. The design notes are in [`source/docs/loans/`](../../../docs/loans/README.md).

## Running

From `source/`:

```sh
vargo test -p rust_verify_test --test loans                # 144 tests
vargo test -p rust_verify_test --test loans -- --ignored   # 7 known gaps; each fails today
```

With 8 test threads on a debug build the first command takes 193 s (measured 2026-12-20).

## Modes

Each test is a sequence of `rust_verify` runs (steps) in one directory, so a later step can
import a crate that an earlier step exported. Each step uses one configuration:

| Mode | Flags | Use |
| --- | --- | --- |
| A | none | Plain Verus, with rustc lifetime checking. |
| B | `--check-loans --no-lifetime` | The loan checker in place of rustc lifetime checking. |
| C | B plus `--loan-pointer-control` | A control: drops the returned tag at calls through a function pointer, so a loan proof that depends on the pointer's contract must fail. |
| L | `--check-loans` | The loan checker with rustc lifetimes on. Proved loan effects are exported for other crates only in this mode. |

The shared harness (`tests/common`) accepts a fixed list of options and cannot pass these
flags, so `harness.rs` builds the same `rust_verify` command line and adds them.

## What a step asserts

A step lists its exit status, the verification counts, every error (message prefix,
`file:line:column`, prefix of the source text under the primary span) and the coverage
status of every function outside vstd (`func-details[..].physical_loans.status` in
`--output-json`). Some steps also list the loan-check assertions and monitor operations in
the SST of a function: `acceptance::apply_opaque_v2` checks that the SST of `apply`, which
sees only the callback interface of its pointer type, asserts "read must be permitted".

The exit status alone is not a loan verdict. A function reported as `missing_call_contract`,
`unsupported_body` or `*_needs_lowering` has no loan proof ("Read a failed check" in
`VERUS-LOANS-USER-GUIDE.md`), and its run can succeed although the program has undefined
behavior: `rules::v18a_inline_cast_if_stale` is such a case. The coverage lists pin these statuses, so
a change in coverage fails the test.

## Layout

| Module | Content |
| --- | --- |
| `acceptance.rs` | One-crate programs for loan effects carried through function pointers: a single target, a join, the opaque consumer `apply`, and their negative and control runs. |
| `cross_crate.rs` | Provider, consumer and caller in separate crates; the provider built without `--check-loans`; a borrowed external_body provider; callers verified without the provider's source. |
| `rules.rs` | The deciding programs of the function-pointer rules in `IMPLEMENTATION-DESIGN.md`. |
| `dropped_bounds.rs` | Coercions that drop implied bounds (rust#25860) and their neighbors, in modes A and B. |
| `gallery.rs` | 83 gallery functions of the base loan checker in mode L. A change here is a change of the base checker to review; it may or may not be a regression. |
| `known_gaps.rs` | Ignored tests that state intended outcomes (below). |
| `harness.rs` | The runner. |

The programs are in `fixtures/<module>/`. Their file names keep the identifiers that the
design notes cite (`v06_join_correlated.rs`, `x03_extbody_getter.rs`), so a citation finds
its test.

## Origin of the expectations

The expected outcomes were recorded with this harness and compared with the measurements
that the design notes cite for the same build. Of 598 compared fields, 579 agree. The other
19 are mode-A runs that stop at a rustc lifetime error: the archived text output prints no
verification-results line there, while `--output-json` reports 0 verified and 0 errors; their
first error and its location agree. The 30 rule steps that the archive replayed on the same
build agree in exit status, counts, coverage and every error.

## Known gaps

Each test in `known_gaps.rs` is ignored and states the outcome the design requires.

| Test | Intended | Observed | Open item in `IMPLEMENTATION-DESIGN.md` |
| --- | --- | --- | --- |
| `gap_x03_extbody_getter` | mode B rejects | succeeds with 2 verified; the program has undefined behavior | first missing compiler rule: a pointer value from unchecked code is trusted |
| `gap_v06_join_correlated` | mode B verifies | rejected at `*r` | open requirement 3: a join does not keep its selector |
| `gap_w02f_direct_static_write` | mode B verifies | rejected at the write `*m` | open requirement 6: precision of the static outcome |
| `gap_w02c_write_live_unused` | mode B verifies | rejected at the write `*m` | open requirement 6 |
| `gap_p2_discard_alone` | `apply_discard` instrumented | `unsupported_body` | open requirement 7: a discarded result is not lowered |
| `gap_p1a_twice_alone` | mode B verifies | resource limit exceeded at 10:1 | rule 10: two interface calls exceed the scaled limit |
| `gap_apply_opaque_v2` | `uses` covered by an exported frame effect | `missing_call_contract` | open requirement 5 |

Three open items have no ignored test, because their intended outcome is not a different
verdict. Open requirement 2: the identity effect at a residual-bearing call is applied
without a proof of the target's whole effect; `dropped_bounds::exec_lender_live` takes that
step. Open requirement 4: a cross-crate coercion with a residual obligation fails closed;
`cross_crate::residual_callers` pins that rejection. Open requirement 1 (requirement 23):
monitor effects of callable values travel through private tables, not through
`call_requires` and `call_ensures`; `acceptance::row2_pointer` is its smallest case.

## Updating an expectation

On a mismatch the test panics with the observed outcome in the builder syntax of
`harness.rs` and keeps its inputs under `target-verus/<profile>/test_inputs/loans-<case>/`.
Setting `LOANS_RECORD=<dir>` writes the observed outcome of every case to `<dir>/<case>.json`
and skips the comparison.
