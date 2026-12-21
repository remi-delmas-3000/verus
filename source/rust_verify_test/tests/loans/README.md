# Loan checker tests (experimental feature)

These tests cover an experimental extension that is not part of upstream Verus: the loan
checker enabled by `--check-loans`, and the loan effects it carries through function
pointers. The flags, the diagnostics and the coverage statuses may change or disappear
without notice. The design notes are in [`source/docs/loans/`](../../../docs/loans/README.md).

## Running

From `source/`:

```sh
vargo test -p rust_verify_test --test loans
vargo test -p rust_verify_test --test loans -- --ignored
vargo test -p rust_verify_test --test loans -- modular:: composed::protector_end
```

With 8 test threads on a debug build the first command took 265 s (measured 2026-12-20).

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

Check both the exit status and physical coverage. With `--check-loans --no-lifetime`,
a selected caller with `missing_call_contract` now reports incomplete verification at the
call site. A provider outside a partial selection needs a separately verified export.
Other statuses such as `unsupported_body` and `*_needs_lowering` remain outside the
physical proof even when ordinary verification succeeds.

## Layout

| Module | Content |
| --- | --- |
| `modular.rs` | [Stage 2 direct-call tests](../../../docs/loans/STAGE-2.md) for imported effects, protector release, forwarding and discarded results. |
| `acceptance.rs` | One-crate programs for loan effects carried through function pointers: a single target, a join, the opaque consumer `apply`, and their negative and control runs. |
| `composed.rs` | Eight scenarios that pair safe and undefined-behavior functions differing in one statement, each exercising one Tree Borrows interaction; Miri gives the verdict of every function (below). |
| `cross_crate.rs` | Provider, consumer and caller in separate crates; the provider built without `--check-loans`; a borrowed external_body provider; callers verified without the provider's source. |
| `rules.rs` | The deciding programs of the function-pointer rules in `IMPLEMENTATION-DESIGN.md`. |
| `dropped_bounds.rs` | Coercions that drop implied bounds (rust#25860) and their neighbors, in modes A and B. |
| `gallery.rs` | 83 gallery functions of the base loan checker in mode L. A change here is a change of the base checker to review; it may or may not be a regression. |
| `known_gaps.rs` | Ignored tests that state intended outcomes (below). |
| `harness.rs` | The runner. |

The programs are in `fixtures/<module>/`. Their file names keep the identifiers that the
design notes cite (`v06_join_correlated.rs`, `x03_extbody_getter.rs`), so a citation finds
its test.

## Composed scenarios

Each fixture in `fixtures/composed/` combines two or three primitives (a reborrow, a parent or
owner access, a method receiver, a protected argument, a field projection, a loop, a branch, a
call through a function pointer) so that the verdict depends on their interaction. Its `ok_`
and `ub_` functions differ in one statement, and its header states the Tree Borrows rule
involved. rustc's borrow check rejects the functions marked `#[cfg(rustc_rejects)]`. The
tests compile them only with `--cfg rustc_rejects`, in modes A, B and C. Mode A pins rustc's
rejections, mode L checks the functions rustc accepts, mode B checks all of them, and mode C
shows that the pointer scenarios depend on the effect the pointer carries.

The verdicts come from Miri with `-Zmiri-tree-borrows` on the plain-Rust mirror
`fixtures/composed/miri/composed_miri.rs`. Where rustc rejects the Verus program, the mirror
creates the conflicting reference from a raw pointer with the same parent, so the retags and
accesses are unchanged. On rustc 1.96.0-nightly (b90dc1e59 2026-03-04), 33 runs cover every
function, and each argument value n = 0 to 3 or c = true and false. Every `ok_` function has
no UB. Every `ub_` function has UB at the access named in its header; the loop needs n >= 2
and the branch c = true. To repeat a run:

```sh
miri --sysroot "$(cargo +nightly miri setup --print-sysroot)" --edition 2024 \
    -Zmiri-tree-borrows composed_miri.rs -- ub_write_then_read_in_loop 2
```

Current direct-call and local tests in `composed.rs` cover both branch forms, whole-record
writes, loop reservations and protector release. The selected-function controls for these
scenarios now run in the active suite, including `modular::selected_protector_end`.

### Historical comparison with Miri (2026-12-20)

The following table and discussion describe the original baseline for 23 functions.

| Fixture | Functions | Same verdict, with a loan proof | Difference |
| --- | --- | --- | --- |
| `parent_access` | 4 | 4 | none |
| `two_phase` | 3 | 3 | the undefined behavior inside `bump` is reported at the call |
| `field_parent` | 3 | 2 | `ub_record_write` is `unsupported_body` |
| `loop_reserved` | 2 | 1 | `ok_reads_then_write` is rejected at the write after the loop |
| `branch_correlated` | 4 | 2 | the two `if` expression forms are `unsupported_body` |
| `protector_end` | 2 | 0 | `keep` and `keep_write` report `returned_reference_needs_lowering`, their callers `missing_call_contract` |
| `pointer_field` | 3 | 3 | none; mode L agrees on the function rustc accepts |
| `pointer_loop` | 2 | 1 | `ok_reads_then_owner_write`, which rustc accepts, is rejected in modes L and B |

No function with undefined behavior verifies with a loan proof. The safe functions of
`loop_reserved` and `pointer_loop` are false alarms. Each primitive of those two
compositions verifies on its own: the loop without the owner reads, the owner reads without
the loop, and the loop after a direct call `first(&a)` in place of the pointer call. In the
two unsafe loop functions mode B also reports an owner access that Tree Borrows permits
(`loop_reserved.rs:52:13`, `pointer_loop.rs:57:9`); the tests pin these sites as well. Five
ignored tests in `known_gaps.rs` state the intended outcomes.

## Origin of the expectations

The expected outcomes were recorded with this harness and compared with the measurements
that the design notes cite for the same build. Of 598 compared fields, 579 agree. The other
19 are mode-A runs that stop at a rustc lifetime error: the archived text output prints no
verification-results line there, while `--output-json` reports 0 verified and 0 errors; their
first error and its location agree. The 30 rule steps that the archive replayed on the same
build agree in exit status, counts, coverage and every error.

## Historical gap register

This table records the earlier outcomes. The remaining tests in `known_gaps.rs` are
ignored by default. Some now pass and still need review of their proof coverage.

| Test | Intended | Observed | Open item in `IMPLEMENTATION-DESIGN.md` |
| --- | --- | --- | --- |
| `gap_x03_extbody_getter` | mode B rejects | succeeds with 2 verified; the program has undefined behavior | first missing compiler rule: a pointer value from unchecked code is trusted |
| `gap_v06_join_correlated` | mode B verifies | rejected at `*r` | open requirement 3: a join does not keep its selector |
| `gap_w02f_direct_static_write` | mode B verifies | rejected at the write `*m` | open requirement 6: precision of the static outcome |
| `gap_w02c_write_live_unused` | mode B verifies | rejected at the write `*m` | open requirement 6 |
| `gap_p2_discard_alone` | `apply_discard` instrumented | `unsupported_body` | open requirement 7: a discarded result is not lowered |
| `gap_p1a_twice_alone` | mode B verifies | resource limit exceeded at 10:1 | rule 10: two interface calls exceed the scaled limit |
| `gap_apply_opaque_v2` | `uses` covered by an exported frame effect | `missing_call_contract` | open requirement 5 |
| `gap_composed_pointer_loop` | mode L verifies | rejected at `*r` in the loop and at the loop invariant | composed finding 1 |
| `gap_composed_loop_reserved` | `ok_reads_then_write` verifies in mode B | rejected at the write `*m` after the loop | composed finding 2 |
| `gap_composed_protector_end` | both callers have a loan proof; the unsafe one is rejected | `missing_call_contract`; both succeed | composed finding 3 |
| `gap_composed_branch_if_expr` | both `if` expression functions have a loan proof; the unsafe one is rejected | `unsupported_body`; both succeed | composed finding 4 |
| `gap_composed_record_write` | `ub_record_write` rejected with a loan proof | `unsupported_body`; succeeds | composed finding 5 |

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
