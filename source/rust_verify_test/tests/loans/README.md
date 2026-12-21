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
vargo test -p rust_verify_test --test loans -- reference_values:: interactions::pointer_transfers
vargo test -p rust_verify_test --test loans -- clauses::
```

With 8 test threads on a debug build the first command took 265 s (measured 2026-12-20).

The [design document](../../../docs/loans/README.md) explains how to interpret the paired controls.
A `.variant` step derives a second source file from an existing fixture. Each edit must
match exactly once so that a renamed variable cannot silently disable the control.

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
| `clauses.rs` | Provider and caller checks for public loan clauses, shared reader requirements, watch restrictions and mutable reservations. |
| `reference_values.rs` | Reference wrappers, nested values, geometry, raw casts and prophecy preservation. |
| `modular.rs` | [Stage 2 direct-call tests](../../../docs/loans/README.md#modular-direct-calls) for imported effects, protector release, forwarding and discarded results. |
| `acceptance.rs` | One-crate programs for loan effects carried through function pointers: a single target, a join, the opaque consumer `apply`, and their negative and control runs. |
| `composed.rs` | Eight scenarios that pair safe and undefined-behavior functions differing in one statement, each exercising one Tree Borrows interaction; Miri gives the verdict of every function (below). |
| `cross_crate.rs` | Provider, consumer and caller in separate crates; the provider built without `--check-loans`; a borrowed external_body provider; callers verified without the provider's source. |
| `rules.rs` | Function-pointer coercions, refinement and invalidation controls. |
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

The full run includes historical controls in `known_gaps.rs`. Their names and
ignore reasons record the original investigation. Check the current assertions
and coverage before drawing conclusions about support.

## Updating an expectation

On a mismatch the test panics with the observed outcome in the builder syntax of
`harness.rs` and keeps its inputs under `target-verus/<profile>/test_inputs/loans-<case>/`.
Setting `LOANS_RECORD=<dir>` writes the observed outcome of every case to `<dir>/<case>.json`
and skips the comparison.
