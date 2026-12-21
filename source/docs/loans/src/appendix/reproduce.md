# Reproduce the experiments

All paths and commands on this page start in `verus/source/` in the
experimental fork. The Markdown sources live in `docs/loans/src/`.
The book uses the repository's examples and the Lean files on disk,
so build from a checkout that includes the working documentation.

## Build and check the book

```sh
mdbook build docs/loans
python3 docs/loans/check.py
```

Open `docs/loans/book/index.html` locally or run
`mdbook serve docs/loans`. The default check builds the book, checks
local links and inclusions, runs the Rust documentation tests and
checks the two-phase and type-only probes. The baseline used mdBook
0.5.2 and rustc 1.100.1 on macOS arm64. The Rust version is pinned by
the fork. A future rustc fixing the higher-ranked conversion should
change the result of the translator probe.

## Typeset the book

Use Python 3.9 or later, Pandoc 3 and XeLaTeX. The print edition was
built with Pandoc 3.14 and TeX Live 2026, including Libertinus, IBM Plex
Sans and JuliaMono. All three typefaces are available in TeX Live.

```sh
python3 docs/loans/pdf.py
```

This writes `demonic-loan-monitoring.pdf` and its standalone LaTeX
source to `docs/loans/print/`. Use `--tex-only` to generate the manuscript
without running TeX. To rebuild just that file, run
`latexmk -xelatex demonic-loan-monitoring.tex` next to it. Edit the
Markdown or the template for changes that should survive regeneration.
The two interactive demonstrations are presented as static traces.

## Code conventions

Code labeled proposed or schematic is illustrative. A Rust fence marked
`ignore` in the source can also be a Verus program, a fragment, or a
Miri-only test. The explicit replay steps below identify what is checked.
Do not run deliberate UB examples as native executables.

## Lean

Use Lean 4.35.0 with Elan. All files use Lean core. The protector model
imports the modular model. The helper compiles the local dependency in
a fresh temporary directory, treats warnings as errors and checks
the dependencies of the named theorems.

```sh
python3 docs/loans/check.py --lean
```

For manual verification of the sources, use

```sh
mkdir -p target/loans-lean
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true docs/loans/lean/Pointwise.lean
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -R docs/loans/lean \
  -o target/loans-lean/ModularLoans.olean docs/loans/lean/ModularLoans.lean
LEAN_PATH=target/loans-lean lean +leanprover/lean4:v4.35.0 \
  -DwarningAsError=true docs/loans/lean/Protectors.lean
```

The [pointwise](pointwise.md), [modular](modular.md) and
[protector](protectors.md) appendices reproduce the sources in order.
The count of theorems is a build check. The statements and premises
determine what has been established.

## Miri

The replay used `miri 0.1.0 (f5cedb83a7 2026-11-07)` with the
Tree Borrows flag, on the installed nightly. The original test guide
used an older nightly. Check the version when comparing traces.
The first setup may populate Miri's sysroot cache. With the nightly
Miri component installed, run

```sh
cargo +nightly miri --version
python3 docs/loans/check.py --miri
```

For one execution, set `case_name` to a function from the mirror.
For a loop append a count, for a branch append `true` or `false`.

```sh
case_name=ub_write_during_call
mirror=rust_verify_test/tests/loans/fixtures/composed/miri/composed_miri.rs
rustup run nightly miri --sysroot "$(cargo +nightly miri setup --print-sysroot)" \
  --edition 2024 -Zmiri-tree-borrows "$mirror" -- "$case_name"
```

This particular case should fail at the write in `keep_write`. For the
[second-tag experiment](../02-demonic-monitoring/release.md), compare
`read` with `write`.

```sh
rustup run nightly miri --sysroot "$(cargo +nightly miri setup --print-sysroot)" \
  --edition 2024 -Zmiri-tree-borrows docs/loans/examples/end_access.rs -- read
rustup run nightly miri --sysroot "$(cargo +nightly miri setup --print-sysroot)" \
  --edition 2024 -Zmiri-tree-borrows docs/loans/examples/end_access.rs -- write
```

The second command should report a forbidden write through a tag
disabled by protector release. The replay script compares the operation
and source location. It does not count an arbitrary nonzero exit as the
expected UB.

## Verus

Use a debug build of this fork with its pinned Rust and Z3. The baseline
used local Z3 4.16.0. See the [build instructions](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/BUILD.md).
From an activated environment the normal build is `vargo build`.

| Mode | Additional flags | Judgment being exercised |
|---|---|---|
| A | None | Ordinary verification with rustc-assisted lifetime checking on this fork |
| B | `--check-loans --no-lifetime` | Loan checking with rustc lifetime checking disabled |
| C | B plus `--loan-pointer-control` | Withhold the returned-tag guarantee and see which proofs depend on it |
| L | `--check-loans` | Loan checking and lifetimes together, required for verified loan effect export |

```sh
python3 docs/loans/check.py --verus
```

This also verifies the book's `callables.rs` and `watch_y.rs` in A
and `read_loop.rs` and `observe.rs` in B. It applies four small
negative changes in temporary copies. Two weaken the callable example
or violate an input requirement. Two try unsupported uses of `readable`.
The implementation checks include expected failures and missing
physical coverage.

For one case, inspect standard error and the `func-details` entries
in the JSON. Compare the physical status for every relevant function
with the expectation in [the case study](../05-deferred-obligations/case-study.md).

```sh
fixtures=rust_verify_test/tests/loans/fixtures
target-verus/debug/verus --check-loans --no-lifetime --num-threads 1 \
  --output-json "$fixtures/dropped_bounds/exec_lender_written.rs"
```

Use `python3 docs/loans/check.py --all` to include the book, Lean, Miri
and focused Verus checks. Run the suite below separately for the full
loan regression matrix.

## Regression suite

```sh
source ../tools/activate
unset LOANS_RECORD
vargo test -p rust_verify_test --test loans
vargo test -p rust_verify_test --test loans -- --ignored
```

At the baseline the first command invoking vargo passed 152 and ignored
12. The second failed at the 12 historical expectations. Keep recording
off to compare with the frozen expectations. The harness checks more
than exit status, including locations, coverage and selected SST
obligations. Read `rust_verify_test/tests/loans/README.md` for the
individual cases. A change to the observed verdict should trigger
review of the proof path before updating expectations.
