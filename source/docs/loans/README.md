# Loan checker design notes (experimental feature)

Start with the [design decisions](src/decisions.md) for the implementation requirements and their regression cases.

**Implementation priority.** [Stage 2 of the roadmap](ROADMAP.md) focuses on modular verification of direct calls in Verus. The function-pointer design below belongs to Stage 3.

## Verifying Rust Aliasing and Higher-Order Functions through Demonic Loan Monitoring

**Ten-page overview.** [Demonic loan monitoring and function-pointer contracts in Verus](latex/dlm-fpc-brief.tex) follows one rustc #25860 program from the lost lifetime to the failed read. Run `python3 docs/loans/pdf.py --brief` from `verus/source/` to typeset it as `docs/loans/print/dlm-fpc-brief.pdf`. The short edition only needs Python and XeLaTeX.

For the full book, start with [The last read](src/introduction.md) or browse the
[31 chapters and appendices](src/SUMMARY.md). The book starts with Tree
Borrows, derives a monitor for one arbitrary byte and loan, and proves a
reduction in Lean for a restricted event machine. The second half develops
function-pointer contracts, the lifetime requirement lost in rustc #25860,
and how to distinguish proved obligations from missing coverage in the fork.

From `verus/source/`, build the edition you want.

```sh
mdbook build docs/loans
python3 docs/loans/pdf.py
```

Open `docs/loans/book/index.html` for the two interactive traces.
The print build writes `demonic-loan-monitoring.pdf` and a standalone
`demonic-loan-monitoring.tex` under `docs/loans/print/`. The LaTeX
edition includes static traces and the complete Lean sources. It uses
Pandoc 3 and XeLaTeX. Build either edition from the checkout to expand
the example and proof excerpts.

The [reproduction guide](src/appendix/reproduce.md) gives tool versions,
commands and expected results. `python3 docs/loans/check.py --all` runs
the book checks, Lean axiom audit, Miri schedules and focused Verus probes.
The full regression suite runs separately.

For the earlier account starting with the compiler issue, read the
[step-by-step walkthrough](WALKTHROUGH.md).

## Current development guides

| Question | Read |
| --- | --- |
| Which contracts can I write today, and how should failures be explained? | [Current syntax, proposed refinements and diagnostic examples](CONTRACTS-AND-DIAGNOSTICS.md) |
| What does the code actually prove? | [FPC and DLM implementation audit](FPC-DLM-AUDIT.md) |
| Where did the last regression review leave off? | [Stage 2 handover](HANDOVER.md) and [36 expected versus actual results](REGRESSION-STATUS.md) |
| What should we implement next? | [Stage 2 direct-call milestones](ROADMAP.md) |
| What is deferred to Stage 3? | [Higher-order work register](NIGHTSHIFT.md) |
| When does monitoring a single observation suffice? | [Pointwise framing](POINTWISE-FRAMING.md) and [Lean proofs](lean/Pointwise.lean) |
| Does one watch give the same verdict across a function call? | [Modular loan monitoring](MODULAR-LOANS.md) and [Lean proofs and counterexamples](lean/ModularLoans.lean) |
| What if a watch misses a protector release? | [The two-byte experiment](src/02-demonic-monitoring/release.md), [the reduction](src/03-mathematical-foundations/reduction.md) and [its Lean proof](lean/Protectors.lean) |

The author of an external body is responsible for its complete interface.
Checked code must justify every stronger assumption. See the
[trust clarification](WALKTHROUGH.md#where-responsibility-changes-at-an-external-body)
when reading earlier conclusions about x03.

## Historical design notes

This folder holds the design notes of an experimental extension of Verus that is not part of
upstream Verus: a loan checker, enabled by `--check-loans`, that checks Tree Borrows
obligations in place of rustc's lifetime checking, and its extension to function pointers.
The notes are dated development records. Measurements, decisions and retractions are kept
as they were written, so a note can describe behavior that a later section retracts. The
current behavior of the code is what the tests in
[`source/rust_verify_test/tests/loans/`](../../rust_verify_test/tests/loans/README.md) assert.

| Note | Content |
| --- | --- |
| [VERUS-LOANS-USER-GUIDE.md](VERUS-LOANS-USER-GUIDE.md) | How to run the checker, write loan clauses, and read its diagnostics and coverage statuses. |
| [FPC-DLM-REQUIREMENTS.md](FPC-DLM-REQUIREMENTS.md) | The 25 requirements for function-pointer contracts (FPC) and demonic loan monitoring (DLM), and the acceptance procedure. |
| [IMPLEMENTATION-DESIGN.md](IMPLEMENTATION-DESIGN.md) | The implementation design and its history. The section "Function pointers in the native checker (shift of 2026-12-19)" records the function-pointer rules, the open requirements and the first missing compiler rule that the tests refer to. |
| [INSTRUMENTATION-DESIGN.md](INSTRUMENTATION-DESIGN.md) | The instrumentation: which bytes an operation may access, and whether its loan permits that access, for Verus and for MIR. |
| [FNPTR-COERCION-25860.md](FNPTR-COERCION-25860.md) | How a function-pointer coercion drops an implied lifetime bound (rust#25860) in verified Verus code. |
| [RUSTC-LIFETIME-HOLE.md](RUSTC-LIFETIME-HOLE.md) | What rust#25860 lets a safe program do, whether Kani or Verus notice, and how Verus could. |
| [TREE-BORROWS-RULES-AND-DOMAIN.md](TREE-BORROWS-RULES-AND-DOMAIN.md) | The Tree Borrows rules, which of them are covered, and the abstract domain. |
| [TREE-BORROWS-IN-VERUS.md](TREE-BORROWS-IN-VERUS.md) | Whether Verus can check the Tree Borrows rules by watching one loan. |
| [TREE-BORROWS-STATIC-ANALYSIS.md](TREE-BORROWS-STATIC-ANALYSIS.md) | A design draft of a typestate analysis for Tree Borrows. |
| [ALIASING-RECHECK-DESIGN.md](ALIASING-RECHECK-DESIGN.md) | Re-checking aliasing by instrumentation, why watching one loan is sound, and loop invariants. |
| [LOAN-TRACKING-IN-VERUS.md](LOAN-TRACKING-IN-VERUS.md) | The first note: tracking loans by extending the encoding of references and pointers. |

After the walkthrough, read the user guide, then the requirements, then the function-pointer
section of the implementation design.

**Differences from the originals.** The notes in the table were copied on 2026-12-20. Each copy adds a
provenance note under its title. Links into the Verus tree are relative to this folder.
References to programs that the loan tests carry point to their copies in
`source/rust_verify_test/tests/loans/fixtures/`. Other links into the measurement archive
became the link label followed by the archive path: paths under `evidence/` name that
archive, which is not part of this repository, so its numbers can be regenerated from this
tree only where a test reproduces them. Notes cited by name but not copied (for example
`RUSTC-HOLE-25860-DETECTED-BY-INSTRUMENTATION.md`) are not included. Six lines that named a
local directory, a planning document or an unpublished page were rewritten.
