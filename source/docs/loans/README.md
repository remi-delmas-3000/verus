# Loan checker design notes (experimental feature)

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

A first reading takes the user guide, then the requirements, then the function-pointer
section of the implementation design.

**Differences from the originals.** The copies were taken on 2026-12-20. Each copy adds a
provenance note under its title. Links into the Verus tree are relative to this folder.
References to programs that the loan tests carry point to their copies in
`source/rust_verify_test/tests/loans/fixtures/`. Other links into the measurement archive
became the link label followed by the archive path: paths under `evidence/` name that
archive, which is not part of this repository, so its numbers can be regenerated from this
tree only where a test reproduces them. Notes cited by name but not copied (for example
`RUSTC-HOLE-25860-DETECTED-BY-INSTRUMENTATION.md`) are not included. Six lines that named a
local directory, a planning document or an unpublished page were rewritten.
