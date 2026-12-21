# Summary

[The last read](introduction.md)

[Design decisions](decisions.md)

# I. Tree Borrows

- [Memory, pointers and provenance](01-tree-borrows/provenance.md)
- [Retags and the borrow tree](01-tree-borrows/tags.md)
- [Two-phase borrowing](01-tree-borrows/two-phase.md)
- [Protectors and function calls](01-tree-borrows/protectors.md)
- [Move a write across a return](01-tree-borrows/traces.md)

# II. Demonic monitoring

- [The cost of a borrow forest](02-demonic-monitoring/forest.md)
- [Framing with one arbitrary observation](02-demonic-monitoring/framing.md)
- [Following one loan](02-demonic-monitoring/loan.md)
- [Why watch a second tag?](02-demonic-monitoring/release.md)
- [From Rust to a proof obligation](02-demonic-monitoring/instrumentation.md)

# III. The Lean argument

- [What counts as an execution?](03-mathematical-foundations/machine.md)
- [Exact projection and first failure](03-mathematical-foundations/projection.md)
- [When individual watches miss events](03-mathematical-foundations/simulation.md)
- [Replacing a callee by a summary](03-mathematical-foundations/calls.md)
- [When a watch can look elsewhere](03-mathematical-foundations/agreement.md)
- [A checked reduction for protector release](03-mathematical-foundations/reduction.md)

# IV. Function-pointer contracts

- [Values, prophecies and ownership](04-function-pointer-contracts/resources.md)
- [What can a callable say about itself?](04-function-pointer-contracts/reflection.md)
- [One contract for the whole outcome](04-function-pointer-contracts/effects.md)
- [Coercion as a proof of refinement](04-function-pointer-contracts/refinement.md)
- [Higher-order calls across boundaries](04-function-pointer-contracts/boundaries.md)

# V. Deferred obligations

- [An obligation hidden in a type](05-deferred-obligations/implied.md)
- [How rustc #25860 loses the bound](05-deferred-obligations/coercion.md)
- [Carrying a deferred obligation](05-deferred-obligations/residuals.md)
- [A short use and a long promise](05-deferred-obligations/discharge.md)
- [From a provider to the last read](05-deferred-obligations/case-study.md)

# VI. The Verus design

- [Writing contracts and invariants](06-verus/surface.md)
- [Following a call through the compiler](06-verus/compiler.md)
- [Explaining a failure](06-verus/diagnostics.md)
- [What the experiments establish](06-verus/evaluation.md)
- [Outstanding proof obligations](06-verus/research.md)

---

[Glossary](glossary.md)
[Reproduce the experiments](appendix/reproduce.md)
[Lean source · pointwise framing](appendix/pointwise.md)
[Lean source · modular calls](appendix/modular.md)
[Lean source · protector reduction](appendix/protectors.md)
[Sources and design history](appendix/sources.md)
