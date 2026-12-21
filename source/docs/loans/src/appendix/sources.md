# Sources and design history

This book describes the experimental `loan-checker-fnptr-wip` fork at
[`626abfcc4`](https://github.com/remi-delmas-3000/verus/tree/626abfcc46dfe15f49102e432afb44b6a86cd7f6).
Its working documentation and Lean additions are local to the design
spike. The links below identify background material and the underlying
implementation. The [reproduction guide](reproduce.md) identifies the
tested snapshots.

## Rust and Tree Borrows

* The [Rust Reference on undefined behavior](https://doc.rust-lang.org/reference/behavior-considered-undefined.html)
  and the [standard library on provenance](https://doc.rust-lang.org/std/ptr/index.html#provenance)
  describe the language-level concerns. The precise aliasing model
  remains a matter of design.
* The [compiler guide on two-phase borrows](https://rustc-dev-guide.rust-lang.org/borrow-check/two-phase-borrows.html)
  explains reservation and activation in rustc.
* Neven Villani, Johannes Hostert, Derek Dreyer and Ralf Jung,
  [Tree Borrows](https://plf.inf.ethz.ch/research/pldi25-tree-borrows.html),
  PLDI 2025. See also the author's [protector tutorial](https://perso.crans.org/vanille/treebor/protectors.html).
  The tutorial is useful for motivation. For the end access after a
  write, consult the interpreter code and versioned examples.
* Miri's [borrow tracker](https://github.com/rust-lang/miri/tree/master/src/borrow_tracker/tree_borrows)
  is a moving implementation. Consult the version used in the replay
  when interpreting an error location or state name.
* [Implied lifetime bounds](https://doc.rust-lang.org/reference/trait-bounds.html#implied-bounds),
  [variance and higher-ranked subtyping](https://doc.rust-lang.org/reference/subtyping.html),
  and [issue #25860](https://github.com/rust-lang/rust/issues/25860)
  provide the basis for part V.

## The design record

The following paths are relative to `source/docs/loans/` in the working
tree. The original notes remain available for readers following an
earlier design decision or a retraction.

| File | Use it for |
|---|---|
| `WALKTHROUGH.md` | Earlier tutorial beginning with the compiler issue |
| `POINTWISE-FRAMING.md` | Generalization to other properties and examples |
| `MODULAR-LOANS.md` | Detailed comparison of shared output sets and real exits |
| `CONTRACTS-AND-DIAGNOSTICS.md` | Proposed syntax, detailed messages, acceptance tests for authoring tools |
| `FPC-DLM-AUDIT.md` | Implementation paths, direct probes and the provider effect gap |
| `NIGHTSHIFT.md` | Work order, historical regressions and a register of requirements |

The [coercion note](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/docs/loans/FNPTR-COERCION-25860.md)
describes an earlier branch and the reported 7 versus 99 execution.
The [implementation history](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/docs/loans/IMPLEMENTATION-DESIGN.md)
contains successive experiments and corrections. The
[requirements](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/docs/loans/FPC-DLM-REQUIREMENTS.md)
specify the evidence needed for a native implementation claim. The
current book reports an engineering baseline and model proofs. It
does not claim independent acceptance under that process.

Some historical notes cite an external measurement archive including
`ProtReduction.lean`. That archive is absent from this checkout.
[The proof in this book](protectors.md) is a separate development over
the stated event vocabulary. Its hypotheses and limitations are in
[chapter 16](../03-mathematical-foundations/reduction.md#scope-of-the-result).

## Implementation sources

Use the [compiler map](../06-verus/compiler.md) to find these files in a
local checkout. The links below point to the revision used in the experiments.

| Source | Question to ask |
|---|---|
| [Extracting signatures](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/rust_verify/src/loan_signature.rs) | Which lifetime evidence survives conversion? |
| [Selecting bodies](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/vir/src/loan_check.rs) | Which bodies and effects does the driver select? |
| [Following function pointers](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/vir/src/loan_check/fn_pointer.rs) | Where do the possible targets and residuals come from? |
| [Instrumenting accesses](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/vir/src/loan_check/physical.rs) | Which checks occur before an access or a call? |
| [Retaining tracked loans](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/vir/src/loan_check/retained.rs) | Which place has to remain live after the call? |
| [Updating the monitor](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/vstd/loans.rs) | How do individual permissions and histories change? |

The [test guide](https://github.com/remi-delmas-3000/verus/blob/626abfcc46dfe15f49102e432afb44b6a86cd7f6/source/rust_verify_test/tests/loans/README.md)
describes the source fixtures, Miri mirrors and historical gaps.
