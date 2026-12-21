# Loan monitoring for CAV 2027

**Working target — 15 January 2027.** Count 25 days from 21 December.
Keep five days for final review and submission. The
[conference instructions](https://conferences.i-cav.org/2027/submission-instructions/)
give 20 January at 23:59 AoE for the paper, with no earlier abstract deadline.

## Research question

Can we verify the safety of a call that hides the origin of its result
by universally monitoring one loan at one byte? In particular, can a
higher-order client establish a dependent read even when the lifetime
information in a Rust function pointer has lost a premise of the provider?

Use the executable lifetime translator from rust#25860 as the running
example. Show the same source fragments in each layer. Make a skeptic's
strongest objection explicit. A checker that chooses a byte after a call,
or assumes the call's outcome for a different byte, can forget the violation.
Give the counterexample before introducing the simulation theorem.

### Claims and ways to falsify them

| Claim under investigation | Evidence to include | Counterexample or control |
| --- | --- | --- |
| One arbitrary observation suffices for a pointwise safety property | Quantify over computations, watches and reachable prefixes. Prove that a real failing execution has a witness. Identify what needs a second tag. | Reselect the observation on return, or choose a fresh watch at each loop head. |
| Modular calls preserve this reduction | Use the same incoming observation, event semantics, admission check and joint relation on results, resources and monitor states. Explain why physical safety is a prefix property. | Mix a result from one branch with the state of another. Omit an off-origin write or an end access. |
| The implementation detects a specific dropped-bound bug | Compare direct Rust checking, the independent pass, and their combination. Measure provider, client and final access separately. | Remove the provider proof, remove the tag at delivery, overwrite the lender, or require a genuine long lifetime. |
| Client verification scales across abstraction boundaries | Verify a fixed consumer with no provider body and export that consumer to a third crate. Measure independent and repeated invocations. | Vary the provider, its internal retag count and the target selected at runtime. Keep the consumer fixed. |
| Tracking a permission can be necessary for a valid use | Present a zero-byte example whose erased behavior cannot decide whether the permission is still owned. | Release the guard or transfer the permission before the identical operation. |

The formal statement must name its computation model, treatment of
termination, event vocabulary, consistency conditions and contract
obligations. State both directions only where both have proofs. An
overapproximate summary can introduce spurious failures. The inclusion
needed for safety transports a real bad prefix to a failed obligation.
An equivalence for exact projections needs a separate argument.

Keep separate the reduction theorem in Lean, verification of transition
lemmas in Verus, the correspondence of Rust events with the transformed
program, and empirical agreement with Miri. Restrict the end-to-end claim
to checked constructions and declared external guarantees. No claim of
completeness for all safe Rust follows from path-sensitive discharge.

## 25-day work plan

| Dates | Decision and output |
| --- | --- |
| 21–25 Dec | Archive baselines and controls. Stabilize the provider, residual, wrapper and client proof chain. Start the paper with successful and failing traces. |
| 26–30 Dec | Freeze the formal statement. Check every assumption against a compiler pass and at least one counterexample. Give unsupported constructs explicit dispositions. Keep the implementation register open independently. |
| 31 Dec–4 Jan | Freeze the evaluation protocol. Run repeated paired measurements on a fixed machine. Check every changed expected verdict, all imported contracts, erasure and all negative controls. |
| 5–9 Jan | Complete a self-contained draft, including related work and threats to validity. Assemble a reproducible, anonymized artifact. Verify links, citations, DOIs and costs from the raw results. |
| 10–12 Jan | Seek independent review of semantic assumptions, implementation and claims. Rebuild from the packet in a clean environment. Record all discrepancies. |
| 13–15 Jan | Resolve review findings. Freeze the evidence and manuscript together. Reserve the remaining calendar buffer for submission issues. |

## Draft allocation

A regular research paper is the working assumption. The
[submission rules](https://conferences.i-cav.org/2027/submission-instructions/)
permit 18 pages of main text and require an anonymous submission for this
category. Suggested allocation in LNCS format follows.

| Pages | Material |
| --- | --- |
| 1–2 | Question, example, contributions and precise scope |
| 3–5 | Retags, reservations, protector end, and the two watches at one byte |
| 6–8 | Pointwise reduction, calls, proof obligations and a counterexample to reselection |
| 9–11 | Callable contracts, conversion, residuals, nonescape, and joint outcomes |
| 12–13 | Verification pipeline, permissions and trusted boundary |
| 14–16 | Corpus methodology, counterfactuals, cost, coverage, limitations |
| 17–18 | Related work, threats and conclusion |

Keep essential arguments in the main text. The tutorial, benchmark tables,
full definitions and machine-checked proofs can support appendices.
Do not send the development logs as an anonymous artifact. They contain
local paths, account names and compiler metadata. Rebuild the public
evidence from a clean tree, and check the PDF metadata.

### Submission checklist

Use the [current instructions](https://conferences.i-cav.org/2027/submission-instructions/)
for formatting, disclosure and author obligations. Include data availability
and the AI declaration before references. Keep the artifact location and
human review statement pending until confirmed. Log AI use accurately.
This development used OpenAI Codex for implementation, debugging, test
design, proof and documentation work. Record the precise versions used
across sessions and the human checks actually performed. Check conflicts
and reserve-reviewer registration directly with the authors.
