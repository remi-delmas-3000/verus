# FPC and DLM implementation audit

**Snapshot** · `loan-checker-fnptr-wip` at `626abfcc46dfe15f49102e432afb44b6a86cd7f6`.
This review follows the path from source to verification conditions and selected
regressions. It is a development baseline. No implementation or test expectation
was changed. The [walkthrough](WALKTHROUGH.md) explains the semantics, the
[requirements](FPC-DLM-REQUIREMENTS.md) define the acceptance criteria, and the
[nightshift goal](NIGHTSHIFT.md) gives the work order.

## First finding to address

A checked provider must cover every possible effect on the caller's fixed watch.
For ordinary traced pointers the compiler asks for provider effects. For a
residual-bearing pointer it can instead construct a return effect from a
dependency index and matching types. The latter proves too little to justify
the transfer, even when the returned reference's origin is correct.

Here is the shortest code path to inspect.

1. [Frontend conversion](../../rust_verify/src/rust_to_vir_expr.rs#L1965-L2115)
   records a `ToDyn` conversion. With dropped bounds it tries to preserve
   the written pointer type, maps conditions and records the target. Ordinary
   supported items get an empty dropped list in loan mode. A trait method
   or generic item can be refused at an interface conversion.
2. [Checker A](../../rust_verify/src/rust_to_vir_expr.rs#L2117-L2162)
   follows immutable bindings and exposes the original item for borrow
   checking. [Use checking](../../vir/src/loan_check/fn_pointer.rs#L407-L456)
   requires a direct-call record for identified pending calls and restricts
   escapes. This checks a correspondence for those calls. It does not
   prove an independent physical effect.
3. [Checker B](../../vir/src/loan_check/fn_pointer.rs#L483-L670)
   looks for a retained dependency through the provider contract, separates
   tracked cases and collects physical obligations. This origin check
   must stay separate from instantiation of the residual.
4. [Physical lowering](../../vir/src/loan_check/fn_pointer.rs#L796-L849)
   calls `pointer_call_effect(dep.parameter, &call.typ, param)`.
   [The constructor](../../vir/src/loan_check/physical.rs#L368-L387)
   checks reference kind, pointee equality, layout and width, then chooses
   `SharedReturnCopy` or `MutableReturnArgument`. It receives no provider
   transition or proof of equivalence. Those effects include retags and
   release. Calling either one an identity on the monitor would be misleading.
5. [Registration](../../vir/src/loan_check.rs#L969-L986) inserts the synthetic
   effect into `model.effects`. [The later check](../../vir/src/loan_check.rs#L1049-L1084)
   blocks an uninstrumented enclosing body with pending physical obligations.
   It looks at the first pending site and a body status. This is useful
   defense but does not supply a per-site proof of the selected relation.

**Witness of the proof gap.** In [exec_lender_live](../../rust_verify_test/tests/loans/dropped_bounds.rs#L161-L228),
the provider lacks a lowered physical return effect and the reader nevertheless
uses a shared return summary. Its written neighbor rejects a stale read, as it
should. Neither observation establishes the missing implication. This is a
missing justification, not a demonstrated wrong runtime verdict for that pair.
The `local_pointer_call` witness was retracted because its body selects no local
owner. Keep the live/written pair and add the independent write-back variation
from [section 9](WALKTHROUGH.md#same-returned-reference-different-effect-on-the-watch).

## Other paths and where they stop

| Path | What the source does | Consequence |
|---|---|---|
| Ordinary direct and pointer calls | [Plain sources](../../vir/src/loan_check/fn_pointer.rs#L182-L214) collect item IDs, immutable copies and both branches of a join. [Effect lookup](../../vir/src/loan_check/physical.rs#L350-L363) asks for each target. | A useful model for provider evidence. The union drops the selector. A missing effect can leave coverage incomplete. |
| Evaluation order | [Callee walk](../../vir/src/loan_check/fn_pointer.rs#L316-L348) avoids treating inline expressions as traced local calls. | The branch avoids an earlier unsound reordering but can miss a stale read in a callee expression. Preserve evaluation of the callee before arguments. |
| Opaque callback | [Lowering](../../vir/src/loan_check/fn_pointer.rs#L850-L875) registers a width for a recognized handle. [Interface refinement](../../vir/src/loan_check/physical.rs#L267-L348) treats one frozen shared input and two provider shapes, assuming `static_world` for a named static. | The restricted [joint outcome](../../vstd/loans.rs#L522-L568) is real. The type alone cannot justify its completeness. Internal loan names remain visible to the caller's encoding. |
| Callable predicates | [vstd](../../vstd/pervasive.rs#L87-L141) exposes the ordinary contract through a blanket `FnOnce` implementation and `exec_nonstatic_call`. Monitor lookup uses private tables. [FnMut lowering](../../vir/src/ast_to_sst.rs#L1531-L1544) assumes supported captures are unchanged. | A successful ordinary `Fn`, `FnOnce` or restricted `FnMut` proof does not establish unified loan semantics. Mutating captures needs a two-state contract before lifting the restriction. |
| Cross-crate residual | [mapped_conditions](../../rust_verify/src/loan_signature.rs#L285-L302) requires `target.as_local()`. | An early refusal protects the boundary but leaves the intended use-site proof unimplemented. |
| Frame export | [Full verification gates](../../rust_verify/src/verifier.rs#L2921-L2928) require lifetimes for export. [Exporter](../../rust_verify/src/verifier.rs#L2699-L2729) reads [scalar_effect](../../vir/src/loan_check.rs#L105-L189) or checked preservation. | `SharedFrameBodyInstrumented` for `apply` gives no such exported effect. [The separate client](../../rust_verify_test/tests/loans/cross_crate.rs#L10-L68) remains uncovered even when conversion assertions pass. |
| Tracked resources | [Retained dependencies](../../vir/src/loan_check/retained.rs) and [returned dependencies](../../vir/src/loan_check/returned_dependency.rs) coexist with the physical layer. [PCell](../../vstd/cell/pcell.rs#L150-L184) declares trusted loan dependencies. | A tracked failure can be genuine with no physical body proof. Conversely a valid physical tag cannot authorize a stale token. |
| Resource cost | The pass [scales the default budget](../../vir/src/loan_check.rs#L1073-L1084) by three times the count of interface calls when applicable. | Two calls can still exceed the limit. Keep the default and high-budget control separate. |

## Trust boundary

The author of an `external_body` is accountable for its safe Rust signature,
written clauses and declared trusted effects. Our responsibility covers
everything in checked code, including satisfying preconditions and preserving
promises when passing or returning a pointer. Missing metadata from an
unverified crate does not automatically grant a strong effect.

The historical x03 target returns a dangling reference. That violates the
assumed signature. An ignored expectation of rejection under the former
closed-world policy stays in the baseline, but x03 alone is not evidence
against the checker under the clarified boundary. Do not special-case its
name or reject every external body. Test a **contract-abiding** external
provider instead. A getter promising only universal callability must not
allow checked code to conclude that the returned reference descends from a
distinct argument. Test an explicit trusted stronger guarantee separately.
The [checked getter](../../rust_verify_test/tests/loans/fixtures/rules/x04_checked_getter.rs)
still owes a real conversion proof in its body.

## Direct probes on this checkout

Ran the debug verifier with Rust 1.100.1 and local Z3 4.16.0 on macOS arm64.
From `source/`, substitute each path below for `$case` without the suffix.

```sh
target-verus/debug/verus --check-loans --no-lifetime --num-threads 1 --output-json \
    "rust_verify_test/tests/loans/fixtures/$case.rs"
```

| Case | Exit | Relevant observation |
|---|---:|---|
| `dropped_bounds/exec_lender_live` | 0 | Reader instrumented, translator `returned_reference_needs_lowering`. |
| `dropped_bounds/exec_lender_written` | 1 | Same coverage, permission check fails at `*r` 18:5. |
| `acceptance/row2_pointer` | 0 | `first` shared scalar return, `read` local frame instrumented. |
| `acceptance/apply_opaque_v2` | 0 | Both providers have effects. `apply` instrumented, `uses` missing call contract. |
| `rules/v18a_inline_cast_if_stale` | 0 | `read_cast_if` missing call contract. No physical proof of the stale selector read. |
| `rules/p2_discard_alone` | 0 | `apply_discard` unsupported body, `uses` missing call contract. |
| `rules/x04_checked_getter` | 0 | `apply` instrumented, `get` return needs lowering, `uses` missing call contract. |
| `dropped_bounds/honest_expand_exec` | 1 | Refusal at `expand(&x)` 22:13 for missing physical contract. No wrong-use detection credit. |
| `dropped_bounds/moved_lender_direct` | 1 | Stale tracked borrow at `a.borrow_mut()` 13:24. No local physical owner selected. |
| `dropped_bounds/local_pointer_call` | 0 | `local` selects no physical owner. Acceptance alone cannot establish monitor use. |

These are regression probes, not an independently reviewed acceptance run.
The 12 ignored outcomes and additional unsupported paths have distinct work
items in [the goal](NIGHTSHIFT.md). The 23-function composed comparison in
the [harness guide](../../rust_verify_test/tests/loans/README.md#composed-scenarios)
is historical Miri evidence on mirrors, a different denominator. No new
Miri run, full main-branch comparison or replay of the missing evidence
archive is implied.

### Regression replay

On this checkout, `vargo test -p rust_verify_test --test loans` passed 152
active cases with 12 ignored (98.72 s test time). Adding `-- --ignored`
failed exactly those 12 expectations (35.56 s). The two runs used the
comparison harness with recording off. These counts measure agreement
with the recorded baseline. See [the surface experiments](CONTRACTS-AND-DIAGNOSTICS.md#what-works-in-this-checkout)
for additional positive and negative probes. Ordinary timing differences
between runs are not evidence of an optimization.
