# Explaining a failure

An author should be able to tell whether the checker found a bad access,
lost evidence, or ran out of resources. These outcomes require different
repairs. Start with the earliest operation whose obligation could not be
established, then trace back to the source of the requirement.

## An actual failure

On the [stale read](../05-deferred-obligations/case-study.md), the
current mode B output includes the following lines, with the directory
abbreviated.

```text
error: loan check: read must be permitted
  --> exec_lender_written.rs:18:5
   |
18 |     *r
   |     ^^
```

This points at the relevant access. It leaves the reader to reconstruct
how the reference got there. Moreover, the provider still lacks a proved
effect in this example. A checker that requires per-call evidence should
first report that earlier problem.

## Proposed output

**Proposed.** These messages and codes are design examples. For the
present provider gap, start with the affected call.

```text
error[LOAN002] cannot justify the effects of this call
  --> exec_lender_live.rs:17    f(&&(), &x)
  lifetime_translator has a result dependency
  its complete effect on the caller's monitor is missing
  help: prove and publish the provider effect before using this result
```

Once the provider and invocation obligations are actually established,
the written variant should explain the failed use.

```text
error[LOAN001] cannot prove that r is readable
  --> exec_lender_written.rs:18:5    *r
  16 | let r = f(&&(), &x);        r retains a loan of x
  17 | x = 6;                      this write disables the loan
  help: read before the write, or borrow again afterwards
```

The causal wording requires evidence. A model of an overapproximate
contract can suggest a path that no implementation takes. In that case
say that the contract *permits* the conflicting behavior and identify
the missing guarantee. A failed induction step calls for checking the
invariant and preservation. A resource limit calls for profiling.

## Put each obligation at its own site

| Failure | Primary location | Useful secondary evidence |
|---|---|---|
| Provider lacks a promised origin | Provider return or failed conversion | Required clause and possible origin |
| Lost lifetime condition | Conversion or transfer | Source binder and mapped residual |
| Unsatisfied residual | Actual invocation, even on discard | Lender, required extent and missing premise |
| Protector conflict | Forbidden access or release | Protected argument, conflicting access and enclosing call |
| Moved token | Dependent use | Borrow and move, including the old and new bindings |
| Missing instrumentation | First unsupported operation | Affected dependent body or caller |
| Solver limit | Query or enclosing operation | Budget, call count and a way to isolate the query |

## One evidence record for authors and agents

Expose the same result in structured form. Keep the existing
`physical_loans.status` on each function. Add site identity and
disposition so tools can distinguish a partially checked caller from a
fully checked one. Here is a proposed record for the first message.

```json
{
  "code": "LOAN002",
  "mode": "B",
  "operation": "indirect_call",
  "site": {"file": "exec_lender_live.rs", "line": 17},
  "target": "lifetime_translator",
  "obligation": "provider_transition",
  "disposition": "blocked",
  "evidence": {"origin": "retained", "effect": "missing"},
  "downstream": "not_reached"
}
```

Keep proof, explicit trust, missing evidence, unsupported constructs,
failed goals and unknowns distinct. Include related source spans and
the proof obligation identifier in a full record. An agent can then
propose one change, replay the same case and check coverage. A repair
that inserts an assumption, moves code outside verification or makes
the path unreachable has changed the question.
