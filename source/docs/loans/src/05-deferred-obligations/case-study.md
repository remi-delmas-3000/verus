# From a provider to the last read

Return to the first page of the book. The last instruction is `*r`.
We can finally name the proof obligations that reach it.

## Read the actual program

This is the body of `dropped_bounds/exec_lender_written.rs` in the
loan checker suite. The file is fed to Verus for verification.

```rust,ignore
{{#include ../../../../rust_verify_test/tests/loans/fixtures/dropped_bounds/exec_lender_written.rs:7:19}}
```

Its neighbor `exec_lender_live.rs` omits the owner write. Both providers
promise the same value equation. Freeze the watch at byte zero of x,
with W the tag created by `&x`. Suppose, provisionally, that we have
a verified shared argument-return effect.

```text
                 X   local owner
                 │
                 W   shared borrow at &x
                 │
                 A   protected argument during the call
                 │
                 R   return place
                 │
                 D   result delivered into r
```

W starts Frozen. A, R and D descend from W. Their corresponding reads
are own reads for W. A's protection ends on return. At that point W
remains Frozen in this derivation. A write through X is foreign to W
and disables it. The read through D is own for W, so the permission
guard fails. In the live neighbor W remains Frozen and the same
guard succeeds.

## Which premises earned that derivation?

| Stage | Required evidence | Status at this revision |
|---|---|---|
| Provider | Justify the body under the implied bound. Prove the complete effect independently. | Value proof available. The translator reports `returned_reference_needs_lowering`. |
| Conversion | Recover the missing bound and compare both contract directions. | A mapped condition and target facts exist. A general typed callable contract remains proposed. |
| Transfer | Carry the exact restriction with the pointer that reaches the site. | The example uses a supported immutable local. Arbitrary storage and import remain open. |
| Invocation | Prove the instantiated requirement independently of future uses. | The present result does not establish the proposed bounded discharge theorem. |
| Outcome | Take the proved effect and result tag from the same behavior. | The residual path constructs a shared return effect from a dependency and type/layout facts. |
| Use | Check the delivered tag against the current monitor. | The reader is instrumented. The written variant fails at `*r`. |

Why does the missing proof matter? Given an argument index, reference
kind, pointee and layout, `pointer_call_effect` can select
`SharedReturnCopy`. These can justify
the shape of a proposed summary. They cannot establish all the
provider's transitions. A control such as the
[write-back provider](../04-function-pointer-contracts/effects.md)
shows why origin and value are insufficient in general. The live and
written pair exposes missing justification. It does not by itself
demonstrate a wrong runtime verdict on either neighbor.

## Compare three actual verdicts

**Replayed or pinned by the regression suite.** A uses rustc-assisted
checking in this fork. B enables DLM with rustc lifetime checking off.

| Fixture | A | B |
|---|---|---|
| `exec_lender_live` | Accepts | Accepts with the provider gap above |
| `exec_lender_written` | Rejects `x = 6` at line 17 | Rejects the read `*r` at line 18 |
| `expand_fnptr` | Rejects `f(&&(), x)` at line 14 | Reports a reference into freed local storage at line 30 |

The last B result is an earlier compiler analysis reporting the use site.
It does not reach the same physical proof as the middle row. In plain
rustc, [the library probe](coercion.md) can pass because it lacks the
fork's extra correspondence check. Mode A is a configuration of this
Verus fork.

## What a completed design would do

```text
provider verifies K for an arbitrary admitted state and watch
    ↓
coercion proves refinement, retaining a typed obligation if needed
    ↓
checked value flow carries the restricted contract C
    ↓
consumer proves C.requires at this invocation
    ↓
consumer accepts every joint outcome allowed by C.ensures
    ↓
caller continues with the same watch and checks each later use
```

The consumer can be compiled separately. There is no need to construct
the full borrow forest at the call, provided the event reduction and
provider proofs apply. To earn this claim for Verus we still have to
connect those proofs to every step above. Part VI describes the author
experience, compiler evidence and experiments that could establish it.
