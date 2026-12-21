# Loan checker regression status · 2026-12-21

> This is the historical baseline. See the [Stage 2 results](STAGE-2.md) for the follow-up run and the seven reconciled mismatches.

Here are all 36 mismatches, grouped by test family. **Expected** means what the regression test currently asserts, which may differ from what we ultimately want the verifier to do.

- 🟢 Appears to be an improvement.
- 🔵 Same verdict, different diagnostic, coverage or generated proof obligations.
- 🟠 Requires investigation.
- 🔴 Potentially dangerous acceptance.

## 1. Acceptance tests — 3 mismatches

| Test | Expected | Actual |
|---|---|---|
| `apply_opaque` | Reject because callback preconditions are unproved. Caller lacks a loan contract. | 🔵 Still rejects for unproved preconditions. Caller is now instrumented. |
| `apply_opaque_v2` | Accept normal verification, reject the negative control, caller lacks loan coverage. | 🟢 Same verdicts, but caller is instrumented and generated monitor obligations differ. |
| `promoted_constant` | Accept without modeling the returned promoted constant. | 🟢 Accepts with the constant modeled as a static return and the caller instrumented. |

## 2. Composed scenarios — 5 mismatches

| Test | Expected | Actual |
|---|---|---|
| `branch_correlated` | Reject one invalid branch pattern. The expression-form equivalent remains unsupported. | 🟢 Rejects both invalid patterns at the stale reads. |
| `field_parent` | Reject overwriting a borrowed field. Whole-record overwrite remains unsupported. | 🟢 Rejects both invalidations at the subsequent write through `*ra`. |
| `loop_reserved` | Reject a safe write after repeated reads, as well as the genuinely conflicting operations. | 🟢 Accepts the formerly rejected safe write. Still rejects the conflicting operations. |
| `pointer_loop` | Reject the safe loop because of permission and invariant failures. | 🟢 Safe loop verifies. The invalid variant still fails at the stale read. Negative-control diagnostics also changed. |
| `protector_end` | Accept the entire fixture because mutable-reference return contracts are missing. | 🟢 Instruments both providers and callers. Rejects `keep_write(&mut x, &x)` because the protected argument requirements cannot be established. |

These are particularly relevant to **Stage 2**. They suggest significant progress in the monitor and direct-call machinery.

## 3. Cross-crate verification — 2 mismatches

| Test | Expected | Actual |
|---|---|---|
| `chain` | Accept the client without a physical call contract. Negative control fails partly on protector release. | 🟢 Client verifies with instrumentation. Negative control fails partly on the callee's monitor postcondition instead. |
| `residual_callers` | Accept the sound client without loan coverage. Reject the stale client at pointer coercion because it drops a lifetime bound. | 🟠 Sound client is instrumented. Stale client is rejected later, at invocation by rustc and at the final stale read by the loan checker. |

The second case deserves careful review. Moving a rejection from coercion to use is consistent with our intended architecture **provided the residual obligation is legitimately transported and discharged**.

## 4. Dropped lifetime bounds — 17 mismatches

This is the largest family. Much of the discrepancy comes from the implementation gaining support for reference-returning functions.

| Test | Expected | Actual |
|---|---|---|
| `coercion_in_closure` | Reject because the pointer result derives from an argument through a dropped lifetime bound. | 🔵 Rejects at the same call because a locally shortened result could escape. |
| `ensures_false` | Reject false postconditions. Reference-returning functions remain unsupported. | 🟢 Still rejects the false postconditions. Five previously unsupported functions are instrumented. |
| `exec_lender_live` | Accept reading from a live lender, with incomplete provider instrumentation. | 🟢 Accepts with provider instrumentation and additional generated obligations. |
| `exec_lender_written` | Reject reading through a reference after its lender was overwritten. | 🟢 Still rejects at `*r`, with improved provider instrumentation. |
| `expand_mut_alias` | Reject the indirect call because its result depends on a dropped bound. | 🟠 Rejects later, when returning `r`, because the shortened reference could escape. |
| `first_second_pair` | Accept the two-provider example without a contract for the joined call or a modeled static return. | 🟢 Accepts with both the static provider and caller instrumented. |
| `honest_expand_exec` | Reject `expand(&x)` despite the lender remaining alive throughout use. | 🟢 Accepts all three functions with physical instrumentation. |
| `honest_reader` | Accept the valid reader, leaving reference-returning providers unsupported. | 🟢 Accepts with those providers instrumented. |
| `honest_reader_stale` | Reject because the tracked borrow retained by `state` is no longer live. | 🟢 Same rejection, with additional provider instrumentation. |
| `local_pointer_call` | Accept the local pointer invocation with incomplete provider coverage. | 🟢 Accepts with the provider instrumented. |
| `pointer_passed` | Reject passing a pointer carrying a pending lifetime condition, displaying `'long`. | 🔵 Same rejection and location, but the diagnostic displays `'early0`. |
| `pointer_returned` | Reject returning a pointer carrying a pending lifetime condition, displaying `'long`. | 🔵 Same rejection and location, but the diagnostic displays `'early0`. |
| `reader_uses_before_release` | Accept the reader that uses its reference before releasing permission. | 🟢 Accepts with additional provider instrumentation. |
| `reader_uses_before_release_false` | Reject the deliberately false postcondition. | 🟢 Same rejection, with additional provider instrumentation. |
| `stale_reader_copied_pointer` | Reject the invalid tracked permission access at line 94. | 🟠 Rejects much earlier, at the forwarded pointer invocation on line 20. The original tracked-resource check is no longer reached. |
| `stale_reader_fnptr` | Reject the invalid tracked permission access. | 🟢 Same rejection, with additional provider instrumentation. |
| `write_before_read` | Reject `expand(&x)` at line 23 because of the dropped lifetime bound. | 🟢 Allows the call and rejects the actual stale read at line 25, after the intervening write. |

`write_before_read` is particularly encouraging. It demonstrates the behavior we want from DLM for this example. The stale access itself becomes the failed verification obligation.

## 5. Gallery — 2 mismatches

| Test | Expected | Actual |
|---|---|---|
| `mutants_gen_use_m_bump_stale` | Rustc rejects assignment through a borrowed location. The loan checker reports a missing call contract. | 🟢 Rustc still rejects it. The loan checker now reports instrumentation of the caller. |
| `shapes_gen_use_counter` | Fail because the solver exceeds its resource limit. | 🟢 All three functions verify successfully within the resource limit. |

The second is a performance improvement, assuming coverage remains adequate.

## 6. Known gaps — 1 mismatch

| Test | Expected | Actual |
|---|---|---|
| `gap_composed_protector_end` | Verify the safe write after return and reject the conflicting write during the call, with physical contracts available for both. | 🔴 Both selected callers verify successfully while reporting `missing_call_contract`. |

**This is the most concerning mismatch.**

Compare it with `composed::protector_end` above. Both tests exercise the same source fixture.

| Verification scope | Safe caller | Invalid caller |
|---|---|---|
| Entire fixture | Accepted | Correctly rejected |
| Individual function selection | Accepted without coverage | Accepted without coverage |

This is directly relevant to Stage 2. Modular verification must have a clear account of where the required provider evidence comes from.

## 7. Function-pointer rules — 6 mismatches

| Test | Expected | Actual |
|---|---|---|
| `p1b_twice_rlimit` | Accept repeated callback invocation with increased solver resources, leaving the caller without a contract. | 🟢 Accepts with the caller instrumented. |
| `v18a_inline_cast_if_stale` | Accept an invalid program because the inline conditional cast is unsupported. | 🟢 Rejects the stale read through `*ry` at line 20. |
| `v18d_inline_single_stale` | Accept an invalid program because the inline single-target invocation is unsupported. | 🟢 Rejects the stale read through `*ry` at line 20. |
| `v18f_inline_write_cond` | Accept an invalid program where evaluating the callee condition writes through the lender. | 🟢 Rejects the subsequent stale read through `*ry` at line 20. |
| `w04p_escape_positive` | Accept all 13 functions using the previous callback proof operations. | 🔵 All 13 still verify. Generated obligations now use frame postconditions and callback refinement operations. |
| `x04_checked_getter` | Accept the checked getter with a callback conversion obligation. | 🔵 All four functions still verify. An additional monitor-preservation obligation is generated. |

---

## Overall assessment

The most useful distinction is between changed **verification verdicts** and changed **expectations about how verification is performed**.

| Category | Count |
|---|---:|
| Changed verification exit status | 8 |
| Changed diagnostics without changing exit status | 12 |
| Changed generated proof obligations without changing exit status or diagnostics | 3 |
| Coverage-only mismatches | 13 |
| **Total** | **36** |

Of the eight actual verdict changes:

| Test | Change | Assessment |
|---|---|---|
| `protector_end` | Accept → Reject | Improvement |
| `pointer_loop` | Reject → Accept | Apparent improvement |
| `honest_expand_exec` | Reject → Accept | Apparent improvement |
| `shapes_gen_use_counter` | Reject → Accept | Solver improvement |
| `v18a_inline_cast_if_stale` | Accept → Reject | Improvement |
| `v18d_inline_single_stale` | Accept → Reject | Improvement |
| `v18f_inline_write_cond` | Accept → Reject | Improvement |
| `gap_composed_protector_end` | Reject expected → Accept observed | **Unresolved coverage defect** |

So the situation is considerably better than the headline **36 failing tests** suggests.

My recommendation is to preserve the original expectations until we review the corresponding obligations, then update the regressions to encode the intended semantics. For Stage 2, I would investigate `protector_end` first.

[Handover and instructions for reproducing the full regression run](HANDOVER.md)
