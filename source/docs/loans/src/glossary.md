# Glossary

The book uses letter names for dynamic identities in drawings. Lowercase
Rust identifiers like `r` refer to program variables. In the Lean
definitions a letter such as `V` denotes a type.

## Borrowing

| Term | Meaning here |
|---|---|
| Allocation | An instance of storage with its own identity and extent. Reusing an address need not reuse an identity. |
| Byte | A location identified by an allocation and offset. |
| Span | A designated half-open range of bytes in an allocation. Extent gives the allocation's bounds. |
| Provenance | Information about a pointer's derivation and authority to access memory. |
| Tag | A dynamic name in a borrow tree. |
| Loan | Borrowing authority represented by a node, with permission varying by byte. |
| Retag | Derive a fresh tag, recording the parent and performing the prescribed creation access. |
| Own access | Access through a tag or a descendant of it, viewed from that tag. |
| Foreign access | Access through another path, including a strict ancestor. |
| Protector | An invocation's additional guarantee on an argument tag. |
| End access | A permission event at protector release, reflecting the strongest relevant access. |
| UB | Undefined behavior. Distinguish physical UB in a chosen execution model from a violation of the extended tracked-resource rules. |

## Permission names

| Book | Fork | Lean protector model |
|---|---|---|
| Future | `NotYet` | `future` |
| Reserved | `Open(Res)` | `reserved` |
| Reserved Conflicted | `Open(ResC)` | `conflicted` |
| Active | `Open(Act)` | `active` |
| Frozen | `Open(Frz)` | `frozen` |
| Disabled | `Ended` | `disabled` |
| Unprotected mutable reservation on a cell byte | `Open(ResIM)` | Outside the fragment |
| Shared cell byte | `Open(Cel)` | Outside the fragment |

Some Miri diagnostics use **Unique** for the state after a first own
write that the fork calls Active.

## Proof vocabulary

| Term | Meaning here |
|---|---|
| DLM | Demonic loan monitoring. A proof for one arbitrary fixed watch must work for every legal choice. |
| W, T | Loan whose permission we track and possible protector whose release we follow. |
| Watch | Typically (W,T,allocation,byte). The Lean product model has an extra whole-operation case. |
| V, G, L, I | Shared values, full loan state, local monitor state and observation index types. |
| Family | Mathematical collection of all local monitor states for a common execution. |
| Coverage in Lean | For related entries, successful local checks imply full safety and represent all actual outcomes. |
| Coverage in Verus | Which body or operation was instrumented and what proof path ran. Inspect each status. |
| Exactness | A stronger relation that also realizes individual local exits and admits safe full entries. |
| Agreement | Equality of the sets of shared outputs allowed at different watches under a common contract. |
| FPC | Function-pointer contract. A precondition and joint outcome relation carried by a callable value. |
| Refinement | Proof that every call the interface permits is admitted by a provider and every provider outcome fulfills the interface. |
| Residual | A provider requirement carried by a restricted interface for later discharge. |
| Tracked | Erased proof-level resource subject to ownership and borrowing rules. |
| Prophecy | A logical observation of the eventual value of a mutable borrow, subject to resolution rules. |
| SMT | Satisfiability modulo theories. The solver checks logical obligations emitted by the verifier. |

The [evaluation](06-verus/evaluation.md) and
[reproduction guide](appendix/reproduce.md#verus) define modes A, B, C and L.
