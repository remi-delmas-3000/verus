# Coercion as a proof of refinement

Rust distinguishes the type of a particular function item from a
function-pointer type that can represent many providers. In

```rust
fn first(x: &u32) -> &u32 { x }
let f: fn(&u32) -> &u32 = first;
assert_eq!(*f(&7), 7);
```

the assignment is a [function-item coercion](https://doc.rust-lang.org/reference/types/function-item.html).
A later caller may know only the destination type and its promised
contract. Which guarantees can survive this change of interface?

## When does assignment require a proof?

An assignment to a local whose contract is inferred carries the source
contract forward. Even when the Rust signature stays the same, the proof
can retain a lifetime requirement, a result origin and a monitor effect.
If the destination already requires a contract, each assignment must
prove refinement. The same rule applies to arguments, returns and stores.

For example, suppose we copy f into g and then call g twice. The copy
preserves the contract. Each call must establish its own precondition
using the state at that call. If a wrapper forwards g, the wrapper can
be verified once with g's contract as a parameter.

## Check the two implications

Write K for the provider's checked contract and C for the destination
interface. Under a common instantiation of the binders, for every
admissible input and watch, require

```text
Pre_C(input)                          ⇒ Pre_K(input)
Pre_C(input) ∧ Post_K(input, output)  ⇒ Post_C(input, output)
```

Imagine checking a wrapper that receives everything C promises to
supply. Can it call K? If that call returns any outcome allowed by K,
can it prove everything C advertised? The wrapper is proof-only.
Introducing a real wrapper frame would change the retags and protectors
we were trying to verify.

### A failed input check

Suppose C promises calls on integers below 2000. The implementation
`inc` from [the reflection chapter](reflection.md) is verified only
below 1000. The input 1500 meets C but carries no evidence for K's
precondition. A pointer value alone cannot enlarge the verified domain.
The same issue arises when the provider needs exclusive access to a
token while C promises only shared access.

### A failed output check

Suppose C promises a readable result descended from x. The implementation
`second_static` can return a valid reference to `SEVEN`. Use an argument
in a different allocation. The second implication then fails for the
origin promise, even when that argument contains 7. If C instead admits
either of the two proved paths and requires only the common readable
result, both may refine it.

A negative control should break **each** implication separately. If
the call is rejected later for an unrelated missing effect, that does
not show that the conversion check succeeded in finding the problem.

## Keep a known choice known

Consider this abbreviated mode B fixture, with the two providers from
[chapter 19](effects.md).

```rust,ignore
let mut x = 1u32;
let f: fn(&u32) -> &u32 = if c { first } else { second_static };
let r = f(&x);
if !c { x = 2; }
*r
```

| Selector | Chosen provider | Write x? | Why the final read is safe in this model |
|---|---|---|---|
| true | `first` | No | The borrowed x remains valid. |
| false | `second_static` | Yes | The delivered result refers to the static. |

A weak union of the two contracts admits a countermodel in which
`c = false` but the result descends from x. A more precise summary uses
`(c ∧ Post_first) ∨ (!c ∧ Post_static)`, with c taken at selection time.
If c later changes, use a saved selector.

Guard the entry conditions with the same saved selector. If the choice
is unknown, require both preconditions and admit either whole outcome.
If inference cannot represent the join, ask for a common contract and
prove that each incoming pointer refines it.

**Regression check.** In `rules/v06_join_correlated.rs`, mode B verifies
the direct call above. With `--cfg write_lender`, the write happens when
the result comes from x and the last read fails. To test forwarding,
repeat both cases through a wrapper that promises to preserve the
callback contract. Check loan coverage in the wrapper and its caller.

## What has to move with a pointer?

Copies preserve the callable evidence. A conditional joins guarded
alternatives. A field load must recover the contract of the stored
value. A capture can retain a dependency. A return can expose the
result to a future caller in another crate. At every point where the
interface changes, prove refinement again or retain any still-required
condition in the receiving interface. A conversion need not execute an
access to lose information that will matter at a later one.
