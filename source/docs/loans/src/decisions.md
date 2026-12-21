# Design decisions

Start here when implementing loan checking. These decisions govern the
target design. The examples marked **Replayed** elsewhere describe a
particular compiler revision. When changing a decision, record the
reason here and add a regression that distinguishes the two designs.

## D1. Carry the tag in the value

Extend the VIR mutable reference with a tag alongside current and future.
Preserve the meaning of `old` and `final`. Give shared references and
both raw pointer kinds their own tagged wrappers. Carry these types
through SST and solver translation. Expose the opaque tag in specifications.

Use the existing ghost `Ptr` for the tag field. Preserve allocation
extent and designated span separately. Check the cached byte width
against layout and [slice metadata](06-verus/compiler.md#how-a-slice-keeps-its-allocation).

A store can replace a reference with another pointing at an equal
integer. Tracking just that integer loses the lender. Test replacement
inside a struct and matching an optional reference. Ordinary field and
variant operations must transport the tag without a new aggregate model.

## D2. Write one contract language

Use the same primitives for declared, inferred and imported contracts.
Describe values, spans, ancestry, permissions and the monitor transition.
Check `identity(x)` and `project(x,y)` with the same result clause
relating the return to x. Account for effects on y separately. A matching
lifetime alone would also admit an unrelated static return.

## D3. Preserve meaning across watches

A provider must prove the same proposition that its client may assume.
For direct pointwise lowering, use conjunction and guards shared by all
watches. Two positive alternatives can still fail this test. See
[the counterexamples and admission rule](06-verus/surface.md#which-formulas-survive-a-change-of-watch).

## D4. Keep each outcome together

Choose a shared result, branch and visible stores for one call. Relate
each independently watched loan and protector to that outcome. Test a
branch that returns one pointer and writes through the other. Mixing the
return from one arm with the effects of the other loses the guarantee.
Discarding the return must still retain the write and protector effects.

## D5. Verify direct calls first

Check the provider, export its checked contract and verify a separate
client with no provider body. Remove the required evidence and require
a diagnostic. Check event order and failure sites with paired regressions
now. Later, give VIR and SST semantics in Lean, encode Tree Borrows and
connect the generic proofs to the generated events.

## D6. Defer indirect calls to Stage 3

Verify an applier once, parametrically in its callback's complete contract.
Carry that contract through coercions and assignments. Propagate it to
an unconstrained destination and prove refinement against a declared
one. At joins preserve correlated outcomes or require an annotation.
A callback that returns the expected reference can still invalidate a
loan. Check the full contract at use. Implement callback special cases
through this general mechanism.
