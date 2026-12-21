# Higher-order calls across boundaries

Here is the small consumer from `acceptance/apply_opaque_v2.rs`.
It must be verifiable before the caller chooses a provider.

```rust,ignore
{{#include ../../../../rust_verify_test/tests/loans/fixtures/acceptance/apply_opaque_v2.rs:19:24}}
```

Ordinary callability lets us make the call on x. To justify the next
line the loan checker must also establish the protected argument's
entry, take a joint outgoing state and result tag from the interface,
retag delivery, and prove permission at `*r`.

## A closed collection of providers

For a first milestone we can restrict the universe of callable values.
Show that every checked construction and transfer can supply only
providers satisfying a particular contract C. An initial example admits
a provider forwarding its argument and a provider returning an
immutable static, with their respective effects. The fork uses a common
choice of branch and static root in `shared_callback_result` to derive
the result tag and monitor together.

A reader of the Rust type `fn(&u32) -> &u32` alone cannot infer that
those two specific summaries cover every implementation. A function
might return freshly allocated leaked storage or have other effects.
For broader types, it could obtain a stored reference through a field.
A default for arbitrary safe providers must admit every legal behavior.
A narrower contract needs evidence at construction, import or a trusted
boundary.

There is also a difference between knowing the complete provider set
and analyzing every client by inlining every provider. In our design
`apply` gets one interface proof. Clients can add providers without
changing that proof if those providers independently establish the
interface.

## Pass through three crates

| Crate | Obligation | What the fork's `cross_crate::chain` exercises |
|---|---|---|
| Providers | Prove and export the individual effects. | Both scalar effects are available in mode L. |
| Consumer | Prove `apply` using C, without the providers. | Its body is instrumented. Removing the returned-tag guarantee breaks the proof. |
| Client | Check the actual conversions and justify the call with the consumer's own effect. | Conversion checks exist. The client body still has `missing_call_contract`. |

The consumer has two jobs. It uses a callback contract and it must in
turn publish its own transition. Verifying the read inside `apply`
fulfills only the first job. The separate [regression harness](../appendix/reproduce.md#regression-suite)
also checks a build with no verified provider effects.

## Where the responsibility changes

For `#[verifier::external_body]`, the author is responsible for the
excluded implementation honoring its **complete interface**. That
includes Rust safety obligations and all stated or documented trusted
guarantees about values, effects, resources and callbacks. The verifier
must check code on its side of the boundary, assuming those promises.

For example, the historical `x03_extbody_getter` fixture supplies a
trusted callback that returns a dangling reference in violation of its
signature. Its hidden implementation breaks the trust assumption. That
case alone cannot establish that the checked caller is unsound under
the agreed boundary.

Change the experiment. Let the trusted getter promise only ordinary
universal callability and whatever safety its signature requires.
Supply a perfectly valid static-returning callback. A checked client
that concludes the result descends from an unrelated local input now
has a problem on **our** side. Either prove the stronger origin, use
a contract broad enough to cover the actual provider, or withhold the
dependent proof. A checked getter such as `x04_checked_getter` also
owes the conversion proof inside its own body.

We can now study a failure that needs no trusted implementation at all.
What if the source type silently supplies a precondition that the
destination type forgets?
