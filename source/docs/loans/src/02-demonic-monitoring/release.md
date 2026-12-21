# Why watch a second tag?

A protected argument T writes a byte. Someone creates a sibling W
afterwards. W never sees the original write. Can that write still matter
to W?

## A two-byte experiment

T borrows element 1. After T's last explicit access, the callee creates W
at element 0 on another branch. A raw pointer follows W's path back to
element 1. The write branch deliberately triggers UB. Run this
[experiment only in Miri](../appendix/reproduce.md#miri).

```rust,ignore
{{#include ../../examples/end_access.rs}}
```

Creating W reads only element 0. The model gives W a latent reservation
at offset 1 without reading that protected byte. This depends on how
the model treats paths outside a reference's initial span. Rust makes no
general promise that such accesses are valid.

```text
               array allocation
                /            \
      T, protected          W, created later
       touches [1]           starts at [0]
                             raw path reaches [1]
```

<div id="release-trace" class="loan-demo" hidden></div>

| At element 1 | Read branch | Write-back branch |
|---|---|---|
| Value before return | 7 | 7 |
| W just before return | Reserved | Reserved |
| T's strongest access | Read | Write |
| End access delivered to W | Foreign read | Foreign write |
| W just after return | Reserved | Disabled |
| Caller writes 4 through W | Allowed | Forbidden |

**Replayed.** With the nightly specified in the appendix, the read
branch finished. The other branch failed at `*result = 4`. Miri
attributed the transition of W to Disabled to a protector release.
The write that set this in motion stored the very byte it had just read.

A deterministic updater given only W's permission and the identity of
the returning function cannot produce both answers.

## Watch one possible cause as well

Fix a tuple `(w, t, la, l)` from the beginning. Track W's permission
and T's history at the selected allocation and byte. T names a possible
protected argument, including one whose call lies in the future.
Each pointer carries a second ancestry bit.

```text
child.under_t = parent.under_t OR (N = T)
```

At each access through T or its descendants update the history for T.
Record `Nothing`, `Read` or `Written`, keeping the strongest seen so far.
When T's protector ends, check whether its end access reaches W.
For the fork's ordinary-byte rule, T must have touched the byte and
W and T must be on incomparable branches.

* At T's exit, T's pointer says whether W is on T's path.
* When W is created, `tabove` records whether T was above W.
* If both tests are false and W is open, the branches are incomparable.

In the fork, `wacc` records whether W has accessed the byte and
`wprot` tracks its protection. The fields `tmade`, `tprot` and `tcell`
track T's creation, protection and cell case. The checker evaluates
`leave_ok`, applies `end_access` and clears protection in `unprotect`.
The relevant source is `source/vstd/loans.rs`.

## What if we chose the wrong T?

The watch that follows a different protector skips this release's
effect on W. It may still say Reserved when W has actually been
disabled. That is intentional. It would be unsound to conclude that W
is usable merely because *this* watch allows the access.

For the write branch above, the watch with W equal to the new sibling
and T equal to the protected argument catches the failure. The
[checked example](../appendix/protectors.md#the-two-byte-experiment)
has two possible tag identities and four ordered pairs. Exactly one
pair rejects. The hard part of the proof is showing that a suitable
witness survives **every** permitted prefix, including a succession
of releases by different protectors.
