# Retags and the borrow tree

Take a mutable reference, reborrow through it, and read through a shared
reference to the result.

```rust
let mut x = 42_u32;
let p = &mut x;
let q = &mut *p;
let s = &*q;
assert_eq!(*s, 42);
```

Suppressing compiler temporaries, draw one edge per derivation.

```text
X   allocation root
└── P   p
    └── Q   q
        └── S   s
```

A **retag** gives a reference a fresh identity derived from an existing
one. In the step from `p` to `q`, keep the address, record P as the
parent, and start Q with its own permissions. This lets an access through
P affect Q differently from an access through Q.

The distinction between a name and a variable matters in loops. A single
`&mut *p` expression can create a succession of fresh loans. Conversely a
reference passing through a temporary can acquire several tags before a
source-level use. The tag is a dynamic identity.

## Creating a reference is an event

For the ordinary bytes of a `u32`, the model used by the fork breaks a
reborrow into four operations.

1. Establish the range is valid and the proposed loan name is fresh.
2. Check and perform the creation read through the parent for that range.
3. Record the new child and its initial permission at the byte.
4. If the event is entry of a reference argument, attach protection for
   the duration of that invocation.

The read can change the permissions of other loans before the new
reference is ever explicitly dereferenced. This explains why skipping an
apparently unused argument can change the answer.

The actual sites matter. The fork models selected reborrows, function
entry, assignment to a return place and delivery to a caller. For a raw
pointer copy we do not automatically insert a new reference loan.
[Miri's retag implementation](https://github.com/rust-lang/miri/blob/master/src/borrow_tracker/tree_borrows/mod.rs)
distinguishes pointer kinds and modes. The translation from real compiler
events to our simplified drawings requires separate validation.

## Read the tree from the watched tag

```text
          X
         / \
        P   Z
       / \
      Q   R
      |
      S
```

Relative to P, a read or write through P or any descendant of P is an
**own access**. Everything else is **foreign** to P. An ancestor's
access counts as foreign to its child. Siblings are foreign to one
another. For an ordinary access to one byte, ask this question at *each*
node, always using the tag of the access.

| Access through | Seen from P | Seen from Q | Seen from R |
|---|---|---|---|
| X | Foreign | Foreign | Foreign |
| P | Own | Foreign | Foreign |
| S | Own | Own | Foreign |
| Z | Foreign | Foreign | Foreign |

## Four permissions for an unprotected byte

Consider one existing loan for a touched byte of ordinary memory. A
mutable borrow starts **Reserved**. A shared borrow starts **Frozen**.
Use the row for its current state and the column for the access.

| Before | Own read | Own write | Foreign read | Foreign write |
|---|---|---|---|---|
| Reserved | Reserved | Active | Reserved | Disabled |
| Active | Active | Active | Frozen | Disabled |
| Frozen | Frozen | Forbidden | Frozen | Disabled |
| Disabled | Forbidden | Forbidden | Disabled | Disabled |

A row giving a new state says what *this* loan allows. The event is
legal only when all required checks pass. We also check the allocation
and the whole range. An update on a forbidden path supplies no proof
about the next instruction.

An own write activates a reservation. A foreign read can take away the
ability to write through an active loan while leaving reads possible.
A foreign write can disable the loan altogether. **Disabling an
unprotected loan can be legal.** A later access through it is forbidden.

### Work a trace by hand

Start with mutable P and mutable child Q, both Reserved at the same byte.

| Event | P | Q |
|---|---|---|
| Write through Q | Active | Active |
| Read through P | Active | Frozen |
| Write through Q again | Would allow | Forbids the write |

If P reads *before* Q's first write, Q is still Reserved. Its first write
then succeeds. We will replay both orders on actual Miri fixtures in
[the trace chapter](traces.md).

A permission is indexed by **tag and byte**. If Q points to one field
and P writes only a disjoint field, the row for Q at the first field
does not change. A whole-record write is a different event. We will use
this fact to avoid maintaining a table for every byte.
