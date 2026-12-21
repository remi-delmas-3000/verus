# Lean source · Pointwise

Exact and conservative machines on fixed event lists. Return to [the event model](../03-mathematical-foundations/machine.md).

The book includes the file `lean/Pointwise.lean` in order. Run the
[Lean check](reproduce.md#lean) to verify it from source.

## Safety and execution

```lean
{{#include ../../lean/Pointwise.lean:1:40}}
```

## Conservative simulation

```lean
{{#include ../../lean/Pointwise.lean:41:61}}
```

## Projection and first failure

```lean
{{#include ../../lean/Pointwise.lean:62:103}}
```

## Frames

```lean
{{#include ../../lean/Pointwise.lean:104:114}}
```

## Composition of contracts

```lean
{{#include ../../lean/Pointwise.lean:115:146}}
```

## Write history

```lean
{{#include ../../lean/Pointwise.lean:147:173}}
```

## The slot machine

```lean
{{#include ../../lean/Pointwise.lean:174:239}}
```

## Lost correlation

```lean
{{#include ../../lean/Pointwise.lean:240:}}
```
