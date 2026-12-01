# Overview

This page lists the main definitions and theorems of the library with their
references and the differences to the literature. Auxiliary results are not
listed. Details are in the comments at the beginning of the Lean files.

The file `Common/Overview.lean` checks that all Lean names on this page exist.
A new entry has to be added there as well.

References:

- **EGNO**: P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*,
  AMS, 2015. This is our standard reference.
- **MT**: F. Mäurer, U. Thiel, *Computing the center of a fusion category*,
  [arXiv:2406.13438](https://arxiv.org/abs/2406.13438).

## Tensor categories

The names below are in the namespace `TensorCategory`. The conventions are those
of [TensorCategories.jl](https://github.com/TensorCategories/TensorCategories.jl).
Categories, monoidal categories, braidings, and the Drinfeld center are taken
from Mathlib. The composition `f ≫ g` in Lean is $`g\circ f`$. Unit constraints
are arbitrary, whereas TensorCategories.jl works with strict units. This is no
restriction, since every monoidal category is monoidally equivalent to one with
strict units.

### Duals (`Common/TensorCategory/Duals.lean`)

| Mathematics | Lean | Reference |
|---|---|---|
| left dual $`X^*`$ with $`\mathrm{ev}\colon X^*\otimes X\to\mathbf 1`$ and $`\mathrm{coev}\colon\mathbf 1\to X\otimes X^*`$ | `leftDual`, `ev`, `coev` | EGNO, Def. 2.10.1 |
| triangle identities | `coev_ev`, `ev_coev` | EGNO, (2.43), (2.44) |
| right dual $`{}^*X`$ with $`X\otimes{}^*X\to\mathbf 1`$ and $`\mathbf 1\to{}^*X\otimes X`$ | `rightDual`, `rightEv`, `rightCoev` | EGNO, Def. 2.10.2 |

Difference: Mathlib calls $`X^*`$ the right dual and $`{}^*X`$ the left dual.

### Fusion categories (`Common/TensorCategory/Fusion.lean`)

Let $`k`$ be a field and let $`\mathcal C`$ be a $`k`$-linear abelian rigid monoidal
category whose tensor product is $`k`$-bilinear on morphisms.

| Mathematics | Lean | Reference |
|---|---|---|
| every object is a finite direct sum of simple objects | `IsSemisimple` | EGNO, Def. 1.5.1 |
| finitely many simple objects up to isomorphism | `HasFinitelyManySimples` | EGNO, Def. 1.8.6 |
| $`X`$ is scalar: $`k\to\mathrm{End}(X)`$ is bijective | `IsScalar` | MT, 2.1 |
| split: all simple objects are scalar | `IsSplit` | MT, 2.1; EGNO, 4.16 |
| weak multifusion: semisimple, finitely many simple objects, finite-dimensional Hom-spaces | `IsWeakMultifusion` | as MT, 2.1, but without condition on $`\mathbf 1`$ |
| weak fusion: weak multifusion and $`\mathbf 1`$ is simple | `IsWeakFusion` | MT, 2.1 |
| multifusion: weak multifusion and split | `IsMultifusion` | EGNO, Def. 4.1.1 |
| fusion: weak fusion and split | `IsFusion` | MT, 2.1; EGNO, Def. 4.1.1 |

Theorems:

- `isFusion_iff`: a multifusion category is fusion if and only if $`\mathbf 1`$ is scalar.
- `isWeakFusion_iff_isFusion`: if $`k`$ is algebraically closed, then weak fusion and
  fusion are the same.
- `IsScalar.simple`: scalar objects of a semisimple category are simple.
- `Vec.isFusion`: finite-dimensional vector spaces form a fusion category
  (EGNO, Example 4.1.2).

Differences:

- EGNO, Def. 4.1.1, assumes that $`k`$ is algebraically closed. Then all definitions agree.
- EGNO, 4.16, uses the same wording over an arbitrary field. So, there a fusion
  category need not be split. For us this is a weak fusion category with
  scalar unit.
- Over an imperfect field some authors require separability. We do not.

### The center (`Common/TensorCategory/Center.lean`)

| Mathematics | Lean | Reference |
|---|---|---|
| hexagon for a half-braiding $`\gamma_Y\colon X\otimes Y\to Y\otimes X`$ | `Center.halfBraiding_hexagon` | MT, (1.3) |
| the braiding of $`(X,\gamma)`$ and $`(Y,\delta)`$ is $`\gamma_Y`$ | `Center.braiding_hom_f` | MT, Section 1 |

Difference: in EGNO, Def. 7.13.1, the half-braiding is of the form
$`Y\otimes X\to X\otimes Y`$. Passing to the inverse gives the reverse braiding.
