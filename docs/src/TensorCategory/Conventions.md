# Conventions

Our standard reference for tensor categories is [EGNO](@citet). The conventions are
those of [TensorCategories.jl](https://github.com/TensorCategories/TensorCategories.jl).
Differences between the two, and to Mathlib, are mentioned at each definition.

EGNO mostly work over an algebraically closed field. We work over an arbitrary field $k$ and
replace this assumption by the assumption that the category is split, see
[Fusion categories](Fusion.md#Semisimple-and-split-categories); further assumptions on $k$, such as characteristic zero or
perfectness, are stated where they are needed.

## Composition

In Lean, the composition of $f\colon X\to Y$ and $g\colon Y\to Z$ is written
`f ≫ g`. This is the morphism $g\circ f$.

## Monoidal categories

We use Mathlib's monoidal categories. The associator is of the form
```math
a_{X,Y,Z}\colon(X\otimes Y)\otimes Z\longrightarrow X\otimes(Y\otimes Z)
```
as in [EGNO; Definition 2.2.8](@citet).

Let $\mathbf 1$ be the unit object. The unit constraints
$l_X\colon\mathbf 1\otimes X\to X$ and $r_X\colon X\otimes\mathbf 1\to X$ are part of
the structure and can be arbitrary. TensorCategories.jl works with strict units, i.e.,
$\mathbf 1\otimes X=X=X\otimes\mathbf 1$ and $l_X$ and $r_X$ are the identity, see also
[EGNO; Remark 2.2.9](@citet). This is no restriction: every monoidal category is
monoidally equivalent to one with strict units.

## Braidings

We use Mathlib's braided categories. A braiding is of the form
$c_{X,Y}\colon X\otimes Y\to Y\otimes X$ and satisfies the hexagon identities of
[EGNO; Definition 8.1.1](@citet).
