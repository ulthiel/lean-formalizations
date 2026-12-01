# The center

Let $\mathcal C$ be a monoidal category. We use the Drinfeld center
$\mathcal Z(\mathcal C)$ in Mathlib. This page states its conventions.

A *half-braiding* of an object $X$ is a family of isomorphisms
```math
\gamma_Y\colon X\otimes Y\longrightarrow Y\otimes X,
```
natural in $Y$, such that
```math
a_{Y,Z,X}\circ\gamma_{Y\otimes Z}\circ a_{X,Y,Z}
=(\operatorname{id}_Y\otimes\gamma_Z)\circ a_{Y,X,Z}\circ(\gamma_Y\otimes\operatorname{id}_Z)
```
for all $Y$ and $Z$ [maurer2024computing; (1.3)](@cite).

```lean-decl
TensorCategory.Center.halfBraiding_hexagon
```

The objects of $\mathcal Z(\mathcal C)$ are the pairs $(X,\gamma)$. The braiding of
$(X,\gamma)$ and $(Y,\delta)$ is $\gamma_Y$.

```lean-decl
TensorCategory.Center.braiding_hom_f
```

!!! warning "Difference to EGNO"
    In [EGNO; Definition 7.13.1](@citet) a half-braiding is of the form
    $Y\otimes X\to X\otimes Y$. The two conventions are related by taking inverses. Under
    this identification, the braiding in [EGNO; Proposition 8.5.1](@citet) is the reverse
    of ours. Our convention is the one of TensorCategories.jl and of
    [maurer2024computing](@citet).
