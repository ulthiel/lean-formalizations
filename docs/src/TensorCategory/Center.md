# The Drinfeld center

The Drinfeld center $\mathcal Z(\mathcal C)$ of a monoidal category $\mathcal C$ is a braided
monoidal category built from $\mathcal C$. The center of a spherical fusion category is modular
under the hypotheses on the page [Modularity of centers](ModularCenter.md).
This page fixes the conventions of the center and shows that the linear, abelian, rigid and
pivotal structures of $\mathcal C$ pass to $\mathcal Z(\mathcal C)$, following
[EGNO; Section 7.13](@cite) and [bruguieres2013center; Section 1J](@cite). The subpages treat
[semisimplicity](CenterSemisimple.md), [the induction functor](CenterInduction.md),
[the computation of the simple objects](CenterSimples.md),
[the dimension of the center](CenterDimension.md) and [the unitary center](CenterUnitary.md).

## Setting

Let $\mathcal C$ be a monoidal category with associator $a$, as on the page
[Conventions](Conventions.md). The Drinfeld center is that of Mathlib.

## Half-braidings and the center

**Definition.** A *half-braiding* of an object $X$ is a family of isomorphisms
$\gamma_Y\colon X\otimes Y\to Y\otimes X$, natural in $Y$, such that
```math
a_{Y,Z,X}\circ\gamma_{Y\otimes Z}\circ a_{X,Y,Z}
=(\operatorname{id}_Y\otimes\gamma_Z)\circ a_{Y,X,Z}\circ(\gamma_Y\otimes\operatorname{id}_Z)
```
for all $Y$ and $Z$. The objects of $\mathcal Z(\mathcal C)$ are the pairs $(X,\gamma)$ of an
object and a half-braiding of it. A morphism $(X,\gamma)\to(Y,\delta)$ is a morphism
$f\colon X\to Y$ with
$\delta_U\circ(f\otimes\operatorname{id}_U)=(\operatorname{id}_U\otimes f)\circ\gamma_U$ for all
$U$. The braiding of $(X,\gamma)$ and $(Y,\delta)$ is $\gamma_Y$.

The half-braidings are those of [maurer2024computing; Equation (1.3)](@cite) and of TensorCategories.jl.

!!! note "Difference to EGNO"
    The half-braidings are the inverses of those of [EGNO; Definition 7.13.1](@cite), and the
    braiding is the reverse of the braiding of [EGNO; Proposition 8.5.1](@cite) under this
    identification; see the [comment](../Literature/EGNO.md#comment-definition-7.13.1).

```lean-decl
TensorCategory.Center.halfBraiding_hexagon
TensorCategory.Center.braiding_hom_f
```

## Linear and abelian structure

**Theorem.** Let $\mathcal C$ be a $k$-linear abelian monoidal category in which every object
has a left and a right dual and $\otimes$ is $k$-bilinear on morphisms. Then
$\mathcal Z(\mathcal C)$ is a $k$-linear abelian monoidal category with $k$-bilinear tensor
product, and the forgetful functor $\mathcal Z(\mathcal C)\to\mathcal C$ is $k$-linear, faithful
and exact.

This is [bruguieres2013center; Section 1J](@cite). It generalizes the first part of
[EGNO; Exercise 7.13.7](@cite); see the [comment](../Literature/EGNO.md#comment-exercise-7.13.7).

```lean-decl
TensorCategory.Center.abelian
TensorCategory.Center.monoidalLinear
TensorCategory.Center.preservesFiniteLimits_forget
```

*Idea of the proof.* Sums and scalar multiples of morphisms are formed in $\mathcal C$. For
kernels, let $f\colon(X,\gamma)\to(Y,\delta)$ be a morphism in $\mathcal Z(\mathcal C)$ with
kernel $\iota\colon K\to X$ in $\mathcal C$. Tensoring with an object is exact, since it has
adjoints on both sides given by the duals [EGNO; Proposition 4.2.1](@cite). Hence $\gamma_U$ and
$\delta_U$ induce an isomorphism $K\otimes U\cong U\otimes K$; these isomorphisms form a
half-braiding of $K$, and $(K,\iota)$ is a kernel of $f$ in $\mathcal Z(\mathcal C)$. Cokernels
are dual.

## Duals in the center

**Theorem.** Let $\mathcal C$ be a monoidal category in which every object has a left and a right
dual. Then $\mathcal Z(\mathcal C)$ is rigid, and the forgetful functor maps the duals of
$\mathcal Z(\mathcal C)$ to those of $\mathcal C$. For an object $(X,\gamma)$, the half-braiding
of the left dual $X^*$ is
```math
\gamma^*_U\colon X^*\otimes U\xrightarrow{\operatorname{id}\otimes\operatorname{coev}_X}
X^*\otimes U\otimes X\otimes X^*\xrightarrow{\operatorname{id}\otimes\gamma_U^{-1}\otimes\operatorname{id}}
X^*\otimes X\otimes U\otimes X^*\xrightarrow{\operatorname{ev}_X\otimes\operatorname{id}}U\otimes X^*,
```
omitting associativity and unit constraints.

[EGNO; Section 7.13](@cite) states this with another formula for the half-braiding of the dual;
see the [comment](../Literature/EGNO.md#comment-section-7.13).

```lean-decl
TensorCategory.Center.leftHalfBraiding
TensorCategory.Center.dualHalfBraiding
TensorCategory.Center.rigidCategory
```

*Idea of the proof.* The morphism $\gamma^*_U$ is natural in $U$ and satisfies the hexagon. A
family of morphisms $K\otimes U\to U\otimes K$ with these properties, which is the identity for
$U=\mathbf 1$, is invertible at every $U$ that has a dual
[mueger2003subfactors2; Lemma 3.2](@cite), so $\gamma^*$ is a half-braiding of
$X^*$. The evaluation and coevaluation of $X$ are morphisms in $\mathcal Z(\mathcal C)$, so
$(X^*,\gamma^*)$ is a dual of $(X,\gamma)$. Duals on the other side are treated in the same way.

## The pivotal structure of the center

**Theorem.** Let $a$ be a [pivotal structure](Pivotal.md#Pivotal-structures) on $\mathcal C$.
For every object $(X,\gamma)$ of $\mathcal Z(\mathcal C)$, the isomorphism
$a_X\colon X\to X^{**}$ is a morphism in $\mathcal Z(\mathcal C)$, and these isomorphisms form a
pivotal structure on $\mathcal Z(\mathcal C)$. The forgetful functor preserves traces and
dimensions. In particular, $\mathcal Z(\mathcal C)$ is spherical if $\mathcal C$ is.

The pivotal structure is [EGNO; Exercise 7.13.6](@cite); that the forgetful functor preserves
traces is [bruguieres2013center; Section 1J](@cite). [maurer2024computing; Theorem 2.1](@cite)
states that $\mathcal Z(\mathcal C)$ is spherical without assuming $\mathcal C$ spherical; see
the [correction](../Literature/maurer2024computing.md#correction-theorem-2.1).

```lean-decl
TensorCategory.Center.pivotalCategory
TensorCategory.Center.leftTrace_f
TensorCategory.Center.isSpherical
```

*Idea of the proof.* Apply the formula $\gamma^*_{U^*}=(\gamma_U)^*$ twice: the half-braiding of
$X^{**}$ at $U^{**}$ is $\gamma_U^{**}$, up to the monoidal structure of $X\mapsto X^{**}$. Since
$a$ is natural and monoidal, $a_X\otimes a_U$ intertwines $\gamma_U$ and the half-braiding of
$X^{**}$ at $U^{**}$. Naturality of this half-braiding with respect to $a_U$ gives the claim.
