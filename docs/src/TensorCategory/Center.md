# The center

Let $\mathcal C$ be a monoidal category. We use the Drinfeld center $\mathcal Z(\mathcal C)$ of
Mathlib. This page fixes its conventions and shows that the linear, abelian, rigid and pivotal
structures of $\mathcal C$ pass to $\mathcal Z(\mathcal C)$. The following pages treat
semisimplicity, the induction functor, the computation of the simple objects and the dimension of
$\mathcal Z(\mathcal C)$.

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

The objects of $\mathcal Z(\mathcal C)$ are the pairs $(X,\gamma)$ of an object and a
half-braiding of it. A morphism $(X,\gamma)\to(Y,\delta)$ is a morphism $f\colon X\to Y$ with
$\delta_U\circ(f\otimes\operatorname{id}_U)=(\operatorname{id}_U\otimes f)\circ\gamma_U$ for all
$U$. This is the center of [EGNO; Definition 7.13.1](@cite), modified: the half-braidings are
the inverses of those of EGNO (see the [comment](../Literature/EGNO.md#comment-definition-7.13.1)).
The braiding of $(X,\gamma)$ and $(Y,\delta)$ is $\gamma_Y$, the reverse of the braiding of
[EGNO; Proposition 8.5.1](@cite) under this identification.

```lean-decl
TensorCategory.Center.braiding_hom_f
```

## Linear and abelian structure

Let $\mathcal C$ be a $k$-linear abelian monoidal category in which every object has a left and
a right dual and $\otimes$ is $k$-bilinear on morphisms.

**Theorem.** $\mathcal Z(\mathcal C)$ is a $k$-linear abelian monoidal category with
$k$-bilinear tensor product. The forgetful functor $\mathcal Z(\mathcal C)\to\mathcal C$ is
$k$-linear, faithful and exact [bruguieres2013center; Section 1J](@cite).

```lean-decl
TensorCategory.Center.abelian
TensorCategory.Center.monoidalLinear
TensorCategory.Center.preservesFiniteLimits_forget
TensorCategory.Center.preservesFiniteColimits_forget
```

Sums and scalar multiples of morphisms are formed in $\mathcal C$. For kernels, let
$f\colon(X,\gamma)\to(Y,\delta)$ be a morphism in $\mathcal Z(\mathcal C)$ with kernel
$\iota\colon K\to X$ in $\mathcal C$. Tensoring with an object is exact, since it has adjoints on
both sides given by the duals [EGNO; Proposition 4.2.1](@cite). Hence $\gamma_U$ and $\delta_U$
induce an isomorphism $K\otimes U\cong U\otimes K$; these isomorphisms form a half-braiding of
$K$, and $(K,\iota)$ is a kernel of $f$ in $\mathcal Z(\mathcal C)$. Cokernels are dual.

## Duals

Let $\mathcal C$ be a monoidal category in which every object has a left and a right dual, and
let $(X,\gamma)$ be an object of $\mathcal Z(\mathcal C)$. Define
```math
\gamma^*_U\colon X^*\otimes U\xrightarrow{\operatorname{id}\otimes\operatorname{coev}_X}
X^*\otimes U\otimes X\otimes X^*\xrightarrow{\operatorname{id}\otimes\gamma_U^{-1}\otimes\operatorname{id}}
X^*\otimes X\otimes U\otimes X^*\xrightarrow{\operatorname{ev}_X\otimes\operatorname{id}}U\otimes X^*,
```
omitting associativity and unit constraints. This morphism is natural in $U$ and satisfies the
hexagon. A family of morphisms $K\otimes U\to U\otimes K$ with these properties, which is the
identity for $U=\mathbf 1$, is invertible at every $U$ that has a dual. So $\gamma^*$ is a
half-braiding of $X^*$. The evaluation and coevaluation of $X$ are morphisms in
$\mathcal Z(\mathcal C)$, so $(X^*,\gamma^*)$ is a dual of $(X,\gamma)$. Duals on the other side
are treated in the same way.

**Theorem.** $\mathcal Z(\mathcal C)$ is rigid, and the forgetful functor maps the duals of
$\mathcal Z(\mathcal C)$ to those of $\mathcal C$ [EGNO; Section 7.13](@cite).

```lean-decl
TensorCategory.Center.dualHalfBraiding
TensorCategory.Center.leftHalfBraiding
TensorCategory.Center.rigidCategory
```

## Pivotal structure

**Theorem.** Let $a$ be a pivotal structure on $\mathcal C$. For every object $(X,\gamma)$ of
$\mathcal Z(\mathcal C)$, the isomorphism $a_X\colon X\to X^{**}$ is a morphism in
$\mathcal Z(\mathcal C)$. The resulting isomorphisms form a pivotal structure on
$\mathcal Z(\mathcal C)$ [EGNO; Exercise 7.13.6](@cite). The forgetful functor preserves traces
and dimensions [bruguieres2013center; Section 1J](@cite). In particular,
$\mathcal Z(\mathcal C)$ is spherical if $\mathcal C$ is.

```lean-decl
TensorCategory.Center.pivotalCategory
TensorCategory.Center.leftTrace_f
TensorCategory.Center.isSpherical
```

For the proof, apply the formula $\gamma^*_{U^*}=(\gamma_U)^*$ twice: the half-braiding of
$X^{**}$ at $U^{**}$ is $\gamma_U^{**}$, up to the monoidal structure of $X\mapsto X^{**}$. Since
$a$ is natural and monoidal, $a_X\otimes a_U$ intertwines $\gamma_U$ and the half-braiding of
$X^{**}$ at $U^{**}$. Naturality of this half-braiding with respect to $a_U$ gives the claim.

