# Ribbon categories

A ribbon structure on a braided rigid category is a twist compatible with duality. Braided fusion
categories with a ribbon structure are the pre-modular categories. Vafa's theorem says that the
twists of their simple objects are roots of unity; it is proved here for ribbon multifusion
categories over an arbitrary field, without the bound on the order. The definitions are those of
[EGNO; Sections 8.10 and 8.13](@cite); the proof of Vafa's theorem uses the formula of Anderson,
Moore and Vafa [EGNO; Theorem 8.18.1](@cite) differently from [EGNO; Corollary 8.18.2](@cite).

## Setting

Let $\mathcal C$ be a braided monoidal category with braiding $c$.

## Twists and ribbon structures

**Definition.** A *twist* on $\mathcal C$ is an automorphism $\theta$ of the identity functor of
$\mathcal C$ such that
```math
\theta_{X\otimes Y}=(\theta_X\otimes\theta_Y)\circ c_{Y,X}\circ c_{X,Y}
```
for all objects $X,Y$. If $\mathcal C$ is rigid, a twist is a *ribbon structure* if
$(\theta_X)^*=\theta_{X^*}$ for all $X$. A *pre-modular category* is a fusion category with a
braiding and a ribbon structure.

This is [EGNO; Definitions 8.10.1 and 8.13.1](@cite). In Lean, the braiding and the ribbon
structure of a pre-modular category are separate assumptions.

```lean-decl
TensorCategory.TwistStructure
TensorCategory.RibbonStructure
```

## The formula of Anderson, Moore and Vafa

Vafa's theorem rests on a relation between the twists of four objects.

**Proposition.** Let $\mathcal C$ be an abelian $k$-linear category over a field $k$ with
finite-dimensional morphism spaces and a $k$-bilinear tensor product, with a braiding and a twist.
Let $R,A,B,D$ be objects on which the twist acts by units $\theta_R,\theta_A,\theta_B,\theta_D$ of
$k$, and let $m=\dim_k\operatorname{Hom}(R,(A\otimes B)\otimes D)$. Then
```math
(\theta_R\theta_A\theta_B\theta_D)^m=
\det(\theta_{A\otimes D}\otimes\operatorname{id}_B)\,
\det(\operatorname{id}_A\otimes\theta_{B\otimes D})\,
\det(\theta_{A\otimes B}\otimes\operatorname{id}_D),
```
where the determinants are those of the operators on the spaces of morphisms from $R$.

For simple objects of a pre-modular category over an algebraically closed field this is
[EGNO; Theorem 8.18.1](@cite), written with determinants.

```lean-decl
TensorCategory.anderson_moore_vafa
```

## Vafa's theorem

**Theorem** (Vafa). Let $\mathcal C$ be a multifusion category over a field $k$ with a braiding
and a ribbon structure. Then there is $N\ge1$ such that $\theta_X^N=1$ for all simple objects
$X$, and $c_{X,X}$ has finite order for every simple object $X$.

Since $\mathcal C$ is split, $\theta_X$ is a scalar for every simple object $X$. The first claim
is [EGNO; Corollary 8.18.2 (i)](@cite) without the bound on $N$; see the
[comment](../Literature/EGNO.md#comment-corollary-8.18.2-i).

```lean-decl
TensorCategory.vafa
TensorCategory.exists_braiding_pow
```

*Idea of the proof.* Apply the formula of Anderson, Moore and Vafa to
$\operatorname{Hom}(X,(X\otimes X^*)\otimes X)$ for a simple object $X$. The space is nonzero,
the left hand side is $\theta_X^{4m}$, and every determinant on the right hand side is a product
of $m$ twists of simple objects. Suppose that some twist is not a root of unity. Then there is a
group morphism $\varphi\colon k^\times\to\mathbb Q$ which is nonzero on it. For a simple object
$X$ for which $M=|\varphi(\theta_X)|$ is maximal, the formula gives $4mM\le3mM$, a
contradiction.
