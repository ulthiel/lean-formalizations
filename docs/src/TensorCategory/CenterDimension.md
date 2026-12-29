# The dimension of the center

This page carries out the dimension of the [Drinfeld center](Center.md): for a spherical fusion
category $\mathcal C$ with $\dim(\mathcal C)\neq0$, $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$
[bruguieres2013center; Theorem 2.1](@cite), [maurer2024computing; Theorem 2.1](@cite). If
$\mathcal Z(\mathcal C)$ is split, this follows from the formula $\sum\dim(X)\dim(X^*)$ over the
simple objects and the induction functor. In general $\mathcal Z(\mathcal C)$ need not be split,
and its dimension is defined through a coend [bruguieres2013center; Section 3D](@cite); this case
is reduced to the split one by [scalar extension](ScalarExtension.md).

## Setting

Let $\mathcal C$ be a pivotal fusion category over a field $k$ with $\dim(\mathcal C)\neq0$ and
simple objects $X_1,\dots,X_n$ up to isomorphism. Write $d^*(X)=\dim(X^*)$ for the right dimension
of an object $X$, and let $F$ and $I$ be the forgetful and the
[induction functor](CenterInduction.md). By
[semisimplicity of the center](CenterSemisimple.md#Semisimplicity) and the
[pivotal structure of the center](Center.md#The-pivotal-structure-of-the-center),
$\mathcal Z(\mathcal C)$ is a semisimple pivotal category, and dimensions in
$\mathcal Z(\mathcal C)$ are computed in $\mathcal C$.

## The dimension of a split center

**Theorem.** If $\mathcal Z(\mathcal C)$ is split, then
$\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$. For every algebraically closed field
$K\supseteq k$, $\dim(\mathcal Z(\mathcal C\boxtimes K))=\dim(\mathcal C)^2$.

The first claim is [bruguieres2013center; Theorem 2.1](@cite) and
[maurer2024computing; Theorem 2.1](@cite) for a split center; the proof is our own.

```lean-decl
TensorCategory.Center.globalDim_center
TensorCategory.Center.globalDim_center_scalarExt
```

*Idea of the proof.* Let $X_i$ and $R$ run through the simple objects of $\mathcal C$ and of
$\mathcal Z(\mathcal C)$, and let $[A:B]$ be the multiplicity of $B$ in $A$. By the adjunction
$\operatorname{Hom}(R,I(X_i))\cong\operatorname{Hom}(F(R),X_i)$ and semisimplicity, the
multiplicity of $R$ in $I(X_i)$ is that of $X_i$ in $F(R)$. Hence
```math
\dim(\mathcal Z(\mathcal C))=\sum_R\dim(R)\,d^*(R)
=\sum_i\dim(X_i)\sum_R[I(X_i):R]\,d^*(R)=\sum_i\dim(X_i)\,d^*(I(X_i)).
```
Since $I(X_i)=\bigoplus_jX_j\otimes X_i\otimes X_j^*$, its right dimension is
$\sum_jd^*(X_j)\,d^*(X_i)\dim(X_j)=\dim(\mathcal C)\,d^*(X_i)$, and the sum is
$\dim(\mathcal C)\sum_i\dim(X_i)\,d^*(X_i)=\dim(\mathcal C)^2$. For the second claim,
$\mathcal C\boxtimes K$ is a pivotal fusion category with the same dimension, and its center is
split.

## The coend of a rigid category

The dimension of a category that is not split is defined through its coend.

**Definition.** The *coend* of a rigid category $\mathcal D$ is the coend of the functor
$(X,Y)\mapsto X^*\otimes Y$: an object $C$ with morphisms $\iota_X\colon X^*\otimes X\to C$ such
that $(f^*\otimes1)\iota_X=(1\otimes f)\iota_Y$ for every $f\colon X\to Y$, universal with this
property. If $\mathcal D$ is pivotal and has a coend, its *dimension* is
$\dim(\mathcal D)=\dim(C)$.

This is [bruguieres2013center; Sections 3C and 3D](@cite) and
[maurer2024computing; Equation (2.3)](@cite).

**Proposition.** Let $\mathcal D$ be a semisimple rigid category with finitely many simple
objects $X_i$ and finite-dimensional morphism spaces, for instance a weak fusion category.

1. $\bigoplus_iX_i^*\otimes_{\operatorname{End}(X_i)}X_i$ is a coend of $\mathcal D$. Here
   $X_i^*\otimes_{\operatorname{End}(X_i)}X_i$ is the cokernel of the relations
   $b^*\otimes1-1\otimes b$ on $X_i^*\otimes X_i$, for $b$ in a basis of
   $\operatorname{End}(X_i)$. If $\mathcal D$ is split, the coend is
   $\bigoplus_iX_i^*\otimes X_i$, and the dimension is $\sum_i\dim(X_i)\dim(X_i^*)$.
2. For a field extension $K/k$ with $\mathcal D\boxtimes K$ abelian, for instance $k$ perfect,
   the image of the coend of $\mathcal D$ is a coend of $\mathcal D\boxtimes K$. Hence the
   dimension of $\mathcal D\boxtimes K$ is the image of that of $\mathcal D$.

For split $\mathcal D$, part 1 is [maurer2024computing; Equations (2.2) and (2.4)](@cite) with the coend
of $(X,Y)\mapsto X^*\otimes Y$; see the [comment](../Literature/maurer2024computing.md#comment-equation-2.2).

```lean-decl
TensorCategory.coendDim
TensorCategory.Weak.isColimitCowedge
TensorCategory.ScalarExt.coendDim_scalarExt
```

*Idea of the proof.* The structure morphism at an object $X$ is $\sum_{i,a}(v_a^*\otimes u_a)$
followed by the projection to the summand $i$, for dual bases $v_a\colon X_i\to X$,
$u_a\colon X\to X_i$ from a decomposition of $X$. It satisfies the coend condition because the
relations make $(v,u)\mapsto v^*\otimes u$ balanced over $\operatorname{End}(X_i)$. A cowedge
$(E,\kappa)$ factors through the coend by the maps induced by $\kappa_{X_i}$, which kill the
relations. For part 2, the projections onto $X_i^*\otimes_{\operatorname{End}(X_i)}X_i$ split in
$\mathcal D$, and the complement of the splitting factors through the relations, which every
cowedge of $\mathcal D\boxtimes K$ kills.

## The dimension of the center via the coend

**Theorem.** Let $\mathcal C$ be a spherical fusion category over a perfect field with
$\dim(\mathcal C)\neq0$. Then $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$, with the
dimension defined by the coend.

This is [bruguieres2013center; Theorem 2.1](@cite) and [maurer2024computing; Theorem 2.1](@cite)
over a perfect field.

```lean-decl
TensorCategory.coendDim_center
```

*Idea of the proof.* Let $K$ be an algebraic closure of $k$. By part 2 of the proposition,
$\dim(\mathcal Z(\mathcal C))$ maps to $\dim(\mathcal Z(\mathcal C)\boxtimes K)$. This category
is split, and by part 1 its dimension is $\sum\dim(R)\dim(R^*)$ over its simple objects. The
equivalence
$\mathcal Z(\mathcal C)\boxtimes K\simeq\mathcal Z(\mathcal C\boxtimes K)$ of
[scalar extension](ScalarExtension.md) preserves dimensions of objects, so this is
$\dim(\mathcal Z(\mathcal C\boxtimes K))=\dim(\mathcal C)^2$ by the theorem on split centers.
