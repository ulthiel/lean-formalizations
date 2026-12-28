# Pivotal and spherical categories

Traces of endomorphisms, and hence dimensions of objects, need an identification of every object
with its double dual. A pivotal structure provides it, and a spherical structure is one for which
every object has the same dimension as its dual. This page defines traces and dimensions, shows
that in a pivotal fusion category the dimension is a character of the Grothendieck ring with
nonzero values on simple objects, and that left and right traces agree in a spherical fusion
category. It also gives a criterion for a monoidal functor to preserve pivotal structures. The
definitions and results are those of [EGNO; Sections 4.7 and 4.8](@cite); the results on functors
are those of [ng2007higher; Section 6](@cite).

## Setting

Let $\mathcal C$ be a rigid monoidal category. As on the page [Duals](Duals.md), $X^*$ denotes
the left dual of $X$, with $\operatorname{ev}_X\colon X^*\otimes X\to\mathbf 1$ and
$\operatorname{coev}_X\colon\mathbf 1\to X\otimes X^*$.

## Pivotal structures

**Definition.** The functor $X\mapsto X^{**}$ is monoidal, with structure morphism
$X^{**}\otimes Y^{**}\to(X\otimes Y)^{**}$ the mate of the canonical isomorphism
$(X\otimes Y)^*\cong Y^*\otimes X^*$. A *pivotal structure* on $\mathcal C$ is an isomorphism of
monoidal functors $a_X\colon X\xrightarrow{\sim}X^{**}$, that is, a natural isomorphism with
$a_{X\otimes Y}=a_X\otimes a_Y$.

This is [EGNO; Definition 4.7.7](@cite).

```lean-decl
TensorCategory.doubleDualTensorHom
TensorCategory.PivotalCategory
```

## Traces and dimensions

**Definition.** For a morphism $b\colon X\to X^{**}$ let
```math
\operatorname{Tr}(b)\colon\mathbf 1\xrightarrow{\operatorname{coev}_X}X\otimes X^*
\xrightarrow{b\otimes\operatorname{id}}X^{**}\otimes X^*
\xrightarrow{\operatorname{ev}_{X^*}}\mathbf 1 .
```
Let $a$ be a pivotal structure and $f\colon X\to X$ an endomorphism. The *left trace* of $f$ is
$\operatorname{Tr}^L(f)=\operatorname{Tr}(a_Xf)$, and the *right trace* of $f$ is
```math
\operatorname{Tr}^R(f)\colon\mathbf 1\xrightarrow{\operatorname{coev}_{X^*}}X^*\otimes X^{**}
\xrightarrow{\operatorname{id}\otimes fa_X^{-1}}X^*\otimes X
\xrightarrow{\operatorname{ev}_X}\mathbf 1 .
```
The *left* and *right dimensions* of $X$ are $\operatorname{Tr}^L(\operatorname{id}_X)$ and
$\operatorname{Tr}^R(\operatorname{id}_X)$.

$\operatorname{Tr}(b)$ is the left trace of $b$ in [EGNO; Definition 4.7.1](@cite), and the
dimensions are those of [EGNO; Definition 4.7.11](@cite). $\operatorname{Tr}^L$ and
$\operatorname{Tr}^R$ are the traces `left_trace` and `right_trace` of TensorCategories.jl.

```lean-decl
TensorCategory.qtrace
TensorCategory.leftTrace
TensorCategory.rightTrace
```

## Properties of traces

**Proposition.** Let $f\colon X\to Y$ and $g\colon Y\to X$.

1. $\operatorname{Tr}^L(fg)=\operatorname{Tr}^L(gf)$ and
   $\operatorname{Tr}^R(fg)=\operatorname{Tr}^R(gf)$.
2. If $\mathcal C$ is $k$-linear over a field $k$ and $\operatorname{End}(\mathbf 1)=k$, then
   $\operatorname{Tr}^L(f\otimes g)=\operatorname{Tr}^L(f)\operatorname{Tr}^L(g)$ for
   endomorphisms $f$ and $g$.
3. If $a_{\mathbf 1}$ is the canonical isomorphism $\mathbf 1\cong\mathbf 1^{**}$, then
   $a_{X^*}=(a_X^*)^{-1}$ and $\operatorname{Tr}^R(f)=\operatorname{Tr}^L(f^*)$ for endomorphisms
   $f$. In particular, the right dimension of $X$ is the left dimension of $X^*$.

Part 1 is [EGNO; Proposition 4.7.3 (4)](@cite) for pivotal structures; see the
[comment](../Literature/EGNO.md#comment-proposition-4.7.3-4). Part 2 is
[EGNO; Proposition 4.7.3 (3)](@cite), which omits the hypothesis on $\operatorname{End}(\mathbf 1)$;
see the [correction](../Literature/EGNO.md#correction-proposition-4.7.3-3). Part 3 is
[EGNO; Exercise 4.7.9 and Proposition 4.7.3 (1)](@cite).

```lean-decl
TensorCategory.leftTrace_comp
TensorCategory.leftTrace_tensor
TensorCategory.rightTrace_eq_leftTrace_dual
```

## Pivotal functors

Functors between pivotal categories that preserve the pivotal structure preserve traces and
dimensions.

**Definition.** Let $F\colon\mathcal C\to\mathcal D$ be a monoidal functor between rigid monoidal
categories. It maps the evaluation and coevaluation of $X$ to an evaluation and a coevaluation
between $F(X)$ and $F(X^*)$, so there is a unique isomorphism
$\tilde\xi_X\colon F(X^*)\to F(X)^*$ compatible with the evaluations, the *duality
transformation* of $F$. If $\mathcal C$ and $\mathcal D$ are pivotal, $F$ is *pivotal* if
```math
\tilde\xi_{X^*}\circ F(a_X)=(\tilde\xi_X)^*\circ a_{F(X)}\qquad\text{for all }X.
```

This is [ng2007higher; Section 1](@cite).

```lean-decl
TensorCategory.dualityIso
TensorCategory.IsPivotalFunctor
```

## Monoidal functors preserve traces

**Proposition.** Let $F\colon\mathcal C\to\mathcal D$ be a monoidal functor between rigid
monoidal categories. For $b\colon X\to X^{**}$,
```math
F(\operatorname{Tr}(b))=\operatorname{Tr}\big((\tilde\xi_X^{-1})^*\circ\tilde\xi_{X^*}\circ F(b)\big),
```
where $F(\operatorname{Tr}(b))$ is read in $\operatorname{End}(\mathbf 1)$ through the unit
isomorphism of $F$. Hence pivotal functors preserve left traces.

This is [ng2007higher; Lemma 6.1](@cite).

```lean-decl
TensorCategory.map_qtrace
TensorCategory.IsPivotalFunctorAt.map_leftTrace
```

## A dimension criterion for pivotal functors

**Proposition.** Let $F\colon\mathcal C\to\mathcal D$ be an additive monoidal functor between
pivotal categories, where $\mathcal C$ is semisimple and $\mathcal D$ is linear over a field.
Suppose that for every simple object $S$ of $\mathcal C$ the object $F(S)$ has scalar
endomorphisms and nonzero left dimension, and that $F$ maps the left dimension of $S$ to that of
$F(S)$. Then $F$ is pivotal.

The argument is that of [ng2007higher; Corollary 6.2](@cite), where it is applied to the
canonical pivotal structures of pseudo-unitary categories.

```lean-decl
TensorCategory.isPivotalFunctorAt_of_leftDim
TensorCategory.isPivotalFunctorAt_of_decomp
```

*Idea of the proof.* The composite $(\tilde\xi_X^{-1})^*\circ\tilde\xi_{X^*}\circ F(a_X)$ is
natural in $X$, so it suffices to compare it with $a_{F(X)}$ on simple objects. There it is
$c\,a_{F(S)}$ for a scalar $c$, and by the trace formula $c\dim F(S)=F(\dim S)=\dim F(S)$ for
the left dimensions, so $c=1$.

## Dimensions in pivotal fusion categories

**Theorem.** Let $\mathcal C$ be a pivotal fusion category over a field $k$. Then
$\operatorname{End}(\mathbf 1)=k$; let $\dim(X)\in k$ denote the left dimension of $X$.

1. $\dim(X)\neq0$ for every simple object $X$.
2. $a_{\mathbf 1}$ is the canonical isomorphism $\mathbf 1\cong\mathbf 1^{**}$. Hence
   $a_{X^*}=(a_X^*)^{-1}$, and the right dimension of $X$ is $\dim(X^*)$.
3. $[X]\mapsto\dim(X)$ is a character of the
   [Grothendieck ring](GrothendieckRing.md#The-Grothendieck-ring-of-a-multifusion-category).
   Hence $\dim(X)$ is an algebraic integer, that is, integral over $\mathbb Z$.

Part 1 is [EGNO; Proposition 4.8.4](@cite) for the pivotal structure, part 2
[EGNO; Remark 2.4.9](@cite), and part 3 [EGNO; Proposition 4.7.12 and Corollary 4.7.13](@cite)
for fusion categories; see the comments on
[Proposition 4.8.4](../Literature/EGNO.md#comment-proposition-4.8.4),
[Remark 2.4.9](../Literature/EGNO.md#comment-remark-2.4.9) and
[Corollary 4.7.13](../Literature/EGNO.md#comment-corollary-4.7.13).

```lean-decl
TensorCategory.leftDim_ne_zero
TensorCategory.pivot_unit
TensorCategory.dimHom
```

## Spherical structures

**Definition.** Let $\mathcal C$ be a pivotal fusion category over a field $k$. The pivotal
structure is *spherical* if $\dim(X)=\dim(X^*)$ for all objects $X$.

**Theorem.** In a spherical fusion category,
$\operatorname{Tr}^L(f)=\operatorname{Tr}^R(f)$ for every endomorphism $f$.

These are [EGNO; Definition 4.7.14 and Theorem 4.7.15](@cite).

```lean-decl
TensorCategory.IsSpherical
TensorCategory.leftTrace_eq_rightTrace
```

## The pivotal category of vector spaces

**Proposition.** The canonical isomorphisms $X\to X^{**}$ form a pivotal structure on the
category of finite-dimensional vector spaces over $k$. It is spherical, and
$\dim(X)=\dim_kX\cdot1_k$.

The pivotal structure is that of [EGNO; Example 4.7.10](@cite).

```lean-decl
TensorCategory.Vec.pivotIso
TensorCategory.Vec.dim_eq
TensorCategory.Vec.isSpherical
```
