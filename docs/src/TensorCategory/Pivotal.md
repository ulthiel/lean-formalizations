# Pivotal and spherical categories

Traces of endomorphisms, and hence dimensions of objects, need an identification of every object
with its double dual. A pivotal structure provides it, and a spherical structure is one for which
every object has the same dimension as its dual.

Let $\mathcal C$ be a rigid monoidal category. As in [Duals](Duals.md), $X^*$ denotes the left
dual of $X$, with $\operatorname{ev}_X\colon X^*\otimes X\to\mathbf 1$ and
$\operatorname{coev}_X\colon\mathbf 1\to X\otimes X^*$.

## Pivotal structures

The functor $X\mapsto X^{**}$ is monoidal. Its structure morphism
$X^{**}\otimes Y^{**}\to(X\otimes Y)^{**}$ is the mate of the canonical isomorphism
$(X\otimes Y)^*\cong Y^*\otimes X^*$.

A *pivotal structure* on $\mathcal C$ is an isomorphism of monoidal functors
$a_X\colon X\xrightarrow{\sim}X^{**}$, that is, a natural isomorphism with
$a_{X\otimes Y}=a_X\otimes a_Y$ [EGNO; Definition 4.7.7](@cite).

```lean-decl
TensorCategory.doubleDualTensorHom
TensorCategory.PivotalCategory
```

## Traces and dimensions

For a morphism $b\colon X\to X^{**}$ let
```math
\operatorname{Tr}(b)\colon\mathbf 1\xrightarrow{\operatorname{coev}_X}X\otimes X^*
\xrightarrow{b\otimes\operatorname{id}}X^{**}\otimes X^*
\xrightarrow{\operatorname{ev}_{X^*}}\mathbf 1,
```
the left trace of $b$ in [EGNO; Definition 4.7.1](@cite). Let $a$ be a pivotal structure and
$f\colon X\to X$ an endomorphism. The *left trace* of $f$ is
$\operatorname{Tr}^L(f)=\operatorname{Tr}(a_Xf)$. The *right trace* of $f$ is
```math
\operatorname{Tr}^R(f)\colon\mathbf 1\xrightarrow{\operatorname{coev}_{X^*}}X^*\otimes X^{**}
\xrightarrow{\operatorname{id}\otimes fa_X^{-1}}X^*\otimes X
\xrightarrow{\operatorname{ev}_X}\mathbf 1 .
```
These are the traces `left_trace` and `right_trace` of TensorCategories.jl. The *left* and
*right dimensions* of $X$ are $\operatorname{Tr}^L(\operatorname{id}_X)$ and
$\operatorname{Tr}^R(\operatorname{id}_X)$ [EGNO; Definition 4.7.11](@cite).

```lean-decl
TensorCategory.qtrace
TensorCategory.leftTrace
TensorCategory.rightTrace
TensorCategory.leftDim
TensorCategory.rightDim
```

**Proposition.** Let $f\colon X\to Y$ and $g\colon Y\to X$.

1. $\operatorname{Tr}^L(fg)=\operatorname{Tr}^L(gf)$ and
   $\operatorname{Tr}^R(fg)=\operatorname{Tr}^R(gf)$ [EGNO; Proposition 4.7.3(4)](@cite).
2. If $\mathcal C$ is $k$-linear and $\operatorname{End}(\mathbf 1)=k$, then
   $\operatorname{Tr}^L(f\otimes g)=\operatorname{Tr}^L(f)\operatorname{Tr}^L(g)$ for
   endomorphisms $f$, $g$ [EGNO; Proposition 4.7.3(3)](@cite), corrected (see the
   [correction](../Literature/EGNO.md#correction-proposition-4.7.3-3)).
3. If $a_{\mathbf 1}$ is the canonical isomorphism $\mathbf 1\cong\mathbf 1^{**}$, then
   $a_{X^*}=(a_X^*)^{-1}$ [EGNO; Exercise 4.7.9](@cite), and
   $\operatorname{Tr}^R(f)=\operatorname{Tr}^L(f^*)$ [EGNO; Proposition 4.7.3(1)](@cite).
   In particular, the right dimension of $X$ is the left dimension of $X^*$.

```lean-decl
TensorCategory.leftTrace_comp
TensorCategory.rightTrace_comp
TensorCategory.leftTrace_tensor
TensorCategory.pivot_dual
TensorCategory.rightTrace_eq_leftTrace_dual
```

## Pivotal functors

Let $F\colon\mathcal C\to\mathcal D$ be a monoidal functor between rigid monoidal categories. It
maps the evaluation and coevaluation of $X$ to an evaluation and a coevaluation between $F(X)$ and
$F(X^*)$, so there is a unique isomorphism $\tilde\xi_X\colon F(X^*)\to F(X)^*$ compatible with
the evaluations. It is natural in $X$ and is called the duality transformation of $F$
[ng2007higher; Section 1](@cite). If $\mathcal C$ and $\mathcal D$ are pivotal, $F$ *preserves the
pivotal structure*, or is *pivotal*, if

$$\tilde\xi_{X^*}\circ F(a_X)=(\tilde\xi_X)^*\circ a_{F(X)}\qquad\text{for all }X.$$

**Proposition.** Every monoidal functor $F$ preserves traces up to the duality transformation:
for $b\colon X\to X^{**}$,

$$F(\operatorname{Tr}(b))=\operatorname{Tr}\big((\tilde\xi_X^{-1})^*\circ\tilde\xi_{X^*}\circ F(b)\big),$$

where $F(\operatorname{Tr}(b))$ is read in $\operatorname{End}(\mathbf 1)$ through the unit
isomorphism of $F$ [ng2007higher; Lemma 6.1](@cite). Hence pivotal functors preserve left traces.

**Proposition.** Let $\mathcal C$ and $\mathcal D$ be pivotal, and let $\mathcal D$ be linear over
a field. Let $F$ be additive and $\mathcal C$ semisimple. If for every simple object $S$ the object
$F(S)$ has scalar endomorphisms and nonzero left dimension, and $F$ maps the left dimension of $S$
to that of $F(S)$, then $F$ is pivotal.

The composite $(\tilde\xi_X^{-1})^*\circ\tilde\xi_{X^*}\circ F(a_X)$ is natural in $X$, so it
suffices to compare it with $a_{F(X)}$ on simple objects. There it is $c\,a_{F(S)}$ for a scalar
$c$, and by the trace formula $c\dim F(S)=F(\dim S)=\dim F(S)$ for the left dimensions, so
$c=1$. This is the argument of [ng2007higher; Corollary 6.2](@cite), where it is applied to the
canonical pivotal structures of pseudo-unitary categories.

```lean-decl
TensorCategory.dualityIso
TensorCategory.IsPivotalFunctor
TensorCategory.map_qtrace
TensorCategory.IsPivotalFunctorAt.map_leftTrace
TensorCategory.isPivotalFunctorAt_of_leftDim
TensorCategory.isPivotalFunctorAt_of_decomp
```

## Pivotal fusion categories

Let $\mathcal C$ be a pivotal fusion category over a field $k$. Then
$\operatorname{End}(\mathbf 1)=k$, and $\dim(X)\in k$ denotes the left dimension of $X$.

**Theorem.**

1. $\dim(X)\neq0$ for every simple object $X$ [EGNO; Proposition 4.8.4](@cite).
2. $a_{\mathbf 1}$ is the canonical isomorphism $\mathbf 1\cong\mathbf 1^{**}$
   [EGNO; Remark 2.4.9](@cite). Hence
   $a_{X^*}=(a_X^*)^{-1}$, and the right dimension of $X$ is $\dim(X^*)$.
3. $[X]\mapsto\dim(X)$ is a character of the Grothendieck ring
   [EGNO; Proposition 4.7.12](@cite). Hence $\dim(X)$ is an algebraic integer, that is,
   integral over $\mathbb Z$ [EGNO; Corollary 4.7.13](@cite).

```lean-decl
TensorCategory.leftDim_ne_zero
TensorCategory.pivot_unit
TensorCategory.dim
TensorCategory.dimHom
TensorCategory.isIntegral_dim
```

## Spherical structures

Let $\mathcal C$ be a pivotal fusion category over a field $k$. The pivotal structure is
*spherical* if $\dim(X)=\dim(X^*)$ for all objects $X$ [EGNO; Definition 4.7.14](@cite).

**Theorem.** In a spherical fusion category,
$\operatorname{Tr}^L(f)=\operatorname{Tr}^R(f)$ for every endomorphism $f$
[EGNO; Theorem 4.7.15](@cite).

```lean-decl
TensorCategory.IsSpherical
TensorCategory.leftTrace_eq_rightTrace
```

## Example: vector spaces

The canonical isomorphisms $X\to X^{**}$ form a pivotal structure on the category of
finite-dimensional vector spaces over $k$ [EGNO; Example 4.7.10](@cite). It is spherical, and
$\dim(X)=\dim_kX\cdot1_k$.

```lean-decl
TensorCategory.Vec.pivotIso
TensorCategory.Vec.dim_eq
TensorCategory.Vec.isSpherical
```

