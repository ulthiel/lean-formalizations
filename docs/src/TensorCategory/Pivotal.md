# Pivotal and spherical categories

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

```result
source: EGNO
item: Definition 4.7.7
status: formalized

Pivotal structures.
```

```lean-decl
TensorCategory.doubleDualTensorHom
TensorCategory.PivotalCategory
```

## Traces and dimensions

Let $a$ be a pivotal structure and $f\colon X\to X$ an endomorphism. The *left trace* of $f$ is
```math
\operatorname{Tr}^L(f)\colon\mathbf 1\xrightarrow{\operatorname{coev}_X}X\otimes X^*
\xrightarrow{a_Xf\otimes\operatorname{id}}X^{**}\otimes X^*
\xrightarrow{\operatorname{ev}_{X^*}}\mathbf 1,
```
which is $\operatorname{Tr}^L(a_Xf)$ in the notation of [EGNO; Definition 4.7.1](@cite). The
*right trace* of $f$ is
```math
\operatorname{Tr}^R(f)\colon\mathbf 1\xrightarrow{\operatorname{coev}_{X^*}}X^*\otimes X^{**}
\xrightarrow{\operatorname{id}\otimes fa_X^{-1}}X^*\otimes X
\xrightarrow{\operatorname{ev}_X}\mathbf 1 .
```
These are the traces `left_trace` and `right_trace` of TensorCategories.jl. The *left* and
*right dimensions* of $X$ are $\operatorname{Tr}^L(\operatorname{id}_X)$ and
$\operatorname{Tr}^R(\operatorname{id}_X)$ [EGNO; Definition 4.7.11](@cite).

```result
source: EGNO
item: Definition 4.7.1
status: formalized

Left and right traces.
```

```lean-decl
TensorCategory.qtrace
TensorCategory.leftTrace
TensorCategory.rightTrace
```

```result
source: EGNO
item: Definition 4.7.11
status: formalized

Left and right dimensions.
```

```lean-decl
TensorCategory.leftDim
TensorCategory.rightDim
```

**Proposition.** Let $f\colon X\to Y$ and $g\colon Y\to X$.

1. $\operatorname{Tr}^L(fg)=\operatorname{Tr}^L(gf)$ and
   $\operatorname{Tr}^R(fg)=\operatorname{Tr}^R(gf)$ [EGNO; Proposition 4.7.3(4)](@cite).
2. If $\mathcal C$ is $k$-linear and $\operatorname{End}(\mathbf 1)=k$, then
   $\operatorname{Tr}^L(f\otimes g)=\operatorname{Tr}^L(f)\operatorname{Tr}^L(g)$ for
   endomorphisms $f$, $g$ [EGNO; Proposition 4.7.3(3)](@cite).
3. If $a_{\mathbf 1}$ is the canonical isomorphism $\mathbf 1\cong\mathbf 1^{**}$, then
   $a_{X^*}=(a_X^*)^{-1}$ [EGNO; Exercise 4.7.9](@cite), and
   $\operatorname{Tr}^R(f)=\operatorname{Tr}^L(f^*)$ [EGNO; Proposition 4.7.3(1)](@cite).
   In particular, the right dimension of $X$ is the left dimension of $X^*$.

```result
source: EGNO
item: Proposition 4.7.3 (1), (4)
status: formalized with changes
sort: 4.7.3

Cyclicity of traces, and $\operatorname{Tr}^R(f)=\operatorname{Tr}^L(f^*)$, for traces with respect
to a pivotal structure.
```

```lean-decl
TensorCategory.leftTrace_comp
TensorCategory.rightTrace_comp
TensorCategory.rightTrace_eq_leftTrace_dual
TensorCategory.rightDim_eq_leftDim_dual
```

```result
source: EGNO
item: Proposition 4.7.3 (3)
status: formalized with correction
sort: 4.7.3

Multiplicativity of traces.
```

```lean-decl
TensorCategory.leftTrace_tensor
```

```result
source: EGNO
item: Exercise 4.7.9
status: formalized

$a_{X^*}=(a_X^*)^{-1}$ if $a_{\mathbf 1}$ is canonical.
```

```lean-decl
TensorCategory.pivot_dual
```

```correction
source: EGNO
item: Proposition 4.7.3 (3)
status: formalized

EGNO state the multiplicativity of traces in every rigid monoidal category. It needs
$\operatorname{End}(\mathbf 1)=k$. In a multifusion category with
$\operatorname{End}(\mathbf 1)=k^n$, the trace of $g$ remains inside the loop of $f$. For instance,
if $X\in\mathcal C_{ij}$ and $Y\in\mathcal C_{jk}$ with $i\ne j$, then
$\operatorname{Tr}^L(\operatorname{id}_X)\operatorname{Tr}^L(\operatorname{id}_Y)=0$, while
$\operatorname{Tr}^L(\operatorname{id}_{X\otimes Y})$ need not vanish. If
$\operatorname{End}(\mathbf 1)=k$, the statement holds; this is part 2 of the proposition on traces.
```

## Pivotal functors

Let $F\colon\mathcal C\to\mathcal D$ be a monoidal functor between rigid monoidal categories. It
maps the evaluation and coevaluation of $X$ to an evaluation and a coevaluation between $F(X)$ and
$F(X^*)$, so there is a unique isomorphism $\tilde\xi_X\colon F(X^*)\to F(X)^*$ compatible with
the evaluations. It is natural in $X$ and is called the duality transformation of $F$
[ng2007higher; Section 1](@cite). If $\mathcal C$ and $\mathcal D$ are pivotal, $F$ *preserves the
pivotal structure*, or is *pivotal*, if

$$\tilde\xi_{X^*}\circ F(a_X)=(\tilde\xi_X)^*\circ a_{F(X)}\qquad\text{for all }X.$$

Every monoidal functor preserves traces up to the duality transformation: for
$b\colon X\to X^{**}$,

$$F(\operatorname{Tr}(b))=\operatorname{Tr}\big((\tilde\xi_X^{-1})^*\circ\tilde\xi_{X^*}\circ F(b)\big),$$

where $F(\operatorname{Tr}(b))$ is read in $\operatorname{End}(\mathbf 1)$ through the unit
isomorphism of $F$ [ng2007higher; Lemma 6.1](@cite). Hence pivotal functors preserve left traces.

Conversely, let $F$ be additive and let $\mathcal C$ be semisimple. If for every simple object $S$
the object $F(S)$ has scalar endomorphisms and nonzero dimension, and $F(\dim S)=\dim F(S)$, then
$F$ is pivotal. The composite $(\tilde\xi_X^{-1})^*\circ\tilde\xi_{X^*}\circ F(a_X)$ is natural in
$X$, so it suffices to compare it with $a_{F(X)}$ on simple objects. There it is
$c\,a_{F(S)}$ for a scalar $c$, and by the trace formula $c\dim F(S)=F(\dim S)=\dim F(S)$, so
$c=1$. This is the argument of [ng2007higher; Corollary 6.2](@cite), where it is applied to the
canonical pivotal structures of pseudo-unitary categories.

```result
source: ng2007higher
item: Section 1
status: formalized

The duality transformation of a monoidal functor, and monoidal functors preserving the pivotal structure.
```

```lean-decl
TensorCategory.mapExactPairing
TensorCategory.dualityIso
TensorCategory.IsPivotalFunctor
```

```result
source: ng2007higher
item: Lemma 6.1
status: formalized

Monoidal functors preserve traces up to the duality transformation.
```

```lean-decl
TensorCategory.map_qtrace
TensorCategory.IsPivotalFunctorAt.map_leftTrace
```

```lean-decl
TensorCategory.isPivotalFunctorAt_of_leftDim
TensorCategory.isPivotalFunctorAt_of_decomp
```

## Pivotal fusion categories

Let $\mathcal C$ be a pivotal fusion category over a field $k$. Then
$\operatorname{End}(\mathbf 1)=k$, and $\dim(X)\in k$ denotes the left dimension of $X$.

**Theorem.**

1. $\dim(X)\neq0$ for every simple object $X$ [EGNO; Proposition 4.8.4](@cite).
2. $a_{\mathbf 1}$ is the canonical isomorphism $\mathbf 1\cong\mathbf 1^{**}$. Hence
   $a_{X^*}=(a_X^*)^{-1}$, and the right dimension of $X$ is $\dim(X^*)$.
3. $[X]\mapsto\dim(X)$ is a character of the Grothendieck ring
   [EGNO; Proposition 4.7.12](@cite). Hence $\dim(X)$ is an algebraic integer, that is,
   integral over $\mathbb Z$ [EGNO; Corollary 4.7.13](@cite).

```result
source: EGNO
item: Proposition 4.8.4
status: formalized with changes

$\dim(X)\neq0$ for simple $X$, for pivotal fusion categories.
```

```lean-decl
TensorCategory.leftDim_ne_zero
```

```lean-decl
TensorCategory.pivot_unit
```

```result
source: EGNO
item: Proposition 4.7.12
status: formalized with changes

The dimension is a character of the Grothendieck ring, for pivotal fusion categories.
```

```lean-decl
TensorCategory.dim
TensorCategory.dim_tensor
TensorCategory.dim_unit
TensorCategory.dimHom
TensorCategory.dimHom_toElem
```

```result
source: EGNO
item: Corollary 4.7.13
status: formalized with changes

Dimensions are algebraic integers, for pivotal fusion categories.
```

```lean-decl
TensorCategory.isIntegral_dim
```

!!! note "Differences to EGNO"
    EGNO assume that $k$ is algebraically closed in Section 4.8. We only assume that
    $\mathcal C$ is split. By [EGNO; Remark 2.4.9](@cite), $a_{\mathbf 1}$ is always the
    canonical isomorphism; we prove this only for fusion categories, from the fact that
    $\dim(\mathbf 1)$ is a nonzero idempotent of $k$.

## Spherical structures

Let $\mathcal C$ be a pivotal fusion category over a field $k$. The pivotal structure is
*spherical* if $\dim(X)=\dim(X^*)$ for all objects $X$ [EGNO; Definition 4.7.14](@cite).

**Theorem.** In a spherical fusion category,
$\operatorname{Tr}^L(f)=\operatorname{Tr}^R(f)$ for every endomorphism $f$
[EGNO; Theorem 4.7.15](@cite).

```result
source: EGNO
item: Definition 4.7.14
status: formalized

Spherical structures.
```

```lean-decl
TensorCategory.IsSpherical
```

```result
source: EGNO
item: Theorem 4.7.15
status: formalized with changes

In a spherical category left and right traces agree, for fusion categories.
```

```lean-decl
TensorCategory.leftTrace_eq_rightTrace
```

!!! note "Difference to EGNO"
    EGNO prove Theorem 4.7.15 for all tensor categories, using the socle filtration; we only
    treat fusion categories.

## Example: vector spaces

The canonical isomorphisms $X\to X^{**}$ form a pivotal structure on the category of
finite-dimensional vector spaces over $k$ [EGNO; Example 4.7.10](@cite). It is spherical, and
$\dim(X)=\dim_kX\cdot1_k$.

```result
source: EGNO
item: Example 4.7.10
status: formalized

The canonical pivotal structure on finite-dimensional vector spaces.
```

```lean-decl
TensorCategory.Vec.rightAdjointMate_eq
TensorCategory.Vec.pivotIso
```

```lean-decl
TensorCategory.Vec.dim_eq
TensorCategory.Vec.isSpherical
```
