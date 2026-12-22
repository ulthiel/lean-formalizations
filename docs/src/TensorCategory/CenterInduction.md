```result
source: EGNO
item: Proposition 9.2.2
status: formalized
lean: TensorCategory.Induction.induced

$F(I(V))=\bigoplus_j(X_j\otimes V)\otimes X_j^*$.
```

```result
source: maurer2024computing
item: (4.3)
status: formalized
lean: TensorCategory.Induction.halfBraiding
lean: TensorCategory.Induction.induced_halfBraiding_component
lean: TensorCategory.Decomp.sum_bilin_eq

The half-braiding of $I(V)$.
```

# The induction functor

Let $\mathcal C$ be a fusion category over a field $k$. The forgetful functor
$F\colon\mathcal Z(\mathcal C)\to\mathcal C$ has a right adjoint $I$, the induction functor
[EGNO; Section 9.2](@cite), with
```math
F(I(V))=\bigoplus_j(X_j\otimes V)\otimes X_j^*
```
[EGNO; Proposition 9.2.2](@cite). We define $I(V)$ with the half-braiding of
[maurer2024computing; (4.3)](@cite): its component from the summand $i$ to the summand $j$ at $W$ is
$\sum(f\otimes\operatorname{id}_V)\otimes g$, where $f$ runs through a basis of
$\operatorname{Hom}(X_i,W\otimes X_j)$ and $g$ corresponds to the dual basis of
$\operatorname{Hom}(W\otimes X_j,X_i)$ under
$\operatorname{Hom}(W\otimes X_j,X_i)\cong\operatorname{Hom}(X_i^*\otimes W,X_j^*)$. The sum does not
depend on the bases, and the bases may come from any decomposition of $W\otimes X_j$ into simple
objects.

```lean-decl
TensorCategory.Decomp.sum_bilin_eq
TensorCategory.Induction.halfBraiding
TensorCategory.Induction.induced
TensorCategory.Induction.induced_halfBraiding_component
```

```result
source: EGNO
item: Section 9.2
status: formalized
lean: TensorCategory.Induction.inductionFunctor
lean: TensorCategory.Induction.adjEquiv
lean: TensorCategory.Induction.adjunction
lean: TensorCategory.Induction.adjunction_homEquiv_symm_apply

The induction functor $I$ is right adjoint to the forgetful functor $F$.
```

**Theorem.** $I$ is a functor, and it is right adjoint to $F$ [EGNO; Section 9.2](@cite). For an
object $(Z,\gamma)$ of $\mathcal Z(\mathcal C)$, the bijection
$\operatorname{Hom}_{\mathcal C}(Z,V)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,I(V))$ sends $p$
to the morphism with components
$Z\to X_j\otimes X_j^*\otimes Z\to X_j\otimes Z\otimes X_j^*\to X_j\otimes V\otimes X_j^*$, built
from the coevaluation, $\gamma_{X_j^*}^{-1}$ and $p$. Its inverse takes the component at the summand
of $\mathbf 1$.

```lean-decl
TensorCategory.Induction.inductionFunctor
TensorCategory.Induction.adjEquiv
TensorCategory.Induction.adjunction
TensorCategory.Induction.adjunction_homEquiv_symm_apply
```

The main point is that a morphism $Z\to I(V)$ in $\mathcal Z(\mathcal C)$ is determined by its
component at $\mathbf 1$. This follows from the half-braiding at $X_j$: its component from the summand
$j$ to the summand $\mathbf 1$ is, up to isomorphisms, the evaluation of $X_j$.

```lean-decl
TensorCategory.Induction.eq_zero_of_unit_component
```

```result
source: maurer2024computing
item: Lemma 4.2
status: formalized
lean: TensorCategory.Induction.exists_mono_induced

Every simple object of $\mathcal Z(\mathcal C)$ is a subobject of some $I(X_i)$.
```

**Theorem.** Every simple object of $\mathcal Z(\mathcal C)$ is a subobject of $I(X_i)$ for some
$i$ [maurer2024computing; Lemma 4.2](@cite).

```lean-decl
TensorCategory.Induction.exists_mono_induced
```

For a simple object $Z$, the object $F(Z)$ has a simple quotient $X_i$, and the adjunction turns
$F(Z)\to X_i$ into a nonzero morphism $Z\to I(X_i)$, which is a monomorphism since $Z$ is simple.

```result
source: maurer2024computing
item: Theorem 2.1
sort: 2.1.1
status: formalized
lean: TensorCategory.Induction.hasFinitelyManySimples_center
lean: TensorCategory.Induction.isWeakFusion_center

$\mathcal Z(\mathcal C)$ is a weak fusion category.
```

**Theorem.** If $\mathcal Z(\mathcal C)$ is semisimple, it has only finitely many simple objects up
to isomorphism: every simple object is a summand of some $I(X_i)$. Hence, if $\mathcal C$ is a
pivotal fusion category with $\dim(\mathcal C)\neq0$, then $\mathcal Z(\mathcal C)$ is a weak
fusion category [maurer2024computing; Theorem 2.1](@cite), [bruguieres2013center; Corollary 2.3](@cite).

```lean-decl
TensorCategory.Induction.hasFinitelyManySimples_center
TensorCategory.Induction.isWeakFusion_center
```

```result
source: bruguieres2013center
item: Theorem 2.1
sort: 2.1.1
status: formalized with changes
lean: TensorCategory.Induction.res
lean: TensorCategory.Induction.res_bijective
lean: TensorCategory.Induction.adjunctionLeft
lean: TensorCategory.Induction.adjunctionLeft_homEquiv_apply

The forgetful functor $\mathcal Z(\mathcal C)\to\mathcal C$ has a left adjoint. Formalized over a
field instead of a commutative ring, for pivotal $\mathcal C$ with $\dim(\mathcal C)\neq0$.
```

**Theorem.** Let $\mathcal C$ be a pivotal fusion category with $\dim(\mathcal C)\neq0$. Then
$I$ is also left adjoint to $F$ [bruguieres2013center; Theorem 2.1](@cite). The bijection
$\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Y)\to\operatorname{Hom}_{\mathcal C}(V,F(Y))$
restricts a morphism to the summand of $\mathbf 1$.

```lean-decl
TensorCategory.Induction.res
TensorCategory.Induction.res_bijective
TensorCategory.Induction.adjunctionLeft
TensorCategory.Induction.adjunctionLeft_homEquiv_apply
```

A morphism $I(V)\to Y$ in $\mathcal Z(\mathcal C)$ is determined by its restriction to the summand
of $\mathbf 1$. This follows from the half-braiding at the left dual ${}^*X_j$. Since
$\operatorname{Hom}(\mathbf 1,{}^*X_j\otimes X_l)$ is one-dimensional for $l=j$ and zero otherwise,
its component from the summand of $\mathbf 1$ to the summand $j$ is a single term
$(f\otimes\operatorname{id}_V)\otimes g$, with $f$ the coevaluation of ${}^*X_j$, and its
components to the other summands vanish. Hence the restriction is injective. Both
sides have the same dimension, since $\mathcal C$ and $\mathcal Z(\mathcal C)$ are semisimple and
$\dim\operatorname{Hom}(A,B)=\dim\operatorname{Hom}(B,A)$ in a semisimple category:
```math
\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Y)
=\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Y,I(V))
=\dim\operatorname{Hom}_{\mathcal C}(F(Y),V)
=\dim\operatorname{Hom}_{\mathcal C}(V,F(Y)).
```

```lean-decl
TensorCategory.Induction.eq_zero_of_unit_component_left
TensorCategory.finrank_hom_symm
```

!!! note "Comparison with the literature"
    [EGNO; Section 9.2](@citet) define $I$ as a right adjoint and do not write down its
    half-braiding. [maurer2024computing; Section 4.1](@citet) use $I$ as a two-sided adjoint and give
    the other adjunction. The half-braidings of EGNO are inverse to ours.
    [bruguieres2013center; Theorem 2.1](@citet) show that $I$ is left adjoint to $F$ for every
    pivotal fusion category, and [maurer2024computing; (4.4)](@citet) give the bijection
    $\operatorname{Hom}_{\mathcal C}(V,F(Y))\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Y)$
    explicitly, with weights $\dim_R(X_i)$. Our proof of the adjunction does not use this formula;
    the formula is proved in the next subsection. Our proof needs the semisimplicity of
    $\mathcal Z(\mathcal C)$, hence the assumption $\dim(\mathcal C)\neq0$.

```correction
source: maurer2024computing
item: Inverses after (4.4) and (4.6)
status: formalized

The paper gives the inverses of the bijections (4.4) and (4.6) as $g\mapsto p_1\circ g$ and
$g\mapsto\iota_1\circ g$. The projection $p_1$ and the inclusion $\iota_1$ are interchanged: the
inverse of (4.4) restricts a morphism $I(V)\to Y$ to the summand of $\mathbf 1$, and the inverse of
(4.6) takes the component of a morphism $Z\to I(V)$ at this summand, as in the theorems on the
induction functor.
```

## Explicit formulas for the adjunctions

Let $\iota_i$ and $p_i$ be the inclusion and projection of the summand $(X_i\otimes V)\otimes X_i^*$
of $F(I(V))$, let $X_1=\mathbf 1$, so that $p_1$ is the projection onto the summand of $\mathbf 1$,
identified with $V$, and let $(Z,\gamma)$ be an object of $\mathcal Z(\mathcal C)$. For $f\colon Z\to V$ let
```math
\sigma_i(f)\colon Z\to Z\otimes(X_i\otimes X_i^*)\to(Z\otimes X_i)\otimes X_i^*
\to(X_i\otimes Z)\otimes X_i^*\to(X_i\otimes V)\otimes X_i^*
```
be built from the coevaluation of $X_i$, the associator, $\gamma_{X_i}$ and $f$. If $\mathcal C$ is
pivotal, for $f\colon V\to Z$ let
```math
\varphi_i(f)\colon(X_i\otimes V)\otimes X_i^*\to(X_i\otimes Z)\otimes X_i^*
\to(Z\otimes X_i)\otimes X_i^*\to Z\otimes(X_i\otimes X_i^*)\to Z
```
be built from $f$, $\gamma_{X_i}^{-1}$, the associator and the pivotal evaluation of $X_i$.

```result
source: maurer2024computing
item: (4.4)–(4.7)
status: formalized
lean: TensorCategory.Induction.sigmaMT
lean: TensorCategory.Induction.adjunction_homEquiv_f
lean: TensorCategory.Induction.phiMT
lean: TensorCategory.Induction.adjunctionLeft_homEquiv_symm_f

The bijections of the adjunctions $F\dashv I$ and $I\dashv F$.
```

**Theorem.** Let $\mathcal C$ be a fusion category.

1. The bijection $\operatorname{Hom}_{\mathcal C}(Z,V)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,I(V))$
   of $F\dashv I$ is $f\mapsto\sum_i\iota_i\circ\sigma_i(f)$ [maurer2024computing; (4.6), (4.7)](@cite).
2. If $\mathcal C$ is pivotal with $\dim(\mathcal C)\neq0$, the bijection
   $\operatorname{Hom}_{\mathcal C}(V,Z)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Z)$ of
   $I\dashv F$ is $f\mapsto\sum_i\dim(X_i^*)\,\varphi_i(f)\circ p_i$
   [maurer2024computing; (4.4), (4.5)](@cite).

```lean-decl
TensorCategory.Induction.sigmaMT
TensorCategory.Induction.adjunction_homEquiv_f
TensorCategory.Induction.phiMT
TensorCategory.Induction.adjunctionLeft_homEquiv_symm_f
```

Part 1 unfolds the construction of the bijection. For part 2, the morphism
$\sum_i\dim(X_i^*)\,\varphi_i(f)\circ p_i$ is $\dim(\mathcal C)\,E(f\circ p_1)$, with $E$ the
average of the section on semisimplicity, so it is a morphism in $\mathcal Z(\mathcal C)$. The
$i$-th summand of $E(f\circ p_1)$ vanishes on the summands $j\neq i$ and is
$\dim(\mathcal C)^{-1}\dim(X_i^*)\,\varphi_i(f)$ on the summand $i$. Restricted to the summand of
$\mathbf 1$ the morphism is $f$, so it is the image of $f$.

```lean-decl
TensorCategory.Induction.globalDim_smul_average
TensorCategory.Induction.ι_loop_self
```
