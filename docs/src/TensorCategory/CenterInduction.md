# The induction functor

This page carries out the induction functor of the [Drinfeld center](Center.md), inside whose
objects the simple objects of the center are found. The forgetful functor
$F\colon\mathcal Z(\mathcal C)\to\mathcal C$ has the induction functor $I$ as a right adjoint
[EGNO; Section 9.2](@cite), and as a left adjoint if $\mathcal C$ is pivotal with
$\dim(\mathcal C)\neq0$ [bruguieres2013center; Section 2](@cite). Every simple object of the
center is a subobject of an induced object [maurer2024computing; Lemma 4.2](@cite), so the center
is a weak fusion category when it is semisimple. The half-braiding of $I(V)$ and the explicit
formulas for the adjunctions are those of [maurer2024computing; Section 4](@cite).

## Setting

Let $\mathcal C$ be a fusion category over a field $k$ with simple objects $X_1,\dots,X_n$ up to
isomorphism, where $X_1=\mathbf 1$, and let $F\colon\mathcal Z(\mathcal C)\to\mathcal C$ be the
forgetful functor.

## The induced objects

**Definition.** For an object $V$ of $\mathcal C$ let
```math
I(V)=\bigoplus_j(X_j\otimes V)\otimes X_j^*,
```
with the half-braiding whose component from the summand $i$ to the summand $j$ at $W$ is
$\sum(f\otimes\operatorname{id}_V)\otimes g$, where $f$ runs through a basis of
$\operatorname{Hom}(X_i,W\otimes X_j)$ and $g$ corresponds to the dual basis of
$\operatorname{Hom}(W\otimes X_j,X_i)$ under
$\operatorname{Hom}(W\otimes X_j,X_i)\cong\operatorname{Hom}(X_i^*\otimes W,X_j^*)$.

The object is that of [EGNO; Proposition 9.2.2](@cite) and [maurer2024computing; Equation (4.2)](@cite),
the half-braiding that of [maurer2024computing; Equation (4.3)](@cite). The sum does not depend on the
bases, and the bases may come from any decomposition of $W\otimes X_j$ into simple objects.

```lean-decl
TensorCategory.Induction.induced
TensorCategory.Induction.halfBraiding
```

## Induction is right adjoint to the forgetful functor

**Theorem.** $I$ is a functor, and it is right adjoint to $F$. For an object $(Z,\gamma)$ of
$\mathcal Z(\mathcal C)$, the bijection
$\operatorname{Hom}_{\mathcal C}(Z,V)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,I(V))$ sends
$p$ to the morphism with components
$Z\to X_j\otimes X_j^*\otimes Z\to X_j\otimes Z\otimes X_j^*\to X_j\otimes V\otimes X_j^*$,
built from the coevaluation, $\gamma_{X_j^*}^{-1}$ and $p$. Its inverse takes the component at
the summand of $\mathbf 1$.

The adjunction is [EGNO; Section 9.2](@cite). The description of the inverse corrects
[maurer2024computing](@cite), where projection and inclusion are interchanged; see the
[correction](../Literature/maurer2024computing.md#correction-inverses-after-equations-4.4-and-4.6).

```lean-decl
TensorCategory.Induction.inductionFunctor
TensorCategory.Induction.adjunction
TensorCategory.Induction.adjunction_homEquiv_symm_apply
```

*Idea of the proof.* The main point is that a morphism $Z\to I(V)$ in $\mathcal Z(\mathcal C)$
is determined by its component at $\mathbf 1$. This follows from the half-braiding at $X_j$: its
component from the summand $j$ to the summand $\mathbf 1$ is, up to isomorphisms, the evaluation
of $X_j$.

## Simple objects of the center lie in induced objects

**Theorem.** Every simple object of $\mathcal Z(\mathcal C)$ is a subobject of $I(X_i)$ for some
$i$. If $\mathcal Z(\mathcal C)$ is semisimple, it has only finitely many simple objects up to
isomorphism.

The first claim is [maurer2024computing; Lemma 4.2](@cite), without its pivotal structure and
condition on the dimension.

```lean-decl
TensorCategory.Induction.exists_mono_induced
TensorCategory.Induction.hasFinitelyManySimples_center
```

*Idea of the proof.* For a simple object $Z$, the object $F(Z)$ has a simple quotient $X_i$, and
the adjunction turns $F(Z)\to X_i$ into a nonzero morphism $Z\to I(X_i)$, which is a
monomorphism since $Z$ is simple. If $\mathcal Z(\mathcal C)$ is semisimple, every simple object
is therefore a summand of some $I(X_i)$.

## The center is a weak fusion category

**Theorem.** If $\mathcal C$ is a pivotal fusion category with $\dim(\mathcal C)\neq0$, then
$\mathcal Z(\mathcal C)$ is a [weak fusion category](Fusion.md#Fusion-and-weak-fusion-categories).

This is part of [maurer2024computing; Theorem 2.1](@cite) and of
[bruguieres2013center; Corollary 2.3](@cite).

```lean-decl
TensorCategory.Induction.isWeakFusion_center
```

*Idea of the proof.* The center is semisimple with finite-dimensional morphism spaces and simple
unit by [semisimplicity of the center](CenterSemisimple.md#Semisimplicity), rigid by
[duals in the center](Center.md#Duals-in-the-center), and has finitely many simple objects by the
previous theorem.

## Induction is left adjoint to the forgetful functor

**Theorem.** Let $\mathcal C$ be a pivotal fusion category with $\dim(\mathcal C)\neq0$. Then
$I$ is also left adjoint to $F$. The bijection
$\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Y)\to\operatorname{Hom}_{\mathcal C}(V,F(Y))$
restricts a morphism to the summand of $\mathbf 1$.

This is [bruguieres2013center; Section 2](@cite), for $\dim(\mathcal C)\neq0$ and with a
different proof.

```lean-decl
TensorCategory.Induction.res_bijective
TensorCategory.Induction.adjunctionLeft
```

*Idea of the proof.* A morphism $I(V)\to Y$ in $\mathcal Z(\mathcal C)$ is determined by its
restriction to the summand of $\mathbf 1$. This follows from the half-braiding at the left dual
${}^*X_j$: its component from the summand of $\mathbf 1$ to the summand $j$ is built from the
coevaluation of ${}^*X_j$, and its components to the other summands vanish. Hence the
restriction is injective. Both sides have the same dimension, since $\mathcal C$ and
$\mathcal Z(\mathcal C)$ are semisimple and
$\dim\operatorname{Hom}(A,B)=\dim\operatorname{Hom}(B,A)$ in a semisimple category:
```math
\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Y)
=\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Y,I(V))
=\dim\operatorname{Hom}_{\mathcal C}(F(Y),V)
=\dim\operatorname{Hom}_{\mathcal C}(V,F(Y)).
```

## Explicit formulas for the adjunctions

TensorCategories.jl computes with explicit formulas for the two bijections. Let $\iota_i$ and
$p_i$ be the inclusion and projection of the summand $(X_i\otimes V)\otimes X_i^*$ of $F(I(V))$,
so that $p_1$ is the projection onto the summand of $\mathbf 1$, identified with $V$. Let
$(Z,\gamma)$ be an object of $\mathcal Z(\mathcal C)$. For $f\colon Z\to V$ let
```math
\sigma_i(f)\colon Z\to Z\otimes(X_i\otimes X_i^*)\to(Z\otimes X_i)\otimes X_i^*
\to(X_i\otimes Z)\otimes X_i^*\to(X_i\otimes V)\otimes X_i^*
```
be built from the coevaluation of $X_i$, the associator, $\gamma_{X_i}$ and $f$. If $\mathcal C$
is pivotal, for $f\colon V\to Z$ let
```math
\varphi_i(f)\colon(X_i\otimes V)\otimes X_i^*\to(X_i\otimes Z)\otimes X_i^*
\to(Z\otimes X_i)\otimes X_i^*\to Z\otimes(X_i\otimes X_i^*)\to Z
```
be built from $f$, $\gamma_{X_i}^{-1}$, the associator and the pivotal evaluation of $X_i$.

**Theorem.**

1. The bijection
   $\operatorname{Hom}_{\mathcal C}(Z,V)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,I(V))$ of
   $F\dashv I$ is $f\mapsto\sum_i\iota_i\circ\sigma_i(f)$.
2. If $\mathcal C$ is pivotal with $\dim(\mathcal C)\neq0$, the bijection
   $\operatorname{Hom}_{\mathcal C}(V,Z)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Z)$ of
   $I\dashv F$ is $f\mapsto\sum_i\dim(X_i^*)\,\varphi_i(f)\circ p_i$.

These are [maurer2024computing; Equations (4.6), (4.7) and (4.4), (4.5)](@cite).

```lean-decl
TensorCategory.Induction.adjunction_homEquiv_f
TensorCategory.Induction.adjunctionLeft_homEquiv_symm_f
```

*Idea of the proof.* Part 1 follows from the description of the bijection of $F\dashv I$, since
half-braidings are compatible with the coevaluation of $X_i$. For part 2, the morphism
$\sum_i\dim(X_i^*)\,\varphi_i(f)\circ p_i$ is $\dim(\mathcal C)\,E(f\circ p_1)$, with $E$ the
[averaging operator](CenterSemisimple.md#The-averaging-operator), so it is a morphism in
$\mathcal Z(\mathcal C)$. Restricted to the summand of $\mathbf 1$ it is $f$, so it is the image
of $f$.
