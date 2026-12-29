# Semisimplicity of the center

This page carries out the semisimplicity of the [Drinfeld center](Center.md) of a pivotal fusion
category $\mathcal C$ with nonzero dimension, which [bruguieres2013center; Corollary 2.3](@cite)
proves with Hopf monads. Here a morphism of $\mathcal C$ between central objects is averaged to a
morphism of $\mathcal Z(\mathcal C)$, as in Maschke's theorem, with the averaging operator of
[maurer2024computing; Lemma 4.5](@cite), corrected. In characteristic zero the dimension of
$\mathcal C$ is always nonzero [EGNO; Theorem 7.21.12](@cite).

## Setting

Let $\mathcal C$ be a [pivotal fusion category](Pivotal.md#Dimensions-in-pivotal-fusion-categories)
over a field $k$ with simple objects $X_1,\dots,X_n$ up to isomorphism, and let $\dim(X)\in k$ be
the left dimension of an object $X$. The *dimension* of $\mathcal C$ is
$\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$
[EGNO; Definition 7.21.3](@cite), [maurer2024computing; Equation (2.4)](@cite).

```lean-decl
TensorCategory.Center.globalDim
```

## The averaging operator

**Proposition.** Suppose that $\dim(\mathcal C)\neq0$, and let $(X,\gamma)$ and $(Y,\delta)$ be
objects of $\mathcal Z(\mathcal C)$. For a morphism $f\colon X\to Y$ in $\mathcal C$ let
```math
E(f)=\frac1{\dim(\mathcal C)}\sum_i\dim(X_i^*)\,
\operatorname{ptr}_{X_i}\bigl(\delta_{X_i}^{-1}\circ(\operatorname{id}_{X_i}\otimes f)\circ
\gamma_{X_i}\bigr),
```
where $\operatorname{ptr}_{X_i}$ is the partial trace over $X_i$. Then $E(f)$ is a morphism in
$\mathcal Z(\mathcal C)$, $E(\operatorname{id})=\operatorname{id}$, and
$E(f\circ g)=E(f)\circ g$ for morphisms $g$ in $\mathcal Z(\mathcal C)$. Hence $E$ is a
projection onto $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$.

This is [maurer2024computing; Lemma 4.5](@cite) with the weight $\dim(X_i^*)$, the right
dimension of $X_i$, in place of the left dimension; see the
[correction](../Literature/maurer2024computing.md#correction-lemma-4.5).

```lean-decl
TensorCategory.Center.average
```

*Idea of the proof.* The statement rests on a sliding lemma: the loop $\sum_i\dim(X_i^*)X_i$
around $f$ can be moved across any strand $U$. For its proof, decompose $U\otimes X_j$ into simple
objects and move each summand across by Frobenius reciprocity. The resulting families of
morphisms are dual up to the factor $\dim(X_i^*)/\dim(X_j^*)$, which is computed with traces and
matches the weights. Since the partial trace of $\operatorname{id}_{X_i}$ is $\dim(X_i)$, the
identity $E(\operatorname{id})=\operatorname{id}$ follows from
$\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$.

## Semisimplicity

**Theorem.** If $\dim(\mathcal C)\neq0$, then $\mathcal Z(\mathcal C)$ is semisimple, its
morphism spaces are finite-dimensional, and its unit object is simple.

This is the direction "if" of [bruguieres2013center; Corollary 2.3 (a)](@cite), with a different
proof; see the [comment](../Literature/bruguieres2013center.md#comment-corollary-2.3-a).

```lean-decl
TensorCategory.Center.isSemisimple_center
```

*Idea of the proof.* A monomorphism $\iota$ in $\mathcal Z(\mathcal C)$ has a left inverse $r$
in the semisimple category $\mathcal C$, and $E(r)$ is a left inverse in
$\mathcal Z(\mathcal C)$. An abelian category with finite-dimensional morphism spaces in which
every monomorphism has a left inverse is semisimple.

## The dimension in characteristic zero

**Theorem.** Let $k$ have characteristic zero. For every simple object $X$ and every embedding
into $\mathbb C$ of the algebraic numbers in $k$, the image of $\dim(X)\dim(X^*)$ is a positive
real number. Hence $\dim(\mathcal C)\neq0$, and $\mathcal Z(\mathcal C)$ is a
[weak fusion category](Fusion.md#Fusion-and-weak-fusion-categories).

The first claim is part of [EGNO; Proposition 7.21.14](@cite), the second
[EGNO; Theorem 7.21.12](@cite) over any field of characteristic zero (see the
[comment](../Literature/EGNO.md#comment-theorem-7.21.12)), and the third
[EGNO; Theorem 9.3.2](@cite) for pivotal fusion categories.

```lean-decl
TensorCategory.squaredNorm_pos
TensorCategory.globalDim_ne_zero
TensorCategory.isWeakFusion_center_of_charZero
```

*Idea of the proof.* Let $N_X$ be the matrix of multiplicities of $X_l$ in $X\otimes X_j$ and
$d$ the vector of the dimensions $\dim(X_j)$. Then $N_Xd=\dim(X)d$, and $N_{X^*}$ is the
transpose of $N_X$ by Frobenius reciprocity. The dimensions are algebraic integers, so an
embedding into $\mathbb C$ can be applied. There $d\neq0$ is an eigenvector of the positive
semidefinite matrix $N_XN_X^{t}$ with eigenvalue $\dim(X)\dim(X^*)$, which is therefore a
non-negative real number, and it is nonzero since $\dim(X)\neq0$ for simple $X$.

In positive characteristic $\dim(\mathcal C)$ can vanish, for instance for
$\operatorname{Vec}_{\mathbb Z/p}$ in characteristic $p$.
