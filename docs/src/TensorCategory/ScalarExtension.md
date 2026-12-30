# Scalar extension

The center of a fusion category over a field $k$ need not be split, and
[maurer2024computing; Section 5](@citet) compute it by extending scalars to a field $K$ over which
it splits. This page constructs the scalar extension $\mathcal C\boxtimes K$ of
[maurer2024computing; Section 5.1](@cite), shows that it is again a fusion category if
$\mathcal C$ is split, and a weak fusion category if $k$ is perfect, that pivotal structures,
dimensions and sphericity pass to it, and that
$\mathcal Z(\mathcal C)\boxtimes K\simeq\mathcal Z(\mathcal C\boxtimes K)$ for pivotal fusion
categories with $\dim(\mathcal C)\neq0$. The proofs are our own.

## Setting

Let $k\subseteq K$ be fields and let $\mathcal C$ be a $k$-linear category.

## Extension of the morphism spaces

**Definition.** The category $\mathcal C\otimes K$ has the objects of $\mathcal C$ and the
morphism spaces
$\operatorname{Hom}_{\mathcal C\otimes K}(X,Y)=K\otimes_k\operatorname{Hom}_{\mathcal C}(X,Y)$,
with composition $(a\otimes f)(b\otimes g)=ab\otimes fg$.

This is [maurer2024computing; Equation (5.1)](@cite). The category $\mathcal C\otimes K$ is $K$-linear, and
$f\mapsto1\otimes f$ is an additive functor $\mathcal C\to\mathcal C\otimes K$. If $\mathcal C$
has finite biproducts, so has $\mathcal C\otimes K$. If $\mathcal C$ is monoidal with
$k$-bilinear tensor product, so is $\mathcal C\otimes K$, with the same tensor product of objects
and the associativity and unit constraints $1\otimes\alpha$, $1\otimes\lambda$, $1\otimes\rho$. If
$\mathcal C$ is rigid or pivotal, so is $\mathcal C\otimes K$, with the same duals and the pivotal
structure $1\otimes a$.

```lean-decl
TensorCategory.ExtendScalars
TensorCategory.ExtendScalars.incl
TensorCategory.ExtendScalars.exactPairing
```

## Karoubi envelopes of monoidal categories

Scalar extension can create idempotents that do not split, so the Karoubi envelope is needed.

**Proposition.** Let $\mathcal D$ be a monoidal category. Its Karoubi envelope is monoidal, with
$(X,p)\otimes(Y,q)=(X\otimes Y,p\otimes q)$. If $\mathcal D$ is linear or rigid, so is its
Karoubi envelope; the left dual of $(X,p)$ is $(X^*,p^*)$. A pivotal structure $a$ on
$\mathcal D$ gives the pivotal structure $a_{(X,p)}=a_X\circ p$ on the Karoubi envelope, and the
left trace of an endomorphism of $(X,p)$ is its left trace in $\mathcal D$. In particular, the
left dimension of $(X,p)$ is the left trace of $p$.

The proof is our own.

```lean-decl
TensorCategory.KaroubiMonoidal.exactPairing
TensorCategory.KaroubiMonoidal.pivotIso
TensorCategory.KaroubiMonoidal.leftTrace_f
```

*Idea of the proof.* Duals and mates in the Karoubi envelope are computed in $\mathcal D$.

## Abelian categories from regular morphisms

$\mathcal C\otimes K$ need not be abelian. Its Karoubi envelope is abelian by the following
criterion.

**Definition.** A morphism $f\colon X\to Y$ is *regular* if $f\circ g\circ f=f$ for some
$g\colon Y\to X$.

**Theorem.** An idempotent complete preadditive category with finite biproducts in which every
morphism is regular is abelian. Every monomorphism and every epimorphism in it splits. If all
endomorphisms are regular, so are all morphisms.

The proof is our own.

```lean-decl
CategoryTheory.abelianOfRegular
CategoryTheory.regular_of_regular_endo
```

*Idea of the proof.* The kernel of $f$ is the image of the idempotent $1-g\circ f$ and its
cokernel is the image of $1-f\circ g$. For the last claim, look at $X\oplus Y$.

## The scalar extension of a split category

**Definition.** The *scalar extension* of $\mathcal C$ is the Karoubi envelope
$\mathcal C\boxtimes K=\operatorname{Kar}(\mathcal C\otimes K)$.

This is [maurer2024computing; Section 5.1](@cite).

**Theorem.** Let $\mathcal C$ be a split semisimple $k$-linear abelian category with finitely
many simple objects and finite-dimensional morphism spaces.

1. Every morphism of $\mathcal C\otimes K$ is regular. Hence $\mathcal C\boxtimes K$ is abelian.
2. $\mathcal C\boxtimes K$ is semisimple and split, its simple objects are the simple objects of
   $\mathcal C$, and its morphism spaces are finite-dimensional over $K$.
3. If $\mathcal C$ is a multifusion (fusion) category over $k$, then $\mathcal C\boxtimes K$ is a
   multifusion (fusion) category over $K$.

The proof is our own.

```lean-decl
TensorCategory.ScalarExt
TensorCategory.ScalarExt.exists_iso_ofExt
TensorCategory.ScalarExt.isFusion
```

*Idea of the proof.* Every object of $\mathcal C\otimes K$ is a direct sum of the simple objects
$X_i$ of $\mathcal C$, there are no nonzero morphisms between different $X_i$, and
$\operatorname{End}_{\mathcal C\otimes K}(X_i)=K$. So an endomorphism is a block diagonal matrix
over $K$; matrix rings over fields are semisimple, and elements of semisimple rings are regular.

## Semisimple algebras over a perfect field

If $\mathcal C$ is not split, the rings $\operatorname{End}_{\mathcal C\otimes K}(X_i)$ are
quotients of $K\otimes_k\operatorname{End}_{\mathcal C}(X_i)$, where
$\operatorname{End}_{\mathcal C}(X_i)$ is a finite-dimensional division algebra over $k$. The
argument above goes through as soon as these rings are semisimple.

**Theorem.** Let $k$ be perfect, $A$ a finite-dimensional semisimple $k$-algebra and $K/k$ a
field extension. Then $K\otimes_kA$ is semisimple.

This is a standard fact on separable algebras.

```lean-decl
Ulthiel.isSemisimpleRing_tensorProduct
```

*Idea of the proof.* By the Wedderburn–Artin theorem it suffices to treat a division algebra
$D$. Its center $L$ is a finite extension of $k$, separable since $k$ is perfect. So
$L\otimes_kK$ is reduced and Artinian, hence a finite product of fields $F_j$, and
$K\otimes_kD\cong D\otimes_L(L\otimes_kK)$ is the product of the rings $D\otimes_LF_j$. Since $D$
is central over $L$, each $D\otimes_LF_j$ is a simple ring, finite-dimensional over $F_j$, hence
semisimple.

## Non-split categories over a perfect field

**Theorem.** Let $k$ be perfect and let $\mathcal C$ be a weak fusion category over $k$.

1. $\mathcal C\boxtimes K$ is a weak fusion category over $K$.
2. If $\mathcal C\boxtimes K$ is split, it is a fusion category over $K$. This holds if $K$ is
   algebraically closed.

This corrects [maurer2024computing; Section 5.1](@cite), which states part 1 for every field;
see the [correction](../Literature/maurer2024computing.md#correction-section-5.1). A field $K$ for
which $\mathcal C\boxtimes K$ is split is a *splitting field* for $\mathcal C$ in the sense of
[maurer2024computing; Section 5.1](@cite).

```lean-decl
TensorCategory.ScalarExt.isWeakFusion_of_perfectField
TensorCategory.ScalarExt.isFusion_of_isSplit
TensorCategory.ScalarExt.isFusion_of_perfectField_of_isAlgClosed
```

*Idea of the proof.* By the previous theorem, the argument for split categories goes through.
Every simple object of $\mathcal C\boxtimes K$ is a summand of some $X_i$, so there are finitely
many, and $\operatorname{End}(\mathbf 1)=K$ since $\operatorname{End}(\mathbf 1)=k$ in
$\mathcal C$.

## Pivotal structures and dimensions

Let $\mathcal C$ be a pivotal fusion category over $k$. By the first two sections,
$\mathcal C\boxtimes K$ is pivotal, with the pivotal structure $1\otimes a$ on the objects of
$\mathcal C$.

**Theorem.**

1. The left trace of $a\otimes f$ in $\mathcal C\otimes K$ is $a\otimes\operatorname{Tr}^L(f)$.
   The dimension of an object $X$ of $\mathcal C$ in $\mathcal C\boxtimes K$ is its dimension in
   $\mathcal C$.
2. Non-isomorphic simple objects of $\mathcal C$ remain non-isomorphic in
   $\mathcal C\boxtimes K$, so the simple objects of $\mathcal C\boxtimes K$ correspond to those
   of $\mathcal C$, and $\dim(\mathcal C\boxtimes K)=\dim(\mathcal C)$.
3. If $\mathcal C$ is spherical, so is $\mathcal C\boxtimes K$.

The statement on simple objects is in the section on pivotal structures of
[maurer2024computing; Section 5.1](@cite).

```lean-decl
TensorCategory.ScalarExt.simpleClassMap_bijective
TensorCategory.ScalarExt.globalDim_eq
TensorCategory.ScalarExt.isSpherical
```

*Idea of the proof.* For part 3, the dimension of an object $(X,p)$ is the left trace of $p$ in
$\mathcal C\otimes K$, and that of its dual is the left trace of $p^*$. Write
$p=\sum_ja_j\otimes f_j$. In a spherical fusion category, the left and the right trace agree, and
the right trace of $f$ is the left trace of $f^*$, by the
[properties of traces](Pivotal.md#Properties-of-traces). So both traces are
$\sum_ja_j\otimes\operatorname{Tr}^L(f_j)$.

## The center of the scalar extension

A half-braiding $\gamma$ of an object $X$ of $\mathcal C$ gives the half-braiding
$1\otimes\gamma$ of $X$ in $\mathcal C\otimes K$; this is a functor
$\mathcal Z(\mathcal C)\otimes K\to\mathcal Z(\mathcal C\otimes K)$. For a monoidal category
$\mathcal D$, an object $(X,\gamma)$ of $\mathcal Z(\mathcal D)$ with an idempotent $e$ gives the
object $(X,e)$ of $\operatorname{Kar}(\mathcal D)$ with the half-braiding $\gamma_Y$ followed by
$q\otimes e$ at $(Y,q)$; this is a functor
$\operatorname{Kar}(\mathcal Z(\mathcal D))\to\mathcal Z(\operatorname{Kar}(\mathcal D))$.
Extending the first functor to Karoubi envelopes and composing with the second for
$\mathcal D=\mathcal C\otimes K$ gives a functor
$\Phi\colon\mathcal Z(\mathcal C)\boxtimes K\to\mathcal Z(\mathcal C\boxtimes K)$. The Karoubi
envelope of a braided category is braided, and so is $\mathcal C\otimes K$ for braided
$\mathcal C$; in particular $\mathcal Z(\mathcal C)\boxtimes K$ is braided.

**Theorem.** $\Phi$ is a fully faithful braided monoidal functor. Let $\mathcal C$ be a pivotal
fusion category over $k$ with $\dim(\mathcal C)\neq0$. Then $\mathcal Z(\mathcal C\boxtimes K)$
is a weak fusion category over $K$, and $\Phi$ is an equivalence, so
$\mathcal Z(\mathcal C)\boxtimes K\simeq\mathcal Z(\mathcal C\boxtimes K)$ as braided monoidal
categories. In characteristic zero the assumption $\dim(\mathcal C)\neq0$ always holds, by
[the dimension in characteristic zero](CenterSemisimple.md#The-dimension-in-characteristic-zero).

[maurer2024computing; Algorithm 4](@cite) relies on this equivalence. That
$\mathcal Z(\mathcal C\boxtimes K)$ is weak fusion is part of
[maurer2024computing; Theorem 2.1](@cite) for $\mathcal C\boxtimes K$, see
[the center is a weak fusion category](CenterInduction.md#The-center-is-a-weak-fusion-category).

```lean-decl
TensorCategory.centerScalarExt
TensorCategory.centerScalarExt_isEquivalence
TensorCategory.ScalarExt.isWeakFusion_center
```

*Idea of the proof.* A morphism $\sum_ib_i\otimes f_i$ of $\mathcal C\otimes K$, with $(b_i)$ a
basis of $K$ over $k$, commutes with the half-braidings if and only if every $f_i$ does; this
gives full faithfulness. For the equivalence, let $Z$ be an object of
$\mathcal Z(\mathcal C\boxtimes K)$. Since $\mathcal Z(\mathcal C\boxtimes K)$ is semisimple, $Z$
is a summand of the induced object $I(F(Z))$, and $F(Z)$ is a summand of an object $Y$ of
$\mathcal C$, so $Z$ is a summand of $I(Y)$. The two adjunctions between $F$ and $I$ over $K$,
together with the unit and the counit of $F\dashv I$ over $k$, exhibit $I(Y)$ as a summand of the
image under $\Phi$ of the induced object $I(Y)$ of $\mathcal Z(\mathcal C)$; the maps defining
the adjunctions are compatible with scalar extension.

Full faithfulness and the braided monoidal structure of $\Phi$ hold without assumptions on
$\dim(\mathcal C)$. The assumption $\dim(\mathcal C)\neq0$ enters only through the semisimplicity
of $\mathcal Z(\mathcal C\boxtimes K)$ and the adjunction $I\dashv F$ over $K$. If
$\dim(\mathcal C)=0$, which can only happen in positive characteristic, then
$\mathcal Z(\mathcal C)$ need not be semisimple; an example is $\operatorname{Vec}_{\mathbb Z/p}$
in characteristic $p$. Whether $\Phi$ is an equivalence in this case is not known to us.
