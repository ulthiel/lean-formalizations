# Scalar extension

Let $k\subseteq K$ be fields and let $\mathcal C$ be a $k$-linear category.

## The category $\mathcal C\otimes K$

The category $\mathcal C\otimes K$ has the objects of $\mathcal C$ and the morphism spaces
$\operatorname{Hom}_{\mathcal C\otimes K}(X,Y)=K\otimes_k\operatorname{Hom}_{\mathcal C}(X,Y)$, with
composition $(a\otimes f)(b\otimes g)=ab\otimes fg$ [maurer2024computing; (5.1)](@cite). It is
$K$-linear, and $f\mapsto1\otimes f$ is an additive functor
$\mathcal C\to\mathcal C\otimes K$. If $\mathcal C$ has finite biproducts, so has
$\mathcal C\otimes K$. If $\mathcal C$ is monoidal with $k$-bilinear tensor product, then so is
$\mathcal C\otimes K$, with the same tensor product of objects and the associativity and unit
constraints $1\otimes\alpha$, $1\otimes\lambda$, $1\otimes\rho$. If $\mathcal C$ is rigid or
pivotal, then so is $\mathcal C\otimes K$, with the same duals and the pivotal structure
$1\otimes a$.

```lean-decl
TensorCategory.ExtendScalars
TensorCategory.ExtendScalars.incl
TensorCategory.ExtendScalars.exactPairing
TensorCategory.ExtendScalars.doubleDualTensorHom_eq_pure
```

## The Karoubi envelope of a monoidal category

The Karoubi envelope of a monoidal category $\mathcal D$ is monoidal, with
$(X,p)\otimes(Y,q)=(X\otimes Y,p\otimes q)$. If $\mathcal D$ is linear or rigid, so is its
Karoubi envelope; the right dual of $(X,p)$ is $(X^*,p^*)$.

```lean-decl
TensorCategory.KaroubiMonoidal.exactPairing
```

Mates in the Karoubi envelope are computed in $\mathcal D$: the mate of a morphism
$f\colon(X,p)\to(Y,q)$ is $f^*$. The monoidal structure
$(X,p)^{**}\otimes(Y,q)^{**}\to((X,p)\otimes(Y,q))^{**}$ of the double dual functor is that of
$\mathcal D$ followed by $(p\otimes q)^{**}$. Hence a pivotal structure $a$ on $\mathcal D$ gives
the pivotal structure $a_{(X,p)}=a_X\circ p$ on the Karoubi envelope, and the left trace of an
endomorphism of $(X,p)$ is its left trace in $\mathcal D$. In particular, the left dimension of
$(X,p)$ is the left trace of $p$.

```lean-decl
TensorCategory.KaroubiMonoidal.pairingMate_f
TensorCategory.KaroubiMonoidal.rightAdjointMate_f
TensorCategory.KaroubiMonoidal.doubleDualTensorHom_f
TensorCategory.KaroubiMonoidal.pivotIso
TensorCategory.KaroubiMonoidal.leftTrace_f
```

## Abelian categories from regular morphisms

A morphism $f\colon X\to Y$ is *regular* if $fgf=f$ for some $g\colon Y\to X$.

**Theorem.** An idempotent complete preadditive category with finite biproducts in which every
morphism is regular is abelian. Every monomorphism and every epimorphism in it splits.

```lean-decl
CategoryTheory.abelianOfRegular
CategoryTheory.regular_of_regular_endo
CategoryTheory.Karoubi.exists_comp_comp_eq
CategoryTheory.IsSemisimpleRing.exists_mul_mul_eq
```

The kernel of $f$ is the image of the idempotent $1-fg$ and its cokernel is the image of $1-gf$.
If all endomorphisms are regular, so are all morphisms, by looking at
$X\oplus Y$. Elements of semisimple rings are regular.

## The scalar extension $\mathcal C\boxtimes K$

The *scalar extension* is the Karoubi envelope
$\mathcal C\boxtimes K=\operatorname{Kar}(\mathcal C\otimes K)$
[maurer2024computing; Section 5.1](@cite).

**Theorem.** Let $\mathcal C$ be a split semisimple $k$-linear abelian category with finitely
many simple objects and finite-dimensional morphism spaces.

1. Every morphism of $\mathcal C\otimes K$ is regular. Hence $\mathcal C\boxtimes K$ is abelian.
2. $\mathcal C\boxtimes K$ is semisimple and split, its simple objects are the simple objects of
   $\mathcal C$, and its morphism spaces are finite-dimensional over $K$.
3. If $\mathcal C$ is a multifusion (fusion) category over $k$, then $\mathcal C\boxtimes K$ is a
   multifusion (fusion) category over $K$.

```lean-decl
TensorCategory.ScalarExt
TensorCategory.ExtendScalars.exists_comp_comp_eq
TensorCategory.ScalarExt.exists_iso_ofExt
TensorCategory.ScalarExt.isMultifusion
TensorCategory.ScalarExt.isFusion
```

For the first statement, every object of $\mathcal C\otimes K$ is a direct sum of the simple
objects $X_i$ of $\mathcal C$, there are no nonzero morphisms between different $X_i$, and
$\operatorname{End}_{\mathcal C\otimes K}(X_i)=K$. So an endomorphism is a block diagonal matrix
over $K$, and matrix rings over fields are semisimple.

## Non-split categories over a perfect field

If $\mathcal C$ is not split, the rings $\operatorname{End}_{\mathcal C\otimes K}(X_i)$ are
quotients of $K\otimes_k\operatorname{End}_{\mathcal C}(X_i)$, where
$\operatorname{End}_{\mathcal C}(X_i)$ is a finite-dimensional division algebra over $k$. The
argument above goes through as soon as these rings are semisimple.

**Theorem.** Let $k$ be perfect, $A$ a finite-dimensional semisimple $k$-algebra and $K/k$ a field
extension. Then $K\otimes_kA$ is semisimple.

```lean-decl
Ulthiel.isSimpleRing_tensorProduct_of_isCentral
Ulthiel.isSemisimpleRing_tensorProduct
```

By the Wedderburn–Artin theorem it suffices to treat a division algebra $D$. Its center $L$ is a
finite extension of $k$, separable since $k$ is perfect. So $L\otimes_kK$ is reduced and Artinian,
hence a finite product of fields $F_j$, and $K\otimes_kD\cong D\otimes_L(L\otimes_kK)$ is the
product of the rings $D\otimes_LF_j$. Since $D$ is central over $L$, each $D\otimes_LF_j$ is a
simple ring: a nonzero element of an ideal with the fewest terms in a basis of $F_j$ over $L$ can
be scaled to have central coefficients, and is then a unit. Being finite-dimensional over $F_j$,
it is semisimple.

**Theorem.** Let $k$ be perfect and let $\mathcal C$ be a weak fusion category over $k$.

1. $\mathcal C\boxtimes K$ is a weak fusion category over $K$.
2. If $\mathcal C\boxtimes K$ is split, it is a fusion category over $K$. This holds if $K$ is
   algebraically closed.

```lean-decl
TensorCategory.ExtendScalars.IsRegular
TensorCategory.ScalarExt.isWeakFusion_of_perfectField
TensorCategory.ScalarExt.isFusion_of_isSplit
TensorCategory.ScalarExt.isFusion_of_perfectField_of_isAlgClosed
```

```result
source: maurer2024computing
item: Section 5.1
status: formalized with correction

The scalar extension $\mathcal D\boxtimes K=\operatorname{Kar}(\mathcal D\otimes K)$ of a weak
fusion category $\mathcal D$, and that non-isomorphic simple objects of a fusion category remain
non-isomorphic, which is in the section on pivotal structures.
```

```result
source: maurer2024computing
item: Section 5.1, summands
status: not formalized
sort: 5.1.1

Summands of non-isomorphic simple objects of a non-split weak fusion category are non-isomorphic
after scalar extension.
```

```result
source: maurer2024computing
item: Remark 5.1
status: not formalized
sort: 5.1.2

$\mathcal D\boxtimes K$ is the Deligne tensor product $\mathcal D\boxtimes\operatorname{Vec}_K$.
```

Every simple object of $\mathcal C\boxtimes K$ is a summand of some $X_i$, so there are finitely
many, and $\operatorname{End}(\mathbf 1)=K$ since $\operatorname{End}(\mathbf 1)=k$ in
$\mathcal C$. A field $K$ for which $\mathcal C\boxtimes K$ is split is a *splitting field* for
$\mathcal C$ in the sense of [maurer2024computing; Section 5.1](@citet).

## Pivotal structures on $\mathcal C\boxtimes K$

Let $\mathcal C$ be a pivotal fusion category over $k$. By the two previous sections,
$\mathcal C\boxtimes K$ is pivotal, with the pivotal structure $1\otimes a$ on the objects of
$\mathcal C$.

**Theorem.** Let $\mathcal C$ be a pivotal fusion category over $k$.

1. The left trace of $a\otimes f$ in $\mathcal C\otimes K$ is $a\otimes\operatorname{Tr}^L(f)$.
   The dimension of an object $X$ of $\mathcal C$ in $\mathcal C\boxtimes K$ is its dimension in
   $\mathcal C$.
2. Non-isomorphic simple objects of $\mathcal C$ remain non-isomorphic in
   $\mathcal C\boxtimes K$, so the simple objects of $\mathcal C\boxtimes K$ correspond to those
   of $\mathcal C$, and $\dim(\mathcal C\boxtimes K)=\dim(\mathcal C)$.
3. If $\mathcal C$ is spherical, so is $\mathcal C\boxtimes K$.
4. If $\dim(\mathcal C)\neq0$, then $\mathcal Z(\mathcal C\boxtimes K)$ is a weak fusion category
   over $K$. If moreover $k$ is perfect, then $\mathcal Z(\mathcal C)\boxtimes K$ is a weak fusion
   category over $K$.

```lean-decl
TensorCategory.ExtendScalars.leftTrace_tmul
TensorCategory.ScalarExt.dim_ofExt
TensorCategory.ScalarExt.simpleClassMap_bijective
TensorCategory.ScalarExt.globalDim_eq
TensorCategory.ScalarExt.isSpherical
TensorCategory.ScalarExt.isWeakFusion_center
TensorCategory.ScalarExt.isWeakFusion_scalarExtCenter
```

For the third statement, the dimension of an object $(X,p)$ is the left trace of $p$ in
$\mathcal C\otimes K$, and that of its dual is the left trace of $p^*$. Write
$p=\sum_ja_j\otimes f_j$. In a spherical fusion category, the left and the right trace agree
[EGNO; Theorem 4.7.15](@cite), and the right trace of $f$ is the left trace of $f^*$
[EGNO; Proposition 4.7.3](@cite). So both traces are
$\sum_ja_j\otimes\operatorname{Tr}^L(f_j)$. The fourth statement is Theorem 2.1 of
[maurer2024computing](@cite) applied to $\mathcal C\boxtimes K$, see
[The center](Center.md#The-induction-functor).

## The center of $\mathcal C\boxtimes K$

A half-braiding $\gamma$ of an object $X$ of $\mathcal C$ gives the half-braiding $1\otimes\gamma$
of $X$ in $\mathcal C\otimes K$; this is a functor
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

**Theorem.** $\Phi$ is a fully faithful braided monoidal functor. If $\mathcal C$ is a pivotal
fusion category over $k$ with $\dim(\mathcal C)\neq0$, then $\Phi$ is an equivalence, so
$\mathcal Z(\mathcal C)\boxtimes K\simeq\mathcal Z(\mathcal C\boxtimes K)$ as braided monoidal
categories.

```lean-decl
TensorCategory.KaroubiMonoidal.centerKaroubiExtFullyFaithful
TensorCategory.ExtendScalars.centerExtendFullyFaithful
TensorCategory.centerScalarExt
TensorCategory.centerScalarExtFullyFaithful
TensorCategory.centerScalarExtBraided
TensorCategory.centerScalarExt_isEquivalence
TensorCategory.centerScalarExt_isEquivalence_of_charZero
```

```result
source: maurer2024computing
item: Algorithm 4
status: partly formalized
sort: 5.2.1

The category in which Algorithm 4 computes: $\mathcal Z(\mathcal C)\boxtimes K$ is equivalent to
$\mathcal Z(\mathcal C\boxtimes K)$, and $\mathcal C\boxtimes K$ is pivotal with
$\dim(\mathcal C\boxtimes K)=\dim(\mathcal C)$. The paper does not discuss this. The correctness of
the algorithm is not formalized.
```

```result
source: maurer2024computing
item: Algorithm 5
status: not formalized
sort: 5.2.2

The F-symbols of a fusion category from the canonical bases (2.8).
```

```result
source: maurer2024computing
item: Proposition 5.2
status: not formalized

The summands of $Z\otimes\overline k$ of a simple object $Z$ of $\mathcal Z(\mathcal C)$ occur with
the same multiplicity and have the same Frobenius–Perron dimension.
```

In characteristic zero the assumption $\dim(\mathcal C)\neq0$ always holds, see
[The center](Center.md).

A morphism $\sum_ib_i\otimes f_i$ of $\mathcal C\otimes K$, with $(b_i)$ a basis of $K$ over $k$,
commutes with the half-braidings if and only if every $f_i$ does; this gives full faithfulness.
For the equivalence, let $Z$ be an object of $\mathcal Z(\mathcal C\boxtimes K)$. Since
$\mathcal Z(\mathcal C\boxtimes K)$ is semisimple, $Z$ is a summand of the induced object
$I(F(Z))$, and $F(Z)$ is a summand of an object $Y$ of $\mathcal C$, so $Z$ is a summand of
$I(Y)$. The two adjunctions between $F$ and $I$ over $K$ give morphisms between $I(Y)$ and the image
$A$ of the induced object $I(Y)$ of $\mathcal Z(\mathcal C)$, built from the unit and the counit of
$F\dashv I$ over $k$, which exhibit $I(Y)$ as a summand of $A$. To check this one compares the
components of the induced objects over $K$ and over $k$; they agree because the maps defining the
adjunction are compatible with scalar extension.

!!! note "The assumption $\dim(\mathcal C)\neq0$"
    Full faithfulness and the braided monoidal structure of $\Phi$ hold without assumptions on
    $\dim(\mathcal C)$. The assumption $\dim(\mathcal C)\neq0$ enters only through the
    semisimplicity of $\mathcal Z(\mathcal C\boxtimes K)$ and the adjunction $I\dashv F$ over $K$.
    If $\dim(\mathcal C)=0$, which can only happen in positive characteristic, then
    $\mathcal Z(\mathcal C)$ need not be semisimple; an example is $\operatorname{Vec}_{\mathbb Z/p}$
    in characteristic $p$. We do not know whether $\Phi$ is an equivalence in this case.

```correction
source: maurer2024computing
item: Section 5.1
status: formalized

The paper states that $\operatorname{Kar}(\mathcal C\otimes K)$ is semisimple for every semisimple
$\mathcal C$, and that it is weak fusion if $\mathcal C$ is. The first statement needs that the
endomorphism algebras of $\mathcal C$ remain semisimple under base change, which holds if $k$ is
perfect but not in general: for $k=\mathbb F_p(t)$, $L=k(t^{1/p})$ and
$\mathcal C=\operatorname{Vec}_L$, the algebra $\operatorname{End}(\mathbf 1)\otimes_kL=L\otimes_kL$
has nonzero nilpotent elements. The second statement needs in addition
$\operatorname{End}(\mathbf 1)=k$, see the correction to Section 2.1 in [Fusion
categories](Fusion.md#Comparison-with-the-literature). Both statements hold for perfect $k$, and for
arbitrary $k$ if $\mathcal C$ is split; both cases are formalized.
```

!!! note "Comparison with the literature"
    The condition that the endomorphism algebras remain semisimple is related to the separability
    condition of [sanford2025fusion; Definition 2.9](@citet).
