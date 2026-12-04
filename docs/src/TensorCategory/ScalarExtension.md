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

!!! note "Comparison with the literature"
    [maurer2024computing; Section 5.1](@citet) state that $\mathcal C\boxtimes K$ is semisimple for
    every semisimple $\mathcal C$ and that it is weak fusion if $\mathcal C$ is. The first statement
    needs that the endomorphism algebras of $\mathcal C$ stay semisimple under base change, which
    holds if $k$ is perfect; compare the separability condition of
    [sanford2025fusion; Definition 2.9](@citet). The second statement needs in addition
    $\operatorname{End}(\mathbf 1)=k$, which is part of our definition of a weak fusion category.
    Only the split case is formalized here. The pivotal structure on $\mathcal C\boxtimes K$ is
    not yet formalized.
