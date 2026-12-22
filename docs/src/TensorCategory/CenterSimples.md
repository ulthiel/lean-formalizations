# Computing the simple objects

Let $\mathcal C$ be a fusion category. Every simple object of $\mathcal Z(\mathcal C)$ is a
subobject of some $I(X_i)$, see [The induction functor](CenterInduction.md), so the simple objects of
$\mathcal Z(\mathcal C)$ can be found among the simple subobjects of the objects $I(X_i)$.
[maurer2024computing; Section 4](@citet) turn this into algorithms. We prove that they are correct.
Their subroutines, the decomposition of $I(X_i)$ into simple subobjects and bases of Hom-spaces,
are not formalized; their results are inputs.

A list $S_1,\dots,S_l$ of objects of $\mathcal C$ is *center-generating* if every simple object of
$\mathcal Z(\mathcal C)$ is a subobject of some $I(S_i)$ [maurer2024computing; Definition 4.3](@cite).
A simple object $Z$ of $\mathcal Z(\mathcal C)$ is a subobject of $I(V)$ if and only if
$\operatorname{Hom}_{\mathcal C}(F(Z),V)\neq0$, by the adjunction $F\dashv I$.

```result
source: maurer2024computing
item: Algorithm 1
status: formalized
sort: 4.2.1
lean: TensorCategory.CenterAlgorithm.algorithm1
lean: TensorCategory.CenterAlgorithm.algorithm1_correct

Computes the simple objects of $\mathcal Z(\mathcal C)$ from the simple subobjects of the $I(X_i)$.
```

```result
source: maurer2024computing
item: Definition 4.3
status: formalized with changes
lean: TensorCategory.CenterAlgorithm.IsCenterGenerating

Center-generating lists, with subobjects instead of subquotients.
```

```result
source: maurer2024computing
item: Algorithm 2
status: formalized
sort: 4.4.1
lean: TensorCategory.CenterAlgorithm.algorithm2
lean: TensorCategory.CenterAlgorithm.algorithm2_correct
lean: TensorCategory.CenterAlgorithm.exists_mono_induced_iff

Computes the simple objects of $\mathcal Z(\mathcal C)$ from a center-generating list.
```

**Theorem.** Suppose that for each $i$ we are given a list of pairwise non-isomorphic simple
subobjects of $I(X_i)$, respectively $I(S_i)$ for a center-generating list $S$, that contains every
simple subobject up to isomorphism.

1. Algorithm 1 runs through the $X_i$ and keeps a simple subobject of $I(X_i)$ unless it is
   isomorphic to one kept before [maurer2024computing; Algorithm 1](@cite).
2. Algorithm 2 runs through the $S_i$ and keeps a simple subobject $Z$ of $I(S_i)$ if
   $\operatorname{Hom}_{\mathcal C}(F(Z),S_t)=0$ for all $t<i$ [maurer2024computing; Algorithm 2](@cite).

In both cases the output is a list of pairwise non-isomorphic simple objects of
$\mathcal Z(\mathcal C)$ that contains every simple object up to isomorphism.

```lean-decl
TensorCategory.CenterAlgorithm.algorithm1
TensorCategory.CenterAlgorithm.algorithm1_correct
TensorCategory.CenterAlgorithm.IsCenterGenerating
TensorCategory.CenterAlgorithm.algorithm2
TensorCategory.CenterAlgorithm.algorithm2_correct
TensorCategory.CenterAlgorithm.exists_mono_induced_iff
```

The algorithms are modelled as functions on lists, and the theorem is about these functions. They
need neither a pivotal structure nor $\dim(\mathcal C)\neq0$. The decomposition of $I(X_i)$,
however, is computed from its endomorphism algebra, which needs $\mathcal Z(\mathcal C)$ to be
semisimple, for instance $\mathcal C$ pivotal with $\dim(\mathcal C)\neq0$.

An object $J$ of $\mathcal C$ is *invertible* if its evaluation and coevaluation are isomorphisms
[EGNO; Definition 2.11.1](@cite).

```result
source: EGNO
item: Definition 2.11.1
status: formalized
lean: TensorCategory.CenterAlgorithm.IsInvertible

Invertible objects.
```

```result
source: maurer2024computing
item: Lemma 4.4
status: formalized with changes
lean: TensorCategory.CenterAlgorithm.inducedIsoOfConj
lean: TensorCategory.CenterAlgorithm.isCenterGenerating_of_conj

$I(V)\cong I(J\otimes V\otimes J^*)$ for invertible $J$, with the definition of invertibility of
EGNO.
```

**Theorem.** If $J$ is invertible and $W\cong J\otimes V\otimes J^*$, then $I(V)\cong I(W)$
[maurer2024computing; Lemma 4.4](@cite). Hence, if every simple object of $\mathcal C$ is isomorphic
to $J\otimes S_t\otimes J^*$ for some invertible $J$ and some $t$, then $S$ is center-generating.

```lean-decl
TensorCategory.CenterAlgorithm.IsInvertible
TensorCategory.CenterAlgorithm.inducedIsoOfConj
TensorCategory.CenterAlgorithm.isCenterGenerating_of_conj
```

By the adjunction $F\dashv I$ and the Yoneda lemma it suffices to give bijections
$\operatorname{Hom}_{\mathcal C}(F(Z),V)\cong\operatorname{Hom}_{\mathcal C}(F(Z),J\otimes V\otimes J^*)$
natural in $Z$. They come from the isomorphism $F(Z)\cong J\otimes F(Z)\otimes J^*$ given by
the coevaluation of $J$ and the half-braiding at $J$, and from $J\otimes-\otimes J^*$ being
bijective on morphisms.

```result
source: maurer2024computing
item: Algorithm 3
status: formalized
sort: 4.4.2
lean: TensorCategory.CenterAlgorithm.algorithm3_correct

Computes Hom-spaces of $\mathcal Z(\mathcal C)$ through the objects $I(S_j)$.
```

**Theorem.** Let $\mathcal Z(\mathcal C)$ be semisimple and $S$ center-generating, and for each $j$
let $A_j$ and $B_j$ span $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,I(S_j))$ and
$\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(S_j),Y)$. Then the composites $b\circ a$ with
$a\in A_j$ and $b\in B_j$ span $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$
[maurer2024computing; Algorithm 3](@cite).

```lean-decl
TensorCategory.CenterAlgorithm.algorithm3_correct
```

Write $X$ as a direct sum of simple objects. Each simple summand embeds into some $I(S_j)$, and the
embedding has a left inverse, so the component of a morphism $X\to Y$ at the summand factors through
$I(S_j)$.

!!! note "Comparison with the literature"
    [maurer2024computing; Definition 4.3](@citet) ask for subquotients instead of subobjects. If
    $\mathcal Z(\mathcal C)$ is semisimple, a simple subquotient is a subobject; this is not
    formalized. They call $J$ invertible if $J\otimes J^*\cong\mathbf 1$; we have not formalized
    that this agrees with [EGNO; Definition 2.11.1](@citet) in a fusion category. Their proof of
    Lemma 4.4 compares the half-braidings of $I(V)$ and $I(J\otimes V\otimes J^*)$ summand by
    summand.

## Half-braidings from their values on simple objects

In a semisimple category a half-braiding is determined by its values on the simple objects. This
reduces the description of an object of $\mathcal Z(\mathcal C)$ to finitely many morphisms in
$\mathcal C$.

```result
source: maurer2024computing
item: Lemma 3.1
status: formalized
lean: TensorCategory.halfBraidingEquiv
lean: TensorCategory.hexagonFamily_of_span
lean: TensorCategory.familyDecomp_of_simples

A half-braiding is determined by its values on the simple objects, and values satisfying the
equations (3.3) define a half-braiding.
```

```result
source: mueger2003subfactors2
item: Lemma 3.3
status: formalized with changes
lean: TensorCategory.halfBraidingEquiv
lean: TensorCategory.hexagonFamily_of_span
lean: TensorCategory.familyDecomp_of_simples

A half-braiding is determined by its values on the simple objects.
```

**Theorem.** Let $\mathcal C$ be a semisimple rigid monoidal category over $k$, let $X_i$, $i\in\Gamma$,
be objects of $\mathcal C$ such that every simple object is isomorphic to some $X_i$, and let
$X_0\cong\mathbf 1$. Let $Z$ be an object of $\mathcal C$. Restriction to the $X_i$ is a bijection
between half-braidings on $Z$ and families of morphisms $\gamma_i\colon Z\otimes X_i\to X_i\otimes Z$
such that $\gamma_0$ is given by the unitors and for all $i,j,l\in\Gamma$ and
$t\colon X_l\to X_i\otimes X_j$
```math
(\mathrm{id}_{X_i}\otimes\gamma_j)\circ a_{X_i,Z,X_j}\circ(\gamma_i\otimes\mathrm{id}_{X_j})\circ
a^{-1}_{Z,X_i,X_j}\circ(\mathrm{id}_Z\otimes t)=a_{X_i,X_j,Z}\circ(t\otimes\mathrm{id}_Z)\circ\gamma_l.
```
Both sides are linear in $t$, so it suffices to check this for $t$ in a basis of
$\operatorname{Hom}(X_l,X_i\otimes X_j)$.

```lean-decl
TensorCategory.halfBraidingEquiv
TensorCategory.hexagonFamily_of_span
TensorCategory.familyDecomp_of_simples
```

The condition with $X_j\cong\mathbf 1$ says that the $\gamma_i$ are natural with respect to
morphisms $X_i\to X_j$. For an object $Y$ choose morphisms $p_m\colon Y\to X_{a(m)}$ and
$q_m\colon X_{a(m)}\to Y$ with $\sum_m q_m\circ p_m=\mathrm{id}_Y$, and put
$\gamma_Y=\sum_m(q_m\otimes\mathrm{id}_Z)\circ\gamma_{a(m)}\circ(\mathrm{id}_Z\otimes p_m)$. Then
$\gamma_Y\circ(\mathrm{id}_Z\otimes f)=(f\otimes\mathrm{id}_Z)\circ\gamma_i$ for every
$f\colon X_i\to Y$, and a morphism out of $Z\otimes Y$ is determined by its composites with all
$\mathrm{id}_Z\otimes f$. This gives that $\gamma$ is natural, unital and satisfies the hexagon, the
last after decomposing $X_i\otimes X_j$. A natural, monoidal and unital family is invertible at
every object with a dual, see [Duals](Center.md#Duals), so $\gamma$ is a half-braiding.

!!! note "Comparison with the literature"
    [mueger2003subfactors2; Lemma 3.3](@citet) has no unit condition and relates the families
    above to natural families satisfying the hexagon, invertible or not. His proof uses that the
    endomorphisms of a simple object are scalars, over an algebraically closed field, to obtain the
    naturality on the simple objects. We obtain it from the unit condition.
    [maurer2024computing; Remark 3.2](@citet) say that the algebraically closed base field plays
    no role in Müger's proof; it is used there for this naturality. Lemma 3.1 of
    [maurer2024computing](@cite) holds over every field, since it contains the unit condition.

## A certificate for the simple objects

The simple objects of $\mathcal Z(\mathcal C)$ can be certified by linear algebra in
$\mathcal Z(\mathcal C)$, a test that finite-dimensional algebras are division algebras, and
arithmetic with the fusion rules of $\mathcal C$. Let $\mathcal C$ be a pivotal fusion
category over $k$ with $\dim(\mathcal C)\neq0$ and simple objects $X_1,\dots,X_n$. For an object $A$
of $\mathcal C$ write $[A:X_i]=\dim_k\operatorname{Hom}_{\mathcal C}(X_i,A)$. The center need not be
split over $k$: a simple object of $\mathcal Z(\mathcal C)$ can have an endomorphism ring larger
than $k$.

**Theorem.** Let $Z_1,\dots,Z_m$ be objects of $\mathcal Z(\mathcal C)$ and
$d_a=\dim_k\operatorname{End}_{\mathcal Z(\mathcal C)}(Z_a)$, such that

1. $\operatorname{End}_{\mathcal Z(\mathcal C)}(Z_a)$ is a division ring for all $a$: $d_a\neq0$, and
   every nonzero endomorphism of $Z_a$ is an isomorphism;
2. $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z_a,Z_b)=0$ for $a\neq b$;
3. $\sum_a\sum_i[F(Z_a):X_i]^2/d_a=\sum_i[F(I(X_i)):X_i]$.

Then $Z_1,\dots,Z_m$ are representatives of the isomorphism classes of simple objects of
$\mathcal Z(\mathcal C)$.

```lean-decl
TensorCategory.Induction.certificate
```

In particular $\mathcal Z(\mathcal C)$ is split if and only if $d_a=1$ for all $a$. In that case
condition 1 holds automatically and 3 reads $\sum_a\sum_i[F(Z_a):X_i]^2=\sum_i[F(I(X_i)):X_i]$.

```lean-decl
TensorCategory.Induction.certificate_split
```

The right side of 3 depends only on $\mathcal C$:
$[F(I(X_i)):X_i]=\sum_j[(X_j\otimes X_i)\otimes X_j^*:X_i]$.

```lean-decl
TensorCategory.Induction.mult_obj
```

By 1 and the semisimplicity of $\mathcal Z(\mathcal C)$ each $Z_a$ is simple, and by 2 the $Z_a$
are pairwise non-isomorphic. By the adjunction $F\dashv I$,
$\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z_a,I(X_i))=[F(Z_a):X_i]$ and
$\dim\operatorname{End}_{\mathcal Z(\mathcal C)}(I(X_i))=[F(I(X_i)):X_i]$. Let $X$ be an object of
$\mathcal Z(\mathcal C)$, $X\cong\bigoplus_pT_p$ with simple $T_p$, and let $c_a$ be the number of
$T_p$ isomorphic to $Z_a$. Then $\dim\operatorname{Hom}(Z_a,X)=c_ad_a$, so
$\sum_a\dim\operatorname{Hom}(Z_a,X)^2/d_a=\sum_ac_a^2d_a$. This is the part of
$\dim\operatorname{End}(X)=\sum_{p,q}\dim\operatorname{Hom}(T_p,T_q)$ coming from the $T_p$ that are
isomorphic to some $Z_a$. Hence
$\sum_a\dim\operatorname{Hom}(Z_a,X)^2/d_a\le\dim\operatorname{End}(X)$, with strict inequality if
$X$ has a simple summand that is not isomorphic to any $Z_a$. Every simple object of
$\mathcal Z(\mathcal C)$ is a summand of some $I(X_i)$, so 3 excludes a simple object that is not
isomorphic to any $Z_a$.

```lean-decl
TensorCategory.simple_of_isIso_of_ne_zero
TensorCategory.sum_sq_div_finrank_le
TensorCategory.Induction.finrank_hom_induced
```

Condition 1 cannot be weakened to a condition on $d_a$ alone: for a simple $Z$, the object
$Z\oplus Z$ satisfies 2 and contributes to 3 exactly as $Z$ does.

The theorem takes the $Z_a$ as objects of $\mathcal Z(\mathcal C)$. A computer program produces
objects $Z_a$ of $\mathcal C$ together with the values $\gamma_{a,i}\colon Z_a\otimes X_i\to
X_i\otimes Z_a$ of their half-braidings on the simple objects. In these terms the certificate reads
as follows. Let $X_{i_0}\cong\mathbf 1$.

**Theorem.** Let $Z_1,\dots,Z_m$ be objects of $\mathcal C$ and
$\gamma_{a,i}\colon Z_a\otimes X_i\to X_i\otimes Z_a$ morphisms. Let $E_a$ be the algebra of
morphisms $f\colon Z_a\to Z_a$ with
$(\mathrm{id}_{X_i}\otimes f)\circ\gamma_{a,i}=\gamma_{a,i}\circ(f\otimes\mathrm{id}_{X_i})$ for all
$i$, and $d_a=\dim_kE_a$. Suppose that

1. the $\gamma_{a,i}$ satisfy the equations of the previous section for $t$ in a basis of each
   $\operatorname{Hom}(X_l,X_i\otimes X_j)$, and $\gamma_{a,i_0}$ is given by the unitors;
2. $E_a$ is a division algebra: $d_a\neq0$, and every nonzero element of $E_a$ is an isomorphism;
3. for $a\neq b$, the only morphism $f\colon Z_a\to Z_b$ with
   $(\mathrm{id}_{X_i}\otimes f)\circ\gamma_{a,i}=\gamma_{b,i}\circ(f\otimes\mathrm{id}_{X_i})$ for
   all $i$ is $0$;
4. $\sum_a\sum_i[Z_a:X_i]^2/d_a=\sum_i[F(I(X_i)):X_i]$.

Then the $\gamma_{a,i}$ extend to unique half-braidings on the $Z_a$, and the resulting objects are
representatives of the isomorphism classes of simple objects of $\mathcal Z(\mathcal C)$. For a
split center, 2 is replaced by $d_a=1$ and 4 by $\sum_a\sum_i[Z_a:X_i]^2=\sum_i[F(I(X_i)):X_i]$.

```lean-decl
TensorCategory.Induction.certificate_of_families
TensorCategory.Induction.certificate_of_families_split
TensorCategory.centerHomEquiv
```

By the previous section the $\gamma_{a,i}$ extend uniquely to half-braidings. A morphism of
$\mathcal C$ between two central objects is a morphism in $\mathcal Z(\mathcal C)$ if it commutes
with the half-braidings at the simple objects, since both sides are natural, and its inverse in
$\mathcal C$ is then a morphism in $\mathcal Z(\mathcal C)$ as well. So 2 and 3 are conditions 1
and 2 of the previous theorem.
