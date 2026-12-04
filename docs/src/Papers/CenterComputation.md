# Computing the center of a fusion category

This page certifies [maurer2024computing](@cite). It lists the statements, explicit formulas and
algorithms of the paper on which the paper and its implementation in TensorCategories.jl rely,
together with their status. A statement is *formalized* if Lean checks it in the form of the paper,
and *formalized with correction* if the form in the paper had to be changed.

Below each statement are the Lean declarations that formalize it; each links to its source, at the
commit from which this manual was built. The objects and conventions used here are explained in
[Duals](../TensorCategory/Duals.md), [Pivotal and spherical categories](../TensorCategory/Pivotal.md),
[The center](../TensorCategory/Center.md) and [Scalar extension](../TensorCategory/ScalarExtension.md),
which also sketch the proofs. In the code, the center is in `Ulthiel/TensorCategory/Center*.lean`,
the induction functor in `Ulthiel/TensorCategory/Induction.lean`, and scalar extension in
`Ulthiel/TensorCategory/ScalarExtension*.lean`, `Ulthiel/TensorCategory/Karoubi*.lean` and
`Ulthiel/RingTheory/SemisimpleBaseChange.lean`.

Let $\mathcal C$ be a pivotal fusion category over a field $k$ with $\dim(\mathcal C)\neq0$, as in
[maurer2024computing; Assumption 4.1](@cite). Let $X_1,\dots,X_n$ be its simple objects up to
isomorphism, $F\colon\mathcal Z(\mathcal C)\to\mathcal C$ the forgetful functor and $I$ the induction
functor.

## Results of the paper

**Equation (4.3)** (formalized). The half-braiding of $I(V)$ at $W$ has the component
$\sum(f\otimes\operatorname{id}_V)\otimes g$ from the summand $i$ to the summand $j$, with
associators, where $f$ runs through a basis of $\operatorname{Hom}(X_i,W\otimes X_j)$ and $g$
corresponds to the dual basis of $\operatorname{Hom}(W\otimes X_j,X_i)$ under
$\operatorname{Hom}(W\otimes X_j,X_i)\cong\operatorname{Hom}(X_i^*\otimes W,X_j^*)$. The basis may
come from any decomposition of $W\otimes X_j$ into simple objects. [bruguieres2013center; Section 2](@citet)
give the formula without associators.

```lean-decl
TensorCategory.Induction.induced_halfBraiding_component
TensorCategory.Induction.inductionFunctor
```

**Formulas (4.4)–(4.7)** (formalized). Let $\iota_i$ and $p_i$ be the inclusion and projection of
the summand $(X_i\otimes V)\otimes X_i^*$ of $F(I(V))$. The bijection
$\operatorname{Hom}_{\mathcal C}(F(Z),V)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,I(V))$ of
the adjunction $F\dashv I$ is $f\mapsto\sum_i\iota_i\circ\sigma_i(f)$ (4.6), with $\sigma_i(f)$ as
in (4.7). The bijection
$\operatorname{Hom}_{\mathcal C}(V,F(Z))\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Z)$ of
the adjunction $I\dashv F$ is $f\mapsto\sum_i\dim_R(X_i)\,\varphi_i(f)\circ p_i$ (4.4), with
$\varphi_i(f)$ as in (4.5). Here $\dim_R(X_i)=\dim(X_i^*)$, and
$\operatorname{ev}_{X_i^*}\circ(\psi_{X_i}\otimes\operatorname{id})$ in (4.5) is the pivotal
evaluation of $X_i$.

```lean-decl
TensorCategory.Induction.sigmaMT
TensorCategory.Induction.adjunction_homEquiv_f
TensorCategory.Induction.phiMT
TensorCategory.Induction.adjunctionLeft_homEquiv_symm_f
```

**Algorithms 1 and 2** (formalized). A list $S_1,\dots,S_l$ of objects of $\mathcal C$ is
*center-generating* if every simple object of $\mathcal Z(\mathcal C)$ is a subobject of some
$I(S_i)$ (Definition 4.3). Algorithm 1 runs through the simple objects $X_i$ and keeps a simple
subobject of $I(X_i)$ unless it is isomorphic to one kept before. Algorithm 2 runs through a
center-generating list and keeps a simple subobject $Z$ of $I(S_i)$ if
$\operatorname{Hom}_{\mathcal C}(F(Z),S_t)=0$ for all $t<i$. We model both algorithms as functions
on lists. The decomposition of $I(X_i)$, respectively $I(S_i)$, is an input: a list of pairwise
non-isomorphic simple subobjects that contains every simple subobject up to isomorphism. The output
is then a list of pairwise non-isomorphic simple objects that contains every simple object of
$\mathcal Z(\mathcal C)$ up to isomorphism. The test in Algorithm 2 is correct because a simple
object $Z$ is a subobject of $I(V)$ if and only if $\operatorname{Hom}_{\mathcal C}(F(Z),V)\neq0$.
Neither algorithm needs a pivotal structure or $\dim(\mathcal C)\neq0$. The decomposition of
$I(X_i)$ is computed in the paper from its endomorphism algebra, which needs
$\mathcal Z(\mathcal C)$ to be semisimple; this holds under Assumption 4.1.

```lean-decl
TensorCategory.CenterAlgorithm.algorithm1
TensorCategory.CenterAlgorithm.algorithm1_correct
TensorCategory.CenterAlgorithm.IsCenterGenerating
TensorCategory.CenterAlgorithm.algorithm2
TensorCategory.CenterAlgorithm.algorithm2_correct
TensorCategory.CenterAlgorithm.exists_mono_induced_iff
```

Definition 4.3 asks for subquotients instead of subobjects. Under Assumption 4.1 the center is
semisimple, and then a simple subquotient is a subobject; this is not formalized.

**Lemma 4.4** (formalized). If $J$ is invertible and $W\cong J\otimes V\otimes J^*$, then
$I(V)\cong I(W)$. Hence representatives of the simple objects of $\mathcal C$ up to conjugation
$X\mapsto J\otimes X\otimes J^*$ by invertible objects form a center-generating list, as used in
Algorithm 2. We call $J$ invertible if its evaluation and coevaluation are isomorphisms
[EGNO; Definition 2.11.1]; the paper requires $J\otimes J^*\cong\mathbf 1$. We have not formalized
that the two definitions agree in a fusion category. The proof differs from the paper's: by the
adjunction $F\dashv I$ and the Yoneda lemma it suffices to give bijections
$\operatorname{Hom}_{\mathcal C}(F(Z),V)\cong\operatorname{Hom}_{\mathcal C}(F(Z),J\otimes V\otimes J^*)$
natural in $Z$, and these come from the isomorphism $F(Z)\cong J\otimes F(Z)\otimes J^*$ given by
the half-braiding.

```lean-decl
TensorCategory.CenterAlgorithm.IsInvertible
TensorCategory.CenterAlgorithm.inducedIsoOfConj
TensorCategory.CenterAlgorithm.isCenterGenerating_of_conj
```

**Algorithm 3** (formalized). Let $S_1,\dots,S_l$ be center-generating, and for each $j$ let
$A_j$ and $B_j$ span $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,I(S_j))$ and
$\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(S_j),Y)$. Then the composites $b\circ a$ with
$a\in A_j$ and $b\in B_j$ span $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$. This uses that
$\mathcal Z(\mathcal C)$ is semisimple, which holds under Assumption 4.1.

```lean-decl
TensorCategory.CenterAlgorithm.algorithm3_correct
```

The output of the implementation in TensorCategories.jl can be checked independently of these
algorithms by the recipe on [The center in TensorCategories.jl](../TensorCategoriesJl/Center.md).

**Sections 2.2 and 2.3** (formalized). Every weak fusion category has a coend; MT cite this
from the literature. For a fusion category, $\bigoplus_iX_i\otimes X_i^*$ is a coend (2.2). The
dimension of a spherical category with a coend is the left dimension of the coend (2.3); for a
pivotal fusion category it is $\sum_i\dim(X_i)\dim(X_i^*)$ (2.4). The coend of a weak fusion
category is formalized explicitly as $\bigoplus_iX_i^*\otimes_{\operatorname{End}(X_i)}X_i$.

```lean-decl
TensorCategory.coendDim
TensorCategory.Weak.hasCoend
TensorCategory.Split.isColimitCowedge
TensorCategory.Split.coendDim_eq_globalDim
```

**Section 2.4** (formalized). A braided spherical fusion category is modular if its S-matrix
$S_{ij}=\operatorname{Tr}(c_{X_j,X_i}c_{X_i,X_j})$ is invertible. The paper uses the same definition
for weak fusion categories. For these we use weak modularity instead: the trace pairing
$s([f],[g])=\operatorname{Tr}(c_{Y,X}c_{X,Y}(f\otimes g))$ on the space spanned by the classes of
all endomorphisms modulo commutators is nondegenerate. For fusion categories the two notions agree.
Over perfect $k$, a weak fusion category is weak modular if and only if its scalar extension to a
splitting field is modular. See [Modular categories](../TensorCategory/Modular.md).

```lean-decl
TensorCategory.sMatrix
TensorCategory.IsModular
TensorCategory.IsWeakModular
TensorCategory.isWeakModular_iff_isModular
TensorCategory.ScalarExt.isWeakModular_iff_isModular
```

**Section 5.1** (formalized with correction). Let $K/k$ be a field extension and $\mathcal D$ a
weak fusion category over $k$. If $k$ is perfect, the scalar extension
$\mathcal D\boxtimes K=\operatorname{Kar}(\mathcal D\otimes K)$ is a weak fusion category over
$K$. If $\mathcal D$ is fusion, $\mathcal D\boxtimes K$ is fusion for any $k$, and non-isomorphic
simple objects of $\mathcal D$ remain non-isomorphic in $\mathcal D\boxtimes K$. If $K$ is a
splitting field, that is, $\mathcal D\boxtimes K$ is split, then $\mathcal D\boxtimes K$ is fusion;
an algebraically closed $K$ is a splitting field. For perfect $k$ this applies to
$\mathcal D=\mathcal Z(\mathcal C)$, so $\mathcal Z(\mathcal C)\boxtimes K$, the category computed
by Algorithm 4, is weak fusion over $K$.

```lean-decl
TensorCategory.ScalarExt
TensorCategory.ScalarExt.isWeakFusion_of_perfectField
TensorCategory.ScalarExt.isFusion
TensorCategory.ScalarExt.isFusion_of_isSplit
TensorCategory.ScalarExt.isFusion_of_perfectField_of_isAlgClosed
TensorCategory.ScalarExt.simpleClassMap_bijective
TensorCategory.ScalarExt.isWeakFusion_scalarExtCenter
```

The paper does not discuss pivotal structures on $\mathcal C\boxtimes K$. The pivotal structure
of $\mathcal C$ gives one on $\mathcal C\boxtimes K$, spherical if that of $\mathcal C$ is, with
$\dim(\mathcal C\boxtimes K)=\dim(\mathcal C)$. So Theorem 2.1 applies to $\mathcal C\boxtimes K$,
see [Scalar extension](../TensorCategory/ScalarExtension.md). Moreover
$\mathcal Z(\mathcal C)\boxtimes K\simeq\mathcal Z(\mathcal C\boxtimes K)$ as braided monoidal
categories for $\dim(\mathcal C)\neq0$, so the category computed by Algorithm 4 is the center of
$\mathcal C\boxtimes K$.

```lean-decl
TensorCategory.centerScalarExt_isEquivalence
```

Not yet formalized:

* in Section 5.1, that summands of non-isomorphic simple objects of a non-split $\mathcal D$
  are non-isomorphic in $\mathcal D\boxtimes K$;
* Remark 5.1, Algorithms 4 and 5, Proposition 5.2;
* Theorem 1.1, which is a computer calculation.

## Results from the literature used in the paper

**Theorem 2.1** (formalized with correction), after [bruguieres2013center](@cite).
$\mathcal Z(\mathcal C)$ is a braided pivotal weak fusion category, and it is spherical if
$\mathcal C$ is. In particular $\mathcal Z(\mathcal C)$ is semisimple
[bruguieres2013center; Corollary 2.3](@cite).

```lean-decl
TensorCategory.Induction.isWeakFusion_center
TensorCategory.Center.isSpherical
```

If $\mathcal C$ is spherical and $\mathcal Z(\mathcal C)$ splits, then $\mathcal Z(\mathcal C)$ is
modular (formalized for perfect $k$). Without splitting, $\mathcal Z(\mathcal C)$ is weak modular,
and $\mathcal Z(\mathcal C)\boxtimes K$ is modular for algebraically closed $K$; see
[Modular categories](../TensorCategory/Modular.md).

```lean-decl
TensorCategory.Center.isModular_center
TensorCategory.Center.isWeakModular_center
TensorCategory.Center.isModular_scalarExt_center
```

Moreover $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$, with the dimension defined by the
coend as in (2.3), for spherical $\mathcal C$ over a perfect field. For split
$\mathcal Z(\mathcal C)$ this also holds for pivotal $\mathcal C$ and any field; see
[The center](../TensorCategory/Center.md).

```lean-decl
TensorCategory.coendDim_center
TensorCategory.Center.globalDim_center
TensorCategory.Center.globalDim_center_scalarExt
```

**Dimension in characteristic zero** (formalized). Section 2.5 notes that $\dim(\mathcal C)\neq0$
in characteristic zero, citing Etingof–Nikshych–Ostrik; see also [EGNO; Theorem 7.21.12](@cite).
Formalized for pivotal fusion categories over any field of characteristic zero, so Assumption 4.1
holds automatically there.

```lean-decl
TensorCategory.globalDim_ne_zero
```

**Lemma 3.1** [mueger2003subfactors2; Lemma 3.3](@cite): a half-braiding is determined by its values
on the simple objects. Not yet formalized.

**Lemma 4.2** (formalized). Every simple object of $\mathcal Z(\mathcal C)$ is a subobject of
$I(X_i)$ for some $i$. This holds for every fusion category $\mathcal C$.

```lean-decl
TensorCategory.Induction.exists_mono_induced
```

**Adjunctions** (formalized with correction). $F$ is left adjoint to $I$
[EGNO; Section 9.2](@cite); the inverse of the bijection
$\operatorname{Hom}_{\mathcal C}(F(Z),V)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,I(V))$ of
(4.6) is $g\mapsto p_1\circ g$, the projection to the summand of $\mathbf 1$. $I$ is left adjoint to
$F$ [bruguieres2013center; Theorem 2.1](@cite); the inverse of the bijection
$\operatorname{Hom}_{\mathcal C}(V,F(Z))\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Z)$ of
(4.4) is $g\mapsto g\circ\iota_1$, the restriction to the summand of $\mathbf 1$.

```lean-decl
TensorCategory.Induction.adjunction
TensorCategory.Induction.adjunction_homEquiv_symm_apply
TensorCategory.Induction.adjunctionLeft
TensorCategory.Induction.adjunctionLeft_homEquiv_apply
```

**Lemma 4.5** (formalized with correction). For objects $(X,\gamma_X)$ and $(Y,\gamma_Y)$ of
$\mathcal Z(\mathcal C)$, the averaging operator
```math
E(f)=\frac1{\dim(\mathcal C)}\sum_i\dim(X_i^*)\,
\operatorname{ptr}_{X_i}\bigl(\gamma_{Y,X_i}^{-1}\circ(\operatorname{id}_{X_i}\otimes f)\circ
\gamma_{X,X_i}\bigr)
```
maps $\operatorname{Hom}_{\mathcal C}(X,Y)$ onto $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$ and
is the identity on $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$.

```lean-decl
TensorCategory.Center.average
TensorCategory.Center.average_comm
TensorCategory.Center.average_eq_self
```

For $X=I(V)$ and a morphism $f\colon V\to Y$, the morphism (4.4) is
$\dim(\mathcal C)\,E(f\circ p_1)$, and the $i$-th summand of $E(f\circ p_1)$, restricted to
$(X_i\otimes V)\otimes X_i^*$, is $\dim(\mathcal C)^{-1}\dim(X_i^*)\,\varphi_i(f)$.

```lean-decl
TensorCategory.Induction.globalDim_smul_average
TensorCategory.Induction.ι_loop_self
```

## Corrections

!!! note "Theorem 2.1"
    The paper states that $\mathcal Z(\mathcal C)$ is pre-modular, which includes that its pivotal
    structure is spherical. For the pivotal structure inherited from $\mathcal C$ this holds if
    $\mathcal C$ is spherical, but not otherwise: $I(X)$ and its dual have the dimensions
    $\dim(X)\dim(\mathcal C)$ and $\dim(X^*)\dim(\mathcal C)$. This argument is not formalized. The
    paper does not use that $\mathcal Z(\mathcal C)$ is pre-modular. Relatedly, Section 2.7 assumes
    $\mathcal C$ spherical and Assumption 4.1 only pivotal; the results above hold under
    Assumption 4.1.

!!! note "Lemma 4.5"
    The paper uses the weights $\dim(X_i)$. Unless $\mathcal C$ is spherical, the weights have
    to be the right dimensions $\dim(X_i^*)$. Applied to the identity of a central object, the
    $i$-th summand is $\dim(X_i)$ times the identity, so $E(\operatorname{id})=\operatorname{id}$
    needs $\sum_iw_i\dim(X_i)=\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$. For the pivotal
    structure on $\operatorname{Vec}_{\mathbb Z/3}$ with dimensions $1,\zeta,\zeta^2$, $\zeta$ a
    primitive third root of unity, the weights $\dim(X_i)$ give $E(\operatorname{id})=0$. The
    corrected weights are those of (4.4).

!!! note "Section 2.1"
    The definition of a weak fusion category requires that $\mathbf 1$ is simple. Section 5.3
    uses $\operatorname{End}(\mathbf 1)=k$ for weak fusion categories in (5.3), and Section 5.1
    needs it: for
    $\mathcal C=\operatorname{Vec}_{\mathbb Q(i)}$ over $\mathbb Q$ the unit is simple with
    $\operatorname{End}(\mathbf 1)=\mathbb Q(i)$, and $\mathcal C\boxtimes\mathbb Q(i)$ has a
    unit with two simple summands, since $\mathbb Q(i)\otimes_{\mathbb Q}\mathbb Q(i)\cong
    \mathbb Q(i)^2$. The definition should require $\operatorname{End}(\mathbf 1)=k$, as
    [EGNO; Section 4.16](@citet) and [bruguieres2013center; Section 1G](@citet) do; this is the
    definition used here. It does not exclude non-split categories such as the representations
    of a finite group over $\mathbb Q$.

!!! note "Section 5.1"
    The paper states that $\operatorname{Kar}(\mathcal C\otimes K)$ is semisimple for every
    semisimple $\mathcal C$. This needs that the endomorphism algebras of $\mathcal C$ remain
    semisimple under base change, which holds if $k$ is perfect but not in general: for
    $k=\mathbb F_p(t)$, $L=k(t^{1/p})$ and $\mathcal C=\operatorname{Vec}_L$, the algebra
    $\operatorname{End}(\mathbf 1)\otimes_kL=L\otimes_kL$ has nonzero nilpotent elements. The
    statement holds for perfect $k$, and for arbitrary $k$ if $\mathcal C$ is split; both cases
    are formalized.

!!! note "Section 2.4"
    For a weak fusion category, the n×n matrix $S$ is the Gram matrix of the trace pairing on the
    span of the classes $[\operatorname{id}_{X_i}]$, which is a proper subspace if the center of some
    $\operatorname{End}(X_i)$ is larger than $k$. For the center of the Ising category over
    $\mathbb Q(\sqrt2)$ in Theorem 1.1, $S$ is a 5×5 matrix, while the center has nine simple
    objects over $\mathbb Q(\xi_{16})$ and hence a nine-dimensional trace space. We do not know whether the
    invertibility of $S$ is equivalent to modularity after scalar extension. The paper's statement
    after (2.5) that a modular category in its sense is modular in the sense of
    [bruguieres2013center; Section 3E](@citet) is covered by [bruguieres2013center; Remark 3.4](@cite)
    only for split categories.

!!! note "Inverses after (4.4) and (4.6)"
    The paper gives the inverses as $g\mapsto p_1\circ g$ after (4.4) and $g\mapsto\iota_1\circ g$
    after (4.6). The projection $p_1$ and the inclusion $\iota_1$ are interchanged; the correct
    inverses are stated above.
