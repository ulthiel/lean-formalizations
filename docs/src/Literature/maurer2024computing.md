# Computing the center of a fusion category

[maurer2024computing](@citet) give algorithms for the simple objects of the Drinfeld center of a
fusion category, implemented in TensorCategories.jl. The results are listed under the paper's
numbering, including the results it quotes from the literature. The output of the implementation can be checked independently of the
algorithms by the
[certificate for the simple objects of the center](../TensorCategory/CenterSimples.md#A-certificate-for-the-simple-objects).

## Results

**Equation (1.2).** A half-braiding of $X$ is a family of isomorphisms $\gamma_X(Y)\colon X\otimes Y\to Y\otimes X$, natural in $Y$.\
Status: Formalized\
Manual: [The Drinfeld center › Half-braidings and the center](../TensorCategory/Center.md#Half-braidings-and-the-center)\
Lean: [`CategoryTheory.HalfBraiding`](@lean)

**Equation (1.3).** A half-braiding $\gamma_X$ satisfies $a_{Y,Z,X}\circ\gamma_X(Y\otimes Z)\circ a_{X,Y,Z}=(\mathrm{id}_Y\otimes\gamma_X(Z))\circ a_{Y,X,Z}\circ(\gamma_X(Y)\otimes\mathrm{id}_Z)$.\
Status: Formalized\
Manual: [The Drinfeld center › Half-braidings and the center](../TensorCategory/Center.md#Half-braidings-and-the-center)\
Lean: [`TensorCategory.Center.halfBraiding_hexagon`](@lean)

**Equation (1.4).** A morphism of the center is a morphism of the underlying objects that commutes with the half-braidings.\
Status: Formalized\
Manual: [The Drinfeld center › Half-braidings and the center](../TensorCategory/Center.md#Half-braidings-and-the-center)\
Lean: [`CategoryTheory.Center.Hom`](@lean)

**Section 1, after Equation (1.4).** The half-braidings define the braiding of $\mathcal Z(\mathcal C)$.\
Status: Formalized\
Manual: [The Drinfeld center › Half-braidings and the center](../TensorCategory/Center.md#Half-braidings-and-the-center)\
Lean: [`TensorCategory.Center.braiding_hom_f`](@lean)

**Section 2.1.** Split categories and (weak) fusion categories.\
Status: Formalized with correction (see the [correction](#correction-section-2.1))\
Manual: [Fusion categories › Fusion and weak fusion categories](../TensorCategory/Fusion.md#Fusion-and-weak-fusion-categories)\
Lean: [`TensorCategory.IsMultifusion`](@lean), [`TensorCategory.IsFusion`](@lean)

**Sections 2.2 and 2.3.** The coend of a fusion category and of a weak fusion category, and the dimension defined by the coend.\
Status: Formalized more generally (for semisimple rigid categories with finitely many simple objects; with an explicit coend)\
Manual: [The dimension of the center › The coend of a rigid category](../TensorCategory/CenterDimension.md#The-coend-of-a-rigid-category)\
Lean: [`TensorCategory.Weak.isColimitCowedge`](@lean), [`TensorCategory.Weak.hasCoend`](@lean), [`TensorCategory.Split.isColimitCowedge`](@lean), [`TensorCategory.Split.coendDim_eq_globalDim`](@lean), [`TensorCategory.coendDim`](@lean), [`TensorCategory.Center.globalDim`](@lean)

**Section 2.4.** Modular categories.\
Status: Formalized with correction (see the [correction](#correction-section-2.4))\
Manual: [Modular categories › Modular and weak modular categories](../TensorCategory/Modular.md#Modular-and-weak-modular-categories)\
Lean: [`TensorCategory.sMatrix`](@lean), [`TensorCategory.IsWeakModular`](@lean), [`TensorCategory.isNondegenerate_iff_det_sMatrix_ne_zero`](@lean), [`TensorCategory.isWeakModular_iff_isModular`](@lean)

**Section 2.5.** $\dim(\mathcal C)\neq0$ in characteristic zero.\
Status: Formalized\
Manual: [Semisimplicity of the center › The dimension in characteristic zero](../TensorCategory/CenterSemisimple.md#The-dimension-in-characteristic-zero)\
Lean: [`TensorCategory.fusionMatrix`](@lean), [`TensorCategory.fusionMatrix_eigen`](@lean), [`TensorCategory.fusionMatrix_dual`](@lean), [`TensorCategory.squaredNorm_pos`](@lean), [`TensorCategory.globalDim_ne_zero`](@lean), [`TensorCategory.isWeakFusion_center_of_charZero`](@lean)

**Theorem 2.1.** $\mathcal Z(\mathcal C)$ is a weak fusion category.\
Status: Formalized\
Manual: [The induction functor › The center is a weak fusion category](../TensorCategory/CenterInduction.md#The-center-is-a-weak-fusion-category)\
Lean: [`TensorCategory.Induction.hasFinitelyManySimples_center`](@lean), [`TensorCategory.Induction.isWeakFusion_center`](@lean)

**Theorem 2.1.** $\mathcal Z(\mathcal C)$ is pre-modular.\
Status: Formalized with correction (see the [correction](#correction-theorem-2.1))\
Manual: [The Drinfeld center › The pivotal structure of the center](../TensorCategory/Center.md#The-pivotal-structure-of-the-center)\
Lean: [`TensorCategory.Center.isSpherical`](@lean)

**Theorem 2.1.** $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$.\
Status: Partially formalized (for spherical $\mathcal C$ over a perfect field)\
Manual: [The dimension of the center › The dimension of the center via the coend](../TensorCategory/CenterDimension.md#The-dimension-of-the-center-via-the-coend)\
Lean: [`TensorCategory.coendDim_center`](@lean)

**Theorem 2.1.** If $\mathcal Z(\mathcal C)$ splits, it is modular.\
Status: Formalized with correction (see the [correction](#correction-theorem-2.1))\
Manual: [Modularity of centers › The center of a spherical fusion category](../TensorCategory/ModularCenter.md#The-center-of-a-spherical-fusion-category)\
Lean: [`TensorCategory.Center.isWeakModular_center`](@lean), [`TensorCategory.Center.isModular_center`](@lean), [`TensorCategory.Center.isModular_scalarExt_center`](@lean)

**Lemma 3.1.** A half-braiding is determined by its values on the simple objects, and values satisfying the equations (3.3) define a half-braiding.\
Status: Formalized more generally (for any family through which every object decomposes)\
Manual: [Computing the simple objects of the center › Half-braidings from their values on simple objects](../TensorCategory/CenterSimples.md#Half-braidings-from-their-values-on-simple-objects)\
Lean: [`TensorCategory.halfBraidingEquiv`](@lean), [`TensorCategory.hexagonFamily_of_span`](@lean), [`TensorCategory.familyDecomp_of_simples`](@lean)

**Equation (4.2).** The underlying object of the induced object is $FI(V)=\bigoplus_i(X_i\otimes V)\otimes X_i^*$.\
Status: Formalized\
Manual: [The induction functor › The induced objects](../TensorCategory/CenterInduction.md#The-induced-objects)\
Lean: [`TensorCategory.Induction.induced`](@lean)

**Equation (4.3).** The half-braiding of $I(V)$.\
Status: Formalized\
Manual: [The induction functor › The induced objects](../TensorCategory/CenterInduction.md#The-induced-objects)\
Lean: [`TensorCategory.Induction.halfBraiding`](@lean), [`TensorCategory.Induction.induced_halfBraiding_component`](@lean), [`TensorCategory.Decomp.sum_bilin_eq`](@lean)

**Equations (4.4)–(4.7).** The bijections of the adjunctions $F\dashv I$ and $I\dashv F$.\
Status: Formalized more generally (without pivotal structure or condition on the dimension)\
Manual: [The induction functor › Explicit formulas for the adjunctions](../TensorCategory/CenterInduction.md#Explicit-formulas-for-the-adjunctions)\
Lean: [`TensorCategory.Induction.sigmaMT`](@lean), [`TensorCategory.Induction.adjunction_homEquiv_f`](@lean), [`TensorCategory.Induction.phiMT`](@lean), [`TensorCategory.Induction.adjunctionLeft_homEquiv_symm_f`](@lean)

**Inverses after Equations (4.4) and (4.6).** The inverses of the bijections (4.4) and (4.6), described through the summand $\mathbf 1\otimes V\otimes\mathbf 1^*$ of $I(V)$.\
Status: Formalized with correction (see the [correction](#correction-inverses-after-equations-4.4-and-4.6))\
Manual: [The induction functor › Induction is right adjoint to the forgetful functor](../TensorCategory/CenterInduction.md#Induction-is-right-adjoint-to-the-forgetful-functor)\
Lean: [`TensorCategory.Induction.adjunctionLeft_homEquiv_apply`](@lean), [`TensorCategory.Induction.adjunction_homEquiv_symm_apply`](@lean)

**Lemma 4.2.** Every simple object of $\mathcal Z(\mathcal C)$ is a subobject of some $I(X_i)$.\
Status: Formalized more generally (without pivotal structure or condition on the dimension)\
Manual: [The induction functor › Simple objects of the center lie in induced objects](../TensorCategory/CenterInduction.md#Simple-objects-of-the-center-lie-in-induced-objects)\
Lean: [`TensorCategory.Induction.exists_mono_induced`](@lean)

**Algorithm 1.** Computes the simple objects of $\mathcal Z(\mathcal C)$ from the simple subobjects of the $I(X_i)$.\
Status: Formalized more generally (without pivotal structure or condition on the dimension)\
Manual: [Computing the simple objects of the center › Algorithms for the simple objects](../TensorCategory/CenterSimples.md#Algorithms-for-the-simple-objects)\
Lean: [`TensorCategory.CenterAlgorithm.algorithm1`](@lean), [`TensorCategory.CenterAlgorithm.algorithm1_correct`](@lean)

**Definition 4.3.** Center-generating lists, with subobjects instead of subquotients.\
Status: Formalized\
Manual: [Computing the simple objects of the center › Algorithms for the simple objects](../TensorCategory/CenterSimples.md#Algorithms-for-the-simple-objects)\
Lean: [`TensorCategory.CenterAlgorithm.IsCenterGenerating`](@lean)

**Lemma 4.4.** $I(V)\cong I(J\otimes V\otimes J^*)$ for invertible $J$, with the definition of invertibility of EGNO.\
Status: Formalized more generally (without pivotal structure or condition on the dimension)\
Manual: [Computing the simple objects of the center › Center-generating lists from invertible objects](../TensorCategory/CenterSimples.md#Center-generating-lists-from-invertible-objects)\
Lean: [`TensorCategory.CenterAlgorithm.inducedIsoOfConj`](@lean), [`TensorCategory.CenterAlgorithm.isCenterGenerating_of_conj`](@lean)

**Section 4.2, after Lemma 4.4.** Representatives of the orbits of the simple objects under conjugation by invertible objects form a set of center-generating simples.\
Status: Formalized more generally (without pivotal structure or condition on the dimension)\
Manual: [Computing the simple objects of the center › Center-generating lists from invertible objects](../TensorCategory/CenterSimples.md#Center-generating-lists-from-invertible-objects)\
Lean: [`TensorCategory.CenterAlgorithm.isCenterGenerating_of_conj`](@lean)

**Algorithm 2.** Computes the simple objects of $\mathcal Z(\mathcal C)$ from a center-generating list.\
Status: Formalized more generally (without pivotal structure or condition on the dimension)\
Manual: [Computing the simple objects of the center › Algorithms for the simple objects](../TensorCategory/CenterSimples.md#Algorithms-for-the-simple-objects)\
Lean: [`TensorCategory.CenterAlgorithm.algorithm2`](@lean), [`TensorCategory.CenterAlgorithm.algorithm2_correct`](@lean), [`TensorCategory.CenterAlgorithm.exists_mono_induced_iff`](@lean)

**Algorithm 3.** Computes Hom-spaces of $\mathcal Z(\mathcal C)$ through the objects $I(S_j)$.\
Status: Formalized\
Manual: [Computing the simple objects of the center › Morphism spaces of the center](../TensorCategory/CenterSimples.md#Morphism-spaces-of-the-center)\
Lean: [`TensorCategory.CenterAlgorithm.algorithm3_correct`](@lean)

**Lemma 4.5.** The averaging operator onto $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$.\
Status: Formalized with correction (see the [correction](#correction-lemma-4.5))\
Manual: [Semisimplicity of the center › The averaging operator](../TensorCategory/CenterSemisimple.md#The-averaging-operator)\
Lean: [`TensorCategory.Center.average`](@lean), [`TensorCategory.Center.average_comm`](@lean), [`TensorCategory.Center.average_id`](@lean), [`TensorCategory.Center.average_comp_left`](@lean), [`TensorCategory.Center.average_eq_self`](@lean)

**Section 5.1.** The scalar extension $\mathcal D\boxtimes K=\operatorname{Kar}(\mathcal D\otimes K)$ of a weak fusion category $\mathcal D$, and that non-isomorphic simple objects of a fusion category remain non-isomorphic, which is in the section on pivotal structures.\
Status: Formalized with correction (see the [correction](#correction-section-5.1))\
Manual: [Scalar extension › Non-split categories over a perfect field](../TensorCategory/ScalarExtension.md#Non-split-categories-over-a-perfect-field)\
Lean: [`TensorCategory.ExtendScalars`](@lean), [`TensorCategory.ExtendScalars.IsRegular`](@lean), [`TensorCategory.ScalarExt.isWeakFusion_of_perfectField`](@lean), [`TensorCategory.ScalarExt.isFusion_of_isSplit`](@lean), [`TensorCategory.ScalarExt.isFusion_of_perfectField_of_isAlgClosed`](@lean), [`TensorCategory.ScalarExt.simpleClassMap_bijective`](@lean)

**Algorithm 4.** The category in which Algorithm 4 computes: $\mathcal Z(\mathcal C)\boxtimes K$ is equivalent to $\mathcal Z(\mathcal C\boxtimes K)$, and $\mathcal C\boxtimes K$ is pivotal with $\dim(\mathcal C\boxtimes K)=\dim(\mathcal C)$. The paper does not discuss this.\
Status: Partially formalized (the facts about $\mathcal Z(\mathcal C)\boxtimes K$ the algorithm relies on)\
Manual: [Scalar extension › The center of the scalar extension](../TensorCategory/ScalarExtension.md#The-center-of-the-scalar-extension)\
Lean: [`TensorCategory.KaroubiMonoidal.centerKaroubiExtFullyFaithful`](@lean), [`TensorCategory.ExtendScalars.centerExtendFullyFaithful`](@lean), [`TensorCategory.centerScalarExt`](@lean), [`TensorCategory.centerScalarExtFullyFaithful`](@lean), [`TensorCategory.centerScalarExtBraided`](@lean), [`TensorCategory.centerScalarExt_isEquivalence`](@lean), [`TensorCategory.centerScalarExt_isEquivalence_of_charZero`](@lean), [`TensorCategory.ScalarExt.globalDim_eq`](@lean)

```correction
item: Section 2.1
status: formalized

The definition of a weak fusion category only requires that $\mathbf 1$ is simple. But (5.3) uses
$\operatorname{End}(\mathbf 1)=k$ for weak fusion categories, and Section 5.1 needs it: for
$\mathcal C=\operatorname{Vec}_{\mathbb Q(i)}$ over $\mathbb Q$ the unit is simple with
$\operatorname{End}(\mathbf 1)=\mathbb Q(i)$, and $\mathcal C\boxtimes\mathbb Q(i)$ has a unit with
two simple summands, since $\mathbb Q(i)\otimes_{\mathbb Q}\mathbb Q(i)\cong\mathbb Q(i)^2$. The
definition should require $\operatorname{End}(\mathbf 1)=k$, as [EGNO; Section 4.16](@citet) and
[bruguieres2013center; Section 1G](@citet) do; this is the definition of
[Fusion categories](../TensorCategory/Fusion.md). It does not exclude non-split categories such as
the representations of a finite group over $\mathbb Q$. The example is not formalized.

Lean: [`TensorCategory.IsWeakFusion`](@lean).
```

```correction
item: Section 2.4
status: not formalized

The paper states after (2.5) that a modular category in its sense is modular in the sense of
[bruguieres2013center; Section 3E](@citet), by [bruguieres2013center; Remark 3.4](@cite). That
remark treats braided pivotal fusion categories in the sense of [bruguieres2013center; Section 1G](@cite),
which are split. It does not cover modular weak fusion categories that are not split.
```

```correction
item: Theorem 2.1
status: formalized

The paper states that $\mathcal Z(\mathcal C)$ is pre-modular, which includes that its pivotal
structure is spherical. For the pivotal structure inherited from $\mathcal C$ this holds if
$\mathcal C$ is spherical, by the theorem on the
[pivotal structure of the center](../TensorCategory/Center.md#The-pivotal-structure-of-the-center), but not
otherwise: for the induction functor $I$ and an object $X$ of $\mathcal C$, the object $I(X)$ has
dimension $\dim(X)\dim(\mathcal C)$ and its dual has dimension $\dim(X^*)\dim(\mathcal C)$. For
the same reason, the statement that $\mathcal Z(\mathcal C)$ is modular if it splits needs
$\mathcal C$ spherical. The paper does not use that $\mathcal Z(\mathcal C)$ is pre-modular.
Section 2.7 of the paper assumes $\mathcal C$ spherical, Assumption 4.1 only pivotal; the results
of Section 4 hold under Assumption 4.1.

Lean: [`TensorCategory.Center.isSpherical`](@lean), [`TensorCategory.Center.isWeakModular_center`](@lean), [`TensorCategory.Center.isModular_center`](@lean).
```

```correction
item: Remark 3.2
status: formalized

For the invertibility of half-braidings given on the simple objects, the remark refers to
Lemma 2.2 of [mueger2003subfactors2](@cite). That paper has no Lemma 2.2; the statement is
[mueger2003subfactors2; Lemma 3.2](@cite).

Lean: [`TensorCategory.Center.lax_hom_inv`](@lean).
```

```correction
item: Inverses after Equations (4.4) and (4.6)
status: formalized

The paper gives the inverses of the bijections (4.4) and (4.6) as $g\mapsto p_1\circ g$ and
$g\mapsto\iota_1\circ g$, where $p_1$ and $\iota_1$ are the projection onto and the inclusion of
the summand $\mathbf 1\otimes V\otimes\mathbf 1^*$ of the induced object $I(V)$. The projection and
the inclusion are interchanged: the inverse of (4.4) restricts a morphism $I(V)\to Y$ to the
summand of $\mathbf 1$, and the inverse of (4.6) takes the component of a morphism $Z\to I(V)$ at
this summand, as in the theorems on the
[induction functor](../TensorCategory/CenterInduction.md).

Lean: [`TensorCategory.Induction.adjunctionLeft_homEquiv_apply`](@lean), [`TensorCategory.Induction.adjunction_homEquiv_symm_apply`](@lean).
```

```correction
item: Lemma 4.5
status: formalized

The paper states the averaging operator $E$, which projects $\operatorname{Hom}_{\mathcal C}(X,Y)$
onto $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$, for pivotal $\mathcal C$ with the weights
$\dim(X_i)$. Unless $\mathcal C$ is spherical, the weights have to be the right dimensions
$\dim(X_i^*)$. In both versions each summand, applied to the identity of a central object, is
$\dim(X_i)$ times the identity, so $E(\operatorname{id})=\operatorname{id}$ needs
$\sum_iw_i\dim(X_i)=\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$ for the weights $w_i$. For the
pivotal structure on $\operatorname{Vec}_{\mathbb Z/3}$ with dimensions $1,\zeta,\zeta^2$, for a
primitive third root of unity $\zeta$, the weights $\dim(X_i)$ give
$\sum_i\dim(X_i)^2=1+\zeta^2+\zeta^4=0$, so the average of the identity is $0$, while
$\dim(\mathcal C)=3$. The right dimensions are the weights $\dim_R(X_i)$ of (4.4). The corrected
operator is on [Semisimplicity of the center](../TensorCategory/CenterSemisimple.md).

Lean: [`TensorCategory.Center.average`](@lean), [`TensorCategory.Center.average_id`](@lean).
```

```correction
item: Section 5.1
status: formalized

The paper states that $\operatorname{Kar}(\mathcal C\otimes K)$ is semisimple for every semisimple
$\mathcal C$, and that it is weak fusion if $\mathcal C$ is. The first statement needs that the
endomorphism algebras of $\mathcal C$ remain semisimple under base change, which holds if $k$ is
perfect but not in general: for $k=\mathbb F_p(t)$, $L=k(t^{1/p})$ and
$\mathcal C=\operatorname{Vec}_L$, the algebra $\operatorname{End}(\mathbf 1)\otimes_kL=L\otimes_kL$
has nonzero nilpotent elements. The second statement needs in addition
$\operatorname{End}(\mathbf 1)=k$, see the correction to Section 2.1. Both statements hold for
perfect $k$, and for arbitrary $k$ if $\mathcal C$ is split; both cases are formalized, see
[Scalar extension](../TensorCategory/ScalarExtension.md).

Lean: [`TensorCategory.ExtendScalars.IsRegular`](@lean), [`TensorCategory.ScalarExt.isWeakFusion_of_perfectField`](@lean), [`TensorCategory.ScalarExt.isFusion_of_isSplit`](@lean).
```

```comment
item: Equation (2.2)

The paper defines the canonical coend of a rigid category as the coend of the functor
$(X,Y)\mapsto X\otimes Y^*$ and writes the coend of a fusion category as
$\bigoplus_iX_i\otimes X_i^*$. The formalization uses the functor $(X,Y)\mapsto X^*\otimes Y$, as
[bruguieres2013center; Section 3C](@citet) do, where $X^*$ is Mathlib's right dual, that is,
EGNO's left dual; the coend of a fusion category is then $\bigoplus_iX_i^*\otimes X_i$, see
[The dimension of the center](../TensorCategory/CenterDimension.md). For a pivotal category the
two coends are isomorphic via the pivotal structure, and the dimension is the same.

Lean: [`TensorCategory.dualTensor`](@lean), [`TensorCategory.Split.isColimitCowedge`](@lean).
```

```comment
item: Section 2.4

The paper defines a modular category as a pre-modular weak fusion category with invertible
S-matrix $S$. For a weak fusion category with simple objects $X_1,\dots,X_n$, this $n\times n$
matrix is the Gram matrix of the trace pairing on the span of the classes
$[\operatorname{id}_{X_i}]$, which is a proper subspace of $\operatorname{HH}_0(\mathcal C)$ if the
center of some $\operatorname{End}(X_i)$ is larger than $k$. For the center of the Ising category
over $\mathbb Q(\sqrt2)$ in Theorem 1.1 of the paper, $S$ is a 5×5 matrix, while the center has
nine simple objects over $\mathbb Q(\xi_{16})$ and hence a nine-dimensional trace space. We do not
know whether the invertibility of $S$ is equivalent to weak modularity.

The formalization uses the full trace pairing: a weak fusion category is weak modular if its trace
pairing is nondegenerate, see [Modular categories](../TensorCategory/Modular.md). Weak modularity
is modularity after scalar extension to a splitting field, and for a fusion category it is
modularity.

Lean: [`TensorCategory.IsWeakModular`](@lean), [`TensorCategory.isNondegenerate_iff_det_sMatrix_ne_zero`](@lean), [`TensorCategory.isWeakModular_iff_isModular`](@lean), [`TensorCategory.ScalarExt.isWeakModular_iff_isModular`](@lean).
```

```comment
item: Definition 4.3

The paper calls simple objects $S_1,\dots,S_l$ center-generating if every simple object of
$\mathcal Z(\mathcal C)$ is a subquotient of some $I(S_i)$. The formalization allows arbitrary
objects $S_i$ and asks for subobjects, see
[Computing the simple objects of the center](../TensorCategory/CenterSimples.md). The two definitions agree if
$\mathcal Z(\mathcal C)$ is semisimple; this is not formalized.

Lean: [`TensorCategory.CenterAlgorithm.IsCenterGenerating`](@lean).
```

```comment
item: Lemma 4.4

The paper calls an object $J$ invertible if $J\otimes J^*\cong\mathbf 1$. The formalization uses
[EGNO; Definition 2.11.1](@cite): evaluation and coevaluation of $J$ are isomorphisms. That the
two notions agree in a fusion category is not formalized.

Lean: [`TensorCategory.CenterAlgorithm.inducedIsoOfConj`](@lean).
```
