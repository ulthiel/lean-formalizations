# Tensor categories

[EGNO](@citet) is the standard reference for tensor categories in this manual. EGNO mostly work
over an algebraically closed field; the formalization works over an arbitrary field and assumes
instead that the category is split, see [Conventions](../TensorCategory/Conventions.md).

## Results

* **Definition 1.5.1** (formalized): Semisimple categories.
  [Manual](../TensorCategory/Fusion.md#Semisimple-and-split-categories), [`TensorCategory.IsSemisimple`](@lean)
* **Remark 2.4.9** (partially formalized: for pivotal structures, when $\operatorname{End}(\mathbf 1)=k$): If the unit isomorphisms of two monoidal functors are identities, the component at $\mathbf 1$ of a morphism of monoidal functors between them is the identity.
  [Manual](../TensorCategory/Pivotal.md#Dimensions-in-pivotal-fusion-categories), [`TensorCategory.pivot_unit`](@lean), [`TensorCategory.pivot_unit_of_isScalar`](@lean)
* **Definition 2.10.1** (formalized): Left duals.
  [Manual](../TensorCategory/Duals.md#Left-duals), [`TensorCategory.leftDual`](@lean), [`TensorCategory.ev`](@lean), [`TensorCategory.coev`](@lean)
* **Definition 2.10.2** (formalized): Right duals.
  [Manual](../TensorCategory/Duals.md#Right-duals), [`TensorCategory.rightDual`](@lean), [`TensorCategory.rightEv`](@lean), [`TensorCategory.rightCoev`](@lean)
* **Definition 2.10.11** (formalized): Rigid monoidal categories.
  [Manual](../TensorCategory/Duals.md#Right-duals), [`CategoryTheory.RigidCategory`](@lean)
* **Definition 2.11.1** (formalized): Invertible objects.
  [Manual](../TensorCategory/CenterSimples.md#Center-generating-lists-from-invertible-objects), [`TensorCategory.CenterAlgorithm.IsInvertible`](@lean)
* **Definitions 3.1.1, 3.1.3 and 3.1.7** (formalized): Multifusion and fusion rings.
  [Manual](../TensorCategory/GrothendieckRing.md#Multifusion-rings), [`TensorCategory.MultifusionRing`](@lean), [`TensorCategory.MultifusionRing.Elem`](@lean), [`TensorCategory.MultifusionRing.IsUnital`](@lean)
* **Proposition 3.1.4** (partially formalized: for multifusion rings): In a multifusion ring every $u_i$ is $0$ or $1$.
  [Manual](../TensorCategory/GrothendieckRing.md#The-unit-and-the-cyclic-symmetry), [`TensorCategory.MultifusionRing.unit_eq`](@lean)
* **Proposition 3.1.6** (partially formalized: for multifusion rings): $N_{ij}^{k^*}$ is invariant under cyclic permutations.
  [Manual](../TensorCategory/GrothendieckRing.md#The-unit-and-the-cyclic-symmetry), [`TensorCategory.MultifusionRing.N_cyclic`](@lean)
* **Theorem 3.2.1** (partially formalized: a variant for symmetric matrices): The Frobenius–Perron theorem.
  [Manual](../TensorCategory/FPdim.md#The-Frobenius–Perron-theorem-for-symmetric-matrices), [`Matrix.exists_pos_eigenvector_of_isSymm`](@lean), [`Matrix.eq_smul_of_mulVec_eq`](@lean), [`Matrix.eigenvalue_eq_of_nonneg`](@lean)
* **Definition 3.3.3** (partially formalized: for fusion rings): The Frobenius–Perron dimension.
  [Manual](../TensorCategory/FPdim.md#The-Frobenius–Perron-dimension-of-a-fusion-ring), [`TensorCategory.MultifusionRing.fpdim`](@lean), [`TensorCategory.MultifusionRing.exists_pos_eigenvector_leftMat`](@lean), [`TensorCategory.MultifusionRing.norm_le_fpdim`](@lean)
* **Proposition 3.3.4** (partially formalized: for fusion rings and fusion categories): $\operatorname{FPdim}(b_i)\ge1$ is an algebraic integer.
  [Manual](../TensorCategory/FPdim.md#Bounds-and-integrality), [`TensorCategory.MultifusionRing.one_le_fpdim`](@lean), [`TensorCategory.MultifusionRing.isIntegral_fpdim`](@lean)
* **Proposition 3.3.6** (partially formalized: (1) and (3), for fusion rings): $\operatorname{FPdim}$ is the unique ring homomorphism to $\mathbb R$ that is nonnegative on the basis.
  [Manual](../TensorCategory/FPdim.md#The-Frobenius–Perron-dimension-of-a-fusion-ring), [`TensorCategory.MultifusionRing.fpdimHom`](@lean), [`TensorCategory.MultifusionRing.eq_fpdimHom`](@lean)
* **Proposition 3.3.9** (partially formalized: for fusion rings and fusion categories): $\operatorname{FPdim}(b_{i^*})=\operatorname{FPdim}(b_i)$.
  [Manual](../TensorCategory/FPdim.md#Bounds-and-integrality), [`TensorCategory.MultifusionRing.fpdim_dual`](@lean)
* **Corollary 3.3.10** (partially formalized: only that the dual is a right inverse): If $\operatorname{FPdim}(b_i)=1$, then $b_ib_{i^*}=1$, for fusion rings.
  [Manual](../TensorCategory/FPdim.md#The-regular-element), [`TensorCategory.MultifusionRing.N_self_dual_of_fpdim_eq_one`](@lean)
* **Proposition 3.3.11** (partially formalized: for fusion rings): The regular element is an eigenvector of left multiplication.
  [Manual](../TensorCategory/FPdim.md#The-regular-element), [`TensorCategory.MultifusionRing.sum_N_fpdim`](@lean)
* **Definition 3.3.12** (partially formalized: for Grothendieck rings of fusion categories): The Frobenius–Perron dimension of a fusion category.
  [Manual](../TensorCategory/FPdim.md#The-Frobenius–Perron-dimension-of-a-fusion-category), [`TensorCategory.fpdimCat`](@lean)
* **Definition 4.1.1** (formalized): Multifusion and fusion categories.
  [Manual](../TensorCategory/Fusion.md#Fusion-categories-over-algebraically-closed-fields), [`TensorCategory.isWeakFusion_iff_isFusion`](@lean)
* **Example 4.1.2** (partially formalized: only the category Vec): Finite-dimensional vector spaces form a fusion category.
  [Manual](../TensorCategory/Fusion.md#Fusion-and-weak-fusion-categories), [`TensorCategory.Vec.isFusion`](@lean)
* **Section 4.5** (partially formalized: for fusion categories): The Frobenius–Perron dimension of an object of a ring category with left duals, defined through its class in $\operatorname{Gr}(\mathcal C)$.
  [Manual](../TensorCategory/FPdim.md#The-Frobenius–Perron-dimension-of-a-fusion-category), [`TensorCategory.fpdim`](@lean)
* **Definition 4.5.2** (partially formalized: for multifusion categories): The Grothendieck ring $\operatorname{Gr}(\mathcal C)$ with the multiplication $X_iX_j=\sum_k[X_i\otimes X_j:X_k]X_k$.
  [Manual](../TensorCategory/GrothendieckRing.md#The-Grothendieck-ring-of-a-multifusion-category), [`TensorCategory.grothendieckRing`](@lean), [`TensorCategory.toElem_tensor`](@lean)
* **Definition 4.7.1** (formalized): Left and right traces.
  [Manual](../TensorCategory/Pivotal.md#Traces-and-dimensions), [`TensorCategory.qtrace`](@lean), [`TensorCategory.leftTrace`](@lean), [`TensorCategory.rightTrace`](@lean)
* **Proposition 4.7.3 (1), (4)** (partially formalized: for traces of a pivotal structure with canonical unit component): Cyclicity of traces, and $\operatorname{Tr}^R(f)=\operatorname{Tr}^L(f^*)$, for traces with respect to a pivotal structure.
  [Manual](../TensorCategory/Pivotal.md#Properties-of-traces), [`TensorCategory.leftTrace_comp`](@lean), [`TensorCategory.rightTrace_comp`](@lean), [`TensorCategory.rightTrace_eq_leftTrace_dual`](@lean), [`TensorCategory.rightDim_eq_leftDim_dual`](@lean)
* **Proposition 4.7.3 (2)** (partially formalized: for traces with respect to a pivotal structure): $\operatorname{Tr}^L(a\oplus b)=\operatorname{Tr}^L(a)+\operatorname{Tr}^L(b)$.
  [Manual](../TensorCategory/Pivotal.md#Dimensions-in-pivotal-fusion-categories), [`TensorCategory.leftTrace_biproduct`](@lean)
* **Proposition 4.7.3 (3)** (formalized with correction): Multiplicativity of traces.
  [Manual](../TensorCategory/Pivotal.md#Properties-of-traces), [`TensorCategory.leftTrace_tensor`](@lean)
* **Definition 4.7.7** (formalized): Pivotal structures.
  [Manual](../TensorCategory/Pivotal.md#Pivotal-structures), [`TensorCategory.doubleDualTensorHom`](@lean), [`TensorCategory.PivotalCategory`](@lean)
* **Exercise 4.7.9** (partially formalized: only the first claim, for a pivotal structure canonical at the unit): $a_{X^*}=(a_X^*)^{-1}$ if $a_{\mathbf 1}$ is canonical.
  [Manual](../TensorCategory/Pivotal.md#Properties-of-traces), [`TensorCategory.pivot_dual`](@lean)
* **Example 4.7.10** (partially formalized: only the category Vec): The canonical pivotal structure on finite-dimensional vector spaces.
  [Manual](../TensorCategory/Pivotal.md#The-pivotal-category-of-vector-spaces), [`TensorCategory.Vec.rightAdjointMate_eq`](@lean), [`TensorCategory.Vec.pivotIso`](@lean)
* **Definition 4.7.11** (formalized): Left and right dimensions.
  [Manual](../TensorCategory/Pivotal.md#Traces-and-dimensions), [`TensorCategory.leftDim`](@lean), [`TensorCategory.rightDim`](@lean)
* **Proposition 4.7.12** (partially formalized: for pivotal fusion categories): The dimension is a character of the Grothendieck ring.
  [Manual](../TensorCategory/Pivotal.md#Dimensions-in-pivotal-fusion-categories), [`TensorCategory.dim`](@lean), [`TensorCategory.dim_tensor`](@lean), [`TensorCategory.dim_unit`](@lean), [`TensorCategory.dimHom`](@lean), [`TensorCategory.dimHom_toElem`](@lean)
* **Corollary 4.7.13** (partially formalized: for pivotal fusion categories): The dimensions of objects of a pivotal finite tensor category are algebraic integers.
  [Manual](../TensorCategory/Pivotal.md#Dimensions-in-pivotal-fusion-categories), [`TensorCategory.isIntegral_dim`](@lean)
* **Definition 4.7.14** (formalized): Spherical structures.
  [Manual](../TensorCategory/Pivotal.md#Spherical-structures), [`TensorCategory.IsSpherical`](@lean)
* **Theorem 4.7.15** (partially formalized: for fusion categories): In a spherical category left and right traces agree.
  [Manual](../TensorCategory/Pivotal.md#Spherical-structures), [`TensorCategory.leftTrace_eq_rightTrace`](@lean)
* **Proposition 4.8.1** (partially formalized: only the second claim, for simple objects of multifusion categories): $X^{**}\cong X$ for simple $X$.
  [Manual](../TensorCategory/GrothendieckRing.md#Double-duals-of-simple-objects), [`TensorCategory.nonempty_iso_dual_dual`](@lean)
* **Proposition 4.8.4** (partially formalized: the left trace of the pivotal structure of a pivotal fusion category): The traces of an isomorphism $V\to V^{**}$, for a simple object $V$, are nonzero.
  [Manual](../TensorCategory/Pivotal.md#Dimensions-in-pivotal-fusion-categories), [`TensorCategory.leftDim_ne_zero`](@lean)
* **Proposition 4.9.1** (partially formalized: the last claim, for multifusion categories): The Grothendieck ring of a multifusion category is a multifusion ring.
  [Manual](../TensorCategory/GrothendieckRing.md#The-Grothendieck-ring-of-a-multifusion-category), [`TensorCategory.grothendieckRing`](@lean), [`TensorCategory.isUnital_grothendieckRing`](@lean), [`TensorCategory.toElem`](@lean), [`TensorCategory.toElem_tensor`](@lean), [`TensorCategory.toElem_unit`](@lean)
* **Section 4.16** (formalized): Fusion categories over an arbitrary field.
  [Manual](../TensorCategory/Fusion.md#Fusion-and-weak-fusion-categories), [`TensorCategory.IsWeakMultifusion`](@lean), [`TensorCategory.IsWeakFusion`](@lean)
* **Section 7.13** (formalized): $\mathcal Z(\mathcal C)$ is rigid.
  [Manual](../TensorCategory/Center.md#Duals-in-the-center), [`TensorCategory.Center.dualHalfBraiding`](@lean), [`TensorCategory.Center.leftHalfBraiding`](@lean), [`TensorCategory.Center.rigidCategory`](@lean)
* **Definition 7.13.1** (formalized): The Drinfeld center $\mathcal Z(\mathcal C)$.
  [Manual](../TensorCategory/Center.md#Half-braidings-and-the-center), [`TensorCategory.Center.halfBraiding_hexagon`](@lean)
* **Exercise 7.13.6** (formalized): A pivotal structure on $\mathcal C$ gives a pivotal structure on $\mathcal Z(\mathcal C)$.
  [Manual](../TensorCategory/Center.md#The-pivotal-structure-of-the-center), [`TensorCategory.Center.pivot_comm`](@lean), [`TensorCategory.Center.pivotalCategory`](@lean)
* **Exercise 7.13.7** (partially formalized: that it is abelian, and $\operatorname{End}(\mathbf 1)=k$ for fusion categories): The center of an indecomposable multitensor category is a tensor category.
  [Manual](../TensorCategory/Center.md#Linear-and-abelian-structure), [`TensorCategory.Center.linear`](@lean), [`TensorCategory.Center.monoidalLinear`](@lean), [`TensorCategory.Center.abelian`](@lean), [`TensorCategory.Center.faithful_forget`](@lean), [`TensorCategory.Center.linear_forget`](@lean), [`TensorCategory.Center.preservesFiniteLimits_forget`](@lean), [`TensorCategory.Center.preservesFiniteColimits_forget`](@lean)
* **Definition 7.21.3** (partially formalized: for pivotal fusion categories): The dimension $\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$ of a pivotal fusion category.
  [Manual](../TensorCategory/CenterSemisimple.md#Setting), [`TensorCategory.Center.globalDim`](@lean)
* **Theorem 7.21.12** (partially formalized: the first claim, for pivotal fusion categories over any field of characteristic zero): $\dim(\mathcal C)\neq0$ for a fusion category over an algebraically closed field of characteristic zero.
  [Manual](../TensorCategory/CenterSemisimple.md#The-dimension-in-characteristic-zero), [`TensorCategory.fusionMatrix`](@lean), [`TensorCategory.fusionMatrix_eigen`](@lean), [`TensorCategory.fusionMatrix_dual`](@lean), [`TensorCategory.squaredNorm_pos`](@lean), [`TensorCategory.globalDim_ne_zero`](@lean), [`TensorCategory.isWeakFusion_center_of_charZero`](@lean)
* **Proposition 7.21.14** (partially formalized: only the first claim, for pivotal fusion categories): Each $|X|^2$ is totally positive, and $\dim(\mathcal C)-1$ is totally nonnegative.
  [Manual](../TensorCategory/CenterSemisimple.md#The-dimension-in-characteristic-zero), [`TensorCategory.squaredNorm_pos`](@lean)
* **Example 8.2.4** (partially formalized: only the presentation by generators and relations): The braid group $B_n$ is generated by $\sigma_1,\dots,\sigma_{n-1}$ subject to the braid relations.
  [Manual](../TensorCategory/BraidGroup.md#The-braid-group), [`TensorCategory.BraidGroup`](@lean)
* **Remark 8.2.5** (partially formalized: only the action of $B_n$ on $X^{\otimes n}$, also for non-strict categories): The action of the braid group on tensor powers.
  [Manual](../TensorCategory/BraidGroup.md#The-action-on-tensor-powers), [`TensorCategory.tensorPow`](@lean), [`TensorCategory.braidGenerator`](@lean), [`TensorCategory.braidAction`](@lean), [`TensorCategory.braidRepresentation`](@lean)
* **Proposition 8.5.1** (formalized): The braiding of $\mathcal Z(\mathcal C)$.
  [Manual](../TensorCategory/Center.md#Half-braidings-and-the-center), [`TensorCategory.Center.braiding_hom_f`](@lean)
* **Definition 8.10.1** (formalized): Twists and ribbon structures.
  [Manual](../TensorCategory/Ribbon.md#Twists-and-ribbon-structures), [`TensorCategory.TwistStructure`](@lean), [`TensorCategory.RibbonStructure`](@lean)
* **Definition 8.13.1** (formalized): Pre-modular categories.
  [Manual](../TensorCategory/Ribbon.md#Twists-and-ribbon-structures), [`TensorCategory.TwistStructure`](@lean), [`TensorCategory.RibbonStructure`](@lean)
* **Definition 8.13.2** (formalized): The S-matrix of a braided pivotal fusion category.
  [Manual](../TensorCategory/Modular.md#Modular-and-weak-modular-categories), [`TensorCategory.sMatrix`](@lean)
* **Definition 8.13.4** (formalized): Modular categories.
  [Manual](../TensorCategory/Modular.md#Modular-and-weak-modular-categories), [`TensorCategory.IsModular`](@lean)
* **Theorem 8.18.1** (partially formalized: only in determinant form, for objects with scalar twists): The formula of Anderson, Moore and Vafa.
  [Manual](../TensorCategory/Ribbon.md#The-formula-of-Anderson,-Moore-and-Vafa), [`TensorCategory.anderson_moore_vafa`](@lean)
* **Corollary 8.18.2 (i)** (partially formalized: without the bound on the order, over any field): Vafa's theorem: the twists of the simple objects are roots of unity.
  [Manual](../TensorCategory/Ribbon.md#Vafa's-theorem), [`TensorCategory.vafa`](@lean)
* **Definition 8.20.1** (formalized): Objects that centralize each other; transparent objects centralize every object.
  [Manual](../TensorCategory/ModularCenter.md#Transparent-objects), [`TensorCategory.IsTransparent`](@lean)
* **Theorem 8.20.7** (partially formalized: this consequence, for braided pivotal fusion categories with nondegenerate trace pairing): A nondegenerate braided fusion category has no transparent simple objects other than $\mathbf 1$.
  [Manual](../TensorCategory/ModularCenter.md#Transparent-objects), [`TensorCategory.iso_unit_of_isTransparent`](@lean)
* **Proposition 8.20.12** (partially formalized: the bijection on simple objects, for split braided pivotal fusion categories with nondegenerate trace pairing and $\dim(\mathcal C)\neq0$): The functor $\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}\to\mathcal Z(\mathcal C)$ of a nondegenerate category is bijective on simple objects.
  [Manual](../TensorCategory/ModularCenter.md#The-center-of-a-nondegenerate-category), [`TensorCategory.ModularCenter.obj`](@lean), [`TensorCategory.ModularCenter.center_simples`](@lean), [`TensorCategory.ModularCenter.center_simples_of_isModular`](@lean), [`TensorCategory.ModularCenter.center_simples_of_charZero`](@lean)
* **Section 9.2** (formalized more generally: in any characteristic): The induction functor $I$ is right adjoint to the forgetful functor $F$.
  [Manual](../TensorCategory/CenterInduction.md#Induction-is-right-adjoint-to-the-forgetful-functor), [`TensorCategory.Induction.inductionFunctor`](@lean), [`TensorCategory.Induction.adjEquiv`](@lean), [`TensorCategory.Induction.adjunction`](@lean), [`TensorCategory.Induction.adjunction_homEquiv_symm_apply`](@lean)
* **Proposition 9.2.2** (formalized more generally: in any characteristic): $F(I(V))=\bigoplus_j(X_j\otimes V)\otimes X_j^*$.
  [Manual](../TensorCategory/CenterInduction.md#The-induced-objects), [`TensorCategory.Induction.induced`](@lean)
* **Theorem 9.3.2** (partially formalized: for pivotal fusion categories, as weak fusion categories over any field of characteristic zero): The center of a fusion category is a fusion category.
  [Manual](../TensorCategory/CenterSemisimple.md#The-dimension-in-characteristic-zero), [`TensorCategory.isWeakFusion_center_of_charZero`](@lean)

```correction
item: Proposition 4.7.3 (3)
status: formalized

EGNO state the multiplicativity $\operatorname{Tr}^L(a\otimes b)=\operatorname{Tr}^L(a)\operatorname{Tr}^L(b)$
of traces in every rigid monoidal category. It needs $\operatorname{End}(\mathbf 1)=k$. In
$\operatorname{Tr}^L(a\otimes b)$ the loop of $b$ lies inside the loop of $a$, and the element
$\operatorname{Tr}^L(b)$ of $\operatorname{End}(\mathbf 1)$ can be taken out of it if it is a multiple
of the identity. In a multifusion category with $\operatorname{End}(\mathbf 1)=k^n$, the statement
fails. For instance, let $a$ be a pivotal structure on a multifusion category
$\mathcal C=\bigoplus_{i,j}\mathcal C_{ij}$, with $\mathcal C_{ij}=\mathbf 1_i\otimes\mathcal C\otimes\mathbf 1_j$
as in [EGNO; Remark 4.3.4](@cite). If $X\in\mathcal C_{ij}$ and $Y\in\mathcal C_{jl}$ with $i\ne j$,
then $\operatorname{Tr}^L(a_X)\operatorname{Tr}^L(a_Y)=0$, since the two factors lie in
$\operatorname{End}(\mathbf 1_i)$ and $\operatorname{End}(\mathbf 1_j)$, while
$\operatorname{Tr}^L(a_{X\otimes Y})$ need not vanish. For example, in the category of bimodules
over $k\times k$ [EGNO; Example 4.1.3](@cite) with its canonical pivotal structure, the simple
object $X\in\mathcal C_{12}$ and $Y=X^*$ satisfy $X\otimes Y\cong\mathbf 1_1$, so
$\operatorname{Tr}^L(a_{X\otimes Y})\ne0$. The example is not formalized. If
$\operatorname{End}(\mathbf 1)=k$, the statement holds.

Lean: [`TensorCategory.leftTrace_tensor`](@lean).
```

```comment

Many results of EGNO on tensor categories, multitensor categories or $\mathbb Z_+$-rings are
formalized only for the cases this manual needs: fusion or multifusion categories, pivotal fusion
categories, or fusion rings. They are listed as partially formalized, with the case in parentheses.
```

```comment
item: Remark 2.4.9

EGNO observe that the component at $\mathbf 1$ of a morphism of monoidal functors is determined
by the unit isomorphisms of the functors. For a pivotal structure $a_X\colon X\to X^{**}$ this means
that $a_{\mathbf 1}$ is the canonical isomorphism $\mathbf 1\to\mathbf 1^{**}$. The formalization
proves this only if $\operatorname{End}(\mathbf 1)=k$, in particular for fusion categories, by
showing that the dimension of $\mathbf 1$ is then a nonzero idempotent of $k$. Results that use it, such as
$a_{X^*}=(a_X^*)^{-1}$ [EGNO; Exercise 4.7.9](@cite), assume in general that $a_{\mathbf 1}$ is
canonical.

Lean: [`TensorCategory.pivot_unit_of_isScalar`](@lean), [`TensorCategory.pivot_dual`](@lean).
```

```comment
item: Theorem 3.2.1 (2)

Part (2) says that a real square matrix $B$ with strictly positive entries has a simple positive
eigenvalue with an eigenvector with strictly positive entries. The formalization proves the
existence of such an eigenvector only for symmetric $B$, which suffices for the Frobenius–Perron
dimension of fusion rings, and of the simplicity only that the real eigenvectors for this
eigenvalue are multiples of the positive one. EGNO obtain the eigenvector from the Brouwer fixed
point theorem; the formalization maximizes $\langle Bx,x\rangle$ on the unit sphere, see
[Frobenius–Perron dimension](../TensorCategory/FPdim.md).

Lean: [`Matrix.exists_pos_eigenvector_of_isSymm`](@lean), [`Matrix.eq_smul_of_mulVec_eq`](@lean).
```

```comment
item: Proposition 3.3.4 (2)

EGNO prove $\operatorname{FPdim}(X)\ge1$ for a basis element $X$ with the norm of the algebraic
integer $\operatorname{FPdim}(X)$. The formalization uses
$\operatorname{FPdim}(X)^2=\operatorname{FPdim}(XX^*)\ge\operatorname{FPdim}(1)=1$, since $1$ occurs
in $XX^*$ and $\operatorname{FPdim}$ is nonnegative on the basis.

Lean: [`TensorCategory.MultifusionRing.one_le_fpdim`](@lean).
```

```comment
item: Section 4.16

EGNO define multifusion and fusion categories over an algebraically closed field
[EGNO; Definition 4.1.1](@cite) and use the same wording over an arbitrary field. There a fusion
category over $k$ need not be split: the endomorphism ring of a simple object may be larger than
$k$. The manual calls such a category a weak fusion category, and its fusion categories are split,
see [Fusion categories](../TensorCategory/Fusion.md). For example, the real representations of
$\mathbb Z/3$ form a weak fusion category over $\mathbb R$ that is not split, since the
two-dimensional rotation representation is simple with endomorphism ring $\mathbb C$. The example
is not formalized. Over an algebraically closed field the two notions agree.

Lean: [`TensorCategory.IsWeakFusion`](@lean), [`TensorCategory.isWeakFusion_iff_isFusion`](@lean).
```

```comment
item: Proposition 4.7.3 (4)

EGNO state $\operatorname{Tr}^L(ac)=\operatorname{Tr}^L(c^{**}a)$ and
$\operatorname{Tr}^R(ac)=\operatorname{Tr}^R({}^{**}c\,a)$ for $a\colon V\to V^{**}$ and
$c\colon V\to V$. The formalization proves the first identity for $c\colon V\to W$ and
$a\colon W\to V^{**}$. The second it proves only for a pivotal structure $a$, in the form that
$f\mapsto\operatorname{Tr}^L(a_Xf)$ and $f\mapsto\operatorname{Tr}^R(fa_X^{-1})$ satisfy
$\operatorname{Tr}(gf)=\operatorname{Tr}(fg)$ for $f\colon X\to Y$ and $g\colon Y\to X$.

Lean: [`TensorCategory.qtrace_comp`](@lean), [`TensorCategory.leftTrace_comp`](@lean), [`TensorCategory.rightTrace_comp`](@lean).
```

```comment
item: Corollary 4.7.13

EGNO state that the dimensions of objects in a pivotal finite tensor category are algebraic
integers. The formalization treats pivotal fusion categories. In positive characteristic, EGNO
call an element of $k$ an algebraic integer if it lies in a finite subfield (footnote 2 on p. 75);
this is the same as being integral over $\mathbb Z$, which is the formulation in Lean.
```

```comment
item: Proposition 4.8.4

EGNO prove $\operatorname{Tr}^L(a)\neq0$ and $\operatorname{Tr}^R(a)\neq0$ for every isomorphism
$a\colon V\to V^{**}$, where $V$ is a simple object of a semisimple tensor category. The
formalization treats the pivotal structure $a$ of a pivotal fusion category and the left trace,
that is, the left dimension of $V$.
```

```comment
item: Definition 7.13.1

In EGNO an object of the center $\mathcal Z(\mathcal C)$ is a pair $(Z,\gamma)$ of an object $Z$ and
natural isomorphisms $\gamma_X\colon X\otimes Z\to Z\otimes X$. The manual, Mathlib,
TensorCategories.jl and [maurer2024computing](@citet) use the inverses
$Z\otimes X\to X\otimes Z$ as half-braidings, see [The Drinfeld center](../TensorCategory/Center.md#Half-braidings-and-the-center). Under
this identification the braiding of $\mathcal Z(\mathcal C)$ in [EGNO; Proposition 8.5.1](@cite)
is the reverse of the braiding of the manual, which is given by the half-braiding of the first
factor.

Lean: [`TensorCategory.Center.halfBraiding_hexagon`](@lean), [`TensorCategory.Center.braiding_hom_f`](@lean).
```

```comment
item: Section 7.13

EGNO define the half-braiding of the left dual $Z^*$ of a central object $(Z,\gamma)$ at $X$ as
$(\gamma_{{}^*X}^{-1})^*$, and state without proof that the center of a rigid category is rigid.
The manual uses a formula that involves no dual of $X$, see [The Drinfeld center](../TensorCategory/Center.md#Duals-in-the-center).
In the convention of the manual, its value at $U^*$ is the dual of the half-braiding of $Z$ at
$U$.

Lean: [`TensorCategory.Center.dualHalfBraiding`](@lean), [`TensorCategory.Center.dualσ_rightDual`](@lean).
```

```comment
item: Exercise 7.13.7

The exercise asks to show that the center of an indecomposable multitensor category is a tensor
category, that is, abelian with $\operatorname{End}(\mathbf 1)=k$. The formalization proves that the
center of every rigid abelian monoidal category with additive tensor product is abelian, with an
exact and faithful forgetful functor, and that $\operatorname{End}(\mathbf 1)=k$ in the center of a
fusion category.

Lean: [`TensorCategory.Center.abelian`](@lean), [`TensorCategory.Center.isScalar_unit_center`](@lean).
```

```comment
item: Theorem 7.21.12

EGNO prove $\dim(\mathcal C)\ne0$ for every fusion category $\mathcal C$ over an algebraically
closed field of characteristic zero, and more generally for the component subcategories of an
indecomposable multifusion category; over $\mathbb C$ they show in addition $|X|^2>0$ for every
simple object $X$ and $\dim(\mathcal C)\ge1$. They prove the pivotal case after realizing
$\mathcal C$ over a subfield of $\mathbb C$, and reduce the general case to it by pivotalization.
The formalization treats pivotal fusion categories over any field $k$ of characteristic zero. It
embeds only the dimensions, which are algebraic integers, into $\mathbb C$: under every embedding
of the algebraic closure of $\mathbb Q$ in $k$ into $\mathbb C$, the squared norm
$\dim(X)\dim(X^*)$ of a simple object $X$ is positive. Hence $\dim(\mathcal C)\neq0$. The bound
$\dim(\mathcal C)\ge1$ is not formalized.

Lean: [`TensorCategory.squaredNorm_pos`](@lean), [`TensorCategory.globalDim_ne_zero`](@lean).
```

```comment
item: Corollary 8.18.2 (i)

EGNO prove that in a pre-modular category over an algebraically closed field of characteristic
zero the matrix $T$ of the twists of the simple objects satisfies $T^N=1$ for some $N$ dividing
$D^{5/2}$, where $D=\dim(\mathcal C)$. They sum the formula of Anderson, Moore and Vafa
[EGNO; Theorem 8.18.1](@cite) over all simple objects, weighted with their dimensions. The
formalization proves that the twists of the simple objects are roots of unity of a common order,
without a bound, for ribbon multifusion categories over any field; the unit object need not be
simple. If a twist had infinite order, some homomorphism $\varphi\colon k^\times\to\mathbb Q$ would
not vanish on it. The formula on $\operatorname{Hom}(X,X\otimes X^*\otimes X)$, for a simple object
$X$ with $|\varphi(\theta_X)|$ maximal, then gives a contradiction.

Lean: [`TensorCategory.vafa`](@lean).
```

```comment
item: Theorem 8.20.7

The theorem says in particular that a braided fusion category $\mathcal C$ is nondegenerate, that is, its
matrix $\tilde S$ [EGNO; Definition 8.19.2](@cite) is invertible, if and only if its Müger center is
$\operatorname{Vec}$. The formalization proves one direction, for braided pivotal fusion categories
with nondegenerate trace pairing: every transparent simple object is isomorphic to $\mathbf 1$. The
trace pairing is nondegenerate if and only if the S-matrix is invertible, see
[Modular categories](../TensorCategory/Modular.md).

Lean: [`TensorCategory.iso_unit_of_isTransparent`](@lean).
```

```comment
item: Proposition 8.20.12

EGNO prove, over an algebraically closed field, that a braided fusion category $\mathcal C$ is
nondegenerate, in terms of $\tilde S$, if and only if its Müger center is trivial, if and only if
the functor $\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}\to\mathcal Z(\mathcal C)$ is an
equivalence. The formalization proves the statement of the equivalence on simple objects, for split
braided pivotal fusion categories with nondegenerate trace pairing and $\dim(\mathcal C)\neq0$: if
$X_i$ runs through the simple objects and $c$ is the braiding, the central objects
$(X_i,c_{X_i,-})\otimes(X_j,c_{-,X_j}^{-1})$ are simple and pairwise non-isomorphic, and every
simple object of $\mathcal Z(\mathcal C)$ is isomorphic to one of them. EGNO deduce the proposition
from [EGNO; Theorem 8.20.7](@cite) and $\operatorname{FPdim}(\mathcal Z(\mathcal C))=\operatorname{FPdim}(\mathcal C)^2$.
The formalization uses only the direction of Theorem 8.20.7 that it proves, and counts
multiplicities instead of Frobenius–Perron dimensions.

Lean: [`TensorCategory.ModularCenter.center_simples`](@lean).
```
