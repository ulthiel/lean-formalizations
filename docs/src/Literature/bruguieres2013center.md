# On the center of fusion categories

[bruguieres2013center](@citet) study the Drinfeld center of a pivotal fusion category over a
commutative ring. The formalization works over a field; the results are on
[The Drinfeld center](../TensorCategory/Center.md), [The induction functor](../TensorCategory/CenterInduction.md),
[The dimension of the center](../TensorCategory/CenterDimension.md) and
[Modularity of centers](../TensorCategory/ModularCenter.md).

## Results

**Section 1E.** Trace spherical pivotal structures.\
Status: Formalized\
Manual: [Modular categories › Trace spherical structures](../TensorCategory/Modular.md#Trace-spherical-structures)\
Lean: [`TensorCategory.IsTraceSpherical`](@lean), [`TensorCategory.pivot_unit_of_isScalar`](@lean), [`TensorCategory.isTraceSpherical_iff_isSpherical`](@lean)

**Section 1G.** A pivotal fusion category is spherical if and only if the left and right dimensions of each scalar object agree.\
Status: Partially formalized (over a field)\
Manual: [Modular categories › Trace spherical structures](../TensorCategory/Modular.md#Trace-spherical-structures)\
Lean: [`TensorCategory.isTraceSpherical_iff_isSpherical`](@lean)

**Section 1H.** The tensor $\sum_\alpha p_\alpha\otimes q_\alpha\in\operatorname{Hom}(X,i)\otimes_k\operatorname{Hom}(i,X)$ does not depend on the choice of the $i$-decomposition $(p_\alpha,q_\alpha)_\alpha$ of $X$.\
Status: Partially formalized (over a field)\
Manual: [The induction functor › The induced objects](../TensorCategory/CenterInduction.md#The-induced-objects)\
Lean: [`TensorCategory.Decomp.sum_bilin_eq`](@lean)

**Section 1J.** $\mathcal Z(\mathcal C)$ is a $k$-linear abelian monoidal category, the forgetful functor is $k$-linear, faithful and exact.\
Status: Formalized\
Manual: [The Drinfeld center › Linear and abelian structure](../TensorCategory/Center.md#Linear-and-abelian-structure)\
Lean: [`TensorCategory.Center.linear`](@lean), [`TensorCategory.Center.monoidalLinear`](@lean), [`TensorCategory.Center.abelian`](@lean), [`TensorCategory.Center.faithful_forget`](@lean), [`TensorCategory.Center.linear_forget`](@lean), [`TensorCategory.Center.preservesFiniteLimits_forget`](@lean), [`TensorCategory.Center.preservesFiniteColimits_forget`](@lean)

**Section 1J.** The forgetful functor $\mathcal Z(\mathcal C)\to\mathcal C$ preserves traces and dimensions.\
Status: Formalized\
Manual: [The Drinfeld center › The pivotal structure of the center](../TensorCategory/Center.md#The-pivotal-structure-of-the-center)\
Lean: [`TensorCategory.Center.leftTrace_f`](@lean), [`TensorCategory.Center.rightTrace_f`](@lean), [`TensorCategory.Center.leftDim_f`](@lean)

**Section 2.** The forgetful functor $\mathcal Z(\mathcal C)\to\mathcal C$ has a left adjoint.\
Status: Partially formalized (over a field, for $\dim(\mathcal C)\neq0$)\
Manual: [The induction functor › Induction is left adjoint to the forgetful functor](../TensorCategory/CenterInduction.md#Induction-is-left-adjoint-to-the-forgetful-functor)\
Lean: [`TensorCategory.Induction.res`](@lean), [`TensorCategory.Induction.res_bijective`](@lean), [`TensorCategory.Induction.adjunctionLeft`](@lean), [`TensorCategory.Induction.adjunctionLeft_homEquiv_apply`](@lean)

**Theorem 2.1.** $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$.\
Status: Partially formalized (for spherical $\mathcal C$ over a perfect field with $\dim(\mathcal C)\neq0$)\
Manual: [The dimension of the center › The dimension of the center via the coend](../TensorCategory/CenterDimension.md#The-dimension-of-the-center-via-the-coend)\
Lean: [`TensorCategory.coendDim_center`](@lean)

**Theorem 2.1.** $\mathcal Z(\mathcal C)$ is modular.\
Status: Partially formalized (for spherical $\mathcal C$ over a perfect field with $\dim(\mathcal C)\neq0$, weak modularity, and modularity if $\mathcal Z(\mathcal C)$ is split)\
Manual: [Modularity of centers › The center of a spherical fusion category](../TensorCategory/ModularCenter.md#The-center-of-a-spherical-fusion-category)\
Lean: [`TensorCategory.Center.isWeakModular_center`](@lean), [`TensorCategory.Center.isModular_center`](@lean), [`TensorCategory.Center.isModular_scalarExt_center`](@lean)

**Corollary 2.3.** Over a field, the center of a pivotal fusion category is semisimple if and only if $\dim(\mathcal C)\neq0$; over an algebraically closed field, it is a fusion category if and only if $\dim(\mathcal C)\neq0$.\
Status: Partially formalized (the direction "if", and (b) over any field with "weak fusion" in place of "fusion")\
Manual: [Semisimplicity of the center › Semisimplicity](../TensorCategory/CenterSemisimple.md#Semisimplicity)\
Lean: [`TensorCategory.Center.isSemisimple_center`](@lean), [`TensorCategory.Center.finiteDimensional_hom`](@lean), [`TensorCategory.Center.simple_unit_center`](@lean), [`TensorCategory.Induction.isWeakFusion_center`](@lean)

**Sections 3C and 3D.** The coend of a rigid category and the dimension of a pivotal category with a coend.\
Status: Formalized\
Manual: [The dimension of the center › The coend of a rigid category](../TensorCategory/CenterDimension.md#The-coend-of-a-rigid-category)\
Lean: [`TensorCategory.dualTensor`](@lean), [`TensorCategory.coendDim`](@lean), [`TensorCategory.coendDim_eq`](@lean)

**Section 3D, after Lemma 3.3.** A pivotal fusion category has the coend $\bigoplus_ii^*\otimes i$, and its dimension is $\sum_i\dim_r(i)\dim_l(i)$.\
Status: Partially formalized (over a field)\
Manual: [The dimension of the center › The coend of a rigid category](../TensorCategory/CenterDimension.md#The-coend-of-a-rigid-category)\
Lean: [`TensorCategory.Split.isColimitCowedge`](@lean), [`TensorCategory.Split.coendDim_eq_globalDim`](@lean)

```comment
item: Theorem 2.1

Bruguières and Virelizier prove that the center of every pivotal fusion category over a commutative
ring is modular in the sense of Section 3E, without a condition on $\dim(\mathcal C)$. The
formalization proves, for a spherical fusion category $\mathcal C$ over a perfect field with
$\dim(\mathcal C)\neq0$, that $\mathcal Z(\mathcal C)$ is weak modular, and modular if it is split,
see [Modularity of centers](../TensorCategory/ModularCenter.md). The proof is different.

Lean: [`TensorCategory.Center.isWeakModular_center`](@lean), [`TensorCategory.Center.isModular_center`](@lean).
```

```comment
item: Corollary 2.3 (a)

Bruguières and Virelizier prove that the center of a pivotal fusion category over a field is
semisimple if and only if $\dim(\mathcal C)\neq0$, with Hopf monads and a Maschke criterion. The
formalization proves the direction "if" by averaging over the simple objects, see
[Semisimplicity of the center](../TensorCategory/CenterSemisimple.md).

Lean: [`TensorCategory.Center.isSemisimple_center`](@lean).
```

```comment
item: Section 3E

Bruguières and Virelizier define modularity over a commutative ring by the nondegeneracy of a Hopf
pairing on the coend, following Lyubashenko. For braided pivotal fusion categories this is
equivalent to the invertibility of the S-matrix [bruguieres2013center; Remark 3.4](@cite). The
formalization defines modularity by the S-matrix and weak modularity by the trace pairing, see
[Modular categories](../TensorCategory/Modular.md). The coend is formalized, see
[The dimension of the center](../TensorCategory/CenterDimension.md), but not its Hopf algebra
structure or the pairing.
```
