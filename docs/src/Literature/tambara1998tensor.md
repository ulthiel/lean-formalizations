# Tensor categories with fusion rules of self-duality for finite abelian groups

Section 2 of [tambara1998tensor](@citet) describes a tensor category with finitely many simple
objects by linear algebra. The formalized version is on [Skeletal data](../TensorCategory/Skeletal.md).

## Results

**Section 2.** A split semisimple tensor category gives triangular spaces with tetrahedral transformations satisfying the pentagon equation; such data define a monoidal category, and the category is monoidally equivalent to the one built from its data.\
Status: Formalized\
Manual: [Skeletal data › Split semisimple categories](../TensorCategory/Skeletal.md#Split-semisimple-categories)\
Lean: [`TensorCategory.skeletalData_spec`](@lean), [`TensorCategory.SkeletalData.Cat.instMonoidalCategory`](@lean), [`TensorCategory.skeletalFunctor`](@lean), [`TensorCategory.skeletalFunctor_monoidal`](@lean), [`TensorCategory.skeletalFunctor_linear`](@lean), [`TensorCategory.skeletalFunctor_isEquivalence`](@lean), [`TensorCategory.skeletalEquivalence`](@lean)

```comment
item: Section 2

Tambara and Yamagami work with the spaces $\operatorname{Hom}(X_a\otimes X_b,X_c)$ and the linear
maps between them induced by the associativity constraint, without choosing bases, and they also
record the unit constraints. The formalization chooses bases, the fusion bases, and fixes the unit
constraints by the normalization at the unit. The objects of the category reconstructed from the
data are families of finite-dimensional vector spaces in [tambara1998tensor; pp. 696–697](@cite)
and families of finite sets, that is, of vector spaces with a basis, in the formalization.

Lean: [`TensorCategory.FusionBasis`](@lean), [`TensorCategory.skeletalEquivalence`](@lean).
```
