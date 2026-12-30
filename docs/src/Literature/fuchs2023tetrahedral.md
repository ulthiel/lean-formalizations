# Tetrahedral symmetry of 6j-symbols in fusion categories

[fuchs2023tetrahedral](@citet) study the symmetries of the F-symbols of a fusion category that need
not be pivotal. The formalized result is on
[Rigidity, pivotal structures and braidings](../TensorCategory/SkeletalStructures.md).

## Results

**Lemma 3.7 (ii).** The double dual on $\operatorname{Hom}(X_c,X_a\otimes X_b)$ is an involution, up to a factor given by entries of F-matrices.\
Status: Partially formalized (the same identity for the F-symbol matrix of the pivotal equations)\
Manual: [Rigidity, pivotal structures and braidings › The pivotal equations](../TensorCategory/SkeletalStructures.md#The-pivotal-equations)\
Lean: [`TensorCategory.FusionBasis.Fsum`](@lean), [`TensorCategory.FusionBasis.Fsum_sq`](@lean)

**Lemma 3.7 (iii).** The quadruple dual multiplies each basis morphism by the product $\delta_i\delta_j\delta_k$ of relative dimensions.\
Status: Partially formalized (in skeletal form, with the scalar expressed by F-symbols)\
Manual: [Rigidity, pivotal structures and braidings › The pivotal equations](../TensorCategory/SkeletalStructures.md#The-pivotal-equations)\
Lean: [`TensorCategory.FusionBasis.Dmat_sq`](@lean)

```comment
item: Lemma 3.7 (iii)

Fuchs and Grøsfjeld work over an algebraically closed field of characteristic zero. They express
the double duals of basis morphisms by a matrix (3.32) built from entries of F-matrices and of
their inverses, and show in (iii) that the quadruple dual is multiplication by a product of
relative dimensions (3.26). The formalization proves, for a fusion basis of a rigid category over
any field, that the square of the double dual on $\operatorname{Hom}(X_c,X_a\otimes X_b)$ is
multiplication by a scalar given by F-symbols, and the corresponding identity for the matrix of
the pivotal equations, which is built from entries of F-matrices only. It does not identify the
scalar with the relative dimensions.

Lean: [`TensorCategory.FusionBasis.Dmat_sq`](@lean), [`TensorCategory.FusionBasis.Fsum_sq`](@lean).
```
