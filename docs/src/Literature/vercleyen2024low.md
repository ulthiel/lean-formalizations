# On low-rank multiplicity-free fusion categories

[vercleyen2024low](@citet) describes pivotal structures on fusion categories given by F-symbols
through pivotal coefficients, called P-symbols here. The formalized results are on
[Rigidity, pivotal structures and braidings](../TensorCategory/SkeletalStructures.md).

## Results

**Definition 2.2.1.** A pivotal fusion system is a fusion system with pivotal coefficients $p_a$ satisfying (2.15)–(2.17); these correspond to the pivotal structures.\
Status: Partially formalized (with nonzero $p_a$ in place of phases, and (2.17) for all matrix entries)\
Manual: [Rigidity, pivotal structures and braidings › The pivotal equations](../TensorCategory/SkeletalStructures.md#The-pivotal-equations)\
Lean: [`TensorCategory.SkeletalData.Cat.pivotalEquiv`](@lean)

**Definition 2.2.1, Equations (2.15) and (2.16).** $p_1=1$ and $p_{a^*}=p_a^{-1}$.\
Status: Formalized\
Manual: [Rigidity, pivotal structures and braidings › The pivotal equations](../TensorCategory/SkeletalStructures.md#The-pivotal-equations)\
Lean: [`TensorCategory.FusionBasis.pSymbol_unit`](@lean), [`TensorCategory.FusionBasis.pSymbol_dualL`](@lean), [`TensorCategory.FusionBasis.IsPSolution.unit`](@lean), [`TensorCategory.FusionBasis.IsPSolution.dual`](@lean)

**Definition 2.2.1, Equation (2.17).** The pivotal coefficients of a pivotal fusion category satisfy the pivotal equations.\
Status: Formalized more generally (including the off-diagonal entries)\
Manual: [Rigidity, pivotal structures and braidings › The pivotal equations](../TensorCategory/SkeletalStructures.md#The-pivotal-equations)\
Lean: [`TensorCategory.FusionBasis.pSymbol_eq_vercleyen`](@lean)

**Definition 2.2.1, Equation (2.18).** The quantum dimension $d_a=p_a/[F^{aa^*a}_a]_{11}$ is the dimension of $X_a$.\
Status: Formalized\
Manual: [Rigidity, pivotal structures and braidings › The pivotal equations](../TensorCategory/SkeletalStructures.md#The-pivotal-equations)\
Lean: [`TensorCategory.FusionBasis.leftDim_eq`](@lean)

**Definition 2.2.1, sphericality.** A pivotal structure is spherical if and only if $d_a=d_{a^*}$ for all labels.\
Status: Formalized\
Manual: [Rigidity, pivotal structures and braidings › Spherical structures and change of basis](../TensorCategory/SkeletalStructures.md#Spherical-structures-and-change-of-basis)\
Lean: [`TensorCategory.FusionBasis.isSpherical_iff`](@lean), [`TensorCategory.FusionBasis.isSpherical_iff_sq`](@lean), [`TensorCategory.SkeletalData.Cat.isSpherical_iff`](@lean)

**Equation (2.19).** A gauge transformation multiplies $p_a$ by $[G^{aa^*}_1]_{11}/[G^{a^*a}_1]_{11}$.\
Status: Formalized\
Manual: [Rigidity, pivotal structures and braidings › Spherical structures and change of basis](../TensorCategory/SkeletalStructures.md#Spherical-structures-and-change-of-basis)\
Lean: [`TensorCategory.FusionBasis.pSymbol_rebase`](@lean)

```comment
item: Definition 2.2.1

Vercleyen describes a pivotal structure by pivotal coefficients $p_a$, which are complex numbers of
absolute value 1, and requires $p_1=1$ (2.15), $p_{a^*}=p_a^{-1}$ (2.16) and the pivotal equations
(2.17) for the diagonal entries of the matrices. In the formalization the P-symbols are nonzero
elements of an arbitrary field, and the pivotal equations are stated for all entries; the
off-diagonal entries vanish for the P-symbols of a pivotal structure. Equations (2.15) and (2.16)
follow from (2.17). Without multiplicities there is no difference between the diagonal and the
full equations. Vercleyen obtains the transformation (2.19) of the pivotal coefficients under a
gauge transformation from the requirement that quantum dimensions are gauge invariant; the
formalization proves it for the P-symbols of a pivotal structure.

Lean: [`TensorCategory.FusionBasis.IsPSolution.unit`](@lean), [`TensorCategory.FusionBasis.IsPSolution.dual`](@lean), [`TensorCategory.FusionBasis.pSymbol_eq_vercleyen`](@lean), [`TensorCategory.FusionBasis.pivotalEquiv`](@lean), [`TensorCategory.FusionBasis.pSymbol_rebase`](@lean).
```
