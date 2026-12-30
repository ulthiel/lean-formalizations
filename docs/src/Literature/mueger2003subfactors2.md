# From subfactors to categories and topology II: The quantum double of tensor categories and subfactors

[mueger2003subfactors2](@citet) proves that the Drinfeld center of a spherical fusion category over
an algebraically closed field with nonzero dimension is modular, and describes the center of a
unitary category by unitary half-braidings. The formalized results are on
[Modularity of centers](../TensorCategory/ModularCenter.md),
[Computing the simple objects of the center](../TensorCategory/CenterSimples.md) and
[The unitary center](../TensorCategory/CenterUnitary.md).

## Results

**Theorem 1.2.** The center of a spherical fusion category with $\dim(\mathcal C)\neq0$ over an algebraically closed field is modular.\
Status: Formalized more generally (over a perfect field)\
Manual: [Modularity of centers › The center of a spherical fusion category](../TensorCategory/ModularCenter.md#The-center-of-a-spherical-fusion-category)\
Lean: [`TensorCategory.Center.isWeakModular_center`](@lean), [`TensorCategory.Center.isModular_center`](@lean), [`TensorCategory.Center.isModular_scalarExt_center`](@lean)

**Lemma 3.2.** For a family $e_X(Y)$ satisfying (i) and (ii), (iii) implies $e_X(\mathbf 1)=\mathrm{id}_X$, and if $e_X(\mathbf 1)=\mathrm{id}_X$ and $Y$ has a right dual, then $e_X(Y)$ is invertible.\
Status: Partially formalized (the invertibility, also for non-strict categories)\
Manual: [The Drinfeld center › Duals in the center](../TensorCategory/Center.md#Duals-in-the-center)\
Lean: [`TensorCategory.Center.lax_hom_inv`](@lean), [`TensorCategory.Center.lax_inv_hom`](@lean)

**Lemma 3.3.** A half-braiding is determined by its values on the simple objects.\
Status: Partially formalized (for half-braidings, with a unit condition)\
Manual: [Computing the simple objects of the center › Half-braidings from their values on simple objects](../TensorCategory/CenterSimples.md#Half-braidings-from-their-values-on-simple-objects)\
Lean: [`TensorCategory.halfBraidingEquiv`](@lean), [`TensorCategory.hexagonFamily_of_span`](@lean), [`TensorCategory.familyDecomp_of_simples`](@lean)

**Definition 6.1.** The unitary quantum double: the center with unitary half-braidings.\
Status: Formalized\
Manual: [The unitary center › Unitary half-braidings](../TensorCategory/CenterUnitary.md#Unitary-half-braidings)\
Lean: [`TensorCategory.IsUnitaryHalfBraiding`](@lean), [`TensorCategory.unitaryCenter`](@lean), [`TensorCategory.UnitaryCenter`](@lean)

**Lemma 6.2.** The unitary center of a tensor $*$-category is a $*$-category.\
Status: Partially formalized (the positivity of the dagger only for fusion categories)\
Manual: [The unitary center › The dagger of the unitary center](../TensorCategory/CenterUnitary.md#The-dagger-of-the-unitary-center)\
Lean: [`TensorCategory.dag_comm`](@lean), [`TensorCategory.UnitaryCenter.dag`](@lean), [`TensorCategory.dagger_unitaryCenter`](@lean)

**Theorem 6.4.** The unitary center of a tensor $*$-category with simple unit, finitely many simple objects, conjugates, direct sums and subobjects is monoidally equivalent to the center. The equivalence is formalized, and it is braided. The consequence that the unitary center is modular is not.\
Status: Partially formalized (the equivalence, not the modularity)\
Manual: [The unitary center › The unitary center is equivalent to the center](../TensorCategory/CenterUnitary.md#The-unitary-center-is-equivalent-to-the-center)\
Lean: [`TensorCategory.exists_iso_isUnitaryHalfBraiding`](@lean), [`TensorCategory.isEquivalence_unitaryCenter_ι`](@lean), [`TensorCategory.unitaryCenterEquivalence`](@lean)

```comment
item: Theorem 1.2

Müger proves the theorem for a spherical fusion category $\mathcal C$ over an algebraically closed
field with $\dim(\mathcal C)\neq0$; it also gives the dimension $\dim(\mathcal C)^2$ and the Gauss
sums of $\mathcal Z(\mathcal C)$. The formalization works over a perfect field: $\mathcal Z(\mathcal C)$
is weak modular, it is modular if it is split, and $\mathcal Z(\mathcal C)\boxtimes K$ is modular for
every algebraically closed field $K\supseteq k$, a variant of the remark after Theorem 1.2 on fields
that are not algebraically closed. The dimension is on
[The dimension of the center](../TensorCategory/CenterDimension.md); the Gauss sums are not
formalized. The proof is different, see [Modularity of centers](../TensorCategory/ModularCenter.md).

Lean: [`TensorCategory.Center.isWeakModular_center`](@lean), [`TensorCategory.Center.isModular_center`](@lean), [`TensorCategory.Center.isModular_scalarExt_center`](@lean).
```

```comment
item: Lemma 3.3

Müger relates families of morphisms on the simple objects that satisfy the hexagon equation to
natural families with the same property, invertible or not, without a condition at the unit. The
proof uses that the endomorphisms of a simple object are scalars, which is part of the definition
of semisimplicity in Section 2.1 there, to obtain the naturality on the simple objects. The
formalization treats half-braidings, requires that the component at the unit is given by the
unitors, and obtains the naturality from this condition; it needs neither scalar endomorphisms
nor a set of simple objects, see
[Half-braidings from their values on simple objects](../TensorCategory/CenterSimples.md#Half-braidings-from-their-values-on-simple-objects).

Lean: [`TensorCategory.halfBraidingEquiv`](@lean).
```

```comment
item: Theorem 6.4

Müger states that the inclusion of the unitary center $\mathcal Z^*(\mathcal C)$ into
$\mathcal Z(\mathcal C)$ is a monoidal equivalence and concludes that $\mathcal Z^*(\mathcal C)$ is
modular. The inclusion is braided, so the formalized equivalence is braided; the modularity is not
part of the formalized statement. Müger derives the theorem from a description of
$\mathcal Z(\mathcal C)$ by idempotents in a larger category, replacing the idempotent of an object
by a similar orthogonal projection; the formal proof averages instead, see
[The unitary center](../TensorCategory/CenterUnitary.md).

Lean: [`TensorCategory.unitaryCenterEquivalence`](@lean).
```
