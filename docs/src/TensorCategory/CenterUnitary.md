```result
source: mueger2003subfactors2
item: Definition 6.1
status: formalized
lean: TensorCategory.IsUnitaryHalfBraiding
lean: TensorCategory.unitaryCenter
lean: TensorCategory.UnitaryCenter

The unitary quantum double: the center with unitary half-braidings.
```

# The unitary center

Let $\mathcal C$ be a fusion category over $\mathbb C$ with a dagger structure for which the
monoidal structure is unitary, see [Unitary categories](Unitary.md). The duals need not be
compatible with the dagger. A morphism $f\colon(X,\gamma)\to(Y,\delta)$ of $\mathcal Z(\mathcal C)$
is a morphism $X\to Y$ of $\mathcal C$, but $f^\dagger$ need not be a morphism
$(Y,\delta)\to(X,\gamma)$. So the dagger of $\mathcal C$ does not pass to $\mathcal Z(\mathcal C)$.
It passes to a full subcategory, which is equivalent to $\mathcal Z(\mathcal C)$; so
$\mathcal Z(\mathcal C)$ is equivalent to a unitary braided category.

A half-braiding $\gamma$ of $X$ is *unitary* if $\gamma_U^\dagger=\gamma_U^{-1}$ for every object
$U$. The *unitary center* $\mathcal Z^*(\mathcal C)$ is the full subcategory of
$\mathcal Z(\mathcal C)$ on the objects with unitary half-braiding
[mueger2003subfactors2; Definition 6.1](@cite). It contains the unit object and is closed under the
tensor product, so it is a braided monoidal category, and the inclusion into
$\mathcal Z(\mathcal C)$ is a braided monoidal functor.

```lean-decl
TensorCategory.IsUnitaryHalfBraiding
TensorCategory.unitaryCenter
TensorCategory.UnitaryCenter
```

```result
source: mueger2003subfactors2
item: Lemma 6.2
status: formalized with changes
lean: TensorCategory.dag_comm
lean: TensorCategory.UnitaryCenter.dag
lean: TensorCategory.dagger_unitaryCenter

The unitary center of a tensor $*$-category is a $*$-category. The restriction of the dagger is
formalized in general, the positivity of the dagger for fusion categories.
```

**Lemma.** If $f\colon(X,\gamma)\to(Y,\delta)$ is a morphism of $\mathcal Z(\mathcal C)$ and
$\gamma$ and $\delta$ are unitary, then $f^\dagger$ is a morphism $(Y,\delta)\to(X,\gamma)$.

```lean-decl
TensorCategory.dag_comm
TensorCategory.UnitaryCenter.dag
```

Apply the dagger to
$(\operatorname{id}_U\otimes f)\circ\gamma_U=\delta_U\circ(f\otimes\operatorname{id}_U)$ and use
$\gamma_U^\dagger=\gamma_U^{-1}$ and $\delta_U^\dagger=\delta_U^{-1}$. This needs neither rigidity
nor finiteness.

```result
source: mueger2003subfactors2
item: Theorem 6.4
status: formalized with changes
lean: TensorCategory.exists_iso_isUnitaryHalfBraiding
lean: TensorCategory.isEquivalence_unitaryCenter_ι
lean: TensorCategory.unitaryCenterEquivalence

The unitary center of a tensor $*$-category with simple unit, finitely many simple objects,
conjugates, direct sums and subobjects is monoidally equivalent to the center. The equivalence is
formalized, and it is braided. The consequence that the unitary center is modular is not.
```

**Theorem.** The inclusion $\mathcal Z^*(\mathcal C)\to\mathcal Z(\mathcal C)$ is a braided
monoidal equivalence. More precisely, every object $(X,\gamma)$ of $\mathcal Z(\mathcal C)$ is
isomorphic to $(X,\gamma')$ for a unitary half-braiding $\gamma'$.

```lean-decl
TensorCategory.exists_iso_isUnitaryHalfBraiding
TensorCategory.isEquivalence_unitaryCenter_ι
TensorCategory.unitaryCenterEquivalence
```

The proof averages, as in [Semisimplicity of the center](CenterSemisimple.md). Let $(X,\gamma)$
be an object of $\mathcal Z(\mathcal C)$. Then $\bar\gamma_U=(\gamma_U^{-1})^\dagger$ is also a
half-braiding of $X$, and $\gamma$ is unitary if and only if $\gamma=\bar\gamma$.

1. Averaging $\operatorname{id}_X$ from $\gamma$ to $\bar\gamma$ gives a morphism
   $H\colon(X,\gamma)\to(X,\bar\gamma)$ of $\mathcal Z(\mathcal C)$. The average is a weighted
   sum over the simple objects $A$ of $\mathcal C$ of partial traces of
   $\gamma_A^\dagger\circ\gamma_A$, taken with $\operatorname{coev}_A$ and its dagger. The weight of
   $A$ is the positive real number $\operatorname{ev}_A\circ\operatorname{ev}_A^\dagger$ in place of
   a dimension; it compensates the factor by which Frobenius reciprocity changes the inner
   products. The term of $A$ does not change when the dual of $A$ is rescaled, so the duals need
   not be normalized.
2. $H$ is positive definite: every term is positive semidefinite, and the term of $\mathbf 1$ is
   positive definite.
3. A positive definite $H$ is $g^\dagger g$ for an automorphism $g$ of $X$. The half-braiding
   $\gamma'$ obtained by transporting $\gamma$ along $g$ is unitary, and
   $g\colon(X,\gamma)\to(X,\gamma')$ is an isomorphism in $\mathcal Z(\mathcal C)$.

Hence $\mathcal Z^*(\mathcal C)$ is abelian with finite-dimensional morphism spaces, and with the
dagger of the lemma it is a unitary braided category.

```lean-decl
TensorCategory.dagger_unitaryCenter
TensorCategory.unitaryMonoidal_unitaryCenter
TensorCategory.unitaryBraided_unitaryCenter
```

!!! note "Comparison with the literature"
    [mueger2003subfactors2; Theorem 6.4](@citet) states a monoidal equivalence; since the inclusion
    is braided, the equivalence is braided as well. Müger derives the theorem from a description
    of $\mathcal Z(\mathcal C)$ by idempotents in a larger category, replacing the idempotent of an
    object by a similar orthogonal projection. Our proof averages instead.
