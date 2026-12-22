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
It does pass to a subcategory.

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

Hence $\mathcal Z^*(\mathcal C)$ is abelian with finite-dimensional morphism spaces, and with the
dagger of the lemma it is a unitary braided category.

```lean-decl
TensorCategory.dagger_unitaryCenter
TensorCategory.unitaryMonoidal_unitaryCenter
TensorCategory.unitaryBraided_unitaryCenter
```

Müger states a monoidal equivalence; since the inclusion is braided, the equivalence is braided as
well. He derives the theorem from his description of $\mathcal Z(\mathcal C)$ by idempotents in a
larger category, replacing the idempotent of an object by a similar orthogonal projection. The
formal proof uses an averaging argument instead.

Let $X_1,\dots,X_n$ be the simple objects of $\mathcal C$ up to isomorphism, with $X_1=\mathbf 1$.
For a simple object $A$, the endomorphism $\operatorname{ev}_A\circ\operatorname{ev}_A^\dagger$ of
$\mathbf 1$ is a positive real number $w_A$.

1. If $\gamma$ is a half-braiding of $X$, so is $\bar\gamma_U=(\gamma_U^{-1})^\dagger$. A morphism
   $H\colon(X,\gamma)\to(X,\bar\gamma)$ is an endomorphism $H$ of $X$ with
   $\gamma_U^\dagger\circ(\operatorname{id}_U\otimes H)\circ\gamma_U=H\otimes\operatorname{id}_U$
   for all $U$.
2. Let $L_A=(\gamma_A\otimes\operatorname{id}_{A^*})\circ(\operatorname{id}_X\otimes
   \operatorname{coev}_A)\colon X\to A\otimes X\otimes A^*$, and
   ```math
   H=\sum_iw_{X_i}\,L_{X_i}^\dagger L_{X_i}.
   ```
   This is the average of $\operatorname{id}_X$ from $\gamma$ to $\bar\gamma$ as in
   [Semisimplicity of the center](CenterSemisimple.md), with partial traces taken with
   $\operatorname{coev}_A$ and $\operatorname{coev}_A^\dagger$ and with the weights $w_A$ in place
   of dimensions. The weights compensate the factor by which Frobenius reciprocity changes the inner
   products, so $H$ is a morphism $(X,\gamma)\to(X,\bar\gamma)$. Rescaling the dual of $A$ does not
   change the term of $A$, so no normalization of the duals is needed.
3. $H$ is positive definite: $H^\dagger=H$, and $s^\dagger Hs$ is a positive multiple of the
   identity for every nonzero $s$ from a simple object to $X$. Indeed, every term is positive, and
   $L_{\mathbf 1}$ has a left inverse.
4. A positive definite $H$ is $g^\dagger g$ for an automorphism $g$ of $X$, built from orthonormal
   bases of the spaces $\operatorname{Hom}(X_i,X)$. Then
   $\gamma'_U=(\operatorname{id}_U\otimes g)\circ\gamma_U\circ(g^{-1}\otimes\operatorname{id}_U)$
   is unitary by 1 and $H=g^\dagger g$, and $g\colon(X,\gamma)\to(X,\gamma')$ is an isomorphism in
   $\mathcal Z(\mathcal C)$.

```lean-decl
TensorCategory.UnitaryAverage.average_conj
TensorCategory.UnitaryAverage.isPosDef_average
TensorCategory.exists_iso_comp_dag_eq
TensorCategory.isUnitary_transportHalfBraiding
```
