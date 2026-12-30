# The unitary center

This page carries out the unitary center of the [Drinfeld center](Center.md). The dagger of a
unitary fusion category $\mathcal C$ does not pass to $\mathcal Z(\mathcal C)$, but it passes to
the full subcategory of objects with unitary half-braiding, and this subcategory is equivalent to
$\mathcal Z(\mathcal C)$. So $\mathcal Z(\mathcal C)$ is equivalent to a unitary braided fusion
category, which is what [braiding universality](BraidingUniversality.md) needs. The unitary
center and the equivalence are those of [mueger2003subfactors2; Section 6](@cite); the proof of
the equivalence averages instead.

## Setting

Let $\mathcal C$ be a fusion category over $\mathbb C$ with a dagger structure for which the
monoidal structure is unitary, as on the page [Unitary categories](Unitary.md#Dagger-structures).
The duals need not be compatible with the dagger. A morphism $f\colon(X,\gamma)\to(Y,\delta)$ of
$\mathcal Z(\mathcal C)$ is a morphism $X\to Y$ of $\mathcal C$, but $f^\dagger$ need not be a
morphism $(Y,\delta)\to(X,\gamma)$.

## Unitary half-braidings

**Definition.** A half-braiding $\gamma$ of $X$ is *unitary* if $\gamma_U^\dagger=\gamma_U^{-1}$
for every object $U$. The *unitary center* $\mathcal Z^*(\mathcal C)$ is the full subcategory of
$\mathcal Z(\mathcal C)$ on the objects with unitary half-braiding.

This is [mueger2003subfactors2; Definition 6.1](@cite). The unitary center contains the unit
object and is closed under the tensor product, so it is a braided monoidal category, and the
inclusion into $\mathcal Z(\mathcal C)$ is a braided monoidal functor.

```lean-decl
TensorCategory.IsUnitaryHalfBraiding
TensorCategory.UnitaryCenter
```

## The dagger of the unitary center

**Proposition.** If $f\colon(X,\gamma)\to(Y,\delta)$ is a morphism of $\mathcal Z(\mathcal C)$
and $\gamma$ and $\delta$ are unitary, then $f^\dagger$ is a morphism $(Y,\delta)\to(X,\gamma)$.

This is [mueger2003subfactors2; Lemma 6.2](@cite).

```lean-decl
TensorCategory.dag_comm
TensorCategory.UnitaryCenter.dag
```

*Idea of the proof.* Apply the dagger to
$(\operatorname{id}_U\otimes f)\circ\gamma_U=\delta_U\circ(f\otimes\operatorname{id}_U)$ and use
$\gamma_U^\dagger=\gamma_U^{-1}$ and $\delta_U^\dagger=\delta_U^{-1}$. This needs neither
rigidity nor finiteness.

## The unitary center is equivalent to the center

**Theorem.** Every object $(X,\gamma)$ of $\mathcal Z(\mathcal C)$ is isomorphic to
$(X,\gamma')$ for a unitary half-braiding $\gamma'$. Hence the inclusion
$\mathcal Z^*(\mathcal C)\to\mathcal Z(\mathcal C)$ is a braided monoidal equivalence, and
$\mathcal Z^*(\mathcal C)$, with the dagger of the previous proposition, is a unitary braided
category.

This is [mueger2003subfactors2; Theorem 6.4](@cite) without the modularity, with a different
proof; see the [comment](../Literature/mueger2003subfactors2.md#comment-theorem-6.4).

```lean-decl
TensorCategory.exists_iso_isUnitaryHalfBraiding
TensorCategory.isEquivalence_unitaryCenter_ι
TensorCategory.unitaryBraided_unitaryCenter
```

*Idea of the proof.* The proof averages, as for the
[averaging operator](CenterSemisimple.md#The-averaging-operator). Let $(X,\gamma)$ be an object
of $\mathcal Z(\mathcal C)$. Then $\bar\gamma_U=(\gamma_U^{-1})^\dagger$ is also a half-braiding
of $X$, and $\gamma$ is unitary if and only if $\gamma=\bar\gamma$.

1. **An intertwiner.** Averaging $\operatorname{id}_X$ from $\gamma$ to $\bar\gamma$ gives a
   morphism $H\colon(X,\gamma)\to(X,\bar\gamma)$ of $\mathcal Z(\mathcal C)$. The average is a
   weighted sum over the simple objects $A$ of $\mathcal C$ of partial traces of
   $\gamma_A^\dagger\circ\gamma_A$, taken with $\operatorname{coev}_A$ and its dagger. The weight
   of $A$ is the positive real number $\operatorname{ev}_A\circ\operatorname{ev}_A^\dagger$ in
   place of a dimension; it compensates the factor by which Frobenius reciprocity changes the
   inner products. The term of $A$ does not change when the dual of $A$ is rescaled, so the duals
   need not be normalized.
2. **Positivity.** $H$ is positive definite: every term is positive semidefinite, and the term
   of $\mathbf 1$ is positive definite.
3. **The unitary half-braiding.** A positive definite $H$ is $g^\dagger g$ for an automorphism
   $g$ of $X$. The half-braiding $\gamma'$ obtained by transporting $\gamma$ along $g$ is
   unitary, and $g\colon(X,\gamma)\to(X,\gamma')$ is an isomorphism in
   $\mathcal Z(\mathcal C)$.
