# Unitary categories

Unitary categories are complex linear categories with a positive involution on morphisms, the
dagger, compatible with the monoidal structure. They are the setting of
[braiding universality](BraidingUniversality.md) and of the
[unitary center](CenterUnitary.md). This page defines them and shows that a unitary braided fusion
category has a ribbon structure, constructed directly from the dagger; the construction is our
own.

## Setting

Let $\mathcal C$ be an abelian $\mathbb C$-linear category.

## Dagger structures

**Definition.** A *dagger structure* on $\mathcal C$ consists of conjugate-linear maps
```math
\operatorname{Hom}(P,Q)\longrightarrow\operatorname{Hom}(Q,P),\qquad f\longmapsto f^\dagger,
```
such that $(f^\dagger)^\dagger=f$ and $(gf)^\dagger=f^\dagger g^\dagger$, and such that
$f^\dagger f$ is a positive multiple of the identity for every nonzero morphism $f\colon T\to P$
from a simple object $T$. If $\mathcal C$ is monoidal, it is *unitary* if
$(f\otimes g)^\dagger=f^\dagger\otimes g^\dagger$ and the associators and unit constraints are
unitary. A unitary *braided* category is in addition equipped with a braiding that is unitary.

!!! note "Difference to the usual definition"
    Usually one requires that the endomorphism algebras are $C^*$-algebras and that $f^\dagger f$
    is a positive element, which is nonzero if $f\ne0$, for all morphisms $f$. For a fusion
    category this is equivalent to the condition above; the equivalence is not formalized.

```lean-decl
TensorCategory.Dagger
TensorCategory.UnitaryMonoidal
TensorCategory.UnitaryBraided
```

Given a dagger structure, $f^\dagger g=\langle f,g\rangle\operatorname{id}_T$ defines a scalar
product on $\operatorname{Hom}(T,P)$ for every simple object $T$. If $\mathcal C$ is semisimple,
$\operatorname{End}(P)$ is the product of the algebras
$\operatorname{End}(\operatorname{Hom}(T,P))$, with $T$ running over the simple objects up to
isomorphism, and $\dagger$ corresponds to the adjoint.

## The ribbon structure of a unitary braided fusion category

A unitary fusion category has a canonical spherical structure, see
[EGNO; Proposition 9.5.1](@cite) for pseudo-unitary categories, and in the braided case this
gives a ribbon structure. Here the twist is constructed directly from the dagger.

**Theorem.** A unitary braided fusion category has a
[ribbon structure](Ribbon.md#Twists-and-ribbon-structures).

The construction is our own. That the dimensions for this ribbon structure are positive is not
formalized.

```lean-decl
TensorCategory.exists_ribbonStructure
TensorCategory.twistScalar
```

*Idea of the proof.* Let $T$ be a simple object with dual $T^*$, evaluation $\operatorname{ev}$
and coevaluation $\operatorname{coev}$. The morphism
```math
(\operatorname{id}_T\otimes\operatorname{coev}^\dagger)\circ(c_{T,T}\otimes\operatorname{id}_{T^*})\circ
(\operatorname{id}_T\otimes\operatorname{coev})\colon T\longrightarrow T
```
is a nonzero scalar. If $\operatorname{coev}$ is multiplied by a scalar, this scalar is multiplied
by a positive number, so its phase $\theta_T$ does not depend on the choice of the dual; this is
the twist of $T$. To see that the double braiding acts on $\operatorname{Hom}(S,X\otimes Y)$ by
$\theta_S\theta_X^{-1}\theta_Y^{-1}$ for simple objects $S,X,Y$, one shows that the quotient of
these two operators is positive. Since it is unitary, it is the identity.
