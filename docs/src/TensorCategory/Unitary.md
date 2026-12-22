# Unitary categories

Unitary categories are complex linear categories with a positive involution on morphisms, the
dagger, compatible with the monoidal structure. A unitary braided fusion category has a twist,
which we construct directly.

## Definition

A *dagger structure* on an abelian $\mathbb C$-linear category consists of conjugate-linear maps
```math
\operatorname{Hom}(P,Q)\longrightarrow\operatorname{Hom}(Q,P),\qquad f\longmapsto f^\dagger,
```
such that $(f^\dagger)^\dagger=f$ and $(gf)^\dagger=f^\dagger g^\dagger$, and such that $f^\dagger f$ is a positive
multiple of the identity for every nonzero morphism $f\colon T\to P$ from a simple object $T$.
A monoidal category with a dagger structure is *unitary* if $(f\otimes g)^\dagger=f^\dagger\otimes g^\dagger$ and
the associators and unit constraints are unitary. A unitary *braided* category is in addition equipped with a braiding
that is unitary.

```lean-decl
TensorCategory.Dagger
TensorCategory.UnitaryMonoidal
TensorCategory.UnitaryBraided
```

!!! note "Difference to the usual definition"
    Usually one requires that the endomorphism algebras are $C^*$-algebras and that $f^\dagger f$
    is a positive element, which is nonzero if $f\ne0$, for all morphisms $f$. For a fusion
    category this is equivalent to the condition above, but the equivalence is not formalized.
    Given the condition above, $f^\dagger g=\langle f,g\rangle\operatorname{id}_T$ defines a scalar
    product on $\operatorname{Hom}(T,P)$ for every simple object $T$. By semisimplicity,
    $\operatorname{End}(P)$ is the product of the algebras $\operatorname{End}(\operatorname{Hom}(T,P))$,
    with $T$ running over the simple objects up to isomorphism, and $\dagger$ corresponds to the
    adjoint.

## The ribbon structure

**Theorem.** A unitary braided fusion category has a [ribbon structure](@ref "Ribbon categories").

```lean-decl
TensorCategory.exists_ribbonStructure
```

A unitary fusion category has a canonical spherical structure, see [EGNO; Proposition 9.5.1](@citet) for
pseudo-unitary categories, and in the braided case this gives a ribbon structure. Instead, we construct the twist
directly. Let $T$ be a simple object with dual $T^*$, evaluation $\operatorname{ev}$ and coevaluation
$\operatorname{coev}$. The morphism
```math
(\operatorname{id}_T\otimes\operatorname{coev}^\dagger)\circ(c_{T,T}\otimes\operatorname{id}_{T^*})\circ
(\operatorname{id}_T\otimes\operatorname{coev})\colon T\longrightarrow T
```
is a nonzero scalar. If $\operatorname{coev}$ is multiplied by a scalar, this scalar is multiplied by a positive
number. Hence, its phase $\theta_T$ does not depend on the choice of the dual. This is the twist of $T$. To see
that the double braiding acts on $\operatorname{Hom}(S,X\otimes Y)$ by $\theta_S\theta_X^{-1}\theta_Y^{-1}$ for
simple objects $S,X,Y$, we show that the quotient of these two operators is positive. Since it is unitary, it is the
identity.

```lean-decl
TensorCategory.twistScalar
```

We do not show that the dimensions for this ribbon structure are positive.
