# Imprimitive groups

This page treats step 4 of the [Cohen classification](CohenClassification.md): the imprimitive
symplectic reflection groups, which are the groups $G_n(K,H)$ for $n\ge3$ and $G(K,H,\alpha)$ for
$n=2$, a corrected form of [cohen1980finite; Theorems 2.6 and 2.9](@cite) (see the
[corrections](Literature/cohen1980finite.md#Corrections)). Notation and the list are those of the
[Cohen classification](CohenClassification.md).

## Classification

**Imprimitive groups.** For $n\ge3$ the imprimitive groups are the groups $G_n(K,H)$, with $K$ and
$H$ unique up to conjugacy [cohen1980finite; Theorem 2.9](@cite). For $n=2$ the groups
$G(K,H,\alpha)$ are classified from the normal subgroups and automorphisms of $K$ for $K=T,O,I$,
and for $K=D_m$ by Waldron's parametrization by reflection systems
[waldron2025elementary; Theorems 5.1 and 5.2](@cite). The proofs use Waldron's explicit generators
[waldron2025elementary; (5.35)](@cite), which is why the list uses the groups $G_m(a,b,r)$.

```lean-decl
SymplecticReflectionGroup.eq_monomialGroup
SymplecticReflectionGroup.conj_of_monomialGroup_conj
SymplecticReflectionGroup.eq_cohenGroup
SymplecticReflectionGroup.conj_pairGroup_cases
SymplecticReflectionGroup.cohen_rankTwo
```
