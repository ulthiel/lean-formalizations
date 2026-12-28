# Primitive groups

This page treats steps 5 and 6 of the [Cohen classification](CohenClassification.md): the
primitive symplectic reflection groups that are imprimitive over $\mathbb C$, which are the
groups $E(H)$ of rank $2$, and those that are primitive over $\mathbb C$, which are the groups of
[cohen1980finite; Table II](@cite). Notation and the list are those of the
[Cohen classification](CohenClassification.md).

## Groups $E(H)$

A primitive symplectic reflection group which is imprimitive over $\mathbb C$ has rank $2$ and is
a group $E(H)$ [cohen1980finite; Theorem 3.6](@cite). The proof uses a block argument: being
interchanged by a reflection is an equivalence relation on the members of a minimal system of
imprimitivity, and its classes are blocks. The groups $H$ [cohen1980finite; Lemma 3.3](@cite) are
given without coordinates by the condition $\det(x)^d=\chi(x)$ of the
[Cohen classification](CohenClassification.md). The group $E(H)$ is imprimitive for
$H=G_{12},G_{13},G_{22}$, and only for these [taylor2025systems; Theorem 7.9](@cite),
[waldron2026imprimitive; Lemma 2.4](@cite); they are the parameters $d=1$, and $d=2$ with
$\chi=1$, excluded in family 4.

```lean-decl
SymplecticReflectionGroup.cohenH
SymplecticReflectionGroup.cohenE
SymplecticReflectionGroup.classification_complexImprimitive
```

## Groups primitive over $\mathbb C$

The proof follows the proof of the Shephard–Todd classification in [lehrer2009unitary](@cite):
Blichfeldt's bound and the traces of products of two reflections restrict the reflection orders
($2$ for $n\ge3$; $2$, $3$ or $4$ for $n=2$) and the angles between roots; the roots form
quaternionic line systems, which are classified; and each group preserves a lattice and is
therefore finite. In rank $2$ the covering $\operatorname{Sp}(2)\to\operatorname{SO}(5)$ turns the
roots of reflections of order $2$ into a line system in $\mathbb R^5$. The Shephard–Todd
classification itself is used only for complex groups. The groups are given by own models; the
reflections in the root lines of [cohen1980finite; Table II](@cite), with the corrections on the
page [Finite quaternionic reflection groups](Literature/cohen1980finite.md), generate these models in explicit frames.

```lean-decl
SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two
SymplecticReflectionGroup.OrderThree.IsQFrame.axes_and_orders
SymplecticReflectionGroup.classification_high
```
