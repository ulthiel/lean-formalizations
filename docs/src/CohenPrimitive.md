# Primitive symplectic reflection groups

This page carries out steps 5 and 6 of the proof of the
[Cohen classification](CohenClassification.md#Idea-of-the-proof): the symplectic reflection groups
without a system of imprimitivity of quaternionic subspaces. If such a group is imprimitive as a
complex group, it has rank two and is one of Cohen's groups $E(H)$
[cohen1980finite; Theorem 3.6](@cite), where three groups of Cohen's list have to be excluded
[taylor2025systems; Theorem 7.9](@cite), [waldron2026imprimitive; Lemma 2.4](@cite). If it is
primitive as a complex group, it is one of the thirteen groups of
[cohen1980finite; Table II](@cite) [cohen1980finite; Theorem 4.2](@cite). Cohen derives the
second case from classifications of finite primitive linear groups. The proof here classifies the
roots of the reflections directly, in the spirit of the
[line systems](ShephardToddLineSystems.md) of the Shephard–Todd classification, and is our own.

## Setting

Notation is that of the page [The Cohen classification](CohenClassification.md#Setting), in
particular the groups $E(H)$ of [The groups of the list](CohenClassification.md#The-groups-of-the-list).
A symplectic reflection group is *primitive over $\mathbb H$* if it has no system of imprimitivity
whose members are $J$-stable, and *primitive over $\mathbb C$* if it is primitive as a group of
complex linear maps of $V$, as defined on the page
[Finite primitive unitary groups](PrimitiveUnitaryGroups.md#Setting). A symplectically irreducible
group is irreducible over $\mathbb C$ if and only if it is proper, by
[Irreducibility over the complex numbers](CohenClassification.md#Irreducibility-over-the-complex-numbers).

A symplectic reflection $r$ commuting with $J$ has the form
$rv=v+(\zeta-1)\langle a,v\rangle a+(\bar\zeta-1)\langle Ja,v\rangle Ja$ for a unit vector $a$, a
*root* of $r$, and a complex number $\zeta\ne1$ of absolute value $1$, its *eigenvalue* on $a$. The
order of $r$ is the order of $\zeta$.

## Systems of imprimitivity over the complex numbers

A proper group may still be imprimitive over $\mathbb C$, with a system of imprimitivity whose
members are not $J$-stable. Such systems are very restricted.

**Proposition.** Let $G$ be a finite group of unitary maps that acts irreducibly on $V$.

1. The members of a system of imprimitivity of $G$ are pairwise orthogonal.
2. If $G$ commutes with $J$ and not all members of a system of imprimitivity are $J$-stable, then
   $\langle Jx,y\rangle=0$ for $x$ and $y$ in the same member.
3. If $G$ is a symplectic reflection group, the members of a system of imprimitivity have
   dimension at most $2$. A symplectic reflection in $G$ that maps a member $W_1$ of dimension $2$
   onto another member $W_2$ maps $W_2$ onto $W_1$ and fixes all other members pointwise.

Parts 1 and 2 generalize [cohen1980finite; Proposition 1.2 (ii), (iii)](@cite), part 3 is contained
in [cohen1980finite; Lemma 3.4 (i), (iii)](@cite).

```lean-decl
SymplecticReflectionGroup.inner_map_eq_zero_of_mem
SymplecticReflectionGroup.finrank_le_two
SymplecticReflectionGroup.apply_eq_of_map_ne
```

## The groups E(H)

The groups $E(H)$ are the examples of groups that are primitive over $\mathbb H$ but not over
$\mathbb C$.

**Theorem.** Let $W$ be a Lagrangian plane with orthonormal basis $u_1,u_2$, let $s$ be the map of
[The groups of the list](CohenClassification.md#The-groups-of-the-list), and let $H$ be a group of
family 4 of the [Cohen list](CohenClassification.md#The-Cohen-list). Then $E(H)$ is a symplectic
reflection group, irreducible over $\mathbb C$ and primitive over $\mathbb H$, and $\{W,JW\}$ is a
system of imprimitivity of $E(H)$. Conversely, let $G$ be a symplectic reflection group,
irreducible over $\mathbb C$ and primitive over $\mathbb H$, with a system of imprimitivity
$\{W,JW\}$, $\dim W=2$. Then some element of $G$ preserves $W$ and has on $W$ a determinant
different from $\pm1$.

This corrects [cohen1980finite; Lemma 3.2](@cite), which also admits the parameters $d=1$, and
$d=2$ with $\chi=1$. For these, $H$ is $G_{12}$, $G_{13}$ or $G_{22}$, every element of $H$ has
determinant $\pm1$, and $E(H)$ is imprimitive over $\mathbb H$
[taylor2025systems; Theorem 7.9](@cite), [waldron2026imprimitive; Lemma 2.4](@cite); see the
[correction](Literature/cohen1980finite.md#correction-lemma-3.2).

```lean-decl
SymplecticReflectionGroup.IsCohenSwap.cohenE_cohenH
SymplecticReflectionGroup.exists_det_sq_ne_one
SymplecticReflectionGroup.cohenH
```

*Idea of the proof.* If every element of $G$ preserving $W$ had determinant $\pm1$ on $W$, every
$g\in G$ would commute or anticommute with a symplectic reflection $s\in G$ that interchanges $W$
and $JW$. The eigenspaces of $s$ would then form a system of imprimitivity of $J$-stable
subspaces.

## Primitive groups that are imprimitive over the complex numbers

**Theorem.** Let $G$ be a symplectic reflection group that is irreducible and imprimitive over
$\mathbb C$, with $\dim V>2$. Then $G$ is primitive over $\mathbb H$ if and only if $V$ has rank
$2$ and $G=E(H)$ for a Lagrangian plane $W$ with orthonormal basis and a group $H$ of family 4 of
the [Cohen list](CohenClassification.md#The-Cohen-list).

This is [cohen1980finite; Theorem 3.6](@cite) with the groups $H$ of
[cohen1980finite; Lemma 3.3](@cite), corrected as in the previous section, and with a corrected
proof; see the [correction](Literature/cohen1980finite.md#correction-theorem-3.6). It is the case
of rank two of [waldron2026imprimitive; Theorem 2.1](@cite).

```lean-decl
SymplecticReflectionGroup.classification_complexImprimitive
SymplecticReflectionGroup.exists_eq_cohenE
SymplecticReflectionGroup.exists_eq_cohenH
```

*Idea of the proof.*

1. **Two members.** By the
   [Proposition on systems of imprimitivity](#Systems-of-imprimitivity-over-the-complex-numbers),
   a symplectic reflection moves at most two members of a system of imprimitivity. Being
   interchanged by a symplectic reflection is an equivalence relation on the members of a minimal
   system, and its classes are blocks. Primitivity over $\mathbb H$ leaves a system $\{W,JW\}$ with
   a Lagrangian plane $W$, so $V$ has rank $2$.
2. **The determinant condition.** For a symplectic reflection $s\in G$ with $sW=JW$ and $g\in G$
   preserving $W$, the element $sg^{-1}sg$ acts on $W$ as the scalar $\det(g|_W)$
   [cohen1980finite; proof of Lemma 3.3](@cite), [waldron2026imprimitive; Equation (2.9)](@cite). Two such
   reflections agree on $W$ up to a scalar [waldron2026imprimitive; Lemma 2.1 (ii)](@cite). So
   the restriction $H$ of the stabilizer of $W$ contains the scalar $\det h$ for every $h\in H$,
   and $G=E(H)$.
3. **The groups H.** $H$ is a primitive group on $W$, generated by reflections and scalars. By
   the [Shephard–Todd classification of rank two](ShephardToddRankTwo.md#Classification-of-the-primitive-groups-of-rank-two),
   the condition on determinants leaves the groups of family 4.

## Orders of symplectic reflections

From here on, $G$ is primitive over $\mathbb C$. The first step bounds the orders of its
reflections and the rank.

**Theorem.** Let $G$ be a finite group of unitary maps commuting with $J$ and primitive on $V$.

1. If $\dim V>4$, every symplectic reflection in $G$ has order $2$.
2. If $\dim V=4$, every symplectic reflection in $G$ has order $2$, $3$ or $4$.
3. If $G$ is a symplectic reflection group, then $\dim V\le10$.

This replaces [cohen1980finite; Proposition 4.1](@cite), which relies on Huffman's classification
of linear groups containing an element with an eigenspace of codimension two; see the
[comment](Literature/cohen1980finite.md#comment-proposition-4.1). The proof is our own.

```lean-decl
SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two
SymplecticReflectionGroup.exists_isQRoot_of_dim_four
SymplecticReflectionGroup.finrank_le_ten
```

*Idea of the proof.* To exclude reflections of order three for $\dim V>4$, take two roots $a$, $b$
of reflections with the same eigenvalue $\zeta$ of order three and
$|\langle a,b\rangle|^2=|\langle Ja,b\rangle|^2=\frac13$, and let $U$ be the span of $a,Ja,b,Jb$.
The orthogonality of the characters of a group of order three and Bessel's inequality show that a
further root is either orthogonal to $U$ or lies in $U$. Since the roots span $V$ and are connected,
they all lie in $U$, which contradicts $\dim U\le4<\dim V$.

## Groups of rank two primitive over the complex numbers

In rank two the double covering $\operatorname{Sp}(2)\to\operatorname{SO}(5)$ turns quaternionic
roots into vectors of $\mathbb R^5$. It maps $G$ to a finite group of rotations and a root $b$ to a
unit vector $z$, the *axis* of $b$, such that the image of a reflection with root $b$ and
eigenvalue $\zeta$ fixes $z$ and rotates $z^\perp$ isoclinically by the angle of $\zeta$.

**Theorem.** Let $G$ be a symplectic reflection group on $V$ of rank $2$ that is primitive over
$\mathbb C$. Then, in a suitable quaternionic frame, $G$ is one of the six groups $O_1$, $O_2$,
$O_3$, $P_1$, $P_2$, $P_3$, and these six groups are symplectic reflection groups primitive over
$\mathbb C$ in every quaternionic frame. In a suitable frame, either $G$ has no reflections of
order two and all its reflections have order three, or the axes of its reflections of order two
form the line system $A_1^5$ or $B_5$ and all reflections have order two or four, or they form
$A_5$ and all reflections have order two or three.

This is the case of rank two of [cohen1980finite; Theorem 4.2](@cite), with our own proof; see the
[comment](Literature/cohen1980finite.md#comment-theorem-4.2).

```lean-decl
SymplecticReflectionGroup.OrderThree.classification_four
SymplecticReflectionGroup.OrderThree.models_four
SymplecticReflectionGroup.OrderThree.IsQFrame.axes_and_orders
```

*Idea of the proof.* The axes of the reflections of order two form a line system in $\mathbb R^5$,
which the classification of line systems of [lehrer2009unitary](@cite) determines; the rotation
angles then restrict the orders of the other reflections. Without reflections of order two, the
roots of the reflections of order three are, in a suitable frame, those of $O_1$ or of $O_2$.

```lean-decl
SymplecticReflectionGroup.OrderThree.roots_eq_o1_or_o2
```

## Groups of rank at least three primitive over the complex numbers

**Theorem.** Let $G$ be a symplectic reflection group that is primitive over $\mathbb C$, with
$\dim V>4$. Then there is an orthonormal quaternionic frame $f$ of $V$ such that $G$ is generated
by the reflections of order two in the vectors whose coordinates with respect to $f$ lie in one of
the systems $Q$, $R$ (rank $3$), $S_1$, $S_2$, $S_3$, $T$ (rank $4$) or $U$ (rank $5$) of
[cohen1980finite; Table II](@cite). Conversely, for every such frame these seven groups are
symplectic reflection groups primitive over $\mathbb C$.

This is the case of rank at least three of [cohen1980finite; Theorem 4.2](@cite), with our own
proof; Table II gives the wrong rank for $T$, see the
[correction](Literature/cohen1980finite.md#correction-table-ii-t).

```lean-decl
SymplecticReflectionGroup.classification_high
SymplecticReflectionGroup.models_high
```

*Idea of the proof.* By the [orders of symplectic reflections](#Orders-of-symplectic-reflections),
all reflections have order two. Their roots form a system of quaternionic lines closed under the
reflections, with restricted angles, which is classified directly, in the spirit of the
[line systems](ShephardToddLineSystems.md) of the Shephard–Todd classification.

## The thirteen groups primitive over the complex numbers

**Definition.** The groups $O_1$, $O_2$, $O_3$, $P_1$, $P_2$, $P_3$ of rank two and $Q$, $R$,
$S_1$, $S_2$, $S_3$, $T$, $U$ of higher rank are the groups of the two previous theorems. A group
*has type* $t$ for one of these thirteen names if it is the group $t$ with respect to some frame.

**Theorem.** A symplectic reflection group of rank at least $2$ that is primitive over
$\mathbb C$ has one of the thirteen types, and groups of different types are not conjugate by a
unitary map commuting with $J$.

This is [cohen1980finite; Theorem 4.2](@cite) with corrections of Table II; see the
[comment](Literature/cohen1980finite.md#comment-theorem-4.2) and the corrections of
[Table II (O₁)](Literature/cohen1980finite.md#correction-table-ii-o), [Table II (O₃)](Literature/cohen1980finite.md#correction-table-ii-o-2)
and [Table II (T)](Literature/cohen1980finite.md#correction-table-ii-t). The non-conjugacy is our
own.

```lean-decl
SymplecticReflectionGroup.classification_primitive
SymplecticReflectionGroup.CohenPrimType.eq_of_conj
SymplecticReflectionGroup.IsCohenPrimitiveOf
```

*Idea of the proof.* The dimension separates the ranks. In rank two, $O_1\le O_2$ in the same
frame, and $O_1$ preserves a quartic form that $O_2$ does not preserve, so a conjugation between
them would force $O_1=O_2$. The other groups of rank two are separated by their reflections of
order three, by generation by elements of order three and by their orders; the groups of higher
rank by the [root data](#The-root-data-of-Table-II) of the next section.

## The root data of Table II

Cohen describes each group of Table II by a root system and by two groups of unit quaternions
attached to a root. These data check the table and separate the groups.

**Definition.** For a root $a$ of a group $G$, let $K_a$ be the group of unit quaternions
$\lambda$ with $\lambda a=ga$ for some $g\in G$, and $H_a$ the group of those $\lambda$ for which
such a $g$ can be chosen to fix the quaternionic orthogonal complement of $a$ pointwise
[cohen1980finite; Notation 1.7](@cite). Cohen works with right modules; see the
[comment](Literature/cohen1980finite.md#comment-general).

**Proposition.** Let $G$ be a finite group of unitary maps commuting with $J$ and $a\ne0$. Then
$K_a$ is finite, $H_{ga}=H_a$ and $K_{ga}=K_a$ for $g\in G$, and
$H_{\lambda a}=\lambda H_a\lambda^{-1}$, $K_{\lambda a}=\lambda K_a\lambda^{-1}$ for units
$\lambda$. The root lines listed in [cohen1980finite; Table II](@cite), with the corrections, are
those of the thirteen groups of the previous section, and for all of them except $O_2$ the groups
$H_a$ and $K_a$ are as listed.

The first statements are [cohen1980finite; Corollary 1.8](@cite); the computation of the table is
our own.

```lean-decl
SymplecticReflectionGroup.unitStab
SymplecticReflectionGroup.reflStab
SymplecticReflectionGroup.reflClosure_cohenQ
```

*Idea of the proof.* For a group of rank at least three, the roots form one orbit of lines, so
$|K_a|$ does not depend on the root. It separates $Q$ ($K_a\cong D_3$) from $R$ ($K_a\cong I$),
and $T$ ($K_a\cong I$) from $S_1$, $S_2$, $S_3$ ($K_a\cong T$).
