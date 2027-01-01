# Finite quaternionic reflection groups

[cohen1980finite](@citet) classifies the finite quaternionic reflection groups. The corrected
classification is formalized, with existence and non-conjugacy of all groups; it is stated on
[The Cohen classification](../CohenClassification.md), and its proof is on
[Imprimitive symplectic reflection groups](../CohenImprimitive.md) and
[Primitive symplectic reflection groups](../CohenPrimitive.md). That groups of different types are
not isomorphic, up to two exceptions, is on
[Symplectic reflection representations](../SymplecticReflectionRepresentations.md).

## Results

**Section 1.** A quaternionic group is complex if $V=W\oplus Wj$ for an invariant complex subspace $W$, and proper otherwise.\
Status: Formalized\
Manual: [The Cohen classification › Setting](../CohenClassification.md#Setting)\
Lean: [`SymplecticReflectionGroup.IsComplex`](@lean)

**Example 1.1.** The finite subgroups of the unit quaternions up to conjugacy: $C_m$, $D_m$, $T$, $O$, $I$.\
Status: Formalized\
Manual: [The Cohen classification › Groups of rank one](../CohenClassification.md#Groups-of-rank-one)\
Lean: [`SymplecticReflectionGroup.rankOne_classification`](@lean), [`SymplecticReflectionGroup.cohen_finite_subgroup`](@lean)

**Example 1.1, Theorems 2.6, 2.9, 3.6 and 4.2.** The finite quaternionic reflection groups up to conjugacy.\
Status: Formalized with correction (see the [correction](#correction-example-1.1-theorems-2.6-2.9-3.6-and-4.2))\
Manual: [The Cohen classification › Classification up to conjugacy](../CohenClassification.md#Classification-up-to-conjugacy)\
Lean: [`SymplecticReflectionGroup.cohen_compact`](@lean), [`SymplecticReflectionGroup.cohen_classification`](@lean)

**Proposition 1.2 (i).** A symplectically irreducible proper group acts irreducibly on the complexification.\
Status: Formalized more generally (an iff, for any set of linear maps commuting with J)\
Manual: [The Cohen classification › Irreducibility over the complex numbers](../CohenClassification.md#Irreducibility-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.isIrreducible_iff`](@lean)

**Proposition 1.2 (ii), (iii).** The members of a system of imprimitivity of the complexification are pairwise orthogonal, and $(Jx\mid y)=0$ for $x$, $y$ in the same member.\
Status: Formalized more generally (part (ii) for every irreducible unitary group, part (iii) for every system of imprimitivity whose members are not $J$-stable)\
Manual: [Primitive symplectic reflection groups › Systems of imprimitivity over the complex numbers](../CohenPrimitive.md#Systems-of-imprimitivity-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.isOrtho_of_isIrreducible`](@lean), [`SymplecticReflectionGroup.inner_map_eq_zero_of_mem`](@lean)

**Proposition 1.4, (iii) ⇒ (ii).** Finite groups preserving a symplectic form are conjugate into the unitary symplectic group.\
Status: Formalized more generally (for any set of unitary maps preserving a nondegenerate alternating form)\
Manual: [The Cohen classification › Quaternionic structures from symplectic forms](../CohenClassification.md#Quaternionic-structures-from-symplectic-forms)\
Lean: [`QuaternionicStructure.exists_of_isAlt`](@lean), [`SymplecticReflectionGroup.exists_of_isAlt`](@lean)

**Definition 1.5.** Quaternionic reflections and quaternionic reflection groups.\
Status: Formalized\
Manual: [The Cohen classification › Setting](../CohenClassification.md#Setting)\
Lean: [`SymplecticReflectionGroup.IsSymplecticReflection`](@lean), [`SymplecticReflectionGroup.IsSymplecticReflectionGroup`](@lean)

**Proposition 1.6 (iii).** Decomposition of a symplectic reflection group into symplectically irreducible ones.\
Status: Formalized\
Manual: [The Cohen classification › Decomposition into symplectically irreducible groups](../CohenClassification.md#Decomposition-into-symplectically-irreducible-groups)\
Lean: [`SymplecticReflectionGroup.decomposition`](@lean)

**Notation 1.7.** The groups $H_a$ and $K_a$ attached to a root $a$.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflStab`](@lean), [`SymplecticReflectionGroup.unitStab`](@lean)

**Corollary 1.8 (i).** $K_a$ is a finite subgroup of $\operatorname{U}_1(\mathbb H)$ containing $H_a$ as a normal subgroup.\
Status: Partially formalized (only the finiteness of $K_a$)\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.finite_unitStab`](@lean)

**Corollary 1.8 (ii), (iii).** The groups $H_a$ and $K_a$ are invariant under the group and conjugated by scalars.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflStab_map`](@lean), [`SymplecticReflectionGroup.reflStab_qsmul`](@lean), [`SymplecticReflectionGroup.unitStab_map`](@lean), [`SymplecticReflectionGroup.unitStab_qsmul`](@lean)

**Notation 2.1.** $G(K,H,\alpha)$ has order $2|K||H|$ and is an irreducible reflection group if $L_\alpha$ generates $K$ and $K\ne C_1,C_2$.\
Status: Formalized\
Manual: [Imprimitive symplectic reflection groups › The groups G(K,H,α)](../CohenImprimitive.md#The-groups-G(K,H,α))\
Lean: [`SymplecticReflectionGroup.card_cohenGroup`](@lean), [`SymplecticReflectionGroup.isSymplecticReflectionGroup_cohenGroup`](@lean), [`SymplecticReflectionGroup.isSymplecticallyIrreducible_cohenGroup`](@lean)

**Theorem 2.2.** The imprimitive groups of rank two are the groups $G(K,H,\alpha)$ with $L_\alpha$ generating $K$.\
Status: Formalized\
Manual: [Imprimitive symplectic reflection groups › Imprimitive groups of rank two](../CohenImprimitive.md#Imprimitive-groups-of-rank-two)\
Lean: [`SymplecticReflectionGroup.eq_cohenGroup`](@lean)

**Lemma 2.3.** If $K$ and $K'$ are not conjugate, then $G(K,H,\alpha)$ and $G(K',H',\beta)$ are not conjugate.\
Status: Formalized with correction (see the [correction](#correction-lemma-2.3))\
Manual: [Imprimitive symplectic reflection groups › Conjugacy of groups of rank two](../CohenImprimitive.md#Conjugacy-of-groups-of-rank-two)\
Lean: [`SymplecticReflectionGroup.conj_cohenGroup_cases`](@lean)

**Lemma 2.4.** Conjugacy criteria for the groups $G(K,H,\alpha)$.\
Status: Partially formalized (part (iii) only for $H\not\subseteq\{\pm1\}$)\
Manual: [Imprimitive symplectic reflection groups › Conjugacy of groups of rank two](../CohenImprimitive.md#Conjugacy-of-groups-of-rank-two)\
Lean: [`SymplecticReflectionGroup.exists_conj_cohenGroup`](@lean), [`SymplecticReflectionGroup.exists_conj_cohenGroup_twist`](@lean), [`SymplecticReflectionGroup.conj_pairGroup_cases`](@lean)

**Remark 2.5.** For abelian $K/H$, $\alpha$ is the inversion; for cyclic $K$ the group is complex, namely $G(mr,r,2)$.\
Status: Partially formalized (without the identification with $G(mr,r,2)$)\
Manual: [Imprimitive symplectic reflection groups › The groups G(K,H,α)](../CohenImprimitive.md#The-groups-G(K,H,α))\
Lean: [`SymplecticReflectionGroup.eq_inv_of_comm`](@lean), [`SymplecticReflectionGroup.isComplex_cohenGroup_cyclicQ`](@lean)

**Theorem 2.6, Table I.** The rows for $K=T$: four groups up to conjugacy, one of them complex.\
Status: Formalized with correction (see the [correction](#correction-theorem-2.6-table-i))\
Manual: [Imprimitive symplectic reflection groups › The imprimitive groups of rank two](../CohenImprimitive.md#The-imprimitive-groups-of-rank-two)\
Lean: [`SymplecticReflectionGroup.classification_cohenT`](@lean)

**Theorem 2.6, Table I.** The rows for $K=O$: six groups, one complex and one conjugate to $G(T,C_2,c_{o_0})$.\
Status: Formalized with correction (see the [corrections](#correction-theorem-2.6-table-i-2))\
Manual: [Imprimitive symplectic reflection groups › The imprimitive groups of rank two](../CohenImprimitive.md#The-imprimitive-groups-of-rank-two)\
Lean: [`SymplecticReflectionGroup.classification_cohenO`](@lean)

**Theorem 2.6, Table I.** The rows for $K=I$: four proper groups and one complex group.\
Status: Formalized with correction (see the [correction](#correction-theorem-2.6-table-i-4))\
Manual: [Imprimitive symplectic reflection groups › The imprimitive groups of rank two](../CohenImprimitive.md#The-imprimitive-groups-of-rank-two)\
Lean: [`SymplecticReflectionGroup.classification_cohenI`](@lean)

**Theorem 2.6, Table I.** The rows for $K=D_m$: one group is complex, and the groups $G_m(a,b,ab)$ with $ab$ odd and $1<ab<m$ are missing.\
Status: Formalized with correction (see the [corrections](#correction-theorem-2.6-table-i-7))\
Manual: [Imprimitive symplectic reflection groups › Groups of rank two with dicyclic K](../CohenImprimitive.md#Groups-of-rank-two-with-dicyclic-K)\
Lean: [`SymplecticReflectionGroup.classification_cohenD`](@lean)

**Theorem 2.6, Table I.** Imprimitive irreducible groups of rank two are complex or conjugate to exactly one group of the corrected list.\
Status: Formalized with correction (see the [corrections](#correction-theorem-2.6-table-i))\
Manual: [Imprimitive symplectic reflection groups › The imprimitive groups of rank two](../CohenImprimitive.md#The-imprimitive-groups-of-rank-two)\
Lean: [`SymplecticReflectionGroup.cohen_rankTwo`](@lean)

**Notation 2.8.** The groups $G_n(K,H)$ are irreducible imprimitive symplectic reflection groups of order $|H|\,|K|^{n-1}n!$.\
Status: Formalized\
Manual: [Imprimitive symplectic reflection groups › The monomial groups](../CohenImprimitive.md#The-monomial-groups)\
Lean: [`SymplecticReflectionGroup.monomialGroup`](@lean), [`SymplecticReflectionGroup.isSymplecticReflectionGroup_monomialGroup`](@lean), [`SymplecticReflectionGroup.card_monomialGroup`](@lean)

**Theorem 2.9.** The imprimitive groups of rank at least three are the groups $G_n(K,H)$, with $K$ and $H$ unique up to conjugacy.\
Status: Formalized\
Manual: [Imprimitive symplectic reflection groups › Imprimitive groups of rank at least three](../CohenImprimitive.md#Imprimitive-groups-of-rank-at-least-three)\
Lean: [`SymplecticReflectionGroup.eq_monomialGroup`](@lean), [`SymplecticReflectionGroup.conj_of_monomialGroup_conj`](@lean)

**Notation 3.1.** For $H\le\operatorname{GL}_2(\mathbb C)$ containing $\det(h)I_2$ for all $h\in H$, the group $E(H)$ generated by the block matrices $\operatorname{diag}(h,(h^t)^{-1})$ and the element $s$.\
Status: Formalized\
Manual: [The Cohen classification › The groups of the list](../CohenClassification.md#The-groups-of-the-list)\
Lean: [`SymplecticReflectionGroup.cohenE`](@lean), [`SymplecticReflectionGroup.IsCohenSwap`](@lean)

**Lemma 3.2.** The groups $E(H)$ are primitive symplectic reflection groups.\
Status: Formalized with correction (see the [correction](#correction-lemma-3.2))\
Manual: [Primitive symplectic reflection groups › The groups E(H)](../CohenPrimitive.md#The-groups-E(H))\
Lean: [`SymplecticReflectionGroup.cohenE`](@lean), [`SymplecticReflectionGroup.IsCohenSwap.cohenE_cohenH`](@lean), [`SymplecticReflectionGroup.exists_det_sq_ne_one`](@lean)

**Lemma 3.3.** The groups $E(H)$ and the list of the groups $H$, in coordinate-free form.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › Primitive groups that are imprimitive over the complex numbers](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.cohenH`](@lean), [`SymplecticReflectionGroup.exists_eq_cohenH`](@lean), [`SymplecticReflectionGroup.exists_eq_cohenE`](@lean)

**Lemma 3.4 (i).** The members of a system of imprimitivity of the complexification of a proper primitive group have dimension at most $2$.\
Status: Partially formalized (only $\dim V_h\le2$)\
Manual: [Primitive symplectic reflection groups › Systems of imprimitivity over the complex numbers](../CohenPrimitive.md#Systems-of-imprimitivity-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.finrank_le_two`](@lean)

**Lemma 3.4 (iii).** A reflection that moves a member interchanges two members and fixes the others.\
Status: Partially formalized (for members of dimension $2$)\
Manual: [Primitive symplectic reflection groups › Systems of imprimitivity over the complex numbers](../CohenPrimitive.md#Systems-of-imprimitivity-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.apply_eq_of_map_ne`](@lean)

**Lemma 3.5 (iii).** For a system of imprimitivity of four lines, $G$ contains reflections of order $2$.\
Status: Partially formalized (that no element of $G$ permutes three of four lines cyclically, for a system of four lines with the least number of members)\
Manual: [Primitive symplectic reflection groups › Primitive groups that are imprimitive over the complex numbers](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.false_of_cycle_of_ncard_eq_four`](@lean)

**Theorem 3.6.** A primitive proper group with imprimitive complexification has rank $2$ and is a group $E(H)$ of Lemma 3.3.\
Status: Formalized more generally (an iff, without three groups H for which E(H) is imprimitive)\
Manual: [Primitive symplectic reflection groups › Primitive groups that are imprimitive over the complex numbers](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.classification_complexImprimitive`](@lean)

**Proposition 4.1.** A group whose complexification is primitive has $n\le5$, and reflections of order at least $3$ occur only for $n\le3$.\
Status: Partially formalized (not the descriptions (O)–(U) of the groups)\
Manual: [Primitive symplectic reflection groups › Orders of symplectic reflections](../CohenPrimitive.md#Orders-of-symplectic-reflections)\
Lean: [`SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two`](@lean), [`SymplecticReflectionGroup.finrank_le_ten`](@lean), [`SymplecticReflectionGroup.OrderThree.IsQFrame.axes_and_orders`](@lean)

**Theorem 4.2.** For each root system $\Sigma$ of Table II, $W(\Sigma)$ is a primitive quaternionic reflection group with the properties of Table III, and every quaternionic reflection group with primitive complexification is conjugate to one of them.\
Status: Formalized with correction (the rows $O_1$, $O_3$ and $T$ of Table II; the properties of Table III only in part; see the [corrections](#correction-table-ii-o))\
Manual: [Primitive symplectic reflection groups › The thirteen groups primitive over the complex numbers](../CohenPrimitive.md#The-thirteen-groups-primitive-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.classification_primitive`](@lean), [`SymplecticReflectionGroup.classification_high`](@lean), [`SymplecticReflectionGroup.CohenPrimType.eq_of_conj`](@lean)

**Table II (O₁).** The root lines of $O_1$: $10$ lines, with $H_a$, $K_a$ conjugate to $C_3$, $D_3$ for every root.\
Status: Formalized with correction (see the [correction](#correction-table-ii-o))\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.Witting.ccrd_image_o1`](@lean)

**Table II (O₂).** The root lines of $O_2$: $20$ lines, with $H_a$, $K_a$ conjugate to $C_3$, $D_3$ for every root.\
Status: Partially formalized (the root lines are those of a model)\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.Witting.ccrd_image_o2`](@lean), [`SymplecticReflectionGroup.OrderThree.roots_eq_o1_or_o2`](@lean)

**Table II (O₃).** The root system $O_3$: $30$ lines, with $H_a=C_2$ and $K_a$ conjugate to $T$ for every root.\
Status: Formalized with correction (see the [correction](#correction-table-ii-o-2))\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.OrderThree.reflClosure_cohenO3`](@lean)

**Table II (P₁).** The root system $P_1$: its reflections generate $P(\pi D_5\pi^{-1})$, $10$ lines, with $H_a$, $K_a$ conjugate to $\langle j\rangle$, $D_2$ for every root.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.OrderThree.reflClosure_cohenP1`](@lean)

**Table II (P₂).** The root system $P_2$: its reflections generate $P(A_5)$, $10$ lines, with $H_a$, $K_a$ conjugate to $D_2$, $T$ for every root.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.OrderThree.reflClosure_cohenP2`](@lean)

**Table II (P₃).** The root system $P_3$: its reflections generate $P(S_5)$, $40$ lines, with $H_a=C_2$ and $K_a$ conjugate to $O$ for every root.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.OrderThree.reflClosure_cohenP3`](@lean)

**Table II (Q).** The root lines of $Q$: they generate the group of the coordinate system $Q$, $63$ lines, $H=C_2$, $K=D_3$.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflClosure_cohenQ`](@lean)

**Table II (R).** The root lines of $R$: they generate the group of the coordinate system $R$, $315$ lines, $H=C_2$, $K=I$.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflClosure_cohenR`](@lean)

**Table II (S₁).** The root lines of $S_1$: they generate the group of the coordinate system $S_1$, $36$ lines, $H=C_2$, $K=T$.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflClosure_cohenS1`](@lean)

**Table II (S₂).** The root lines of $S_2$: the lines of the coordinate system $S_2$, $72$ lines, $H=C_2$, $K=T$.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflClosure_cohenS2`](@lean)

**Table II (S₃).** The root lines of $S_3$: the lines of the coordinate system $S_3$, $180$ lines, $H=C_2$, $K=T$.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflClosure_cohenS3`](@lean)

**Table II (T).** The root lines of $T$ ($n=4$): they generate the group of the coordinate system $T$, $180$ lines, $H=C_2$, $K=I$.\
Status: Formalized with correction (see the [correction](#correction-table-ii-t))\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflClosure_cohenT`](@lean)

**Table II (U).** The root lines of $U$: they generate the group of the coordinate system $U$, $165$ lines, $H=C_2$, $K=T$.\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The root data of Table II](../CohenPrimitive.md#The-root-data-of-Table-II)\
Lean: [`SymplecticReflectionGroup.reflClosure_cohenU`](@lean)

**Table III.** The orders and the structure of the thirteen groups; $W(O_1)$ is a double cover of the alternating group of degree five.\
Status: Partially formalized (the orders of the six groups of rank two, and that $W(O_1)$ is isomorphic to the binary icosahedral group)\
Manual: [Symplectic reflection representations › Groups with central abelian normal subgroups](../SymplecticReflectionRepresentations.md#Groups-with-central-abelian-normal-subgroups)\
Lean: [`SymplecticReflectionGroup.IsCohenPrimitiveOf.card_four`](@lean), [`SymplecticReflectionGroup.IsQRTypeOf.nonempty_mulEquiv_ico`](@lean)

```correction
item: Example 1.1, Theorems 2.6, 2.9, 3.6 and 4.2
status: formalized

Together these results list the finite quaternionic reflection groups up to conjugacy: those of
rank one (Example 1.1), the imprimitive ones (Theorem 2.6 with Table I in rank two, Theorem 2.9
in higher rank), the primitive ones that are imprimitive over $\mathbb C$ (the groups $E(H)$ of
Lemma 3.3 and Theorem 3.6) and those that are primitive over $\mathbb C$ (Theorem 4.2 with
Table II). The list has errors: in Table I some groups are complex, two are conjugate and some
groups are missing; three groups $E(H)$ are imprimitive, contrary to Lemma 3.2; and Table II has
misprints in the rows $O_1$, $O_3$ and $T$. Each error is treated at its item. Non-conjugacy is
claimed for Table I, where it fails, and in rank at least three as the uniqueness of $K$ in
Theorem 2.9; for the other groups the paper does not address it. The corrected list, with
existence and non-conjugacy of all its groups, is the classification theorem on
[The Cohen classification](../CohenClassification.md).

Lean: [`SymplecticReflectionGroup.cohen_compact`](@lean), [`SymplecticReflectionGroup.cohen_classification`](@lean).
```

```correction
item: Lemma 2.3
status: formalized
attribution: Found by Waldron [waldron2025elementary; Example 4.4](@cite); later also noted by Taylor [taylor2025systems; Remark 7.2](@cite).

Lemma 2.3 states, without proof, that $G(K,H,\alpha)$ and $G(K',H',\beta)$ are not conjugate if
$K$ and $K'$ are not conjugate. This is false: $G(O,1,\varepsilon)$ is conjugate to
$G(T,C_2,c_{o_0})$, where $\varepsilon$ is the identity on $T$ and $x\mapsto-x$ on $O\setminus T$,
and $c_{o_0}$ is the conjugation by $o_0=(i+j)/\sqrt2$. The correct statement is that conjugate
groups have conjugate $K$ unless $H\subseteq\{\pm1\}$: a conjugating map that does not preserve
the pair of lines $\mathbb He_1,\mathbb He_2$ forces $h^2=1$ for all $h\in H$.

Lean: [`SymplecticReflectionGroup.conj_cohenGroup_cases`](@lean), [`SymplecticReflectionGroup.conj_pairGroup_cases`](@lean), [`SymplecticReflectionGroup.conj_sgnPairs_signedGraph`](@lean).
```

```correction
item: Theorem 2.6, Table I
status: formalized
attribution: Found by Taylor [taylor2025systems; Theorem 7.3](@cite).

Table I lists a group with $K=T$, $H=1$ and $\alpha$ the conjugation by $i-j$, of order $48$,
among the proper quaternionic reflection groups. Every group $G(T,1,\alpha)$ with $L_\alpha$
generating $T$ is complex: the complex subspace $\{ae_1+(iao^{-1})e_2 : a\in\mathbb H\}$ is
invariant, where $\alpha$ is the conjugation by $o$. Taylor identifies the group with the complex
reflection group $G_{12}$.

Lean: [`SymplecticReflectionGroup.isComplex_of_cohenT_one`](@lean).
```

```correction
item: Theorem 2.6, Table I
status: formalized
attribution: Found by Taylor [taylor2025systems; Theorem 7.3](@cite).

Table I lists a group with $K=O$, $H=1$ and $\alpha=c_b$, $b=-k$, of order $96$, among the proper
quaternionic reflection groups. Since $b^2=-1$, the complex subspace
$\{ae_1+(iab^{-1})e_2 : a\in\mathbb H\}$ is invariant, so the group is complex. It is conjugate to
$G(O,1,c_{o_0})$ with $o_0=(i+j)/\sqrt2$, which Taylor identifies with the complex reflection group
$G_{13}$.

Lean: [`SymplecticReflectionGroup.classification_cohenO`](@lean).
```

```correction
item: Theorem 2.6, Table I
status: formalized
attribution: Found by Yamagishi: the two groups are the types $(Q)$ and $(J)$ of [yamagishi2018smoothness; pp. 628, 631](@cite). Also noted by Waldron, as an isomorphism [waldron2025elementary; Example 4.4](@cite), and by Taylor [taylor2025systems; Theorem 7.1](@cite).

Table I lists $G(O,1,\varepsilon)$ and $G(T,C_2,c_{o_0})$, both of order $96$, as nonconjugate
groups; here $\varepsilon$ (Cohen's $\sigma$) is the identity on $T$ and $x\mapsto-x$ on
$O\setminus T$, and $c_{o_0}$ is the conjugation by $o_0=(i+j)/\sqrt2$. They are conjugate: in the
basis $f_1=(e_1+e_2)/\sqrt2$, $f_2=o_0(e_1-e_2)/\sqrt2$, every element of $G(O,1,\varepsilon)$ has
the form of an element of $G(T,C_2,c_{o_0})$, and the orders agree.

Lean: [`SymplecticReflectionGroup.conj_sgnPairs_signedGraph`](@lean).
```

```correction
item: Theorem 2.6, Table I
status: formalized
attribution: Found by Taylor [taylor2025systems; Theorem 7.3](@cite).

Table I lists a group with $K=I$, $H=1$ and $\alpha=c_j$, of order $240$, among the proper
quaternionic reflection groups. Since $j^2=-1$, the complex subspace
$\{ae_1+(iaj^{-1})e_2 : a\in\mathbb H\}$ is invariant, so the group is complex. Taylor identifies it
with the complex reflection group $G_{22}$.

Lean: [`SymplecticReflectionGroup.complex_or_conj_galPairs`](@lean).
```

```correction
item: Theorem 2.6, Table I
status: formalized
attribution: Found by Waldron [waldron2025elementary; Example 4.5](@cite).

Table I gives the order $14400$ for $G(I,I,1)$. The order of $G(K,H,\alpha)$ is $2|K||H|$, so
$|G(I,I,1)|=2\cdot120\cdot120=28800$.

Lean: [`SymplecticReflectionGroup.card_cohenGroup`](@lean).
```

```correction
item: Theorem 2.6, Table I
status: not formalized
attribution: Found by Waldron [waldron2025elementary; Example 4.3](@cite).

Table I gives $|L_1|=14$ for $G(O,C_2,1)$. Here $L_1=\{x\in O : x^2\in C_2\}$ consists of $\pm1$
and the $18$ elements of order $4$ of $O$; they map onto the identity, the six transpositions and
the three double transpositions of $O/C_2\cong\mathrm{Sym}(4)$, each with two preimages. So
$|L_1|=20$.
```

```correction
item: Theorem 2.6, Table I
status: formalized
attribution: Found by Yamagishi for the type $(G)_{l,1}$ of [yamagishi2018smoothness; pp. 628, 631](@cite); see also [taylor2025systems; Theorem 7.5](@cite).

Table I lists the group $G(D_m,1,\beta_r)$ with $r=1$, where $\beta_1$ fixes $\omega$ and maps $k$
to $-k$, among the proper quaternionic reflection groups; $r=1$ satisfies the conditions of the
row. Its pairs are $(x,ixi^{-1})$, $x\in D_m$, and since $i^2=-1$ the complex subspace
$\{ae_1+(iai^{-1})e_2 : a\in\mathbb H\}$ is invariant, so the group is complex.

Lean: [`SymplecticReflectionGroup.graphPairsD`](@lean), [`SymplecticReflectionGroup.isComplex_graphPairsD`](@lean).
```

```correction
item: Theorem 2.6, Table I
status: formalized
attribution: Found by Waldron [waldron2025elementary; Equation (5.43), Example 5.3](@cite) and Taylor [taylor2025systems; Table 5](@cite).

Table I misses the groups $G_m(a,b,ab)$ with $ab$ odd and $1<ab<m$. Here $G_m(a,b,r)$ is Waldron's
group, indexed as on [The Cohen classification](../CohenClassification.md) by the exponent $r$ of
$H=\langle\omega^r\rangle$, $\omega=e^{\pi i/m}$. The first is $G_6(1,3,3)$, of order $192$
with $H=C_4$. These groups are proper symplectic reflection groups with $K=D_m$ and $H$ cyclic of
order $2m/ab$, and $4\le 2m/ab<2m$. A group $G(K',H',\beta)$ conjugate to one of them has $K'$
conjugate to $D_m$, since $|H|>2$ (see the correction to Lemma 2.3), and then $H'$ conjugate to
$H$. The rows of Table I with $K=D_m$ and $H$ cyclic have $|H|=2m$, $|H|$ dividing $m$, $|H|=2$ or
$H=1$, and $2m/ab$ does not divide $m$ since $ab$ is odd.

Lean: [`SymplecticReflectionGroup.classification_cohenD`](@lean), [`SymplecticReflectionGroup.isCohenRankTwo_proper`](@lean).
```

```correction
item: Theorem 2.6, Table I
status: formalized
attribution: Found in the formalization.

A misprint in the proof: in the case $(O,C_2)$, the automorphisms of $\mathrm{Sym}(4)$ lead to
groups conjugate to $G(O,C_2,1)$, not $G(O,1,1)$.

Lean: [`SymplecticReflectionGroup.conj_signedGraphK_of_cohenO`](@lean).
```

```correction
item: Notation 2.8
status: formalized
attribution: Found in the formalization.

A misprint: 2.8 states $G_n(C_{mr},C_m)=G(m,r,n)$. The group $G_n(C_{mr},C_m)$ is the
Shephard–Todd group $G(mr,r,n)$; both have order $(mr)^n\,n!/r$, while $G(m,r,n)$ has order $m^n\,n!/r$.

Lean: [`SymplecticReflectionGroup.isCohenOf_monomialGroup_cyclic`](@lean).
```

```correction
item: Theorem 2.9
status: formalized
attribution: Found in the formalization.

Cohen proves the uniqueness of $K$ by observing that $C_2\le H$, so that the system of
imprimitivity of $G_n(K,H)$ is the only orbit of root lines of cardinality $n$. The assumption
$C_2\le H$ fails if $|H|$ is odd, for instance for $H=1$, or for $K=D_m$ with $m$ odd and
$H=[K,K]=C_m$. The statement is correct: if $H$ has an element $h$ with $h^2\ne1$, the square of
the reflection $\operatorname{diag}(h,1,\dots,1)$ maps every line of a system of imprimitivity
onto itself, which forces the lines to be the coordinate lines; if $H\subseteq\{\pm1\}$, then $K$
is cyclic or $D_2$, and the groups are told apart by being complex or not and by their orders. For
$H=1$ the system of imprimitivity is not unique in general: $G_4(C_2,1)$ also permutes the lines
spanned by $e_1\pm e_2\pm e_3\pm e_4$ with an even number of minus signs.

Lean: [`SymplecticReflectionGroup.conj_of_monomialGroup_conj`](@lean).
```

```correction
item: Theorem 2.9
status: formalized
attribution: Found in the formalization.

In the existence part of the proof, Cohen takes the subgroup $G_1$ generated by the reflections
that fix $V_3+\dots+V_n$ pointwise and asserts that it is an irreducible imprimitive reflection
group $G(K,H,\alpha)$ of rank $2$. It can be reducible: for $G=G_n(C_2,C_1)$, the group $W(D_n)$
regarded over $\mathbb H$, the group $G_1$ consists of $\pm1$ and $\pm s$ on $V_1+V_2$, where $s$
exchanges $e_1$ and $e_2$, and it maps the quaternionic lines $\mathbb H(e_1+e_2)$ and
$\mathbb H(e_1-e_2)$ to themselves. The statement of the theorem is correct; the formalization
proves it without this step.

Lean: [`SymplecticReflectionGroup.eq_monomialGroup`](@lean).
```

```correction
item: Theorem 2.9
status: formalized
attribution: Found in the formalization.

A misprint in the proof: the computation shows $D(K)\le H$, that is, $K/H$ is abelian, not that
$D(K)$ is abelian.
```

```correction
item: Lemma 3.2
status: formalized
attribution: Found by Taylor [taylor2025systems; Theorem 7.9](@cite), see also Remark 5.4 there and [waldron2026imprimitive; Lemma 2.4](@cite).

Lemma 3.2 asserts that $E(\mu_dH_0)$ is primitive for every primitive complex reflection group
$H_0$ of rank $2$. This fails for $H=G_{12}$, $G_{13}$ and $G_{22}$: here $\det(h)^2=1$ for all
$h\in H$, so $s$ commutes up to sign with every element of $E(H)$, and its two eigenspaces are
$J$-stable planes forming a system of imprimitivity. The proof assumes that the projections of the
members of such a system onto $W$ are lines; they can be all of $W$. For the groups $H$ of
Lemma 3.3, $E(H)$ is primitive if and only if $\det(h)^2\ne1$ for some $h\in H$, which excludes
exactly these three groups.

Lean: [`SymplecticReflectionGroup.IsCohenSwap.cohenE_cohenH`](@lean), [`SymplecticReflectionGroup.exists_det_sq_ne_one`](@lean), [`SymplecticReflectionGroup.IsCohenExcluded`](@lean).
```

```correction
item: Theorem 3.6
status: formalized
attribution: Found in the formalization.

In the proof, for a system of lines, after excluding reflections of other types, Cohen takes a
reflection $r$ acting as $(12)(34)$ on the lines and asserts the existence of a reflection $q$
acting as $(13)(hl)$. This is not justified: primitivity of the permutation group gives a
conjugate of $r$ moving $1$, but not necessarily one interchanging $1$ with $3$, and Cohen does
not reduce a conjugate acting as, for instance, $(15)(36)$ to the cases treated there. The
statement holds: being interchanged by a reflection is an equivalence relation on the lines whose
classes are blocks, and for a minimal system this replaces the case analysis.

Lean: [`SymplecticReflectionGroup.not_isSwapped`](@lean), [`SymplecticReflectionGroup.classification_complexImprimitive`](@lean).
```

```correction
item: Table II (O₁)
status: formalized
attribution: Found in the formalization.

Table II gives the root lines $(0,\gamma-1)$, $(j\sqrt2,\gamma^l)$, $(\delta j\sqrt2,\gamma^l)$ and
$(\delta j/\sqrt2,\gamma^l)(1-k)$, $l=0,1,2$, for $O_1$, with $\gamma=(-1+i\sqrt3)/2$ and
$\delta=(-1+j\sqrt3)/2$. The lines $v=(j\sqrt2,1)$ and $w=(\delta j/\sqrt2,1)(1-k)$ satisfy
$(v\mid v)=(w\mid w)=3$ and $|(v\mid w)|^2=2$, so their squared quaternionic angle is $\frac29$.
Roots of symplectic reflections of order $3$ in a finite group which is primitive over
$\mathbb C$ never have this angle. The last family must be $(-\delta^2j/\sqrt2,\gamma^l)(1-k)$,
the family $l=2$ of the root lines of $O_2$ in the same table; with it the ten lines are those of
the system $\mathcal O_1$ of [The Cohen classification](../CohenClassification.md).

Lean: [`SymplecticReflectionGroup.Witting.cohenPrinted`](@lean), [`SymplecticReflectionGroup.Witting.cang_printed`](@lean), [`SymplecticReflectionGroup.OrderThree.qangle_mem`](@lean), [`SymplecticReflectionGroup.Witting.cohenO1`](@lean), [`SymplecticReflectionGroup.Witting.ccrd_image_o1`](@lean).
```

```correction
item: Table II (O₃)
status: formalized
attribution: Found in the formalization.

Table II gives $30$ root lines for $O_3$, as six families of vectors in $\mathbb H^2$ with
$l,m=0,1,2$, the lines being the right multiples of these vectors. Let $\gamma=(-1+i\sqrt3)/2$
and $\delta=(-1+j\sqrt3)/2$. The second family, $(\delta^l(1+\sqrt3),\gamma j\sqrt2)(1+i)/\sqrt2$,
contains no $m$ and gives at most three lines. The last four families are right multiples of the
vectors $(\delta^l(1\pm k)/\sqrt2,\pm\gamma^m)$, and since $\delta(1+k)=(1+k)\gamma$ and
$\delta(1-k)=(1-k)\gamma^2$ these are right multiples of $((1\pm k)/\sqrt2,\pm\gamma^{m'})$; so
each of them gives at most three lines. The printed list therefore has at most $9+3+4\cdot3=24$
lines. With $\gamma^m$ in place of $\gamma$ in the second family the reflections of the list
generate the group $O_3$, and the corrected list has $30$ lines.

Lean: [`SymplecticReflectionGroup.cohenO3`](@lean), [`SymplecticReflectionGroup.ncard_qline_cohenO3`](@lean), [`SymplecticReflectionGroup.OrderThree.reflClosure_cohenO3`](@lean).
```

```correction
item: Table II (T)
status: formalized
attribution: Found in the formalization.

Table II gives $n=5$ for the root system $T$. Its root lines are vectors in $\mathbb H^4$, such as
$(\cos(\pi/5),\cos(3\pi/5),-\frac12,0)$ and $(1,0,0,0)$, which span $\mathbb H^4$; so $n=4$, as in
Table III.

Lean: [`SymplecticReflectionGroup.cohenTLines`](@lean), [`SymplecticReflectionGroup.reflClosure_cohenT`](@lean).
```

```comment

Cohen works with right $\mathbb H$-modules. The formalization uses left modules: a complex inner
product space $V$ with a quaternionic structure $J$, on which $j$ acts as $J$ (see
[The Cohen classification](../CohenClassification.md)). Quaternion conjugation interchanges the two
conventions. Accordingly, $K_a$ (1.7) consists of the units $\lambda$ with $\lambda a\in Ga$, and
Corollary 1.8 (iii) reads $H_{\lambda a}=\lambda H_a\lambda^{-1}$ and
$K_{\lambda a}=\lambda K_a\lambda^{-1}$.
```

```comment
item: Definition 1.5

A reflection in the sense of Cohen is a linear map that fixes a hyperplane of the quaternionic
space, with no condition on its order. A symplectic reflection
[etingof2002symplectic; Definition 1.2](@cite) has finite order in addition. Every element of a
finite group has finite order, so the reflection groups are the same. The formalized reflection
groups consist of unitary maps; every finite group preserves a unitary inner product
[cohen1980finite; Section 1](@cite).
```

```comment
item: Lemma 3.3

Cohen lists the groups $H$ by name, as $\mu_{2d}T$, $\mu_{2d}O$, $\mu_{2d}I$ and
$(\mu_{4d}\mid\mu_{2d};O\mid T)$. The formalization describes them without coordinates by a
determinant condition, $H=\{x\in M:\det(x)^d=\chi(x)\}$; see the definition of $E(H)$ on
[The Cohen classification](../CohenClassification.md).
```

```comment
item: Proposition 4.1

The formalization proves that $n\le5$ and that a reflection of order at least $3$ occurs only for
$n=2$; the proposition states the weaker bound $n\le3$ for the second claim. The cases (O)–(U)
are not formalized; the root systems of Table II take their place (see Theorem 4.2).
```

```comment
item: Theorem 4.2

The formalization proves that a symplectic reflection group which is primitive over $\mathbb C$
is conjugate to one of thirteen groups, that these are symplectic reflection groups, primitive over
$\mathbb C$, and that they are pairwise non-conjugate. The groups are given by models of the
formalization; the reflections in the root lines of Table II, with the corrections to the rows
$O_1$, $O_3$ and $T$, generate these models in explicit frames. Of the data of Table III, the
orders of the groups of rank two and the structure of $W(O_1)$ are formalized. The proof does not
use the classifications of primitive complex linear groups by Huffman, Wales and Blichfeldt on which
Cohen relies; it follows the proof of the Shephard–Todd classification in
[lehrer2009unitary](@cite), see
[Primitive symplectic reflection groups](../CohenPrimitive.md#The-thirteen-groups-primitive-over-the-complex-numbers).
```
