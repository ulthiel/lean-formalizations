# Unitary reflection groups

The formalization of the [Shephard–Todd classification](../ShephardTodd.md) follows the proof of
[lehrer2009unitary](@citet). The [invariant theory of finite reflection groups](../InvariantTheory.md),
such as the degree formulas and Steinberg's theorem, follows the book as well, and the orders of
the primitive groups are on the page [Reflection representations](../ReflectionRepresentations.md#Orders-of-the-primitive-groups).

## Results

**Definition 1.7.** Reflections.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Setting](../ShephardTodd.md#Setting)\
Lean: [`Module.End.IsReflection`](@lean)

**Definition 1.10.** Unitary reflection groups.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Setting](../ShephardTodd.md#Setting)\
Lean: [`ComplexReflectionGroup.IsUnitaryReflectionGroup`](@lean)

**Corollary 1.16.** The formula for a unitary reflection in terms of a root.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Setting](../ShephardTodd.md#Setting)\
Lean: [`ComplexReflectionGroup.exists_root`](@lean)

**Equation (1.18).** The reflection $r_{a,\alpha}(v)=v-(1-\alpha)\frac{(v,a)}{(a,a)}a$ for $a\neq0$ and a root of unity $\alpha\neq1$.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Matrix models](../ShephardTodd.md#Matrix-models)\
Lean: [`ComplexReflectionGroup.reflMat`](@lean)

**Section 1.4.** A $G$-module $V$ is irreducible if $0$ and $V$ are its only submodules.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Setting](../ShephardTodd.md#Setting)\
Lean: [`Module.End.IsIrreducible`](@lean)

**Theorem 1.25.** Schur's lemma.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Imprimitive groups](../ShephardTodd.md#Imprimitive-groups)\
Lean: [`Module.End.IsIrreducible`](@lean), [`Module.End.exists_eq_smul_of_isIrreducible`](@lean)

**Theorem 1.27.** The decomposition of a unitary reflection group into irreducible reflection groups.\
Status: Partially formalized (without the uniqueness of the summands)\
Manual: [The Shephard–Todd classification › Decomposition into irreducible groups](../ShephardTodd.md#Decomposition-into-irreducible-groups)\
Lean: [`ComplexReflectionGroup.decomposition`](@lean)

**Definition 2.1.** Systems of imprimitivity, imprimitive and primitive actions.\
Status: Formalized\
Manual: [Finite primitive unitary groups › Setting](../PrimitiveUnitaryGroups.md#Setting)\
Lean: [`Module.End.IsPrimitive`](@lean)

**Theorem 2.3.** An abelian normal subgroup of a finite primitive subgroup of $\operatorname{GL}(V)$ is cyclic and central.\
Status: Partially formalized (only the centrality, for primitive unitary groups)\
Manual: [Reflection representations › Abelian normal subgroups](../ReflectionRepresentations.md#Abelian-normal-subgroups)\
Lean: [`UnitaryGroup.le_center_of_isPrimitive`](@lean)

**Section 2.2.** $|G(m,p,n)|=m^nn!/p$.\
Status: Formalized\
Manual: [Reflection representations › Groups G(m,p,n) with different parameters](../ReflectionRepresentations.md#Groups-G(m,p,n)-with-different-parameters)\
Lean: [`ComplexReflectionGroup.card_monomialGroup`](@lean)

**Definition 2.6.** The groups $G(m,p,n)$.\
Status: Formalized\
Manual: [The Shephard–Todd classification › The groups G(m,p,n)](../ShephardTodd.md#The-groups-G(m,p,n))\
Lean: [`ComplexReflectionGroup.monomialGroup`](@lean)

**Lemma 2.7.** A reflection either maps every line of a system of imprimitivity onto itself, or it interchanges two lines and fixes all other lines pointwise.\
Status: Partially formalized (for the lines of a system of imprimitivity of G)\
Manual: [The Shephard–Todd classification › Imprimitive groups](../ShephardTodd.md#Imprimitive-groups)\
Lean: [`ComplexReflectionGroup.apply_basis_of_map_ne`](@lean)

**Lemma 2.8.** The reflections of $G(m,p,n)$.\
Status: Formalized\
Manual: [The Shephard–Todd classification › The groups G(m,p,n)](../ShephardTodd.md#The-groups-G(m,p,n))\
Lean: [`ComplexReflectionGroup.isReflection_iff_of_mem_monomialGroup`](@lean)

**Proposition 2.10.** $G(m,p,n)$ is an irreducible imprimitive unitary reflection group.\
Status: Formalized with correction (see the [correction](#correction-proposition-2.10))\
Manual: [The Shephard–Todd classification › The groups G(m,p,n)](../ShephardTodd.md#The-groups-G(m,p,n))\
Lean: [`ComplexReflectionGroup.monomialGroup_spec`](@lean)

**Example 2.11 (ii).** For $n\ge5$, $\operatorname{Sym}(n)$ acts primitively on the hyperplane $\sum_ix_i=0$.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Existence](../ShephardToddHigherRank.md#Existence)\
Lean: [`ComplexReflectionGroup.isPrimitive_aLines`](@lean)

**Example 2.11 (vii).** $G(4,4,2)$ and $G(2,1,2)$ are conjugate in $\operatorname{U}_2(\mathbb C)$.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Conjugacy among the groups G(m,p,n)](../ShephardTodd.md#Conjugacy-among-the-groups-G(m,p,n))\
Lean: [`ComplexReflectionGroup.monomialGroup_two_one_eq`](@lean)

**Lemma 2.12.** The subspaces of a system of imprimitivity of an irreducible reflection group are lines.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Imprimitive groups](../ShephardTodd.md#Imprimitive-groups)\
Lean: [`ComplexReflectionGroup.finrank_eq_one`](@lean)

**Theorem 2.14.** Every irreducible imprimitive unitary reflection group is $G(m,p,n)$ for some orthonormal basis.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Imprimitive groups](../ShephardTodd.md#Imprimitive-groups)\
Lean: [`ComplexReflectionGroup.exists_eq_monomialGroup`](@lean)

**Section 2.7.** $G(m,p,n)$ is generated by the reflections $r_1,\dots,r_{n-1}$, by $s$ if $p\neq1$, and by $t^p$ if $p\neq m$.\
Status: Partially formalized (generators for $n\ge2$, without the minimal number of generators)\
Manual: [The Shephard–Todd classification › Matrix models](../ShephardTodd.md#Matrix-models)\
Lean: [`ComplexReflectionGroup.monomialGroup_eq_closure`](@lean)

**Definition 3.6.** The averaging operator $f\mapsto\frac1{|G|}\sum_{g\in G}g\cdot f$.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › Setting](../InvariantTheory.md#Setting)\
Lean: [`InvariantTheory.reynolds`](@lean)

**Proposition 3.7.** Homogeneous invariants that generate the ideal $F$ generated by the invariants of positive degree generate the algebra of invariants.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › Hilbert's lemma](../InvariantTheory.md#Hilbert's-lemma)\
Lean: [`InvariantTheory.adjoin_eq_invariants`](@lean)

**Theorem 3.12.** $B^G$ is a finitely generated algebra and $B$ is a finitely generated $B^G$-module.\
Status: Partially formalized (only the integrality, for polynomial rings)\
Manual: [Invariants of finite reflection groups › Integrality](../InvariantTheory.md#Integrality)\
Lean: [`InvariantTheory.isIntegral_invariants`](@lean)

**Lemma 3.17.** For a reflection $r$ with reflecting hyperplane $\ker L_H$ and a polynomial $P$, $rP-P$ is divisible by $L_H$.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › Chevalley's lemma](../InvariantTheory.md#Chevalley's-lemma)\
Lean: [`InvariantTheory.linForm_dvd_act_sub`](@lean)

**Lemma 3.18.** Chevalley's lemma: if $\sum_iP_iU_i=0$ with homogeneous $P_i$ and homogeneous invariants $U_i$, where $U_1$ is not in the ideal of the invariants generated by $U_2,\dots,U_r$, then $P_1$ lies in the ideal generated by the invariants of positive degree.\
Status: Formalized more generally (without homogeneity of the $U_i$ and of $P_2,\dots,P_r$)\
Manual: [Invariants of finite reflection groups › Chevalley's lemma](../InvariantTheory.md#Chevalley's-lemma)\
Lean: [`InvariantTheory.mem_hilbertIdeal_of_sum_eq_zero`](@lean)

**Theorem 3.20.** The algebra of invariants of a finite unitary reflection group is generated by algebraically independent homogeneous invariants.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › Chevalley's theorem](../InvariantTheory.md#Chevalley's-theorem)\
Lean: [`InvariantTheory.exists_basicInvariants`](@lean), [`InvariantTheory.exists_basicInvariants_fin`](@lean)

**Corollary 3.24.** The centre of an irreducible unitary reflection group is cyclic of order $\gcd(d_1,\dots,d_n)$.\
Status: Formalized more generally (for the group of scalars in $G$, without irreducibility)\
Manual: [Invariants of finite reflection groups › The degrees](../InvariantTheory.md#The-degrees)\
Lean: [`InvariantTheory.ncard_scalars_eq_gcd`](@lean), [`ComplexReflectionGroup.exists_degrees`](@lean)

**Proposition 3.25.** Any set of homogeneous algebraically independent generators of the invariants has $n$ elements, and their degrees are unique.\
Status: Partially formalized (that $r=n$, without the uniqueness of the degrees)\
Manual: [Invariants of finite reflection groups › Integrality](../InvariantTheory.md#Integrality)\
Lean: [`InvariantTheory.card_eq_of_adjoin_eq_invariants`](@lean)

**Lemma 4.6.** $P_{S(V)}(g,t)=1/\det(1-gt)$.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › Molien's formula](../InvariantTheory.md#Molien's-formula)\
Lean: [`InvariantTheory.charpolyRev_mul_traceSeries`](@lean)

**Theorem 4.13.** Molien's formula for the Poincaré series of the invariants.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › Molien's formula](../InvariantTheory.md#Molien's-formula)\
Lean: [`InvariantTheory.molien`](@lean)

**Theorem 4.14.** For the degrees $d_i$ of basic invariants, $|G|=\prod_id_i$ and the number of reflections is $\sum_i(d_i-1)$.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › The degrees](../InvariantTheory.md#The-degrees)\
Lean: [`InvariantTheory.degree_formulas`](@lean), [`ComplexReflectionGroup.exists_degrees`](@lean), [`InvariantTheory.exists_basicInvariants_degrees`](@lean)

**Theorem 5.12.** The finite subgroups of $\mathbb H^\times$ up to conjugacy: cyclic, binary dihedral, binary tetrahedral, binary octahedral and binary icosahedral groups.\
Status: Formalized\
Manual: [The Cohen classification › Groups of rank one](../CohenClassification.md#Groups-of-rank-one)\
Lean: [`SymplecticReflectionGroup.cohen_finite_subgroup`](@lean)

**Theorem 5.14.** The finite subgroups of $\operatorname{SU}_2(\mathbb C)$ up to conjugacy: cyclic, binary dihedral, binary tetrahedral, binary octahedral and binary icosahedral groups.\
Status: Partially formalized (only the primitive subgroups, up to scalars)\
Manual: [Finite primitive unitary groups › Primitive groups of rank two](../PrimitiveUnitaryGroups.md#Primitive-groups-of-rank-two)\
Lean: [`UnitaryGroup.primitive_rankTwo`](@lean)

**Theorem 6.1.** The primitive groups of rank $2$ are normal subgroups of $C_{12}\circ T$, $C_{24}\circ O$ or $C_{60}\circ I$.\
Status: Partially formalized (the type, with $GS$ equal to the model group)\
Manual: [Finite primitive unitary groups › Primitive groups of rank two](../PrimitiveUnitaryGroups.md#Primitive-groups-of-rank-two)\
Lean: [`UnitaryGroup.primitive_rankTwo`](@lean)

**Tables 6.1–6.3.** The $19$ primitive reflection groups of rank $2$.\
Status: Partially formalized (the classification of the 19 groups)\
Manual: [Primitive reflection groups of rank two › Classification of the primitive groups of rank two](../ShephardToddRankTwo.md#Classification-of-the-primitive-groups-of-rank-two)\
Lean: [`ComplexReflectionGroup.stGroup`](@lean), [`ComplexReflectionGroup.eq_stGroup`](@lean), [`ComplexReflectionGroup.stGroup_spec`](@lean), [`ComplexReflectionGroup.stGroup_not_conj`](@lean)

**Definition 7.1.** Line systems.\
Status: Formalized\
Manual: [Line systems › Setting](../ShephardToddLineSystems.md#Setting)\
Lean: [`ComplexReflectionGroup.IsLineSystem`](@lean)

**Chapter 7, after Definition 7.1.** The lines spanned by the roots of the reflections of a unitary reflection group form a line system $\mathcal L(G)$.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Setting](../ShephardToddHigherRank.md#Setting)\
Lean: [`ComplexReflectionGroup.rootLines`](@lean)

**Section 7.3.** The reflection $r_\ell$ of order $2$ with root line $\ell$, and the group $W(\mathcal L)$ generated by the $r_\ell$ for the lines $\ell$ of a line system.\
Status: Formalized\
Manual: [Line systems › Setting](../ShephardToddLineSystems.md#Setting)\
Lean: [`ComplexReflectionGroup.lineReflection`](@lean), [`ComplexReflectionGroup.lineReflectionGroup`](@lean)

**Definition 7.4.** Star-closed line systems.\
Status: Formalized\
Manual: [Line systems › Setting](../ShephardToddLineSystems.md#Setting)\
Lean: [`ComplexReflectionGroup.IsStarClosed`](@lean)

**Lemma 7.5.** Two lines at $60^\circ$ lie in a star.\
Status: Partially formalized (the reflection in the third line maps one line to the other)\
Manual: [Line systems › Indecomposability of 3-systems](../ShephardToddLineSystems.md#Indecomposability-of-3-systems)\
Lean: [`ComplexReflectionGroup.map_lineReflection_third`](@lean)

**Definition 7.6.** $k$-systems.\
Status: Formalized\
Manual: [Line systems › Setting](../ShephardToddLineSystems.md#Setting)\
Lean: [`ComplexReflectionGroup.IsKSystem`](@lean)

**Lemma 7.7.** The order of $r_ar_b$ in terms of $|(a,b)|^2$.\
Status: Partially formalized (parts (i)–(iv))\
Manual: [Line systems › Orders of products of two reflections](../ShephardToddLineSystems.md#Orders-of-products-of-two-reflections)\
Lean: [`ComplexReflectionGroup.orderOf_lineReflection_mul`](@lean)

**Definition 7.8.** Decomposable line systems.\
Status: Formalized\
Manual: [Line systems › Setting](../ShephardToddLineSystems.md#Setting)\
Lean: [`ComplexReflectionGroup.IsDecomposable`](@lean)

**Theorem 7.9.** The group $W(L)$ of a $k$-system $L$ is a finite reflection group, and conversely.\
Status: Partially formalized (for finite indecomposable $L$ spanning $V$, and the converse for groups whose reflections have order $2$)\
Manual: [Line systems › Line systems and reflection groups](../ShephardToddLineSystems.md#Line-systems-and-reflection-groups)\
Lean: [`ComplexReflectionGroup.finite_lineReflectionGroup`](@lean), [`ComplexReflectionGroup.isKSystem_rootLines_iff`](@lean)

**Theorem 7.10.** A $3$-system is indecomposable if and only if $W(L)$ acts transitively on it.\
Status: Formalized\
Manual: [Line systems › Indecomposability of 3-systems](../ShephardToddLineSystems.md#Indecomposability-of-3-systems)\
Lean: [`ComplexReflectionGroup.not_isDecomposable_iff_isTransitive`](@lean)

**Definition 7.11.** Star-closures.\
Status: Formalized\
Manual: [Line systems › Chains of simple extensions](../ShephardToddLineSystems.md#Chains-of-simple-extensions)\
Lean: [`ComplexReflectionGroup.starClosure`](@lean)

**Definition 7.12.** Simple extensions and equivalent line systems.\
Status: Formalized\
Manual: [Line systems › Chains of simple extensions](../ShephardToddLineSystems.md#Chains-of-simple-extensions)\
Lean: [`ComplexReflectionGroup.IsSimpleExtension`](@lean), [`ComplexReflectionGroup.IsEquivalent`](@lean)

**Theorem 7.13.** Chains of simple extensions between indecomposable star-closed line systems. Formalized for finite $M$.\
Status: Partially formalized (for finite M)\
Manual: [Line systems › Chains of simple extensions](../ShephardToddLineSystems.md#Chains-of-simple-extensions)\
Lean: [`ComplexReflectionGroup.reflTransGen_isSimpleExtension`](@lean)

**Section 7.5.** The line systems $D_n^{(m)}$ are the root lines of $G(m,m,n)$.\
Status: Formalized\
Manual: [Line systems › Families of line systems](../ShephardToddLineSystems.md#Families-of-line-systems)\
Lean: [`ComplexReflectionGroup.rootLines_monomialGroup`](@lean)

**Section 7.6.1.** The line systems $E_6$, $E_7$, $E_8$, $K_5$ and $K_6$, defined by lattices, are star-closed; $E_6$, $E_7$ and $E_8$ are $3$-systems.\
Status: Formalized more generally (for the roots of any integral lattice)\
Manual: [Primitive reflection groups of rank at least three › Existence](../ShephardToddHigherRank.md#Existence)\
Lean: [`ComplexReflectionGroup.isStarClosed_latticeLines`](@lean), [`ComplexReflectionGroup.IsFrameModel.isPrimitive`](@lean), [`ComplexReflectionGroup.IsFrameModel.rootLines_eq`](@lean)

**Section 7.6.2.** The line systems $J_3^{(4)}$ and $O_4$, defined by lattices, and $F_4$ and $N_4$, defined as star-closures inside $O_4$, are star-closed; $J_3^{(4)}$ and $O_4$ are $4$-systems.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Existence](../ShephardToddHigherRank.md#Existence)\
Lean: [`ComplexReflectionGroup.j3Lines_spec`](@lean), [`ComplexReflectionGroup.o4Lines_spec`](@lean), [`ComplexReflectionGroup.f4Lines_spec`](@lean), [`ComplexReflectionGroup.n4Lines_spec`](@lean)

**Section 7.6.2, page 109.** The line system $J_3^{(4)}$ and its conjugate are equivalent.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Groups of one type are conjugate](../ShephardToddHigherRank.md#Groups-of-one-type-are-conjugate)\
Lean: [`ComplexReflectionGroup.j3Model_j3Swap`](@lean)

**Section 7.6.3.** The line systems $H_3$, $H_4$ and $J_3^{(5)}$, defined by lattices, are star-closed $5$-systems.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Existence](../ShephardToddHigherRank.md#Existence)\
Lean: [`ComplexReflectionGroup.h3Lines_spec`](@lean), [`ComplexReflectionGroup.h4Lines_spec`](@lean), [`ComplexReflectionGroup.spec_j3Lines`](@lean)

**Lemma 7.16.** Coordinates for a star and a line at $60^\circ$ to its lines.\
Status: Partially formalized (the coordinates of a, b and v)\
Manual: [Line systems › Line systems of small dimension](../ShephardToddLineSystems.md#Line-systems-of-small-dimension)\
Lean: [`ComplexReflectionGroup.exists_orthonormal_of_star`](@lean)

**Theorem 7.18.** The $2$- and $3$-systems of dimension at most $3$.\
Status: Formalized\
Manual: [Line systems › Line systems of small dimension](../ShephardToddLineSystems.md#Line-systems-of-small-dimension)\
Lean: [`ComplexReflectionGroup.eq_singleton_of_finrank_eq_one`](@lean), [`ComplexReflectionGroup.eq_of_finrank_eq_two`](@lean), [`ComplexReflectionGroup.eq_of_finrank_eq_three`](@lean)

**Lemma 7.19.** The inner products of roots in $\Gamma_a$ and the roots in (i)–(iii).\
Status: Partially formalized (the roots produced in (i)–(iii))\
Manual: [Line systems › Line systems of small dimension](../ShephardToddLineSystems.md#Line-systems-of-small-dimension)\
Lean: [`ComplexReflectionGroup.goethalsSeidel_roots`](@lean)

**Lemma 7.20.** The simple extensions of $D_n^{(k)}$ by a root with a vanishing coordinate.\
Status: Formalized\
Manual: [Line systems › The indecomposable 3-systems](../ShephardToddLineSystems.md#The-indecomposable-3-systems)\
Lean: [`ComplexReflectionGroup.dLines_extension_of_inner_eq_zero`](@lean)

**Theorem 7.21.** The indecomposable simple extensions of $D_n^{(2)}$ in $3$-systems, described by lattices.\
Status: Partially formalized (without the minimality statements)\
Manual: [Line systems › The indecomposable 3-systems](../ShephardToddLineSystems.md#The-indecomposable-3-systems)\
Lean: [`ComplexReflectionGroup.dTwo_extension`](@lean)

**Theorem 7.22.** The indecomposable simple extensions of $D_n^{(3)}$ in $3$-systems, described by lattices.\
Status: Partially formalized (without the minimality statement)\
Manual: [Line systems › The indecomposable 3-systems](../ShephardToddLineSystems.md#The-indecomposable-3-systems)\
Lean: [`ComplexReflectionGroup.dThree_extension`](@lean)

**Theorem 7.31.** The indecomposable $3$-systems, described by simplex families, orthonormal families and lattices.\
Status: Partially formalized (for finite L)\
Manual: [Line systems › The indecomposable 3-systems](../ShephardToddLineSystems.md#The-indecomposable-3-systems)\
Lean: [`ComplexReflectionGroup.threeSystem_classification`](@lean)

**Lemma 7.32.** A star-closed 4-system in which $B_2^{(2)}$ is a maximal subsystem of this type is determined.\
Status: Partially formalized (when $\mathcal L$ contains no $B_3^{(2)}$ and no $D_3^{(4)}$)\
Manual: [Line systems › The indecomposable 4-systems](../ShephardToddLineSystems.md#The-indecomposable-4-systems)\
Lean: [`ComplexReflectionGroup.eq_of_max_bTwo_two`](@lean)

**Lemma 7.33.** The coordinates of the lines of $\mathcal L$ relative to a maximal $B_n^{(2)}$.\
Status: Partially formalized (when $B_n^{(2)}$ is maximal in $\mathcal L$ and $\mathcal L$ contains no $D_3^{(4)}$)\
Manual: [Line systems › The indecomposable 4-systems](../ShephardToddLineSystems.md#The-indecomposable-4-systems)\
Lean: [`ComplexReflectionGroup.bTwo_zero_coord`](@lean)

**Lemma 7.34, Corollary 7.37.** A star-closed 4-system with maximal subsystem $B_3^{(2)}$ is determined.\
Status: Partially formalized (when $\mathcal L$ contains no $D_3^{(4)}$ and no $B_4^{(2)}$)\
Manual: [Line systems › The indecomposable 4-systems](../ShephardToddLineSystems.md#The-indecomposable-4-systems)\
Lean: [`ComplexReflectionGroup.eq_of_max_bTwo_three`](@lean)

**Lemma 7.35.** A star-closed 4-system with maximal subsystem $B_4^{(2)}$ is determined.\
Status: Partially formalized (the case $F_4$, when $\mathcal L$ contains no $D_3^{(4)}$ and no $B_5^{(2)}$)\
Manual: [Line systems › The indecomposable 4-systems](../ShephardToddLineSystems.md#The-indecomposable-4-systems)\
Lean: [`ComplexReflectionGroup.eq_of_max_bTwo_four`](@lean)

**Theorem 7.36.** The star-closed 4-systems containing $B_2^{(2)}$, described by the maximal $B_n^{(2)}$ they contain.\
Status: Partially formalized (when $B_n^{(2)}$ is maximal in $\mathcal L$ and $\mathcal L$ contains no $D_3^{(4)}$)\
Manual: [Line systems › The indecomposable 4-systems](../ShephardToddLineSystems.md#The-indecomposable-4-systems)\
Lean: [`ComplexReflectionGroup.eq_bLines_of_max_large`](@lean), [`ComplexReflectionGroup.eq_of_max_bTwo_three`](@lean), [`ComplexReflectionGroup.eq_of_max_bTwo_four`](@lean)

**Theorem 7.39.** A simple extension of $D_n^{(4)}$, $n\ge3$, to an indecomposable 4-system is equivalent to $D_n^{(4)}\subset B_n^{(4)}$, $D_n^{(4)}\subset D_{n+1}^{(4)}$, $D_3^{(4)}\subset N_4$ or $D_4^{(4)}\subset N_4$, and exactly four extensions of $D_4^{(4)}$ in $\mathbb C^4$ are equivalent to $N_4$.\
Status: Partially formalized ($N_4$ is only described, for $n=3$ by a subsystem $D_4^{(4)}$ and for $n=4$ by a generating line, without the number of extensions)\
Manual: [Line systems › The indecomposable 4-systems](../ShephardToddLineSystems.md#The-indecomposable-4-systems)\
Lean: [`ComplexReflectionGroup.dFour_extension`](@lean)

**Theorem 7.42.** The indecomposable $4$-systems, described by orthonormal families and pattern lines.\
Status: Formalized\
Manual: [Line systems › The indecomposable 4-systems](../ShephardToddLineSystems.md#The-indecomposable-4-systems)\
Lean: [`ComplexReflectionGroup.fourSystem_classification`](@lean)

**Theorem 8.1.** Blichfeldt's theorem.\
Status: Formalized\
Manual: [Finite primitive unitary groups › Blichfeldt's theorem](../PrimitiveUnitaryGroups.md#Blichfeldt's-theorem)\
Lean: [`UnitaryGroup.blichfeldt`](@lean)

**Theorem 8.3.** Every reflection in a primitive group of rank at least $2$ has order $2$, $3$, $4$ or $5$.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Orders of reflections](../ShephardToddHigherRank.md#Orders-of-reflections)\
Lean: [`ComplexReflectionGroup.orderOf_isReflection`](@lean)

**Theorem 8.4 (ii).** Every reflection in a primitive group of rank at least $3$ has order $2$ or $3$.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Orders of reflections](../ShephardToddHigherRank.md#Orders-of-reflections)\
Lean: [`ComplexReflectionGroup.orderOf_isReflection_le_three`](@lean)

**Corollary 8.6.** The root lines of a primitive reflection group of rank at least $3$ without reflections of order $3$ form a $k$-system with $k\le5$.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Root lines form a k-system](../ShephardToddHigherRank.md#Root-lines-form-a-k-system)\
Lean: [`ComplexReflectionGroup.exists_isKSystem_rootLines`](@lean)

**Section 8.4.** Every 5-system contains the 5-star $D_2^{(5)}$.\
Status: Formalized\
Manual: [Line systems › The indecomposable 5-systems](../ShephardToddLineSystems.md#The-indecomposable-5-systems)\
Lean: [`ComplexReflectionGroup.exists_fiveStar`](@lean), [`ComplexReflectionGroup.eq_star`](@lean)

**Lemma 8.8.** The star-closure in $\mathbb C^3$ of a $5$-star $D_2^{(5)}$ and a line $\ell$ is equivalent to $H_3$ if and only if $\ell$ is orthogonal to a line of the star.\
Status: Partially formalized (only that a star-closed set containing the star and such a line contains an $H_3$ through the star)\
Manual: [Line systems › The indecomposable 5-systems](../ShephardToddLineSystems.md#The-indecomposable-5-systems)\
Lean: [`ComplexReflectionGroup.classify_root`](@lean), [`ComplexReflectionGroup.zLines_mem`](@lean)

**Lemma 8.9.** The inner products of a root with the lines of a $5$-star.\
Status: Partially formalized (the inner products of a root with the lines of the star)\
Manual: [Line systems › The indecomposable 5-systems](../ShephardToddLineSystems.md#The-indecomposable-5-systems)\
Lean: [`ComplexReflectionGroup.starPair`](@lean)

**Theorem 8.17.** The indecomposable $5$-systems, described in a $5$-star frame.\
Status: Formalized\
Manual: [Line systems › The indecomposable 5-systems](../ShephardToddLineSystems.md#The-indecomposable-5-systems)\
Lean: [`ComplexReflectionGroup.fiveSystem_classification`](@lean)

**Section 8.5.** The line systems $L_3$ and $L_4$ are ternary systems, and $W(L_3)$, $W(M_3)$, $W(L_4)$ are finite primitive reflection groups.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Existence](../ShephardToddHigherRank.md#Existence)\
Lean: [`ComplexReflectionGroup.spec_l3`](@lean), [`ComplexReflectionGroup.spec_m3`](@lean), [`ComplexReflectionGroup.spec_l4`](@lean)

**Lemma 8.19 (i).** The inner products of the roots of two reflections of order $3$.\
Status: Partially formalized (the value of |(a, b)|, not the group ⟨s, t⟩)\
Manual: [Primitive reflection groups of rank at least three › Roots of reflections of order three](../ShephardToddHigherRank.md#Roots-of-reflections-of-order-three)\
Lean: [`ComplexReflectionGroup.norm_inner_sq_of_order_three`](@lean)

**Definition 8.20 (i).** A line system is closed under ternary reflections if $t_\ell(m)\in\mathcal L$ for all $\ell,m\in\mathcal L$.\
Status: Formalized\
Manual: [Primitive reflection groups of rank at least three › Ternary systems](../ShephardToddHigherRank.md#Ternary-systems)\
Lean: [`ComplexReflectionGroup.IsTernaryClosed`](@lean)

**Lemma 8.22.** A root outside $L_2$ is orthogonal to a line of $L_2$.\
Status: Partially formalized (the case of order 3, for ternary angled line systems)\
Manual: [Primitive reflection groups of rank at least three › Ternary systems](../ShephardToddHigherRank.md#Ternary-systems)\
Lean: [`ComplexReflectionGroup.orth_L2`](@lean)

**Lemma 8.23.** The ternary systems extending $L_2$, described by orthonormal frames.\
Status: Partially formalized (the system contains some L₃(f))\
Manual: [Primitive reflection groups of rank at least three › Ternary systems](../ShephardToddHigherRank.md#Ternary-systems)\
Lean: [`ComplexReflectionGroup.exists_l3Lines`](@lean)

**Lemma 8.24.** The ternary systems extending $L_3$.\
Status: Partially formalized (the system contains some L₄(g))\
Manual: [Primitive reflection groups of rank at least three › Ternary systems](../ShephardToddHigherRank.md#Ternary-systems)\
Lean: [`ComplexReflectionGroup.exists_l4Lines`](@lean)

**Lemma 8.25.** There is no proper extension of $L_4$.\
Status: Partially formalized (tall roots not orthogonal to L₄ span lines of L₄)\
Manual: [Primitive reflection groups of rank at least three › Ternary systems](../ShephardToddHigherRank.md#Ternary-systems)\
Lean: [`ComplexReflectionGroup.mem_l4Lines`](@lean)

**Theorem 8.26.** The primitive groups of rank at least $3$ with reflections of order $3$.\
Status: Partially formalized (without separating the cases (i) and (ii))\
Manual: [Primitive reflection groups of rank at least three › Groups with reflections of order three](../ShephardToddHigherRank.md#Groups-with-reflections-of-order-three)\
Lean: [`ComplexReflectionGroup.eq_reflGroup_of_order_three`](@lean)

**Theorem 8.29.** The classification of the finite irreducible unitary reflection groups up to conjugacy.\
Status: Formalized more generally (the finer list, with existence and non-conjugacy of its groups)\
Manual: [The Shephard–Todd classification › Classification up to conjugacy](../ShephardTodd.md#Classification-up-to-conjugacy)\
Lean: [`ComplexReflectionGroup.shephardTodd_classification`](@lean), [`ComplexReflectionGroup.STClass`](@lean), [`ComplexReflectionGroup.IsOfClass`](@lean)

**Theorem 8.35.** $W(H_4)$ has order $14400$.\
Status: Partially formalized (only the order)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_h4Lines`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_h4`](@lean)

**Theorem 8.36.** $W(H_3)$ has order $120$.\
Status: Partially formalized (only the order)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_h3`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_h3`](@lean)

**Theorem 8.39.** $W(J_3^{(4)})$ has order $336$.\
Status: Partially formalized (only the order)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_j3`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_j34`](@lean)

**Theorem 8.41.** $W(J_3^{(5)})$ has order $2160$.\
Status: Partially formalized (only the order)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_j35`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_j35`](@lean)

**Theorem 8.42 (i), (ii).** $W(\mathcal M_3)$ has order $1296$ and $W(\mathcal L_3)$ has order $648$.\
Status: Partially formalized (only the orders)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_m3`](@lean), [`ComplexReflectionGroup.card_l3`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_l3`](@lean)

**Theorem 8.43.** $W(\mathcal L_4)$ has order $155520$.\
Status: Partially formalized (only the order)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_l4`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_l4`](@lean)

**Corollary 8.47.** $|W(O_4)|=46080$, $|W(N_4)|=7680$ and $|W(F_4)|=1152$.\
Status: Formalized\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_o4`](@lean), [`ComplexReflectionGroup.card_n4`](@lean), [`ComplexReflectionGroup.card_f4`](@lean)

**Theorem 8.52.** $W(K_6)$ has order $39191040$.\
Status: Partially formalized (only the order)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_k6`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_k6`](@lean)

**Theorem 8.53.** $W(K_5)$ has order $51840$.\
Status: Partially formalized (only the order)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_k5`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_k5`](@lean)

**Theorem 8.54 (i), (iii).** $W(E_8)$ has order $696729600$ and $W(E_6)$ has order $51840$.\
Status: Partially formalized (only the orders)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_e8`](@lean), [`ComplexReflectionGroup.card_e6`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_e8`](@lean)

**Theorem 8.54 (ii).** The order of $W(E_7)$.\
Status: Formalized with correction (see the [correction](#correction-theorem-8.54-ii))\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_e7`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_e7`](@lean)

**Lemma 9.5.** Polynomials $f_1,\dots,f_n$ are algebraically independent if and only if their Jacobian is nonzero.\
Status: Partially formalized (the direction $\Rightarrow$, when $\mathbb C[x]$ is integral over $\mathbb C[f_1,\dots,f_n]$)\
Manual: [Invariants of finite reflection groups › The Jacobian](../InvariantTheory.md#The-Jacobian)\
Lean: [`InvariantTheory.jacobian_ne_zero_of_isIntegral`](@lean)

**Lemma 9.7.** The Jacobian of basic invariants is divisible by $L_H^{e_H-1}$ for every reflecting hyperplane $H$.\
Status: Partially formalized (the factor of a single reflecting hyperplane)\
Manual: [Invariants of finite reflection groups › The Jacobian](../InvariantTheory.md#The-Jacobian)\
Lean: [`InvariantTheory.linForm_pow_dvd_jacobian`](@lean)

**Theorem 9.8.** The Jacobian of basic invariants is a nonzero scalar multiple of $\prod_HL_H^{e_H-1}$, where $e_H$ is the order of the pointwise stabilizer of $H$.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › The Jacobian](../InvariantTheory.md#The-Jacobian)\
Lean: [`InvariantTheory.jacobian_eq_prod`](@lean)

**Theorem 9.44.** Steinberg's theorem: the stabilizer of a vector in a finite unitary reflection group is generated by the reflections that fix it.\
Status: Formalized\
Manual: [Invariants of finite reflection groups › Steinberg's theorem](../InvariantTheory.md#Steinberg's-theorem)\
Lean: [`InvariantTheory.steinberg`](@lean), [`ComplexReflectionGroup.stabV_eq_reflFix`](@lean)

**Remark 9.52.** Basic invariants can be chosen as eigenvectors of an element normalizing $G$.\
Status: Partially formalized (for $g$ of finite order preserving the invariants)\
Manual: [Invariants of finite reflection groups › Steinberg's theorem](../InvariantTheory.md#Steinberg's-theorem)\
Lean: [`InvariantTheory.exists_basicInvariants_eigen`](@lean)

**Table D.2.** Data of the line systems: $36$, $63$, $120$, $60$, $45$, $126$, $40$, $60$ lines for $E_6$, $E_7$, $E_8$, $H_4$, $K_5$, $K_6$, $N_4$, $O_4$.\
Status: Partially formalized (the order $(n+1)!$ of $W(A_n)$ and the numbers of lines of $E_6$, $E_7$, $E_8$, $H_4$, $K_5$, $K_6$, $N_4$, $O_4$)\
Manual: [Reflection representations › Orders of the primitive groups](../ReflectionRepresentations.md#Orders-of-the-primitive-groups)\
Lean: [`ComplexReflectionGroup.card_aGroup`](@lean), [`ComplexReflectionGroup.ncard_e8`](@lean), [`ComplexReflectionGroup.ncard_k6`](@lean)

```correction
item: Proposition 2.10
status: formalized

Lehrer and Taylor state that $G(m,p,n)$ is an imprimitive unitary reflection group for every $m>1$.
For $n=1$ this fails: $G(m,p,1)$ is cyclic and acts on a line, which has no system of imprimitivity.
The statement holds for $n\ge2$. The group is a unitary reflection group for every $m\ge1$, and it
is irreducible for $m\ge2$ and $(m,p,n)\neq(2,2,2)$, also when $n=1$.

Lean: [`ComplexReflectionGroup.monomialGroup_spec`](@lean), [`ComplexReflectionGroup.isUnitaryReflectionGroup_monomialGroup`](@lean), [`ComplexReflectionGroup.isIrreducible_monomialGroup`](@lean).
```

```correction
item: Theorem 2.14, proof
status: formalized

The proof considers a system of imprimitivity $\mathcal W=\{V_1,\dots,V_n\}$ of lines and
chooses, for every $i\neq1$, a reflection interchanging $V_1$ and $V_i$. It justifies this by
showing that $G$ induces the full symmetric group on $\mathcal W$. This shows that some element of
$G$ interchanges $V_1$ and $V_i$, but not that a reflection does. The choice is possible: the lines
to which a reflection maps $V_1$, together with $V_1$, form a $G$-invariant set, hence all of
$\mathcal W$.

Lean: [`ComplexReflectionGroup.exists_eq_monomialGroup`](@lean).
```

```correction
item: Theorem 8.1, proof
status: formalized

For $s\notin Z(G)$ with the eigenvalue $\lambda$ of the theorem, the proof needs a conjugate of
$s$ which does not leave the eigenspace $V_\lambda$ invariant. It argues that otherwise $V_\lambda$
is invariant under the normal closure of $s$, and that then the images of $V_\lambda$ under $G$
form a system of imprimitivity. It does not show that these images are independent subspaces of
$V$. The conclusion holds: the orthogonal projections onto the subspaces $gV_\lambda$ commute
pairwise, their joint eigenspaces are permuted by $G$, and if $V_\lambda\neq0,V$ there are at least
two nonzero ones. This gives a system of imprimitivity.

Lean: [`UnitaryGroup.blichfeldt`](@lean).
```

```correction
item: Theorem 8.54 (i), proof
status: formalized

The proof gives the order of $O_8^+(\mathbb F_2)$ as $2^{13}\cdot3^5\cdot5^2\cdot7=3\,483\,648\,000$.
The product is $348\,364\,800$. The order of $W(E_8)$ stated in the theorem,
$2^{14}\cdot3^5\cdot5^2\cdot7=696\,729\,600$, is correct.

Lean: [`ComplexReflectionGroup.card_e8`](@lean).
```

```correction
item: Theorem 8.54 (ii)
status: formalized

The theorem and its proof give the order of $W(E_7)$ as $2^{10}\cdot3^4\cdot5\cdot7=2\,902\,040$.
The product is $2\,903\,040$, and this is the order of $W(E_7)$, in agreement with
[lehrer2009unitary; Table D.2](@cite).

Lean: [`ComplexReflectionGroup.card_e7`](@lean), [`ComplexReflectionGroup.card_of_isPrimGroup_e7`](@lean).
```

```comment

Lehrer and Taylor take the hermitian form $(u,v)$ linear in the first argument; in Lean $(u,v)$
is written `inner ℂ v u`. For line systems they mostly use long roots, of norm $\sqrt2$. Several
Lean statements use unit vectors instead, which divides the values of $|(a,b)|^2$ by $4$.
```

```comment
item: Theorem 6.1

Lehrer and Taylor classify the finite subgroups of $SU_2(\mathbb C)$ through quaternions
[lehrer2009unitary; Theorems 5.12–5.14](@cite), show that a finite primitive reflection group
$G\le U_2(\mathbb C)$ is a normal subgroup of $C_{12}\circ T$, $C_{24}\circ O$ or $C_{60}\circ I$,
and compute the normal closures of the reflection classes of these groups. In Lean, counting the
poles of $G$ determines the type, and traces determine two reflections generating $GS$, where $S$
is the group of unitary scalars. So the formalized theorem identifies $GS$ with the group
generated by $S$ and two reflections of order $t\in\{3,4,5\}$, instead of a central product with a
binary polyhedral group. It holds for every finite primitive subgroup of $U_2(\mathbb C)$.

Lean: [`UnitaryGroup.primitive_rankTwo`](@lean).
```

```comment
item: Tables 6.1–6.3

In Lean the groups $G_4,\dots,G_{22}$ are described by the classes of reflections they contain of
the group $H$ generated by the unitary scalars and two reflections of order $t\in\{3,4,5\}$ (see
[Primitive groups of rank two](../ShephardToddRankTwo.md#The-Shephard–Todd-groups-of-rank-two)). Sets of classes that do not occur are
excluded by characters: the transfer to the stabilizer of a pole for $t=3$ and the sign of the
permutation of the six poles of order $4$ for $t=4$. The groups are separated by invariants of
$G$: the order modulo scalars, the pairs (order of a reflection, order of the stabilizer of its
root line) that occur, and for $t=3$ the number of orbits of root lines of reflections of order
$3$.
```

```comment
item: Section 7.6

Lehrer and Taylor define the exceptional line systems by lists of vectors and check their
properties by computation. In Lean they are the lines spanned by the roots of integral lattices,
which makes them star-closed and finite; the lattice for $J_3^{(5)}$ does not appear in the source.
The exceptions are $F_4$ and $N_4$, which are star-closures inside $O_4$. The numbers of lines are
those of [lehrer2009unitary; Table D.2](@cite).

Lean: [`ComplexReflectionGroup.isStarClosed_latticeLines`](@lean), [`ComplexReflectionGroup.f4Lines`](@lean), [`ComplexReflectionGroup.n4Lines`](@lean).
```

```comment
item: Theorem 7.31

Lehrer and Taylor classify the $k$-systems by following chains of simple extensions from a star,
and identify each system with an explicit list of lines. In Lean the classifications of the
$3$-, $4$- and $5$-systems (Theorems 7.31, 7.42 and 8.17) start from a maximal $D_m^{(k)}$,
$B_m^{(2)}$ or $A_n$, and describe the extensions by lattices, orthonormal families, pattern lines
and $5$-star frames. The classification of the $3$-systems assumes that the system is finite;
Lehrer and Taylor obtain finiteness from Theorem 7.2.

Lean: [`ComplexReflectionGroup.threeSystem_classification`](@lean), [`ComplexReflectionGroup.fourSystem_classification`](@lean), [`ComplexReflectionGroup.fiveSystem_classification`](@lean).
```

```comment
item: Corollary 8.6

Lehrer and Taylor derive the corollary from their Theorem 8.5 on reflection subgroups of rank
$2$, which rests on the classification in rank $2$. In Lean the order of a product of two
reflections is bounded directly with Blichfeldt's theorem.

Lean: [`ComplexReflectionGroup.orderOf_mul_le_five_of_orderOf_eq_two`](@lean).
```

```comment
item: Theorem 8.17

Lehrer and Taylor leave the proof as Exercise 2 of Chapter 8. In the related Corollary 8.14 and
Theorem 8.15 they use the centre of $W(J_3^{(5)})$ and the element $-I$; in the formalized proof
the possible inner products of two directions replace these arguments.

Lean: [`ComplexReflectionGroup.fiveSystem_classification`](@lean).
```

```comment
item: Lemma 8.19 (i)

Lehrer and Taylor prove Lemma 8.19 with Theorem 8.4 (i), which uses the classification in rank $2$.
In Lean only the statement on inner products in part (i) is proved, by traces. A ternary system
in Lean is a line system closed under the reflections of order $3$ in its lines
(Definition 8.20 (i)) whose tall roots of distinct lines are orthogonal or satisfy
$|(a,b)|^2=3$, the conclusion of part (i); the conditions on orders in Definition 8.20 (ii),
(iii) are not used. The line systems $L_3$ and $L_4$ are given in explicit orthonormal frames
instead of up to equivalence.

Lean: [`ComplexReflectionGroup.norm_inner_sq_of_order_three`](@lean), [`ComplexReflectionGroup.IsTernaryAngled`](@lean).
```

```comment
item: Theorem 8.26

Lehrer and Taylor prove part (ii) with Lemma 8.19 (ii). In Lean, the inner products of
Lemma 8.19 (i) and the coordinates of $L_3$ and $L_4$ suffice. The formalized statement says that a
finite primitive reflection group of rank at least $3$ containing a reflection of order $3$ is
$W(L_3)$, $W(M_3)$ or $W(L_4)$ in an orthonormal frame; it does not separate the cases (i) and (ii).

Lean: [`ComplexReflectionGroup.eq_reflGroup_of_order_three`](@lean).
```

```comment
item: Theorem 8.29

The formalized theorem uses a finer list than the ten classes of the source: each group of the
source's list is a class of its own. It also proves
that every class of the list contains a group, that its groups are irreducible finite unitary
reflection groups, and that groups of different classes are not conjugate. Groups of different
classes are separated by invariants of their root lines, and $G(2,1,2)$ and $G(4,4,2)$ are
conjugate [lehrer2009unitary; Example 2.11 (vii)](@cite). Two groups of one class are conjugate
since their frames have the same Gram matrix; for $J_3^{(4)}$ and its conjugate an explicit change
of frame replaces the unitary matrix of Lehrer and Taylor.

Lean: [`ComplexReflectionGroup.shephardTodd_classification`](@lean).
```
