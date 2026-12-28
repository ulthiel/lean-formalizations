# Braiding universality in the Haagerup center

[thiel2026braiding](@citet) gives a criterion for the images of the braid groups in a unitary
braided fusion category to be as large as possible, and applies it to the Drinfeld center of the
Haagerup fusion category. The criterion is formalized on
[Braiding universality](../TensorCategory/BraidingUniversality.md); the application is not.

## Results

**Theorem 1.2.** The closures of the braid group images contain the special unitary groups of the spaces $V(T,n)$ independently, for $n\ge4$, and they are their identity components.\
Status: Formalized\
Manual: [Braiding universality › The universality criterion](../TensorCategory/BraidingUniversality.md#The-universality-criterion)\
Lean: [`TensorCategory.BraidingUniversality.sUnitary_subset_braidClosure`](@lean), [`TensorCategory.BraidingUniversality.connectedComponentIn_braidClosure_eq`](@lean)

**Lemma 2.1.** If the braids on four strands span $\operatorname{End}(X^{\otimes4})$, they span $\operatorname{End}(X^{\otimes n})$ for all $n\ge4$.\
Status: Formalized more generally (without unitarity or multiplicity-freeness)\
Manual: [Braiding universality › The span of the braids](../TensorCategory/BraidingUniversality.md#The-span-of-the-braids)\
Lean: [`TensorCategory.BraidingUniversality.forall_br_of_forall_br_two`](@lean)

**Lemma 2.2.** The commutators of the complexified Lie algebra of $G_{X,n}$ generate $\operatorname{End}(X^{\otimes n})$ for $n\ge4$.\
Status: Formalized\
Manual: [Braiding universality › The universality criterion](../TensorCategory/BraidingUniversality.md#The-universality-criterion)\
Lean: [`UnitaryGroup.derivedAlgebra_eq_top`](@lean), [`TensorCategory.BraidingUniversality.BraidTower.derivedAlgebra_eq_top`](@lean)

**Lemma 2.3.** A Lie algebra lemma: a Lie algebra containing $\mathfrak{sl}(W)$ whose commutators generate everything contains $\mathfrak{sl}(V_j)$.\
Status: Partially formalized (for Lie algebras of closed groups of block matrices)\
Manual: [Braiding universality › The universality criterion](../TensorCategory/BraidingUniversality.md#The-universality-criterion)\
Lean: [`UnitaryGroup.SUFam_subset_of_derivedAlgebra_eq_top`](@lean)

**Lemma 2.5.** A criterion for condition (1) of Theorem 1.2 in terms of the braid group on three strands.\
Status: Formalized\
Manual: [Braiding universality › The start on three strands](../TensorCategory/BraidingUniversality.md#The-start-on-three-strands)\
Lean: [`TensorCategory.BraidingUniversality.StartHypotheses`](@lean), [`TensorCategory.BraidingUniversality.mem_braidClosureThree_of_startHypotheses`](@lean), [`TensorCategory.BraidingUniversality.startCondition_of_startHypotheses`](@lean)

**Lemma 2.6 (1).** A braided equivalence induces isomorphisms of the representations $V_X(T,n)$ of $B_n$, compatible with the branching, and these representations, their endomorphism spaces and their $\mathfrak{sl}$ are semisimple.\
Status: Formalized\
Manual: [Braiding universality › Conditions without a unitary structure](../TensorCategory/BraidingUniversality.md#Conditions-without-a-unitary-structure)\
Lean: [`TensorCategory.BraidingUniversality.homTransport_gen`](@lean), [`TensorCategory.BraidingUniversality.homTransport_branch`](@lean), [`TensorCategory.BraidingUniversality.exists_braid_invariant_compl`](@lean), [`TensorCategory.BraidingUniversality.exists_conj_invariant_compl`](@lean), [`TensorCategory.BraidingUniversality.exists_conj_invariant_compl_sl`](@lean)

**Lemma 2.6 (2).** Conditions (1'), (2') and (3') in a braided category equivalent to a unitary one imply the hypotheses of Theorem 1.2.\
Status: Formalized\
Manual: [Braiding universality › Conditions without a unitary structure](../TensorCategory/BraidingUniversality.md#Conditions-without-a-unitary-structure)\
Lean: [`TensorCategory.BraidingUniversality.hypotheses_of_equivalence`](@lean)

**Section 2.9.** The unitary center of a unitary fusion category is a unitary braided fusion category, and its inclusion into the Drinfeld center is an equivalence of braided fusion categories.\
Status: Formalized\
Manual: [The unitary center › The unitary center is equivalent to the center](../TensorCategory/CenterUnitary.md#The-unitary-center-is-equivalent-to-the-center)\
Lean: [`TensorCategory.unitaryBraided_unitaryCenter`](@lean), [`TensorCategory.isEquivalence_unitaryCenter_ι`](@lean)
