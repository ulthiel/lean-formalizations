# Braiding universality in the Haagerup center

[thiel2026braiding](@citet) gives a criterion for the images of the braid groups in a unitary
braided fusion category to be as large as possible, and applies it to the Drinfeld center of the
Haagerup fusion category. The criterion is formalized on
[Braiding universality](../TensorCategory/BraidingUniversality.md); the application is not.

## Results

* **Theorem 1.2** (formalized): The closures of the braid group images contain the special unitary groups of the spaces $V(T,n)$ independently, for $n\ge4$, and they are their identity components.
  [Manual](../TensorCategory/BraidingUniversality.md#The-universality-criterion), [`TensorCategory.BraidingUniversality.sUnitary_subset_braidClosure`](@lean), [`TensorCategory.BraidingUniversality.connectedComponentIn_braidClosure_eq`](@lean)
* **Lemma 2.1** (formalized more generally: without unitarity or multiplicity-freeness): If the braids on four strands span $\operatorname{End}(X^{\otimes4})$, they span $\operatorname{End}(X^{\otimes n})$ for all $n\ge4$.
  [Manual](../TensorCategory/BraidingUniversality.md#The-span-of-the-braids), [`TensorCategory.BraidingUniversality.forall_br_of_forall_br_two`](@lean)
* **Lemma 2.2** (formalized): The commutators of the complexified Lie algebra of $G_{X,n}$ generate $\operatorname{End}(X^{\otimes n})$ for $n\ge4$.
  [Manual](../TensorCategory/BraidingUniversality.md#The-universality-criterion), [`UnitaryGroup.derivedAlgebra_eq_top`](@lean), [`TensorCategory.BraidingUniversality.BraidTower.derivedAlgebra_eq_top`](@lean)
* **Lemma 2.3** (partially formalized: for Lie algebras of closed groups of block matrices): A Lie algebra lemma: a Lie algebra containing $\mathfrak{sl}(W)$ whose commutators generate everything contains $\mathfrak{sl}(V_j)$.
  [Manual](../TensorCategory/BraidingUniversality.md#The-universality-criterion), [`UnitaryGroup.SUFam_subset_of_derivedAlgebra_eq_top`](@lean)
* **Lemma 2.5** (formalized): A criterion for condition (1) of Theorem 1.2 in terms of the braid group on three strands.
  [Manual](../TensorCategory/BraidingUniversality.md#The-start-on-three-strands), [`TensorCategory.BraidingUniversality.StartHypotheses`](@lean), [`TensorCategory.BraidingUniversality.mem_braidClosureThree_of_startHypotheses`](@lean), [`TensorCategory.BraidingUniversality.startCondition_of_startHypotheses`](@lean)
* **Lemma 2.6 (1)** (formalized): A braided equivalence induces isomorphisms of the representations $V_X(T,n)$ of $B_n$, compatible with the branching, and these representations, their endomorphism spaces and their $\mathfrak{sl}$ are semisimple.
  [Manual](../TensorCategory/BraidingUniversality.md#Conditions-without-a-unitary-structure), [`TensorCategory.BraidingUniversality.homTransport_gen`](@lean), [`TensorCategory.BraidingUniversality.homTransport_branch`](@lean), [`TensorCategory.BraidingUniversality.exists_braid_invariant_compl`](@lean), [`TensorCategory.BraidingUniversality.exists_conj_invariant_compl`](@lean), [`TensorCategory.BraidingUniversality.exists_conj_invariant_compl_sl`](@lean)
* **Lemma 2.6 (2)** (formalized): Conditions (1'), (2') and (3') in a braided category equivalent to a unitary one imply the hypotheses of Theorem 1.2.
  [Manual](../TensorCategory/BraidingUniversality.md#Conditions-without-a-unitary-structure), [`TensorCategory.BraidingUniversality.hypotheses_of_equivalence`](@lean)
* **Section 2.9** (formalized): The unitary center of a unitary fusion category is a unitary braided fusion category, and its inclusion into the Drinfeld center is an equivalence of braided fusion categories.
  [Manual](../TensorCategory/CenterUnitary.md#The-unitary-center-is-equivalent-to-the-center), [`TensorCategory.unitaryBraided_unitaryCenter`](@lean), [`TensorCategory.isEquivalence_unitaryCenter_ι`](@lean)

