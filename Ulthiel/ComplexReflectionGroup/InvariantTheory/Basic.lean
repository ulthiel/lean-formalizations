/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Polynomial invariants of finite linear groups

Let `G` be a finite subgroup of `GL_n(ℂ)`. It acts on the polynomial ring
`S = ℂ[X₁, …, Xₙ]`, viewed as the ring of polynomial functions on `ℂⁿ`, by `(g P)(x) = P(g⁻¹ x)`
(`InvariantTheory.act`). This file sets up the algebra `J = S^G` of invariants
(`InvariantTheory.invariants`), the averaging operator `S → J` (`InvariantTheory.reynolds`) and
proves Hilbert's observation that homogeneous invariants generating the ideal `S J₊` generate
`J` as an algebra (`InvariantTheory.adjoin_eq_invariants`).

## References

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Cambridge University Press,
  2009, §3.2 (Definition 3.6, Proposition 3.7).
* [Bür24] T. Bürger, *The Shephard–Todd–Chevalley–Serre theorem*, Bachelor's thesis, RPTU
  Kaiserslautern-Landau, 2024, §2.5.
-/

@[expose] public section

open MvPolynomial Matrix

namespace InvariantTheory

variable {n : ℕ}

/-! ### Linear substitutions -/

/-- The substitution `P ↦ P ∘ A` of the linear map with matrix `A`. -/
noncomputable def subst (A : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i => ∑ j, A i j • X j

theorem subst_X (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    subst A (X i) = ∑ j, A i j • X j :=
  aeval_X _ _

theorem subst_comp (A B : Matrix (Fin n) (Fin n) ℂ) :
    (subst A).comp (subst B) = subst (B * A) := by
  refine algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, subst_X, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_apply, Finset.sum_smul]

theorem subst_one : subst (1 : Matrix (Fin n) (Fin n) ℂ) = AlgHom.id ℂ _ := by
  refine algHom_ext fun i => ?_
  simp [subst_X, Matrix.one_apply, ite_smul]

theorem isHomogeneous_subst (A : Matrix (Fin n) (Fin n) ℂ) {P : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) : (subst A P).IsHomogeneous d := by
  have hl : ∀ i, (∑ j, A i j • X j : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by rw [smul_eq_C_mul]; exact (isHomogeneous_X ℂ j).C_mul _
  simpa [subst] using hP.aeval _ hl

/-! ### The action of `GL_n(ℂ)` -/

/-- The action of `GL_n(ℂ)` on polynomial functions, `(g P)(x) = P(g⁻¹ x)`. -/
noncomputable def act : GL (Fin n) ℂ →* (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) where
  toFun g := AlgEquiv.ofAlgHom (subst (g⁻¹ : GL (Fin n) ℂ)) (subst g)
    (by rw [subst_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one, subst_one])
    (by rw [subst_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, subst_one])
  map_one' := by
    ext P : 1
    simp [subst_one]
  map_mul' g h := by
    ext P : 1
    simp only [AlgEquiv.ofAlgHom_apply, AlgEquiv.mul_apply, _root_.mul_inv_rev, Units.val_mul]
    rw [← AlgHom.comp_apply, subst_comp]

theorem act_apply (g : GL (Fin n) ℂ) (P : MvPolynomial (Fin n) ℂ) :
    act g P = subst (g⁻¹ : GL (Fin n) ℂ) P :=
  rfl

theorem isHomogeneous_act (g : GL (Fin n) ℂ) {P : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) : (act g P).IsHomogeneous d :=
  isHomogeneous_subst _ hP

theorem homogeneousComponent_act (g : GL (Fin n) ℂ) (d : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    homogeneousComponent d (act g P) = act g (homogeneousComponent d P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum, map_sum]
  simp_rw [homogeneousComponent_of_mem (isHomogeneous_act g (homogeneousComponent_isHomogeneous _ P))]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

/-! ### Invariants -/

variable (G : Subgroup (GL (Fin n) ℂ))

/-- The algebra `J = S^G` of `G`-invariant polynomials. -/
def invariants : Subalgebra ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := {P | ∀ g ∈ G, act g P = P}
  mul_mem' hP hQ g hg := by rw [map_mul, hP g hg, hQ g hg]
  add_mem' hP hQ g hg := by rw [map_add, hP g hg, hQ g hg]
  algebraMap_mem' c g _ := AlgEquiv.commutes _ c

variable {G}

theorem mem_invariants {P : MvPolynomial (Fin n) ℂ} : P ∈ invariants G ↔ ∀ g ∈ G, act g P = P :=
  Iff.rfl

theorem homogeneousComponent_mem_invariants {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ invariants G)
    (d : ℕ) : homogeneousComponent d P ∈ invariants G := fun g hg => by
  rw [← homogeneousComponent_act, hP g hg]

/-! ### The averaging operator -/

variable [Fintype G]

/-- The averaging operator `P ↦ |G|⁻¹ ∑_g g P` [LT, Definition 3.6]. -/
noncomputable def reynolds : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (act (g : GL (Fin n) ℂ)).toLinearMap

theorem reynolds_apply (P : MvPolynomial (Fin n) ℂ) :
    reynolds (G := G) P = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, act (g : GL (Fin n) ℂ) P := by
  simp [reynolds]

theorem reynolds_mem_invariants (P : MvPolynomial (Fin n) ℂ) : reynolds (G := G) P ∈ invariants G := by
  intro h hh
  rw [reynolds_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : G)) _ _ fun g => ?_
  rw [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply]

theorem reynolds_mul_of_mem {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ invariants G)
    (Q : MvPolynomial (Fin n) ℂ) : reynolds (G := G) (P * Q) = P * reynolds (G := G) Q := by
  simp only [reynolds_apply, map_mul, hP _ (Subtype.prop _), ← Finset.mul_sum, mul_smul_comm]

theorem reynolds_of_mem {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ invariants G) :
    reynolds (G := G) P = P := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [reynolds_apply, hP _ (Subtype.prop _), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hG, one_smul]

theorem isHomogeneous_reynolds {P : MvPolynomial (Fin n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (reynolds (G := G) P).IsHomogeneous d := by
  rw [reynolds_apply, smul_eq_C_mul]
  exact (IsHomogeneous.sum _ _ _ fun g _ => isHomogeneous_act _ hP).C_mul _

/-! ### Hilbert's lemma -/

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- The homogeneous component of degree `m` of `P Q`, for `Q` homogeneous of degree `i`. -/
theorem homogeneousComponent_mul_of_isHomogeneous {P Q : MvPolynomial (Fin n) ℂ} {i : ℕ}
    (hQ : Q.IsHomogeneous i) (m : ℕ) :
    homogeneousComponent m (P * Q) = if i ≤ m then homogeneousComponent (m - i) P * Q else 0 := by
  split_ifs with h
  · exact weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hQ h
  · classical
    change weightedHomogeneousComponent 1 m (P * Q) = 0
    simp_rw [← weightedDecomposition.decompose'_apply]
    exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le _ hQ h

/-- **Hilbert.** If homogeneous invariants `f₁, …, fᵣ` of positive degree generate the ideal of
`S` generated by the invariants without constant term, then they generate the algebra of
invariants [LT, Proposition 3.7]. -/
theorem adjoin_eq_invariants {r : ℕ} (f : Fin r → MvPolynomial (Fin n) ℂ) (d : Fin r → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i) (hfG : ∀ i, f i ∈ invariants G)
    (hspan : ∀ P ∈ invariants G, constantCoeff P = 0 → P ∈ Ideal.span (Set.range f)) :
    Algebra.adjoin ℂ (Set.range f) = invariants G := by
  refine le_antisymm (Algebra.adjoin_le (Set.range_subset_iff.mpr hfG)) fun P hP => ?_
  -- Homogeneous invariants lie in the subalgebra, by induction on the degree.
  have key : ∀ m, ∀ Q ∈ invariants G, Q.IsHomogeneous m → Q ∈ Algebra.adjoin ℂ (Set.range f) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro Q hQ hQm
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hQm.totalDegree_le)]
        exact Subalgebra.algebraMap_mem _ _
      have h0 : constantCoeff Q = 0 := by
        rw [constantCoeff_eq]
        exact hQm.coeff_eq_zero (by simp; omega)
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hspan Q hQ h0)
      -- Take the component of degree `m` and average.
      have hQ' : Q = ∑ i, (if d i ≤ m then
          reynolds (G := G) (homogeneousComponent (m - d i) (c i)) * f i else 0) := by
        conv_lhs => rw [← reynolds_of_mem hQ, ← homogeneousComponent_eq_self hQm, ← hc]
        simp only [map_sum, homogeneousComponent_mul_of_isHomogeneous (hf _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [mul_comm, reynolds_mul_of_mem (hfG i), mul_comm]
        · exact map_zero _
      rw [hQ']
      refine Subalgebra.sum_mem _ fun i _ => ?_
      split_ifs with hdi
      · exact Subalgebra.mul_mem _ (ih (m - d i) (by have := hd i; omega) _
          (reynolds_mem_invariants _) (isHomogeneous_reynolds (homogeneousComponent_isHomogeneous _ _)))
          (Algebra.subset_adjoin ⟨i, rfl⟩)
      · exact Subalgebra.zero_mem _
  rw [← sum_homogeneousComponent P]
  exact Subalgebra.sum_mem _ fun m _ => key m _ (homogeneousComponent_mem_invariants hP m)
    (homogeneousComponent_isHomogeneous _ _)

end InvariantTheory
