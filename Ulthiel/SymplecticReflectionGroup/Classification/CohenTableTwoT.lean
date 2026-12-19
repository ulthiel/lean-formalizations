/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwo

/-!
# Comparison with Cohen's Table II: the system `T`

Cohen lists the root lines of `T` [Coh80, Table II] as the sign changes and even permutations of
three real vectors, and the vectors `½(1, i^p, j^p, k^p)` and `½(1, (-i)^p, (-j)^p, (-k)^p)` for
`p ∈ I`. The real vectors are the elements of `I`: the sign changes and even permutations of the
coordinates are obtained from multiplications and conjugations by elements of `I`. In the frame
obtained by exchanging the last two coordinates and multiplying them by `(1 + i)/√2`, Cohen's
vectors are unit multiples of the real, proper and improper vectors of `T`, and the reflections
generate the group of `T`.

This is the row `T` of the comparison with Cohen's table (`CohenTableTwo`). The verification is
our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### The real vectors are the elements of `I` -/

/-- A quaternion that is an element of `I`. -/
def IsCI (x : ℍ) : Prop := ∃ u ∈ cohenI, (u : ℍ) = x

theorem IsCI.mul {x y : ℍ} (hx : IsCI x) (hy : IsCI y) : IsCI (x * y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u * v, cohenI.mul_mem hu hv, Units.val_mul _ _⟩

theorem IsCI.normSq {x : ℍ} (hx : IsCI x) : normSq x = 1 := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hI : IsIco (qsj * u * star qsj) := isIco_conj hu
  have h := hI.normSq
  rwa [map_mul, map_mul, normSq_star, normSq_qsj, one_mul, mul_one] at h

theorem IsCI.star {x : ℍ} (hx : IsCI x) : IsCI (star x) := by
  have hn := hx.normSq
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨u⁻¹, cohenI.inv_mem hu, by rw [Units.val_inv_eq_inv_val, inv_eq_star_of_normSq hn]⟩

theorem isCI_qI : IsCI qI := ⟨iu, iu_mem_cohenI, by rw [val_iu]; ext <;> simp [qI]⟩

theorem isCI_qJ : IsCI qJ := ⟨ju, ju_mem_cohenI, by rw [val_ju]; ext <;> simp [qJ]⟩

theorem isCI_qK : IsCI qK := by
  have := isCI_qI.mul isCI_qJ
  convert this using 1; ext <;> simp [qI, qJ, qK]

theorem IsCI.neg {x : ℍ} (hx : IsCI x) : IsCI (-x) := by
  have := (isCI_qI.mul isCI_qI).mul hx
  convert this using 1; ext <;> simp [qI]

/-- `x ↦ -x̄` changes the sign of the real part. -/
theorem IsCI.flip0 {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : IsCI ⟨-a, b, c, d⟩ := by
  have := h.star.neg
  convert this using 1; ext <;> simp

theorem IsCI.flip1 {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : IsCI ⟨a, -b, c, d⟩ := by
  have := ((isCI_qI.mul h).mul isCI_qI.star).star
  convert this using 1; ext <;> simp [qI]

theorem IsCI.flip2 {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : IsCI ⟨a, b, -c, d⟩ := by
  have := ((isCI_qJ.mul h).mul isCI_qJ.star).star
  convert this using 1; ext <;> simp [qJ]

theorem IsCI.flip3 {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : IsCI ⟨a, b, c, -d⟩ := by
  have := ((isCI_qK.mul h).mul isCI_qK.star).star
  convert this using 1; ext <;> simp [qK]

/-- Conjugation by `ω` permutes `i, j, k` cyclically. -/
theorem IsCI.opC {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : IsCI ⟨a, c, d, b⟩ := by
  have hω : IsCI qω := ⟨ωu, ωu_mem_cohenI, rfl⟩
  have := (hω.mul h).mul hω.star
  convert this using 1; ext <;> simp [qω] <;> ring

theorem IsCI.opI {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : IsCI ⟨-b, a, -d, c⟩ := by
  have := isCI_qI.mul h
  convert this using 1; ext <;> simp [qI]

theorem IsCI.opJ {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : IsCI ⟨-c, d, a, -b⟩ := by
  have := isCI_qJ.mul h
  convert this using 1; ext <;> simp [qJ]

theorem IsCI.opK {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : IsCI ⟨-d, -c, b, a⟩ := by
  have := isCI_qK.mul h
  convert this using 1; ext <;> simp [qK]

/-- A sign. -/
def IsSgn (e : ℝ) : Prop := e = 1 ∨ e = -1

theorem IsSgn.neg {e : ℝ} (h : IsSgn e) : IsSgn (-e) := by
  rcases h with rfl | rfl
  · right; rfl
  · left; norm_num

/-- All sign changes of `(a, b, c, d)` are elements of `I`. -/
def SgnCI (a b c d : ℝ) : Prop :=
  ∀ e₀ e₁ e₂ e₃, IsSgn e₀ → IsSgn e₁ → IsSgn e₂ → IsSgn e₃ →
    IsCI ⟨e₀ * a, e₁ * b, e₂ * c, e₃ * d⟩

theorem sgnCI_of {a b c d : ℝ} (h : IsCI ⟨a, b, c, d⟩) : SgnCI a b c d := by
  intro e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
  all_goals
    first
    | exact h
    | exact h.flip0 | exact h.flip1 | exact h.flip2 | exact h.flip3
    | exact h.flip0.flip1 | exact h.flip0.flip2 | exact h.flip0.flip3 | exact h.flip1.flip2
    | exact h.flip1.flip3 | exact h.flip2.flip3
    | exact h.flip0.flip1.flip2 | exact h.flip0.flip1.flip3 | exact h.flip0.flip2.flip3
    | exact h.flip1.flip2.flip3 | exact h.flip0.flip1.flip2.flip3

theorem SgnCI.C {a b c d : ℝ} (h : SgnCI a b c d) : SgnCI a c d b := by
  intro e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃
  exact (h e₀ e₃ e₁ e₂ h₀ h₃ h₁ h₂).opC

theorem SgnCI.I {a b c d : ℝ} (h : SgnCI a b c d) : SgnCI b a d c := by
  intro e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃
  have := (h e₁ (-e₀) e₃ (-e₂) h₁ h₀.neg h₃ h₂.neg).opI
  convert this using 1; ext <;> simp

theorem SgnCI.J {a b c d : ℝ} (h : SgnCI a b c d) : SgnCI c d a b := by
  intro e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃
  have := (h e₂ (-e₃) (-e₀) e₁ h₂ h₃.neg h₀.neg h₁).opJ
  convert this using 1; ext <;> simp

theorem SgnCI.K {a b c d : ℝ} (h : SgnCI a b c d) : SgnCI d c b a := by
  intro e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃
  have := (h e₃ e₂ (-e₁) (-e₀) h₃ h₂ h₁.neg h₀.neg).opK
  convert this using 1; ext <;> simp

/-- The twelve even permutations of four letters. -/
theorem even_perm_cases : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 1) ∨
    (σ 0 = 0 ∧ σ 1 = 3 ∧ σ 2 = 1 ∧ σ 3 = 2) ∨
    (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ σ 3 = 3) ∨
    (σ 0 = 1 ∧ σ 1 = 3 ∧ σ 2 = 2 ∧ σ 3 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 ∧ σ 3 = 3) ∨
    (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 3 ∧ σ 3 = 0) ∨
    (σ 0 = 3 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 0) ∨ (σ 0 = 3 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 1) ∨
    (σ 0 = 3 ∧ σ 1 = 1 ∧ σ 2 = 0 ∧ σ 3 = 2) := by decide

/-- The real root vectors of `T` in [Coh80, Table II]: the sign changes and even permutations of
`(cos(π/5), cos(3π/5), -1/2, 0)`, `(1, 0, 0, 0)` and `½(1, 1, 1, 1)`. -/
def cohenTReal : Set (Fin 4 → ℝ) :=
  {x | ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧ ∃ ε : Fin 4 → ℝ, (∀ m, IsSgn (ε m)) ∧
    ∃ b ∈ ({![gr / 2, (1 - gr) / 2, -1 / 2, 0], ![1, 0, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 1 / 2]} :
      Set (Fin 4 → ℝ)), x = fun m => ε m * b (σ m)}

/-- **The real root vectors of `T` are elements of `I`.** -/
theorem isCI_of_mem_cohenTReal {x : Fin 4 → ℝ} (hx : x ∈ cohenTReal) :
    IsCI ⟨x 0, x 1, x 2, x 3⟩ := by
  obtain ⟨σ, hσ, ε, hε, b, hb, rfl⟩ := hx
  have hB : SgnCI (b 0) (b 1) (b 2) (b 3) := by
    refine sgnCI_of ?_
    rcases hb with rfl | rfl | rfl
    · refine ⟨σu, σu_mem_cohenI, ?_⟩; ext <;> simp [σu, qσ]
    · exact ⟨1, cohenI.one_mem, by ext <;> simp⟩
    · have := (show IsCI qω from ⟨ωu, ωu_mem_cohenI, rfl⟩).star.neg
      convert this using 1; ext <;> norm_num [qω]
  have hs := fun m => hε m
  rcases even_perm_cases σ hσ with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
    simp only [h0, h1, h2, h3]
  · exact hB _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.C _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.C.C _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.I _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.C.C.J _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.C.K _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.J _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.C.I _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.C.C.K _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.K _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.C.C.I _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
  · exact hB.C.J _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)


/-! ### Cohen's root lines -/

/-- The root lines of `T` in [Coh80, Table II]: the real vectors `cohenTReal`, and the vectors
`½(1, i^p, j^p, k^p)` and `½(1, (-i)^p, (-j)^p, (-k)^p)` for `p ∈ I`, where `x^p = p x p⁻¹`, in
Cohen's coordinates. -/
def cohenTLines : Set (Fin 4 → ℍ) :=
  {w | (∃ x ∈ cohenTReal, w = fun m => (x m : ℍ)) ∨ ∃ p ∈ cohenI,
    (w = fun m => half * ((p : ℍ) * qbasis m * star (p : ℍ))) ∨
      w = fun m => half * ((p : ℍ) * star (qbasis m) * star (p : ℍ))}

/-- The permutation of the coordinates in the frame used for `T`. -/
def tPi : Fin 4 → Fin 4 := ![0, 1, 3, 2]

/-- The unit `(1 + i)/√2`. -/
noncomputable def tU : ℍ := isq * (1 + qI)

theorem normSq_tU : normSq tU = 1 := normSq_isq_one_add isPureUnit_qI

theorem tU_mul_star : tU * star tU = 1 := by rw [self_mul_star, normSq_tU, Quaternion.coe_one]

theorem star_mul_tU : star tU * tU = 1 := by rw [star_mul_self, normSq_tU, Quaternion.coe_one]

/-- The monomial matrix of the change of frame for `T`. -/
noncomputable def tA : Fin 4 → Fin 4 → ℍ := fun j ν => if j = tPi ν then tU else 0

theorem coordChange_tA (w : Fin 4 → ℍ) : coordChange tA w = fun ν => w (tPi ν) * tU := by
  funext ν; simp [coordChange, tA]

theorem tA_row (j l : Fin 4) : ∑ ν, tA j ν * star (tA l ν) = if j = l then 1 else 0 := by
  fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_four, tA, tPi, tU_mul_star]

theorem tA_col (ν μ : Fin 4) : ∑ l, star (tA l μ) * tA l ν = if ν = μ then 1 else 0 := by
  fin_cases ν <;> fin_cases μ <;> simp [Fin.sum_univ_four, tA, tPi, star_mul_tU]

theorem qsj_qbasis_qsj (ν : Fin 4) : qsj * qbasis ν * qsj = -star (qbasis (tPi ν)) := by
  have h : qsj = -star qsj := by ext <;> simp [qsj]
  rw [show qsj * qbasis ν * qsj = -(qsj * qbasis ν * star qsj) by
    conv_lhs => rw [show qsj * qbasis ν * qsj = qsj * qbasis ν * (-star qsj) from by rw [← h]]
    noncomm_ring, conj_qsj]
  fin_cases ν <;> ext <;> simp [qbasis, tPi, qI, qJ, qK]

theorem qsj_star_qbasis_qsj (ν : Fin 4) : qsj * star (qbasis ν) * qsj = -qbasis (tPi ν) := by
  have h : qsj = -star qsj := by ext <;> simp [qsj]
  rw [show qsj * star (qbasis ν) * qsj = -(qsj * star (qbasis ν) * star qsj) by
    conv_lhs => rw [show qsj * star (qbasis ν) * qsj = qsj * star (qbasis ν) * (-star qsj) from
      by rw [← h]]
    noncomm_ring, conj_qsj]
  fin_cases ν <;> ext <;> simp [qbasis, tPi, qI, qJ, qK]

theorem qJ_star_qsj : qJ * star qsj = tU := by
  ext <;> simp [qJ, qsj, tU, isq, s2, qI, Quaternion.coe_mul_eq_smul, -Quaternion.coe_inv]

/-- The element `-(p̄ j)` of `I`. -/
noncomputable def tG (p : ℍˣ) : ℍˣ := -(p⁻¹ * ju)

theorem tG_mem {p : ℍˣ} (hp : p ∈ cohenI) : tG p ∈ cohenI :=
  cohenI.mul_mem (neg_one_mem_of iu_mem_cohenI) (cohenI.mul_mem (cohenI.inv_mem hp) ju_mem_cohenI)
    |> fun h => by simpa [tG] using h

theorem val_tG {p : ℍˣ} (hp : p ∈ cohenI) : (tG p : ℍ) = -(star (p : ℍ) * qJ) := by
  have hn : normSq (p : ℍ) = 1 := (show IsCI p from ⟨p, hp, rfl⟩).normSq
  simp only [tG, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val,
    inv_eq_star_of_normSq hn, val_ju]
  congr 1

theorem image_cohenT_p {p : ℍˣ} (hp : p ∈ cohenI) :
    coordChange tA (cconj fun m => half * ((p : ℍ) * qbasis m * star (p : ℍ))) =
      lsmul ((p : ℍ) * qsj) (pvec (qsj * tG p * star qsj)) := by
  rw [coordChange_tA]
  funext ν
  simp only [cconj, lsmul, pvec, val_tG hp, star_mul, star_star]
  have e := qsj_qbasis_qsj ν
  have hc : ∀ y : ℍ, ((1 / 2 : ℝ) : ℍ) * y = y * ((1 / 2 : ℝ) : ℍ) := fun y =>
    Quaternion.coe_commutes _ y
  rw [show half = ((1 / 2 : ℝ) : ℍ) from rfl, Quaternion.star_coe,
    ← hc ((p : ℍ) * (star (qbasis (tPi ν)) * star (p : ℍ))), ← mul_assoc ((p : ℍ) * qsj),
    ← hc ((p : ℍ) * qsj), mul_assoc ((1 / 2 : ℝ) : ℍ), mul_assoc ((1 / 2 : ℝ) : ℍ)]
  congr 1
  rw [show (p : ℍ) * qsj * (qbasis ν * (qsj * -(star (p : ℍ) * qJ) * star qsj)) =
    -((p : ℍ) * (qsj * qbasis ν * qsj) * star (p : ℍ) * (qJ * star qsj)) by noncomm_ring, e,
    qJ_star_qsj]
  noncomm_ring

theorem image_cohenT_i {p : ℍˣ} (hp : p ∈ cohenI) :
    coordChange tA (cconj fun m => half * ((p : ℍ) * star (qbasis m) * star (p : ℍ))) =
      lsmul ((p : ℍ) * qsj) (ivec (qsj * tG p * star qsj)) := by
  rw [coordChange_tA]
  funext ν
  simp only [cconj, lsmul, ivec, val_tG hp, star_mul, star_star]
  have e := qsj_star_qbasis_qsj ν
  have hc : ∀ y : ℍ, ((1 / 2 : ℝ) : ℍ) * y = y * ((1 / 2 : ℝ) : ℍ) := fun y =>
    Quaternion.coe_commutes _ y
  rw [show half = ((1 / 2 : ℝ) : ℍ) from rfl, Quaternion.star_coe,
    ← hc ((p : ℍ) * (qbasis (tPi ν) * star (p : ℍ))), ← mul_assoc ((p : ℍ) * qsj),
    ← hc ((p : ℍ) * qsj), mul_assoc ((1 / 2 : ℝ) : ℍ), mul_assoc ((1 / 2 : ℝ) : ℍ)]
  congr 1
  rw [show (p : ℍ) * qsj * (star (qbasis ν) * (qsj * -(star (p : ℍ) * qJ) * star qsj)) =
    -((p : ℍ) * (qsj * star (qbasis ν) * qsj) * star (p : ℍ) * (qJ * star qsj)) by noncomm_ring, e,
    qJ_star_qsj]
  noncomm_ring

theorem image_cohenT_real {x : Fin 4 → ℝ} :
    coordChange tA (cconj fun m => (x m : ℍ)) =
      lsmul tU (rv (qsj * star (⟨x 0, x 1, x 2, x 3⟩ : ℍ) * star qsj)) := by
  rw [coordChange_tA, conj_qsj]
  funext ν
  simp only [cconj, lsmul, rv, Quaternion.star_coe]
  rw [Quaternion.coe_commutes]
  congr 2
  fin_cases ν <;> simp [qcomp, tPi]


/-! ### The real vectors of `T` from the proper and improper ones -/

/-- The reflection of `pvec 1` in `ivec a` is `a · rv a`. -/
theorem crefl_ivec_pvec_one {a : ℍ} (ha : normSq a = 1) :
    crefl (ivec a) (pvec 1) = lsmul a (rv a) := by
  rw [normSq_def'] at ha
  funext μ
  fin_cases μ <;> ext <;>
    simp [crefl, cinner, ivec, pvec, rv, qcomp, qbasis, lsmul, Fin.sum_univ_four, qI, qJ, qK,
      Quaternion.coe_mul_eq_smul, two_mul, -Quaternion.coe_inv, -Quaternion.coe_div] <;>
    ring_nf <;>
    first
    | (linear_combination (1 / 2 : ℝ) * ha) | (linear_combination (-1 / 2 : ℝ) * ha)


/-- The proper and improper vectors of the elements of `I'`. -/
def tPB : Set (Fin 4 → ℍ) := {w | ∃ h ∈ icoT, w = pvec h ∨ w = ivec h}

theorem sum_normSq_tPB {w : Fin 4 → ℍ} (hw : w ∈ tPB) : ∑ i, normSq (w i) = 1 := by
  obtain ⟨h, hh, rfl | rfl⟩ := hw
  · rw [sum_normSq_pvec]; exact IsIco.normSq ⟨h, hh, rfl⟩
  · rw [sum_normSq_ivec]; exact IsIco.normSq ⟨h, hh, rfl⟩

theorem reflGen_tPB {w : Fin 4 → ℍ} (hw : w ∈ tSet) : ReflGen tPB w := by
  obtain ⟨q, hq, h, hh, rfl | rfl | rfl⟩ := hw
  · have hn : normSq (h : ℍ) = 1 := IsIco.normSq ⟨h, hh, rfl⟩
    have h1 : ReflGen tPB (crefl (ivec h) (pvec 1)) :=
      .refl (.base ⟨h, hh, Or.inr rfl⟩) (.base ⟨1, icoT.one_mem, Or.inl rfl⟩)
    rw [crefl_ivec_pvec_one hn] at h1
    have h2 := ReflGen.lsmul (star (h : ℍ)) (by rw [normSq_star, hn]) h1
    have e : (fun i => star (h : ℍ) * lsmul h (rv h) i) = rv h := by
      funext i; simp only [lsmul]; rw [← mul_assoc, star_mul_self, hn, Quaternion.coe_one, one_mul]
    rw [e] at h2
    exact ReflGen.lsmul q hq h2
  · exact ReflGen.lsmul q hq (.base ⟨h, hh, Or.inl rfl⟩)
  · exact ReflGen.lsmul q hq (.base ⟨h, hh, Or.inr rfl⟩)

theorem tPB_subset_unitHull_tSet : tPB ⊆ unitHull tSet := by
  rintro _ ⟨h, hh, rfl | rfl⟩
  · exact subset_unitHull _ ⟨1, map_one _, h, hh, Or.inr (Or.inl (by funext; simp [lsmul]))⟩
  · exact subset_unitHull _ ⟨1, map_one _, h, hh, Or.inr (Or.inr (by funext; simp [lsmul]))⟩

theorem normSq_p_qsj {p : ℍˣ} (hp : p ∈ cohenI) : normSq ((p : ℍ) * qsj) = 1 := by
  rw [map_mul, (show IsCI p from ⟨p, hp, rfl⟩).normSq, normSq_qsj, one_mul]

/-- **Cohen's root lines of `T` lie in `T`** in the new frame. -/
theorem cohenT_forward : coordChange tA '' (cconj '' cohenTLines) ⊆ tSet := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rcases hw with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl | rfl⟩
  · rw [image_cohenT_real]
    obtain ⟨g, hg, hgx⟩ := isCI_of_mem_cohenTReal hx
    have hn : normSq (g : ℍ) = 1 := (show IsCI g from ⟨g, hg, rfl⟩).normSq
    refine ⟨tU, normSq_tU, _, Subgroup.mem_map_of_mem _ (cohenI.inv_mem hg), Or.inl ?_⟩
    rw [val_conj_sju, Units.val_inv_eq_inv_val, inv_eq_star_of_normSq hn, hgx]
  · rw [image_cohenT_p hp]
    exact ⟨_, normSq_p_qsj hp, _, Subgroup.mem_map_of_mem _ (tG_mem hp),
      Or.inr (Or.inl (by rw [val_conj_sju]))⟩
  · rw [image_cohenT_i hp]
    exact ⟨_, normSq_p_qsj hp, _, Subgroup.mem_map_of_mem _ (tG_mem hp),
      Or.inr (Or.inr (by rw [val_conj_sju]))⟩

/-- The element `p = -(j g⁻¹)` of `I` with `tG p = g`. -/
theorem exists_tG {g : ℍˣ} (hg : g ∈ cohenI) : ∃ p ∈ cohenI, tG p = g :=
  ⟨-(ju * g⁻¹), by
    simpa using cohenI.mul_mem (neg_one_mem_of iu_mem_cohenI)
      (cohenI.mul_mem ju_mem_cohenI (cohenI.inv_mem hg)), by simp [tG, mul_assoc]⟩

theorem tPB_subset_image : tPB ⊆ unitHull (coordChange tA '' (cconj '' cohenTLines)) := by
  rintro _ ⟨h, hh, hw⟩
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hh
  obtain ⟨p, hp, rfl⟩ := exists_tG hg
  have hn := normSq_p_qsj hp
  have back : ∀ v : Fin 4 → ℍ, v = fun i => star ((p : ℍ) * qsj) * lsmul ((p : ℍ) * qsj) v i :=
    fun v => funext fun i => by
      simp only [lsmul]; rw [← mul_assoc, star_mul_self, hn, Quaternion.coe_one, one_mul]
  rcases hw with rfl | rfl
  · refine ⟨_, by rw [normSq_star, hn], _, ⟨_, ⟨_, Or.inr ⟨p, hp, Or.inl rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [image_cohenT_p hp, val_conj_sju]; exact back _
  · refine ⟨_, by rw [normSq_star, hn], _, ⟨_, ⟨_, Or.inr ⟨p, hp, Or.inr rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [image_cohenT_i hp, val_conj_sju]; exact back _

section GroupT

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **Cohen's `T`.** Let `f` be an orthonormal frame of four vectors spanning `V`. There is an
orthonormal frame `g` spanning `V` such that the reflections in the vectors with coordinates in
Cohen's root lines of `T` [Coh80, Table II] with respect to `f` generate the group of the
coordinate system `T` with respect to `g`. -/
theorem reflClosure_cohenT {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    ∃ g : Fin 4 → V, (∀ i j, J.qinner (g i) (g j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J g v = v) ∧
      reflClosure J (fcomb J f '' (cconj '' cohenTLines)) = reflClosure J (fcomb J g '' tSet) :=
  ⟨_, frameChange_orthonormal hf tA_col, frameChange_span tA_row hf hspan tA_col,
    reflClosure_eq_of_frameChange' tA_row hf hspan tA_col (fun _ hb => sum_normSq_tPB hb)
      (fun _ hw => reflGen_tPB hw) tPB_subset_unitHull_tSet
      (fun _ hw => reflGen_tPB (cohenT_forward hw)) tPB_subset_image⟩

end GroupT

end SymplecticReflectionGroup
