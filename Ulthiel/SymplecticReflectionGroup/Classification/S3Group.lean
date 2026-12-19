/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.HurwitzLattice

/-!
# The symplectic reflection group of the system `S₃`

The reflections in the vectors whose coordinates with respect to an orthonormal frame lie in the
coordinate system `S₃` of [Coh80, Table II] generate a symplectic reflection group
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_s3Set`). Up to units, the vectors of `S₃`
are `eᵢ`, `w (eₗ + u eₘ)` with `w = (1 + i)/2` and `u ∈ Q₈`, and `(1, β₁, β₂, β₃)/2` with
`βᵢ ∈ Q₈` and `β₃ β₁ β₂ = ±1`; twice their inner products are Hurwitz quaternions.

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the group of the
system `S₃` exists. The construction is our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-- `(1 + i)/2`. -/
noncomputable def wq : ℍ := ⟨1 / 2, 1 / 2, 0, 0⟩

/-- `w (eₗ + u eₘ)`. -/
noncomputable def pw (l m : Fin 4) (u : ℍ) : Fin 4 → ℍ := fun j => wq * cbasis l j + wq * u * cbasis m j

/-- The representatives of the lines of `S₃`. -/
def s3Base : Set (Fin 4 → ℍ) :=
  {w | (∃ i, w = cbasis i) ∨ (∃ l m u, l ≠ m ∧ u ∈ phQ8 ∧ w = pw l m u) ∨
    (∃ β : Fin 4 → ℍ, β 0 = 1 ∧ (∀ i, β i ∈ phQ8) ∧ β 3 * β 1 * β 2 ∈ phC2 ∧ w = dv β)}

/-! ### Arithmetic of `w` -/

theorem wq_eq : wq = ((1 / 2 : ℝ) : ℍ) * (1 + qI) := by
  rw [Quaternion.coe_mul_eq_smul]; ext <;> simp [wq, qI]

theorem normSq_wq : normSq wq = 1 / 2 := by simp only [wq, normSq_def']; norm_num

theorem isHurwitz_two_wq : IsHurwitz (2 * wq) := ⟨0, 1, 1, 0, 0, by
  rw [two_eq_coe, Quaternion.coe_mul_eq_smul]; ext <;> simp [wq]⟩

/-- `2 w z w̄` is the conjugate of `z` by `1 + i`. -/
theorem isHurwitz_two_wq_conj {z : ℍ} (hz : IsHurwitz z) : IsHurwitz (2 * (wq * z * star wq)) := by
  obtain ⟨e, a, b, c, d, rfl⟩ := hz
  refine ⟨e, a, b, -d - e, c, ?_⟩
  rw [two_eq_coe, Quaternion.coe_mul_eq_smul]
  ext <;> simp [wq] <;> ring

theorem isHurwitz_wq_add {x y : ℍ} (hx : x ∈ phQ8) (hy : y ∈ phQ8) : IsHurwitz (wq * (x + y)) := by
  have hi : qI ∈ phQ8 := by simp [phQ8]
  have hix := mul_mem_phQ8 hi hx
  have hiy := mul_mem_phQ8 hi hy
  have := isHurwitz_half_sum' hx hix hy hiy ?_
  · convert this using 1; rw [wq_eq]; noncomm_ring
  -- `(x-1) + (ix-1) + (y-1) + (iy-1) ≡ 2((x-1) + (y-1) + (i-1)) ≡ 0`
  have h1 := hCong_mul_sub_one hi hx
  have h2 := hCong_mul_sub_one hi hy
  have := ((hCong_refl (x - 1)).add h1).add ((hCong_refl (y - 1)).add h2)
  refine (by convert this using 1; noncomm_ring : HCong _ _).trans ?_
  have hz := hCong_two_mul_zero (((isHurwitz_sub_one hx).add (isHurwitz_sub_one hy)).add
    (isHurwitz_sub_one hi))
  convert hz using 1; noncomm_ring

/-! ### Coordinates and norms -/

theorem pw_apply (l m : Fin 4) (u : ℍ) (j : Fin 4) :
    pw l m u j = (if j = l then wq else 0) + (if j = m then wq * u else 0) := by
  simp [pw, cbasis]

theorem cinner_pw_right (c : Fin 4 → ℍ) (l m : Fin 4) (u : ℍ) :
    cinner c (pw l m u) = wq * star (c l) + wq * u * star (c m) := by
  simp only [cinner, pw_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem cinner_dv_dv (β β' : Fin 4 → ℍ) :
    2 * cinner (dv β) (dv β') = ((1 / 2 : ℝ) : ℍ) * ∑ j, β' j * star (β j) := by
  simp only [cinner, dv, Quaternion.coe_mul_eq_smul, smul_mul_assoc, smul_smul, Finset.smul_sum,
    two_eq_coe]
  norm_num

theorem sum_normSq_s3Base {w : Fin 4 → ℍ} (hw : w ∈ s3Base) : ∑ i, normSq (w i) = 1 := by
  rcases hw with ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, -, hβ, -, rfl⟩
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [cbasis, hj]) (by simp)]; simp [cbasis]
  · have : ∀ j, normSq (pw l m u j) = (if j = l then 1 / 2 else 0) + (if j = m then 1 / 2 else 0) := by
      intro j
      rw [pw_apply]
      by_cases hl : j = l <;> by_cases hm : j = m
      · exact absurd (hl.symm.trans hm) hlm
      · rw [hl]; simp [hlm, normSq_wq]
      · rw [hm]; simp [hlm.symm, normSq_wq, normSq_of_mem_phQ8 hu]
      · simp [hl, hm]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  · simp only [dv, map_mul, normSq_coe, normSq_of_mem_phQ8 (hβ _), Fin.sum_univ_four]; norm_num

/-- Twice the coordinates of the representatives are Hurwitz quaternions. -/
theorem isHurwitz_two_mul_coord {w : Fin 4 → ℍ} (hw : w ∈ s3Base) (j : Fin 4) :
    IsHurwitz (2 * w j) := by
  have h2 : IsHurwitz (2 : ℍ) := by
    have := isHurwitz_one.add isHurwitz_one; rwa [one_add_one_eq_two] at this
  rcases hw with ⟨i, rfl⟩ | ⟨l, m, u, -, hu, rfl⟩ | ⟨β, -, hβ, -, rfl⟩
  · by_cases h : j = i <;> simp [cbasis, h, h2, isHurwitz_zero]
  · rw [pw_apply, mul_add]
    refine IsHurwitz.add ?_ ?_
    · split_ifs
      · exact isHurwitz_two_wq
      · rw [mul_zero]; exact isHurwitz_zero
    · split_ifs
      · rw [← mul_assoc]; exact isHurwitz_two_wq.mul (isHurwitz_of_mem_phQ8 hu)
      · rw [mul_zero]; exact isHurwitz_zero
  · simp only [dv, ← mul_assoc]
    rw [two_eq_coe, ← Quaternion.coe_mul]; norm_num
    exact isHurwitz_of_mem_phQ8 (hβ j)

/-! ### Integrality -/

theorem isHurwitz_two_wq_mul_star_pw {x : ℍ} (hx : IsHurwitz x) (l m : Fin 4) {u : ℍ}
    (hu : u ∈ phQ8) (j : Fin 4) : IsHurwitz (2 * (wq * x * star (pw l m u j))) := by
  rw [pw_apply, star_add, mul_add, mul_add]
  refine IsHurwitz.add ?_ ?_
  · split_ifs
    · exact isHurwitz_two_wq_conj hx
    · rw [star_zero, mul_zero, mul_zero]; exact isHurwitz_zero
  · split_ifs
    · rw [star_mul, show wq * x * (star u * star wq) = wq * (x * star u) * star wq by noncomm_ring]
      exact isHurwitz_two_wq_conj (hx.mul (isHurwitz_of_mem_phQ8 (star_mem_phQ8 hu)))
    · rw [star_zero, mul_zero, mul_zero]; exact isHurwitz_zero

theorem isHurwitz_pw_pw {l m l' m' : Fin 4} {u u' : ℍ} (hu : u ∈ phQ8) (hu' : u' ∈ phQ8) :
    IsHurwitz (2 * cinner (pw l' m' u') (pw l m u)) := by
  rw [cinner_pw_right, mul_add]
  have h1 := isHurwitz_two_wq_mul_star_pw (x := 1) isHurwitz_one l' m' hu' l
  rw [mul_one] at h1
  exact h1.add (isHurwitz_two_wq_mul_star_pw (isHurwitz_of_mem_phQ8 hu) l' m' hu' m)


theorem isHurwitz_dv_pw {l m : Fin 4} {u : ℍ} (hu : u ∈ phQ8) {β : Fin 4 → ℍ}
    (hβ : ∀ i, β i ∈ phQ8) : IsHurwitz (2 * cinner (dv β) (pw l m u)) := by
  rw [cinner_pw_right]
  have e : 2 * (wq * star (dv β l) + wq * u * star (dv β m)) =
      wq * (star (β l) + u * star (β m)) := by
    simp only [dv, two_eq_coe, Quaternion.coe_mul_eq_smul, mul_add]
    norm_num
    rw [smul_smul, smul_smul]; norm_num; noncomm_ring
  rw [e]
  exact isHurwitz_wq_add (star_mem_phQ8 (hβ l)) (mul_mem_phQ8 hu (star_mem_phQ8 (hβ m)))

/-- `β₁ + β₂ + β₃ ≡ 3` modulo `2` if `β₃ β₁ β₂ = ±1`. -/
theorem hCong_beta {β : Fin 4 → ℍ} (hβ : ∀ i, β i ∈ phQ8) (h : β 3 * β 1 * β 2 ∈ phC2) :
    HCong ((β 1 - 1) + (β 2 - 1) + (β 3 - 1)) 0 := by
  have h1 := hCong_mul_sub_one (mul_mem_phQ8 (hβ 3) (hβ 1)) (hβ 2)
  have h2 := hCong_mul_sub_one (hβ 3) (hβ 1)
  have h3 := (h1.trans (h2.add (hCong_refl _))).symm.trans (hCong_sub_one_of_mem_phC2 h)
  convert h3 using 1; noncomm_ring

theorem isHurwitz_dv_dv {β β' : Fin 4 → ℍ} (hβ0 : β 0 = 1) (hβ : ∀ i, β i ∈ phQ8)
    (h : β 3 * β 1 * β 2 ∈ phC2) (hβ0' : β' 0 = 1) (hβ' : ∀ i, β' i ∈ phQ8)
    (h' : β' 3 * β' 1 * β' 2 ∈ phC2) : IsHurwitz (2 * cinner (dv β) (dv β')) := by
  rw [cinner_dv_dv, Fin.sum_univ_four]
  have hx : ∀ j, β' j * star (β j) ∈ phQ8 := fun j => mul_mem_phQ8 (hβ' j) (star_mem_phQ8 (hβ j))
  refine isHurwitz_half_sum' (hx 0) (hx 1) (hx 2) (hx 3) ?_
  have hj : ∀ j, HCong (β' j * star (β j) - 1) ((β' j - 1) + (β j - 1)) := fun j =>
    (hCong_mul_sub_one (hβ' j) (star_mem_phQ8 (hβ j))).trans
      ((hCong_refl _).add (hCong_star_sub_one (hβ j)))
  have h0 : β' 0 * star (β 0) - 1 = 0 := by rw [hβ0, hβ0', star_one, mul_one, sub_self]
  rw [h0, zero_add]
  have := ((hj 1).add (hj 2)).add (hj 3)
  refine this.trans ?_
  have := (hCong_beta hβ' h').add (hCong_beta hβ h)
  rw [add_zero] at this
  convert this using 1; noncomm_ring

theorem cinner_cbasis_right4 (c : Fin 4 → ℍ) (i : Fin 4) : cinner c (cbasis i) = star (c i) := by
  rw [cinner_comm, cinner_cbasis]

/-- **Integrality of `S₃`.** Twice the inner products of the representatives of `S₃` are Hurwitz
quaternions. -/
theorem isHurwitz_s3Base {a c : Fin 4 → ℍ} (ha : a ∈ s3Base) (hc : c ∈ s3Base) :
    IsHurwitz (2 * cinner c a) := by
  rcases hc with ⟨i, rfl⟩ | hc
  · rw [cinner_cbasis]; exact isHurwitz_two_mul_coord ha i
  rcases ha with ⟨i, rfl⟩ | ⟨l, m, u, -, hu, rfl⟩ | ⟨β', hβ0', hβ', h', rfl⟩
  · rw [cinner_cbasis_right4]; exact isHurwitz_two_star (isHurwitz_two_mul_coord (Or.inr hc) i)
  · rcases hc with ⟨l', m', u', -, hu', rfl⟩ | ⟨β, -, hβ, -, rfl⟩
    · exact isHurwitz_pw_pw hu hu'
    · exact isHurwitz_dv_pw hu hβ
  · rcases hc with ⟨l', m', u', -, hu', rfl⟩ | ⟨β, hβ0, hβ, h, rfl⟩
    · rw [cinner_comm]; exact isHurwitz_two_star (isHurwitz_dv_pw hu' hβ')
    · exact isHurwitz_dv_dv hβ0 hβ h hβ0' hβ' h'


/-! ### The group -/

theorem exists_unit_mem_s3Base {w : Fin 4 → ℍ} (hw : w ∈ s3Set) :
    ∃ r : ℍ, normSq r = 1 ∧ (fun j => r * w j) ∈ s3Base := by
  obtain ⟨q, hq, hw⟩ := hw
  have hqq : star q * q = 1 := by rw [star_mul_self, hq, Quaternion.coe_one]
  have hs2 : (0 : ℝ) ≤ 2 := by norm_num
  rcases hw with ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, hβ0, hβ, h, rfl⟩
  · refine ⟨star q, by rw [normSq_star, hq], Or.inl ⟨i, funext fun j => ?_⟩⟩
    rw [← mul_assoc, hqq, one_mul]
  · set s : ℍ := ((Real.sqrt 2 : ℝ) : ℍ) * wq
    have hs : normSq s = 1 := by
      rw [map_mul, normSq_coe, normSq_wq, Real.sq_sqrt hs2]; norm_num
    have hsi : s * isq = wq := by
      rw [isq, mul_assoc, ← (Quaternion.coe_commute _ wq).eq, ← mul_assoc, ← Quaternion.coe_mul,
        mul_inv_cancel₀ (by positivity), Quaternion.coe_one, one_mul]
    refine ⟨s * star q, by rw [map_mul, normSq_star, hq, hs, one_mul],
      Or.inr (Or.inl ⟨l, m, u, hlm, hu, funext fun j => ?_⟩)⟩
    rw [show s * star q * (q * pv l m u j) = s * pv l m u j by
      rw [mul_assoc, ← mul_assoc (star q), hqq, one_mul]]
    simp only [pv, pw, mul_add, ← mul_assoc, hsi]
  · refine ⟨star q, by rw [normSq_star, hq], Or.inr (Or.inr ⟨β, hβ0, hβ, h, funext fun j => ?_⟩)⟩
    rw [← mul_assoc, hqq, one_mul]

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **The group of `S₃`.** Let `f` be an orthonormal frame of four vectors spanning `V`. The
reflections in the vectors with coordinates in the system `S₃` of [Coh80, Table II] generate a
symplectic reflection group, and these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_s3Set {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' s3Set)) ∧
      fcomb J f '' s3Set ⊆ roots2 J (reflClosure J (fcomb J f '' s3Set)) :=
  isSymplecticReflectionGroup_of_integral (O := hurwitzRing) hf hspan (finite_hurwitzRing 4)
    (p := qbasis 2) (isHurwitz_qbasis 2) (by simp [qbasis, qJ, QuaternionicStructure.snd, Complex.ext_iff])
    (normSq_qb 2) (fun i => Or.inl ⟨i, rfl⟩) (fun _ hb => sum_normSq_s3Base hb)
    (fun _ ha _ hc => isHurwitz_s3Base ha hc) fun _ hw => by
      obtain ⟨q, hq, h⟩ := exists_unit_mem_s3Base hw; exact ReflGen.of_lsmul_mem hq h

end Group

end SymplecticReflectionGroup
