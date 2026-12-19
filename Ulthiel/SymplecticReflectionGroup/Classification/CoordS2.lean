/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordFour

/-!
# Coordinate systems with four coordinates: the phase group `{±1}`

Let `S ⊆ ℍ⁴` be a coordinate system whose phases are `±1`, and let `x = β/2 ∈ S` with `β₀ = 1`
and unit `βᵢ`. The real parts `Re (β̄ₗ βₘ)` lie in `{0, ±1}`, and `β̄ₗ βₘ = ±1` when the real part
is `±1`. With the complementary pair rule this leaves three types
(`SymplecticReflectionGroup.IsCoordSystem.type_cases`): all `βᵢ = ±1`; one `βₘ = ±1` and
`βₚ = ±βₙ` purely imaginary for the other two indices; or `Re (β̄ₗ βₘ) = 0` for all `l ≠ m`.

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

theorem exists_third_four {l m : Fin 4} (hl : l ≠ 0) (hm : m ≠ 0) (hlm : l ≠ m) :
    ∃ q : Fin 4, q ≠ 0 ∧ q ≠ l ∧ q ≠ m := by
  fin_cases l <;> fin_cases m <;> simp at hl hm hlm ⊢ <;>
    first | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩

theorem mem_phC2_iff {u : ℍ} : u ∈ phC2 ↔ u = 1 ∨ u = -1 := Iff.rfl

theorem re_of_mem_phC2 {u : ℍ} (hu : u ∈ phC2) : u.re = 1 ∨ u.re = -1 := by
  rcases hu with rfl | rfl <;> simp

theorem comp_cases {t : ℝ} (h1 : IsAngle ((1 + t) / 4)) (h2 : IsAngle ((1 - t) / 4)) :
    t = 0 ∨ t = 1 ∨ t = -1 := by
  have := quarter_pm_cases (t := t / 4) (by convert h1 using 1; ring) (by convert h2 using 1; ring)
  rcases this with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- A pure unit whose coordinates lie in `{0, ±1}` is `±i`, `±j` or `±k`. -/
theorem eq_axis {b : ℍ} (hb0 : b.re = 0) (hb : normSq b = 1)
    (h1 : b.imI = 0 ∨ b.imI = 1 ∨ b.imI = -1) (h2 : b.imJ = 0 ∨ b.imJ = 1 ∨ b.imJ = -1)
    (h3 : b.imK = 0 ∨ b.imK = 1 ∨ b.imK = -1) :
    b = qI ∨ b = -qI ∨ b = qJ ∨ b = -qJ ∨ b = qK ∨ b = -qK := by
  rw [normSq_def', hb0] at hb
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    rw [h1, h2, h3] at hb <;> norm_num at hb <;>
    simp [Quaternion.ext_iff, qI, qJ, qK, hb0, h1, h2, h3]

/-! ### Orthonormal pure units -/

theorem conj_mul_conj {c : ℍ} (hc : normSq c = 1) (x y : ℍ) :
    c * x * star c * (c * y * star c) = c * (x * y) * star c := by
  have : star c * c = 1 := by rw [star_mul_self, hc, coe_one]
  calc c * x * star c * (c * y * star c) = c * x * (star c * c) * y * star c := by noncomm_ring
    _ = _ := by rw [this, mul_one, mul_assoc c x y]

theorem re_conj_unit {c : ℍ} (hc : normSq c = 1) (x : ℍ) : (c * x * star c).re = x.re := by
  rw [re_mul_comm_q, ← mul_assoc, star_mul_self, hc, coe_one, one_mul]

theorem normSq_conj {c : ℍ} (hc : normSq c = 1) (x : ℍ) : normSq (c * x * star c) = normSq x := by
  rw [map_mul, map_mul, normSq_star, hc, one_mul, mul_one]

/-- Conjugating one pure unit to `i`. -/
theorem exists_conj_qI {a : ℍ} (ha0 : a.re = 0) (ha : normSq a = 1) :
    ∃ c : ℍ, normSq c = 1 ∧ c * a * star c = qI := by
  by_cases hne : qI = -a
  · refine ⟨qJ, by simp [normSq_def', qJ], ?_⟩
    rw [show a = -qI by rw [hne, neg_neg]]
    ext <;> simp [qI, qJ]
  · obtain ⟨r, hr, hc⟩ := exists_conj ha0 (by simp [qI]) ha (by simp [normSq_def', qI]) hne
    exact ⟨star ((r : ℍ) * (1 - a * qI)), by rw [normSq_star, hr], by rw [star_star]; exact hc⟩

/-- **Orthonormal pure units.** Two orthogonal pure units are conjugate to `i, j`. -/
theorem exists_conj_qI_qJ {a b : ℍ} (ha0 : a.re = 0) (hb0 : b.re = 0) (ha : normSq a = 1)
    (hb : normSq b = 1) (hab : (a * b).re = 0) :
    ∃ c : ℍ, normSq c = 1 ∧ c * a * star c = qI ∧ c * b * star c = qJ := by
  obtain ⟨c1, hc1, h1⟩ := exists_conj_qI ha0 ha
  set b1 := c1 * b * star c1
  have hb10 : b1.re = 0 := by rw [re_conj_unit hc1, hb0]
  have hb1 : normSq b1 = 1 := by rw [normSq_conj hc1, hb]
  have hb1I : b1.imI = 0 := by
    have : (qI * b1).re = 0 := by rw [← h1, conj_mul_conj hc1, re_conj_unit hc1, hab]
    simpa [qI] using this
  suffices ∃ c2 : ℍ, normSq c2 = 1 ∧ c2 * qI * star c2 = qI ∧ c2 * b1 * star c2 = qJ by
    obtain ⟨c2, hc2, h2, h3⟩ := this
    refine ⟨c2 * c1, by rw [map_mul, hc2, hc1, one_mul], ?_, ?_⟩
    · rw [star_mul, show c2 * c1 * a * (star c1 * star c2) = c2 * (c1 * a * star c1) * star c2
        by noncomm_ring, h1, h2]
    · rw [star_mul, show c2 * c1 * b * (star c1 * star c2) = c2 * (c1 * b * star c1) * star c2
        by noncomm_ring, h3]
  by_cases hne : qJ = -b1
  · refine ⟨qI, by simp [normSq_def', qI], by ext <;> simp [qI], ?_⟩
    rw [show b1 = -qJ by rw [hne, neg_neg]]
    ext <;> simp [qI, qJ]
  · obtain ⟨r, hr, hc⟩ := exists_conj hb10 (by simp [qJ]) hb1 (by simp [normSq_def', qJ]) hne
    set c' := (r : ℍ) * (1 - b1 * qJ)
    have hcomm : qI * c' = c' * qI := by
      ext <;> simp [c', qI, qJ, hb10, hb1I]
    refine ⟨star c', by rw [normSq_star, hr], ?_, by rw [star_star]; exact hc⟩
    rw [star_star, mul_assoc, hcomm, ← mul_assoc, star_mul_self, hr, coe_one, one_mul]

/-- A pure unit orthogonal to `i` and `j` is `±k`. -/
theorem eq_pm_qK {w : ℍ} (hw0 : w.re = 0) (hw : normSq w = 1) (hI : (qI * w).re = 0)
    (hJ : (qJ * w).re = 0) : w = qK ∨ w = -qK := by
  simp [qI, qJ] at hI hJ
  rw [normSq_def', hw0, hI, hJ] at hw
  have : w.imK = 1 ∨ w.imK = -1 := by
    have h : (w.imK - 1) * (w.imK + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · left; ext <;> simp [qK, hw0, hI, hJ, h]
  · right; ext <;> simp [qK, hw0, hI, hJ, h]

variable {S : Set (Fin 4 → ℍ)} (hS : IsCoordSystem 4 S)
include hS

/-- With phases `±1`, `Re (β̄ₗ βₘ) ∈ {0, ±1}`. -/
theorem IsCoordSystem.re_star_mul {β : Fin 4 → ℍ} (hβ : ∀ i, normSq (β i) = 1) (h : dv β ∈ S)
    {l m : Fin 4} (hlm : l ≠ m) :
    (star (β l) * β m).re = 0 ∨ (star (β l) * β m).re = 1 ∨ (star (β l) * β m).re = -1 := by
  simpa using hS.re_phi hβ h hlm hS.isPhase_one

omit hS in
/-- A real part `±1` of `β̄ₗ βₘ` makes `β̄ₗ βₘ = ±1`. -/
theorem star_mul_mem_phC2 {a b : ℍ} (ha : normSq a = 1) (hb : normSq b = 1)
    (h : (star a * b).re = 1 ∨ (star a * b).re = -1) : star a * b ∈ phC2 :=
  eq_pm_one_of_re (by rw [map_mul, normSq_star, ha, hb, one_mul]) h

/-- **The three types.** -/
theorem IsCoordSystem.type_cases (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) {β : Fin 4 → ℍ}
    (hβ : ∀ i, normSq (β i) = 1) (hβ0 : β 0 = 1) (h : dv β ∈ S) :
    (∀ i, β i ∈ phC2) ∨
    (∃ m n p : Fin 4, m ≠ n ∧ m ≠ p ∧ n ≠ p ∧ (0 : Fin 4) ≠ m ∧ (0 : Fin 4) ≠ n ∧
      (0 : Fin 4) ≠ p ∧ β m ∈ phC2 ∧ (β n).re = 0 ∧ star (β n) * β p ∈ phC2) ∨
    (∀ l m, l ≠ m → (star (β l) * β m).re = 0) := by
  have hβ0' : ∀ i, star (β 0) * β i = β i := fun i => by rw [hβ0, star_one, one_mul]
  have hun : ∀ i, β i * star (β i) = 1 := fun i => by rw [self_mul_star, hβ, coe_one]
  by_cases hA : ∃ m, m ≠ 0 ∧ ((β m).re = 1 ∨ (β m).re = -1)
  · obtain ⟨m, hm0, hmr⟩ := hA
    have hm : β m ∈ phC2 := by
      have := star_mul_mem_phC2 (hβ 0) (hβ m) (by rw [hβ0']; exact hmr)
      rwa [hβ0'] at this
    obtain ⟨n, p, hnp, h0n, h0p, hmn, hmp⟩ := exists_others hm0
    have hc := (hP _).mp (hS.complement hβ h hm0.symm h0n h0p hmn hmp hnp
      ((hP _).mpr (by rw [hβ0']; exact hm)))
    have hnr := hS.re_star_mul hβ h h0n
    rw [hβ0'] at hnr
    rcases hnr with hnr | hnr | hnr
    · exact Or.inr (Or.inl ⟨m, n, p, hmn, hmp, hnp, hm0.symm, h0n, h0p, hm, hnr, hc⟩)
    all_goals
      left
      have hn : β n ∈ phC2 := by
        have := star_mul_mem_phC2 (hβ 0) (hβ n) (by rw [hβ0']; tauto)
        rwa [hβ0'] at this
      have hp : β p ∈ phC2 := by
        have : β p = β n * (star (β n) * β p) := by rw [← mul_assoc, hun, one_mul]
        have hc2 : star (β n) * β p = 1 ∨ star (β n) * β p = -1 := hc
        have hn2 : β n = 1 ∨ β n = -1 := hn
        rw [this]
        rcases hc2 with hc2 | hc2 <;> rw [hc2] <;> rcases hn2 with hn2 | hn2 <;> rw [hn2] <;>
          simp [phC2]
      intro i
      rcases cover_fin4 hm0.symm h0n h0p hmn hmp hnp i with rfl | rfl | rfl | rfl
      · rw [hβ0]; simp [phC2]
      · exact hm
      · exact hn
      · exact hp
  · push Not at hA
    have hre : ∀ m, m ≠ 0 → (β m).re = 0 := fun m hm => by
      have := hS.re_star_mul hβ h (Ne.symm hm)
      rw [hβ0'] at this
      rcases this with h' | h' | h'
      · exact h'
      · exact absurd h' (hA m hm).1
      · exact absurd h' (hA m hm).2
    refine Or.inr (Or.inr fun l m hlm => ?_)
    by_cases hl : l = 0
    · subst hl; rw [hβ0']; exact hre m (Ne.symm hlm)
    by_cases hm : m = 0
    · subst hm; rw [hβ0, mul_one, Quaternion.re_star]; exact hre l hl
    rcases hS.re_star_mul hβ h hlm with h' | h' | h'
    · exact h'
    all_goals
      exfalso
      obtain ⟨q, hq0, hql, hqm⟩ := exists_third_four hl hm hlm
      have hph := (hP _).mpr (star_mul_mem_phC2 (hβ l) (hβ m) (by tauto))
      have hc := (hP _).mp (hS.complement hβ h hlm hl (Ne.symm hql) hm (Ne.symm hqm)
        (Ne.symm hq0) hph)
      rw [hβ0'] at hc
      rcases re_of_mem_phC2 hc with h'' | h'' <;> rw [hre q hq0] at h'' <;> norm_num at h''

omit hS in
theorem dv_flip (β : Fin 4 → ℍ) (T : Finset (Fin 4)) :
    (fun i => if i ∈ T then -dv β i else dv β i) = dv fun i => if i ∈ T then -β i else β i := by
  funext i; simp only [dv]; split_ifs <;> simp

omit hS in
theorem dv_eq_zero_iff {β : Fin 4 → ℍ} {i : Fin 4} : dv β i = 0 ↔ β i = 0 := by
  rw [dv, mul_eq_zero, or_iff_right]
  intro h; have := congrArg QuaternionAlgebra.re h; rw [Quaternion.re_coe] at this; norm_num at this

/-- The reflection of `dv γ` in `dv β` when `⟨dv β, dv γ⟩ = 1/2`. -/
theorem IsCoordSystem.dv_sub_mem {β γ : Fin 4 → ℍ} (hx : dv β ∈ S) (hy : dv γ ∈ S)
    (hc : cinner β γ = 2) : dv (fun i => γ i - β i) ∈ S := by
  have := hS.refl_mem _ hx _ hy
  convert this using 1
  funext i
  rw [cinner_dv, hc]
  simp only [dv, two_coe, coe_mul_eq_smul, smul_mul_assoc, smul_smul, mul_sub]
  rw [← coe_mul_eq_smul, ← coe_mul_eq_smul, ← coe_mul_eq_smul]
  norm_num

/-- Changing signs of coordinates of `dv β ∈ S` stays in `S`. -/
theorem IsCoordSystem.dv_mem_of_pm {β β' : Fin 4 → ℍ} (h : dv β ∈ S)
    (hs : ∀ i, β' i = β i ∨ β' i = -β i) : dv β' ∈ S := by
  classical
  have := hS.flip_mem h (Finset.univ.filter fun i => β' i ≠ β i)
  rw [dv_flip] at this
  convert this using 2
  funext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hi
  · exact (hs i).resolve_left hi
  · exact not_not.mp hi

/-- **Differences with two nonzero coordinates.** If `dv β, dv γ ∈ S` with `⟨β, γ⟩ = 2`, and
`δ = γ - β` has exactly the two nonzero coordinates `δₗ, δₘ` with `Re (δ̄ₗ δₘ) = 0`, the phases
are not `±1`. -/
theorem IsCoordSystem.false_of_sub (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) {β γ : Fin 4 → ℍ}
    (hx : dv β ∈ S) (hy : dv γ ∈ S) (hc : cinner β γ = 2) {l m : Fin 4} (hlm : l ≠ m)
    (hl : γ l - β l ≠ 0) (hm : γ m - β m ≠ 0) (hrest : ∀ i, i ≠ l → i ≠ m → γ i - β i = 0)
    (hre : (star (γ l - β l) * (γ m - β m)).re = 0) : False := by
  have hz := hS.dv_sub_mem hx hy hc
  set δ : Fin 4 → ℍ := fun i => γ i - β i
  have hrest' : ∀ i, i ≠ l → i ≠ m → dv δ i = 0 := fun i h1 h2 =>
    dv_eq_zero_iff.mpr (hrest i h1 h2)
  have hhalf : normSq (dv δ l) = 1 / 2 := by
    rcases hS.support _ hz with hfull | ⟨a, ha, ha0⟩ | ⟨a, a', haa, ha, ha', ha0⟩
    · obtain ⟨q, hql, hqm⟩ : ∃ q : Fin 4, q ≠ l ∧ q ≠ m := by
        fin_cases l <;> fin_cases m <;> simp at hlm ⊢ <;>
          first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      exact absurd (hrest' q hql hqm) (hfull q)
    · exfalso
      by_cases hal : a = l
      · subst hal; exact hm (dv_eq_zero_iff.mp (ha0 m (Ne.symm hlm)))
      · exact hl (dv_eq_zero_iff.mp (ha0 l (Ne.symm hal)))
    · by_cases hla : l = a
      · rw [hla]; exact ha
      by_cases hla' : l = a'
      · rw [hla']; exact ha'
      exact absurd (dv_eq_zero_iff.mp (ha0 l hla hla')) hl
  have hph := (hP _).mp (hS.isPhase_of_pair hz hlm hhalf hrest')
  have e : (2 * star (dv δ l) * dv δ m).re = (star (δ l) * δ m).re / 2 := by
    simp only [dv, two_coe, coe_mul_eq_smul,
      smul_mul_assoc, mul_smul_comm, Quaternion.re_smul,
      Quaternion.star_smul, smul_eq_mul, smul_smul]
    ring
  have hre' : (star (δ l) * δ m).re = 0 := hre
  rcases re_of_mem_phC2 hph with h' | h' <;> rw [e, hre'] at h' <;> norm_num at h'

/-- **Two-pair roots with the same pairing have the same axis.** If `(1, 1, b, b)/2` and
`(1, 1, b', b')/2` (at the indices `0, m, n, p`) lie in `S`, then `b' = ±b`: otherwise
`(1, 1, b', b')/2 − (1, 1, b, −b)/2 = (0, 0, b' − b, b' + b)/2` is a root with two nonzero
coordinates whose phase has real part `0`. -/
theorem IsCoordSystem.axis_eq (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) {m n p : Fin 4} (hmn : m ≠ n)
    (hmp : m ≠ p) (hnp : n ≠ p) (h0m : (0 : Fin 4) ≠ m) (h0n : (0 : Fin 4) ≠ n)
    (h0p : (0 : Fin 4) ≠ p) {β γ : Fin 4 → ℍ} (hx : dv β ∈ S) (hy : dv γ ∈ S)
    (hβ0 : β 0 = 1) (hγ0 : γ 0 = 1) (hβm : β m = 1) (hγm : γ m = 1) (hβp : β p = β n)
    (hγp : γ p = γ n) (hb : normSq (β n) = 1) (hb' : normSq (γ n) = 1) :
    γ n = β n ∨ γ n = -β n := by
  set b := β n
  set b' := γ n
  have hx' := hS.flip_mem hx {p}
  rw [dv_flip] at hx'
  set β' : Fin 4 → ℍ := fun i => if i ∈ ({p} : Finset (Fin 4)) then -β i else β i
  have hc : cinner β' γ = 2 := by
    simp only [cinner]
    rw [sum_fin4 h0m h0n h0p hmn hmp hnp]
    simp only [β', Finset.mem_singleton, h0p, hmp, hnp, ↓reduceIte, hβ0, hγ0, hβm, hγm, hβp,
      hγp, star_one, mul_one, star_neg, mul_neg]
    rw [add_neg_cancel_right]; norm_num
  by_contra hne
  push Not at hne
  have e0 : γ 0 - β' 0 = 0 := by simp [β', h0p, hβ0, hγ0]
  have em : γ m - β' m = 0 := by simp [β', hmp, hβm, hγm]
  have en : γ n - β' n = b' - b := by simp [β', hnp, b, b']
  have ep : γ p - β' p = b' + b := by simp [β', hβp, hγp, b, b']
  refine hS.false_of_sub hP hx' hy hc hnp (by rw [en]; exact sub_ne_zero.mpr hne.1)
    (by rw [ep]; intro h; exact hne.2 (eq_neg_of_add_eq_zero_left h)) (fun i hin hip => ?_) ?_
  · rcases cover_fin4 h0m h0n h0p hmn hmp hnp i with rfl | rfl | rfl | rfl
    · exact e0
    · exact em
    · exact absurd rfl hin
    · exact absurd rfl hip
  · rw [en, ep, star_sub, sub_mul, mul_add, mul_add, Quaternion.re_sub, Quaternion.re_add,
      Quaternion.re_add, star_mul_self, star_mul_self, hb, hb']
    have h3 : (star b' * b).re = (star b * b').re := by
      rw [← Quaternion.re_star, star_mul, star_star]
    rw [h3]; simp; ring

/-- The angle between two vectors `dv γ, dv β ∈ S`. -/
theorem IsCoordSystem.isAngle_dv {β γ : Fin 4 → ℍ} (hx : dv γ ∈ S) (hy : dv β ∈ S) :
    IsAngle (normSq (cinner γ β) / 16) := by
  have := hS.angle _ hx _ hy
  rw [cinner_dv, map_mul, normSq_coe] at this
  convert this using 1; ring

/-- `(1, i, j, k)/2` and `(1, 1, b, b)/2` (`b` a pure unit) are never both roots. -/
theorem IsCoordSystem.false_of_twoPair (hP : ∀ u, IsPhase S u ↔ u ∈ phC2)
    (hx0 : dv ![1, qI, qJ, qK] ∈ S) {b : ℍ} (hb0 : b.re = 0) (hb : normSq b = 1)
    (hx : dv ![1, 1, b, b] ∈ S) : False := by
  have hb' := hb
  rw [normSq_def', hb0] at hb'
  have pm : ∀ {β β' : Fin 4 → ℍ}, dv β ∈ S → (∀ i, β' i = β i ∨ β' i = -β i) → dv β' ∈ S :=
    fun h hs => hS.dv_mem_of_pm h hs
  have hx' : dv ![1, b, 1, b] ∈ S := by
    convert hS.swap_mem hx 1 2 using 1
    funext i; fin_cases i <;> rfl
  have ang : ∀ {β γ : Fin 4 → ℍ}, dv γ ∈ S → dv β ∈ S → IsAngle (normSq (cinner γ β) / 16) :=
    fun h h' => hS.isAngle_dv h h'
  have y1 : dv ![1, qI, -qJ, -qK] ∈ S := pm hx0 (fun i => by fin_cases i <;> simp)
  have y2 : dv ![1, qI, qJ, -qK] ∈ S := pm hx0 (fun i => by fin_cases i <;> simp)
  have y3 : dv ![1, qI, -qJ, qK] ∈ S := pm hx0 (fun i => by fin_cases i <;> simp)
  have y4 : dv ![1, -qI, qJ, qK] ∈ S := pm hx0 (fun i => by fin_cases i <;> simp)
  have cJ := comp_cases (t := b.imJ)
    (by convert ang hx0 hx using 1; simp [cinner, Fin.sum_univ_four, normSq_def', qI, qJ, qK]
        nlinarith [hb'])
    (by convert ang y1 hx using 1; simp [cinner, Fin.sum_univ_four, normSq_def', qI, qJ, qK]
        nlinarith [hb'])
  have cK := comp_cases (t := b.imK)
    (by convert ang y3 hx using 1; simp [cinner, Fin.sum_univ_four, normSq_def', qI, qJ, qK]
        nlinarith [hb'])
    (by convert ang y2 hx using 1; simp [cinner, Fin.sum_univ_four, normSq_def', qI, qJ, qK]
        nlinarith [hb'])
  have cI := comp_cases (t := b.imI)
    (by convert ang y2 hx' using 1; simp [cinner, Fin.sum_univ_four, normSq_def', qI, qJ, qK]
        nlinarith [hb'])
    (by convert ang y4 hx' using 1; simp [cinner, Fin.sum_univ_four, normSq_def', qI, qJ, qK]
        nlinarith [hb'])
  have key : ∀ c : ℍ, (c = qI ∨ c = qJ ∨ c = qK) → dv ![1, 1, c, c] ∈ S → False := by
    intro c hc hxc
    rcases hc with rfl | rfl | rfl
    · have hxc' : dv ![1, qI, 1, qI] ∈ S := by
        convert hS.swap_mem hxc 1 2 using 1
        funext i; fin_cases i <;> rfl
      refine hS.false_of_sub hP hxc' hx0 ?_ (by decide : (2 : Fin 4) ≠ 3) ?_ ?_ ?_ ?_
      · rw [two_coe]; ext <;> norm_num [cinner, Fin.sum_univ_four, qI, qJ, qK]
      · simp [Quaternion.ext_iff, qJ]
      · simp [Quaternion.ext_iff, qI, qK]
      · intro i h1 h2; fin_cases i <;> simp at h1 h2 ⊢
      · simp [qI, qJ, qK]
    · refine hS.false_of_sub hP hxc y2 ?_ (by decide : (1 : Fin 4) ≠ 3) ?_ ?_ ?_ ?_
      · rw [two_coe]; ext <;> norm_num [cinner, Fin.sum_univ_four, qI, qJ, qK]
      · simp [Quaternion.ext_iff, qI]
      · simp [Quaternion.ext_iff, qJ, qK]
      · intro i h1 h2; fin_cases i <;> simp at h1 h2 ⊢
      · simp [qI, qJ, qK]
    · refine hS.false_of_sub hP hxc hx0 ?_ (by decide : (1 : Fin 4) ≠ 2) ?_ ?_ ?_ ?_
      · rw [two_coe]; ext <;> norm_num [cinner, Fin.sum_univ_four, qI, qJ, qK]
      · simp [Quaternion.ext_iff, qI]
      · simp [Quaternion.ext_iff, qJ, qK]
      · intro i h1 h2; fin_cases i <;> simp at h1 h2 ⊢
      · simp [qI, qJ, qK]
  have neg : ∀ c : ℍ, b = -c → dv ![1, 1, c, c] ∈ S := fun c h =>
    pm hx (fun i => by fin_cases i <;> simp [h])
  rcases eq_axis hb0 hb cI cJ cK with h | h | h | h | h | h
  · exact key _ (Or.inl rfl) (h ▸ hx)
  · exact key _ (Or.inl rfl) (neg _ h)
  · exact key _ (Or.inr (Or.inl rfl)) (h ▸ hx)
  · exact key _ (Or.inr (Or.inl rfl)) (neg _ h)
  · exact key _ (Or.inr (Or.inr rfl)) (h ▸ hx)
  · exact key _ (Or.inr (Or.inr rfl)) (neg _ h)

/-- Every two-pair root gives a root `(1, 1, b, b)/2` with `b` a pure unit. -/
theorem IsCoordSystem.twoPair_normal {β : Fin 4 → ℍ} (hβ : ∀ i, normSq (β i) = 1)
    (hβ0 : β 0 = 1) (h : dv β ∈ S) {m n p : Fin 4} (hmn : m ≠ n) (hmp : m ≠ p) (hnp : n ≠ p)
    (h0m : (0 : Fin 4) ≠ m) (h0n : (0 : Fin 4) ≠ n) (h0p : (0 : Fin 4) ≠ p) (hm : β m ∈ phC2)
    (hn : (β n).re = 0) (hc : star (β n) * β p ∈ phC2) :
    dv ![1, 1, β n, β n] ∈ S := by
  have hun : β n * star (β n) = 1 := by rw [self_mul_star, hβ, coe_one]
  have hm' : 1 = β m ∨ 1 = -β m := by
    rcases hm with h | h
    · left; exact h.symm
    · right; rw [Set.mem_singleton_iff.mp h, neg_neg]
  have hp' : β n = β p ∨ β n = -β p := by
    have e : β p = β n * (star (β n) * β p) := by rw [← mul_assoc, hun, one_mul]
    rcases hc with h | h
    · left; rw [e, h, mul_one]
    · right; rw [e, Set.mem_singleton_iff.mp h, mul_neg, mul_one, neg_neg]
  have h0 : (1 : ℍ) = β 0 ∨ (1 : ℍ) = -β 0 := Or.inl hβ0.symm
  have hs : dv (fun i => β (Equiv.swap 1 m i)) ∈ S := hS.swap_mem h 1 m
  refine hS.dv_mem_of_pm hs fun i => ?_
  fin_cases m <;> fin_cases n <;> fin_cases p <;> simp at hmn hmp hnp h0m h0n h0p <;>
    fin_cases i <;> simp [Equiv.swap_apply_def] at hm' hp' h0 ⊢ <;>
    first | exact h0 | exact hm' | exact hp'

/-- Changing the frame by a common unit `c` conjugates the coordinate quotients by `c`. -/
theorem IsCoordSystem.dv_conj_mem {c : ℍ} (hc : normSq c = 1) {β : Fin 4 → ℍ} (h : dv β ∈ S) :
    dv (fun i => c * β i * star c) ∈ rmulSet S fun _ => c := by
  change (fun i => dv (fun i => c * β i * star c) i * c) ∈ S
  convert hS.smul_mem _ h c hc using 1
  funext i
  simp only [dv]
  rw [mul_assoc, mul_assoc (c * β i), star_mul_self, hc, coe_one, mul_one, ← mul_assoc,
    ← mul_assoc, coe_commutes]

/-- A common frame change keeps a coordinate system with phases `±1`. -/
theorem IsCoordSystem.rmul_const (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) {c : ℍ}
    (hc : normSq c = 1) : IsCoordSystem 4 (rmulSet S fun _ => c) ∧
      ∀ u, IsPhase (rmulSet S fun _ => c) u ↔ u ∈ phC2 := by
  have hsc : star c * c = 1 := by rw [star_mul_self, hc, coe_one]
  refine ⟨hS.rmul (fun _ => hc) fun _ _ _ => by rw [hsc]; exact hS.isPhase_one, fun u => ?_⟩
  rw [hS.isPhase_rmul_iff hc (by norm_num), hP]
  constructor
  · intro hu
    have e : u = c * (star c * u * c) * star c := by
      rw [show c * (star c * u * c) * star c = (c * star c) * u * (c * star c) by noncomm_ring,
        self_mul_star, hc, coe_one, one_mul, mul_one]
    rcases hu with hu | hu
    · left; rw [e, hu, mul_one, self_mul_star, hc, coe_one]
    · right; rw [e, Set.mem_singleton_iff.mp hu, mul_neg, mul_one, neg_mul, self_mul_star, hc,
        coe_one]; rfl
  · intro hu
    rcases hu with rfl | hu
    · left; rw [mul_one, hsc]
    · right; rw [Set.mem_singleton_iff.mp hu, mul_neg, mul_one, neg_mul, hsc]; rfl

/-- **Normalizing an orthogonal root.** -/
theorem IsCoordSystem.exists_x0 {γ : Fin 4 → ℍ} (hγ : ∀ i, normSq (γ i) = 1) (hγ0 : γ 0 = 1)
    (h : dv γ ∈ S) (horth : ∀ l m, l ≠ m → (star (γ l) * γ m).re = 0) :
    ∃ c : ℍ, normSq c = 1 ∧ dv ![1, qI, qJ, qK] ∈ rmulSet S fun _ => c := by
  have hre : ∀ i, i ≠ 0 → (γ i).re = 0 := fun i hi => by
    have := horth 0 i (Ne.symm hi); rwa [hγ0, star_one, one_mul] at this
  have hst : ∀ i, i ≠ 0 → star (γ i) = -γ i := fun i hi => by
    ext <;> simp [hre i hi]
  have hmul : ∀ l m, l ≠ 0 → l ≠ m → (γ l * γ m).re = 0 := fun l m hl hlm => by
    have := horth l m hlm
    rw [hst l hl, neg_mul, Quaternion.re_neg, neg_eq_zero] at this
    exact this
  obtain ⟨c, hc, h1, h2⟩ := exists_conj_qI_qJ (hre 1 (by decide)) (hre 2 (by decide)) (hγ 1)
    (hγ 2) (hmul 1 2 (by decide) (by decide))
  have h3 : c * γ 3 * star c = qK ∨ c * γ 3 * star c = -qK := by
    refine eq_pm_qK (by rw [re_conj_unit hc, hre 3 (by decide)]) (by rw [normSq_conj hc, hγ]) ?_ ?_
    · rw [← h1, conj_mul_conj hc, re_conj_unit hc, hmul 1 3 (by decide) (by decide)]
    · rw [← h2, conj_mul_conj hc, re_conj_unit hc, hmul 2 3 (by decide) (by decide)]
  have hm := hS.dv_conj_mem hc h
  have hc1 : c * 1 * star c = 1 := by rw [mul_one, self_mul_star, hc, coe_one]
  refine ⟨c, hc, (hS.rmul (fun _ => hc) fun _ _ _ => by
    rw [star_mul_self, hc, coe_one]; exact hS.isPhase_one).dv_mem_of_pm hm fun i => ?_⟩
  fin_cases i
  · left; simp [hγ0, self_mul_star, hc]
  · left; simp [h1]
  · left; simp [h2]
  · rcases h3 with h3 | h3
    · left; simp [h3]
    · right; simp [h3]

omit hS in
theorem isCx_coe (r : ℝ) : IsCx (r : ℍ) := ⟨Quaternion.imJ_coe r, Quaternion.imK_coe r⟩

/-- **Complex coordinates after conjugation.** If conjugation by `c` makes all phases and all
quotients `4 w̄₀ wᵢ` of roots without zero coordinates complex, `S` is complex. -/
theorem IsCoordSystem.false_of_conj_isCx {c : ℍ} (hc : normSq c = 1)
    (hU : ∀ u, IsPhase S u → IsCx (c * u * star c))
    (hD : ∀ w ∈ S, (∀ i, w i ≠ 0) → ∀ i, IsCx (c * (4 * star (w 0) * w i) * star c)) :
    False := by
  apply hS.not_complex
  refine ⟨fun _ => star c, fun _ => by rw [normSq_star, hc], fun w hw => ?_⟩
  rcases hS.support w hw with hne | ⟨l, hl, hrest⟩ | ⟨l, m, hlm, hl, hm, hrest⟩
  · have h4 := hS.quarter_of_ne_zero rfl hw hne
    refine ⟨c * (2 * star (w 0)), by
      rw [map_mul, map_mul, normSq_star, h4, hc, two_coe, normSq_coe]; norm_num, fun i => ?_⟩
    have e : c * (2 * star (w 0)) * w i * star c =
        ((1 / 2 : ℝ) : ℍ) * (c * (4 * star (w 0) * w i) * star c) := by
      rw [four_coe, two_coe]
      simp only [coe_mul_eq_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      norm_num
    rw [e]; exact (hD w hw hne i).real_mul _
  · refine ⟨c * star (w l), by rw [map_mul, normSq_star, hl, hc, one_mul], fun i => ?_⟩
    by_cases hi : i = l
    · subst hi
      rw [mul_assoc c, star_mul_self, hl, coe_one, mul_one, self_mul_star, hc]
      exact isCx_coe 1
    · rw [hrest i hi, mul_zero, zero_mul]; exact isCx_coe 0
  · refine ⟨c * ((Real.sqrt 2 : ℝ) : ℍ) * star (w l), by
      rw [map_mul, map_mul, normSq_star, hl, hc, normSq_coe, Real.sq_sqrt (by norm_num)]
      norm_num, fun i => ?_⟩
    by_cases hil : i = l
    · subst hil
      rw [mul_assoc (c * _), star_mul_self, hl]
      show IsCx (c * ((Real.sqrt 2 : ℝ) : ℍ) * ((1 / 2 : ℝ) : ℍ) * star c)
      rw [mul_assoc c, ← coe_mul, ← coe_commutes, mul_assoc, self_mul_star, hc, coe_one, mul_one]
      exact isCx_coe _
    by_cases him : i = m
    · subst him
      have hu := hU _ (hS.isPhase_of_pair hw hlm hl hrest)
      have e : c * ((Real.sqrt 2 : ℝ) : ℍ) * star (w l) * w i * star c =
          ((Real.sqrt 2 / 2 : ℝ) : ℍ) * (c * (2 * star (w l) * w i) * star c) := by
        rw [two_coe]
        simp only [coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_smul_comm,
          smul_smul, mul_assoc]
        congr 1; field_simp
      rw [e]; exact hu.real_mul _
    · rw [hrest i hil him, mul_zero, zero_mul]; exact isCx_coe 0

/-- **An orthogonal root exists.** Otherwise all roots without zero coordinates have quotients
in `{±1, ±b}` for one pure unit `b` (`SymplecticReflectionGroup.IsCoordSystem.axis_eq`), and `S`
is complex. -/
theorem IsCoordSystem.exists_orth (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) :
    ∃ γ : Fin 4 → ℍ, (∀ i, normSq (γ i) = 1) ∧ γ 0 = 1 ∧ dv γ ∈ S ∧
      ∀ l m, l ≠ m → (star (γ l) * γ m).re = 0 := by
  by_contra hno
  push Not at hno
  -- the axis `b₀` of some two-pair root, or `i` if there is none
  obtain ⟨b0, hb00, hb0n, hb0⟩ : ∃ b0 : ℍ, b0.re = 0 ∧ normSq b0 = 1 ∧
      ∀ b : ℍ, b.re = 0 → normSq b = 1 → dv ![1, 1, b, b] ∈ S → b = b0 ∨ b = -b0 := by
    by_cases hex : ∃ b : ℍ, b.re = 0 ∧ normSq b = 1 ∧ dv ![1, 1, b, b] ∈ S
    · obtain ⟨b0, hb00, hb0n, hb0⟩ := hex
      refine ⟨b0, hb00, hb0n, fun b _ hbn hb => ?_⟩
      exact hS.axis_eq hP (m := 1) (n := 2) (p := 3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hb0 hb rfl rfl rfl rfl rfl rfl hb0n hbn
    · push Not at hex
      exact ⟨qI, by simp [qI], by simp [normSq_def', qI], fun b hb0 hbn hb =>
        absurd hb (hex b hb0 hbn)⟩
  obtain ⟨c, hc, hcb⟩ := exists_conj_qI hb00 hb0n
  have hcx : ∀ x : ℍ, x ∈ phC2 ∨ x = b0 ∨ x = -b0 → IsCx (c * x * star c) := by
    intro x hx
    have h1 : c * 1 * star c = 1 := by rw [mul_one, self_mul_star, hc, coe_one]
    rcases hx with (rfl | hx) | rfl | rfl
    · rw [h1]; exact isCx_coe 1
    · rw [Set.mem_singleton_iff.mp hx, mul_neg, neg_mul, h1]; exact ⟨by simp, by simp⟩
    · rw [hcb]; exact ⟨rfl, rfl⟩
    · rw [mul_neg, neg_mul, hcb]; exact ⟨by simp [qI], by simp [qI]⟩
  refine hS.false_of_conj_isCx hc (fun u hu => hcx u (Or.inl ((hP u).mp hu)))
    fun w hw hne i => hcx _ ?_
  have h4 := hS.quarter_of_ne_zero rfl hw hne
  set β : Fin 4 → ℍ := fun i => 4 * star (w 0) * w i
  have hβn : ∀ i, normSq (β i) = 1 := fun i => by
    simp only [β]; rw [map_mul, map_mul, normSq_star, h4, h4, four_coe, normSq_coe]; norm_num
  have hβ0 : β 0 = 1 := four_star_mul_self (h4 0)
  have hx : dv β ∈ S := hS.dv_mem hw (h4 0)
  change β i ∈ phC2 ∨ β i = b0 ∨ β i = -b0
  rcases hS.type_cases hP hβn hβ0 hx with hpar | ⟨m, n, p, hmn, hmp, hnp, h0m, h0n, h0p, hm, hn,
    hc'⟩ | horth
  · exact Or.inl (hpar i)
  · have hb := hS.twoPair_normal hβn hβ0 hx hmn hmp hnp h0m h0n h0p hm hn hc'
    have hax := hb0 _ hn (hβn n) hb
    have hun : β n * star (β n) = 1 := by rw [self_mul_star, hβn, coe_one]
    have hp' : β p = β n ∨ β p = -β n := by
      have e : β p = β n * (star (β n) * β p) := by rw [← mul_assoc, hun, one_mul]
      rcases hc' with h | h
      · left; rw [e, h, mul_one]
      · right; rw [e, Set.mem_singleton_iff.mp h, mul_neg, mul_one]
    rcases cover_fin4 h0m h0n h0p hmn hmp hnp i with rfl | rfl | rfl | rfl
    · left; rw [hβ0]; exact Or.inl rfl
    · exact Or.inl hm
    · right; exact hax
    · right
      rcases hp' with h | h <;> rcases hax with h' | h' <;> rw [h, h'] <;> simp
  · exact absurd horth (by simpa using hno β hβn hβ0 hx)

end SymplecticReflectionGroup
