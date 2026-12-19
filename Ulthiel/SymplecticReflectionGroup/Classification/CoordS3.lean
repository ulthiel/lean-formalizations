/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordRoots

/-!
# Coordinate systems with four coordinates and phase group `Q₈`

Let `S ⊆ ℍ⁴` be a coordinate system whose phases are `±1, ±i, ±j, ±k`. A root without zero
coordinates is, up to a unit, `x = (β₀, β₁, β₂, β₃)/2` with `β₀ = 1`, and the diagonal constraint
puts every `βᵢ` into `Q₈`. Twists move `x` to `(1, 1, 1, β₃ β₁ β₂)/2`; two vectors
`(1, 1, 1, δ)/2` and `(1, 1, 1, δ')/2` of `S` have angle `(10 + 6 Re (δ' δ̄))/16`, so `δ' = ±δ`.
After changing the last frame vector, `δ = ±1` for all roots, and `S` is the set
`SymplecticReflectionGroup.s3Set` (`SymplecticReflectionGroup.IsCoordSystem.eq_s3Set`).

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-- The vector `β/2`. -/
noncomputable def dv (β : Fin 4 → ℍ) : Fin 4 → ℍ := fun i => ((1 / 2 : ℝ) : ℍ) * β i

/-- The coordinate system `S₃`: up to units, the vectors `eᵢ`, `(eₗ + u eₘ)/√2` with `u ∈ Q₈`,
and `(1, β₁, β₂, β₃)/2` with `βᵢ ∈ Q₈` and `β₃ β₁ β₂ = ±1`. -/
def s3Set : Set (Fin 4 → ℍ) :=
  {w | ∃ q : ℍ, normSq q = 1 ∧ ((∃ i, w = fun j => q * cbasis i j) ∨
    (∃ l m u, l ≠ m ∧ u ∈ phQ8 ∧ w = fun j => q * pv l m u j) ∨
    (∃ β : Fin 4 → ℍ, β 0 = 1 ∧ (∀ i, β i ∈ phQ8) ∧ β 3 * β 1 * β 2 ∈ phC2 ∧
      w = fun j => q * dv β j))}

theorem re_mul_comm_q (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

theorem normSq_of_mem_phQ8 {u : ℍ} (hu : u ∈ phQ8) : normSq u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [normSq_def', qI, qJ, qK]

theorem not_isAngle_five_eighths : ¬ IsAngle (5 / 8) := by
  intro h
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases h with h | h | h | h | h | h <;> linarith

theorem four_coe : (4 : ℍ) = ((4 : ℝ) : ℍ) := by norm_cast

/-- A vector with `|w₀|² = 1/4` is `2 w₀` times `(4 w̄₀ wᵢ)ᵢ / 2`. -/
theorem eq_smul_dv {w : Fin 4 → ℍ} (h0 : normSq (w 0) = 1 / 4) :
    w = fun j => (2 * w 0) * dv (fun i => 4 * star (w 0) * w i) j := by
  funext j
  simp only [dv]
  rw [two_coe, four_coe]
  simp only [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [← mul_assoc, self_mul_star, h0, coe_mul_eq_smul, smul_smul]
  norm_num

theorem normSq_two_mul_of_quarter {x : ℍ} (h : normSq x = 1 / 4) : normSq (2 * x) = 1 := by
  rw [map_mul, h, two_coe, normSq_coe]; norm_num

theorem dv_twist (β : Fin 4 → ℍ) (l m : Fin 4) (u : ℍ) :
    (fun i => if i = l then dv β i * u else if i = m then dv β i * star u else dv β i) =
      dv fun i => if i = l then β i * u else if i = m then β i * star u else β i := by
  funext i; simp only [dv]; split_ifs <;> simp only [mul_assoc]

theorem cinner_dv (a b : Fin 4 → ℍ) : cinner (dv a) (dv b) = ((1 / 4 : ℝ) : ℍ) * cinner a b := by
  simp only [cinner, dv, coe_mul_eq_smul, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← Finset.smul_sum]
  norm_num

variable {S : Set (Fin 4 → ℍ)} (hS : IsCoordSystem 4 S)
include hS

theorem IsCoordSystem.dv_mem {w : Fin 4 → ℍ} (hw : w ∈ S) (h0 : normSq (w 0) = 1 / 4) :
    dv (fun i => 4 * star (w 0) * w i) ∈ S := by
  rw [eq_smul_dv h0] at hw
  exact (hS.smul_mem_iff (normSq_two_mul_of_quarter h0)).mp hw

/-- **Normal form.** Twists move `(1, β₁, β₂, β₃)/2` to `(1, 1, 1, β₃ β₁ β₂)/2`. -/
theorem IsCoordSystem.dv_normal (hP : ∀ u, IsPhase S u ↔ u ∈ phQ8) {β : Fin 4 → ℍ}
    (hβ0 : β 0 = 1) (hβ : ∀ i, β i ∈ phQ8) (h : dv β ∈ S) :
    dv ![1, 1, 1, β 3 * β 1 * β 2] ∈ S := by
  have hst : ∀ u ∈ phQ8, star u ∈ phQ8 := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [phQ8, qI, qJ, qK, Quaternion.ext_iff]
  have hun : ∀ i, β i * star (β i) = 1 := fun i => by
    rw [self_mul_star, normSq_of_mem_phQ8 (hβ i), coe_one]
  have h1 := hS.twist_mem h (by decide : (1 : Fin 4) ≠ 3) ((hP _).mpr (hst _ (hβ 1)))
  rw [dv_twist] at h1
  have h2 := hS.twist_mem h1 (by decide : (2 : Fin 4) ≠ 3) ((hP _).mpr (hst _ (hβ 2)))
  rw [dv_twist] at h2
  convert h2 using 2
  funext i
  fin_cases i <;> simp [hβ0, hun, star_star, mul_assoc]

/-- Two vectors `(1, 1, 1, δ)/2` and `(1, 1, 1, δ')/2` of `S` with `δ, δ'` phases satisfy
`δ' = ±δ`: their angle is `(10 + 6 Re (δ' δ̄))/16`. -/
theorem IsCoordSystem.delta_eq {δ δ' : ℍ} (hδ : IsPhase S δ) (hδ' : IsPhase S δ')
    (h : dv ![1, 1, 1, δ] ∈ S) (h' : dv ![1, 1, 1, δ'] ∈ S) : δ' = δ ∨ δ' = -δ := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hn := hS.normSq_of_pv h01 (hδ _ _ h01)
  have hn' := hS.normSq_of_pv h01 (hδ' _ _ h01)
  have hx : normSq (δ' * star δ) = 1 := by rw [map_mul, normSq_star, hn, hn', one_mul]
  have e : cinner (dv ![1, 1, 1, δ]) (dv ![1, 1, 1, δ']) =
      ((1 / 4 : ℝ) : ℍ) * (3 + δ' * star δ) := by
    rw [cinner_dv]
    congr 1
    simp only [cinner, Fin.sum_univ_four]
    simp
    norm_num
  have ha := hS.angle _ h _ h'
  rw [e, map_mul, normSq_coe, normSq_add, hx, show (3 : ℍ) = ((3 : ℝ) : ℍ) by norm_cast,
    normSq_coe, coe_mul_eq_smul, Quaternion.re_smul, Quaternion.re_star, smul_eq_mul] at ha
  rcases hS.re_cases h01 hδ' hδ with ht | ht | ht
  · rw [ht] at ha
    exact absurd (by convert ha using 1; norm_num) not_isAngle_five_eighths
  · exact eq_or_eq_neg_of_re hn' hn (Or.inl ht)
  · exact eq_or_eq_neg_of_re hn' hn (Or.inr ht)



/-- For a root without zero coordinates, `4 w̄₀ wᵢ` is the `i`-th coordinate of the normalized
root `(1, β₁, β₂, β₃)`; it lies in `Q₈`. -/
theorem IsCoordSystem.beta_mem (hP : ∀ u, IsPhase S u ↔ u ∈ phQ8) {w : Fin 4 → ℍ} (hw : w ∈ S)
    (hne : ∀ i, w i ≠ 0) (i : Fin 4) : 4 * star (w 0) * w i ∈ phQ8 := by
  have h4 := hS.quarter_of_ne_zero rfl hw hne
  by_cases hi : i = 0
  · subst hi
    rw [mul_assoc, star_mul_self, h4, show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, ← coe_mul]
    norm_num [phQ8]
  have hn : normSq (4 * star (w 0) * w i) = 1 := by
    rw [map_mul, map_mul, normSq_star, h4, h4, show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast,
      normSq_coe]; norm_num
  have key : ∀ u, IsPhase S u → ((4 * star (w 0) * w i) * u).re = 0 ∨
      ((4 * star (w 0) * w i) * u).re = 1 ∨ ((4 * star (w 0) * w i) * u).re = -1 := by
    intro u hu
    have e : ((4 * star (w 0) * w i) * u).re = 4 * (w i * u * star (w 0)).re := by
      rw [show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, mul_assoc, mul_assoc, coe_mul_eq_smul,
        Quaternion.re_smul, smul_eq_mul, re_mul_comm_q (star (w 0)), mul_assoc]
    rw [e]
    rcases hS.diag_re hw hi (h4 i) (h4 0) hu with h | h | h <;> rw [h] <;> norm_num
  have h1 := key 1 hS.isPhase_one
  have hI := key qI ((hP qI).mpr (by simp [phQ8]))
  have hJ := key qJ ((hP qJ).mpr (by simp [phQ8]))
  have hK := key qK ((hP qK).mpr (by simp [phQ8]))
  set β := 4 * star (w 0) * w i
  rw [mul_one] at h1
  simp only [qI, qJ, qK, Quaternion.re_mul] at hI hJ hK
  simp only [mul_zero, mul_one, sub_zero, zero_sub, add_zero] at hI hJ hK
  refine mem_phQ8 hn h1 ?_ ?_ ?_
  · rcases hI with h | h | h
    · left; linarith
    · right; right; linarith
    · right; left; linarith
  · rcases hJ with h | h | h
    · left; linarith
    · right; right; linarith
    · right; left; linarith
  · rcases hK with h | h | h
    · left; linarith
    · right; right; linarith
    · right; left; linarith

/-- **Lower bound.** If `(1, 1, 1, s)/2 ∈ S`, then `(1, β₁, β₂, β₃)/2 ∈ S` for all
`βᵢ ∈ Q₈` with `β₃ β₁ β₂ = s`. -/
theorem IsCoordSystem.dv_mem_of_normal (hP : ∀ u, IsPhase S u ↔ u ∈ phQ8) {s : ℍ}
    (h : dv ![1, 1, 1, s] ∈ S) {β : Fin 4 → ℍ} (hβ0 : β 0 = 1)
    (hβ : ∀ i, β i ∈ phQ8) (h3 : β 3 * β 1 * β 2 = s) : dv β ∈ S := by
  have hun : ∀ i, β i * star (β i) = 1 := fun i => by
    rw [self_mul_star, normSq_of_mem_phQ8 (hβ i), coe_one]
  have hβ3 : β 3 = s * star (β 2) * star (β 1) := by
    calc β 3 = β 3 * (β 1 * (β 2 * star (β 2)) * star (β 1)) := by
          rw [hun 2, mul_one, hun 1, mul_one]
      _ = β 3 * β 1 * β 2 * star (β 2) * star (β 1) := by noncomm_ring
      _ = s * star (β 2) * star (β 1) := by rw [h3]
  have h1 := hS.twist_mem h (by decide : (2 : Fin 4) ≠ 3) ((hP _).mpr (hβ 2))
  rw [dv_twist] at h1
  have h2 := hS.twist_mem h1 (by decide : (1 : Fin 4) ≠ 3) ((hP _).mpr (hβ 1))
  rw [dv_twist] at h2
  convert h2 using 2
  funext i
  fin_cases i <;> simp [hβ0, hβ3]

omit hS in
theorem four_star_mul_self {x : ℍ} (h : normSq x = 1 / 4) : 4 * star x * x = 1 := by
  rw [mul_assoc, star_mul_self, h, four_coe, ← coe_mul]; norm_num

omit hS in
/-- A vector whose only nonzero coordinate is `wₗ` is `wₗ eₗ`. -/
theorem eq_smul_cbasis {k : ℕ} {w : Fin k → ℍ} {l : Fin k} (hrest : ∀ i, i ≠ l → w i = 0) :
    w = fun j => w l * cbasis l j := by
  funext j
  by_cases hj : j = l
  · subst hj; simp [cbasis]
  · simp [cbasis, hj, hrest j hj]

omit hS in
/-- A vector with `|wₗ|² = 1/2` whose only other nonzero coordinate is `wₘ` is
`2 wₗ/√2 · (eₗ + u eₘ)/√2` with `u = 2 w̄ₗ wₘ`. -/
theorem eq_smul_pv {k : ℕ} {w : Fin k → ℍ} {l m : Fin k} (hlm : l ≠ m) (hl : normSq (w l) = 1 / 2)
    (hrest : ∀ i, i ≠ l → i ≠ m → w i = 0) :
    w = fun j => (2 * isq * w l) * pv l m (2 * star (w l) * w m) j := by
  funext j
  have hll : w l * star (w l) = ((1 / 2 : ℝ) : ℍ) := by rw [self_mul_star, hl]
  by_cases hjl : j = l
  · subst hjl
    simp only [pv, cbasis, ↓reduceIte, hlm, mul_one, mul_zero, add_zero]
    rw [mul_assoc (2 * isq) (w j) isq, ← isq_comm (w j), ← mul_assoc, two_isq_isq', one_mul]
  · by_cases hjm : j = m
    · subst hjm
      simp only [pv, cbasis, ↓reduceIte, hjl, mul_one, mul_zero, zero_add]
      rw [show 2 * isq * w l * (isq * (2 * star (w l) * w j)) =
          2 * (2 * isq * isq) * (w l * star (w l)) * w j by
        rw [← mul_assoc, mul_assoc (2 * isq) (w l) isq, ← isq_comm (w l)]; noncomm_ring]
      rw [hll, two_isq_isq', mul_one, two_coe, ← coe_mul]; norm_num
    · simp [pv, cbasis, hjl, hjm, hrest j hjl hjm]

omit hS in
theorem normSq_two_isq_mul {x : ℍ} (h : normSq x = 1 / 2) : normSq (2 * isq * x) = 1 := by
  rw [map_mul, map_mul, h, normSq_isq, two_coe, normSq_coe]; norm_num

/-- **The system `S₃`.** A coordinate system in `ℍ⁴` whose phases are `±1, ±i, ±j, ±k` is,
after changing the last frame vector by an element of `Q₈`, the system
`SymplecticReflectionGroup.s3Set`. -/
theorem IsCoordSystem.eq_s3Set (hP : {u | IsPhase S u} = phQ8) :
    ∃ δ ∈ phQ8, rmulSet S (fun i => if i = 3 then δ else 1) = s3Set := by
  have hP' : ∀ u, IsPhase S u ↔ u ∈ phQ8 := fun u => by rw [← hP]; rfl
  obtain ⟨w0, hw0, hne0⟩ := hS.full_mem
  have h40 := hS.quarter_of_ne_zero rfl hw0 hne0
  have hβ0 := hS.beta_mem hP' hw0 hne0
  have hz := hS.dv_normal hP' (four_star_mul_self (h40 0)) hβ0 (hS.dv_mem hw0 (h40 0))
  set δ0 := 4 * star (w0 0) * w0 3 * (4 * star (w0 0) * w0 1) * (4 * star (w0 0) * w0 2)
  have hph : ∀ i, IsPhase S (4 * star (w0 0) * w0 i) := fun i => (hP' _).mpr (hβ0 i)
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have hδ0 : IsPhase S δ0 :=
    hS.isPhase_mul h01 h02 h12 (hS.isPhase_mul h01 h02 h12 (hph 3) (hph 1)) (hph 2)
  set d : Fin 4 → ℍ := fun i => if i = 3 then δ0 else 1
  have hδn : normSq δ0 = 1 := hS.normSq_of_pv h01 (hδ0 _ _ h01)
  have hdn : ∀ i, normSq (d i) = 1 := fun i => by
    simp only [d]; split_ifs
    · exact hδn
    · exact map_one _
  have hdP : ∀ l m, IsPhase S (star (d l) * d m) := fun l m => by
    simp only [d]; split_ifs
    · rw [star_mul_self, hδn, coe_one]; exact hS.isPhase_one
    · rw [mul_one]; exact hS.isPhase_star hδ0
    · rw [star_one, one_mul]; exact hδ0
    · rw [star_one, one_mul]; exact hS.isPhase_one
  have hS' : IsCoordSystem 4 (rmulSet S d) := hS.rmul hdn fun l m _ => hdP l m
  have hP'' : ∀ u, IsPhase (rmulSet S d) u ↔ u ∈ phQ8 := by
    intro u
    constructor
    · intro hu
      have := (hS.pv_mem_rmul_iff hdn h01 u).mp (hu _ _ h01)
      simp only [d, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte,
        star_one, one_mul, mul_one] at this
      exact (hP' u).mp (hS.isPhase_of_mem h01 this)
    · intro hu l m hlm
      refine (hS.pv_mem_rmul_iff hdn hlm u).mpr ?_
      have h3 : ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨0, 1, 2, h01, h02, h12⟩
      have hm : ∀ {x y : ℍ}, IsPhase S x → IsPhase S y → IsPhase S (x * y) := fun hx hy =>
        hS.isPhase_mul h01 h02 h12 hx hy
      have := hm (hm (hS.isPhase_star (by simpa [d] using (show IsPhase S (d l) by
        simp only [d]; split_ifs
        · exact hδ0
        · exact hS.isPhase_one))) ((hP' u).mpr hu)) (show IsPhase S (d m) by
          simp only [d]; split_ifs
          · exact hδ0
          · exact hS.isPhase_one)
      exact this l m hlm
  have hn1 : dv ![1, 1, 1, 1] ∈ rmulSet S d := by
    change (fun i => dv ![1, 1, 1, 1] i * d i) ∈ S
    convert hz using 1
    funext i
    fin_cases i <;> simp [dv, d, δ0]
  refine ⟨δ0, (hP' δ0).mp hδ0, ?_⟩
  ext w
  constructor
  · intro hw
    rcases hS'.support w hw with hne | ⟨l, hl, hrest⟩ | ⟨l, m, hlm, hl, hm, hrest⟩
    · have h4 := hS'.quarter_of_ne_zero rfl hw hne
      have hβ := hS'.beta_mem hP'' hw hne
      have hnf := hS'.dv_normal hP'' (four_star_mul_self (h4 0)) hβ (hS'.dv_mem hw (h4 0))
      have hph' : ∀ i, IsPhase (rmulSet S d) (4 * star (w 0) * w i) := fun i =>
        (hP'' _).mpr (hβ i)
      have hδ := hS'.isPhase_mul h01 h02 h12 (hS'.isPhase_mul h01 h02 h12 (hph' 3) (hph' 1))
        (hph' 2)
      refine ⟨2 * w 0, normSq_two_mul_of_quarter (h4 0), Or.inr (Or.inr
        ⟨_, four_star_mul_self (h4 0), hβ, ?_, eq_smul_dv (h4 0)⟩)⟩
      rcases hS'.delta_eq hS'.isPhase_one hδ hn1 hnf with h | h
      · simp [phC2, h]
      · simp [phC2, h]
    · refine ⟨w l, hl, Or.inl ⟨l, eq_smul_cbasis hrest⟩⟩
    · have hu := hS'.isPhase_of_pair hw hlm hl hrest
      exact ⟨_, normSq_two_isq_mul hl, Or.inr (Or.inl
        ⟨l, m, _, hlm, (hP'' _).mp hu, eq_smul_pv hlm hl hrest⟩)⟩
  · rintro ⟨q, hq, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, hβ0, hβ, h3, rfl⟩⟩
    · exact hS'.smul_mem _ (hS'.basis_mem i) q hq
    · exact hS'.smul_mem _ ((hP'' u).mpr hu l m hlm) q hq
    · refine hS'.smul_mem _ ?_ q hq
      have hs1 : dv ![1, 1, 1, β 3 * β 1 * β 2] ∈ rmulSet S d := by
        rcases h3 with h3 | h3
        · rw [h3]; exact hn1
        · rw [h3]
          convert hS'.neg_mem hn1 3 using 1
          funext i
          fin_cases i <;> simp [dv]
      exact hS'.dv_mem_of_normal hP'' hs1 hβ0 hβ rfl

end SymplecticReflectionGroup
