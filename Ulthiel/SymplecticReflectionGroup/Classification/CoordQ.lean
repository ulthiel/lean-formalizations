/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordThree

/-!
# Coordinate systems in `ℍ³` with phases `±1, ±i`

A coordinate system in `ℍ³` whose phases are `±1, ±i` is, after a change of frame by a common unit,
the system `Q` (`SymplecticReflectionGroup.IsCoordSystem.eq_qSet`). Golden roots do not occur
(`SymplecticReflectionGroup.IsCoordSystem.false_of_golden`). Some root `(1/2, 1/2, y)` has
`Re y = (Im y)ᵢ = 1/4` (`SymplecticReflectionGroup.IsCoordSystem.exists_half_root`), and conjugation
by a complex unit moves `y` to `y₀ = (1 + i + √6 j)/4` (`SymplecticReflectionGroup.exists_conj_qy`).
The roots of pattern `(1/4, 1/4, 1/2)` are then determined by `y₀` and the phases.

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

theorem half_comp_cases {t : ℝ} (h : IsAngle (3 / 8 + t / 2)) (ht : t ^ 2 ≤ 1 / 2) :
    t = 1 / 4 ∨ t = -1 / 4 ∨ t = Real.sqrt 5 / 4 ∨ t = -Real.sqrt 5 / 4 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases h with h | h | h | h | h | h
  · nlinarith
  · right; left; linarith
  · left; linarith
  · nlinarith
  · right; right; right; linarith
  · right; right; left; linarith

/-- The squared norm of the complex part `Re y + (Im y)ᵢ i`. -/
def cxn (y : ℍ) : ℝ := y.re ^ 2 + y.imI ^ 2

theorem cxn_mul_of_isCx (y : ℍ) {z : ℍ} (hz : IsCx z) : cxn (y * z) = cxn y * normSq z := by
  obtain ⟨hz2, hz3⟩ := hz
  simp only [cxn, normSq_def', Quaternion.re_mul, Quaternion.imI_mul, hz2, hz3]; ring

theorem golden_comp_cases {t : ℝ} (h : IsAngle ((5 - Real.sqrt 5) / 16 + t / 2))
    (ht : t ^ 2 ≤ (3 - Real.sqrt 5) / 8) :
    t = (Real.sqrt 5 - 1) / 8 ∨ t = -(Real.sqrt 5 - 1) / 8 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases h with h | h | h | h | h | h
  · nlinarith
  · left; linarith
  · nlinarith
  · nlinarith
  · right; linarith
  · nlinarith

/-- The quaternion `(1 + i + √6 j)/4`. -/
noncomputable def qy : ℍ := ⟨1 / 4, 1 / 4, Real.sqrt 6 / 4, 0⟩

theorem normSq_qy : normSq qy = 1 / 2 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  simp only [qy, normSq_def']; nlinarith

/-- The vectors `eᵢ`, `(eₗ + u eₘ)/√2` with `u ∈ P`, and the permutations of `(1/2, u/2, v y₀ ū)`
with `u, v ∈ P`, all up to units. -/
def coordSet3 (P : Set ℍ) (y₀ : ℍ) : Set (Fin 3 → ℍ) :=
  {w | ∃ q : ℍ, normSq q = 1 ∧ ((∃ i, w = fun j => q * cbasis i j) ∨
    (∃ l m u, l ≠ m ∧ u ∈ P ∧ w = fun j => q * pv l m u j) ∨
    (∃ σ : Equiv.Perm (Fin 3), ∃ u ∈ P, ∃ v ∈ P,
      w = fun j => q * ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * u, v * y₀ * star u] (σ j)))}

/-- The coordinate system `Q`: up to units, the vectors `eᵢ`, `(eₗ + u eₘ)/√2` with `u ∈ {±1, ±i}`,
and the permutations of `(1/2, u/2, v qy ū)` with `u, v ∈ {±1, ±i}`. -/
noncomputable def qSet : Set (Fin 3 → ℍ) := coordSet3 phC4 qy

/-- **Rotating the `jk`-part.** If `|y|² = 1/2` and `Re y = (Im y)ᵢ = 1/4`, a complex unit `c`
conjugates `y` to `qy`. -/
theorem exists_conj_qy {y : ℍ} (hy : normSq y = 1 / 2) (h0 : y.re = 1 / 4) (h1 : y.imI = 1 / 4) :
    ∃ c : ℍ, normSq c = 1 ∧ IsCx c ∧ c * y * star c = qy := by
  set r := Real.sqrt 6 / 4
  have hr : r ^ 2 = 3 / 8 := by
    simp only [r, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]; norm_num
  have hr0 : 0 < r := by positivity
  have hqy : qy = ⟨1 / 4, 1 / 4, r, 0⟩ := rfl
  rw [hqy]
  clear_value r
  rw [normSq_def', h0, h1] at hy
  have hb : y.imJ ^ 2 + y.imK ^ 2 = r ^ 2 := by rw [hr]; linarith
  obtain ⟨y0, y1, b0, b1⟩ := y
  simp only at h0 h1 hb
  subst h0 h1
  by_cases hN : r + b0 = 0
  · have hb1 : b1 = 0 := by nlinarith
    refine ⟨qI, normSq_qi, ⟨by simp [qI], by simp [qI]⟩, ?_⟩
    ext <;> simp [qI, hb1]
    linarith
  · set N2 := (r + b0) ^ 2 + b1 ^ 2
    have hN2 : 0 < N2 := by positivity
    set D : ℍ := ⟨r + b0, -b1, 0, 0⟩
    have key : D * ⟨1 / 4, 1 / 4, b0, b1⟩ * star D = ⟨N2 / 4, N2 / 4, N2 * r, 0⟩ := by
      simp only [N2]
      ext <;> simp [D] <;>
        first | ring1 | linear_combination (b0 + r) * hb | linear_combination (-b1) * hb
    have key' : (⟨N2 / 4, N2 / 4, N2 * r, 0⟩ : ℍ) = (N2 : ℍ) * ⟨1 / 4, 1 / 4, r, 0⟩ := by
      ext <;> simp <;> ring
    set t := (Real.sqrt N2)⁻¹
    have ht : t * t * N2 = 1 := by
      simp only [t]; rw [← mul_inv, Real.mul_self_sqrt hN2.le, inv_mul_cancel₀ hN2.ne']
    refine ⟨(t : ℍ) * D, ?_, ⟨by simp [D], by simp [D]⟩, ?_⟩
    · rw [map_mul, normSq_coe, show normSq D = N2 by simp [D, normSq_def', N2], ← ht]; ring
    · rw [star_mul, Quaternion.star_coe, show (t : ℍ) * D * ⟨1 / 4, 1 / 4, b0, b1⟩ * (star D * t)
        = (t : ℍ) * (D * ⟨1 / 4, 1 / 4, b0, b1⟩ * star D) * t by noncomm_ring, key, key',
        ← coe_commutes, ← mul_assoc, ← mul_assoc, ← coe_mul, ← coe_mul, mul_comm t, ht,
        coe_one, one_mul]

variable {S : Set (Fin 3 → ℍ)} (hS : IsCoordSystem 3 S)
include hS

/-- **Complex part of a root of pattern `(1/4, 1/4, 1/2)`.** If `i` is a phase and
`(1/2, x, y)` is a root, then `Re y` and the `i`-part of `y` lie in `{±1/4, ±√5/4}`. -/
theorem IsCoordSystem.half_comps {x y : ℍ} (hw : ![((1 / 2 : ℝ) : ℍ), x, y] ∈ S)
    (hy : normSq y = 1 / 2) (hi : IsPhase S qI) :
    (y.re = 1 / 4 ∨ y.re = -1 / 4 ∨ y.re = Real.sqrt 5 / 4 ∨ y.re = -Real.sqrt 5 / 4) ∧
    (y.imI = 1 / 4 ∨ y.imI = -1 / 4 ∨ y.imI = Real.sqrt 5 / 4 ∨ y.imI = -Real.sqrt 5 / 4) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hy' := hy
  rw [normSq_def'] at hy'
  have a1 := hS.isAngle_phase hw h02 hS.isPhase_one
  have a2 := hS.isAngle_phase hw h02 hi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    normSq_coe, hy] at a1 a2
  constructor
  · refine half_comp_cases ?_ (by nlinarith)
    convert a1 using 1; simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div]; ring
  · refine half_comp_cases ?_ (by nlinarith)
    convert a2 using 1; simp [qI, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div]; ring

/-- **No root `(1/2, 1/2, y)` with complex part of norm `3/8`.** Twisting it by `i` and
reflecting gives a root of pattern `(1/4, 1/2, 1/4)` whose phase is not complex. -/
theorem IsCoordSystem.false_of_cxn (hP : ∀ u, IsPhase S u ↔ u ∈ phC4) {y : ℍ}
    (hw : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S) (hy : normSq y = 1 / 2)
    (hA : y.re ^ 2 + y.imI ^ 2 = 3 / 8) : False := by
  have hi : IsPhase S qI := (hP _).mpr (by simp [phC4])
  have hw' := hS.twist_mem hw (l := 1) (m := 2) (by decide) hi
  have hr := hS.refl_mem _ hw _ hw'
  rw [normSq_def'] at hy
  obtain ⟨a0, a1, b0, b1⟩ := y
  simp only at hy hA
  set r := fun i => (fun i => if i = 1 then ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ),
    (⟨a0, a1, b0, b1⟩ : ℍ)] i * qI else if i = 2 then ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ),
    (⟨a0, a1, b0, b1⟩ : ℍ)] i * star qI else ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ),
    (⟨a0, a1, b0, b1⟩ : ℍ)] i) i - 2 * cinner ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ),
    (⟨a0, a1, b0, b1⟩ : ℍ)] (fun i => if i = 1 then ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ),
    (⟨a0, a1, b0, b1⟩ : ℍ)] i * qI else if i = 2 then ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ),
    (⟨a0, a1, b0, b1⟩ : ℍ)] i * star qI else ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ),
    (⟨a0, a1, b0, b1⟩ : ℍ)] i) * ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ),
    (⟨a0, a1, b0, b1⟩ : ℍ)] i with hr_def
  have e0 : r 0 = ⟨1 / 4, a0 ^ 2 + a1 ^ 2 - b0 ^ 2 - b1 ^ 2 - 1 / 4, 2 * (a0 * b1 + a1 * b0),
      -2 * (a0 * b0 - a1 * b1)⟩ := by
    simp only [hr_def, cinner, Fin.sum_univ_three, two_coe]
    ext <;> simp [qI, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;> ring
  have e1 : r 1 = ⟨-1 / 4, a0 ^ 2 + a1 ^ 2 - b0 ^ 2 - b1 ^ 2 + 1 / 4, 2 * (a0 * b1 + a1 * b0),
      -2 * (a0 * b0 - a1 * b1)⟩ := by
    simp only [hr_def, cinner, Fin.sum_univ_three, two_coe]
    ext <;> simp [qI, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;> ring
  have e2 : r 2 = ⟨-(a0 - a1) / 2, -(a0 + a1) / 2, -(b0 - b1) / 2, -(b0 + b1) / 2⟩ := by
    simp only [hr_def, cinner, Fin.sum_univ_three, two_coe]
    ext <;> simp [qI, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;>
      first
      | linear_combination (-2 * a1) * hy | linear_combination (2 * a1) * hy
      | linear_combination (-2 * a0) * hy | linear_combination (2 * a0) * hy
      | linear_combination (-2 * b1) * hy | linear_combination (2 * b1) * hy
      | linear_combination (-2 * b0) * hy
  have hAB : (a0 * b1 + a1 * b0) ^ 2 + (a0 * b0 - a1 * b1) ^ 2 = 3 / 8 * (1 / 8) := by
    have : b0 ^ 2 + b1 ^ 2 = 1 / 8 := by linarith
    rw [← hA, ← this]; ring
  have n0 : normSq (r 0) = 1 / 4 := by
    rw [e0, normSq_def']; simp only; nlinarith [hAB]
  have n1 : normSq (r 1) = 1 / 2 := by
    rw [e1, normSq_def']; simp only; nlinarith [hAB]
  have hcx := isCx_of_mem_phC4 ((hP _).mp (hS.isPhase_of_half hr (a := 0) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) n0 n1))
  rw [e0, e2, four_coe] at hcx
  obtain ⟨hJ, hK⟩ := hcx
  simp at hJ hK
  have h4 : a0 ^ 2 + a1 ^ 2 - b0 ^ 2 - b1 ^ 2 = 1 / 4 := by linarith
  rw [h4] at hJ hK
  have hb : b1 - b0 = 0 := by
    linear_combination (1 / 2) * hJ - 2 * (b1 - b0) * hA
  have hb' : b0 + b1 = 0 := by
    linear_combination (-1 / 2) * hK - 2 * (b0 + b1) * hA
  nlinarith

/-- **Normalizing a root of pattern `(1/4, 1/4, 1/2)`.** If `|w_a|² = 1/4` and `|w_p|² = 1/2`, then
`u = 4 w̄_a w_b` is a phase, and `(1/2, 1/2, 2 w̄_a w_p u)` is a root. -/
theorem IsCoordSystem.half_normal_phase {w : Fin 3 → ℍ}
    (hw : w ∈ S) {a b p : Fin 3} (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p)
    (ha : normSq (w a) = 1 / 4) (hp : normSq (w p) = 1 / 2) :
    IsPhase S (4 * star (w a) * w b) ∧ normSq (4 * star (w a) * w b) = 1 ∧
      ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), 2 * star (w a) * w p * (4 * star (w a) * w b)] ∈ S := by
  have hq : normSq (2 * star (w a)) = 1 := by
    rw [map_mul, normSq_star, ha, two_coe, normSq_coe]; norm_num
  have hu : ![((1 / 2 : ℝ) : ℍ), 2 * star (w a) * w b, 2 * star (w a) * w p] ∈ S := by
    convert hS.perm3_mem (hS.smul_mem _ hw _ hq) hab hap hbp using 1
    funext i; fin_cases i
    · show ((1 / 2 : ℝ) : ℍ) = 2 * star (w a) * w a
      rw [mul_assoc, star_mul_self, ha, two_coe, ← coe_mul]; norm_num
    · rfl
    · rfl
  have hph := hS.isPhase_of_half hw hab hap hbp ha hp
  have hn := hS.normSq_of_pv (show (0 : Fin 3) ≠ 1 by decide) (hph 0 1 (by decide))
  refine ⟨hph, hn, ?_⟩
  have ht := hS.twist_mem hu (l := 1) (m := 2) (by decide) (hS.isPhase_star hph)
  convert ht using 1; funext i; fin_cases i
  · rfl
  · show ((1 / 2 : ℝ) : ℍ) = 2 * star (w a) * w b * star (4 * star (w a) * w b)
    rw [show 2 * star (w a) * w b = ((1 / 2 : ℝ) : ℍ) * (4 * star (w a) * w b) by
      rw [four_coe, two_coe, ← mul_assoc, ← mul_assoc, ← coe_mul]; norm_num, mul_assoc,
      self_mul_star, hn, coe_one, mul_one]
  · simp

/-- **Left multiplication of the last coordinate by a phase**, when every phase is `±1` or squares
to `-1`. -/
theorem IsCoordSystem.half_lmul_phase (hsq : ∀ v, IsPhase S v → v = 1 ∨ v = -1 ∨ v * v = -1)
    {y v : ℍ} (hw : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S) (hv : IsPhase S v) :
    ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), v * y] ∈ S := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rcases hsq v hv with rfl | rfl | hvv
  · simpa using hw
  · have ht := hS.twist_mem hw h01 (hS.isPhase_neg hS.isPhase_one)
    convert hS.smul_mem _ ht (-1) (by simp) using 1
    funext i; fin_cases i <;> simp
  · have hn := hS.normSq_of_pv h01 (hv 0 1 h01)
    have ht := hS.twist_mem hw h01 (hS.isPhase_star hv)
    convert hS.neg_mem (hS.smul_mem _ ht v hn) 1 using 1
    funext i; fin_cases i
    · show ((1 / 2 : ℝ) : ℍ) = v * (((1 / 2 : ℝ) : ℍ) * star v)
      rw [← mul_assoc, ← coe_commutes, mul_assoc, self_mul_star, hn, coe_one, mul_one]
    · show ((1 / 2 : ℝ) : ℍ) = -(v * (((1 / 2 : ℝ) : ℍ) * star (star v)))
      rw [star_star, ← mul_assoc, ← coe_commutes, mul_assoc, hvv, mul_neg_one, neg_neg]
    · rfl

/-- **Roots of pattern `(1/4, 1/4, 1/2)`.** If the phases are `P` and `(1/2, 1/2, y₀)` is a root,
every root of pattern `(1/4, 1/4, 1/2)` lies in `coordSet3 P y₀`. -/
theorem IsCoordSystem.half_mem_coordSet3 {P : Set ℍ} (hP : ∀ u, IsPhase S u ↔ u ∈ P) {y₀ : ℍ}
    (hq : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y₀] ∈ S) (hy₀ : normSq y₀ = 1 / 2)
    {w : Fin 3 → ℍ} (hw : w ∈ S) {a b p : Fin 3} (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p)
    (ha : normSq (w a) = 1 / 4) (hp : normSq (w p) = 1 / 2) : w ∈ coordSet3 P y₀ := by
  obtain ⟨hph, hun, hn⟩ := hS.half_normal_phase hw hab hap hbp ha hp
  set u := 4 * star (w a) * w b
  set y := 2 * star (w a) * w p
  have hyn : normSq (y * u) = 1 / 2 := by
    rw [map_mul, hun, mul_one, map_mul, map_mul, normSq_star, ha, hp, two_coe,
      normSq_coe]; norm_num
  obtain ⟨v, hv, hyv⟩ := hS.eq_phase_of_half (σ := 1) (σ' := 1) (Or.inl rfl) (Or.inl rfl)
    hy₀ hyn (by simpa using hq) (by simpa using hn)
  have hf : Function.Injective ![a, b, p] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  set π := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf)
  refine ⟨2 * w a, by rw [map_mul, ha, two_coe, normSq_coe]; norm_num, Or.inr (Or.inr
    ⟨π.symm, u, (hP u).mp hph, v, (hP v).mp hv, ?_⟩)⟩
  have haa : w a * star (w a) = ((1 / 4 : ℝ) : ℍ) := by rw [self_mul_star, ha]
  have huu : u * star u = 1 := by rw [self_mul_star, hun, coe_one]
  funext j
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [Equiv.symm_apply_apply]
  show w (![a, b, p] i) = _
  fin_cases i
  · show w a = 2 * w a * ((1 / 2 : ℝ) : ℍ)
    rw [mul_assoc, ← coe_commutes, ← mul_assoc, two_coe, ← coe_mul]; norm_num
  · show w b = 2 * w a * (((1 / 2 : ℝ) : ℍ) * u)
    rw [coe_commutes, show 2 * w a * (u * ((1 / 2 : ℝ) : ℍ)) =
      8 * (w a * star (w a)) * (w b * ((1 / 2 : ℝ) : ℍ)) by simp only [u]; noncomm_ring,
      haa, show (8 : ℍ) = ((8 : ℝ) : ℍ) by norm_cast, ← coe_mul, ← coe_commutes,
      ← mul_assoc, ← coe_mul]
    norm_num
  · show w p = 2 * w a * (v * y₀ * star u)
    rw [← hyv, mul_assoc y, huu, mul_one]
    simp only [y]
    rw [show 2 * w a * (2 * star (w a) * w p) = 4 * (w a * star (w a)) * w p by
      noncomm_ring, haa, four_coe, ← coe_mul]; norm_num

/-- **Roots of `S`.** If the phases are `P` and `(1/2, 1/2, y₀)` is a root, every root lies in
`coordSet3 P y₀` or is golden. -/
theorem IsCoordSystem.mem_coordSet3_or_golden {P : Set ℍ} (hP : ∀ u, IsPhase S u ↔ u ∈ P)
    {y₀ : ℍ} (hq : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y₀] ∈ S) (hy₀ : normSq y₀ = 1 / 2)
    {w : Fin 3 → ℍ} (hw : w ∈ S) : w ∈ coordSet3 P y₀ ∨
      ∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ normSq (w a) = (3 - Real.sqrt 5) / 8 ∧
        normSq (w b) = 1 / 4 ∧ normSq (w e) = (3 + Real.sqrt 5) / 8 := by
  rcases hS.support w hw with hne | ⟨l, hl, hrest⟩ | ⟨l, m, hlm, hl, hm, hrest⟩
  · rcases hS.pattern_three hw hne with ⟨p, hp, hpq⟩ | h
    · obtain ⟨a, b, hab, hap, hbp⟩ := exists_others_three p
      exact Or.inl (hS.half_mem_coordSet3 hP hq hy₀ hw hab hap hbp (hpq a hap) hp)
    · exact Or.inr h
  · exact Or.inl ⟨w l, hl, Or.inl ⟨l, eq_smul_cbasis hrest⟩⟩
  · have hu := hS.isPhase_of_pair hw hlm hl hrest
    exact Or.inl ⟨_, normSq_two_isq_mul hl, Or.inr (Or.inl
      ⟨l, m, _, hlm, (hP _).mp hu, eq_smul_pv hlm hl hrest⟩)⟩

/-- **`coordSet3 P y₀` consists of roots** if the phases are `P`, every phase is `±1` or squares
to `-1`, and `(1/2, 1/2, y₀)` is a root. -/
theorem IsCoordSystem.coordSet3_subset {P : Set ℍ} (hP : ∀ u, IsPhase S u ↔ u ∈ P)
    (hsq : ∀ v, IsPhase S v → v = 1 ∨ v = -1 ∨ v * v = -1) {y₀ : ℍ}
    (hq : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y₀] ∈ S) : coordSet3 P y₀ ⊆ S := by
  rintro _ ⟨q, hq', ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨σ, u, hu, v, hv, rfl⟩⟩
  · exact hS.smul_mem _ (hS.basis_mem i) q hq'
  · exact hS.smul_mem _ ((hP u).mpr hu l m hlm) q hq'
  · refine hS.smul_mem _ ?_ q hq'
    refine hS.perm_mem (w := ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * u, v * y₀ * star u]) ?_ σ
    convert hS.twist_mem (hS.half_lmul_phase hsq hq ((hP v).mpr hv)) (l := 1) (m := 2) (by decide)
      ((hP u).mpr hu) using 1
    funext i; fin_cases i <;> simp [mul_assoc]

omit hS in
theorem sq_of_mem_phC4 {v : ℍ} (hv : v ∈ phC4) : v = 1 ∨ v = -1 ∨ v * v = -1 := by
  rcases hv with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  all_goals (right; right; ext <;> simp [qI])

/-- **The complex part of `y` in a root `(1/2, 1/2, y)`** has squared norm `1/8`. -/
theorem IsCoordSystem.cxn_half (hP : ∀ u, IsPhase S u ↔ u ∈ phC4) {y : ℍ}
    (hw : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S) (hy : normSq y = 1 / 2) :
    cxn y = 1 / 8 := by
  have hi : IsPhase S qI := (hP _).mpr (by simp [phC4])
  have hcases := hS.half_comps hw hy hi
  have hle : cxn y ≤ 1 / 2 := by
    rw [← hy, normSq_def', cxn]; nlinarith
  have h5 := sqrt5_sq
  have hsq : ∀ t : ℝ, (t = 1 / 4 ∨ t = -1 / 4 ∨ t = Real.sqrt 5 / 4 ∨ t = -Real.sqrt 5 / 4) →
      t ^ 2 = 1 / 16 ∨ t ^ 2 = 5 / 16 := fun t ht => by
    rcases ht with h | h | h | h <;> rw [h] <;> norm_num [div_pow, neg_div, h5]
  have hval : cxn y = 1 / 8 ∨ cxn y = 3 / 8 := by
    obtain ⟨h1, h2⟩ := hcases
    simp only [cxn] at hle ⊢
    rcases hsq _ h1 with h1 | h1 <;> rcases hsq _ h2 with h2 | h2 <;> rw [h1, h2] at hle ⊢ <;>
      first | (left; norm_num; done) | (right; norm_num; done) | (exfalso; linarith)
  exact hval.resolve_right fun h3 => hS.false_of_cxn hP hw hy h3

/-- **Roots of pattern `(1/4, 1/4, 1/2)` with phases `±1, ±i`.** If `|w_a|² = 1/4` and
`|w_p|² = 1/2`, the complex part of `2 w̄_a w_p` has squared norm `1/8`. -/
theorem IsCoordSystem.cxn_of_half (hP : ∀ u, IsPhase S u ↔ u ∈ phC4) {w : Fin 3 → ℍ} (hw : w ∈ S)
    {a b p : Fin 3} (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p) (ha : normSq (w a) = 1 / 4)
    (hp : normSq (w p) = 1 / 2) : cxn (2 * star (w a) * w p) = 1 / 8 := by
  obtain ⟨hph, hun, hn⟩ := hS.half_normal_phase hw hab hap hbp ha hp
  replace hph := (hP _).mp hph
  have h := hS.cxn_half hP hn (by
    rw [map_mul, hun, mul_one, map_mul, map_mul, normSq_star, ha, hp, two_coe, normSq_coe]
    norm_num)
  rwa [cxn_mul_of_isCx _ (isCx_of_mem_phC4 hph), hun, mul_one] at h

/-- **No golden roots with phases `±1, ±i`.** If `(z₀, 1/2, z₂)` is a root with `|z₀|² = g₋`,
then `Re z₀ = -s (√5 - 1)/8` with `s = ±1`. The reflection of `(e₀ + s e₁)/√2` in it has pattern
`(1/2, 1/4, 1/4)`, and `2 r̄₁ r₀ = s (√5 - 1)/4 - φ z₀` has a complex part of squared norm `3/8`,
contradicting `SymplecticReflectionGroup.IsCoordSystem.cxn_of_half`. -/
theorem IsCoordSystem.false_of_golden (hP : ∀ u, IsPhase S u ↔ u ∈ phC4) {z₀ z₂ : ℍ}
    (h0 : normSq z₀ = (3 - Real.sqrt 5) / 8) (hz : ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] ∈ S) : False := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hi : IsPhase S qI := (hP _).mpr (by simp [phC4])
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have a1 := hS.isAngle_phase hz h01 hS.isPhase_one
  have a2 := hS.isAngle_phase hz h01 hi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, normSq_coe, h0] at a1 a2
  have h0' := h0
  rw [normSq_def'] at h0'
  have b1 : IsAngle ((5 - Real.sqrt 5) / 16 + z₀.re / 2) := by
    convert a1 using 1; simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div]; ring
  have b2 : IsAngle ((5 - Real.sqrt 5) / 16 + -z₀.imI / 2) := by
    convert a2 using 1; simp [qI, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div]; ring
  have c1 := golden_comp_cases b1 (by nlinarith)
  have c2 := golden_comp_cases b2 (by nlinarith)
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ z₀.re = -s * (Real.sqrt 5 - 1) / 8 := by
    rcases c1 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hsp : IsPhase S (s : ℍ) := by
    rcases hs with rfl | rfl
    · simpa using hS.isPhase_one
    · simpa using hS.isPhase_neg hS.isPhase_one
  have hr := hS.refl_mem _ hz _ (hsp 0 1 h01)
  set r := fun i => pv 0 1 (s : ℍ) i - 2 * cinner ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] (pv 0 1 (s : ℍ)) *
    ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] i with hr_def
  set A0 : ℍ := (((1 - 2 * ((3 - Real.sqrt 5) / 8)) : ℝ) : ℍ) - (s : ℍ) * z₀
  set A1 : ℍ := ((s / 2 : ℝ) : ℍ) - star z₀
  have e0 : r 0 = isq * A0 := by
    obtain ⟨p0, p1, p2, p3⟩ := z₀
    simp only at h0'
    simp only [hr_def, A0, cinner, Fin.sum_univ_three, pv, cbasis, isq, two_coe]
    ext <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;>
      first | ring1 | linear_combination (-2 * (Real.sqrt 2)⁻¹) * h0'
  have e1 : r 1 = isq * A1 := by
    obtain ⟨p0, p1, p2, p3⟩ := z₀
    simp only [hr_def, A1, cinner, Fin.sum_univ_three, pv, cbasis, isq, two_coe]
    ext <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;> ring
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have nA1 : normSq A1 = 1 / 2 := by
    simp only [A1, normSq_def']
    simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div]
    nlinarith
  have nA0 : normSq A0 = 1 := by
    simp only [A0, normSq_def']
    simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div]
    rcases hs with rfl | rfl <;> rw [hs0] <;> nlinarith [h0', h5]
  have hcx := hS.cxn_of_half hP hr (a := 1) (b := 2) (p := 0) (by decide) (by decide) (by decide)
    (by rw [e1, map_mul, normSq_isq, nA1]; norm_num) (by rw [e0, map_mul, normSq_isq, nA0]; norm_num)
  rw [e0, e1, star_mul, star_isq,
    show 2 * (star A1 * isq) * (isq * A0) = 2 * star A1 * isq * isq * A0 by noncomm_ring,
    two_mul_isq_isq] at hcx
  have hφ : (1 + Real.sqrt 5) / 2 * ((Real.sqrt 5 - 1) / 8) = 1 / 4 := by nlinarith
  have hre : (star A1 * A0).re = s * Real.sqrt 5 / 4 := by
    simp only [A0, A1]
    simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div]
    rcases hs with rfl | rfl <;> nlinarith
  have him : (star A1 * A0).imI = -((1 + Real.sqrt 5) / 2) * z₀.imI := by
    simp only [A0, A1]
    simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div]
    rcases hs with rfl | rfl <;> rw [hs0] <;> ring
  simp only [cxn, hre, him] at hcx
  have hp1 : z₀.imI ^ 2 = ((Real.sqrt 5 - 1) / 8) ^ 2 := by
    rcases c2 with h | h
    · rw [show z₀.imI = -((Real.sqrt 5 - 1) / 8) by linarith]; ring
    · rw [show z₀.imI = (Real.sqrt 5 - 1) / 8 by linarith]
  have : (-((1 + Real.sqrt 5) / 2) * z₀.imI) ^ 2 = 1 / 16 := by
    rw [mul_pow, hp1, neg_sq, ← mul_pow, hφ]; norm_num
  rw [this, mul_div_assoc, mul_pow, div_pow, h5] at hcx
  nlinarith

/-- **A normalized root.** With phases `±1, ±i` there is a root `(1/2, 1/2, y)` with
`Re y = (Im y)ᵢ = 1/4`. -/
theorem IsCoordSystem.exists_half_root (hP : ∀ u, IsPhase S u ↔ u ∈ phC4) :
    ∃ y : ℍ, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S ∧ normSq y = 1 / 2 ∧
      y.re = 1 / 4 ∧ y.imI = 1 / 4 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  obtain ⟨v, hv, hne⟩ := hS.full_mem
  obtain ⟨y, hy, hyn⟩ : ∃ y : ℍ, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S ∧
      normSq y = 1 / 2 := by
    rcases hS.pattern_three hv hne with ⟨p, hp, hq⟩ | ⟨a, b, e, hab, hae, hbe, ha, hb, he⟩
    · obtain ⟨a, b, hab, hap, hbp⟩ := exists_others_three p
      obtain ⟨-, hun, hn⟩ := hS.half_normal_phase hv hab hap hbp (hq a hap) hp
      refine ⟨_, hn, ?_⟩
      rw [map_mul, hun, mul_one, map_mul, map_mul, normSq_star, hq a hap, hp, two_coe,
        normSq_coe]
      norm_num
    · exfalso
      refine hS.false_of_golden hP (z₀ := 2 * star (v b) * v a) ?_ (hS.golden_normal hv hab hae hbe hb)
      rw [map_mul, map_mul, normSq_star, hb, ha, two_coe, normSq_coe]; ring
  have hc := hS.cxn_half hP hy hyn
  obtain ⟨h1, h2⟩ := hS.half_comps hy hyn ((hP qI).mpr (by simp [phC4]))
  simp only [cxn] at hc
  have q1 : y.re = 1 / 4 ∨ y.re = -1 / 4 := by
    rcases h1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    all_goals (exfalso; rw [h] at hc; nlinarith)
  have q2 : y.imI = 1 / 4 ∨ y.imI = -1 / 4 := by
    rcases h2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    all_goals (exfalso; rw [h] at hc; nlinarith)
  have key : ∀ u ∈ phC4, (u * y).re = 1 / 4 → (u * y).imI = 1 / 4 → ∃ y : ℍ,
      ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S ∧ normSq y = 1 / 2 ∧
        y.re = 1 / 4 ∧ y.imI = 1 / 4 := fun u hu h1 h2 => by
    refine ⟨u * y, hS.half_lmul_phase (fun v hv => sq_of_mem_phC4 ((hP v).mp hv)) hy
      ((hP u).mpr hu), ?_, h1, h2⟩
    rw [map_mul, hyn]
    rcases hu with rfl | rfl | rfl | rfl <;> simp [normSq_qi]
  rcases q1 with h1 | h1 <;> rcases q2 with h2 | h2
  · exact key 1 (by simp [phC4]) (by simp [h1]) (by simp [h2])
  · exact key qI (by simp [phC4]) (by simp [qI, h2]; norm_num) (by simp [qI, h1])
  · exact key (-qI) (by simp [phC4]) (by simp [qI, h2]) (by simp [qI, h1]; norm_num)
  · exact key (-1) (by simp [phC4]) (by simp [h1]; norm_num) (by simp [h2]; norm_num)

/-- **Identification with `Q`.** If the phases are `±1, ±i` and `(1/2, 1/2, qy)` is a root, then
`S = Q`. -/
theorem IsCoordSystem.eq_qSet_of_mem (hP : ∀ u, IsPhase S u ↔ u ∈ phC4)
    (hq : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), qy] ∈ S) : S = qSet := by
  refine subset_antisymm (fun w hw => ?_)
    (hS.coordSet3_subset hP (fun v hv => sq_of_mem_phC4 ((hP v).mp hv)) hq)
  rcases hS.mem_coordSet3_or_golden hP hq normSq_qy hw with h | ⟨a, b, e, hab, hae, hbe, ha, hb, -⟩
  · exact h
  · exact absurd (hS.golden_normal hw hab hae hbe hb) fun h => hS.false_of_golden hP (by
      rw [map_mul, map_mul, normSq_star, hb, ha, two_coe, normSq_coe]; ring) h

/-- **The system `Q`.** A coordinate system in `ℍ³` whose phases are `±1, ±i` is, after a change of
frame by a common unit, the system `Q`. -/
theorem IsCoordSystem.eq_qSet (hP : {u | IsPhase S u} = phC4) :
    ∃ c : ℍ, normSq c = 1 ∧ rmulSet S (fun _ => c) = qSet := by
  have hP' : ∀ u, IsPhase S u ↔ u ∈ phC4 := fun u => by rw [← hP]; rfl
  obtain ⟨y, hy, hyn, hy0, hy1⟩ := hS.exists_half_root hP'
  obtain ⟨c, hc, hcx, hcy⟩ := exists_conj_qy hyn hy0 hy1
  have hS' := hS.rmul (d := fun _ => c) (fun _ => hc) fun l m _ => by
    rw [star_mul_self, hc, coe_one]; exact hS.isPhase_one
  have hcc : star c * c = 1 := by rw [star_mul_self, hc, coe_one]
  have hcs : c * star c = 1 := by rw [self_mul_star, hc, coe_one]
  -- complex numbers commute
  have hcomm : ∀ u : ℍ, IsCx u → c * u = u * c := fun u hu => by
    obtain ⟨hu2, hu3⟩ := hu
    obtain ⟨hc2, hc3⟩ := hcx
    ext <;> simp [hu2, hu3, hc2, hc3] <;> ring
  have hP'' : ∀ u, IsPhase (rmulSet S fun _ => c) u ↔ u ∈ phC4 := fun u => by
    rw [hS.isPhase_rmul_iff hc (by norm_num), hP']
    constructor
    · intro h
      have e : u = star c * u * c := by
        calc u = c * (star c * u * c) * star c := by
                rw [show c * (star c * u * c) * star c = (c * star c) * u * (c * star c) by
                  noncomm_ring, hcs, one_mul, mul_one]
          _ = star c * u * c := by
                rw [hcomm _ (isCx_of_mem_phC4 h), mul_assoc, hcs, mul_one]
      rw [e]; exact h
    · intro h
      rw [mul_assoc, ← hcomm _ (isCx_of_mem_phC4 h), ← mul_assoc, hcc, one_mul]
      exact h
  refine ⟨c, hc, hS'.eq_qSet_of_mem hP'' ?_⟩
  change (fun i => ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), qy] i * c) ∈ S
  convert hS.smul_mem _ hy c hc using 1
  funext i; fin_cases i
  · show ((1 / 2 : ℝ) : ℍ) * c = c * ((1 / 2 : ℝ) : ℍ)
    exact coe_commutes _ _
  · show ((1 / 2 : ℝ) : ℍ) * c = c * ((1 / 2 : ℝ) : ℍ)
    exact coe_commutes _ _
  · show qy * c = c * y
    rw [← hcy, mul_assoc, hcc, mul_one]

end SymplecticReflectionGroup
