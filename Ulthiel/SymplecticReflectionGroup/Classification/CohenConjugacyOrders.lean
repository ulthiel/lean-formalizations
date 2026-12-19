/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyPairs

/-!
# Orders of the elements of `T`, `O` and `I`

A unit quaternion `x` lies in a copy of `ℂ` and satisfies `x² = c x - 1` with `c = 2 Re x`. The
order of `x` is determined by `c`: `c = 0` gives order `4`, `c = ±1` order dividing `6`, `c = ±2`
gives `x = ±1`, `c² = 2` order `8`, and `c² = ±c + 1` order dividing `10`. For `T` the trace `c`
is an integer (Hurwitz quaternions), for `O` it is an integer or `c² = 2`, and for `I` it is an
algebraic integer of `ℚ(√5)` with both conjugates in `[-2, 2]`.

These facts serve the invariants of the sporadic groups of rank two (`CohenConjugacySporadic`) in
the classification up to conjugacy (`SymplecticReflectionGroup.cohen_classification`). The
arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-- A unit quaternion `x` is the image of a complex number `z` with `z² = (2 Re x) z - 1` under a
ring embedding `ℂ → ℍ`. -/
theorem exists_complex_pow_iff {x : ℍ} (hx : Quaternion.normSq x = 1) :
    ∃ z : ℂ, z ^ 2 = ((2 * x.re : ℝ) : ℂ) * z - 1 ∧ ∀ n : ℕ, x ^ n = 1 ↔ z ^ n = 1 := by
  obtain ⟨u, hu, hxu⟩ := exists_sqrt_neg_one_smul x
  set f : ℂ →ₐ[ℝ] ℍ := Complex.lift ⟨u, hu⟩
  set z : ℂ := ⟨x.re, ‖x.im‖⟩
  have hfz : f z = x := by
    simp only [f, Complex.lift_apply, Complex.liftAux_apply, z, hxu]
    conv_rhs => rw [← Quaternion.re_add_im x]
    rfl
  have hnorm : x.re ^ 2 + ‖x.im‖ ^ 2 = 1 := by
    have h1 := normSq_eq_re_add_im x
    rw [hx, Quaternion.normSq_eq_norm_mul_self] at h1
    nlinarith [h1]
  refine ⟨z, ?_, fun n => ?_⟩
  · apply Complex.ext <;> simp [z, pow_two] <;> nlinarith [hnorm]
  · constructor
    · intro h
      exact f.toRingHom.injective (by simp [map_pow, hfz, h])
    · intro h
      rw [← hfz, ← map_pow, h, map_one]

/-- **Orders from traces.** If `z² = c z - 1`, the order of `z` is determined by `c`. -/
theorem pow_eq_one_of_trace {z : ℂ} {c : ℝ} (hz : z ^ 2 = (c : ℂ) * z - 1) :
    (c = 0 → z ^ 4 = 1) ∧ (c = 1 ∨ c = -1 → z ^ 6 = 1) ∧ (c = 2 ∨ c = -2 → z ^ 4 = 1) ∧
      (c ^ 2 = 2 → z ^ 8 = 1) ∧ (c ^ 2 = c + 1 ∨ c ^ 2 = -c + 1 → z ^ 10 = 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; push_cast at hz; linear_combination (z ^ 2 - 1) * hz
  · rcases h with rfl | rfl <;> push_cast at hz
    · linear_combination (z ^ 4 + z ^ 3 - z - 1) * hz
    · linear_combination (z ^ 4 - z ^ 3 + z - 1) * hz
  · rcases h with rfl | rfl <;> push_cast at hz
    · have h1 : (z - 1) ^ 2 = 0 := by linear_combination hz
      have : z = 1 := by rw [sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)]
      rw [this]; norm_num
    · have h1 : (z + 1) ^ 2 = 0 := by linear_combination hz
      have : z = -1 := eq_neg_of_add_eq_zero_left (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)
      rw [this]; norm_num
  · have hc : (c : ℂ) ^ 2 = 2 := by exact_mod_cast h
    have h4 : z ^ 4 = -1 := by
      linear_combination (z ^ 2 + (c : ℂ) * z + (c : ℂ) ^ 2 - 1) * hz + ((c : ℂ) * z - 1) * hc
    rw [show 8 = 4 * 2 by rfl, pow_mul, h4]; norm_num
  · have h5 : z ^ 5 = -1 ∨ z ^ 5 = 1 := by
      rcases h with h | h
      · have hc : (c : ℂ) ^ 2 = c + 1 := by exact_mod_cast h
        have h3 : z ^ 3 = c * z - c := by linear_combination (z + c) * hz + z * hc
        have h4 : z ^ 4 = z - c := by linear_combination z * h3 + c * hz + z * hc
        left; linear_combination z * h4 + hz
      · have hc : (c : ℂ) ^ 2 = -c + 1 := by exact_mod_cast h
        have h3 : z ^ 3 = -c * z - c := by linear_combination (z + c) * hz + z * hc
        have h4 : z ^ 4 = -z + c := by linear_combination z * h3 - c * hz - z * hc
        right; linear_combination z * h4 - hz
    rw [show 10 = 5 * 2 by rfl, pow_mul]
    rcases h5 with h5 | h5 <;> rw [h5] <;> norm_num

theorem units_pow_iff {q : ℍˣ} {z : ℂ} (h : ∀ n : ℕ, (q : ℍ) ^ n = 1 ↔ z ^ n = 1) (n : ℕ) :
    q ^ n = 1 ↔ z ^ n = 1 := by
  rw [← h n, ← Units.val_pow_eq_pow_val]
  exact ⟨fun h => by rw [h, Units.val_one], fun h => Units.ext h⟩

theorem re_sq_le_one {x : ℍ} (hx : Quaternion.normSq x = 1) : x.re ^ 2 ≤ 1 := by
  have h1 := normSq_eq_re_add_im x
  rw [hx] at h1
  nlinarith [Quaternion.normSq_nonneg (a := x.im)]

/-- **Orders in `T`.** Every element of Cohen's `T` has order dividing `4` or `6`. -/
theorem pow_of_mem_cohenT {q : ℍˣ} (hq : q ∈ cohenT) : q ^ 4 = 1 ∨ q ^ 6 = 1 := by
  obtain ⟨⟨e, a, b, c, d, hqe⟩, hq1⟩ := cohenT_le_hurwitzUnits hq
  have hn : Quaternion.normSq (q : ℍ) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq1, mul_one]
  obtain ⟨z, hz, hiff⟩ := exists_complex_pow_iff hn
  have hre : 2 * (q : ℍ).re = ((2 * a + e : ℤ) : ℝ) := by rw [hqe]; ring
  have hb := re_sq_le_one hn
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = 2 * a + e := ⟨_, rfl⟩
  rw [← hA] at hre
  have hA2 : (A : ℝ) ^ 2 ≤ 4 := by rw [← hre]; nlinarith
  have hAb : -2 ≤ A ∧ A ≤ 2 := by
    have : A ^ 2 ≤ 4 := by exact_mod_cast hA2
    constructor <;> nlinarith
  rw [hre] at hz
  obtain ⟨k0, k1, k2, -, -⟩ := pow_eq_one_of_trace hz
  simp only [units_pow_iff hiff]
  have h5 : A = -2 ∨ A = -1 ∨ A = 0 ∨ A = 1 ∨ A = 2 := by omega
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (k2 (Or.inr (by norm_num)))
  · exact Or.inr (k1 (Or.inr (by norm_num)))
  · exact Or.inl (k0 (by norm_num))
  · exact Or.inr (k1 (Or.inl (by norm_num)))
  · exact Or.inl (k2 (Or.inl (by norm_num)))

theorem normSq_of_finite {K : Subgroup ℍˣ} [Finite K] {q : ℍˣ} (hq : q ∈ K) :
    Quaternion.normSq (q : ℍ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_eq_one_of_finite hq, mul_one]

/-- **Orders in `O`.** Every element of Cohen's `O` has order dividing `4`, `6` or `8`. -/
theorem pow_of_mem_cohenO {q : ℍˣ} (hq : q ∈ cohenO) : q ^ 4 = 1 ∨ q ^ 6 = 1 ∨ q ^ 8 = 1 := by
  rcases cohenO_le hq with hT | hT
  · rcases pow_of_mem_cohenT hT with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  set t := q * ηu⁻¹
  obtain ⟨⟨e, a, b, c, d, hte⟩, -⟩ := cohenT_le_hurwitzUnits hT
  have hn : Quaternion.normSq (q : ℍ) = 1 := normSq_of_finite hq
  obtain ⟨z, hz, hiff⟩ := exists_complex_pow_iff hn
  have hqt : (q : ℍ) = (t : ℍ) * (ηu : ℍ) := by
    rw [← Units.val_mul]; simp [t]
  have hre : 2 * (q : ℍ).re = -2 * s2 * ((a + b + e : ℤ) : ℝ) := by
    rw [hqt, hte]
    simp [ηu, ηc]
    ring
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = a + b + e := ⟨_, rfl⟩
  rw [← hN] at hre
  have hb := re_sq_le_one hn
  have hc2 : (2 * (q : ℍ).re) ^ 2 = 2 * (N : ℝ) ^ 2 := by
    rw [hre]; nlinarith [s2_sq]
  have hN2 : N ^ 2 ≤ 2 := by
    have : (N : ℝ) ^ 2 ≤ 2 := by nlinarith
    exact_mod_cast this
  obtain ⟨k0, -, -, k8, -⟩ := pow_eq_one_of_trace hz
  simp only [units_pow_iff hiff]
  have hN3 : N = 0 ∨ N ^ 2 = 1 := by
    have : -1 ≤ N ∧ N ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨h1, h2⟩ := this
    interval_cases N <;> simp
  rcases hN3 with rfl | h1
  · exact Or.inl (k0 (by rw [hre]; simp))
  · refine Or.inr (Or.inr (k8 ?_))
    rw [hc2]
    have : (N : ℝ) ^ 2 = 1 := by exact_mod_cast h1
    rw [this]; norm_num

/-- If `5 x² = n` for a rational `x` and an integer `n ≤ 16`, then `n = 0` or `n = 5`. -/
theorem five_mul_sq_cases {x : ℚ} {n : ℤ} (h : 5 * x ^ 2 = n) (h16 : n ≤ 16) :
    n = 0 ∨ n = 5 := by
  have hq : IsIntegral ℤ ((5 * x) ^ 2) := by
    rw [show (5 * x) ^ 2 = ((5 * n : ℤ) : ℚ) by push_cast; rw [← h]; ring]
    exact isIntegral_algebraMap
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := ℤ)
    (by norm_num) hq
  have hk2 : k ^ 2 = 5 * n := by
    have : ((k ^ 2 : ℤ) : ℚ) = ((5 * n : ℤ) : ℚ) := by
      push_cast; rw [← h]; simp at hk; rw [hk]; ring
    exact_mod_cast this
  have hk4 : -9 ≤ k ∧ k ≤ 9 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hk4l, hk4r⟩ := hk4
  interval_cases k <;> omega

open scoped QuadraticAlgebra in
/-- **Traces in `ℚ(√5)`.** If `B ∈ ℚ(ρ)` is an algebraic integer and both real conjugates of `B`
lie in `[-2, 2]`, then `c = ι(B)` is one of `0, ±1, ±2` or satisfies `c² = ±c + 1`. -/
theorem golden_trace_cases {B : GoldenField} (hint : IsIntegral ℤ B) (h1 : ιK B ^ 2 ≤ 4)
    (h2 : ιK (star B) ^ 2 ≤ 4) :
    ιK B = 0 ∨ ιK B = 1 ∨ ιK B = -1 ∨ ιK B = 2 ∨ ιK B = -2 ∨ ιK B ^ 2 = ιK B + 1 ∨
      ιK B ^ 2 = -ιK B + 1 := by
  obtain ⟨⟨s, hs⟩, ⟨P, hP⟩⟩ := QuadraticAlgebra.isIntegral_iff.mp hint
  have hsum := ιK_star_add B
  have hprod := ιK_star_mul B
  rw [← hs] at hsum
  rw [← hP] at hprod
  simp only [eq_intCast, Rat.cast_intCast] at hsum hprod
  set r₁ := ιK B
  set r₂ := ιK (star B)
  have hdisc : (5 * B.im ^ 2 : ℚ) = ((s ^ 2 - 4 * P : ℤ) : ℚ) := by
    have hs' : (s : ℚ) = 2 * B.re + B.im := by
      have := hs; simp [QuadraticAlgebra.trace_def] at this; linarith
    have hP' : (P : ℚ) = B.re ^ 2 + B.re * B.im - B.im ^ 2 := by
      have := hP; simp [QuadraticAlgebra.norm_def] at this; linarith
    push_cast; rw [hs', hP']; ring
  have hdr : ((s ^ 2 - 4 * P : ℤ) : ℝ) = (r₁ - r₂) ^ 2 := by
    push_cast; rw [← hsum, ← hprod]; ring
  have hb1 : -2 ≤ r₁ ∧ r₁ ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have hb2 : -2 ≤ r₂ ∧ r₂ ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have hn0 : 0 ≤ s ^ 2 - 4 * P := by
    have : (0 : ℝ) ≤ ((s ^ 2 - 4 * P : ℤ) : ℝ) := by rw [hdr]; positivity
    exact_mod_cast this
  have hn16 : s ^ 2 - 4 * P ≤ 16 := by
    have : ((s ^ 2 - 4 * P : ℤ) : ℝ) ≤ 16 := by rw [hdr]; nlinarith
    exact_mod_cast this
  have hq : r₁ ^ 2 = s * r₁ - P := by
    have : r₁ * (r₁ + r₂) - r₁ * r₂ = r₁ ^ 2 := by ring
    rw [← this, hsum, hprod]; ring
  rcases five_mul_sq_cases hdisc hn16 with h0 | h5
  · -- `r₁ = r₂ = s/2` is an integer
    have hr : r₁ = r₂ := by
      have : (r₁ - r₂) ^ 2 = 0 := by rw [← hdr, h0]; simp
      linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this]
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by
      have : s ^ 2 % 2 = 0 := by omega
      rcases Int.emod_two_eq_zero_or_one s with h | h
      · omega
      · have : s ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, h]; rfl
        omega⟩
    have hrt : r₁ = t := by push_cast at hsum; linarith
    have ht : -2 ≤ t ∧ t ≤ 2 := by
      constructor
      · have : (-2 : ℝ) ≤ t := by linarith
        exact_mod_cast this
      · have : (t : ℝ) ≤ 2 := by linarith
        exact_mod_cast this
    obtain ⟨htl, htr⟩ := ht
    rw [hrt]
    interval_cases t <;> norm_num
  · -- `s² - 4P = 5`, so `s` is odd and `s = ±1`
    have hf2 : 0 ≤ 4 - 2 * s + P := by
      have : (0 : ℝ) ≤ (2 - r₁) * (2 - r₂) := mul_nonneg (by linarith) (by linarith)
      have : (0 : ℝ) ≤ ((4 - 2 * s + P : ℤ) : ℝ) := by
        push_cast; rw [← hsum, ← hprod]; linarith
      exact_mod_cast this
    have hf2' : 0 ≤ 4 + 2 * s + P := by
      have : (0 : ℝ) ≤ (2 + r₁) * (2 + r₂) := mul_nonneg (by linarith) (by linarith)
      have : (0 : ℝ) ≤ ((4 + 2 * s + P : ℤ) : ℝ) := by
        push_cast; rw [← hsum, ← hprod]; linarith
      exact_mod_cast this
    have hsb : -4 ≤ s ∧ s ≤ 4 := by
      constructor
      · have : (-4 : ℝ) ≤ s := by linarith
        exact_mod_cast this
      · have : (s : ℝ) ≤ 4 := by linarith
        exact_mod_cast this
    obtain ⟨hsl, hsr⟩ := hsb
    interval_cases s <;> try omega
    · right; right; right; right; right; right
      have hP1 : P = -1 := by omega
      rw [hq, hP1]; push_cast; ring
    · right; right; right; right; right; left
      have hP1 : P = -1 := by omega
      rw [hq, hP1]; push_cast; ring

/-- **Orders in `I`.** Every element of Cohen's `I` has order dividing `4`, `6` or `10`. -/
theorem pow_of_mem_cohenI {q : ℍˣ} (hq : q ∈ cohenI) : q ^ 4 = 1 ∨ q ^ 6 = 1 ∨ q ^ 10 = 1 := by
  have hq' := hq
  rw [← map_cohenIK] at hq'
  obtain ⟨x, hx, rfl⟩ := hq'
  have hgx : ιU (gU x) ∈ cohenI := by rw [← map_cohenIK]; exact ⟨_, gU_mem_cohenIK hx, rfl⟩
  have hn : Quaternion.normSq (ιU x : ℍ) = 1 := normSq_of_finite hq
  obtain ⟨z, hz, hiff⟩ := exists_complex_pow_iff hn
  set B : GoldenField := 2 * (x : ℍ[GoldenField]).re
  have hB : ιK B = 2 * (ιU x : ℍ).re := by simp [B, ιU]
  have hB' : ιK (star B) = 2 * (ιU (gU x) : ℍ).re := by simp [B, ιU, gU, galTw]
  have hint : IsIntegral ℤ B := isIntegral_of_ιK (by rw [hB]; exact isIntegral_two_re_of_mem_cohenI hq)
  have h1 : ιK B ^ 2 ≤ 4 := by rw [hB]; nlinarith [re_sq_le_one hn]
  have h2 : ιK (star B) ^ 2 ≤ 4 := by rw [hB']; nlinarith [re_sq_le_one (normSq_of_finite hgx)]
  rw [← hB] at hz
  obtain ⟨k0, k1, k2, -, k10⟩ := pow_eq_one_of_trace hz
  simp only [units_pow_iff hiff]
  rcases golden_trace_cases hint h1 h2 with
    h | h | h | h | h | h | h
  · exact Or.inl (k0 h)
  · exact Or.inr (Or.inl (k1 (Or.inl h)))
  · exact Or.inr (Or.inl (k1 (Or.inr h)))
  · exact Or.inl (k2 (Or.inl h))
  · exact Or.inl (k2 (Or.inr h))
  · exact Or.inr (Or.inr (k10 (Or.inl h)))
  · exact Or.inr (Or.inr (k10 (Or.inr h)))

end SymplecticReflectionGroup
