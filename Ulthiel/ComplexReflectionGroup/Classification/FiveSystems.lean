/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.FourSystems

/-!
# The indecomposable `5`-systems

The classification of the indecomposable `5`-systems [LT, Theorem 8.17]: `D_m^{(5)}`, `H₃`,
`J₃^{(5)}` and `H₄` (`fiveSystem_classification`). It is a step of the classification of the
primitive groups of rank at least `3` whose reflections have order `2`, and it identifies the
models of `H₃`, `J₃^{(5)}` and `H₄` in `J3Existence` and `StarGenerators`.

The basic step determines the inner products of a root with the five roots of a `5`-star
`D_2^{(5)}` [LT, Lemma 8.9] (`starPair`). If `L` contains `D_3^{(5)}`, a maximal `D_m^{(5)}` is all
of `L` (`fiveSystem_dFive`). Otherwise all lines are described in a `5`-star frame `e₀, e₁`: the
lines of an `H₃` through the star are given by a unit vector `u ⟂ e₀, e₁` (`zA`, `zB`), and two such
directions have inner product `1`, `cos 72°`, `cos 144°`, `κ₀` or `κ̄₀` (`kappa_cases`). This replaces
the group-theoretic arguments of [LT, Corollary 8.14, Theorem 8.15, Corollary 8.16]. [LT] leave
the proof of Theorem 8.17 as an exercise. Apart from [LT, §8.4, Lemma 8.9] and
[LT, proofs of Lemmas 8.8 and 8.9 and Theorem 8.10], the arguments are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Real

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section FifthRoots

/-- The fifth roots of unity `e k = exp(2πik/5)`. -/
noncomputable def fifthRoot (k : ℕ) : ℂ := Complex.exp (((2 * π * k / 5 : ℝ) : ℂ) * Complex.I)

theorem fifthRoot_pow_five (k : ℕ) : fifthRoot k ^ 5 = 1 := by
  rw [fifthRoot, ← Complex.exp_nat_mul]
  have : ((5 : ℕ) : ℂ) * (((2 * π * k / 5 : ℝ) : ℂ) * Complex.I) = k * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_nat_mul_two_pi_mul_I]

theorem fifthRoot_re (k : ℕ) : (fifthRoot k).re = Real.cos (2 * π * k / 5) := by
  rw [fifthRoot, Complex.exp_ofReal_mul_I_re]

theorem fifthRoot_im (k : ℕ) : (fifthRoot k).im = Real.sin (2 * π * k / 5) := by
  rw [fifthRoot, Complex.exp_ofReal_mul_I_im]

theorem fifthRoot_add_five (k : ℕ) : fifthRoot (k + 5) = fifthRoot k := by
  apply Complex.ext
  · rw [fifthRoot_re, fifthRoot_re]
    rw [show 2 * π * ((k + 5 : ℕ) : ℝ) / 5 = 2 * π * k / 5 + 2 * π by push_cast; ring,
      Real.cos_add_two_pi]
  · rw [fifthRoot_im, fifthRoot_im]
    rw [show 2 * π * ((k + 5 : ℕ) : ℝ) / 5 = 2 * π * k / 5 + 2 * π by push_cast; ring,
      Real.sin_add_two_pi]

/-- The real and imaginary parts of the fifth roots of unity, in terms of `c = cos(π/5)` and
`s = sin(π/5)`. -/
theorem fifthRoot_values :
    (fifthRoot 0).re = 1 ∧ (fifthRoot 0).im = 0 ∧
    (fifthRoot 1).re = 2 * Real.cos (π / 5) ^ 2 - 1 ∧
      (fifthRoot 1).im = 2 * Real.sin (π / 5) * Real.cos (π / 5) ∧
    (fifthRoot 2).re = -Real.cos (π / 5) ∧ (fifthRoot 2).im = Real.sin (π / 5) ∧
    (fifthRoot 3).re = -Real.cos (π / 5) ∧ (fifthRoot 3).im = -Real.sin (π / 5) ∧
    (fifthRoot 4).re = 2 * Real.cos (π / 5) ^ 2 - 1 ∧
      (fifthRoot 4).im = -(2 * Real.sin (π / 5) * Real.cos (π / 5)) := by
  simp only [fifthRoot_re, fifthRoot_im, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 2 * π * 1 / 5 = 2 * (π / 5) by ring, Real.cos_two_mul]
  · rw [show 2 * π * 1 / 5 = 2 * (π / 5) by ring, Real.sin_two_mul]
  · rw [show 2 * π * 2 / 5 = π - π / 5 by ring, Real.cos_pi_sub]
  · rw [show 2 * π * 2 / 5 = π - π / 5 by ring, Real.sin_pi_sub]
  · rw [show 2 * π * 3 / 5 = π / 5 + π by ring, Real.cos_add_pi]
  · rw [show 2 * π * 3 / 5 = π / 5 + π by ring, Real.sin_add_pi]
  · rw [show 2 * π * 4 / 5 = -(2 * (π / 5)) + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_neg, Real.cos_two_mul]
  · rw [show 2 * π * 4 / 5 = -(2 * (π / 5)) + 2 * π by ring, Real.sin_add_two_pi,
      Real.sin_neg, Real.sin_two_mul]


theorem conj_mul_self_of_pow_five {ε : ℂ} (h : ε ^ 5 = 1) : starRingEnd ℂ ε * ε = 1 := by
  rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) h]; simp

/-- `ζ = e^{2πi/5}`. -/
noncomputable abbrev zeta5 : ℂ := fifthRoot 1

theorem fifthRoot_eq_pow (k : ℕ) : fifthRoot k = zeta5 ^ k := by
  simp only [zeta5, fifthRoot]
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem zeta5_pow_five : zeta5 ^ 5 = 1 := fifthRoot_pow_five 1

theorem isPrimitiveRoot_zeta5 : IsPrimitiveRoot zeta5 5 := by
  have := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  convert this using 1
  simp only [zeta5, fifthRoot]
  congr 1; push_cast; ring

theorem zeta5_add_pow_four : zeta5 + zeta5 ^ 4 = (((√5 - 1) / 2 : ℝ) : ℂ) := by
  obtain ⟨-, -, h1r, h1i, -, -, -, -, h4r, h4i⟩ := fifthRoot_values
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [← fifthRoot_eq_pow]
  apply Complex.ext
  · rw [Complex.add_re, h1r, h4r, Complex.ofReal_re, Real.cos_pi_div_five]
    linear_combination (1 / 4 : ℝ) * h5
  · rw [Complex.add_im, h1i, h4i, Complex.ofReal_im]; ring

theorem zeta5_sq_add_cube : zeta5 ^ 2 + zeta5 ^ 3 = ((-(1 + √5) / 2 : ℝ) : ℂ) := by
  obtain ⟨-, -, -, -, h2r, h2i, h3r, h3i, -, -⟩ := fifthRoot_values
  rw [← fifthRoot_eq_pow, ← fifthRoot_eq_pow]
  apply Complex.ext
  · rw [Complex.add_re, h2r, h3r, Complex.ofReal_re, Real.cos_pi_div_five]; ring
  · rw [Complex.add_im, h2i, h3i, Complex.ofReal_im]; ring

theorem conj_zeta5_pow (k : ℕ) : starRingEnd ℂ (zeta5 ^ k) = zeta5 ^ (4 * k) := by
  have h := conj_mul_self_of_pow_five zeta5_pow_five
  have hc : starRingEnd ℂ zeta5 = zeta5 ^ 4 := by
    linear_combination (-(starRingEnd ℂ zeta5)) * zeta5_pow_five + zeta5 ^ 4 * h
  rw [map_pow, hc, ← pow_mul]

theorem zeta5_pow_mod (k : ℕ) : zeta5 ^ k = zeta5 ^ (k % 5) := by
  conv_lhs => rw [← Nat.mod_add_div k 5, pow_add, pow_mul, zeta5_pow_five, one_pow, mul_one]

theorem zeta5_pow_eq_of_mod {a b : ℕ} (h : a % 5 = b % 5) : zeta5 ^ a = zeta5 ^ b := by
  rw [zeta5_pow_mod a, zeta5_pow_mod b, h]

end FifthRoots

section FiveStar

/-- `|α - ē β|²` for the fifth root `e`. -/
noncomputable def starValue (α β : ℂ) (k : ℕ) : ℝ :=
  ‖α - starRingEnd ℂ (fifthRoot k) * β‖ ^ 2

theorem norm_fifthRoot (k : ℕ) : ‖fifthRoot k‖ = 1 :=
  norm_eq_one_of_pow (by norm_num) (fifthRoot_pow_five k)

theorem starValue_eq (α β : ℂ) (k : ℕ) :
    starValue α β k = ‖α‖ ^ 2 + ‖β‖ ^ 2 - 2 * ((fifthRoot k).re *
      (starRingEnd ℂ α * β).re + (fifthRoot k).im * (starRingEnd ℂ α * β).im) := by
  rw [starValue, norm_sub_sq_eq, norm_mul, Complex.norm_conj, norm_fifthRoot, one_mul]
  congr 2
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

set_option maxHeartbeats 0 in
/-- The integer solutions of the relations of `starValue_cases`. -/
theorem five_star_int {p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 : ℤ}
    (hq0 : (q0 = 0 ∧ (p0 = 0 ∨ p0 = 2 ∨ p0 = 4 ∨ p0 = 8)) ∨ (p0 = 3 ∧ (q0 = 1 ∨ q0 = -1)))
    (hq1 : (q1 = 0 ∧ (p1 = 0 ∨ p1 = 2 ∨ p1 = 4 ∨ p1 = 8)) ∨ (p1 = 3 ∧ (q1 = 1 ∨ q1 = -1)))
    (hq2 : (q2 = 0 ∧ (p2 = 0 ∨ p2 = 2 ∨ p2 = 4 ∨ p2 = 8)) ∨ (p2 = 3 ∧ (q2 = 1 ∨ q2 = -1)))
    (hq3 : (q3 = 0 ∧ (p3 = 0 ∨ p3 = 2 ∨ p3 = 4 ∨ p3 = 8)) ∨ (p3 = 3 ∧ (q3 = 1 ∨ q3 = -1)))
    (hq4 : (q4 = 0 ∧ (p4 = 0 ∨ p4 = 2 ∨ p4 = 4 ∨ p4 = 8)) ∨ (p4 = 3 ∧ (q4 = 1 ∨ q4 = -1)))
    (I1 : 2 * (p1 - p4) = (p2 - p3) + 5 * (q2 - q3) ∧ 2 * (q1 - q4) = (p2 - p3) + (q2 - q3))
    (I2 : 4 * p0 - (p1 + p4) - 5 * (q1 + q4) - (p2 + p3) + 5 * (q2 + q3) = 0 ∧
      4 * q0 - (p1 + p4) - (q1 + q4) + (p2 + p3) - (q2 + q3) = 0)
    (n0 : ¬ (p0 = 8 ∧ q0 = 0)) (n1 : ¬ (p1 = 8 ∧ q1 = 0)) (n2 : ¬ (p2 = 8 ∧ q2 = 0))
    (n3 : ¬ (p3 = 8 ∧ q3 = 0)) (n4 : ¬ (p4 = 8 ∧ q4 = 0))
    (hnc : ¬ (p0 = p2 ∧ q0 = q2 ∧ p2 = p3 ∧ q2 = q3)) :
    (p0 = 0 ∧ q0 = 0 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 3 ∧ q2 = 1 ∧ p3 = 3 ∧ q3 = 1 ∧ p4 = 2 ∧ q4 = 0) ∨
      (p0 = 2 ∧ q0 = 0 ∧ p1 = 0 ∧ q1 = 0 ∧ p2 = 2 ∧ q2 = 0 ∧ p3 = 3 ∧ q3 = 1 ∧ p4 = 3 ∧ q4 = 1) ∨
      (p0 = 3 ∧ q0 = 1 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 0 ∧ q2 = 0 ∧ p3 = 2 ∧ q3 = 0 ∧ p4 = 3 ∧ q4 = 1) ∨
      (p0 = 3 ∧ q0 = 1 ∧ p1 = 3 ∧ q1 = 1 ∧ p2 = 2 ∧ q2 = 0 ∧ p3 = 0 ∧ q3 = 0 ∧ p4 = 2 ∧ q4 = 0) ∨
      (p0 = 2 ∧ q0 = 0 ∧ p1 = 3 ∧ q1 = 1 ∧ p2 = 3 ∧ q2 = 1 ∧ p3 = 2 ∧ q3 = 0 ∧ p4 = 0 ∧ q4 = 0) ∨
      (p0 = 0 ∧ q0 = 0 ∧ p1 = 3 ∧ q1 = -1 ∧ p2 = 2 ∧ q2 = 0 ∧ p3 = 2 ∧ q3 = 0 ∧ p4 = 3 ∧ q4 = -1) ∨
      (p0 = 3 ∧ q0 = -1 ∧ p1 = 0 ∧ q1 = 0 ∧ p2 = 3 ∧ q2 = -1 ∧ p3 = 2 ∧ q3 = 0 ∧ p4 = 2 ∧ q4 = 0) ∨
      (p0 = 2 ∧ q0 = 0 ∧ p1 = 3 ∧ q1 = -1 ∧ p2 = 0 ∧ q2 = 0 ∧ p3 = 3 ∧ q3 = -1 ∧ p4 = 2 ∧ q4 = 0) ∨
      (p0 = 2 ∧ q0 = 0 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 3 ∧ q2 = -1 ∧ p3 = 0 ∧ q3 = 0 ∧ p4 = 3 ∧ q4 = -1) ∨
      (p0 = 3 ∧ q0 = -1 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 2 ∧ q2 = 0 ∧ p3 = 3 ∧ q3 = -1 ∧ p4 = 0 ∧ q4 = 0) ∨
      (p0 = 3 ∧ q0 = 1 ∧ p1 = 4 ∧ q1 = 0 ∧ p2 = 2 ∧ q2 = 0 ∧ p3 = 2 ∧ q3 = 0 ∧ p4 = 4 ∧ q4 = 0) ∨
      (p0 = 4 ∧ q0 = 0 ∧ p1 = 3 ∧ q1 = 1 ∧ p2 = 4 ∧ q2 = 0 ∧ p3 = 2 ∧ q3 = 0 ∧ p4 = 2 ∧ q4 = 0) ∨
      (p0 = 2 ∧ q0 = 0 ∧ p1 = 4 ∧ q1 = 0 ∧ p2 = 3 ∧ q2 = 1 ∧ p3 = 4 ∧ q3 = 0 ∧ p4 = 2 ∧ q4 = 0) ∨
      (p0 = 2 ∧ q0 = 0 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 4 ∧ q2 = 0 ∧ p3 = 3 ∧ q3 = 1 ∧ p4 = 4 ∧ q4 = 0) ∨
      (p0 = 4 ∧ q0 = 0 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 2 ∧ q2 = 0 ∧ p3 = 4 ∧ q3 = 0 ∧ p4 = 3 ∧ q4 = 1) ∨
      (p0 = 3 ∧ q0 = -1 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 4 ∧ q2 = 0 ∧ p3 = 4 ∧ q3 = 0 ∧ p4 = 2 ∧ q4 = 0) ∨
      (p0 = 2 ∧ q0 = 0 ∧ p1 = 3 ∧ q1 = -1 ∧ p2 = 2 ∧ q2 = 0 ∧ p3 = 4 ∧ q3 = 0 ∧ p4 = 4 ∧ q4 = 0) ∨
      (p0 = 4 ∧ q0 = 0 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 3 ∧ q2 = -1 ∧ p3 = 2 ∧ q3 = 0 ∧ p4 = 4 ∧ q4 = 0) ∨
      (p0 = 4 ∧ q0 = 0 ∧ p1 = 4 ∧ q1 = 0 ∧ p2 = 2 ∧ q2 = 0 ∧ p3 = 3 ∧ q3 = -1 ∧ p4 = 2 ∧ q4 = 0) ∨
      (p0 = 2 ∧ q0 = 0 ∧ p1 = 4 ∧ q1 = 0 ∧ p2 = 4 ∧ q2 = 0 ∧ p3 = 2 ∧ q3 = 0 ∧ p4 = 3 ∧ q4 = -1) := by
  obtain ⟨I1a, I1b⟩ := I1
  obtain ⟨I2a, I2b⟩ := I2
  rcases hq2 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  rcases hq3 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  rcases hq1 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  rcases hq4 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  (try (exfalso; clear hq0 I2a I2b hnc n0; omega)) <;>
  rcases hq0 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  first | (exfalso; omega) | norm_num

/-- [LT, proof of Lemma 8.9] The values `n_k = |α - ē_k β|²` of a root against the five roots
of a `5`-star, if they are angle values other than `4` and `ᾱ β ≠ 0`: their sum `S` and the sum
`S₂` of their squares are those of `(0, 1, τ², τ², 1)` or `(0, τ⁻², 1, 1, τ⁻²)` up to rotation
(and some `n_k` vanishes), or of `(τ², 2, 1, 1, 2)` or `(τ⁻², 1, 2, 2, 1)`. -/
theorem starValue_cases {α β : ℂ} (hw : starRingEnd ℂ α * β ≠ 0)
    (hv : ∀ k, IsAngleValue (starValue α β k)) (h4 : ∀ k, starValue α β k ≠ 4) :
    let S := starValue α β 0 + starValue α β 1 + starValue α β 2 + starValue α β 3 +
      starValue α β 4
    let S₂ := starValue α β 0 ^ 2 + starValue α β 1 ^ 2 + starValue α β 2 ^ 2 +
      starValue α β 3 ^ 2 + starValue α β 4 ^ 2
    ((∃ k, starValue α β k = 0) ∧ (S = 5 + √5 ∨ S = 5 - √5)) ∨
    (S = (15 + √5) / 2 ∧ S₂ = (27 + 3 * √5) / 2) ∨
    (S = (15 - √5) / 2 ∧ S₂ = (27 - 3 * √5) / 2) := by
  intro S S₂
  obtain ⟨h0r, h0i, h1r, h1i, h2r, h2i, h3r, h3i, h4r, h4i⟩ := fifthRoot_values
  set c := Real.cos (π / 5) with hc
  set sn := Real.sin (π / 5) with hsn
  have hc' : c = (1 + √5) / 4 := Real.cos_pi_div_five
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < sn := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  set P := (starRingEnd ℂ α * β).re
  set Q := (starRingEnd ℂ α * β).im
  set n := ‖α‖ ^ 2 + ‖β‖ ^ 2
  have e0 := starValue_eq α β 0
  have e1 := starValue_eq α β 1
  have e2 := starValue_eq α β 2
  have e3 := starValue_eq α β 3
  have e4 := starValue_eq α β 4
  rw [h0r, h0i] at e0; rw [h1r, h1i] at e1; rw [h2r, h2i] at e2; rw [h3r, h3i] at e3
  rw [h4r, h4i] at e4
  have hc4 : 4 * c ^ 2 - 2 * c - 1 = 0 := by rw [hc']; linear_combination (1 / 4) * h5
  -- The two relations over `ℚ(√5)`.
  have R1 : starValue α β 1 - starValue α β 4 =
      ((1 + √5) / 2) * (starValue α β 2 - starValue α β 3) := by
    rw [e1, e4, e2, e3, show (1 + √5) / 2 = 2 * c by rw [hc']; ring]; ring
  have R2c : starValue α β 0 - c * (starValue α β 1 + starValue α β 4) +
      (c - 1 / 2) * (starValue α β 2 + starValue α β 3) = 0 := by
    rw [e0, e1, e4, e2, e3]; linear_combination (P * (2 * c + 2)) * hc4
  have R2 : starValue α β 0 - ((1 + √5) / 4) * (starValue α β 1 + starValue α β 4) +
      ((√5 - 1) / 4) * (starValue α β 2 + starValue α β 3) = 0 := by
    rw [show (√5 - 1) / 4 = c - 1 / 2 by rw [hc']; ring, ← hc']; exact R2c
  -- Not all values are equal.
  have hnc : ¬ (starValue α β 0 = starValue α β 2 ∧ starValue α β 2 = starValue α β 3) := by
    rintro ⟨h02, h23⟩
    have hQ : Q = 0 := by
      have : sn * Q = 0 := by linarith [e2, e3]
      exact (mul_eq_zero.mp this).resolve_left hs0.ne'
    have hP : P = 0 := by
      have : P * (1 + c) = 0 := by
        have h02' := h02
        rw [e0, e2] at h02'
        linear_combination (-1 / 2) * h02' + sn * hQ
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · rw [hc'] at h; nlinarith [Real.sqrt_nonneg 5]
    exact hw (Complex.ext (by rw [Complex.zero_re]; exact hP) (by rw [Complex.zero_im]; exact hQ))
  -- Integer coordinates.
  obtain ⟨p0, q0, hp0, hq0⟩ := (hv 0).exists_int
  obtain ⟨p1, q1, hp1, hq1⟩ := (hv 1).exists_int
  obtain ⟨p2, q2, hp2, hq2⟩ := (hv 2).exists_int
  obtain ⟨p3, q3, hp3, hq3⟩ := (hv 3).exists_int
  obtain ⟨p4, q4, hp4, hq4⟩ := (hv 4).exists_int
  rw [hp1, hp4, hp2, hp3] at R1
  rw [hp0, hp1, hp4, hp2, hp3] at R2
  have I1 := eq_of_add_mul_sqrt_five (p := 2 * (p1 - p4)) (q := 2 * (q1 - q4))
    (P := (p2 - p3) + 5 * (q2 - q3)) (Q := (p2 - p3) + (q2 - q3)) (by
      push_cast; linear_combination 4 * R1 + ((q2 : ℝ) - q3) * h5)
  have I2 := eq_of_add_mul_sqrt_five
    (p := 4 * p0 - (p1 + p4) - 5 * (q1 + q4) - (p2 + p3) + 5 * (q2 + q3))
    (q := 4 * q0 - (p1 + p4) - (q1 + q4) + (p2 + p3) - (q2 + q3)) (P := 0) (Q := 0) (by
      push_cast; linear_combination 8 * R2 - (((q2 : ℝ) + q3) - (q1 + q4)) * h5)
  have hn4 : ∀ k, ∀ p q : ℤ, starValue α β k = (p + q * √5) / 2 → ¬ (p = 8 ∧ q = 0) := by
    rintro k p q hk ⟨rfl, rfl⟩; apply h4 k; rw [hk]; norm_num
  have n0 := hn4 0 p0 q0 hp0
  have n1 := hn4 1 p1 q1 hp1
  have n2 := hn4 2 p2 q2 hp2
  have n3 := hn4 3 p3 q3 hp3
  have n4 := hn4 4 p4 q4 hp4
  have hnc' : ¬ (p0 = p2 ∧ q0 = q2 ∧ p2 = p3 ∧ q2 = q3) := by
    rintro ⟨a, b, c', d⟩; apply hnc; rw [hp0, hp2, hp3, a, b, c', d]; exact ⟨rfl, rfl⟩
  have key := five_star_int hq0 hq1 hq2 hq3 hq4 ⟨I1.1, I1.2⟩ ⟨I2.1, I2.2⟩ n0 n1 n2 n3 n4 hnc'
  rcases key with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨0, by rw [hp0]; simp [*]⟩, by left; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨1, by rw [hp1]; simp [*]⟩, by left; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨2, by rw [hp2]; simp [*]⟩, by left; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨3, by rw [hp3]; simp [*]⟩, by left; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨4, by rw [hp4]; simp [*]⟩, by left; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨0, by rw [hp0]; simp [*]⟩, by right; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨1, by rw [hp1]; simp [*]⟩, by right; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨2, by rw [hp2]; simp [*]⟩, by right; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨3, by rw [hp3]; simp [*]⟩, by right; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inl ⟨⟨4, by rw [hp4]; simp [*]⟩, by right; simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring⟩
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inl ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inl ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inl ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inl ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inl ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inr ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inr ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inr ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inr ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
    exact Or.inr (Or.inr ⟨by simp only [S]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring, by simp only [S₂]; rw [hp0, hp1, hp2, hp3, hp4]; simp only [*]; push_cast; ring_nf; rw [h5]; ring⟩)
/-- `∑ n_k = 5 (|α|² + |β|²)` and `∑ n_k² = 5 (|α|² + |β|²)² + 10 |α|² |β|²`. -/
theorem starValue_sums (α β : ℂ) :
    starValue α β 0 + starValue α β 1 + starValue α β 2 + starValue α β 3 + starValue α β 4 =
      5 * (‖α‖ ^ 2 + ‖β‖ ^ 2) ∧
    starValue α β 0 ^ 2 + starValue α β 1 ^ 2 + starValue α β 2 ^ 2 + starValue α β 3 ^ 2 +
      starValue α β 4 ^ 2 = 5 * (‖α‖ ^ 2 + ‖β‖ ^ 2) ^ 2 + 10 * (‖α‖ ^ 2 * ‖β‖ ^ 2) := by
  obtain ⟨h0r, h0i, h1r, h1i, h2r, h2i, h3r, h3i, h4r, h4i⟩ := fifthRoot_values
  set c := Real.cos (π / 5)
  set sn := Real.sin (π / 5)
  have hc' : c = (1 + √5) / 4 := Real.cos_pi_div_five
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc4 : 4 * c ^ 2 - 2 * c - 1 = 0 := by rw [hc']; linear_combination (1 / 4) * h5
  have hsc : sn ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hw : (starRingEnd ℂ α * β).re ^ 2 + (starRingEnd ℂ α * β).im ^ 2 = ‖α‖ ^ 2 * ‖β‖ ^ 2 := by
    rw [← sq_norm_eq, norm_mul, Complex.norm_conj, mul_pow]
  have e0 := starValue_eq α β 0
  have e1 := starValue_eq α β 1
  have e2 := starValue_eq α β 2
  have e3 := starValue_eq α β 3
  have e4 := starValue_eq α β 4
  rw [h0r, h0i] at e0; rw [h1r, h1i] at e1; rw [h2r, h2i] at e2; rw [h3r, h3i] at e3
  rw [h4r, h4i] at e4
  set P := (starRingEnd ℂ α * β).re
  set Q := (starRingEnd ℂ α * β).im
  constructor
  · rw [e0, e1, e2, e3, e4]; linear_combination (-2 * P) * hc4
  · rw [e0, e1, e2, e3, e4, ← hw]
    linear_combination (-(4 * (‖α‖ ^ 2 + ‖β‖ ^ 2) * P) + (8 * c ^ 2 + 4 * c - 2) * P ^ 2 -
      (8 * c ^ 2 + 4 * c - 2) * Q ^ 2) * hc4 + (32 * c ^ 2 + 8) * Q ^ 2 * hsc

/-- [LT, Lemma 8.9] The coordinates `α, β ≠ 0` of a root against a `5`-star: either
`β = e_k α` with `|α|² = (5 ± √5)/10`, or `|α|² |β|² = 1/5` and `|α|² + |β|² = (15 ± √5)/10`. -/
theorem starPair {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hv : ∀ k, IsAngleValue (starValue α β k)) (h4 : ∀ k, starValue α β k ≠ 4) :
    (∃ k, β = fifthRoot k * α ∧ (‖α‖ ^ 2 = (5 + √5) / 10 ∨ ‖α‖ ^ 2 = (5 - √5) / 10)) ∨
    (‖α‖ ^ 2 * ‖β‖ ^ 2 = 1 / 5 ∧
      (‖α‖ ^ 2 + ‖β‖ ^ 2 = (15 + √5) / 10 ∨ ‖α‖ ^ 2 + ‖β‖ ^ 2 = (15 - √5) / 10)) := by
  have hw : starRingEnd ℂ α * β ≠ 0 := mul_ne_zero (by simpa using hα) hβ
  obtain ⟨hS, hS₂⟩ := starValue_sums α β
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases starValue_cases hw hv h4 with ⟨⟨k, hk⟩, hSv⟩ | ⟨hSv, hS₂v⟩ | ⟨hSv, hS₂v⟩
  · left
    have hβk : β = fifthRoot k * α := by
      have h0 : α - starRingEnd ℂ (fifthRoot k) * β = 0 := by
        have := hk; rw [starValue] at this
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
      have hn : fifthRoot k * starRingEnd ℂ (fifthRoot k) = 1 := by
        rw [Complex.mul_conj', norm_fifthRoot]; simp
      linear_combination (-(fifthRoot k)) * h0 - β * hn
    refine ⟨k, hβk, ?_⟩
    have hn : ‖β‖ = ‖α‖ := by rw [hβk, norm_mul, norm_fifthRoot, one_mul]
    rw [hS, hn] at hSv
    rcases hSv with h | h
    · left; linarith
    · right; linarith
  all_goals
    right
    rw [hS] at hSv
    rw [hS₂] at hS₂v
    refine ⟨?_, ?_⟩
  · have hn : ‖α‖ ^ 2 + ‖β‖ ^ 2 = (15 + √5) / 10 := by linarith
    rw [hn] at hS₂v; nlinarith [h5]
  · left; linarith
  · have hn : ‖α‖ ^ 2 + ‖β‖ ^ 2 = (15 - √5) / 10 := by linarith
    rw [hn] at hS₂v; nlinarith [h5]
  · right; linarith

/-- The pair condition of `starPair` on the squared absolute values. -/
def StarPairCond (a b : ℝ) : Prop :=
  (a = b ∧ (a = (5 + √5) / 10 ∨ a = (5 - √5) / 10)) ∨
    (a * b = 1 / 5 ∧ (a + b = (15 + √5) / 10 ∨ a + b = (15 - √5) / 10))

theorem StarPairCond.symm {a b : ℝ} (h : StarPairCond a b) : StarPairCond b a := by
  rcases h with ⟨rfl, h⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨by linarith, by rcases h' with h' | h' <;> [left; right] <;> linarith⟩

/-- [LT, proof of Theorem 8.10] Three coordinates of total weight at most `2`, pairwise subject to
`StarPairCond`, are all equal to `(5 - √5)/10`. -/
theorem star_triple {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c ≤ 2)
    (hab : StarPairCond a b) (hac : StarPairCond a c) (hbc : StarPairCond b c) :
    a = (5 - √5) / 10 ∧ b = (5 - √5) / 10 ∧ c = (5 - √5) / 10 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5l : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5u : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  -- Values in `{A, B}` with `A B = 1/5`, `A + B = 1`.
  have hval : ∀ x : ℝ, (x = (5 + √5) / 10 ∨ x = (5 - √5) / 10) → x * x ≠ 1 / 5 := by
    rintro x (rfl | rfl) h <;> nlinarith
  have hinv : ∀ x y : ℝ, (x = (5 + √5) / 10 ∨ x = (5 - √5) / 10) → x * y = 1 / 5 →
      x + y ≠ (15 + √5) / 10 ∧ x + y ≠ (15 - √5) / 10 := by
    rintro x y (rfl | rfl) h <;>
    · have hy : y = (5 - √5) / 10 ∨ y = (5 + √5) / 10 := by
        first
        | (left; have : (5 + √5) / 10 * (y - (5 - √5) / 10) = 0 := by nlinarith
           rcases mul_eq_zero.mp this with h' | h'
           · nlinarith
           · linarith)
        | (right; have : (5 - √5) / 10 * (y - (5 + √5) / 10) = 0 := by nlinarith
           rcases mul_eq_zero.mp this with h' | h'
           · nlinarith
           · linarith)
      rcases hy with rfl | rfl <;> constructor <;> intro h' <;> nlinarith
  have hsq : ∀ x : ℝ, 0 < x → x * x = 1 / 5 → x + x ≠ (15 + √5) / 10 ∧ x + x ≠ (15 - √5) / 10 := by
    intro x hx h
    constructor <;> intro h' <;> nlinarith
  -- A pair of type `P` is impossible.
  have noP : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z → x * y = 1 / 5 →
      (x + y = (15 + √5) / 10 ∨ x + y = (15 - √5) / 10) → StarPairCond x z →
      StarPairCond y z → False := by
    intro x y z hx hy hz hxy hsum hxz hyz
    rcases hxz with ⟨hxz, hx'⟩ | ⟨hxz, hxz'⟩ <;> rcases hyz with ⟨hyz, hy'⟩ | ⟨hyz, hyz'⟩
    · subst hxz hyz; exact hval _ hx' hxy
    · subst hxz
      have := hinv x y hx' hxy; rcases hsum with h | h
      · exact this.1 h
      · exact this.2 h
    · subst hyz
      have := hinv y x hy' (by linarith); rcases hsum with h | h
      · exact this.1 (by linarith)
      · exact this.2 (by linarith)
    · have hxy' : x = y := by
        have : z * (x - y) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · linarith
      subst hxy'
      have := hsq x hx hxy
      rcases hsum with h | h
      · exact this.1 h
      · exact this.2 h
  rcases hab with ⟨rfl, h1⟩ | ⟨h1, h1'⟩
  · rcases hac with ⟨rfl, -⟩ | ⟨h2, h2'⟩
    · rcases h1 with h1 | h1
      · exfalso; rw [h1] at hs; nlinarith
      · exact ⟨h1, h1, h1⟩
    · exact (noP ha hc ha h2 h2' (Or.inl ⟨rfl, h1⟩) (StarPairCond.symm hbc)).elim
  · exact (noP ha hb hc h1 h1' hac hbc).elim

end FiveStar

section DFive


theorem fifthRoot_one_re : (fifthRoot 1).re = (√5 - 1) / 4 := by
  rw [fifthRoot_values.2.2.1, Real.cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 8) * h5

/-- [LT, proof of Theorem 8.10] `|1 - τ⁻² (1 - e₄) (1 - ē₁)|² = (5 - √5)/2`, where
`τ⁻² = (5 - √5)/10` is the value `|α|²` of `coords_of_dFive`. -/
theorem five_witness_norm :
    ‖1 - (((5 - √5) / 10 : ℝ) : ℂ) * (1 - fifthRoot 4) * (1 - starRingEnd ℂ (fifthRoot 1))‖ ^ 2 =
      (5 - √5) / 2 := by
  obtain ⟨-, -, h1r, h1i, -, -, -, -, h4r, h4i⟩ := fifthRoot_values
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    h1r, h1i, h4r, h4i]
  have hc' : Real.cos (π / 5) = (1 + √5) / 4 := Real.cos_pi_div_five
  have hsc := Real.sin_sq_add_cos_sq (π / 5)
  rw [hc'] at hsc ⊢
  set s := Real.sin (π / 5)
  set t := √5
  have h5 : t ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1/10*s^2*t + 3/10*s^2 - 1/40*t + 15/8) * hsc +
    (1/1600*s^4*t^4 - 3/800*s^4*t^3 - 1/400*s^4*t^2 + 7/800*s^4*t + 91/1600*s^4 +
      1/12800*s^2*t^6 - 1/3200*s^2*t^5 - 47/12800*s^2*t^4 + 3/200*s^2*t^3 +
      499/12800*s^2*t^2 - 143/640*s^2*t + 463/2560*s^2 + 1/409600*t^8 - 1/204800*t^7 -
      43/204800*t^6 + 111/204800*t^5 + 649/102400*t^4 - 147/8192*t^3 - 589/8192*t^2 +
      8201/40960*t + 2751/81920) * h5

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

omit [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι] in
/-- A root `x` with a nonzero coordinate is not orthogonal to `D_n^{(5)}`. -/
theorem exists_dLines_five_not_isOrtho {x : V} {i j : ι} (hij : i ≠ j)
    (hi : inner ℂ (f i) x ≠ 0) : ∃ a ∈ dLines f 5, ¬ a ⟂ ℂ ∙ x := by
  by_contra! h
  have h1 := h _ ⟨i, j, hij, 1, one_pow 5, rfl⟩
  have h2 := h _ ⟨i, j, hij, fifthRoot 1, fifthRoot_pow_five 1, rfl⟩
  rw [Submodule.isOrtho_span] at h1 h2
  have e1 := h1 rfl rfl
  have e2 := h2 rfl rfl
  rw [inner_sub_left, inner_smul_left] at e1 e2
  simp only [map_one, one_mul] at e1
  have hne : (1 : ℂ) - starRingEnd ℂ (fifthRoot 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [Complex.sub_re, Complex.conj_re, fifthRoot_one_re, Complex.one_re, Complex.zero_re] at this
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  exact hi (by
    have : (1 - starRingEnd ℂ (fifthRoot 1)) * inner ℂ (f i) x = 0 := by
      linear_combination e2 - starRingEnd ℂ (fifthRoot 1) * e1
    exact (mul_eq_zero.mp this).resolve_left hne)

theorem starPairCond_of {α β : ℂ}
    (h : (∃ k, β = fifthRoot k * α ∧ (‖α‖ ^ 2 = (5 + √5) / 10 ∨ ‖α‖ ^ 2 = (5 - √5) / 10)) ∨
      (‖α‖ ^ 2 * ‖β‖ ^ 2 = 1 / 5 ∧
        (‖α‖ ^ 2 + ‖β‖ ^ 2 = (15 + √5) / 10 ∨ ‖α‖ ^ 2 + ‖β‖ ^ 2 = (15 - √5) / 10))) :
    StarPairCond (‖α‖ ^ 2) (‖β‖ ^ 2) := by
  rcases h with ⟨k, rfl, hk⟩ | h
  · left; rw [norm_mul, norm_fifthRoot, one_mul]; exact ⟨rfl, hk⟩
  · exact Or.inr h

omit [Fintype ι] in
/-- [LT, Lemma 8.9] `starPair` for the coordinates of a root of a `5`-system containing
`D_n^{(5)}`. -/
theorem starPair_of_dFive (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hDL : dLines f 5 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L)
    (hxD : ℂ ∙ x ∉ dLines f 5) {h j : ι} (hhj : h ≠ j) (hh : inner ℂ (f h) x ≠ 0)
    (hj : inner ℂ (f j) x ≠ 0) :
    (∃ k, inner ℂ (f j) x = fifthRoot k * inner ℂ (f h) x ∧
      (‖inner ℂ (f h) x‖ ^ 2 = (5 + √5) / 10 ∨ ‖inner ℂ (f h) x‖ ^ 2 = (5 - √5) / 10)) ∨
    (‖inner ℂ (f h) x‖ ^ 2 * ‖inner ℂ (f j) x‖ ^ 2 = 1 / 5 ∧
      (‖inner ℂ (f h) x‖ ^ 2 + ‖inner ℂ (f j) x‖ ^ 2 = (15 + √5) / 10 ∨
        ‖inner ℂ (f h) x‖ ^ 2 + ‖inner ℂ (f j) x‖ ^ 2 = (15 - √5) / 10)) := by
  have hmem : ∀ k, ℂ ∙ (f h - fifthRoot k • f j) ∈ dLines f 5 := fun k =>
    ⟨h, j, hhj, _, fifthRoot_pow_five k, rfl⟩
  have hu : ∀ k, inner ℂ (f h - fifthRoot k • f j) (f h - fifthRoot k • f j) = (2 : ℂ) :=
    fun k => inner_self_sub_smul hf hhj (conj_mul_self_of_pow_five (fifthRoot_pow_five k))
  have he : ∀ k, starValue (inner ℂ (f h) x) (inner ℂ (f j) x) k =
      ‖inner ℂ (f h - fifthRoot k • f j) x‖ ^ 2 := fun k => by
    rw [starValue, inner_sub_left, inner_smul_left]
  refine starPair hh hj (fun k => ?_) (fun k => ?_) <;> rw [he]
  · exact isAngleValue_of_isKSystem le_rfl hL (hu k) hx2 (hDL (hmem k)) hxL
  · have hne : ℂ ∙ (f h - fifthRoot k • f j) ≠ ℂ ∙ x := fun heq => hxD (heq ▸ hmem k)
    have h5u : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    rcases norm_inner_sq_of_isKSystem le_rfl hL (hu k) hx2 (hDL (hmem k)) hxL hne with
      h0 | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0 | h0, -⟩ <;> rw [h0] <;> intro h4 <;>
      nlinarith [Real.sqrt_nonneg 5]

/-- [LT, proof of Theorem 8.10] Against `D_n^{(5)}`, `n ≥ 3`, a root with all coordinates
nonzero has coordinates `e_k α` with `|α|² = (5 - √5)/10`. -/
theorem coords_of_dFive (hf : Orthonormal ℂ f) (h3 : ∃ h j l : ι, h ≠ j ∧ h ≠ l ∧ j ≠ l)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L) (hDL : dLines f 5 ⊆ L) {x : V}
    (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) (hxD : ℂ ∙ x ∉ dLines f 5)
    (h0 : ∀ s, inner ℂ (f s) x ≠ 0) {h j : ι} (hhj : h ≠ j) :
    ‖inner ℂ (f h) x‖ ^ 2 = (5 - √5) / 10 ∧
      ∃ k, inner ℂ (f j) x = fifthRoot k * inner ℂ (f h) x := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hxx : ‖x‖ ^ 2 = 2 := norm_sq_of_inner_self (r := 2) (by rw [hx2]; simp)
  have hpos : ∀ l, 0 < ‖inner ℂ (f l) x‖ ^ 2 := fun l => by
    have := norm_pos_iff.mpr (h0 l); positivity
  have hP := fun {a b : ι} (hab : a ≠ b) =>
    starPair_of_dFive hf hL hDL hx2 hxL hxD hab (h0 a) (h0 b)
  obtain ⟨l, hlh, hlj⟩ : ∃ l, l ≠ h ∧ l ≠ j := by
    obtain ⟨p, q, r, hpq, hpr, hqr⟩ := h3
    by_contra! H
    by_cases hp : p = h
    · subst hp; exact hqr ((H q (Ne.symm hpq)).trans (H r (Ne.symm hpr)).symm)
    · by_cases hq : q = h
      · subst hq; exact hpr ((H p hp).trans (H r (Ne.symm hqr)).symm)
      · exact hpq ((H p hp).trans (H q hq).symm)
  have hB : ‖inner ℂ (f h) x‖ ^ 2 + ‖inner ℂ (f j) x‖ ^ 2 + ‖inner ℂ (f l) x‖ ^ 2 ≤ 2 := by
    have := hf.sum_inner_products_le (s := ({h, j, l} : Finset ι)) x
    rw [Finset.sum_insert (by simp [hhj, Ne.symm hlh]), Finset.sum_pair (Ne.symm hlj), hxx]
      at this
    linarith
  obtain ⟨hh, hj, -⟩ := star_triple (hpos h) (hpos j) (hpos l) hB (starPairCond_of (hP hhj))
    (starPairCond_of (hP (Ne.symm hlh))) (starPairCond_of (hP (Ne.symm hlj)))
  refine ⟨hh, ?_⟩
  rcases hP hhj with ⟨k, hk, -⟩ | ⟨hprod, -⟩
  · exact ⟨k, hk⟩
  · exfalso; rw [hh, hj] at hprod; nlinarith

omit [Fintype ι] in
/-- [LT, proof of Theorem 8.10] No root of a `5`-system containing `D_n^{(5)}` has coordinates
`α, ε₁ α, ε₂ α` with `|α|² = (5 - √5)/10` at three indices: reflecting `f_a - ε₂ e₄ f_c` in it
gives a root whose inner product with `f_a - ε₁ e₁ f_b` has `|·|² = (5 - √5)/2`. -/
theorem false_of_dFive_coords (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 5 L) (hDL : dLines f 5 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ))
    (hxL : ℂ ∙ x ∈ L) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {ε₁ ε₂ : ℂ}
    (h1 : ε₁ ^ 5 = 1) (h2 : ε₂ ^ 5 = 1) (hb : inner ℂ (f b) x = ε₁ * inner ℂ (f a) x)
    (hc : inner ℂ (f c) x = ε₂ * inner ℂ (f a) x)
    (hn : ‖inner ℂ (f a) x‖ ^ 2 = (5 - √5) / 10) : False := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  set α := inner ℂ (f a) x
  have hη₁ : (ε₁ * fifthRoot 1) ^ 5 = 1 := by rw [mul_pow, h1, fifthRoot_pow_five, one_mul]
  have hη₂ : (ε₂ * fifthRoot 4) ^ 5 = 1 := by rw [mul_pow, h2, fifthRoot_pow_five, one_mul]
  have hu2 := inner_self_sub_smul hf hab (conj_mul_self_of_pow_five hη₁)
  have hw2 := inner_self_sub_smul hf hac (conj_mul_self_of_pow_five hη₂)
  have huL : ℂ ∙ (f a - (ε₁ * fifthRoot 1) • f b) ∈ L := hDL ⟨a, b, hab, _, hη₁, rfl⟩
  have hwL : ℂ ∙ (f a - (ε₂ * fifthRoot 4) • f c) ∈ L := hDL ⟨a, c, hac, _, hη₂, rfl⟩
  set u := f a - (ε₁ * fifthRoot 1) • f b
  set w := f a - (ε₂ * fifthRoot 4) • f c
  have hyL := span_reflect_mem hL.2.1 hx2 hxL hwL
  set y := w - inner ℂ x w • x
  have hy2 : inner ℂ y y = (2 : ℂ) := by
    simp only [y, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hx2, hw2]
    rw [← inner_conj_symm x w, Complex.conj_conj]; ring
  have hv := isAngleValue_of_isKSystem le_rfl hL hu2 hy2 huL hyL
  have hc1 := conj_mul_self_of_pow_five h1
  have hc2 := conj_mul_self_of_pow_five h2
  have hux : inner ℂ u x = α * (1 - starRingEnd ℂ (fifthRoot 1)) := by
    simp only [u, inner_sub_left, inner_smul_left, hb, map_mul]
    linear_combination (-(starRingEnd ℂ (fifthRoot 1)) * α) * hc1
  have hxw : inner ℂ x w = starRingEnd ℂ α * (1 - fifthRoot 4) := by
    rw [← inner_conj_symm]
    simp only [w, inner_sub_left, inner_smul_left, hc, map_mul, map_sub, Complex.conj_conj]
    linear_combination (-(fifthRoot 4) * starRingEnd ℂ α) * hc2
  have huw : inner ℂ u w = 1 := by
    simp only [u, w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee, hac,
      hbc, Ne.symm hab]
    simp
  have huy : inner ℂ u y = 1 - (((5 - √5) / 10 : ℝ) : ℂ) * (1 - fifthRoot 4) *
      (1 - starRingEnd ℂ (fifthRoot 1)) := by
    simp only [y, inner_sub_right, inner_smul_right, huw, hux, hxw]
    rw [← hn, show ((‖α‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ α * α by
      rw [Complex.conj_mul']; push_cast; ring]
    ring
  rw [huy, five_witness_norm] at hv
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5l : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5u : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  rcases hv with h | h | h | h | h | h <;> nlinarith

end DFive

section DFiveMax

/-- [LT, proof of Theorem 8.10] If `m ≥ 3` is maximal with `D_m^{(5)} ⊆ L` for an
indecomposable `5`-system `L`, then `L = D_m^{(5)}`. -/
theorem eq_dLines_of_max_dFive {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L) (hind : ¬ IsDecomposable L)
    (hDL : dLines f 5 ⊆ L) (hmax : ∀ k, m < k → ¬ HasDLines 5 L k) : L = dLines f 5 := by
  have i01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have i02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have i12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hn2 : ∃ h j : Fin m, h ≠ j := ⟨_, _, i01⟩
  have h3 : ∃ h j l : Fin m, h ≠ j ∧ h ≠ l ∧ j ≠ l := ⟨_, _, _, i01, i02, i12⟩
  -- Every line with a nonzero coordinate lies in `D_m^{(5)}`.
  have hstep : ∀ ℓ ∈ L, (¬ ∀ i, ℓ ⟂ ℂ ∙ f i) → ℓ ∈ dLines f 5 := by
    intro ℓ hℓL hℓ
    obtain ⟨x, hx2, rfl⟩ := exists_root_of_mem hL.1 hℓL
    push Not at hℓ
    obtain ⟨i, hi⟩ := hℓ
    have hxi := inner_ne_zero_of_not_isOrtho hi
    by_contra hxD
    by_cases h0 : ∃ s, inner ℂ (f s) x = 0
    · obtain ⟨s, hs⟩ := h0
      obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j := by
        by_cases h : i = ⟨0, by omega⟩
        · exact ⟨_, h ▸ i01⟩
        · exact ⟨_, h⟩
      have hSL : dLines f 5 ∪ {ℂ ∙ x} ⊆ L :=
        Set.union_subset hDL (Set.singleton_subset_iff.mpr hℓL)
      set N := starClosure L (dLines f 5 ∪ {ℂ ∙ x}) with hN
      have hNL : N ⊆ L := starClosure_subset_of le_rfl hL.2.1 hSL
      have hXind : ¬ IsDecomposable (dLines f 5 ∪ {ℂ ∙ x}) := by
        rw [Set.union_singleton]
        obtain ⟨a, ha, hax⟩ := exists_dLines_five_not_isOrtho hij hxi
        exact not_isDecomposable_insert (not_isDecomposable_dLines hf (by simpa using hm)
          (by norm_num)) hxD ha hax
      have hNind := not_isDecomposable_starClosure hL.2.1 hSL hXind
      rcases dLines_extension_of_inner_eq_zero hf hn2 (k := 5) (m := 5) (by norm_num) le_rfl
        le_rfl hL hDL hx2 hℓL hxD hNind hs with ⟨-, -, h | h⟩ | ⟨j, g, hg, hfg, hxg⟩ | ⟨h, -⟩
      · norm_num at h
      · norm_num at h
      · have hNeq : N = starClosure N (dLines f 5 ∪ {ℂ ∙ x}) := starClosure_starClosure hL.2.1 hSL
        rw [hxg] at hNeq
        have hND := eq_dLines_extendFamily hf hn2 (by norm_num) hg hfg isStarClosed_starClosure
          hNeq
        exact hmax (m + 1) (by omega)
          (by simpa using hasDLines_of (orthonormal_extendFamily hf hg hfg) (hND ▸ hNL))
      · norm_num at h
    · push Not at h0
      obtain ⟨-, k₁, hk₁⟩ := coords_of_dFive hf h3 hL hDL hx2 hℓL hxD h0 i01
      obtain ⟨hn, k₂, hk₂⟩ := coords_of_dFive hf h3 hL hDL hx2 hℓL hxD h0 i02
      exact false_of_dFive_coords hf hL hDL hx2 hℓL i01 i02 i12 (fifthRoot_pow_five k₁)
        (fifthRoot_pow_five k₂) hk₁ hk₂ hn
  -- No line is orthogonal to all `f i`.
  have hD0 : ℂ ∙ (f ⟨0, by omega⟩ - (1 : ℂ) • f ⟨1, by omega⟩) ∈ dLines f 5 :=
    ⟨_, _, i01, 1, one_pow 5, rfl⟩
  have hall := not_forall_isOrtho hind (fun ℓ' hℓ' hn => by
      obtain ⟨h, j, -, ζ, -, rfl⟩ := hstep ℓ' hℓ' hn
      rw [Submodule.span_singleton_le_iff_mem]
      exact sub_mem (subset_span ⟨h, rfl⟩) (smul_mem _ _ (subset_span ⟨j, rfl⟩)))
    ⟨_, hDL hD0, fun h0 => by
      have := h0 ⟨0, by omega⟩
      rw [Submodule.isOrtho_span] at this
      have := this rfl rfl
      simp [inner_sub_left, orthonormal_iff_ite.mp hf] at this
      exact hf.ne_zero _ this⟩
  exact le_antisymm (fun ℓ hℓ => hstep ℓ hℓ (hall ℓ hℓ)) hDL

/-- [LT, proof of Theorem 8.10] An indecomposable `5`-system containing `D_3^{(5)}` is
`D_m^{(5)}` for some `m ≥ 3`; part of [LT, Theorem 8.17]. -/
theorem fiveSystem_dFive {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hind : ¬ IsDecomposable L) (h3 : HasDLines 5 L 3) :
    ∃ m, 3 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 5 := by
  classical
  have hm : HasDLines 5 L (Nat.findGreatest (HasDLines 5 L) (finrank ℂ V)) :=
    Nat.findGreatest_spec h3.le_finrank h3
  have hm3 : 3 ≤ Nat.findGreatest (HasDLines 5 L) (finrank ℂ V) :=
    Nat.le_findGreatest h3.le_finrank h3
  have hmax : ∀ k, Nat.findGreatest (HasDLines 5 L) (finrank ℂ V) < k → ¬ HasDLines 5 L k :=
    fun k hk hD => Nat.findGreatest_is_greatest hk hD.le_finrank hD
  obtain ⟨g, hg, hDL⟩ := hm
  generalize Nat.findGreatest (HasDLines 5 L) (finrank ℂ V) = m at hm3 hmax g hg hDL
  exact ⟨m, hm3, g, hg, eq_dLines_of_max_dFive hm3 hg hL hind hDL hmax⟩

end DFiveMax

section Kappa

/-- The integer solutions of the relations of `kappa_values`. -/
theorem kappa_int {p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 : ℤ}
    (h0 : (q0 = 0 ∧ (p0 = 0 ∨ p0 = 2 ∨ p0 = 4 ∨ p0 = 8)) ∨ (p0 = 3 ∧ (q0 = 1 ∨ q0 = -1)))
    (h1 : (q1 = 0 ∧ (p1 = 0 ∨ p1 = 2 ∨ p1 = 4 ∨ p1 = 8)) ∨ (p1 = 3 ∧ (q1 = 1 ∨ q1 = -1)))
    (h2 : (q2 = 0 ∧ (p2 = 0 ∨ p2 = 2 ∨ p2 = 4 ∨ p2 = 8)) ∨ (p2 = 3 ∧ (q2 = 1 ∨ q2 = -1)))
    (h3 : (q3 = 0 ∧ (p3 = 0 ∨ p3 = 2 ∨ p3 = 4 ∨ p3 = 8)) ∨ (p3 = 3 ∧ (q3 = 1 ∨ q3 = -1)))
    (h4 : (q4 = 0 ∧ (p4 = 0 ∨ p4 = 2 ∨ p4 = 4 ∨ p4 = 8)) ∨ (p4 = 3 ∧ (q4 = 1 ∨ q4 = -1)))
    (h5 : (q5 = 0 ∧ (p5 = 0 ∨ p5 = 2 ∨ p5 = 4 ∨ p5 = 8)) ∨ (p5 = 3 ∧ (q5 = 1 ∨ q5 = -1)))
    (E1 : 2 * p0 - p1 - 5 * q1 - p2 + 5 * q2 - 4 = 0) (E2 : 2 * q0 - p1 - q1 + p2 - q2 = 0)
    (E3 : 3 * p0 - 5 * q0 + 2 * p1 - 10 * q1 - 2 * p2 + 10 * q2 - 2 * p3 - 4 = 0)
    (E4 : -p0 + 3 * q0 - 2 * p1 + 2 * q1 + 2 * p2 - 2 * q2 - 2 * q3 + 4 = 0)
    (E5 : 3 * p0 - 5 * q0 + p1 - 5 * q1 - p2 + 5 * q2 - 2 * p4 - 6 = 0)
    (E6 : -p0 + 3 * q0 - p1 + q1 + p2 - q2 - 2 * q4 + 2 = 0)
    (E7 : 3 * p0 - 5 * q0 + 3 * p1 - 5 * q1 - 3 * p2 + 5 * q2 - 2 * p5 - 4 = 0)
    (E8 : -p0 + 3 * q0 - p1 + 3 * q1 + p2 - 3 * q2 - 2 * q5 + 4 = 0) :
    (p0 = 0 ∧ q0 = 0 ∧ p1 = 3 ∧ q1 = -1 ∧ p2 = 3 ∧ q2 = 1) ∨
    (p0 = 4 ∧ q0 = 0 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 2 ∧ q2 = 0) ∨
    (p0 = 3 ∧ q0 = 1 ∧ p1 = 2 ∧ q1 = 0 ∧ p2 = 0 ∧ q2 = 0) ∨
    (p0 = 3 ∧ q0 = -1 ∧ p1 = 0 ∧ q1 = 0 ∧ p2 = 2 ∧ q2 = 0) := by
  rcases h0 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  rcases h1 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  rcases h2 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  (try (exfalso; clear h3 h4 h5 E3 E4 E5 E6 E7 E8; omega)) <;>
  rcases h3 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  (try (exfalso; clear h4 h5 E5 E6 E7 E8; omega)) <;>
  rcases h4 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  (try (exfalso; clear h5 E7 E8; omega)) <;>
  rcases h5 with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  first | (exfalso; omega) | norm_num

/-- Six angle values that are affine in `X` and `Y` over `ℚ(√5)`: these are the values
`|(x, y)|²` for the `Z`-roots `x` of one `H₃` and `y` of another through the same `5`-star, with
`X = Re κ` and `Y = |κ|²` (see `kappa_cases`). -/
theorem kappa_values {X Y : ℝ} (hM0 : IsAngleValue ((4 - 8 * X + 4 * Y) / 5))
    (hM1 : IsAngleValue (((3 - √5) / 2 - 2 * (√5 - 1) * X + 4 * Y) / 5))
    (hM2 : IsAngleValue (((3 + √5) / 2 + 2 * (1 + √5) * X + 4 * Y) / 5))
    (hN0 : IsAngleValue ((6 + 2 * √5) / 5 + 8 / 5 * X + (6 - 2 * √5) / 5 * Y))
    (hN1 : IsAngleValue (1 / 5 + 2 * (√5 - 1) / 5 * X + (6 - 2 * √5) / 5 * Y))
    (hN2 : IsAngleValue ((7 + 3 * √5) / 10 - 2 * (1 + √5) / 5 * X + (6 - 2 * √5) / 5 * Y)) :
    (X = 1 ∧ Y = 1) ∨ (X = -1 / 4 ∧ Y = 1) ∨ (X = -(1 + √5) / 4 ∧ Y = (3 + √5) / 8) ∨
      (X = (√5 - 1) / 4 ∧ Y = (3 - √5) / 8) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨p0, q0, e0, c0⟩ := hM0.exists_int
  obtain ⟨p1, q1, e1, c1⟩ := hM1.exists_int
  obtain ⟨p2, q2, e2, c2⟩ := hM2.exists_int
  obtain ⟨p3, q3, e3, c3⟩ := hN0.exists_int
  obtain ⟨p4, q4, e4, c4⟩ := hN1.exists_int
  obtain ⟨p5, q5, e5, c5⟩ := hN2.exists_int
  have I1 := eq_of_add_mul_sqrt_five (p := 2 * p0 - p1 - 5 * q1 - p2 + 5 * q2 - 4)
    (q := 2 * q0 - p1 - q1 + p2 - q2) (P := 0) (Q := 0) (by
      push_cast
      linear_combination (-4) * e0 + (2 * √5 + 2) * e1 + (-2 * √5 + 2) * e2 -
        (-8 / 5 * X - q1 + q2 - 2 / 5) * h5)
  have I2 := eq_of_add_mul_sqrt_five
    (p := 3 * p0 - 5 * q0 + 2 * p1 - 10 * q1 - 2 * p2 + 10 * q2 - 2 * p3 - 4)
    (q := -p0 + 3 * q0 - 2 * p1 + 2 * q1 + 2 * p2 - 2 * q2 - 2 * q3 + 4) (P := 0) (Q := 0) (by
      push_cast
      linear_combination (2 * √5 - 6) * e0 + (4 * √5 - 4) * e1 + (-4 * √5 + 4) * e2 + 4 * e3 -
        (-16 / 5 * X - q0 - 2 * q1 + 2 * q2 - 4 / 5) * h5)
  have I3 := eq_of_add_mul_sqrt_five
    (p := 3 * p0 - 5 * q0 + p1 - 5 * q1 - p2 + 5 * q2 - 2 * p4 - 6)
    (q := -p0 + 3 * q0 - p1 + q1 + p2 - q2 - 2 * q4 + 2) (P := 0) (Q := 0) (by
      push_cast
      linear_combination (2 * √5 - 6) * e0 + (2 * √5 - 2) * e1 + (-2 * √5 + 2) * e2 + 4 * e4 -
        (-8 / 5 * X - q0 - q1 + q2 - 2 / 5) * h5)
  have I4 := eq_of_add_mul_sqrt_five
    (p := 3 * p0 - 5 * q0 + 3 * p1 - 5 * q1 - 3 * p2 + 5 * q2 - 2 * p5 - 4)
    (q := -p0 + 3 * q0 - p1 + 3 * q1 + p2 - 3 * q2 - 2 * q5 + 4) (P := 0) (Q := 0) (by
      push_cast
      linear_combination (2 * √5 - 6) * e0 + (2 * √5 - 6) * e1 + (-2 * √5 + 6) * e2 + 4 * e5 -
        (-8 / 5 * X - q0 - q1 + q2 - 2 / 5) * h5)
  have hX : 8 * X = 5 * (q2 - q1) - 2 + (p2 - p1) * √5 := by
    linear_combination (2 * √5) * (e2 - e1) - (8 / 5 * X + q1 - q2 + 2 / 5) * h5
  have hY : 8 * Y = 5 * (p0 + q0 * √5) - 8 + 16 * X := by linear_combination 10 * e0
  rcases kappa_int c0 c1 c2 c3 c4 c5 I1.1 I1.2 I2.1 I2.2 I3.1 I3.2 I4.1 I4.2 with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    push_cast at hX hY
  · left; constructor <;> linarith
  · right; left; constructor <;> linarith
  · right; right; left; constructor <;> linarith
  · right; right; right; constructor <;> linarith

end Kappa

section H3Model

/-! ### `H₃` through a `5`-star

For the `5`-star `D_2^{(5)}(e₀, e₁)` with lines `⟨e₀ - ζ^k e₁⟩` and a unit vector `u ⟂ e₀, e₁`,
the system `H₃` through this star in the direction `u` consists of the star and the ten lines
spanned by the `Z`-roots `zA s = √A v_s + g_A u` and `zB s = -√B v_s + g_B u`, where
`v_s = ζ^s e₀ + ζ̄^s e₁`, `A, B = (5 ± √5)/10` and `g_A, g_B = √(2 - 2A), √(2 - 2B)`. -/

/-- `√A`, `A = (5 + √5)/10`. -/
noncomputable def rootA : ℝ := √((5 + √5) / 10)
/-- `√B`, `B = (5 - √5)/10`. -/
noncomputable def rootB : ℝ := √((5 - √5) / 10)
/-- `g_A = √(2 - 2A)`. -/
noncomputable def heightA : ℝ := √((5 - √5) / 5)
/-- `g_B = √(2 - 2B)`. -/
noncomputable def heightB : ℝ := √((5 + √5) / 5)

theorem sqrt_five_lt_five : √5 < 5 := by
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem rootA_sq : rootA ^ 2 = (5 + √5) / 10 := Real.sq_sqrt (by positivity)
theorem rootB_sq : rootB ^ 2 = (5 - √5) / 10 :=
  Real.sq_sqrt (by linarith [sqrt_five_lt_five])
theorem heightA_sq : heightA ^ 2 = (5 - √5) / 5 :=
  Real.sq_sqrt (by linarith [sqrt_five_lt_five])
theorem heightB_sq : heightB ^ 2 = (5 + √5) / 5 := Real.sq_sqrt (by positivity)

theorem eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b :=
  (pow_left_inj₀ ha hb two_ne_zero).mp h

theorem rootA_mul_rootB : rootA * rootB = √5 / 5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine eq_of_sq_eq_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by positivity) ?_
  rw [mul_pow, rootA_sq, rootB_sq]; linear_combination (-1 / 20 : ℝ) * h5

theorem heightA_mul_heightB : heightA * heightB = 2 * √5 / 5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine eq_of_sq_eq_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by positivity) ?_
  rw [mul_pow, heightA_sq, heightB_sq]; linear_combination (-1 / 5 : ℝ) * h5

/-- `v_s = ζ^s e₀ + ζ^{4s} e₁ = ζ^s e₀ + ζ̄^s e₁`. -/
noncomputable def vS (e0 e1 : V) (s : ℕ) : V := zeta5 ^ s • e0 + zeta5 ^ (4 * s) • e1

/-- The `Z`-root `√A v_s + g_A u`. -/
noncomputable def zA (e0 e1 u : V) (s : ℕ) : V :=
  (rootA : ℂ) • vS e0 e1 s + (heightA : ℂ) • u

/-- The `Z`-root `-√B v_s + g_B u`. -/
noncomputable def zB (e0 e1 u : V) (s : ℕ) : V :=
  (-(rootB : ℂ)) • vS e0 e1 s + (heightB : ℂ) • u

/-- An orthonormal pair `e₀, e₁` and unit vectors orthogonal to it. -/
structure IsStarFrame (e0 e1 : V) : Prop where
  e00 : inner ℂ e0 e0 = (1 : ℂ)
  e11 : inner ℂ e1 e1 = (1 : ℂ)
  e01 : inner ℂ e0 e1 = (0 : ℂ)

/-- `u` is a unit vector orthogonal to `e₀, e₁`. -/
structure IsStarDir (e0 e1 u : V) : Prop where
  uu : inner ℂ u u = (1 : ℂ)
  e0u : inner ℂ e0 u = (0 : ℂ)
  e1u : inner ℂ e1 u = (0 : ℂ)

variable {e0 e1 : V}

omit [FiniteDimensional ℂ V] in
theorem IsStarFrame.e10 (h : IsStarFrame e0 e1) : inner ℂ e1 e0 = (0 : ℂ) := by
  rw [← inner_conj_symm, h.e01, map_zero]

omit [FiniteDimensional ℂ V] in
theorem IsStarDir.ue0 {u : V} (h : IsStarDir e0 e1 u) : inner ℂ u e0 = (0 : ℂ) := by
  rw [← inner_conj_symm, h.e0u, map_zero]

omit [FiniteDimensional ℂ V] in
theorem IsStarDir.ue1 {u : V} (h : IsStarDir e0 e1 u) : inner ℂ u e1 = (0 : ℂ) := by
  rw [← inner_conj_symm, h.e1u, map_zero]

omit [FiniteDimensional ℂ V] in
theorem inner_vS_vS (h : IsStarFrame e0 e1) (s t : ℕ) :
    inner ℂ (vS e0 e1 s) (vS e0 e1 t) = zeta5 ^ (4 * s) * zeta5 ^ t +
      zeta5 ^ (4 * (4 * s)) * zeta5 ^ (4 * t) := by
  simp only [vS, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h.e00, h.e11,
    h.e01, h.e10, conj_zeta5_pow]
  ring

omit [FiniteDimensional ℂ V] in
theorem inner_vS_self (h : IsStarFrame e0 e1) (s : ℕ) :
    inner ℂ (vS e0 e1 s) (vS e0 e1 s) = 2 := by
  rw [inner_vS_vS h, ← pow_add, ← pow_add, show 4 * s + s = 5 * s by ring,
    show 4 * (4 * s) + 4 * s = 5 * (4 * s) by ring, pow_mul, pow_mul, zeta5_pow_five, one_pow,
    one_pow]
  norm_num

omit [FiniteDimensional ℂ V] in
theorem inner_vS_dir (h : IsStarDir e0 e1 u) (s : ℕ) : inner ℂ (vS e0 e1 s) u = 0 := by
  simp [vS, inner_add_left, inner_smul_left, h.e0u, h.e1u]

omit [FiniteDimensional ℂ V] in
theorem inner_dir_vS (h : IsStarDir e0 e1 u) (s : ℕ) : inner ℂ u (vS e0 e1 s) = 0 := by
  simp [vS, inner_add_right, inner_smul_right, h.ue0, h.ue1]

omit [FiniteDimensional ℂ V] in
theorem inner_vS_zero (h : IsStarFrame e0 e1) (d : ℕ) :
    inner ℂ (vS e0 e1 0) (vS e0 e1 d) = ((2 * (fifthRoot d).re : ℝ) : ℂ) := by
  rw [inner_vS_vS h]
  simp only [mul_zero, pow_zero, one_mul]
  rw [← conj_zeta5_pow, ← fifthRoot_eq_pow, Complex.add_conj]

omit [FiniteDimensional ℂ V] in
theorem inner_zA_zA (_h : IsStarFrame e0 e1) {u u' : V} (hu : IsStarDir e0 e1 u)
    (hu' : IsStarDir e0 e1 u') (s t : ℕ) :
    inner ℂ (zA e0 e1 u s) (zA e0 e1 u' t) =
      (rootA ^ 2 : ℝ) * inner ℂ (vS e0 e1 s) (vS e0 e1 t) + (heightA ^ 2 : ℝ) * inner ℂ u u' := by
  simp only [zA, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_vS_dir hu', inner_dir_vS hu, Complex.conj_ofReal]
  push_cast; ring

omit [FiniteDimensional ℂ V] in
theorem inner_zA_zB (_h : IsStarFrame e0 e1) {u u' : V} (hu : IsStarDir e0 e1 u)
    (hu' : IsStarDir e0 e1 u') (s t : ℕ) :
    inner ℂ (zA e0 e1 u s) (zB e0 e1 u' t) =
      -(rootA * rootB : ℝ) * inner ℂ (vS e0 e1 s) (vS e0 e1 t) +
        (heightA * heightB : ℝ) * inner ℂ u u' := by
  simp only [zA, zB, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_vS_dir hu', inner_dir_vS hu, Complex.conj_ofReal]
  push_cast; ring

omit [FiniteDimensional ℂ V] in
theorem inner_zA_self (h : IsStarFrame e0 e1) {u : V} (hu : IsStarDir e0 e1 u) (s : ℕ) :
    inner ℂ (zA e0 e1 u s) (zA e0 e1 u s) = (2 : ℂ) := by
  rw [inner_zA_zA h hu hu, inner_vS_self h, hu.uu, rootA_sq, heightA_sq]
  push_cast; ring

omit [FiniteDimensional ℂ V] in
theorem inner_zB_self (h : IsStarFrame e0 e1) {u : V} (hu : IsStarDir e0 e1 u) (s : ℕ) :
    inner ℂ (zB e0 e1 u s) (zB e0 e1 u s) = (2 : ℂ) := by
  simp only [zB, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_vS_dir hu, inner_dir_vS hu, Complex.conj_ofReal, map_neg, inner_vS_self h, hu.uu]
  have hB : ((rootB : ℂ)) ^ 2 = ((5 - √5) / 10 : ℝ) := by rw [← rootB_sq]; push_cast; ring
  have hgB : ((heightB : ℂ)) ^ 2 = ((5 + √5) / 5 : ℝ) := by rw [← heightB_sq]; push_cast; ring
  linear_combination (norm := (push_cast; ring)) 2 * hB + hgB

theorem norm_sq_real_add_mul (a b : ℝ) (κ : ℂ) :
    ‖(a : ℂ) + (b : ℂ) * κ‖ ^ 2 = a ^ 2 + 2 * a * b * κ.re + b ^ 2 * ‖κ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- `(1 + i√15)/4` up to sign: the inner product `κ` of the directions of two `H₃`s through a
`5`-star that generate `J₃^{(5)}`. -/
noncomputable def kappa0 : ℂ := ⟨-1 / 4, √15 / 4⟩

/-- [replaces LT, Corollary 8.14 and Theorem 8.15] If a `5`-system contains `H₃` through the
`5`-star `D_2^{(5)}(e₀, e₁)` in the directions `u` and `u'`, then `κ = (u, u')` is `1`,
`(√5 - 1)/4`, `-(1 + √5)/4`, `κ₀` or `κ̄₀`. -/
theorem kappa_cases (h : IsStarFrame e0 e1) {u u' : V} (hu : IsStarDir e0 e1 u)
    (hu' : IsStarDir e0 e1 u') {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hA : ℂ ∙ zA e0 e1 u 0 ∈ L) (hA' : ∀ d, ℂ ∙ zA e0 e1 u' d ∈ L)
    (hB' : ∀ d, ℂ ∙ zB e0 e1 u' d ∈ L) :
    inner ℂ u u' = 1 ∨ inner ℂ u u' = ((√5 - 1) / 4 : ℝ) ∨ inner ℂ u u' = (-(1 + √5) / 4 : ℝ) ∨
      inner ℂ u u' = kappa0 ∨ inner ℂ u u' = starRingEnd ℂ kappa0 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨-, -, h1r, -, h2r, -, -, -, -, -⟩ := fifthRoot_values
  have hc' : Real.cos (π / 5) = (1 + √5) / 4 := Real.cos_pi_div_five
  have hr0 : 2 * (fifthRoot 0).re = 2 := by simp [fifthRoot]
  have hr1 : 2 * (fifthRoot 1).re = (√5 - 1) / 2 := by
    rw [h1r, hc']; linear_combination (1 / 4 : ℝ) * h5
  have hr2 : 2 * (fifthRoot 2).re = -(1 + √5) / 2 := by rw [h2r, hc']; ring
  have hvA := fun d => isAngleValue_of_isKSystem le_rfl hL (inner_zA_self h hu 0)
    (inner_zA_self h hu' d) hA (hA' d)
  have hvB := fun d => isAngleValue_of_isKSystem le_rfl hL (inner_zA_self h hu 0)
    (inner_zB_self h hu' d) hA (hB' d)
  simp only [inner_zA_zA h hu hu', inner_zA_zB h hu hu', inner_vS_zero h, rootA_mul_rootB,
    heightA_mul_heightB, rootA_sq, heightA_sq] at hvA hvB
  generalize hκ : inner ℂ u u' = κ at hvA hvB ⊢
  have eA : ∀ d, ‖(((5 + √5) / 10 : ℝ) : ℂ) * ((2 * (fifthRoot d).re : ℝ) : ℂ) +
      (((5 - √5) / 5 : ℝ) : ℂ) * κ‖ ^ 2 = ((5 + √5) / 10 * (2 * (fifthRoot d).re)) ^ 2 +
      2 * ((5 + √5) / 10 * (2 * (fifthRoot d).re)) * ((5 - √5) / 5) * κ.re +
      ((5 - √5) / 5) ^ 2 * ‖κ‖ ^ 2 := fun d => by
    rw [← norm_sq_real_add_mul]; push_cast; ring_nf
  have eB : ∀ d, ‖-((√5 / 5 : ℝ) : ℂ) * ((2 * (fifthRoot d).re : ℝ) : ℂ) +
      ((2 * √5 / 5 : ℝ) : ℂ) * κ‖ ^ 2 = (-(√5 / 5) * (2 * (fifthRoot d).re)) ^ 2 +
      2 * (-(√5 / 5) * (2 * (fifthRoot d).re)) * (2 * √5 / 5) * κ.re +
      (2 * √5 / 5) ^ 2 * ‖κ‖ ^ 2 := fun d => by
    rw [← norm_sq_real_add_mul]; push_cast; ring_nf
  have hN := fun d => (eA d) ▸ hvA d
  have hM := fun d => (eB d) ▸ hvB d
  set X := κ.re
  set Y := ‖κ‖ ^ 2
  have hN0 := hN 0; have hN1 := hN 1; have hN2 := hN 2
  have hM0 := hM 0; have hM1 := hM 1; have hM2 := hM 2
  rw [hr0] at hN0 hM0; rw [hr1] at hN1 hM1; rw [hr2] at hN2 hM2
  have key := kappa_values (X := X) (Y := Y)
    (by convert hM0 using 1; linear_combination (-(-8/25*X + 4/25*Y + 4/25)) * h5)
    (by convert hM1 using 1; linear_combination (-(1/100*√5^2 - 2/25*√5*X - 1/50*√5 +
      2/25*X + 4/25*Y + 3/50)) * h5)
    (by convert hM2 using 1; linear_combination (-(1/100*√5^2 + 2/25*√5*X + 1/50*√5 +
      2/25*X + 4/25*Y + 3/50)) * h5)
    (by convert hN0 using 1; linear_combination (-(-2/25*X + 1/25*Y + 1/25)) * h5)
    (by convert hN1 using 1; linear_combination (-(1/400*√5^2 - 1/50*√5*X + 1/50*√5 +
      1/50*X + 1/25*Y + 11/400)) * h5)
    (by convert hN2 using 1; linear_combination (-(1/400*√5^2 + 1/50*√5*X + 3/100*√5 +
      1/50*X + 1/25*Y + 51/400)) * h5)
  have hYX : Y = X ^ 2 + κ.im ^ 2 := by
    simp only [Y, X, Complex.sq_norm, Complex.normSq_apply]; ring
  have h15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  rcases key with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    have him : κ.im = 0 := by nlinarith
    exact Complex.ext (by simpa [X] using hx) (by simpa using him)
  · have him : (κ.im - √15 / 4) * (κ.im + √15 / 4) = 0 := by nlinarith
    rcases mul_eq_zero.mp him with h' | h'
    · right; right; right; left
      exact Complex.ext (by simp only [kappa0]; linarith) (by simp only [kappa0]; linarith)
    · right; right; right; right
      exact Complex.ext (by simp only [kappa0, Complex.conj_re]; linarith)
        (by simp only [kappa0, Complex.conj_im]; linarith)
  · right; right; left
    have him : κ.im = 0 := by nlinarith
    exact Complex.ext (by simpa [X] using hx) (by simpa using him)
  · right; left
    have him : κ.im = 0 := by nlinarith
    exact Complex.ext (by simpa [X] using hx) (by simpa using him)

end H3Model

section H3Generation

variable {e0 e1 u : V}

theorem rootB_eq : rootB = rootA * ((√5 - 1) / 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5l : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  refine eq_of_sq_eq_sq (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) ?_
  rw [mul_pow, rootA_sq, rootB_sq]; linear_combination (-(3 + √5) / 40) * h5

theorem heightB_eq : heightB = heightA * ((1 + √5) / 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine eq_of_sq_eq_sq (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) ?_
  rw [mul_pow, heightA_sq, heightB_sq]; linear_combination (-(3 - √5) / 20) * h5

omit [FiniteDimensional ℂ V] in
theorem inner_starRoot_self (h : IsStarFrame e0 e1) (k : ℕ) :
    inner ℂ (e0 - zeta5 ^ k • e1) (e0 - zeta5 ^ k • e1) = (2 : ℂ) := by
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h.e00, h.e11,
    h.e01, h.e10, conj_zeta5_pow]
  have hw : zeta5 ^ k * zeta5 ^ (4 * k) = 1 := by
    rw [← pow_add, zeta5_pow_eq_of_mod (b := 0) (by omega), pow_zero]
  linear_combination hw

omit [FiniteDimensional ℂ V] in
/-- The reflection in `e₀ - ζ^k e₁` maps `v_s` to `v_{4k+4s}`. -/
theorem vS_reflect (h : IsStarFrame e0 e1) (k s : ℕ) :
    vS e0 e1 s - inner ℂ (e0 - zeta5 ^ k • e1) (vS e0 e1 s) • (e0 - zeta5 ^ k • e1) =
      vS e0 e1 (4 * k + 4 * s) := by
  have c2 : zeta5 ^ (4 * (4 * k + 4 * s)) = zeta5 ^ s * zeta5 ^ k := by
    rw [← pow_add]; exact zeta5_pow_eq_of_mod (by omega)
  simp only [vS, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right, h.e00,
    h.e11, h.e01, h.e10, conj_zeta5_pow]
  have hk5 : zeta5 ^ (k * 5) = 1 := by rw [pow_mul', zeta5_pow_five, one_pow]
  rw [c2, pow_add]
  linear_combination (norm := module) (-(zeta5 ^ (4 * s)) * hk5) • e1

omit [FiniteDimensional ℂ V] in
theorem vS_congr {a b : ℕ} (hab : a % 5 = b % 5) : vS e0 e1 a = vS e0 e1 b := by
  rw [vS, vS, zeta5_pow_eq_of_mod hab, zeta5_pow_eq_of_mod (a := 4 * a) (b := 4 * b) (by omega)]

omit [FiniteDimensional ℂ V] in
theorem inner_starRoot_dir (hu : IsStarDir e0 e1 u) (k : ℕ) :
    inner ℂ (e0 - zeta5 ^ k • e1) u = 0 := by
  simp [inner_sub_left, inner_smul_left, hu.e0u, hu.e1u]

omit [FiniteDimensional ℂ V] in
theorem zA_reflect (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) (k s : ℕ) :
    zA e0 e1 u s - inner ℂ (e0 - zeta5 ^ k • e1) (zA e0 e1 u s) • (e0 - zeta5 ^ k • e1) =
      zA e0 e1 u (4 * k + 4 * s) := by
  simp only [zA, inner_add_right, inner_smul_right, inner_starRoot_dir hu, mul_zero, add_zero]
  rw [← vS_reflect h k s]; module

omit [FiniteDimensional ℂ V] in
theorem zB_reflect (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) (k s : ℕ) :
    zB e0 e1 u s - inner ℂ (e0 - zeta5 ^ k • e1) (zB e0 e1 u s) • (e0 - zeta5 ^ k • e1) =
      zB e0 e1 u (4 * k + 4 * s) := by
  simp only [zB, inner_add_right, inner_smul_right, inner_starRoot_dir hu, mul_zero, add_zero]
  rw [← vS_reflect h k s]; module

omit [FiniteDimensional ℂ V] in
/-- `z_B(3) = z_A(0) - (z_A(2), z_A(0)) z_A(2)`. -/
theorem zB_three_eq (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) :
    zA e0 e1 u 0 - inner ℂ (zA e0 e1 u 2) (zA e0 e1 u 0) • zA e0 e1 u 2 = zB e0 e1 u 3 := by
  have h5 : (√5 : ℂ) ^ 2 = 5 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hz := zeta5_sq_add_cube
  push_cast at hz
  have e8 : zeta5 ^ (4 * 2) = zeta5 ^ 3 := zeta5_pow_eq_of_mod (by norm_num)
  have e12 : zeta5 ^ (4 * 3) = zeta5 ^ 2 := zeta5_pow_eq_of_mod (by norm_num)
  have e32 : zeta5 ^ (4 * (4 * 2)) = zeta5 ^ 2 := zeta5_pow_eq_of_mod (by norm_num)
  rw [inner_zA_zA h hu hu, inner_vS_vS h, hu.uu, rootA_sq, heightA_sq]
  simp only [zA, zB, vS, rootB_eq, heightB_eq, mul_zero, pow_zero, mul_one, e8, e12, e32]
  push_cast
  linear_combination (norm := module)
    ((rootA : ℂ) * ((√5 - 1) / 2 - zeta5 ^ 2 * (5 + √5) / 10) * hz +
      (rootA : ℂ) * (-1 / 4 + zeta5 ^ 2 / 20) * h5) • e0 +
    ((rootA : ℂ) * ((√5 - 1) / 2 - zeta5 ^ 3 * (5 + √5) / 10) * hz +
      (rootA : ℂ) * (-1 / 4 + zeta5 ^ 3 / 20) * h5) • e1 +
    ((heightA : ℂ) * (-(5 + √5) / 10) * hz + (heightA : ℂ) / 20 * h5) • u

omit [FiniteDimensional ℂ V] in
theorem inner_zB_zB (_h : IsStarFrame e0 e1) {u u' : V} (hu : IsStarDir e0 e1 u)
    (hu' : IsStarDir e0 e1 u') (s t : ℕ) :
    inner ℂ (zB e0 e1 u s) (zB e0 e1 u' t) =
      (rootB ^ 2 : ℝ) * inner ℂ (vS e0 e1 s) (vS e0 e1 t) + (heightB ^ 2 : ℝ) * inner ℂ u u' := by
  simp only [zB, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_vS_dir hu', inner_dir_vS hu, Complex.conj_ofReal, map_neg]
  push_cast; ring

omit [FiniteDimensional ℂ V] in
/-- `z_A(4) = -(z_B(0) - (z_B(1), z_B(0)) z_B(1))`. -/
theorem zA_four_eq (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) :
    zB e0 e1 u 0 - inner ℂ (zB e0 e1 u 1) (zB e0 e1 u 0) • zB e0 e1 u 1 = -zA e0 e1 u 4 := by
  have h5 : (√5 : ℂ) ^ 2 = 5 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp := zeta5_add_pow_four
  push_cast at hp
  have e4 : zeta5 ^ (4 * 1) = zeta5 ^ 4 := by norm_num
  have e16 : zeta5 ^ (4 * (4 * 1)) = zeta5 := by
    rw [zeta5_pow_eq_of_mod (b := 1) (by norm_num), pow_one]
  have e16' : zeta5 ^ (4 * 4) = zeta5 := by
    rw [zeta5_pow_eq_of_mod (b := 1) (by norm_num), pow_one]
  rw [inner_zB_zB h hu hu, inner_vS_vS h, hu.uu, rootB_sq, heightB_sq]
  simp only [zA, zB, vS, rootB_eq, heightB_eq, mul_zero, pow_zero, mul_one, e16, pow_one]
  push_cast
  linear_combination (norm := module)
    ((rootA : ℂ) * (1 + (√5 - 1) / 2 * zeta5 * (5 - √5) / 10) * hp +
      (rootA : ℂ) * (zeta5 / 4 - (√5 - 1) / 2 * zeta5 / 20) * h5) • e0 +
    ((rootA : ℂ) * (1 + (√5 - 1) / 2 * zeta5 ^ 4 * (5 - √5) / 10) * hp +
      (rootA : ℂ) * (zeta5 ^ 4 / 4 - (√5 - 1) / 2 * zeta5 ^ 4 / 20) * h5) • e1 +
    ((heightA : ℂ) * (-((1 + √5) / 2) * (5 - √5) / 10) * hp +
      (heightA : ℂ) * (-1 / 4 + (1 + √5) / 2 / 20) * h5) • u

omit [FiniteDimensional ℂ V] in
theorem zA_congr {a b : ℕ} (hab : a % 5 = b % 5) : zA e0 e1 u a = zA e0 e1 u b := by
  rw [zA, zA, vS_congr hab]

omit [FiniteDimensional ℂ V] in
theorem zB_congr {a b : ℕ} (hab : a % 5 = b % 5) : zB e0 e1 u a = zB e0 e1 u b := by
  rw [zB, zB, vS_congr hab]

/-- [LT, proof of Lemma 8.8] A star-closed set containing the `5`-star `D_2^{(5)}(e₀, e₁)` and
one of `⟨z_A(0)⟩`, `⟨z_B(0)⟩` contains all ten lines `⟨z_A(s)⟩`, `⟨z_B(s)⟩` of `H₃` in the
direction `u`. -/
theorem zLines_mem (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ N)
    (hz : (∃ s, ℂ ∙ zA e0 e1 u s ∈ N) ∨ ∃ s, ℂ ∙ zB e0 e1 u s ∈ N) :
    (∀ s, ℂ ∙ zA e0 e1 u s ∈ N) ∧ (∀ s, ℂ ∙ zB e0 e1 u s ∈ N) := by
  -- Moving a line around the star.
  have moveA : ∀ s₀, ℂ ∙ zA e0 e1 u s₀ ∈ N → ∀ t, ℂ ∙ zA e0 e1 u t ∈ N := fun s₀ h₀ t => by
    have := span_reflect_mem hN (inner_starRoot_self h (4 * t + 4 * s₀)) (hσ _) h₀
    rwa [zA_reflect h hu, zA_congr (b := t) (by omega)] at this
  have moveB : ∀ s₀, ℂ ∙ zB e0 e1 u s₀ ∈ N → ∀ t, ℂ ∙ zB e0 e1 u t ∈ N := fun s₀ h₀ t => by
    have := span_reflect_mem hN (inner_starRoot_self h (4 * t + 4 * s₀)) (hσ _) h₀
    rwa [zB_reflect h hu, zB_congr (b := t) (by omega)] at this
  rcases hz with ⟨s₀, hA⟩ | ⟨s₀, hB⟩
  · have hA' := moveA s₀ hA
    replace hA := hA' 0
    refine ⟨hA', moveB 3 ?_⟩
    have := span_reflect_mem hN (inner_zA_self h hu 2) (hA' 2) hA
    rwa [zB_three_eq h hu] at this
  · have hB' := moveB s₀ hB
    replace hB := hB' 0
    refine ⟨moveA 4 ?_, hB'⟩
    have := span_reflect_mem hN (inner_zB_self h hu 1) (hB' 1) hB
    rw [zA_four_eq h hu] at this
    simpa using span_smul_mem (c := -1) (by norm_num) this

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Lemma 8.9] A root `x` with coordinates `β = ζ^k α`, `|α|² = (5 ± √5)/10` spans
the line of `z_A(2k)` or `z_B(2k)` for a direction `u`. -/
theorem exists_zRoot (h : IsStarFrame e0 e1) {x : V} (hx : inner ℂ x x = (2 : ℂ)) {k : ℕ}
    (hk : inner ℂ e1 x = fifthRoot k * inner ℂ e0 x)
    (hn : ‖inner ℂ e0 x‖ ^ 2 = (5 + √5) / 10 ∨ ‖inner ℂ e0 x‖ ^ 2 = (5 - √5) / 10) :
    ∃ u, IsStarDir e0 e1 u ∧ (ℂ ∙ x = ℂ ∙ zA e0 e1 u (2 * k) ∨ ℂ ∙ x = ℂ ∙ zB e0 e1 u (2 * k)) := by
  set α := inner ℂ e0 x
  set β := inner ℂ e1 x
  rw [fifthRoot_eq_pow] at hk
  set w := x - α • e0 - β • e1 with hwdef
  have hw0 : inner ℂ e0 w = 0 := by
    rw [hwdef, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, h.e00, h.e01]
    ring
  have hw1 : inner ℂ e1 w = 0 := by
    rw [hwdef, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, h.e11, h.e10]
    ring
  have hζ : starRingEnd ℂ (zeta5 ^ k) * zeta5 ^ k = 1 :=
    conj_mul_self_of_pow_five (by rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow])
  have hαα : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  have hww : inner ℂ w w = 2 - 2 * ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    have : inner ℂ w w = inner ℂ x w := by
      conv_lhs => rw [hwdef]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, hw0, hw1]; ring
    have hxe0 : inner ℂ x e0 = starRingEnd ℂ α := (inner_conj_symm x e0).symm
    have hxe1 : inner ℂ x e1 = starRingEnd ℂ β := (inner_conj_symm x e1).symm
    rw [this, hwdef, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hx,
      hxe0, hxe1, hk, map_mul]
    linear_combination (-(1 + starRingEnd ℂ (zeta5 ^ k) * zeta5 ^ k)) * hαα -
      ((‖α‖ ^ 2 : ℝ) : ℂ) * hζ
  have hx_eq : x = α • e0 + β • e1 + w := by rw [hwdef]; abel
  have h10 : zeta5 ^ (10 * k) = 1 := by rw [pow_mul, show zeta5 ^ 10 = 1 by
    rw [show (10 : ℕ) = 5 * 2 from rfl, pow_mul, zeta5_pow_five, one_pow], one_pow]
  have h8 : zeta5 ^ (4 * (2 * k)) = zeta5 ^ (8 * k) := by ring_nf
  have h6 : zeta5 ^ (8 * k) * zeta5 ^ (8 * k) = zeta5 ^ k := by
    rw [← pow_add]; exact zeta5_pow_eq_of_mod (by omega)
  -- The common step for both types: `x = c • (r v_{2k} + g u)` with `r² = |α|²`, `g² = 2 - 2|α|²`.
  have key : ∀ r g : ℝ, 0 < r → 0 < g → r ^ 2 = ‖α‖ ^ 2 → g ^ 2 = 2 - 2 * ‖α‖ ^ 2 →
      ∃ u, IsStarDir e0 e1 u ∧ ℂ ∙ x = ℂ ∙ ((r : ℂ) • vS e0 e1 (2 * k) + (g : ℂ) • u) := by
    intro r g hr hg hr2 hg2
    set c : ℂ := α * zeta5 ^ (8 * k) / r
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    have hcc : starRingEnd ℂ c * c = 1 := by
      simp only [c, map_div₀, map_mul, Complex.conj_ofReal]
      field_simp
      have h8c : starRingEnd ℂ (zeta5 ^ (8 * k)) * zeta5 ^ (8 * k) = 1 :=
        conj_mul_self_of_pow_five (by rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow])
      have hr2c : (r : ℂ) ^ 2 = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [← hr2]; push_cast; ring
      linear_combination (starRingEnd ℂ (zeta5 ^ (8 * k)) * zeta5 ^ (8 * k)) * hαα +
        ((‖α‖ ^ 2 : ℝ) : ℂ) * h8c - hr2c
    have hc0 : c ≠ 0 := by rintro hc; rw [hc, mul_zero] at hcc; exact zero_ne_one hcc
    set u : V := ((g : ℂ)⁻¹ * starRingEnd ℂ c) • w
    have huu : inner ℂ u u = (1 : ℂ) := by
      simp only [u, inner_smul_left, inner_smul_right, hww, map_mul, map_inv₀, Complex.conj_ofReal,
        Complex.conj_conj]
      have : (2 : ℂ) - 2 * ((‖α‖ ^ 2 : ℝ) : ℂ) = (g : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, hg2]; push_cast; ring
      have hginv : (g : ℂ)⁻¹ * (g : ℂ)⁻¹ * (g : ℂ) ^ 2 = 1 := by field_simp
      rw [this]
      linear_combination ((g : ℂ)⁻¹ * (g : ℂ)⁻¹ * (g : ℂ) ^ 2) * hcc + hginv
    refine ⟨u, ⟨huu, by simp [u, inner_smul_right, hw0], by simp [u, inner_smul_right, hw1]⟩, ?_⟩
    have : x = c • ((r : ℂ) • vS e0 e1 (2 * k) + (g : ℂ) • u) := by
      rw [hx_eq]
      simp only [u, vS, h8, smul_add, smul_smul]
      have e1c : c * ((r : ℂ) * zeta5 ^ (2 * k)) = α := by
        simp only [c]; field_simp; rw [mul_assoc, ← pow_add, show 8 * k + 2 * k = 10 * k by ring,
          h10, mul_one]
      have e2c : c * ((r : ℂ) * zeta5 ^ (8 * k)) = β := by
        simp only [c]; field_simp; rw [sq, h6, hk]; ring
      have e3c : c * ((g : ℂ) * ((g : ℂ)⁻¹ * starRingEnd ℂ c)) = 1 := by
        field_simp; rw [mul_comm]; exact hcc
      rw [e1c, e2c, e3c, one_smul]
    rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0)]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5u := sqrt_five_lt_five
  rcases hn with hA | hB
  · obtain ⟨u, hu, hxu⟩ := key rootA heightA (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (by linarith)) (by rw [rootA_sq, hA]) (by rw [heightA_sq, hA]; ring)
    exact ⟨u, hu, Or.inl (by rw [hxu]; rfl)⟩
  · obtain ⟨u, hu, hxu⟩ := key rootB heightB (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_pos.mpr (by positivity)) (by rw [rootB_sq, hB]) (by rw [heightB_sq, hB]; ring)
    refine ⟨-u, ⟨by rw [inner_neg_left, inner_neg_right, neg_neg, hu.uu],
      by rw [inner_neg_right, hu.e0u, neg_zero], by rw [inner_neg_right, hu.e1u, neg_zero]⟩,
      Or.inr ?_⟩
    have : (-(rootB : ℂ)) • vS e0 e1 (2 * k) + (heightB : ℂ) • -u =
        (-1 : ℂ) • ((rootB : ℂ) • vS e0 e1 (2 * k) + (heightB : ℂ) • u) := by module
    rw [hxu, zB, this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))]

end H3Generation

section FiveStarFrame

variable {e0 e1 : V}

omit [FiniteDimensional ℂ V] in
/-- The reflection in `a_i = e₀ - ζ^i e₁` maps `a_j` to `-ζ^{j-i} a_{2i-j}`. -/
theorem starRoot_reflect (h : IsStarFrame e0 e1) (i j : ℕ) :
    (e0 - zeta5 ^ j • e1) - inner ℂ (e0 - zeta5 ^ i • e1) (e0 - zeta5 ^ j • e1) •
      (e0 - zeta5 ^ i • e1) = (-zeta5 ^ (j + 4 * i)) • (e0 - zeta5 ^ (2 * i + 4 * j) • e1) := by
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h.e00, h.e11,
    h.e01, h.e10, conj_zeta5_pow]
  have c1 : zeta5 ^ (j + 4 * i) * zeta5 ^ (2 * i + 4 * j) = zeta5 ^ i := by
    rw [← pow_add]; exact zeta5_pow_eq_of_mod (by omega)
  have c2 : zeta5 ^ (4 * i) * zeta5 ^ j * zeta5 ^ i = zeta5 ^ j := by
    rw [← pow_add, ← pow_add]; exact zeta5_pow_eq_of_mod (by omega)
  have c3 : zeta5 ^ (4 * i) * zeta5 ^ j = zeta5 ^ (j + 4 * i) := by rw [← pow_add, add_comm]
  linear_combination (norm := module) (-c1) • e1 + c2 • e1 - c3 • e0

/-- [LT, §8.4] A star-closed set containing `⟨e₀ - e₁⟩` and `⟨e₀ - ζ^m e₁⟩`, `m ∈ {1, 2}`,
contains the `5`-star `D_2^{(5)}(e₀, e₁)`. -/
theorem starRoot_mem_all (h : IsStarFrame e0 e1) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    {m : ℕ} (hm : m = 1 ∨ m = 2) (h0 : ℂ ∙ (e0 - zeta5 ^ 0 • e1) ∈ N)
    (hm' : ℂ ∙ (e0 - zeta5 ^ m • e1) ∈ N) : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ N := by
  have step : ∀ i j, ℂ ∙ (e0 - zeta5 ^ i • e1) ∈ N → ℂ ∙ (e0 - zeta5 ^ j • e1) ∈ N →
      ℂ ∙ (e0 - zeta5 ^ (2 * i + 4 * j) • e1) ∈ N := fun i j hi hj => by
    have := span_reflect_mem hN (inner_starRoot_self h i) hi hj
    rw [starRoot_reflect h] at this
    have h0' : -zeta5 ^ (j + 4 * i) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by
      intro hz; have := zeta5_pow_five; rw [hz] at this; norm_num at this))
    rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h0')] at this
  have cong : ∀ a b, a % 5 = b % 5 → ℂ ∙ (e0 - zeta5 ^ a • e1) ∈ N →
      ℂ ∙ (e0 - zeta5 ^ b • e1) ∈ N := fun a b hab ha => by rwa [zeta5_pow_eq_of_mod hab] at ha
  have all : ∀ r, r < 5 → ℂ ∙ (e0 - zeta5 ^ r • e1) ∈ N := by
    rcases hm with rfl | rfl
    · have h4 := step 0 1 h0 hm'
      have h2 := step 1 0 hm' h0
      have h3 := cong _ 3 (by norm_num) (step 0 2 h0 (cong _ 2 (by norm_num) h2))
      intro r hr
      interval_cases r
      · exact h0
      · exact hm'
      · exact cong _ 2 (by norm_num) h2
      · exact h3
      · exact cong _ 4 (by norm_num) h4
    · have h3 := cong _ 3 (by norm_num) (step 0 2 h0 hm')
      have h4 := cong _ 4 (by norm_num) (step 2 0 hm' h0)
      have h1 := cong _ 1 (by norm_num) (step 0 4 h0 h4)
      intro r hr
      interval_cases r
      · exact h0
      · exact h1
      · exact hm'
      · exact h3
      · exact h4
  intro k
  exact cong _ _ (Nat.mod_mod_of_dvd k (dvd_refl 5)) (all (k % 5) (Nat.mod_lt _ (by norm_num)))

/-- [LT, §8.4] Every `5`-system contains a `5`-star `D_2^{(5)}(e₀, e₁)`. -/
theorem exists_fiveStar {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L) :
    ∃ e0 e1 : V, IsStarFrame e0 e1 ∧ ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L := by
  obtain ⟨ℓ, hℓ, m', hm', hord⟩ := hL.2.2.2
  obtain ⟨a₀, ha₀, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 _ hℓ)
  obtain ⟨b₀, hb₀, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 _ hm')
  have hw := ((orderOf_lineReflection_mul ha₀ hb₀ (hL.2.2.1 _ hℓ _ hm').1).2.2.2).mp hord
  set w := inner ℂ a₀ b₀
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5l : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  -- The exponent `m` with `|1 + ζ^m|² = 4 |w|²`.
  obtain ⟨m, hm, hmw⟩ : ∃ m : ℕ, (m = 1 ∨ m = 2) ∧
      starRingEnd ℂ (1 + zeta5 ^ m) * (1 + zeta5 ^ m) = 4 * (starRingEnd ℂ w * w) := by
    have hww : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    have hz1 := zeta5_add_pow_four
    have hz2 := zeta5_sq_add_cube
    have c1 : starRingEnd ℂ (zeta5 ^ 1) = zeta5 ^ 4 := by rw [conj_zeta5_pow]
    have c2 : starRingEnd ℂ (zeta5 ^ 2) = zeta5 ^ 3 := by
      rw [conj_zeta5_pow, zeta5_pow_eq_of_mod (b := 3) (by norm_num)]
    have p5 : zeta5 ^ 5 = 1 := zeta5_pow_five
    rcases hw with hw | hw
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [map_add, map_one, c1, hww, hw]; push_cast at hz1 ⊢
      linear_combination hz1 + p5
    · refine ⟨2, Or.inr rfl, ?_⟩
      rw [map_add, map_one, c2, hww, hw]; push_cast at hz2 ⊢
      linear_combination hz2 + p5
  have hw0 : w ≠ 0 := by
    have h5u : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
    intro h0; rw [h0, norm_zero] at hw
    rcases hw with h | h <;> nlinarith
  have hzm : zeta5 ^ m ≠ 1 := by
    intro h1
    rcases hm with rfl | rfl
    · have := congrArg Complex.re h1
      rw [pow_one, fifthRoot_one_re, Complex.one_re] at this; nlinarith
    · have := congrArg Complex.re h1
      rw [← fifthRoot_eq_pow, fifthRoot_values.2.2.2.2.1, Real.cos_pi_div_five,
        Complex.one_re] at this; nlinarith [Real.sqrt_nonneg 5]
  have hcm : starRingEnd ℂ (zeta5 ^ m) * zeta5 ^ m = 1 :=
    conj_mul_self_of_pow_five (by rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow])
  set p := 1 + zeta5 ^ m
  set t : ℂ := p / (2 * w)
  have htt : starRingEnd ℂ t * t = 1 := by
    simp only [t, map_div₀, map_mul, map_ofNat]
    have : starRingEnd ℂ w ≠ 0 := by simpa using hw0
    field_simp; linear_combination hmw
  have hs2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have haa : inner ℂ a₀ a₀ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha₀]; simp
  have hbb : inner ℂ b₀ b₀ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hb₀]; simp
  set A : V := ((√2 : ℝ) : ℂ) • a₀
  set B : V := (((√2 : ℝ) : ℂ) * t) • b₀
  have hAA : inner ℂ A A = (2 : ℂ) := by
    simp only [A, inner_smul_left, inner_smul_right, haa, Complex.conj_ofReal]; linear_combination hs2
  have hBB : inner ℂ B B = (2 : ℂ) := by
    simp only [B, inner_smul_left, inner_smul_right, hbb, map_mul, Complex.conj_ofReal]
    linear_combination (t * starRingEnd ℂ t) * hs2 + 2 * htt
  have hAB : inner ℂ A B = p := by
    simp only [A, B, inner_smul_left, inner_smul_right, Complex.conj_ofReal, t]
    field_simp; linear_combination (p * w) * hs2
  have hBA : inner ℂ B A = starRingEnd ℂ p := by rw [← inner_conj_symm, hAB]
  set d := zeta5 ^ m - 1
  have hd : d ≠ 0 := sub_ne_zero.mpr hzm
  have hdc : starRingEnd ℂ d ≠ 0 := by simpa using hd
  set e1 : V := d⁻¹ • (A - B)
  set e0 : V := A + e1
  have hAe1 : inner ℂ A e1 = -1 := by
    simp only [e1, inner_smul_right, inner_sub_right, hAA, hAB, p, d]
    field_simp; ring
  have he1A : inner ℂ e1 A = -1 := by rw [← inner_conj_symm, hAe1]; simp
  have he11 : inner ℂ e1 e1 = (1 : ℂ) := by
    simp only [e1, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hAA, hAB,
      hBA, hBB, map_inv₀]
    field_simp
    simp only [d, p, map_sub, map_add, map_one]
    linear_combination (-1 : ℂ) * hcm
  have hframe : IsStarFrame e0 e1 :=
    ⟨by simp only [e0, inner_add_left, inner_add_right, hAA, hAe1, he1A, he11]; norm_num,
      he11, by simp only [e0, inner_add_left, hAe1, he11]; norm_num⟩
  refine ⟨e0, e1, hframe, starRoot_mem_all hframe hL.2.1 hm ?_ ?_⟩
  · rw [pow_zero, one_smul, show e0 - e1 = A by simp [e0]]
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0)]; exact hℓ
  · have : e0 - zeta5 ^ m • e1 = B := by
      simp only [e0, e1, smul_smul]
      rw [show A + d⁻¹ • (A - B) - (zeta5 ^ m * d⁻¹) • (A - B) =
        A + (d⁻¹ - zeta5 ^ m * d⁻¹) • (A - B) by module]
      rw [show d⁻¹ - zeta5 ^ m * d⁻¹ = -1 by field_simp; simp only [d]; ring]
      module
    rw [this]
    have ht0 : ((√2 : ℝ) : ℂ) * t ≠ 0 := by
      refine mul_ne_zero hs0 ?_; rintro h0; rw [h0, mul_zero] at htt; exact zero_ne_one htt
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ht0)]; exact hm'

end FiveStarFrame

section PRoots

/-- [LT, proof of Lemma 8.9] For coordinates of `P`-type some value `n_k` equals `2`. -/
theorem exists_starValue_two {α β : ℂ}
    (hP : ‖α‖ ^ 2 * ‖β‖ ^ 2 = 1 / 5 ∧
      (‖α‖ ^ 2 + ‖β‖ ^ 2 = (15 + √5) / 10 ∨ ‖α‖ ^ 2 + ‖β‖ ^ 2 = (15 - √5) / 10))
    (hv : ∀ k, IsAngleValue (starValue α β k)) (h4 : ∀ k, starValue α β k ≠ 4) :
    ∃ k, starValue α β k = 2 := by
  by_contra! h2
  obtain ⟨hS, hS₂⟩ := starValue_sums α β
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨p0, q0, e0, c0⟩ := (hv 0).exists_int
  obtain ⟨p1, q1, e1, c1⟩ := (hv 1).exists_int
  obtain ⟨p2, q2, e2, c2⟩ := (hv 2).exists_int
  obtain ⟨p3, q3, e3, c3⟩ := (hv 3).exists_int
  obtain ⟨p4, q4, e4, c4⟩ := (hv 4).exists_int
  have bound : ∀ (p q : ℤ), ((q = 0 ∧ (p = 0 ∨ p = 2 ∨ p = 4 ∨ p = 8)) ∨ (p = 3 ∧ (q = 1 ∨ q = -1))) →
      ¬ (p = 8 ∧ q = 0) → ¬ (p = 4 ∧ q = 0) → p * p + 5 * q * q - 10 * p ≥ -16 := by
    rintro p q (⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) h8 h4' <;> simp_all
  have n4 : ∀ k (p q : ℤ), starValue α β k = (p + q * √5) / 2 → ¬ (p = 8 ∧ q = 0) := by
    rintro k p q hk ⟨rfl, rfl⟩; apply h4 k; rw [hk]; norm_num
  have n2 : ∀ k (p q : ℤ), starValue α β k = (p + q * √5) / 2 → ¬ (p = 4 ∧ q = 0) := by
    rintro k p q hk ⟨rfl, rfl⟩; apply h2 k; rw [hk]; norm_num
  have b0 := bound p0 q0 c0 (n4 0 _ _ e0) (n2 0 _ _ e0)
  have b1 := bound p1 q1 c1 (n4 1 _ _ e1) (n2 1 _ _ e1)
  have b2 := bound p2 q2 c2 (n4 2 _ _ e2) (n2 2 _ _ e2)
  have b3 := bound p3 q3 c3 (n4 3 _ _ e3) (n2 3 _ _ e3)
  have b4 := bound p4 q4 c4 (n4 4 _ _ e4) (n2 4 _ _ e4)
  rw [e0, e1, e2, e3, e4] at hS hS₂
  obtain ⟨hprod, hsum⟩ := hP
  rw [hprod] at hS₂
  rcases hsum with hs | hs <;> rw [hs] at hS hS₂
  · have I1 := eq_of_add_mul_sqrt_five (p := p0 + p1 + p2 + p3 + p4)
      (q := q0 + q1 + q2 + q3 + q4) (P := 15) (Q := 1) (by push_cast; linear_combination 2 * hS)
    have I2 := eq_of_add_mul_sqrt_five
      (p := p0 * p0 + 5 * q0 * q0 + p1 * p1 + 5 * q1 * q1 + p2 * p2 + 5 * q2 * q2 +
        p3 * p3 + 5 * q3 * q3 + p4 * p4 + 5 * q4 * q4)
      (q := 2 * (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4)) (P := 54) (Q := 6) (by
        push_cast
        linear_combination 4 * hS₂ + (-(q0 : ℝ) ^ 2 - q1 ^ 2 - q2 ^ 2 - q3 ^ 2 - q4 ^ 2 + 1 / 5) * h5)
    nlinarith [I1.1, I2.1]
  · have I1 := eq_of_add_mul_sqrt_five (p := p0 + p1 + p2 + p3 + p4)
      (q := q0 + q1 + q2 + q3 + q4) (P := 15) (Q := -1) (by push_cast; linear_combination 2 * hS)
    have I2 := eq_of_add_mul_sqrt_five
      (p := p0 * p0 + 5 * q0 * q0 + p1 * p1 + 5 * q1 * q1 + p2 * p2 + 5 * q2 * q2 +
        p3 * p3 + 5 * q3 * q3 + p4 * p4 + 5 * q4 * q4)
      (q := 2 * (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4)) (P := 54) (Q := -6) (by
        push_cast
        linear_combination 4 * hS₂ + (-(q0 : ℝ) ^ 2 - q1 ^ 2 - q2 ^ 2 - q3 ^ 2 - q4 ^ 2 + 1 / 5) * h5)
    nlinarith [I1.1, I2.1]

end PRoots

section StarLines

variable {e0 e1 : V}

omit [FiniteDimensional ℂ V] in
theorem IsStarFrame.orthonormal (h : IsStarFrame e0 e1) : Orthonormal ℂ ![e0, e1] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using h.e00
  · simpa using h.e01
  · simpa using h.e10
  · simpa using h.e11

omit [FiniteDimensional ℂ V] in
/-- The lines of `D_2^{(5)}(e₀, e₁)` are the lines `⟨e₀ - ζ^k e₁⟩`. -/
theorem mem_dLines_star_iff {ℓ : Submodule ℂ V} :
    ℓ ∈ dLines ![e0, e1] 5 ↔ ∃ k, ℓ = ℂ ∙ (e0 - zeta5 ^ k • e1) := by
  constructor
  · rintro ⟨a, b, hab, η, hη, rfl⟩
    obtain ⟨i, -, rfl⟩ := isPrimitiveRoot_zeta5.eq_pow_of_pow_eq_one hη
    have hη0 : zeta5 ^ i ≠ 0 := pow_ne_zero _ (by
      intro hz; have := zeta5_pow_five; rw [hz] at this; norm_num at this)
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨i, rfl⟩
    · refine ⟨4 * i, ?_⟩
      have hinv : (zeta5 ^ i)⁻¹ = zeta5 ^ (4 * i) := by
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← pow_add]; rw [zeta5_pow_eq_of_mod (b := 0) (by omega), pow_zero]
      rw [span_sub_smul_comm hη0, hinv]; rfl
    · exact absurd rfl hab
  · rintro ⟨k, rfl⟩
    exact ⟨0, 1, by simp, zeta5 ^ k, by rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow],
      rfl⟩

omit [FiniteDimensional ℂ V] in
theorem dLines_star_subset {N : Set (Submodule ℂ V)}
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ N) : dLines ![e0, e1] 5 ⊆ N := fun ℓ hℓ => by
  obtain ⟨k, rfl⟩ := mem_dLines_star_iff.mp hℓ; exact hσ k

omit [FiniteDimensional ℂ V] in
/-- `D_2^{(5)}` is indecomposable: its lines are pairwise not orthogonal. -/
theorem not_isDecomposable_dLines_star (h : IsStarFrame e0 e1) :
    ¬ IsDecomposable (dLines ![e0, e1] 5) := by
  apply not_isDecomposable_of_connected
  intro ℓ hℓ ℓ' hℓ'
  obtain ⟨k, rfl⟩ := mem_dLines_star_iff.mp hℓ
  obtain ⟨k', rfl⟩ := mem_dLines_star_iff.mp hℓ'
  have hne : ∀ a b : ℕ, ¬ (ℂ ∙ (e0 - zeta5 ^ a • e1)) ⟂ ℂ ∙ (e0 - zeta5 ^ b • e1) := by
    intro a b hab
    rw [Submodule.isOrtho_span] at hab
    have := hab rfl rfl
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h.e00, h.e11,
      h.e01, h.e10, conj_zeta5_pow] at this
    have h1 : zeta5 ^ (4 * a) * zeta5 ^ b = -1 := by linear_combination this
    have h5 : (zeta5 ^ (4 * a) * zeta5 ^ b) ^ 5 = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 4 * a * 5 = 5 * (4 * a) by ring,
        show b * 5 = 5 * b by ring, pow_mul, zeta5_pow_five, one_pow, pow_mul, zeta5_pow_five,
        one_pow, one_mul]
    rw [h1] at h5; norm_num at h5
  exact ⟨_, mem_dLines_star_iff.mpr ⟨k, rfl⟩, hne k k, hne k k'⟩

end StarLines

section ClassifyRoot

variable {e0 e1 : V}

/-- [LT, Lemmas 8.8 and 8.9] Let `L` be a `5`-system containing `D_2^{(5)}(e₀, e₁)` but not
`D_3^{(5)}`. A root `x` of `L` spans a line of the star, is orthogonal to `e₀, e₁`, spans a
`Z`-line of an `H₃ ⊆ L` through the star, or has coordinates of `P`-type. -/
theorem classify_root (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L) (hnoD : ¬ HasDLines 5 L 3) {x : V}
    (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) :
    ℂ ∙ x ∈ dLines ![e0, e1] 5 ∨ (inner ℂ e0 x = 0 ∧ inner ℂ e1 x = 0) ∨
    (∃ u, IsStarDir e0 e1 u ∧ (∀ s, ℂ ∙ zA e0 e1 u s ∈ L) ∧ (∀ s, ℂ ∙ zB e0 e1 u s ∈ L) ∧
      ∃ s, ℂ ∙ x = ℂ ∙ zA e0 e1 u s ∨ ℂ ∙ x = ℂ ∙ zB e0 e1 u s) ∨
    (inner ℂ e0 x ≠ 0 ∧ inner ℂ e1 x ≠ 0 ∧
      ‖inner ℂ e0 x‖ ^ 2 * ‖inner ℂ e1 x‖ ^ 2 = 1 / 5 ∧
      (‖inner ℂ e0 x‖ ^ 2 + ‖inner ℂ e1 x‖ ^ 2 = (15 + √5) / 10 ∨
        ‖inner ℂ e0 x‖ ^ 2 + ‖inner ℂ e1 x‖ ^ 2 = (15 - √5) / 10)) := by
  have hf := h.orthonormal
  have hDL := dLines_star_subset hσ
  by_cases hxD : ℂ ∙ x ∈ dLines ![e0, e1] 5
  · exact Or.inl hxD
  by_cases h00 : inner ℂ e0 x = 0 ∧ inner ℂ e1 x = 0
  · exact Or.inr (Or.inl h00)
  right; right
  by_cases hboth : inner ℂ e0 x ≠ 0 ∧ inner ℂ e1 x ≠ 0
  · rcases starPair_of_dFive hf hL hDL hx2 hxL hxD (h := 0) (j := 1) (by simp) hboth.1
      hboth.2 with ⟨k, hk, hn⟩ | hP
    · left
      obtain ⟨u, hu, hxu⟩ := exists_zRoot h hx2 hk hn
      obtain ⟨hA, hB⟩ := zLines_mem h hu hL.2.1 hσ (by
        rcases hxu with e | e
        · exact Or.inl ⟨_, e ▸ hxL⟩
        · exact Or.inr ⟨_, e ▸ hxL⟩)
      exact ⟨u, hu, hA, hB, _, hxu⟩
    · exact Or.inr ⟨hboth.1, hboth.2, hP⟩
  -- Exactly one coordinate vanishes: Lemma 7.20 gives `D_3^{(5)}`.
  exfalso
  obtain ⟨s, i, hsi, hs, hi⟩ : ∃ s i : Fin 2, s ≠ i ∧ inner ℂ (![e0, e1] s) x = 0 ∧
      inner ℂ (![e0, e1] i) x ≠ 0 := by
    by_cases h0 : inner ℂ e0 x = 0
    · exact ⟨0, 1, by simp, h0, fun h1 => h00 ⟨h0, h1⟩⟩
    · exact ⟨1, 0, by simp, by by_contra h1; exact hboth ⟨h0, h1⟩, h0⟩
  have hSL : dLines ![e0, e1] 5 ∪ {ℂ ∙ x} ⊆ L :=
    Set.union_subset hDL (Set.singleton_subset_iff.mpr hxL)
  have hXind : ¬ IsDecomposable (dLines ![e0, e1] 5 ∪ {ℂ ∙ x}) := by
    rw [Set.union_singleton]
    obtain ⟨a, ha, hax⟩ := exists_dLines_five_not_isOrtho (Ne.symm hsi) hi
    exact not_isDecomposable_insert (not_isDecomposable_dLines_star h) hxD ha hax
  have hNind := not_isDecomposable_starClosure hL.2.1 hSL hXind
  rcases dLines_extension_of_inner_eq_zero hf ⟨0, 1, by simp⟩ (k := 5) (m := 5) (by norm_num)
    le_rfl le_rfl hL hDL hx2 hxL hxD hNind hs with ⟨-, -, hk | hk⟩ | ⟨j, g, hg, hfg, hxg⟩ |
    ⟨hk, -⟩
  · norm_num at hk
  · norm_num at hk
  · set N := starClosure L (dLines ![e0, e1] 5 ∪ {ℂ ∙ x})
    have hNL : N ⊆ L := starClosure_subset_of le_rfl hL.2.1 hSL
    have hNeq : N = starClosure N (dLines ![e0, e1] 5 ∪ {ℂ ∙ x}) :=
      starClosure_starClosure hL.2.1 hSL
    rw [hxg] at hNeq
    have hND := eq_dLines_extendFamily hf ⟨0, 1, by simp⟩ (by norm_num) hg hfg
      isStarClosed_starClosure hNeq
    exact hnoD (by simpa using hasDLines_of (orthonormal_extendFamily hf hg hfg) (hND ▸ hNL))
  · norm_num at hk

theorem not_P_of_norm_eq {a b : ℝ} (hab : a = b) (hP : a * b = 1 / 5)
    (hs : a + b = (15 + √5) / 10 ∨ a + b = (15 - √5) / 10) : False := by
  subst hab
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases hs with hs | hs
  · have : a = (15 + √5) / 20 := by linarith
    rw [this] at hP; nlinarith
  · have : a = (15 - √5) / 20 := by linarith
    rw [this] at hP; nlinarith

omit [FiniteDimensional ℂ V] in
theorem inner_starRoot_ne_zero (h : IsStarFrame e0 e1) (a b : ℕ) :
    inner ℂ (e0 - zeta5 ^ a • e1) (e0 - zeta5 ^ b • e1) ≠ 0 := by
  intro hab
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h.e00, h.e11,
    h.e01, h.e10, conj_zeta5_pow] at hab
  have h1 : zeta5 ^ (4 * a) * zeta5 ^ b = -1 := by linear_combination hab
  have h5 : (zeta5 ^ (4 * a) * zeta5 ^ b) ^ 5 = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 4 * a * 5 = 5 * (4 * a) by ring,
      show b * 5 = 5 * b by ring, pow_mul, zeta5_pow_five, one_pow, pow_mul, zeta5_pow_five,
      one_pow, one_mul]
  rw [h1] at h5; norm_num at h5

/-- [LT, proof of Lemma 8.9] For a root `y` of `P`-type there is `k` with
`|(e₀ - ζ^k e₁, y)|² = 2`. -/
theorem exists_two_of_P (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L) {y : V}
    (hy2 : inner ℂ y y = (2 : ℂ)) (hyL : ℂ ∙ y ∈ L) (hyD : ℂ ∙ y ∉ dLines ![e0, e1] 5)
    (hP : ‖inner ℂ e0 y‖ ^ 2 * ‖inner ℂ e1 y‖ ^ 2 = 1 / 5 ∧
      (‖inner ℂ e0 y‖ ^ 2 + ‖inner ℂ e1 y‖ ^ 2 = (15 + √5) / 10 ∨
        ‖inner ℂ e0 y‖ ^ 2 + ‖inner ℂ e1 y‖ ^ 2 = (15 - √5) / 10)) :
    ∃ k, ‖inner ℂ (e0 - zeta5 ^ k • e1) y‖ ^ 2 = 2 := by
  have he : ∀ k, starValue (inner ℂ e0 y) (inner ℂ e1 y) k =
      ‖inner ℂ (e0 - zeta5 ^ k • e1) y‖ ^ 2 := fun k => by
    rw [starValue, inner_sub_left, inner_smul_left, fifthRoot_eq_pow]
  have hmem : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ dLines ![e0, e1] 5 := fun k =>
    mem_dLines_star_iff.mpr ⟨k, rfl⟩
  obtain ⟨k, hk⟩ := exists_starValue_two hP (fun k => by
      rw [he]; exact isAngleValue_of_isKSystem le_rfl hL (inner_starRoot_self h k) hy2 (hσ k) hyL)
    (fun k => by
      rw [he]
      have h5u : √5 < 3 := by
        nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
      have hne : ℂ ∙ (e0 - zeta5 ^ k • e1) ≠ ℂ ∙ y := fun heq => hyD (heq ▸ hmem k)
      rcases norm_inner_sq_of_isKSystem le_rfl hL (inner_starRoot_self h k) hy2 (hσ k) hyL hne with
        h0 | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0 | h0, -⟩ <;> rw [h0] <;> intro h4 <;>
        nlinarith [Real.sqrt_nonneg 5])
  exact ⟨k, by rw [← he]; exact hk⟩

/-- [LT, proof of Lemma 8.9] If `|(a_k, y)|² = 2` for a root `y` of `P`-type, `a_k = e₀ - ζ^k e₁`,
the reflection `z = a_k - (y, a_k) y` of `a_k` in `y` spans a `Z`-line of an `H₃ ⊆ L` through the
star. -/
theorem zLine_of_P (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L) (hnoD : ¬ HasDLines 5 L 3) {y : V}
    (hy2 : inner ℂ y y = (2 : ℂ)) (hyL : ℂ ∙ y ∈ L)
    (hP : ‖inner ℂ e0 y‖ ^ 2 * ‖inner ℂ e1 y‖ ^ 2 = 1 / 5 ∧
      (‖inner ℂ e0 y‖ ^ 2 + ‖inner ℂ e1 y‖ ^ 2 = (15 + √5) / 10 ∨
        ‖inner ℂ e0 y‖ ^ 2 + ‖inner ℂ e1 y‖ ^ 2 = (15 - √5) / 10)) {k : ℕ}
    (hk : ‖inner ℂ (e0 - zeta5 ^ k • e1) y‖ ^ 2 = 2) :
    ∃ u, IsStarDir e0 e1 u ∧ (∀ s, ℂ ∙ zA e0 e1 u s ∈ L) ∧ (∀ s, ℂ ∙ zB e0 e1 u s ∈ L) ∧
      ∃ s, ℂ ∙ ((e0 - zeta5 ^ k • e1) - inner ℂ y (e0 - zeta5 ^ k • e1) • y) = ℂ ∙ zA e0 e1 u s ∨
        ℂ ∙ ((e0 - zeta5 ^ k • e1) - inner ℂ y (e0 - zeta5 ^ k • e1) • y) = ℂ ∙ zB e0 e1 u s := by
  set a := e0 - zeta5 ^ k • e1
  set c := inner ℂ y a
  set z := a - c • y
  have hzL : ℂ ∙ z ∈ L := span_reflect_mem hL.2.1 hy2 hyL (hσ k)
  have hac : inner ℂ a y = starRingEnd ℂ c := by rw [← inner_conj_symm]
  have hcc : starRingEnd ℂ c * c = 2 := by
    rw [Complex.conj_mul']
    have : ‖inner ℂ y a‖ ^ 2 = 2 := by rw [norm_inner_symm]; exact hk
    exact_mod_cast this
  have haa : inner ℂ a a = (2 : ℂ) := inner_starRoot_self h k
  have hya : inner ℂ y a = c := rfl
  have hz2 : inner ℂ z z = (2 : ℂ) := by
    simp only [z, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, haa, hy2,
      hac, hya]
    ring
  have haz : inner ℂ a z = 0 := by
    simp only [z, inner_sub_right, inner_smul_right, haa, hac]
    linear_combination (-1 : ℂ) * hcc
  -- `z` is neither a star line, nor orthogonal to the plane, nor of `P`-type.
  have hzk : inner ℂ e1 z = zeta5 ^ k * inner ℂ e0 z := by
    have : inner ℂ a z = inner ℂ e0 z - zeta5 ^ (4 * k) * inner ℂ e1 z := by
      simp only [a, inner_sub_left, inner_smul_left, conj_zeta5_pow]
    rw [haz] at this
    have hkk : zeta5 ^ k * zeta5 ^ (4 * k) = 1 := by
      rw [← pow_add, zeta5_pow_eq_of_mod (b := 0) (by omega), pow_zero]
    linear_combination (zeta5 ^ k) * this - inner ℂ e1 z * hkk
  have hnz : ‖inner ℂ e1 z‖ = ‖inner ℂ e0 z‖ := by
    rw [hzk, norm_mul, norm_pow, show ‖zeta5‖ = 1 from norm_fifthRoot 1, one_pow, one_mul]
  rcases classify_root h hL hσ hnoD hz2 hzL with hzD | ⟨h0, h1⟩ | hZ | ⟨-, -, hzP⟩
  · obtain ⟨j, hj⟩ := mem_dLines_star_iff.mp hzD
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hj ▸ Submodule.mem_span_singleton_self z : z ∈ ℂ ∙ (e0 - zeta5 ^ j • e1))
    rw [← ht, inner_smul_right] at haz
    rcases mul_eq_zero.mp haz with h0 | h0
    · rw [h0, zero_smul] at ht
      rw [← ht, inner_zero_left] at hz2; norm_num at hz2
    · exact absurd h0 (inner_starRoot_ne_zero h k j)
  · exfalso
    have e0z : inner ℂ e0 z = 1 - c * inner ℂ e0 y := by
      simp only [z, a, inner_sub_right, inner_smul_right, h.e00, h.e01]; ring
    have e1z : inner ℂ e1 z = -zeta5 ^ k - c * inner ℂ e1 y := by
      simp only [z, a, inner_sub_right, inner_smul_right, h.e11, h.e10]; ring
    rw [h0] at e0z; rw [h1] at e1z
    have hc : ‖c‖ ^ 2 = 2 := by
      have := congrArg Complex.re hcc
      rw [Complex.conj_mul'] at this; norm_cast at this
    have n0 : ‖c‖ * ‖inner ℂ e0 y‖ = 1 := by
      rw [← norm_mul, show c * inner ℂ e0 y = 1 by linear_combination e0z, norm_one]
    have n1 : ‖c‖ * ‖inner ℂ e1 y‖ = 1 := by
      rw [← norm_mul, show c * inner ℂ e1 y = -zeta5 ^ k by linear_combination e1z, norm_neg,
        norm_pow, show ‖zeta5‖ = 1 from norm_fifthRoot 1, one_pow]
    have hc0 : ‖c‖ ≠ 0 := by intro h0; rw [h0, zero_mul] at n0; norm_num at n0
    have : ‖inner ℂ e0 y‖ = ‖inner ℂ e1 y‖ := mul_left_cancel₀ hc0 (n0.trans n1.symm)
    exact not_P_of_norm_eq (by rw [this]) hP.1 hP.2
  · exact hZ
  · exfalso; exact not_P_of_norm_eq (by rw [hnz]) hzP.1 hzP.2

end ClassifyRoot

section PPhase

variable {e0 e1 u : V}


omit [FiniteDimensional ℂ V] in
theorem inner_starRoot_vS (h : IsStarFrame e0 e1) (j t : ℕ) :
    inner ℂ (e0 - zeta5 ^ j • e1) (vS e0 e1 t) = zeta5 ^ t - zeta5 ^ (4 * j) * zeta5 ^ (4 * t) := by
  simp only [vS, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right, h.e00, h.e11,
    h.e01, h.e10, conj_zeta5_pow]
  ring

omit [FiniteDimensional ℂ V] in
/-- The reflection in `z_A(2)` maps `a₀` and `z_A(0)` to vectors orthogonal to `a₄`; the
reflection in `z_A(1)` maps `a₀` and `z_B(0)` to vectors orthogonal to `a₄`. -/
theorem orth_reflect (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) :
    (inner ℂ (e0 - zeta5 ^ 4 • e1) ((e0 - zeta5 ^ 0 • e1) -
      inner ℂ (zA e0 e1 u 2) (e0 - zeta5 ^ 0 • e1) • zA e0 e1 u 2) = 0 ∧
    inner ℂ (e0 - zeta5 ^ 4 • e1) (zA e0 e1 u 0 -
      inner ℂ (zA e0 e1 u 2) (zA e0 e1 u 0) • zA e0 e1 u 2) = 0) ∧
    (inner ℂ (e0 - zeta5 ^ 4 • e1) ((e0 - zeta5 ^ 0 • e1) -
      inner ℂ (zA e0 e1 u 1) (e0 - zeta5 ^ 0 • e1) • zA e0 e1 u 1) = 0 ∧
    inner ℂ (e0 - zeta5 ^ 4 • e1) (zB e0 e1 u 0 -
      inner ℂ (zA e0 e1 u 1) (zB e0 e1 u 0) • zA e0 e1 u 1) = 0) := by
  have p5 : zeta5 ^ 5 = 1 := zeta5_pow_five
  have hz1 := zeta5_add_pow_four
  have hz2 := zeta5_sq_add_cube
  push_cast at hz1 hz2
  have h5 : (√5 : ℂ) ^ 2 = 5 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrA : (rootA : ℂ) ^ 2 = (5 + √5) / 10 := by rw [← Complex.ofReal_pow, rootA_sq]; push_cast; ring
  have hhA : (heightA : ℂ) ^ 2 = (5 - √5) / 5 := by
    rw [← Complex.ofReal_pow, heightA_sq]; push_cast; ring
  have hrB : (rootB : ℂ) = rootA * ((√5 - 1) / 2) := by rw [rootB_eq]; push_cast; ring
  have hdir := inner_starRoot_dir hu
  have r : ∀ n m : ℕ, n % 5 = m % 5 → zeta5 ^ n = zeta5 ^ m := fun n m h => zeta5_pow_eq_of_mod h
  have i0 : ∀ j : ℕ, inner ℂ (e0 - zeta5 ^ j • e1) e0 = 1 := fun j => by
    simp only [inner_sub_left, inner_smul_left, h.e00, h.e10]; ring
  have i1 : ∀ j : ℕ, inner ℂ (e0 - zeta5 ^ j • e1) e1 = -zeta5 ^ (4 * j) := fun j => by
    simp only [inner_sub_left, inner_smul_left, h.e11, h.e01, conj_zeta5_pow]; ring
  have v0 : ∀ t : ℕ, inner ℂ (vS e0 e1 t) e0 = zeta5 ^ (4 * t) := fun t => by
    simp only [vS, inner_add_left, inner_smul_left, h.e00, h.e10, conj_zeta5_pow]; ring
  have v1 : ∀ t : ℕ, inner ℂ (vS e0 e1 t) e1 = zeta5 ^ (4 * (4 * t)) := fun t => by
    simp only [vS, inner_add_left, inner_smul_left, h.e11, h.e01, conj_zeta5_pow]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [inner_sub_right, inner_smul_right, zA, inner_add_left, inner_add_right,
      inner_smul_left, Complex.conj_ofReal, inner_starRoot_vS h, hu.ue0, hu.ue1, hdir, i0, i1,
      v0, v1, pow_zero, mul_zero, add_zero, one_mul]
    rw [r (4 * 4) 1 rfl, r (4 * 2) 3 rfl, r (4 * (4 * 2)) 2 rfl, pow_one]
    linear_combination (2 / 5 + (1 + zeta5 - zeta5 ^ 2 - zeta5 ^ 4) / 5) * hz1 + (2 / 5 : ℂ) * hz2 +
      ((zeta5 + zeta5 ^ 3) / 5 - (5 + √5) / 10 * (1 + zeta5 - zeta5 ^ 2)) * p5 -
      ((zeta5 ^ 3 - zeta5 ^ 2) * (zeta5 ^ 2 - zeta5 ^ 4)) * hrA
  · simp only [inner_sub_right, inner_smul_right, inner_vS_vS h, hu.uu, zA,
      inner_add_left, inner_add_right, inner_smul_left, Complex.conj_ofReal, inner_starRoot_vS h,
      hdir, inner_dir_vS hu, inner_vS_dir hu, pow_zero, mul_zero, add_zero,
      mul_one]
    rw [r (4 * 4) 1 rfl, r (4 * 2) 3 rfl, r (4 * (4 * 2)) 2 rfl, pow_one]
    linear_combination (rootA : ℂ) * (zeta5 - zeta5 ^ 3 - 1) * p5 -
      (rootA : ℂ) * (zeta5 ^ 2 - zeta5 ^ 4) * hz1 + (rootA : ℂ) * (zeta5 ^ 2 - zeta5 ^ 4) / 20 * h5 -
      (rootA : ℂ) * ((5 + √5) / 10) * (zeta5 ^ 2 - zeta5 ^ 4) * hz2 -
      (rootA : ℂ) * (zeta5 ^ 2 + zeta5 ^ 3) * (zeta5 ^ 2 - zeta5 ^ 4) * hrA -
      (rootA : ℂ) * (zeta5 ^ 2 - zeta5 ^ 4) * hhA
  · simp only [inner_sub_right, inner_smul_right, zA, inner_add_left, inner_add_right,
      inner_smul_left, Complex.conj_ofReal, inner_starRoot_vS h, hu.ue0, hu.ue1, hdir, i0, i1,
      v0, v1, pow_zero, mul_zero, add_zero, one_mul, mul_one]
    rw [r (4 * 4) 1 rfl, pow_one]
    linear_combination (2 / 5 + (1 + zeta5 - zeta5 ^ 2 - zeta5 ^ 4) / 5) * hz1 + (2 / 5 : ℂ) * hz2 +
      ((zeta5 + zeta5 ^ 3) / 5 - (5 + √5) / 10 * (1 + zeta5 - zeta5 ^ 4)) * p5 -
      ((zeta5 ^ 4 - zeta5) * (zeta5 - zeta5 * zeta5 ^ 4)) * hrA
  · have hAB : (rootA : ℂ) * rootB = √5 / 5 := by
      rw [← Complex.ofReal_mul, rootA_mul_rootB]; push_cast; ring
    have hhAB : (heightA : ℂ) * heightB = 2 * √5 / 5 := by
      rw [← Complex.ofReal_mul, heightA_mul_heightB]; push_cast; ring
    simp only [inner_sub_right, inner_smul_right, inner_vS_vS h, hu.uu, zA, zB,
      inner_add_left, inner_add_right, inner_smul_left, Complex.conj_ofReal, inner_starRoot_vS h,
      hdir, inner_dir_vS hu, inner_vS_dir hu, pow_zero, mul_zero, add_zero,
      mul_one]
    rw [r (4 * 4) 1 rfl, pow_one]
    linear_combination (rootA : ℂ) * (√5 - 1) / 2 * p5 +
      (rootA : ℂ) * (zeta5 - zeta5 ^ 5) / 10 * h5 + (rootA : ℂ) * √5 * (zeta5 - zeta5 ^ 5) / 5 * hz1 -
      (1 - zeta5) * hrB + (zeta5 ^ 4 + zeta5) * rootA * (zeta5 - zeta5 ^ 5) * hAB -
      (rootA : ℂ) * (zeta5 - zeta5 ^ 5) * hhAB

end PPhase

section PForce

variable {e0 e1 u : V}

theorem sqrt_five_bounds : 2.236 < √5 ∧ √5 < 2.2361 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

omit [FiniteDimensional ℂ V] in
theorem inner_e0_zA (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) (s : ℕ) :
    inner ℂ e0 (zA e0 e1 u s) = rootA * zeta5 ^ s := by
  simp only [zA, vS, inner_add_right, inner_smul_right, h.e00, h.e01, hu.e0u]; ring

omit [FiniteDimensional ℂ V] in
theorem inner_e1_zA (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) (s : ℕ) :
    inner ℂ e1 (zA e0 e1 u s) = starRingEnd ℂ (inner ℂ e0 (zA e0 e1 u s)) := by
  rw [inner_e0_zA h hu, map_mul, Complex.conj_ofReal, conj_zeta5_pow]
  simp only [zA, vS, inner_add_right, inner_smul_right, h.e11, h.e10, hu.e1u]; ring

omit [FiniteDimensional ℂ V] in
theorem inner_e0_zB (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) (s : ℕ) :
    inner ℂ e0 (zB e0 e1 u s) = -rootB * zeta5 ^ s := by
  simp only [zB, vS, inner_add_right, inner_smul_right, h.e00, h.e01, hu.e0u]; ring

omit [FiniteDimensional ℂ V] in
theorem inner_e1_zB (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) (s : ℕ) :
    inner ℂ e1 (zB e0 e1 u s) = starRingEnd ℂ (inner ℂ e0 (zB e0 e1 u s)) := by
  rw [inner_e0_zB h hu, map_mul, map_neg, Complex.conj_ofReal, conj_zeta5_pow]
  simp only [zB, vS, inner_add_right, inner_smul_right, h.e11, h.e10, hu.e1u]; ring

omit [FiniteDimensional ℂ V] in
theorem inner_vS_vS_im (h : IsStarFrame e0 e1) (s t : ℕ) :
    (inner ℂ (vS e0 e1 s) (vS e0 e1 t)).im = 0 := by
  rw [inner_vS_vS h]
  have : zeta5 ^ (4 * (4 * s)) * zeta5 ^ (4 * t) =
      starRingEnd ℂ (zeta5 ^ (4 * s) * zeta5 ^ t) := by
    rw [map_mul, conj_zeta5_pow, conj_zeta5_pow]
  rw [this, Complex.add_im, Complex.conj_im]; ring

omit [FiniteDimensional ℂ V] in
/-- The `Z`-roots of one `H₃` have real inner products. -/
theorem inner_zRoots_im (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) {x z : V}
    (hx : ∃ t, x = zA e0 e1 u t ∨ x = zB e0 e1 u t) (hz : ∃ s, z = zA e0 e1 u s ∨ z = zB e0 e1 u s) :
    (inner ℂ x z).im = 0 := by
  obtain ⟨t, rfl | rfl⟩ := hx <;> obtain ⟨s, rfl | rfl⟩ := hz <;>
  · simp only [zA, zB, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_dir_vS hu, inner_vS_dir hu, hu.uu, Complex.conj_ofReal, map_neg]
    simp [Complex.mul_im, inner_vS_vS_im h]

omit [FiniteDimensional ℂ V] in
/-- A vector `c (z - ρ x)` with `z, x` among `Z`-roots of one `H₃` and `ρ` real has coordinates of
equal absolute value. -/
theorem norm_coords_eq (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) {x z : V}
    (hx : ∃ t, x = zA e0 e1 u t ∨ x = zB e0 e1 u t) (hz : ∃ s, z = zA e0 e1 u s ∨ z = zB e0 e1 u s)
    (c : ℂ) {ρ : ℂ} (hρ : ρ.im = 0) :
    ‖inner ℂ e1 (c • (z - ρ • x))‖ = ‖inner ℂ e0 (c • (z - ρ • x))‖ := by
  have hconj : ∀ v, (∃ s, v = zA e0 e1 u s ∨ v = zB e0 e1 u s) →
      inner ℂ e1 v = starRingEnd ℂ (inner ℂ e0 v) := by
    rintro v ⟨s, rfl | rfl⟩
    · exact inner_e1_zA h hu s
    · exact inner_e1_zB h hu s
  have hρc : starRingEnd ℂ ρ = ρ := Complex.conj_eq_iff_im.mpr hρ
  simp only [inner_smul_right, inner_sub_right, hconj z hz, hconj x hx, norm_mul]
  congr 1
  rw [← hρc, ← map_mul, ← map_sub, Complex.norm_conj, hρc]

/-- [replaces LT, proof of Theorem 8.10] A root `y` of `P`-type with `c y = a₀ - ν z₀`,
`z₀ ∈ {z_A(0), z_B(0)}` of `H₃(u) ⊆ L`, forces `H₃(ε u) ⊆ L` for `ε ∈ {κ₀, κ̄₀}`: the reflection of
`y` in `x = z_A(2)`, resp. `z_A(1)`, spans a `Z`-line of `H₃(ε u)`. -/
theorem P_forces (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L) (hnoD : ¬ HasDLines 5 L 3)
    (hu : IsStarDir e0 e1 u) (hUA : ∀ s, ℂ ∙ zA e0 e1 u s ∈ L) (_hUB : ∀ s, ℂ ∙ zB e0 e1 u s ∈ L)
    {y : V} (hy2 : inner ℂ y y = (2 : ℂ)) (hyL : ℂ ∙ y ∈ L)
    (hP : ‖inner ℂ e0 y‖ ^ 2 * ‖inner ℂ e1 y‖ ^ 2 = 1 / 5 ∧
      (‖inner ℂ e0 y‖ ^ 2 + ‖inner ℂ e1 y‖ ^ 2 = (15 + √5) / 10 ∨
        ‖inner ℂ e0 y‖ ^ 2 + ‖inner ℂ e1 y‖ ^ 2 = (15 - √5) / 10))
    {c ν : ℂ} (hc : c ≠ 0) {z0 : V} (hz0 : z0 = zA e0 e1 u 0 ∨ z0 = zB e0 e1 u 0)
    (hy : c • y = (e0 - zeta5 ^ 0 • e1) - ν • z0) :
    ∃ ε : ℂ, (ε = kappa0 ∨ ε = starRingEnd ℂ kappa0) ∧ IsStarDir e0 e1 (ε • u) ∧
      (∀ s, ℂ ∙ zA e0 e1 (ε • u) s ∈ L) ∧ (∀ s, ℂ ∙ zB e0 e1 (ε • u) s ∈ L) ∧
      ∃ x, (x = zA e0 e1 u 2 ∨ x = zA e0 e1 u 1) ∧ ∃ s,
        ℂ ∙ (y - inner ℂ x y • x) = ℂ ∙ zA e0 e1 (ε • u) s ∨
        ℂ ∙ (y - inner ℂ x y • x) = ℂ ∙ zB e0 e1 (ε • u) s := by
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := orth_reflect h hu
  -- The reflecting root `x` and the two orthogonality relations.
  obtain ⟨x, hxdef, t, hxt, ha, hz⟩ : ∃ x, (x = zA e0 e1 u 2 ∨ x = zA e0 e1 u 1) ∧ ∃ t,
      x = zA e0 e1 u t ∧
      inner ℂ (e0 - zeta5 ^ 4 • e1) ((e0 - zeta5 ^ 0 • e1) - inner ℂ x (e0 - zeta5 ^ 0 • e1) • x) = 0 ∧
      inner ℂ (e0 - zeta5 ^ 4 • e1) (z0 - inner ℂ x z0 • x) = 0 := by
    rcases hz0 with rfl | rfl
    · exact ⟨_, Or.inl rfl, 2, rfl, o1, o2⟩
    · exact ⟨_, Or.inr rfl, 1, rfl, o3, o4⟩
  have hx2 : inner ℂ x x = (2 : ℂ) := hxt ▸ inner_zA_self h hu t
  have hxL : ℂ ∙ x ∈ L := hxt ▸ hUA t
  set w := y - inner ℂ x y • x with hwdef
  have hwL : ℂ ∙ w ∈ L := span_reflect_mem hL.2.1 hx2 hxL hyL
  have hxy : inner ℂ y x = starRingEnd ℂ (inner ℂ x y) := by rw [inner_conj_symm]
  have hw2 : inner ℂ w w = (2 : ℂ) := by
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hy2, hx2, hxy]
    ring
  have hyw : y = w - inner ℂ x w • x := by
    simp only [w, inner_sub_right, inner_smul_right, hx2]; module
  -- `w ⟂ a₄`.
  have hw4 : inner ℂ (e0 - zeta5 ^ 4 • e1) w = 0 := by
    have hcw : c • w = ((e0 - zeta5 ^ 0 • e1) - inner ℂ x (e0 - zeta5 ^ 0 • e1) • x) -
        ν • (z0 - inner ℂ x z0 • x) := by
      have : inner ℂ x (c • y) = inner ℂ x (e0 - zeta5 ^ 0 • e1) - ν * inner ℂ x z0 := by
        rw [hy, inner_sub_right, inner_smul_right]
      rw [inner_smul_right] at this
      have e1 : c • w = c • y - (c * inner ℂ x y) • x := by rw [hwdef, smul_sub, smul_smul]
      rw [e1, hy, this]; module
    have : c * inner ℂ (e0 - zeta5 ^ 4 • e1) w = 0 := by
      rw [← inner_smul_right, hcw, inner_sub_right, inner_smul_right, ha, hz]; ring
    exact (mul_eq_zero.mp this).resolve_left hc
  have hwk : inner ℂ e1 w = zeta5 ^ 4 * inner ℂ e0 w := by
    have e : inner ℂ (e0 - zeta5 ^ 4 • e1) w = inner ℂ e0 w - zeta5 ^ (4 * 4) * inner ℂ e1 w := by
      simp only [inner_sub_left, inner_smul_left, conj_zeta5_pow]
    rw [hw4, zeta5_pow_eq_of_mod (b := 1) (by norm_num), pow_one] at e
    have h5 : zeta5 ^ 4 * zeta5 = 1 := by rw [← pow_succ, zeta5_pow_five]
    linear_combination zeta5 ^ 4 * e - inner ℂ e1 w * h5
  have hnw : ‖inner ℂ e1 w‖ = ‖inner ℂ e0 w‖ := by
    rw [hwk, norm_mul, norm_pow, show ‖zeta5‖ = 1 from norm_fifthRoot 1, one_pow, one_mul]
  have hxZ : ∃ t, x = zA e0 e1 u t ∨ x = zB e0 e1 u t := ⟨t, Or.inl hxt⟩
  rcases classify_root h hL hσ hnoD hw2 hwL with hwD | ⟨h0, h1⟩ | ⟨u'', hu'', hA'', hB'', s, hws⟩ |
    ⟨-, -, hwP⟩
  · exfalso
    obtain ⟨j, hj⟩ := mem_dLines_star_iff.mp hwD
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (hj ▸ Submodule.mem_span_singleton_self w : w ∈ ℂ ∙ (e0 - zeta5 ^ j • e1))
    rw [← hr, inner_smul_right] at hw4
    rcases mul_eq_zero.mp hw4 with h0 | h0
    · rw [h0, zero_smul] at hr; rw [← hr, inner_zero_left] at hw2; norm_num at hw2
    · exact inner_starRoot_ne_zero h 4 j h0
  · -- `w ⟂ e₀, e₁`: then `y`'s coordinates are those of a multiple of `x`.
    exfalso
    have e0y : inner ℂ e0 y = -inner ℂ x w * inner ℂ e0 x := by
      rw [hyw, inner_sub_right, inner_smul_right, h0]; ring
    have e1y : inner ℂ e1 y = -inner ℂ x w * inner ℂ e1 x := by
      rw [hyw, inner_sub_right, inner_smul_right, h1]; ring
    have : ‖inner ℂ e0 y‖ = ‖inner ℂ e1 y‖ := by
      rw [e0y, e1y, norm_mul, norm_mul, hxt, inner_e1_zA h hu, Complex.norm_conj]
    exact not_P_of_norm_eq (by rw [this]) hP.1 hP.2
  · -- `w` is a `Z`-root of `H₃(u'')`; `u'' = κ u`.
    set κ := inner ℂ u u''
    have hspan : ∀ v, inner ℂ v e0 = 0 → inner ℂ v e1 = 0 → inner ℂ v u = 0 →
        inner ℂ v u'' = 0 := by
      intro v hv0 hv1 hvu
      have hvx : ∀ t', inner ℂ v (zA e0 e1 u t') = 0 ∧ inner ℂ v (zB e0 e1 u t') = 0 := fun t' => by
        constructor <;> simp only [zA, zB, vS, inner_add_right, inner_smul_right, hv0, hv1, hvu,
          mul_zero, add_zero]
      have hvy : inner ℂ v y = 0 := by
        have := congrArg (inner ℂ v) hy
        rw [inner_smul_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          hv0, hv1] at this
        rcases hz0 with rfl | rfl
        · rw [(hvx 0).1] at this; simpa [hc] using this
        · rw [(hvx 0).2] at this; simpa [hc] using this
      have hvw : inner ℂ v w = 0 := by
        rw [hwdef, inner_sub_right, inner_smul_right, hvy, hxt, (hvx t).1]; ring
      obtain ⟨r, hr⟩ : ∃ r : ℂ, r • w = zA e0 e1 u'' s ∨ r • w = zB e0 e1 u'' s := by
        rcases hws with e | e
        · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
            (e ▸ Submodule.mem_span_singleton_self (zA e0 e1 u'' s) : zA e0 e1 u'' s ∈ ℂ ∙ w)
          exact ⟨r, Or.inl hr⟩
        · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
            (e ▸ Submodule.mem_span_singleton_self (zB e0 e1 u'' s) : zB e0 e1 u'' s ∈ ℂ ∙ w)
          exact ⟨r, Or.inr hr⟩
      have hvS : inner ℂ v (vS e0 e1 s) = 0 := by
        simp [vS, inner_add_right, inner_smul_right, hv0, hv1]
      rcases hr with hr | hr
      · have := congrArg (inner ℂ v) hr
        rw [inner_smul_right, hvw, mul_zero, zA, inner_add_right, inner_smul_right,
          inner_smul_right, hvS, mul_zero, zero_add] at this
        have hg : (heightA : ℂ) ≠ 0 := by
          have : 0 < heightA := Real.sqrt_pos.mpr (by linarith [sqrt_five_lt_five])
          exact_mod_cast this.ne'
        exact (mul_eq_zero.mp this.symm).resolve_left hg
      · have := congrArg (inner ℂ v) hr
        rw [inner_smul_right, hvw, mul_zero, zB, inner_add_right, inner_smul_right,
          inner_smul_right, hvS, mul_zero, zero_add] at this
        have hg : (heightB : ℂ) ≠ 0 := by
          have : 0 < heightB := Real.sqrt_pos.mpr (by positivity)
          exact_mod_cast this.ne'
        exact (mul_eq_zero.mp this.symm).resolve_left hg
    set d := u'' - κ • u
    have hd : d = 0 := by
      have hd0 : inner ℂ d e0 = 0 := by simp [d, inner_sub_left, inner_smul_left, hu''.ue0, hu.ue0]
      have hd1 : inner ℂ d e1 = 0 := by simp [d, inner_sub_left, inner_smul_left, hu''.ue1, hu.ue1]
      have hdu : inner ℂ d u = 0 := by
        simp only [d, inner_sub_left, inner_smul_left, hu.uu, κ]
        rw [← inner_conj_symm u'' u]; ring
      have hdd : inner ℂ d d = 0 := by
        calc inner ℂ d d = inner ℂ d (u'' - κ • u) := rfl
          _ = 0 := by rw [inner_sub_right, inner_smul_right, hspan d hd0 hd1 hdu, hdu]; ring
      exact inner_self_eq_zero.mp hdd
    have hu''eq : u'' = κ • u := sub_eq_zero.mp hd
    have hκκ : starRingEnd ℂ κ * κ = 1 := by
      have := hu''.uu
      rw [hu''eq, inner_smul_left, inner_smul_right, hu.uu, mul_one] at this; exact this
    rcases kappa_cases h hu hu'' hL (hUA 0) hA'' hB'' with hk | hk | hk | hk | hk
    · -- `κ = 1`: then `y` has coordinates of equal absolute value.
      exfalso
      rw [show inner ℂ u u'' = κ from rfl] at hk
      rw [hu''eq, hk, one_smul] at hws
      obtain ⟨z, hzZ, hwz⟩ : ∃ z, (∃ s, z = zA e0 e1 u s ∨ z = zB e0 e1 u s) ∧ ℂ ∙ w = ℂ ∙ z := by
        rcases hws with e | e
        · exact ⟨_, ⟨s, Or.inl rfl⟩, e⟩
        · exact ⟨_, ⟨s, Or.inr rfl⟩, e⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
        (hwz ▸ Submodule.mem_span_singleton_self w : w ∈ ℂ ∙ z)
      have hyz : y = r • (z - inner ℂ x z • x) := by
        rw [hyw, ← hr, inner_smul_right]; module
      have := norm_coords_eq h hu hxZ hzZ r (inner_zRoots_im h hu hxZ hzZ)
      rw [← hyz] at this
      exact not_P_of_norm_eq (by rw [this]) hP.1 hP.2
    · exfalso
      rw [show inner ℂ u u'' = κ from rfl] at hk
      rw [hk, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_one] at hκκ
      have := Complex.ofReal_injective hκκ
      obtain ⟨l, u5⟩ := sqrt_five_bounds
      nlinarith
    · exfalso
      rw [show inner ℂ u u'' = κ from rfl] at hk
      rw [hk, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_one] at hκκ
      have := Complex.ofReal_injective hκκ
      obtain ⟨l, u5⟩ := sqrt_five_bounds
      nlinarith
    · refine ⟨κ, Or.inl hk, hu''eq ▸ hu'', hu''eq ▸ hA'', hu''eq ▸ hB'', x, hxdef, s, ?_⟩
      rw [← hu''eq]; exact hws
    · refine ⟨κ, Or.inr hk, hu''eq ▸ hu'', hu''eq ▸ hA'', hu''eq ▸ hB'', x, hxdef, s, ?_⟩
      rw [← hu''eq]; exact hws
  · exfalso; exact not_P_of_norm_eq (by rw [hnw]) hwP.1 hwP.2

omit [FiniteDimensional ℂ V] in
/-- Unit vectors with `|(u, u')| = 1` are proportional. -/
theorem IsStarDir.eq_smul {u u' : V} (hu : IsStarDir e0 e1 u) (hu' : IsStarDir e0 e1 u')
    (hκ : starRingEnd ℂ (inner ℂ u u') * inner ℂ u u' = 1) : u' = inner ℂ u u' • u := by
  set κ := inner ℂ u u'
  have hu'u : inner ℂ u' u = starRingEnd ℂ κ := by rw [← inner_conj_symm]
  have : inner ℂ (u' - κ • u) (u' - κ • u) = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hu.uu, hu'.uu,
      hu'u]
    linear_combination (-1 : ℂ) * hκ
  exact sub_eq_zero.mp (inner_self_eq_zero.mp this)

omit [FiniteDimensional ℂ V] in
/-- A `Z`-line orthogonal to `a₀ = e₀ - e₁` is the line of `z_A(0)` or `z_B(0)`. -/
theorem zIndex_zero (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) {s : ℕ} :
    (inner ℂ (e0 - zeta5 ^ 0 • e1) (zA e0 e1 u s) = 0 → zA e0 e1 u s = zA e0 e1 u 0) ∧
    (inner ℂ (e0 - zeta5 ^ 0 • e1) (zB e0 e1 u s) = 0 → zB e0 e1 u s = zB e0 e1 u 0) := by
  have key : zeta5 ^ s - zeta5 ^ (4 * 0) * zeta5 ^ (4 * s) = 0 → s % 5 = 0 % 5 := by
    intro h0
    have h3 : zeta5 ^ s * (zeta5 ^ (3 * s) - 1) = 0 := by
      rw [mul_sub, ← pow_add, show s + 3 * s = 4 * s by ring, mul_one]
      linear_combination -h0
    have hz : zeta5 ^ s ≠ 0 := pow_ne_zero _ (by
      intro hz; have := zeta5_pow_five; rw [hz] at this; norm_num at this)
    have := (isPrimitiveRoot_zeta5.pow_eq_one_iff_dvd _).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hz))
    omega
  have hdir := inner_starRoot_dir hu
  constructor
  · intro h0
    simp only [zA, inner_add_right, inner_smul_right, inner_starRoot_vS h, hdir, mul_zero,
      add_zero] at h0
    have hr : (rootA : ℂ) ≠ 0 := by
      have : 0 < rootA := Real.sqrt_pos.mpr (by positivity)
      exact_mod_cast this.ne'
    exact zA_congr (key ((mul_eq_zero.mp h0).resolve_left hr))
  · intro h0
    simp only [zB, inner_add_right, inner_smul_right, inner_starRoot_vS h, hdir, mul_zero,
      add_zero] at h0
    have hr : -(rootB : ℂ) ≠ 0 := by
      have : 0 < rootB := Real.sqrt_pos.mpr (by linarith [sqrt_five_lt_five])
      exact neg_ne_zero.mpr (by exact_mod_cast this.ne')
    exact zB_congr (key ((mul_eq_zero.mp h0).resolve_left hr))

omit [FiniteDimensional ℂ V] in
/-- The reflection in `a_{3k}` moves a root with `|(a_k, y)|² = 2` to one with `|(a₀, y)|² = 2`,
exchanging the absolute values of the coordinates. -/
theorem transport_two (h : IsStarFrame e0 e1) {y : V} (k : ℕ) :
    let a := e0 - zeta5 ^ (3 * k) • e1
    let y' := y - inner ℂ a y • a
    ‖inner ℂ e0 y'‖ = ‖inner ℂ e1 y‖ ∧ ‖inner ℂ e1 y'‖ = ‖inner ℂ e0 y‖ ∧
      ‖inner ℂ (e0 - zeta5 ^ 0 • e1) y'‖ = ‖inner ℂ (e0 - zeta5 ^ k • e1) y‖ := by
  intro a y'
  have hn : ∀ n, ‖zeta5 ^ n‖ = 1 := fun n => by
    rw [norm_pow, show ‖zeta5‖ = 1 from norm_fifthRoot 1, one_pow]
  have hay : inner ℂ a y = inner ℂ e0 y - zeta5 ^ (4 * (3 * k)) * inner ℂ e1 y := by
    simp only [a, inner_sub_left, inner_smul_left, conj_zeta5_pow]
  have e0y : inner ℂ e0 y' = zeta5 ^ (4 * (3 * k)) * inner ℂ e1 y := by
    simp only [y', inner_sub_right, inner_smul_right, hay, a, h.e00, h.e01]; ring
  have p15 : zeta5 ^ (3 * k) * zeta5 ^ (4 * (3 * k)) = 1 := by
    rw [← pow_add, zeta5_pow_eq_of_mod (b := 0) (by omega), pow_zero]
  have e1y : inner ℂ e1 y' = zeta5 ^ (3 * k) * inner ℂ e0 y := by
    simp only [y', inner_sub_right, inner_smul_right, hay, a, h.e11, h.e10]
    linear_combination (-inner ℂ e1 y) * p15
  refine ⟨by rw [e0y, norm_mul, hn, one_mul], by rw [e1y, norm_mul, hn, one_mul], ?_⟩
  have : inner ℂ (e0 - zeta5 ^ 0 • e1) y' =
      -zeta5 ^ (3 * k) * inner ℂ (e0 - zeta5 ^ k • e1) y := by
    simp only [inner_sub_left, inner_smul_left, conj_zeta5_pow, pow_zero, map_one, one_mul,
      e0y, e1y]
    have : zeta5 ^ (4 * (3 * k)) = zeta5 ^ (3 * k) * zeta5 ^ (4 * k) := by
      rw [← pow_add]; exact zeta5_pow_eq_of_mod (by omega)
    rw [this]; ring
  rw [this, norm_mul, norm_neg, hn, one_mul]


end PForce

/-- The golden ratio as a complex number. -/
noncomputable def tauC : ℂ := (((1 + √5) / 2 : ℝ) : ℂ)

theorem tauC_sq : tauC ^ 2 = tauC + 1 := by
  have h5 : (√5 : ℂ) ^ 2 = 5 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [tauC]; push_cast; linear_combination (1 / 4 : ℂ) * h5

theorem conj_tauC : starRingEnd ℂ tauC = tauC := by rw [tauC]; exact Complex.conj_ofReal _


section DirSet

variable {e0 e1 : V}

/-- `u` is the direction of an `H₃` through the star `D_2^{(5)}(e₀, e₁)` inside `N`. -/
def InU (N : Set (Submodule ℂ V)) (e0 e1 u : V) : Prop :=
  IsStarDir e0 e1 u ∧ (∀ s, ℂ ∙ zA e0 e1 u s ∈ N) ∧ ∀ s, ℂ ∙ zB e0 e1 u s ∈ N

/-- A root `y` orthogonal to `e₀, e₁` maps directions in `N` to directions in `N`. -/
theorem InU.reflect {N : Set (Submodule ℂ V)} (hN : IsStarClosed N) {u y : V} (hu : InU N e0 e1 u)
    (hy2 : inner ℂ y y = (2 : ℂ)) (hyN : ℂ ∙ y ∈ N) (h0 : inner ℂ y e0 = 0)
    (h1 : inner ℂ y e1 = 0) : InU N e0 e1 (u - inner ℂ y u • y) := by
  obtain ⟨hd, hA, hB⟩ := hu
  have hvS : ∀ s, inner ℂ y (vS e0 e1 s) = 0 := fun s => by
    simp [vS, inner_add_right, inner_smul_right, h0, h1]
  have hyu : inner ℂ u y = starRingEnd ℂ (inner ℂ y u) := by rw [inner_conj_symm]
  refine ⟨⟨?_, ?_, ?_⟩, fun s => ?_, fun s => ?_⟩
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hd.uu, hy2, hyu]
    ring
  · have h0' : inner ℂ e0 y = 0 := by rw [← inner_conj_symm, h0, map_zero]
    rw [inner_sub_right, inner_smul_right, hd.e0u, h0']; ring
  · have h1' : inner ℂ e1 y = 0 := by rw [← inner_conj_symm, h1, map_zero]
    rw [inner_sub_right, inner_smul_right, hd.e1u, h1']; ring
  · have := span_reflect_mem hN hy2 hyN (hA s)
    rwa [show zA e0 e1 u s - inner ℂ y (zA e0 e1 u s) • y = zA e0 e1 (u - inner ℂ y u • y) s by
      simp only [zA, inner_add_right, inner_smul_right, hvS]; module] at this
  · have := span_reflect_mem hN hy2 hyN (hB s)
    rwa [show zB e0 e1 u s - inner ℂ y (zB e0 e1 u s) • y = zB e0 e1 (u - inner ℂ y u • y) s by
      simp only [zB, inner_add_right, inner_smul_right, hvS]; module] at this

/-- [replaces LT, Theorem 8.15] Two directions at `144°` give a third one at `72°` from the first,
and the line `⟨u' - u⟩` orthogonal to the star. -/
theorem InU.gen_c2 (h : IsStarFrame e0 e1) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ N) {u u' : V} (hu : InU N e0 e1 u)
    (hu' : InU N e0 e1 u') (hκ : inner ℂ u u' = ((-(1 + √5) / 4 : ℝ) : ℂ)) :
    InU N e0 e1 (-tauC • u' - u) ∧ ℂ ∙ (u' - u) ∈ N := by
  have h5 : (√5 : ℂ) ^ 2 = 5 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [tauC]
  push_cast at hκ ⊢
  have hv00 := inner_vS_self h (e0 := e0) (e1 := e1) 0
  constructor
  · -- The reflection of `z_B(0, u')` in `z_B(0, u)`.
    have hd : inner ℂ (zB e0 e1 u 0) (zB e0 e1 u' 0) = (1 - √5) / 2 := by
      rw [inner_zB_zB h hu.1 hu'.1, hv00, hκ, rootB_sq, heightB_sq]; push_cast
      linear_combination (-1 / 20 : ℂ) * h5
    have hdir : IsStarDir e0 e1 (-((1 + √5) / 2 : ℂ) • u' - u) := by
      have hu'u : inner ℂ u' u = -(1 + √5) / 4 := by
        rw [← inner_conj_symm, hκ, map_div₀, map_neg, map_add, map_one, Complex.conj_ofReal,
          map_ofNat]
      refine ⟨?_, ?_, ?_⟩
      · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hu.1.uu,
          hu'.1.uu, hκ, hu'u, map_neg, map_div₀, map_add, map_one, Complex.conj_ofReal, map_ofNat]
        ring
      · simp [inner_sub_right, inner_smul_right, hu.1.e0u, hu'.1.e0u]
      · simp [inner_sub_right, inner_smul_right, hu.1.e1u, hu'.1.e1u]
    have hmem := span_reflect_mem hN (inner_zB_self h hu.1 0) (hu.2.2 0) (hu'.2.2 0)
    rw [hd] at hmem
    have heq : zB e0 e1 u' 0 - ((1 - √5) / 2 : ℂ) • zB e0 e1 u 0 =
        (-1 : ℂ) • zA e0 e1 (-((1 + √5) / 2 : ℂ) • u' - u) 0 := by
      simp only [zA, zB, rootB_eq, heightB_eq]
      push_cast
      linear_combination (norm := module) ((-(rootA : ℂ) / 4) * h5) • vS e0 e1 0 +
        (((heightA : ℂ) / 4) * h5) • u
    rw [heq, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))] at hmem
    obtain ⟨hA, hB⟩ := zLines_mem h hdir hN hσ (Or.inl ⟨0, hmem⟩)
    exact ⟨hdir, hA, hB⟩
  · -- The reflection of `z_A(0, u')` in `z_A(0, u)`.
    have hd : inner ℂ (zA e0 e1 u 0) (zA e0 e1 u' 0) = 1 := by
      rw [inner_zA_zA h hu.1 hu'.1, hv00, hκ, rootA_sq, heightA_sq]; push_cast
      linear_combination (1 / 20 : ℂ) * h5
    have hmem := span_reflect_mem hN (inner_zA_self h hu.1 0) (hu.2.1 0) (hu'.2.1 0)
    rw [hd, one_smul] at hmem
    have hg : (heightA : ℂ) ≠ 0 := by
      have : 0 < heightA := Real.sqrt_pos.mpr (by linarith [sqrt_five_lt_five])
      exact_mod_cast this.ne'
    rwa [show zA e0 e1 u' 0 - zA e0 e1 u 0 = (heightA : ℂ) • (u' - u) by simp only [zA]; module,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hg)] at hmem

/-- Two directions at `72°` give a third one at `144°` from the first. -/
theorem InU.gen_c1 (h : IsStarFrame e0 e1) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ N) {u u' : V} (hu : InU N e0 e1 u)
    (hu' : InU N e0 e1 u') (hκ : inner ℂ u u' = (((√5 - 1) / 4 : ℝ) : ℂ)) :
    InU N e0 e1 ((((√5 - 1) / 2 : ℝ) : ℂ) • u' - u) := by
  have h5 : (√5 : ℂ) ^ 2 = 5 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast at hκ ⊢
  have hv00 := inner_vS_self h (e0 := e0) (e1 := e1) 0
  have hd : inner ℂ (zA e0 e1 u 0) (zA e0 e1 u' 0) = (1 + √5) / 2 := by
    rw [inner_zA_zA h hu.1 hu'.1, hv00, hκ, rootA_sq, heightA_sq]; push_cast
    linear_combination (-1 / 20 : ℂ) * h5
  have hdir : IsStarDir e0 e1 (((√5 - 1) / 2 : ℂ) • u' - u) := by
    have hu'u : inner ℂ u' u = (√5 - 1) / 4 := by
      rw [← inner_conj_symm, hκ, map_div₀, map_sub, map_one, Complex.conj_ofReal, map_ofNat]
    refine ⟨?_, ?_, ?_⟩
    · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hu.1.uu,
        hu'.1.uu, hκ, hu'u, map_div₀, map_sub, map_one, Complex.conj_ofReal, map_ofNat]
      ring
    · simp [inner_sub_right, inner_smul_right, hu.1.e0u, hu'.1.e0u]
    · simp [inner_sub_right, inner_smul_right, hu.1.e1u, hu'.1.e1u]
  have hmem := span_reflect_mem hN (inner_zA_self h hu.1 0) (hu.2.1 0) (hu'.2.1 0)
  rw [hd] at hmem
  have heq : zA e0 e1 u' 0 - ((1 + √5) / 2 : ℂ) • zA e0 e1 u 0 =
      zB e0 e1 (((√5 - 1) / 2 : ℂ) • u' - u) 0 := by
    simp only [zA, zB, rootB_eq, heightB_eq]
    push_cast
    linear_combination (norm := module) ((-(heightA : ℂ) / 4) * h5) • u'
  rw [heq] at hmem
  obtain ⟨hA, hB⟩ := zLines_mem h hdir hN hσ (Or.inr ⟨0, hmem⟩)
  exact ⟨hdir, hA, hB⟩

end DirSet

section PRootMem

variable {e0 e1 : V}

/-- [replaces LT, proof of Theorem 8.10] Every root `y` of `P`-type determines `u₁` and
`ε ∈ {κ₀, κ̄₀}` with `H₃(u₁), H₃(ε u₁) ⊆ L`, such that `⟨y⟩` lies in every star-closed set
containing the star and these two `H₃`s. -/
theorem P_root_mem (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L) (hnoD : ¬ HasDLines 5 L 3) {y : V}
    (hy2 : inner ℂ y y = (2 : ℂ)) (hyL : ℂ ∙ y ∈ L)
    (hP : ‖inner ℂ e0 y‖ ^ 2 * ‖inner ℂ e1 y‖ ^ 2 = 1 / 5 ∧
      (‖inner ℂ e0 y‖ ^ 2 + ‖inner ℂ e1 y‖ ^ 2 = (15 + √5) / 10 ∨
        ‖inner ℂ e0 y‖ ^ 2 + ‖inner ℂ e1 y‖ ^ 2 = (15 - √5) / 10)) :
    ∃ u₁ ε, InU L e0 e1 u₁ ∧ (ε = kappa0 ∨ ε = starRingEnd ℂ kappa0) ∧ InU L e0 e1 (ε • u₁) ∧
      ∀ N : Set (Submodule ℂ V), IsStarClosed N → (∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ N) →
        InU N e0 e1 u₁ → InU N e0 e1 (ε • u₁) → ℂ ∙ y ∈ N := by
  have hn : ∀ n, ‖zeta5 ^ n‖ = 1 := fun n => by
    rw [norm_pow, show ‖zeta5‖ = 1 from norm_fifthRoot 1, one_pow]
  -- `y` is not a star line.
  have hyD : ℂ ∙ y ∉ dLines ![e0, e1] 5 := by
    intro hD
    obtain ⟨j, hj⟩ := mem_dLines_star_iff.mp hD
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (hj ▸ Submodule.mem_span_singleton_self y : y ∈ ℂ ∙ (e0 - zeta5 ^ j • e1))
    have e0y : inner ℂ e0 y = r := by
      rw [← hr, inner_smul_right, inner_sub_right, inner_smul_right, h.e00, h.e01]; ring
    have e1y : inner ℂ e1 y = -(r * zeta5 ^ j) := by
      rw [← hr, inner_smul_right, inner_sub_right, inner_smul_right, h.e11, h.e10]; ring
    exact not_P_of_norm_eq (by rw [e0y, e1y, norm_neg, norm_mul, hn, mul_one]) hP.1 hP.2
  obtain ⟨k, hk⟩ := exists_two_of_P h hL hσ hy2 hyL hyD hP
  -- Transport to `|(a₀, y')|² = 2`.
  set a := e0 - zeta5 ^ (3 * k) • e1 with ha
  set y' := y - inner ℂ a y • a with hy'
  obtain ⟨n0, n1, n2⟩ := transport_two h (y := y) k
  have haa : inner ℂ a a = (2 : ℂ) := inner_starRoot_self h _
  have hy'L : ℂ ∙ y' ∈ L := span_reflect_mem hL.2.1 haa (hσ _) hyL
  have hya : inner ℂ y a = starRingEnd ℂ (inner ℂ a y) := by rw [inner_conj_symm]
  have hy'2 : inner ℂ y' y' = (2 : ℂ) := by
    simp only [y', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, haa, hy2,
      hya]; ring
  have hyy' : y = y' - inner ℂ a y' • a := by
    simp only [y', inner_sub_right, inner_smul_right, haa]; module
  have hP' : ‖inner ℂ e0 y'‖ ^ 2 * ‖inner ℂ e1 y'‖ ^ 2 = 1 / 5 ∧
      (‖inner ℂ e0 y'‖ ^ 2 + ‖inner ℂ e1 y'‖ ^ 2 = (15 + √5) / 10 ∨
        ‖inner ℂ e0 y'‖ ^ 2 + ‖inner ℂ e1 y'‖ ^ 2 = (15 - √5) / 10) := by
    rw [n0, n1, mul_comm, add_comm]; exact hP
  have hk' : ‖inner ℂ (e0 - zeta5 ^ 0 • e1) y'‖ ^ 2 = 2 := by rw [n2]; exact hk
  obtain ⟨u₁, hu₁, hA₁, hB₁, s, hzs⟩ := zLine_of_P h hL hσ hnoD hy'2 hy'L hP' hk'
  -- `z' = a₀ - (y', a₀) y'` is a multiple of `z₀ ∈ {z_A(0), z_B(0)}`.
  set a0 := e0 - zeta5 ^ 0 • e1
  set c := inner ℂ y' a0
  set z' := a0 - c • y'
  have hca : inner ℂ a0 y' = starRingEnd ℂ c := by rw [← inner_conj_symm]
  have hcc : starRingEnd ℂ c * c = 2 := by
    rw [Complex.conj_mul']
    have : ‖inner ℂ y' a0‖ ^ 2 = 2 := by rw [norm_inner_symm]; exact hk'
    exact_mod_cast this
  have hc : c ≠ 0 := by rintro hc; rw [hc, mul_zero] at hcc; norm_num at hcc
  have ha00 : inner ℂ a0 a0 = (2 : ℂ) := inner_starRoot_self h 0
  have haz : inner ℂ a0 z' = 0 := by
    simp only [z', inner_sub_right, inner_smul_right, ha00, hca]
    linear_combination (-1 : ℂ) * hcc
  obtain ⟨z0, hz0, ν, hzν⟩ : ∃ z0, (z0 = zA e0 e1 u₁ 0 ∨ z0 = zB e0 e1 u₁ 0) ∧ ∃ ν : ℂ,
      z' = ν • z0 := by
    have hz2 : z' ≠ 0 := by
      intro h0
      have ha0 : a0 = c • y' := sub_eq_zero.mp h0
      have : c = c * 2 := by
        conv_lhs => rw [show c = inner ℂ y' a0 from rfl, ha0, inner_smul_right, hy'2]
      exact hc (by linear_combination -this)
    rcases hzs with e | e
    · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (e ▸ Submodule.mem_span_singleton_self z' : z' ∈ ℂ ∙ zA e0 e1 u₁ s)
      refine ⟨_, Or.inl rfl, t, ?_⟩
      have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at ht; exact hz2 ht.symm
      rw [← ht, inner_smul_right] at haz
      rw [← ht, (zIndex_zero h hu₁).1 ((mul_eq_zero.mp haz).resolve_left ht0)]
    · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (e ▸ Submodule.mem_span_singleton_self z' : z' ∈ ℂ ∙ zB e0 e1 u₁ s)
      refine ⟨_, Or.inr rfl, t, ?_⟩
      have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at ht; exact hz2 ht.symm
      rw [← ht, inner_smul_right] at haz
      rw [← ht, (zIndex_zero h hu₁).2 ((mul_eq_zero.mp haz).resolve_left ht0)]
  have hcy : c • y' = a0 - ν • z0 := by rw [← hzν]; simp only [z']; abel
  obtain ⟨ε, hε, hdε, hAε, hBε, x, hx, s', hws⟩ :=
    P_forces h hL hσ hnoD hu₁ hA₁ hB₁ hy'2 hy'L hP' hc hz0 hcy
  refine ⟨u₁, ε, ⟨hu₁, hA₁, hB₁⟩, hε, ⟨hdε, hAε, hBε⟩, fun N hN hσN hN₁ hNε => ?_⟩
  have hxN : ℂ ∙ x ∈ N := by rcases hx with rfl | rfl <;> exact hN₁.2.1 _
  have hx2 : inner ℂ x x = (2 : ℂ) := by rcases hx with rfl | rfl <;> exact inner_zA_self h hu₁ _
  have hwN : ℂ ∙ (y' - inner ℂ x y' • x) ∈ N := by
    rcases hws with e | e
    · rw [e]; exact hNε.2.1 _
    · rw [e]; exact hNε.2.2 _
  have hy'N : ℂ ∙ y' ∈ N := by
    have := span_reflect_mem hN hx2 hxN hwN
    rwa [show (y' - inner ℂ x y' • x) - inner ℂ x (y' - inner ℂ x y' • x) • x = y' by
      simp only [inner_sub_right, inner_smul_right, hx2]; module] at this
  have := span_reflect_mem hN haa (hσN _) hy'N
  rwa [← hyy'] at this

end PRootMem

section Models

variable {e0 e1 : V}

/-- The line system `H₃` through the star `D_2^{(5)}(e₀, e₁)` in the direction `u`. -/
noncomputable def h3Lines (e0 e1 u : V) : Set (Submodule ℂ V) :=
  dLines ![e0, e1] 5 ∪ Set.range (fun s => ℂ ∙ zA e0 e1 u s) ∪ Set.range (fun s => ℂ ∙ zB e0 e1 u s)

/-- `J₃^{(5)}`: the star-closure of `H₃(u) ∪ H₃(κ₀ u)`. -/
noncomputable def j3Lines (e0 e1 u : V) : Set (Submodule ℂ V) :=
  starClosure Set.univ (h3Lines e0 e1 u ∪ h3Lines e0 e1 (kappa0 • u))

/-- `H₄`: the star-closure of `H₃(u) ∪ H₃(u')` for directions at `144°`. -/
noncomputable def h4Lines (e0 e1 u u' : V) : Set (Submodule ℂ V) :=
  starClosure Set.univ (h3Lines e0 e1 u ∪ h3Lines e0 e1 u')

omit [FiniteDimensional ℂ V] in
theorem h3Lines_subset {N : Set (Submodule ℂ V)} (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ N)
    {u : V} (hu : InU N e0 e1 u) : h3Lines e0 e1 u ⊆ N := by
  rintro ℓ ((hℓ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
  · exact dLines_star_subset hσ hℓ
  · exact hu.2.1 s
  · exact hu.2.2 s

omit [FiniteDimensional ℂ V] in
theorem InU.mono {N N' : Set (Submodule ℂ V)} {u : V} (hu : InU N e0 e1 u) (hNN' : N ⊆ N') :
    InU N' e0 e1 u := ⟨hu.1, fun s => hNN' (hu.2.1 s), fun s => hNN' (hu.2.2 s)⟩

omit [FiniteDimensional ℂ V] in
theorem InU.of_h3Lines {N : Set (Submodule ℂ V)} {u : V} (hu : IsStarDir e0 e1 u)
    (hN : h3Lines e0 e1 u ⊆ N) : InU N e0 e1 u :=
  ⟨hu, fun s => hN (Or.inl (Or.inr ⟨s, rfl⟩)), fun s => hN (Or.inr ⟨s, rfl⟩)⟩

/-- Lines inside a subspace `W` form a star-closed set. -/
theorem isStarClosed_le (W : Submodule ℂ V) : IsStarClosed {ℓ : Submodule ℂ V | ℓ ≤ W} := by
  intro ℓ hℓ m hm
  show m.map (linMap (lineReflection ℓ)) ≤ W
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  simp only [Submodule.mem_comap, linMap_apply, lineReflection_apply]
  exact sub_mem (hm hx) (Submodule.smul_mem _ _ (hℓ (Submodule.starProjection_apply_mem ℓ x)))

omit [FiniteDimensional ℂ V] in
/-- Classification of the lines not orthogonal to `f` gives the whole indecomposable system. -/
theorem eq_of_classification {ι : Type*} (f : ι → V) {L M : Set (Submodule ℂ V)}
    (hind : ¬ IsDecomposable L) (hML : M ⊆ L) (hMspan : ∀ ℓ ∈ M, ℓ ≤ span ℂ (Set.range f))
    (hclass : ∀ ℓ ∈ L, (¬ ∀ i, ℓ ⟂ ℂ ∙ f i) → ℓ ∈ M) (hne : ∃ ℓ ∈ M, ¬ ∀ i, ℓ ⟂ ℂ ∙ f i) :
    L = M := by
  obtain ⟨ℓ₀, hℓ₀, hn₀⟩ := hne
  have hall := not_forall_isOrtho hind (fun ℓ hℓ hn => hMspan ℓ (hclass ℓ hℓ hn))
    ⟨ℓ₀, hML hℓ₀, hn₀⟩
  exact le_antisymm (fun ℓ hℓ => hclass ℓ hℓ (hall ℓ hℓ)) hML

omit [FiniteDimensional ℂ V] in
theorem not_isOrtho_star (h : IsStarFrame e0 e1) {ι : Type*} {f : ι → V} {i : ι} (hi : f i = e0) :
    ¬ ∀ j, ℂ ∙ (e0 - zeta5 ^ 0 • e1) ⟂ ℂ ∙ f j := by
  intro h0
  have := h0 i
  rw [Submodule.isOrtho_span, hi] at this
  have := this rfl rfl
  rw [inner_sub_left, inner_smul_left, h.e00, h.e10] at this; simp at this

omit [FiniteDimensional ℂ V] in
theorem span_le_of_mem {ι : Type*} {f : ι → V} {v : V} (hv : v ∈ span ℂ (Set.range f)) :
    ℂ ∙ v ≤ span ℂ (Set.range f) := (Submodule.span_singleton_le_iff_mem _ _).mpr hv

omit [FiniteDimensional ℂ V] in
/-- The lines of `H₃(u)` lie in the span of `e₀, e₁, u`. -/
theorem h3Lines_le_span {ι : Type*} {f : ι → V} {u : V} (m0 : e0 ∈ span ℂ (Set.range f))
    (m1 : e1 ∈ span ℂ (Set.range f)) (mu : u ∈ span ℂ (Set.range f)) :
    ∀ ℓ ∈ h3Lines e0 e1 u, ℓ ≤ span ℂ (Set.range f) := by
  rintro ℓ ((hℓ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
  · obtain ⟨k, rfl⟩ := mem_dLines_star_iff.mp hℓ
    exact span_le_of_mem (sub_mem m0 (smul_mem _ _ m1))
  · exact span_le_of_mem (add_mem (smul_mem _ _ (add_mem (smul_mem _ _ m0) (smul_mem _ _ m1)))
      (smul_mem _ _ mu))
  · exact span_le_of_mem (add_mem (smul_mem _ _ (add_mem (smul_mem _ _ m0) (smul_mem _ _ m1)))
      (smul_mem _ _ mu))

theorem starClosure_le_span {ι : Type*} {f : ι → V} {X : Set (Submodule ℂ V)}
    (hX : ∀ ℓ ∈ X, ℓ ≤ span ℂ (Set.range f)) :
    ∀ ℓ ∈ starClosure Set.univ X, ℓ ≤ span ℂ (Set.range f) := fun _ hℓ =>
  starClosure_subset_of (Set.subset_univ _) (isStarClosed_le _) hX hℓ

end Models

section CaseB

variable {e0 e1 : V}

omit [FiniteDimensional ℂ V] in
theorem isOrtho_span_of_inner {y v : V} (h : inner ℂ y v = 0) : ℂ ∙ y ⟂ ℂ ∙ v := by
  rw [Submodule.isOrtho_span]
  rintro a ha b hb
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact h

theorem kappa0_ne_one : kappa0 ≠ 1 ∧ starRingEnd ℂ kappa0 ≠ 1 := by
  constructor <;> intro h1 <;> have := congrArg Complex.re h1 <;> simp [kappa0] at this <;>
    norm_num at this

/-- A root orthogonal to `e₀, e₁` with `(y, u) ≠ 0` changes the direction `u`. -/
theorem reflect_dir_ne {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L) {u y : V}
    (hu : InU L e0 e1 u) (hy2 : inner ℂ y y = (2 : ℂ)) (hyL : ℂ ∙ y ∈ L)
    (h0 : inner ℂ e0 y = 0) (h1 : inner ℂ e1 y = 0) :
    InU L e0 e1 (u - inner ℂ y u • y) ∧ (u - inner ℂ y u • y = u → inner ℂ y u = 0) := by
  have hy0 : inner ℂ y e0 = 0 := by rw [← inner_conj_symm, h0, map_zero]
  have hy1 : inner ℂ y e1 = 0 := by rw [← inner_conj_symm, h1, map_zero]
  refine ⟨InU.reflect hL.2.1 hu hy2 hyL hy0 hy1, fun he => ?_⟩
  have h' : inner ℂ y u • y = 0 := by
    have := congrArg (fun v => u - v) he; simpa using this
  rcases smul_eq_zero.mp h' with h'' | h''
  · exact h''
  · rw [h'', inner_zero_left] at hy2; norm_num at hy2

/-- [LT, proofs of Lemma 8.8 and Theorem 8.10] Case `H₃`: if `u` is the only direction of an
`H₃ ⊆ L` through the star, then `L = H₃(u)`. -/
theorem eq_h3Lines (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hind : ¬ IsDecomposable L) (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L)
    (hnoD : ¬ HasDLines 5 L 3) {u : V} (hu : InU L e0 e1 u)
    (hall : ∀ u', InU L e0 e1 u' → u' = u) : L = h3Lines e0 e1 u := by
  refine eq_of_classification ![e0, e1, u] hind (h3Lines_subset hσ hu)
    (h3Lines_le_span (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩) (subset_span ⟨2, rfl⟩)) ?_
    ⟨_, Or.inl (Or.inl (mem_dLines_star_iff.mpr ⟨0, rfl⟩)), not_isOrtho_star h (i := 0) rfl⟩
  intro ℓ hℓ hn
  obtain ⟨y, hy2, rfl⟩ := exists_root_of_mem hL.1 hℓ
  rcases classify_root h hL hσ hnoD hy2 hℓ with hD | ⟨h0, h1⟩ | ⟨u'', hd, hA, hB, s, e⟩ |
    ⟨-, -, hP⟩
  · exact Or.inl (Or.inl hD)
  · exfalso; apply hn
    obtain ⟨hr, hz⟩ := reflect_dir_ne hL hu hy2 hℓ h0 h1
    have hyu := hz (hall _ hr)
    have hy0 : inner ℂ y e0 = 0 := by rw [← inner_conj_symm, h0, map_zero]
    have hy1 : inner ℂ y e1 = 0 := by rw [← inner_conj_symm, h1, map_zero]
    intro i; fin_cases i
    · exact isOrtho_span_of_inner hy0
    · exact isOrtho_span_of_inner hy1
    · exact isOrtho_span_of_inner hyu
  · obtain rfl := hall u'' ⟨hd, hA, hB⟩
    rcases e with e | e
    · exact e ▸ Or.inl (Or.inr ⟨s, rfl⟩)
    · exact e ▸ Or.inr ⟨s, rfl⟩
  · exfalso
    obtain ⟨u₁, ε, hu₁, hε, huε, -⟩ := P_root_mem h hL hσ hnoD hy2 hℓ hP
    obtain rfl := hall u₁ hu₁
    have he := hall _ huε
    have : ε = 1 := by
      have := congrArg (inner ℂ u₁) he
      rw [inner_smul_right, hu₁.1.uu, mul_one] at this; exact this
    rcases hε with rfl | rfl
    · exact kappa0_ne_one.1 this
    · exact kappa0_ne_one.2 this

theorem kappa0_conj_mul : starRingEnd ℂ kappa0 * kappa0 = 1 := by
  have h15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [kappa0, Complex.mul_re, Complex.mul_im] <;> nlinarith [h15]

/-- In the `J₃` case the directions of the `H₃`s through the star are `u` and `κ₀ u`. -/
theorem dirs_J3 (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L) {u : V}
    (hu : InU L e0 e1 u) (hk : InU L e0 e1 (kappa0 • u))
    (hnoH4 : ∀ u' u'', InU L e0 e1 u' → InU L e0 e1 u'' →
      inner ℂ u' u'' ≠ (((√5 - 1) / 4 : ℝ) : ℂ) ∧ inner ℂ u' u'' ≠ ((-(1 + √5) / 4 : ℝ) : ℂ))
    {u'' : V} (hu'' : InU L e0 e1 u'') : u'' = u ∨ u'' = kappa0 • u := by
  have hκ0 := kappa0_conj_mul
  have hκ0' : starRingEnd ℂ (starRingEnd ℂ kappa0) * starRingEnd ℂ kappa0 = 1 := by
    rw [Complex.conj_conj, mul_comm, hκ0]
  rcases kappa_cases h hu.1 hu''.1 hL (hu.2.1 0) hu''.2.1 hu''.2.2 with e | e | e | e | e
  · left; rw [hu.1.eq_smul hu''.1 (by rw [e, map_one, one_mul]), e, one_smul]
  · exact absurd e (hnoH4 u u'' hu hu'').1
  · exact absurd e (hnoH4 u u'' hu hu'').2
  · right; rw [hu.1.eq_smul hu''.1 (by rw [e]; exact hκ0), e]
  · exfalso
    have hu''e : u'' = starRingEnd ℂ kappa0 • u := by
      rw [hu.1.eq_smul hu''.1 (by rw [e]; exact hκ0'), e]
    rw [hu''e] at hu''
    have hval : inner ℂ (kappa0 • u) (starRingEnd ℂ kappa0 • u) = starRingEnd ℂ kappa0 ^ 2 := by
      rw [inner_smul_left, inner_smul_right, hu.1.uu]; ring
    have h15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    obtain ⟨l, u5⟩ := sqrt_five_bounds
    rcases kappa_cases h hk.1 hu''.1 hL (hk.2.1 0) hu''.2.1 hu''.2.2 with e' | e' | e' | e' | e' <;>
      rw [hval] at e' <;> have := congrArg Complex.re e' <;>
      simp [kappa0, sq, Complex.mul_re] at this <;> nlinarith

/-- [LT, proof of Theorem 8.10; replaces LT, Corollary 8.14] Case `J₃`: `L = J₃^{(5)}(u)`. -/
theorem eq_j3Lines (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hind : ¬ IsDecomposable L) (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L)
    (hnoD : ¬ HasDLines 5 L 3) {u : V} (hu : InU L e0 e1 u) (hk : InU L e0 e1 (kappa0 • u))
    (hnoH4 : ∀ u' u'', InU L e0 e1 u' → InU L e0 e1 u'' →
      inner ℂ u' u'' ≠ (((√5 - 1) / 4 : ℝ) : ℂ) ∧ inner ℂ u' u'' ≠ ((-(1 + √5) / 4 : ℝ) : ℂ)) :
    L = j3Lines e0 e1 u := by
  set M := j3Lines e0 e1 u
  have hMs : IsStarClosed M := isStarClosed_starClosure
  have hXM : h3Lines e0 e1 u ∪ h3Lines e0 e1 (kappa0 • u) ⊆ M := subset_starClosure
  have hMu : InU M e0 e1 u := InU.of_h3Lines hu.1 (fun ℓ hℓ => hXM (Or.inl hℓ))
  have hMk : InU M e0 e1 (kappa0 • u) := InU.of_h3Lines hk.1 (fun ℓ hℓ => hXM (Or.inr hℓ))
  have hσM : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ M := fun k =>
    hXM (Or.inl (Or.inl (Or.inl (mem_dLines_star_iff.mpr ⟨k, rfl⟩))))
  have hdirs := fun {u''} (hu'' : InU L e0 e1 u'') => dirs_J3 h hL hu hk hnoH4 hu''
  have hMdir : ∀ {u''}, InU L e0 e1 u'' → InU M e0 e1 u'' := fun hu'' => by
    rcases hdirs hu'' with rfl | rfl
    · exact hMu
    · exact hMk
  have mu : u ∈ span ℂ (Set.range ![e0, e1, u]) := subset_span ⟨2, rfl⟩
  refine eq_of_classification ![e0, e1, u] hind
    (starClosure_subset_of (Set.subset_univ _) hL.2.1
      (Set.union_subset (h3Lines_subset hσ hu) (h3Lines_subset hσ hk)))
    (starClosure_le_span (fun ℓ hℓ => by
      rcases hℓ with hℓ | hℓ
      · exact h3Lines_le_span (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩) mu ℓ hℓ
      · exact h3Lines_le_span (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩) (smul_mem _ _ mu) ℓ hℓ))
    ?_ ⟨_, hσM 0, not_isOrtho_star h (i := 0) rfl⟩
  intro ℓ hℓ hn
  obtain ⟨y, hy2, rfl⟩ := exists_root_of_mem hL.1 hℓ
  rcases classify_root h hL hσ hnoD hy2 hℓ with hD | ⟨h0, h1⟩ | ⟨u'', hd, hA, hB, s, e⟩ |
    ⟨-, -, hP⟩
  · exact hXM (Or.inl (Or.inl (Or.inl hD)))
  · exfalso
    obtain ⟨hr, hz⟩ := reflect_dir_ne hL hu hy2 hℓ h0 h1
    rcases hdirs hr with hr' | hr'
    · apply hn
      have hyu := hz hr'
      have hy0 : inner ℂ y e0 = 0 := by rw [← inner_conj_symm, h0, map_zero]
      have hy1 : inner ℂ y e1 = 0 := by rw [← inner_conj_symm, h1, map_zero]
      intro i; fin_cases i
      · exact isOrtho_span_of_inner hy0
      · exact isOrtho_span_of_inner hy1
      · exact isOrtho_span_of_inner hyu
    · have := congrArg (fun v => (inner ℂ u v).im) hr'
      simp only [inner_sub_right, inner_smul_right, hu.1.uu, mul_one] at this
      rw [← inner_conj_symm u y, Complex.mul_conj] at this
      simp [kappa0] at this
      have : 0 < √15 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  · rcases hdirs ⟨hd, hA, hB⟩ with rfl | rfl
    · rcases e with e | e
      · exact e ▸ hMu.2.1 s
      · exact e ▸ hMu.2.2 s
    · rcases e with e | e
      · exact e ▸ hMk.2.1 s
      · exact e ▸ hMk.2.2 s
  · obtain ⟨u₁, ε, hu₁, -, huε, hmem⟩ := P_root_mem h hL hσ hnoD hy2 hℓ hP
    exact hmem M hMs hσM (hMdir hu₁) (hMdir huε)

omit [FiniteDimensional ℂ V] in
/-- Inner products of real combinations of two unit vectors at `144°`. -/
theorem inner_pent {p0 p2 : V} (h0 : inner ℂ p0 p0 = (1 : ℂ)) (h2 : inner ℂ p2 p2 = (1 : ℂ))
    (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) (a b c d : ℝ) :
    inner ℂ ((a : ℂ) • p0 + (b : ℂ) • p2) ((c : ℂ) • p0 + (d : ℂ) • p2) =
      ((a * c + b * d + (a * d + b * c) * (-(1 + √5) / 4) : ℝ) : ℂ) := by
  have h20 : inner ℂ p2 p0 = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hκ, Complex.conj_ofReal]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h0, h2, hκ, h20,
    Complex.conj_ofReal]
  push_cast; ring

/-- [replaces LT, Theorem 8.15] Two directions `p₀, p₂` at `144°` generate the pentagon
`p₀, …, p₄` of directions and the five lines `⟨p_{j+2} - p_j⟩` orthogonal to the star. -/
theorem pentagon_mem (h : IsStarFrame e0 e1) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ N) {p0 p2 : V} (h0 : InU N e0 e1 p0)
    (h2 : InU N e0 e1 p2) (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) :
    InU N e0 e1 (tauC • p2 + tauC • p0) ∧ InU N e0 e1 (-p2 - tauC • p0) ∧
      InU N e0 e1 (-tauC • p2 - p0) ∧ ℂ ∙ (p2 - p0) ∈ N ∧
      ℂ ∙ ((-tauC • p2 - p0) - p2) ∈ N ∧ ℂ ∙ ((tauC • p2 + tauC • p0) - (-tauC • p2 - p0)) ∈ N ∧
      ℂ ∙ ((-p2 - tauC • p0) - (tauC • p2 + tauC • p0)) ∈ N ∧ ℂ ∙ (p0 - (-p2 - tauC • p0)) ∈ N := by
  have ht := tauC_sq
  have u0 := h0.1.uu
  have u2 := h2.1.uu
  have i := inner_pent u0 u2 hκ
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  -- `p₄ = -τ p₂ - p₀`.
  obtain ⟨h4, l02⟩ := InU.gen_c2 h hN hσ h0 h2 hκ
  have eq4 : -tauC • p2 - p0 = ((-1 : ℝ) : ℂ) • p0 + ((-(1 + √5) / 2 : ℝ) : ℂ) • p2 := by
    simp only [tauC]; push_cast; module
  have h20 : inner ℂ p2 p0 = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hκ, Complex.conj_ofReal]
  have k24 : inner ℂ p2 (-tauC • p2 - p0) = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
    rw [inner_sub_right, inner_smul_right, u2, h20]; simp only [tauC]; push_cast; ring
  -- `p₁ = -τ p₄ - p₂ = τ p₂ + τ p₀`.
  obtain ⟨h1', l24⟩ := InU.gen_c2 h hN hσ h2 h4 k24
  have eq1 : -tauC • (-tauC • p2 - p0) - p2 = tauC • p2 + tauC • p0 := by
    linear_combination (norm := module) ht • p2
  rw [eq1] at h1'
  have eq1' : tauC • p2 + tauC • p0 = (((1 + √5) / 2 : ℝ) : ℂ) • p0 + (((1 + √5) / 2 : ℝ) : ℂ) • p2 := by
    simp only [tauC]; module
  have k41 : inner ℂ (-tauC • p2 - p0) (tauC • p2 + tauC • p0) = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
    rw [eq4, eq1', i]; simp only [Complex.ofReal_inj]; linear_combination ((1 + √5) / 16 : ℝ) * h5
  -- `p₃ = -τ p₁ - p₄ = -p₂ - τ p₀`.
  obtain ⟨h3', l41⟩ := InU.gen_c2 h hN hσ h4 h1' k41
  have eq3 : -tauC • (tauC • p2 + tauC • p0) - (-tauC • p2 - p0) = -p2 - tauC • p0 := by
    linear_combination (norm := module) (-ht) • p2 + (-ht) • p0
  rw [eq3] at h3'
  have eq3' : -p2 - tauC • p0 = ((-(1 + √5) / 2 : ℝ) : ℂ) • p0 + ((-1 : ℝ) : ℂ) • p2 := by
    simp only [tauC]; push_cast; module
  have k13 : inner ℂ (tauC • p2 + tauC • p0) (-p2 - tauC • p0) = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
    rw [eq1', eq3', i]; simp only [Complex.ofReal_inj]; linear_combination ((1 + √5) / 16 : ℝ) * h5
  obtain ⟨-, l13⟩ := InU.gen_c2 h hN hσ h1' h3' k13
  have k30 : inner ℂ (-p2 - tauC • p0) p0 = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_neg_left, inner_smul_left, u0, h20, conj_tauC]
    simp only [tauC]; push_cast; ring
  obtain ⟨-, l30⟩ := InU.gen_c2 h hN hσ h3' h0 k30
  exact ⟨h1', h3', h4, l02, l24, l41, l13, l30⟩

/-- `κ c` with `κ ∈ {κ₀, κ̄₀}` and real `c ∉ {-1, 0, 1}` is not a value of `kappa_cases`. -/
theorem kappa_mul_not_mem {κ : ℂ} (hκ : κ = kappa0 ∨ κ = starRingEnd ℂ kappa0) {c : ℝ}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ -1) :
    ¬ (κ * c = 1 ∨ κ * c = ((√5 - 1) / 4 : ℝ) ∨ κ * c = (-(1 + √5) / 4 : ℝ) ∨ κ * c = kappa0 ∨
      κ * c = starRingEnd ℂ kappa0) := by
  have h15 : 0 < √15 := Real.sqrt_pos.mpr (by norm_num)
  rcases hκ with rfl | rfl <;>
  rintro (e | e | e | e | e) <;> have := congrArg Complex.im e <;>
    simp [kappa0, Complex.mul_im] at this <;>
    first
    | exact hc0 (by nlinarith)
    | exact hc1 (by nlinarith)
    | exact hc2 (by nlinarith)

/-- [replaces LT, Corollary 8.16] In the `H₄` case every direction is one of `p₀, …, p₄`. -/
theorem dirs_H4 (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L) {p0 p2 : V} (h0 : InU L e0 e1 p0)
    (h2 : InU L e0 e1 p2) (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) {u : V}
    (hu : InU L e0 e1 u) :
    u = p0 ∨ u = tauC • p2 + tauC • p0 ∨ u = p2 ∨ u = -p2 - tauC • p0 ∨ u = -tauC • p2 - p0 := by
  obtain ⟨h1, h3, h4, -⟩ := pentagon_mem h hL.2.1 hσ h0 h2 hκ
  have h20 : inner ℂ p2 p0 = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hκ, Complex.conj_ofReal]
  obtain ⟨l, u5⟩ := sqrt_five_bounds
  have hc2 : ((-(1 + √5) / 4 : ℝ)) ≠ 0 ∧ ((-(1 + √5) / 4 : ℝ)) ≠ 1 ∧ ((-(1 + √5) / 4 : ℝ)) ≠ -1 :=
    ⟨by intro e; linarith, by intro e; linarith, by intro e; linarith⟩
  have hk := fun {q : V} (hq : InU L e0 e1 q) => kappa_cases h hq.1 hu.1 hL (hq.2.1 0) hu.2.1 hu.2.2
  set v0 := inner ℂ p0 u
  set v2 := inner ℂ p2 u
  have eq_of_one : ∀ {q : V}, IsStarDir e0 e1 q → inner ℂ q u = 1 → u = q := fun hq e => by
    rw [hq.eq_smul hu.1 (by rw [e, map_one, one_mul]), e, one_smul]
  -- `v₀, v₂` are real.
  have real0 : v0 = 1 ∨ v0 = ((√5 - 1) / 4 : ℝ) ∨ v0 = (-(1 + √5) / 4 : ℝ) := by
    rcases hk h0 with e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    all_goals exfalso
    all_goals
      have hκκ : starRingEnd ℂ v0 * v0 = 1 := by
        rw [show v0 = _ from e]; first | exact kappa0_conj_mul |
        rw [Complex.conj_conj, mul_comm]; exact kappa0_conj_mul
      have hue := h0.1.eq_smul hu.1 hκκ
      have hv2 : v2 = v0 * ((-(1 + √5) / 4 : ℝ) : ℂ) := by
        simp only [v2]; rw [hue, inner_smul_right, h20]
      refine kappa_mul_not_mem (κ := v0) (by first | exact Or.inl e | exact Or.inr e) hc2.1 hc2.2.1
        hc2.2.2 ?_
      rw [← hv2]; exact hk h2
  have real2 : v2 = 1 ∨ v2 = ((√5 - 1) / 4 : ℝ) ∨ v2 = (-(1 + √5) / 4 : ℝ) := by
    rcases hk h2 with e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    all_goals exfalso
    all_goals
      have hκκ : starRingEnd ℂ v2 * v2 = 1 := by
        rw [show v2 = _ from e]; first | exact kappa0_conj_mul |
        rw [Complex.conj_conj, mul_comm]; exact kappa0_conj_mul
      have hue := h2.1.eq_smul hu.1 hκκ
      have hv0 : v0 = v2 * ((-(1 + √5) / 4 : ℝ) : ℂ) := by
        simp only [v0]; rw [hue, inner_smul_right, hκ]
      refine kappa_mul_not_mem (κ := v2) (by first | exact Or.inl e | exact Or.inr e) hc2.1 hc2.2.1
        hc2.2.2 ?_
      rw [← hv0]; exact hk h0
  have v1e : inner ℂ (tauC • p2 + tauC • p0) u = tauC * v2 + tauC * v0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_tauC]
  have v3e : inner ℂ (-p2 - tauC • p0) u = -v2 - tauC * v0 := by
    rw [inner_sub_left, inner_neg_left, inner_smul_left, conj_tauC]
  have v4e : inner ℂ (-tauC • p2 - p0) u = -tauC * v2 - v0 := by
    rw [inner_sub_left, inner_smul_left, map_neg, conj_tauC]
  have h5 : (√5 : ℂ) ^ 2 = 5 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases real0 with e0 | e0 | e0
  · exact Or.inl (eq_of_one h0.1 e0)
  all_goals rcases real2 with e2 | e2 | e2
  · exact Or.inr (Or.inr (Or.inl (eq_of_one h2.1 e2)))
  · -- `(c₁, c₁)`: `u = p₁`.
    refine Or.inr (Or.inl (eq_of_one h1.1 ?_))
    rw [v1e, e0, e2]; simp only [tauC]; push_cast; linear_combination (1 / 4 : ℂ) * h5
  · -- `(c₁, c₂)`: `u = p₄`.
    refine Or.inr (Or.inr (Or.inr (Or.inr (eq_of_one h4.1 ?_))))
    rw [v4e, e0, e2]; simp only [tauC]; push_cast; linear_combination (1 / 8 : ℂ) * h5
  · exact Or.inr (Or.inr (Or.inl (eq_of_one h2.1 e2)))
  · -- `(c₂, c₁)`: `u = p₃`.
    refine Or.inr (Or.inr (Or.inr (Or.inl (eq_of_one h3.1 ?_))))
    rw [v3e, e0, e2]; simp only [tauC]; push_cast; linear_combination (1 / 8 : ℂ) * h5
  · -- `(c₂, c₂)`: `v₁ = -τ²` is impossible.
    exfalso
    have hv1 := hk h1
    rw [v1e, e0, e2] at hv1
    rcases hv1 with e | e | e | e | e <;> have := congrArg Complex.re e <;>
      simp [tauC, kappa0] at this <;> nlinarith

omit [FiniteDimensional ℂ V] in
/-- The pentagon directions are real combinations of `p₀, p₂`. -/
theorem pent_real {p0 p2 q : V}
    (hq : q = p0 ∨ q = tauC • p2 + tauC • p0 ∨ q = p2 ∨ q = -p2 - tauC • p0 ∨ q = -tauC • p2 - p0) :
    ∃ a b : ℝ, q = (a : ℂ) • p0 + (b : ℂ) • p2 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, by simp⟩
  · exact ⟨(1 + √5) / 2, (1 + √5) / 2, by simp only [tauC]; module⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-((1 + √5) / 2), -1, by simp only [tauC]; push_cast; module⟩
  · exact ⟨-1, -((1 + √5) / 2), by simp only [tauC]; push_cast; module⟩

/-- [replaces LT, Theorem 8.15 and Corollary 8.16] Case `H₄`: `L = H₄(p₀, p₂)`. -/
theorem eq_h4Lines (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hind : ¬ IsDecomposable L) (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L)
    (hnoD : ¬ HasDLines 5 L 3) {p0 p2 : V} (h0 : InU L e0 e1 p0) (h2 : InU L e0 e1 p2)
    (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) : L = h4Lines e0 e1 p0 p2 := by
  set M := h4Lines e0 e1 p0 p2
  have hMs : IsStarClosed M := isStarClosed_starClosure
  have hXM : h3Lines e0 e1 p0 ∪ h3Lines e0 e1 p2 ⊆ M := subset_starClosure
  have hM0 : InU M e0 e1 p0 := InU.of_h3Lines h0.1 (fun ℓ hℓ => hXM (Or.inl hℓ))
  have hM2 : InU M e0 e1 p2 := InU.of_h3Lines h2.1 (fun ℓ hℓ => hXM (Or.inr hℓ))
  have hσM : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ M := fun k =>
    hXM (Or.inl (Or.inl (Or.inl (mem_dLines_star_iff.mpr ⟨k, rfl⟩))))
  obtain ⟨hM1, hM3, hM4, l02, l24, l41, l13, l30⟩ := pentagon_mem h hMs hσM hM0 hM2 hκ
  have hdirs := fun {u''} (hu'' : InU L e0 e1 u'') => dirs_H4 h hL hσ h0 h2 hκ hu''
  have hMdir : ∀ {u''}, InU L e0 e1 u'' → InU M e0 e1 u'' := fun hu'' => by
    rcases hdirs hu'' with rfl | rfl | rfl | rfl | rfl
    · exact hM0
    · exact hM1
    · exact hM2
    · exact hM3
    · exact hM4
  have ht := tauC_sq
  have hτ0 : tauC ≠ 0 := by
    simp only [tauC]; norm_cast; have := Real.sqrt_nonneg 5; positivity
  have hτ1 : tauC - 1 ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp [tauC] at this
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hsm : ∀ {v w : V} {t : ℂ}, t ≠ 0 → w = t • v → ℂ ∙ w ∈ M → ℂ ∙ v ∈ M := by
    intro v w t ht0 hw hwM
    rwa [hw, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ht0)] at hwM
  -- The ten chords `p_a - p_b` span lines of `M`.
  have chord0 : ∀ {q : V}, (q = tauC • p2 + tauC • p0 ∨ q = p2 ∨ q = -p2 - tauC • p0 ∨
      q = -tauC • p2 - p0) → ℂ ∙ (p0 - q) ∈ M := by
    rintro q (rfl | rfl | rfl | rfl)
    · exact hsm hτ0 (by linear_combination (norm := module) ht • p2 + ht • p0) l24
    · exact hsm (neg_ne_zero.mpr one_ne_zero) (by module) l02
    · exact l30
    · exact hsm (neg_ne_zero.mpr hτ0) (by linear_combination (norm := module) ht • p2) l13
  have chord2 : ∀ {q : V}, (q = p0 ∨ q = tauC • p2 + tauC • p0 ∨ q = -p2 - tauC • p0 ∨
      q = -tauC • p2 - p0) → ℂ ∙ (p2 - q) ∈ M := by
    rintro q (rfl | rfl | rfl | rfl)
    · exact l02
    · exact hsm (neg_ne_zero.mpr hτ0)
        (by linear_combination (norm := module) (-ht) • p0 + (-ht) • p2) l30
    · exact hsm hτ0 (by linear_combination (norm := module) (-ht) • p0) l41
    · exact hsm (neg_ne_zero.mpr one_ne_zero) (by module) l24
  refine eq_of_classification ![e0, e1, p0, p2] hind
    (starClosure_subset_of (Set.subset_univ _) hL.2.1
      (Set.union_subset (h3Lines_subset hσ h0) (h3Lines_subset hσ h2)))
    (starClosure_le_span (fun ℓ hℓ => by
      rcases hℓ with hℓ | hℓ
      · exact h3Lines_le_span (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩)
          (subset_span ⟨2, rfl⟩) ℓ hℓ
      · exact h3Lines_le_span (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩)
          (subset_span ⟨3, rfl⟩) ℓ hℓ))
    ?_ ⟨_, hσM 0, not_isOrtho_star h (i := 0) rfl⟩
  intro ℓ hℓ hn
  obtain ⟨y, hy2, rfl⟩ := exists_root_of_mem hL.1 hℓ
  rcases classify_root h hL hσ hnoD hy2 hℓ with hD | ⟨h0', h1'⟩ | ⟨u'', hd, hA, hB, s, e⟩ |
    ⟨-, -, hP⟩
  · exact hXM (Or.inl (Or.inl (Or.inl hD)))
  · -- A root orthogonal to the star is a chord of the pentagon.
    have hy0 : inner ℂ y e0 = 0 := by rw [← inner_conj_symm, h0', map_zero]
    have hy1 : inner ℂ y e1 = 0 := by rw [← inner_conj_symm, h1', map_zero]
    have line : ∀ {p q : V}, inner ℂ y p ≠ 0 → p - inner ℂ y p • y = q → ℂ ∙ (p - q) ∈ M →
        ℂ ∙ y ∈ M := fun hc hq hM => hsm hc (by rw [← hq]; module) hM
    by_cases c0 : inner ℂ y p0 = 0
    · by_cases c2 : inner ℂ y p2 = 0
      · exfalso; apply hn
        intro i; fin_cases i
        · exact isOrtho_span_of_inner hy0
        · exact isOrtho_span_of_inner hy1
        · exact isOrtho_span_of_inner c0
        · exact isOrtho_span_of_inner c2
      · obtain ⟨hr, hz⟩ := reflect_dir_ne hL h2 hy2 hℓ h0' h1'
        rcases hdirs hr with e | e | e | e | e
        · exact line c2 e (chord2 (Or.inl rfl))
        · exact line c2 e (chord2 (Or.inr (Or.inl rfl)))
        · exact absurd (hz e) c2
        · exact line c2 e (chord2 (Or.inr (Or.inr (Or.inl rfl))))
        · exact line c2 e (chord2 (Or.inr (Or.inr (Or.inr rfl))))
    · obtain ⟨hr, hz⟩ := reflect_dir_ne hL h0 hy2 hℓ h0' h1'
      rcases hdirs hr with e | e | e | e | e
      · exact absurd (hz e) c0
      · exact line c0 e (chord0 (Or.inl rfl))
      · exact line c0 e (chord0 (Or.inr (Or.inl rfl)))
      · exact line c0 e (chord0 (Or.inr (Or.inr (Or.inl rfl))))
      · exact line c0 e (chord0 (Or.inr (Or.inr (Or.inr rfl))))
  · have hM'' := hMdir ⟨hd, hA, hB⟩
    rcases e with e | e
    · exact e ▸ hM''.2.1 s
    · exact e ▸ hM''.2.2 s
  · exfalso
    obtain ⟨u₁, ε, hu₁, hε, huε, -⟩ := P_root_mem h hL hσ hnoD hy2 hℓ hP
    obtain ⟨a, b, hab⟩ := pent_real (hdirs hu₁)
    obtain ⟨a', b', hab'⟩ := pent_real (hdirs huε)
    have hεe : ε = inner ℂ u₁ (ε • u₁) := by rw [inner_smul_right, hu₁.1.uu, mul_one]
    rw [hab', hab, inner_pent h0.1.uu h2.1.uu hκ] at hεe
    have him := congrArg Complex.im hεe
    simp only [Complex.ofReal_im] at him
    have h15 : 0 < √15 := Real.sqrt_pos.mpr (by norm_num)
    rcases hε with rfl | rfl <;> simp [kappa0] at him

/-- [LT, §8.4] Without an `H₃` through the star, `L = D_2^{(5)}`. -/
theorem eq_star (h : IsStarFrame e0 e1) {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hind : ¬ IsDecomposable L) (hσ : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ L)
    (hnoD : ¬ HasDLines 5 L 3) (hnoU : ∀ u, ¬ InU L e0 e1 u) : L = dLines ![e0, e1] 5 := by
  refine eq_of_classification ![e0, e1] hind (dLines_star_subset hσ) (fun ℓ hℓ => by
      obtain ⟨k, rfl⟩ := mem_dLines_star_iff.mp hℓ
      exact span_le_of_mem (sub_mem (subset_span ⟨0, rfl⟩) (smul_mem _ _ (subset_span ⟨1, rfl⟩))))
    ?_ ⟨_, mem_dLines_star_iff.mpr ⟨0, rfl⟩, not_isOrtho_star h (i := 0) rfl⟩
  intro ℓ hℓ hn
  obtain ⟨y, hy2, rfl⟩ := exists_root_of_mem hL.1 hℓ
  rcases classify_root h hL hσ hnoD hy2 hℓ with hD | ⟨h0, h1⟩ | ⟨u'', hd, hA, hB, -⟩ | ⟨-, -, hP⟩
  · exact hD
  · exfalso; apply hn
    have hy0 : inner ℂ y e0 = 0 := by rw [← inner_conj_symm, h0, map_zero]
    have hy1 : inner ℂ y e1 = 0 := by rw [← inner_conj_symm, h1, map_zero]
    intro i; fin_cases i
    · exact isOrtho_span_of_inner hy0
    · exact isOrtho_span_of_inner hy1
  · exact absurd ⟨hd, hA, hB⟩ (hnoU u'')
  · obtain ⟨u₁, -, hu₁, -⟩ := P_root_mem h hL hσ hnoD hy2 hℓ hP
    exact absurd hu₁ (hnoU u₁)

/-- An indecomposable `5`-system without `D_3^{(5)}` is, for a `5`-star frame `e₀, e₁`, the star
`D_2^{(5)}`, `H₃`, `J₃^{(5)}` or `H₄`; part of [LT, Theorem 8.17]. -/
theorem fiveSystem_noD3 {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L) (hind : ¬ IsDecomposable L)
    (hnoD : ¬ HasDLines 5 L 3) :
    ∃ e0 e1 : V, IsStarFrame e0 e1 ∧ (L = dLines ![e0, e1] 5 ∨
      (∃ u, IsStarDir e0 e1 u ∧ L = h3Lines e0 e1 u) ∨
      (∃ u, IsStarDir e0 e1 u ∧ L = j3Lines e0 e1 u) ∨
      (∃ p0 p2, IsStarDir e0 e1 p0 ∧ IsStarDir e0 e1 p2 ∧
        inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ) ∧ L = h4Lines e0 e1 p0 p2)) := by
  obtain ⟨e0, e1, h, hσ⟩ := exists_fiveStar hL
  refine ⟨e0, e1, h, ?_⟩
  by_cases hU : ∃ u, InU L e0 e1 u
  swap
  · push Not at hU; exact Or.inl (eq_star h hL hind hσ hnoD hU)
  obtain ⟨u, hu⟩ := hU
  right
  by_cases hH4 : ∃ u' u'', InU L e0 e1 u' ∧ InU L e0 e1 u'' ∧
      (inner ℂ u' u'' = (((√5 - 1) / 4 : ℝ) : ℂ) ∨ inner ℂ u' u'' = ((-(1 + √5) / 4 : ℝ) : ℂ))
  · obtain ⟨u', u'', hu', hu'', e | e⟩ := hH4
    · -- `72°`: pass to the direction at `144°`.
      have hn := InU.gen_c1 h hL.2.1 hσ hu' hu'' e
      have h5 : (√5 : ℂ) ^ 2 = 5 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have e' : inner ℂ u' ((((√5 - 1) / 2 : ℝ) : ℂ) • u'' - u') = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
        rw [inner_sub_right, inner_smul_right, e, hu'.1.uu]; push_cast
        linear_combination (1 / 8 : ℂ) * h5
      exact Or.inr (Or.inr ⟨_, _, hu'.1, hn.1, e', eq_h4Lines h hL hind hσ hnoD hu' hn e'⟩)
    · exact Or.inr (Or.inr ⟨_, _, hu'.1, hu''.1, e, eq_h4Lines h hL hind hσ hnoD hu' hu'' e⟩)
  push Not at hH4
  have hnoH4 : ∀ u' u'', InU L e0 e1 u' → InU L e0 e1 u'' →
      inner ℂ u' u'' ≠ (((√5 - 1) / 4 : ℝ) : ℂ) ∧ inner ℂ u' u'' ≠ ((-(1 + √5) / 4 : ℝ) : ℂ) :=
    fun u' u'' h' h'' => hH4 u' u'' h' h''
  by_cases hJ : ∃ u', InU L e0 e1 u' ∧ (inner ℂ u u' = kappa0 ∨ inner ℂ u u' = starRingEnd ℂ kappa0)
  · obtain ⟨u', hu', e | e⟩ := hJ
    · have hk : InU L e0 e1 (kappa0 • u) := by
        rw [← e, ← hu.1.eq_smul hu'.1 (by rw [e]; exact kappa0_conj_mul)]; exact hu'
      exact Or.inr (Or.inl ⟨u, hu.1, eq_j3Lines h hL hind hσ hnoD hu hk hnoH4⟩)
    · have e' : inner ℂ u' u = kappa0 := by rw [← inner_conj_symm, e, Complex.conj_conj]
      have hk : InU L e0 e1 (kappa0 • u') := by
        rw [← e', ← hu'.1.eq_smul hu.1 (by rw [e']; exact kappa0_conj_mul)]; exact hu
      exact Or.inr (Or.inl ⟨u', hu'.1, eq_j3Lines h hL hind hσ hnoD hu' hk hnoH4⟩)
  push Not at hJ
  refine Or.inl ⟨u, hu.1, eq_h3Lines h hL hind hσ hnoD hu fun u' hu' => ?_⟩
  rcases kappa_cases h hu.1 hu'.1 hL (hu.2.1 0) hu'.2.1 hu'.2.2 with e | e | e | e | e
  · rw [hu.1.eq_smul hu'.1 (by rw [e, map_one, one_mul]), e, one_smul]
  · exact absurd e (hnoH4 u u' hu hu').1
  · exact absurd e (hnoH4 u u' hu hu').2
  · exact absurd e (hJ u' hu').1
  · exact absurd e (hJ u' hu').2

/-- [LT, Theorem 8.17] Classification of the indecomposable `5`-systems: `D_m^{(5)}`,
`m ≥ 3`, or, for a `5`-star frame, `D_2^{(5)}`, `H₃`, `J₃^{(5)}` or `H₄`. -/
theorem fiveSystem_classification {L : Set (Submodule ℂ V)} (hL : IsKSystem 5 L)
    (hind : ¬ IsDecomposable L) :
    (∃ m, 3 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 5) ∨
    ∃ e0 e1 : V, IsStarFrame e0 e1 ∧ (L = dLines ![e0, e1] 5 ∨
      (∃ u, IsStarDir e0 e1 u ∧ L = h3Lines e0 e1 u) ∨
      (∃ u, IsStarDir e0 e1 u ∧ L = j3Lines e0 e1 u) ∨
      (∃ p0 p2, IsStarDir e0 e1 p0 ∧ IsStarDir e0 e1 p2 ∧
        inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ) ∧ L = h4Lines e0 e1 p0 p2)) := by
  by_cases h3 : HasDLines 5 L 3
  · exact Or.inl (fiveSystem_dFive hL hind h3)
  · exact Or.inr (fiveSystem_noD3 hL hind h3)

end CaseB

end ComplexReflectionGroup
