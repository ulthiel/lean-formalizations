/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.HalfAnglePrimitive
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Golden planes

Let `R` be a root system as in `Ulthiel.SymplecticReflectionGroup.Classification.HalfAngle`, and suppose that no
two roots have angle `1/2`. Two roots `a, b` at a golden angle `|⟨a, b⟩|² = (3 + √5)/8` span a
quaternionic plane that contains the roots of a reflection group of type `H₂`. We describe these
roots in coordinates and show how another root lies with respect to the plane.

Used for the case of a golden angle `(3 ± √5)/8` without the angle `1/2` in the classification of
the primitive groups with `dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which
leads to the system `T`. The arguments are our own.

## Fifth roots of unity

Fix a pure unit quaternion `v`, and let `ζ = cos(2π/5) + sin(2π/5) v`. Its powers are the fifth
roots of unity in `ℝ + ℝv` (`SymplecticReflectionGroup.zeta_pow_five`). A `μ₅`-frame is an
orthonormal family `f₁, …, f_k` such that `(fᵢ - ζⁿ fⱼ)/√2` is a root for all `i ≠ j` and all
`n` (`SymplecticReflectionGroup.IsFFrame`). Two roots at a golden angle give a `μ₅`-frame of size
two (`SymplecticReflectionGroup.exists_fFrame_two`).

## A root and a `μ₅`-plane

Let `x` be a root and let `p, q` be its coordinates with respect to two vectors of a `μ₅`-frame.
The five squared angles of `x` with the roots `(f₁ - ζⁿ f₂)/√2` are values of a trigonometric
polynomial of degree one at the fifth roots of unity. Since they lie in the finite set of angles,
only few cases remain (`SymplecticReflectionGroup.five_cases`). Together with one further
reflection this shows that `|p|² + |q|²` is `0`, `1/2`, `1` or `(5 ± √5)/10`
(`SymplecticReflectionGroup.IsFFrame.pair`).
-/

@[expose] public section

open Module Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### Arithmetic of the angles -/

/-- The squared angles other than `1/2`. -/
def IsGAngle (t : ℝ) : Prop :=
  t = 0 ∨ t = 1 / 4 ∨ t = (3 - Real.sqrt 5) / 8 ∨ t = (3 + Real.sqrt 5) / 8 ∨ t = 1

theorem isGAngle_of_isAngle {t : ℝ} (h : IsAngle t) (h2 : t ≠ 1 / 2) : IsGAngle t := by
  rcases isAngle_cases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h h2
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- The coordinates `(a, b)` of `8t = a + b√5` for the squared angles `t` other than `1/2`. -/
def GDom (a b : ℤ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = -1) ∨ (a = 3 ∧ b = 1) ∨ (a = 8 ∧ b = 0)

theorem IsGAngle.exists_int {t : ℝ} (h : IsGAngle t) :
    ∃ a b : ℤ, GDom a b ∧ t = (a + b * Real.sqrt 5) / 8 := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, by simp⟩
  · exact ⟨2, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), by push_cast; ring⟩
  · exact ⟨3, -1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by push_cast; ring⟩
  · exact ⟨3, 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by push_cast; ring⟩
  · exact ⟨8, 0, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), by push_cast; ring⟩

/-- `1` and `√5` are linearly independent over `ℤ`. -/
theorem int_add_mul_sqrt5_eq_zero {p r : ℤ} (h : (p : ℝ) + r * Real.sqrt 5 = 0) :
    p = 0 ∧ r = 0 := by
  have hirr := Nat.prime_five.irrational_sqrt
  push_cast at hirr
  have hr : r = 0 := by
    by_contra hr
    apply hirr.ne_rat (-p / r)
    push_cast
    field_simp
    linarith
  subst hr
  simpa using h

/-- The five-value lemma in integer coordinates. -/
theorem five_int {A0 A1 A2 A3 A4 B0 B1 B2 B3 B4 : ℤ} (d0 : GDom A0 B0) (d1 : GDom A1 B1)
    (d2 : GDom A2 B2) (d3 : GDom A3 B3) (d4 : GDom A4 B4)
    (e1 : 2 * (A3 - A4) - 5 * (B1 - B2) + (A1 - A2) = 0)
    (e2 : 2 * (B3 - B4) - (A1 - A2) + (B1 - B2) = 0)
    (e3 : 4 * A0 - (A1 + A2) - 5 * (B1 + B2) + 5 * (B3 + B4) - (A3 + A4) = 0)
    (e4 : 4 * B0 - (A1 + A2) - (B1 + B2) + (A3 + A4) - (B3 + B4) = 0)
    (hs : B0 + B1 + B2 + B3 + B4 < 0 ∨
      A0 + A1 + A2 + A3 + A4 + 2 * (B0 + B1 + B2 + B3 + B4) ≤ 20) :
    (A0 = 0 ∧ B0 = 0 ∧ A1 = 0 ∧ B1 = 0 ∧ A2 = 0 ∧ B2 = 0 ∧ A3 = 0 ∧ B3 = 0 ∧ A4 = 0 ∧
      B4 = 0) ∨
    (A0 = 2 ∧ B0 = 0 ∧ A1 = 2 ∧ B1 = 0 ∧ A2 = 2 ∧ B2 = 0 ∧ A3 = 2 ∧ B3 = 0 ∧ A4 = 2 ∧
      B4 = 0) ∨
    (A0 = 3 ∧ B0 = -1 ∧ A1 = 3 ∧ B1 = -1 ∧ A2 = 3 ∧ B2 = -1 ∧ A3 = 3 ∧ B3 = -1 ∧ A4 = 3 ∧
      B4 = -1) ∨
    (((A0 = 8 ∧ B0 = 0) ∨ (A1 = 8 ∧ B1 = 0) ∨ (A2 = 8 ∧ B2 = 0) ∨ (A3 = 8 ∧ B3 = 0) ∨
        (A4 = 8 ∧ B4 = 0)) ∧ A0 + A1 + A2 + A3 + A4 = 20 ∧ B0 + B1 + B2 + B3 + B4 = 0) ∨
    (((A0 = 0 ∧ B0 = 0) ∨ (A1 = 0 ∧ B1 = 0) ∨ (A2 = 0 ∧ B2 = 0) ∨ (A3 = 0 ∧ B3 = 0) ∨
        (A4 = 0 ∧ B4 = 0)) ∧ A0 + A1 + A2 + A3 + A4 = 10 ∧
      (B0 + B1 + B2 + B3 + B4 = -2 ∨ B0 + B1 + B2 + B3 + B4 = 2)) := by
  rcases d1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases d2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases d3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases d4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  (try (exfalso; omega)) <;>
  rcases d0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  omega

/-- **The five-value lemma.** Let `Q₀, …, Q₄` be squared angles other than `1/2`, the values of
`m/2 - α cos θ - β sin θ` at `θ = 0, ±2π/5, ±4π/5` (in this order) with `m ≤ 1`. Then all of
them vanish, or they are all equal to `1/4` or to `(3 - √5)/8`, or one of them is `1` and
`m = 1`, or one of them is `0` and `m = (5 ± √5)/10`. -/
theorem five_cases {Q0 Q1 Q2 Q3 Q4 : ℝ} (h0 : IsGAngle Q0) (h1 : IsGAngle Q1)
    (h2 : IsGAngle Q2) (h3 : IsGAngle Q3) (h4 : IsGAngle Q4)
    (hsin : Q3 - Q4 = (Real.sqrt 5 - 1) / 2 * (Q1 - Q2))
    (hcos : Q0 - (1 + Real.sqrt 5) / 4 * (Q1 + Q2) + (Real.sqrt 5 - 1) / 4 * (Q3 + Q4) = 0)
    (hsum : Q0 + Q1 + Q2 + Q3 + Q4 ≤ 5 / 2) :
    (Q0 = 0 ∧ Q1 = 0 ∧ Q2 = 0 ∧ Q3 = 0 ∧ Q4 = 0) ∨
    (Q1 = Q0 ∧ Q2 = Q0 ∧ Q3 = Q0 ∧ Q4 = Q0 ∧ (Q0 = 1 / 4 ∨ Q0 = (3 - Real.sqrt 5) / 8)) ∨
    (Q0 + Q1 + Q2 + Q3 + Q4 = 5 / 2 ∧ (Q0 = 1 ∨ Q1 = 1 ∨ Q2 = 1 ∨ Q3 = 1 ∨ Q4 = 1)) ∨
    ((Q0 + Q1 + Q2 + Q3 + Q4 = (5 - Real.sqrt 5) / 4 ∨
        Q0 + Q1 + Q2 + Q3 + Q4 = (5 + Real.sqrt 5) / 4) ∧
      (Q0 = 0 ∨ Q1 = 0 ∨ Q2 = 0 ∨ Q3 = 0 ∨ Q4 = 0)) := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  obtain ⟨A0, B0, d0, rfl⟩ := h0.exists_int
  obtain ⟨A1, B1, d1, rfl⟩ := h1.exists_int
  obtain ⟨A2, B2, d2, rfl⟩ := h2.exists_int
  obtain ⟨A3, B3, d3, rfl⟩ := h3.exists_int
  obtain ⟨A4, B4, d4, rfl⟩ := h4.exists_int
  obtain ⟨e1, e2⟩ := int_add_mul_sqrt5_eq_zero
    (p := 2 * (A3 - A4) - 5 * (B1 - B2) + (A1 - A2)) (r := 2 * (B3 - B4) - (A1 - A2) + (B1 - B2))
    (by push_cast; linear_combination (16 : ℝ) * hsin + ((B1 : ℝ) - B2) * h5)
  obtain ⟨e3, e4⟩ := int_add_mul_sqrt5_eq_zero
    (p := 4 * A0 - (A1 + A2) - 5 * (B1 + B2) + 5 * (B3 + B4) - (A3 + A4))
    (r := 4 * B0 - (A1 + A2) - (B1 + B2) + (A3 + A4) - (B3 + B4))
    (by push_cast; linear_combination (32 : ℝ) * hcos + ((B1 : ℝ) + B2 - B3 - B4) * h5)
  have hs : B0 + B1 + B2 + B3 + B4 < 0 ∨
      A0 + A1 + A2 + A3 + A4 + 2 * (B0 + B1 + B2 + B3 + B4) ≤ 20 := by
    by_cases hB : B0 + B1 + B2 + B3 + B4 < 0
    · exact Or.inl hB
    · right
      have hB' : (0 : ℝ) ≤ B0 + B1 + B2 + B3 + B4 := by exact_mod_cast not_lt.mp hB
      have : ((A0 + A1 + A2 + A3 + A4 + 2 * (B0 + B1 + B2 + B3 + B4) : ℤ) : ℝ) ≤ 20 := by
        push_cast; nlinarith
      exact_mod_cast this
  rcases five_int d0 d1 d2 d3 d4 e1 e2 e3 e4 hs with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨hk, hA, hB⟩ | ⟨hk, hA, hB⟩
  · left; norm_num
  · right; left; norm_num
  · right; left; refine ⟨rfl, rfl, rfl, rfl, Or.inr ?_⟩; push_cast; ring
  · right; right; left
    refine ⟨?_, ?_⟩
    · have hA' : ((A0 + A1 + A2 + A3 + A4 : ℤ) : ℝ) = 20 := by exact_mod_cast hA
      have hB' : ((B0 + B1 + B2 + B3 + B4 : ℤ) : ℝ) = 0 := by exact_mod_cast hB
      push_cast at hA' hB'
      linear_combination hA' / 8 + Real.sqrt 5 * hB' / 8
    · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · right; right; right
    refine ⟨?_, ?_⟩
    · have hA' : ((A0 + A1 + A2 + A3 + A4 : ℤ) : ℝ) = 10 := by exact_mod_cast hA
      push_cast at hA'
      rcases hB with hB | hB
      · left
        have hB' : ((B0 + B1 + B2 + B3 + B4 : ℤ) : ℝ) = -2 := by exact_mod_cast hB
        push_cast at hB'
        linear_combination hA' / 8 + Real.sqrt 5 * hB' / 8
      · right
        have hB' : ((B0 + B1 + B2 + B3 + B4 : ℤ) : ℝ) = 2 := by exact_mod_cast hB
        push_cast at hB'
        linear_combination hA' / 8 + Real.sqrt 5 * hB' / 8
    · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-! ### Fifth roots of unity -/

/-- `cos(2π/5)`. -/
noncomputable def cosA : ℝ := (Real.sqrt 5 - 1) / 4

/-- `sin(2π/5)`. -/
noncomputable def sinA : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)

theorem sinA_sq : sinA ^ 2 = (5 + Real.sqrt 5) / 8 := Real.sq_sqrt (by positivity)

theorem cosA_sq_add_sinA_sq : cosA ^ 2 + sinA ^ 2 = 1 := by
  rw [sinA_sq, cosA]; linear_combination sqrt5_sq / 16

/-- The quaternion `a + b v`. -/
noncomputable def cv (v : ℍ) (a b : ℝ) : ℍ := (a : ℍ) + (b : ℍ) * v

variable {v : ℍ}

theorem cv_mul (hv : IsPureUnit v) (a b c d : ℝ) :
    cv v a b * cv v c d = cv v (a * c - b * d) (a * d + b * c) := by
  have h := hv.norm_eq
  ext <;> simp [cv, hv.re_eq] <;>
    first | ring1 | linear_combination (b * d) * h | linear_combination (-(b * d)) * h

theorem star_cv (hv : IsPureUnit v) (a b : ℝ) : star (cv v a b) = cv v a (-b) := by
  ext <;> simp [cv, hv.re_eq] <;> ring

theorem normSq_cv (hv : IsPureUnit v) (a b : ℝ) : normSq (cv v a b) = a ^ 2 + b ^ 2 := by
  have h := hv.norm_eq
  rw [normSq_def']; simp [cv, hv.re_eq]; linear_combination b ^ 2 * h

theorem cv_one_zero : cv v 1 0 = 1 := by simp [cv]

/-- The fifth root of unity `ζ = cos(2π/5) + sin(2π/5) v`. -/
noncomputable def zeta (v : ℍ) : ℍ := cv v cosA sinA

theorem zeta_sq (hv : IsPureUnit v) :
    zeta v ^ 2 = cv v (-(1 + Real.sqrt 5) / 4) (2 * cosA * sinA) := by
  rw [sq, zeta, cv_mul hv]
  congr 1
  · rw [← sq, ← sq, sinA_sq, cosA]; linear_combination sqrt5_sq / 16
  · ring

theorem zeta_pow_four (hv : IsPureUnit v) : zeta v ^ 4 = cv v cosA (-sinA) := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, zeta_sq hv, sq, cv_mul hv]
  have h5 := sqrt5_sq
  have hs := sinA_sq
  congr 1
  · rw [cosA] at *; nlinarith
  · rw [cosA]; linear_combination (-sinA / 4) * h5

theorem star_zeta (hv : IsPureUnit v) : star (zeta v) = cv v cosA (-sinA) := star_cv hv _ _

theorem normSq_zeta (hv : IsPureUnit v) : normSq (zeta v) = 1 := by
  rw [zeta, normSq_cv hv, cosA_sq_add_sinA_sq]

theorem zeta_pow_five (hv : IsPureUnit v) : zeta v ^ 5 = 1 := by
  rw [pow_succ, zeta_pow_four hv, ← star_zeta hv, Quaternion.star_mul_self, normSq_zeta hv,
    Quaternion.coe_one]

theorem normSq_zeta_pow (hv : IsPureUnit v) (n : ℕ) : normSq (zeta v ^ n) = 1 := by
  rw [map_pow, normSq_zeta hv, one_pow]

theorem zeta_pow_mod (hv : IsPureUnit v) (n : ℕ) : zeta v ^ n = zeta v ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, zeta_pow_five hv, one_pow, one_mul]

theorem star_zeta_pow (hv : IsPureUnit v) (n : ℕ) : star (zeta v ^ n) = zeta v ^ (4 * n) := by
  rw [star_pow, star_zeta hv, ← zeta_pow_four hv, pow_mul]

theorem zeta_pow_three (hv : IsPureUnit v) :
    zeta v ^ 3 = cv v (-(1 + Real.sqrt 5) / 4) (-(2 * cosA * sinA)) := by
  rw [← star_cv hv, ← zeta_sq hv, star_zeta_pow hv, zeta_pow_mod hv (4 * 2)]

/-- The real and imaginary parts of the fifth roots of unity. -/
theorem zeta_pow_cases (hv : IsPureUnit v) (n : ℕ) :
    zeta v ^ n = cv v 1 0 ∨ zeta v ^ n = cv v cosA sinA ∨ zeta v ^ n = cv v cosA (-sinA) ∨
      zeta v ^ n = cv v (-(1 + Real.sqrt 5) / 4) (2 * cosA * sinA) ∨
      zeta v ^ n = cv v (-(1 + Real.sqrt 5) / 4) (-(2 * cosA * sinA)) := by
  rw [zeta_pow_mod hv]
  have : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 5
  · exact Or.inl (by rw [pow_zero, cv_one_zero])
  · exact Or.inr (Or.inl (by rw [pow_one, zeta]))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (zeta_sq hv))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (zeta_pow_three hv))))
  · exact Or.inr (Or.inr (Or.inl (zeta_pow_four hv)))

/-! ### `μ₅`-frames -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {R : Set V}

/-- The vector `(g₁ - u g₂)/√2`. -/
noncomputable def fw (J : QuaternionicStructure V) (g₁ g₂ : V) (u : ℍ) : V :=
  J.qsmul isq (g₁ - J.qsmul u g₂)

theorem qinner_fw_left (g₁ g₂ : V) (u : ℍ) (x : V) :
    J.qinner (fw J g₁ g₂ u) x = (J.qinner g₁ x - J.qinner g₂ x * star u) * isq := by
  rw [fw, qinner_isq_left_sub, qinner_qsmul_left]

theorem two_mul_mul_isq_mul_isq (x : ℍ) : 2 * (x * isq) * isq = x := by
  rw [mul_assoc, mul_assoc x, isq_mul_isq, ← Quaternion.coe_commutes, ← mul_assoc,
    show (2 : ℍ) * ((1 / 2 : ℝ) : ℍ) = 1 by
      rw [show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num, one_mul]

/-- **Reflections in a `μ₅`-plane.** The reflection in `(g₁ - u g₂)/√2` maps `α g₁ + β g₂` to
`β ū g₁ + α u g₂`. -/
theorem qrefl_fw_comb {g₁ g₂ : V} (h11 : J.qinner g₁ g₁ = 1) (h22 : J.qinner g₂ g₂ = 1)
    (h12 : J.qinner g₁ g₂ = 0) {u : ℍ} (hu : normSq u = 1) (α β : ℍ) :
    qrefl J (fw J g₁ g₂ u) (J.qsmul α g₁ + J.qsmul β g₂) =
      J.qsmul (β * star u) g₁ + J.qsmul (α * u) g₂ := by
  have h21 : J.qinner g₂ g₁ = 0 := qinner_ba h12
  set K := 2 * J.qinner (fw J g₁ g₂ u) (J.qsmul α g₁ + J.qsmul β g₂)
  have hK : K * isq = α - β * star u := by
    simp only [K, qinner_add_right, qinner_qsmul_right, qinner_fw_left, h11, h12, h21, h22]
    rw [show 2 * (α * ((1 - 0 * star u) * isq) + β * ((0 - 1 * star u) * isq)) * isq =
      2 * ((α - β * star u) * isq) * isq by noncomm_ring, two_mul_mul_isq_mul_isq]
  have e : qrefl J (fw J g₁ g₂ u) (J.qsmul α g₁ + J.qsmul β g₂) =
      J.qsmul α g₁ + J.qsmul β g₂ - J.qsmul K (fw J g₁ g₂ u) := rfl
  rw [e, fw]
  simp only [qsmul_sub, ← mul_qsmul, ← mul_assoc, hK]
  rw [show J.qsmul α g₁ + J.qsmul β g₂ - (J.qsmul (α - β * star u) g₁ -
      J.qsmul ((α - β * star u) * u) g₂) =
      J.qsmul (α - (α - β * star u)) g₁ + J.qsmul (β + (α - β * star u) * u) g₂ by
    rw [sub_qsmul, add_qsmul]; abel_nf]
  congr 2
  · noncomm_ring
  · rw [sub_mul, mul_assoc, star_mul_self_of_normSq hu]; noncomm_ring

theorem fw_eq_comb (g₁ g₂ : V) (u : ℍ) :
    fw J g₁ g₂ u = J.qsmul isq g₁ + J.qsmul (-(isq * u)) g₂ := by
  rw [fw, qsmul_sub, ← mul_qsmul, neg_qsmul, sub_eq_add_neg]

/-- The reflection in `(g₁ - u g₂)/√2` maps `(g₁ - u' g₂)/√2` to a unit multiple of
`(g₁ - u u ū' g₂)/√2`. -/
theorem qrefl_fw {g₁ g₂ : V} (h11 : J.qinner g₁ g₁ = 1) (h22 : J.qinner g₂ g₂ = 1)
    (h12 : J.qinner g₁ g₂ = 0) {u u' : ℍ} (hu : normSq u = 1) (hu' : normSq u' = 1)
    (hc : Commute u u') :
    qrefl J (fw J g₁ g₂ u) (fw J g₁ g₂ u') =
      J.qsmul (-(u' * star u)) (fw J g₁ g₂ (u * u * star u')) := by
  rw [fw_eq_comb g₁ g₂ u', qrefl_fw_comb h11 h22 h12 hu, fw_eq_comb, qsmul_add, ← mul_qsmul,
    ← mul_qsmul]
  have key : u' * star u * (u * u * star u') = u := by
    rw [show u' * star u * (u * u * star u') = u' * (star u * u) * u * star u' by noncomm_ring,
      star_mul_self_of_normSq hu, mul_one, ← hc.eq, mul_assoc, mul_star_self_of_normSq hu',
      mul_one]
  congr 2
  · simp only [neg_mul, mul_assoc, isq_comm]
  · rw [neg_mul_neg, ← mul_assoc, ← isq_comm (u' * star u), mul_assoc, key]

theorem IsRootSystem.mem_of_qsmul_mem (hR : IsRootSystem J R) {c : ℍ} (hc : normSq c = 1) {y : V}
    (h : J.qsmul c y ∈ R) : y ∈ R := by
  have := hR.qsmul_mem _ h (star c) (by rw [normSq_star, hc])
  rwa [← mul_qsmul, star_mul_self_of_normSq hc, one_qsmul] at this

theorem fw_swap (g₁ g₂ : V) {u : ℍ} (hu : normSq u = 1) :
    fw J g₂ g₁ u = J.qsmul (-u) (fw J g₁ g₂ (star u)) := by
  simp only [fw, qsmul_sub, ← mul_qsmul]
  rw [show -u * (isq * star u) = -isq by
      rw [isq_comm, ← mul_assoc, neg_mul, mul_star_self_of_normSq hu, neg_mul, one_mul],
    show -u * isq = -(isq * u) by rw [isq_comm, neg_mul], neg_qsmul, neg_qsmul]
  abel

/-- A `μ₅`-frame: orthonormal vectors `fᵢ` with `(fᵢ - ζⁿ fⱼ)/√2` a root for all `i ≠ j`. -/
structure IsFFrame (J : QuaternionicStructure V) (R : Set V) (v : ℍ) {k : ℕ} (f : Fin k → V) :
    Prop where
  orth : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0
  diag : ∀ i j, i ≠ j → ∀ n : ℕ, fw J (f i) (f j) (zeta v ^ n) ∈ R

theorem IsFFrame.qinner_self {v : ℍ} {k : ℕ} {f : Fin k → V} (hf : IsFFrame J R v f) (l : Fin k) :
    J.qinner (f l) (f l) = 1 := by rw [hf.orth]; simp

theorem IsFFrame.qinner_ne {v : ℍ} {k : ℕ} {f : Fin k → V} (hf : IsFFrame J R v f) {l m : Fin k}
    (h : l ≠ m) : J.qinner (f l) (f m) = 0 := by rw [hf.orth]; simp [h]

/-- Two of the roots `(g₁ - ζⁿ g₂)/√2` give all of them. -/
theorem fw_all (hR : IsRootSystem J R) (hv : IsPureUnit v) {g₁ g₂ : V}
    (h11 : J.qinner g₁ g₁ = 1) (h22 : J.qinner g₂ g₂ = 1) (h12 : J.qinner g₁ g₂ = 0)
    (h0 : fw J g₁ g₂ 1 ∈ R) (h1 : fw J g₁ g₂ (zeta v) ∈ R) (n : ℕ) :
    fw J g₁ g₂ (zeta v ^ n) ∈ R ∧ fw J g₂ g₁ (zeta v ^ n) ∈ R := by
  have hz := normSq_zeta_pow hv
  have step : ∀ a b c : ℕ, fw J g₁ g₂ (zeta v ^ a) ∈ R → fw J g₁ g₂ (zeta v ^ b) ∈ R →
      a + a + 4 * b = c → fw J g₁ g₂ (zeta v ^ c) ∈ R := by
    intro a b c ha hb hc
    have := hR.qrefl_mem _ ha _ hb
    rw [qrefl_fw h11 h22 h12 (hz a) (hz b) (Commute.pow_pow_self _ _ _)] at this
    simp only [star_zeta_pow hv, ← pow_add, hc] at this
    exact hR.mem_of_qsmul_mem (by rw [normSq_neg, hz]) this
  have h0' : fw J g₁ g₂ (zeta v ^ 0) ∈ R := by rwa [pow_zero]
  have h1' : fw J g₁ g₂ (zeta v ^ 1) ∈ R := by rwa [pow_one]
  have h4 := step 0 1 4 h0' h1' rfl
  have h2 := step 1 0 2 h1' h0' rfl
  have h3' := step 0 2 8 h0' h2 rfl
  have h3 : fw J g₁ g₂ (zeta v ^ 3) ∈ R := by rwa [zeta_pow_mod hv 8] at h3'
  have hall : ∀ n, fw J g₁ g₂ (zeta v ^ n) ∈ R := by
    intro n
    rw [zeta_pow_mod hv]
    have : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases n % 5
    exacts [h0', h1', h2, h3, h4]
  refine ⟨hall n, ?_⟩
  rw [fw_swap g₁ g₂ (hz n), star_zeta_pow hv]
  exact hR.qsmul_mem _ (hall _) _ (by rw [normSq_neg, hz])

theorem isPureUnit_qI : IsPureUnit qI := ⟨rfl, by simp [qI, normSq_def']⟩

theorem normSq_one_add_zeta (hv : IsPureUnit v) : normSq (1 + zeta v) = 2 + 2 * cosA := by
  rw [show 1 + zeta v = cv v (1 + cosA) sinA by simp [zeta, cv]; abel, normSq_cv hv]
  linear_combination cosA_sq_add_sinA_sq

theorem normSq_zeta_sub_one (hv : IsPureUnit v) : normSq (zeta v - 1) = 2 - 2 * cosA := by
  rw [show zeta v - 1 = cv v (cosA - 1) sinA by simp [zeta, cv]; abel, normSq_cv hv]
  linear_combination cosA_sq_add_sinA_sq

theorem cosA_lt_one : cosA < 1 := by rw [cosA]; linarith [sqrt5_hi]

/-- **Golden pairs give `μ₅`-frames.** Two roots at the angle `(3 + √5)/8` give a `μ₅`-frame of
size two. -/
theorem exists_fFrame_two (hR : IsRootSystem J R) {a b : V} (ha : a ∈ R) (hb : b ∈ R)
    (hab : normSq (J.qinner a b) = (3 + Real.sqrt 5) / 8) :
    ∃ f : Fin 2 → V, IsFFrame J R qI f := by
  have hv := isPureUnit_qI
  set ζ := zeta qI with hζ
  set t := J.qinner a b
  have ht : t ≠ 0 := fun h => by
    rw [h, _root_.map_zero] at hab; linarith [sqrt5_lo]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 2 := ⟨_, rfl⟩
  -- rephase `b` so that `⟨a, b'⟩ = (1 + ζ)/2`
  set h : ℍ := (r : ℍ) * (1 + ζ)
  have hh : normSq h = (3 + Real.sqrt 5) / 8 := by
    rw [normSq.map_mul, normSq_one_add_zeta hv, Quaternion.normSq_coe, hr, cosA]; ring
  set c := h * t⁻¹
  have hc : normSq c = 1 := by
    rw [normSq.map_mul, map_inv₀, hh, hab, mul_inv_cancel₀ (by linarith [sqrt5_lo])]
  set b' := J.qsmul c b
  have hb' : b' ∈ R := hR.qsmul_mem _ hb _ hc
  have haa : J.qinner a a = 1 := hR.qinner_self ha
  have hbb : J.qinner b' b' = 1 := hR.qinner_self hb'
  have hab' : J.qinner a b' = h := by
    rw [qinner_qsmul_right, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  have hba' : J.qinner b' a = star h := by rw [J.qinner_comm, hab']
  -- the frame `g₁ = √2 a + g₂`, `g₂ = √2 (ζ - 1)⁻¹ (a - b')`
  set w := ζ - 1
  have hw : normSq w = 2 - 2 * cosA := normSq_zeta_sub_one hv
  have hw0 : w ≠ 0 := fun e => by rw [e, _root_.map_zero] at hw; linarith [cosA_lt_one]
  set s2 : ℍ := ((Real.sqrt 2 : ℝ) : ℍ)
  have hs2c : ∀ q : ℍ, s2 * q = q * s2 := fun q => Quaternion.coe_commutes _ q
  have hs2 : isq * s2 = 1 := by
    rw [isq, ← Quaternion.coe_mul, inv_mul_cancel₀ (by positivity), Quaternion.coe_one]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set d := s2 * w⁻¹
  set g₂ := J.qsmul d (a - b')
  set g₁ := J.qsmul s2 a + g₂
  have hamb : J.qinner (a - b') (a - b') = ((1 - cosA : ℝ) : ℍ) := by
    rw [qinner_sub_left, qinner_sub_right, qinner_sub_right, haa, hbb, hab', hba']
    ext <;> simp [h, hζ, zeta, cv, qI] <;> subst hr <;> ring
  have h22 : J.qinner g₂ g₂ = 1 := by
    rw [qinner_qsmul_left, qinner_qsmul_right, hamb, mul_assoc, Quaternion.coe_commutes _ (star d),
      ← mul_assoc, Quaternion.self_mul_star, ← Quaternion.coe_mul, normSq.map_mul, map_inv₀,
      Quaternion.normSq_coe, hw, Real.sq_sqrt (by norm_num), ← Quaternion.coe_one]
    have : 1 - cosA ≠ 0 := by linarith [cosA_lt_one]
    congr 1; field_simp
  have ha2 : J.qinner a g₂ = -((Real.sqrt 2 * r : ℝ) : ℍ) := by
    have e : (1 : ℍ) - h = -((r : ℍ) * w) := by
      ext <;> simp [h, w, hζ, zeta, cv, qI]
      subst hr; ring
    rw [qinner_qsmul_right, qinner_sub_right, haa, hab', e, mul_neg, mul_assoc, ← mul_assoc w⁻¹, ← Quaternion.coe_commutes r w⁻¹, mul_assoc,
      inv_mul_cancel₀ hw0, mul_one, Quaternion.coe_mul]
  have h2a : J.qinner g₂ a = -((Real.sqrt 2 * r : ℝ) : ℍ) := by
    rw [J.qinner_comm, ha2, star_neg, Quaternion.star_coe]
  have h12 : J.qinner g₁ g₂ = 0 := by
    rw [qinner_add_left, qinner_qsmul_left, ha2, h22, Quaternion.star_coe]
    ext <;> simp
    subst hr; linear_combination (-1 / 2 : ℝ) * hsq
  have h21 : J.qinner g₂ g₁ = 0 := qinner_ba h12
  have h11 : J.qinner g₁ g₁ = 1 := by
    simp only [g₁, qinner_add_left, qinner_add_right, qinner_qsmul_left, qinner_qsmul_right, haa,
      ha2, h2a, h22, s2, Quaternion.star_coe]
    ext <;> simp
    subst hr; ring
  -- the two roots
  have hf0 : fw J g₁ g₂ 1 = a := by
    rw [fw, one_qsmul, add_sub_cancel_right, ← mul_qsmul, hs2, one_qsmul]
  have hf1 : fw J g₁ g₂ ζ = b' := by
    have hcoef : isq * (d - ζ * d) = -1 := by
      rw [show d - ζ * d = -(w * d) by simp only [w]; noncomm_ring]
      simp only [d]
      rw [← mul_assoc w, ← hs2c w, mul_assoc, mul_inv_cancel₀ hw0, mul_one, mul_neg, hs2]
    calc fw J g₁ g₂ ζ = J.qsmul (isq * s2) a + J.qsmul (isq * (d - ζ * d)) (a - b') := by
          simp only [fw, g₁, g₂, qsmul_add, qsmul_sub, ← mul_qsmul, sub_qsmul, mul_sub]; abel
      _ = b' := by rw [hs2, hcoef, one_qsmul, neg_qsmul, one_qsmul]; abel
  have hall := fw_all hR hv h11 h22 h12 (by rw [hf0]; exact ha) (by rw [hf1]; exact hb')
  refine ⟨![g₁, g₂], fun i j => ?_, fun i j hij n => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [h11, h12, h21, h22]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (hall n).1
    · exact (hall n).2
    · exact absurd rfl hij

/-! ### A root and a `μ₅`-plane -/

theorem re_mul_comm' (x y : ℍ) : (x * y).re = (y * x).re := by simp; ring

theorem normSq_add_eq (x y : ℍ) : normSq (x + y) = normSq x + normSq y + 2 * (x * star y).re := by
  simp only [normSq_def']; simp; ring

theorem re_cv_mul (r t : ℝ) (w : ℍ) : (cv v r t * w).re = r * w.re + t * (v * w).re := by
  simp [cv]; ring

/-- The squared angle of `x` with `(g₁ - u g₂)/√2` in terms of `p = ⟨g₁, x⟩`, `q = ⟨g₂, x⟩`. -/
theorem normSq_qinner_fw (g₁ g₂ : V) (u : ℍ) (x : V) :
    normSq (J.qinner (fw J g₁ g₂ u) x) =
      (normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) * normSq u) / 2 -
        (J.qinner g₁ x * u * star (J.qinner g₂ x)).re := by
  rw [qinner_fw_left, normSq.map_mul, normSq_sub_eq, normSq.map_mul, normSq_star, normSq_isq]
  have : (star (J.qinner g₁ x) * (J.qinner g₂ x * star u)).re =
      (J.qinner g₁ x * u * star (J.qinner g₂ x)).re := by simp; ring
  rw [this]; ring

/-- The squared angle of `x` with `(g₁ - (c + s v) g₂)/√2`. -/
theorem normSq_qinner_fw_cv (hv : IsPureUnit v) (g₁ g₂ : V) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (x : V) :
    normSq (J.qinner (fw J g₁ g₂ (cv v c s)) x) =
      (normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x)) / 2 -
        c * (J.qinner g₁ x * star (J.qinner g₂ x)).re -
          s * (J.qinner g₁ x * v * star (J.qinner g₂ x)).re := by
  rw [normSq_qinner_fw, normSq_cv hv, hcs]
  have : (J.qinner g₁ x * cv v c s * star (J.qinner g₂ x)).re =
      c * (J.qinner g₁ x * star (J.qinner g₂ x)).re +
        s * (J.qinner g₁ x * v * star (J.qinner g₂ x)).re := by simp [cv]; ring
  rw [this]; ring

theorem star_eq_neg_of_re_eq_zero {w : ℍ} (h : w.re = 0) : star w = -w := by
  ext <;> simp [h]

/-- The quaternion identity behind the exclusion of `|p|² + |q|² = (3 - √5)/4`. -/
theorem normSq_refl_key (hv : IsPureUnit v) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (p q : ℍ)
    (hα : (p * star q).re = 0) (hβ : (p * v * star q).re = 0) :
    normSq (((1 / 2 : ℝ) : ℍ) * (1 + cv v c (-s)) - (star p - star q) * (p - q * cv v c (-s))) =
      1 / 2 + c / 2 - (normSq p + normSq q) - c * (normSq p + normSq q) +
        (normSq p + normSq q) ^ 2 := by
  set w := star p * q
  have hwre : w.re = 0 := by rw [re_mul_comm', ← Quaternion.re_star, star_mul, star_star]; exact hα
  have hws : star q * p = -w := by
    rw [show star q * p = star w by simp [w, star_mul], star_eq_neg_of_re_eq_zero hwre]
  have hvw : (v * w).re = 0 := by
    have : (v * w).re = -(p * v * star q).re := by simp [w, hv.re_eq]; ring
    rw [this, hβ, neg_zero]
  set z := cv v c (-s) with hz
  have e1 : (star p - star q) * (p - q * z) =
      ((normSq p : ℝ) : ℍ) - w * z + w + ((normSq q : ℝ) : ℍ) * z := by
    rw [sub_mul, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, Quaternion.star_mul_self,
      Quaternion.star_mul_self, hws, show star p * q * z = w * z from rfl]
    abel
  have e2 : ((1 / 2 : ℝ) : ℍ) * (1 + z) - (star p - star q) * (p - q * z) =
      cv v ((1 + c) / 2 - normSq p - normSq q * c) (-s / 2 + normSq q * s) +
        w * cv v (c - 1) (-s) := by
    rw [e1, hz]
    ext <;> simp only [cv, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_mul,
      Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
      Quaternion.imI_add, Quaternion.imI_sub, Quaternion.imI_mul, Quaternion.imJ_add,
      Quaternion.imJ_sub, Quaternion.imJ_mul, Quaternion.imK_add, Quaternion.imK_sub,
      Quaternion.imK_mul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one] <;> ring
  rw [e2, normSq_add_eq, normSq_cv hv, normSq.map_mul, normSq_cv hv, star_mul, star_cv hv,
    star_eq_neg_of_re_eq_zero hwre, mul_neg, neg_neg, mul_neg, ← mul_assoc (cv v _ _) (cv v _ _) w,
    cv_mul hv, Quaternion.re_neg,
    re_cv_mul, hwre, hvw]
  have hw : normSq w = normSq p * normSq q := by rw [normSq.map_mul, normSq_star]
  rw [hw]
  linear_combination ((normSq q - 1 / 2) ^ 2 + normSq p * normSq q) * hcs

theorem two_isq_mul_mul_isq (a b : ℍ) : 2 * (isq * a) * (b * isq) = a * b := by
  rw [show 2 * (isq * a) * (b * isq) = 2 * isq * (a * b * isq) by noncomm_ring,
    ← isq_comm (a * b), ← mul_assoc, two_isq_isq', one_mul]

/-- **No root at `|p|² + |q|² = (3 - √5)/4`.** If the coordinates `p, q` of a root with respect
to a `μ₅`-plane satisfy `Re(p q̄) = Re(p v q̄) = 0`, then `|p|² + |q|² ≠ (3 - √5)/4`: otherwise the
reflection in `x` maps `(g₁ - g₂)/√2` to a root at the squared angle `(4 - √5)/4` with
`(g₁ - ζ g₂)/√2`. -/
theorem false_of_two_gm (hR : IsRootSystem J R) (hv : IsPureUnit v) {g₁ g₂ : V}
    (h11 : J.qinner g₁ g₁ = 1) (h22 : J.qinner g₂ g₂ = 1) (h12 : J.qinner g₁ g₂ = 0)
    (h0 : fw J g₁ g₂ 1 ∈ R) (h1 : fw J g₁ g₂ (zeta v) ∈ R) {x : V} (hx : x ∈ R)
    (hα : (J.qinner g₁ x * star (J.qinner g₂ x)).re = 0)
    (hβ : (J.qinner g₁ x * v * star (J.qinner g₂ x)).re = 0)
    (hm : normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) = (3 - Real.sqrt 5) / 4) : False := by
  have h21 : J.qinner g₂ g₁ = 0 := qinner_ba h12
  set p := J.qinner g₁ x
  set q := J.qinner g₂ x
  have hT : J.qinner (fw J g₁ g₂ (zeta v)) (qrefl J x (fw J g₁ g₂ 1)) =
      ((1 / 2 : ℝ) : ℍ) * (1 + cv v cosA (-sinA)) -
        (star p - star q) * (p - q * cv v cosA (-sinA)) := by
    rw [qinner_qrefl, J.qinner_comm (fw J g₁ g₂ 1) x, qinner_fw_left, qinner_fw_left,
      qinner_fw_left]
    simp only [star_mul, star_isq, star_one, mul_one, star_sub]
    rw [two_isq_mul_mul_isq, star_zeta hv]
    simp only [fw, qinner_qsmul_right, qinner_sub_right, one_qsmul, h11, h12, h21, h22]
    rw [show (isq * (1 - 0) - isq * (0 - 1) * cv v cosA (-sinA)) * isq =
        isq * isq * (1 + cv v cosA (-sinA)) by
      rw [show isq * (1 - 0) - isq * (0 - 1) * cv v cosA (-sinA) =
        isq * (1 + cv v cosA (-sinA)) by noncomm_ring, mul_assoc, ← isq_comm]
      noncomm_ring, isq_mul_isq]
  have hcs : cosA ^ 2 + sinA ^ 2 = 1 := cosA_sq_add_sinA_sq
  have key := normSq_refl_key hv hcs p q hα hβ
  rw [← hT, hm] at key
  have ha := hR.angle _ h1 _ (hR.qrefl_mem _ hx _ h0)
  rw [key] at ha
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases ha with h | h | h | h | h <;> rw [cosA] at h <;> nlinarith

theorem sinA_pos : 0 < sinA := Real.sqrt_pos.mpr (by positivity)

/-- **A root and a `μ₅`-plane.** Let `fᵢ, fⱼ` be two vectors of a `μ₅`-frame, let `x` be a root,
and suppose that no two roots have the squared angle `1/2`. Then the coordinates `p = ⟨fᵢ, x⟩`,
`q = ⟨fⱼ, x⟩` satisfy `|p|² + |q|² ∈ {0, 1/2, 1, (5 ± √5)/10}`. If it is `1/2`, then
`Re(p q̄) = Re(p v q̄) = 0`; if it is `1`, then `x` is a unit multiple of a root
`(fᵢ - ζⁿ fⱼ)/√2`. -/
theorem IsFFrame.pair (hR : IsRootSystem J R) (hv : IsPureUnit v)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {k : ℕ} {f : Fin k → V}
    (hf : IsFFrame J R v f) {i j : Fin k} (hij : i ≠ j) {x : V} (hx : x ∈ R) :
    normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) = 0 ∨
    (normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) = 1 / 2 ∧
      (J.qinner (f i) x * star (J.qinner (f j) x)).re = 0 ∧
      (J.qinner (f i) x * v * star (J.qinner (f j) x)).re = 0) ∨
    (normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) = 1 ∧
      ∃ n : ℕ, normSq (J.qinner (fw J (f i) (f j) (zeta v ^ n)) x) = 1) ∨
    normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) = (5 - Real.sqrt 5) / 10 ∨
    normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) = (5 + Real.sqrt 5) / 10 := by
  set p := J.qinner (f i) x
  set q := J.qinner (f j) x
  set m := normSq p + normSq q
  set α := (p * star q).re
  set β := (p * v * star q).re
  set Q : ℕ → ℝ := fun n => normSq (J.qinner (fw J (f i) (f j) (zeta v ^ n)) x) with hQ
  have hG : ∀ n, IsGAngle (Q n) := fun n =>
    isGAngle_of_isAngle (hR.angle _ (hf.diag i j hij n) _ hx) (hno _ (hf.diag i j hij n) _ hx)
  have hval : ∀ n c s, zeta v ^ n = cv v c s → Q n = m / 2 - c * α - s * β := by
    intro n c s e
    have hcs : c ^ 2 + s ^ 2 = 1 := by rw [← normSq_cv hv, ← e, normSq_zeta_pow hv]
    simp only [hQ]; rw [e, normSq_qinner_fw_cv hv _ _ hcs]
  have q0 := hval 0 1 0 (by rw [pow_zero, cv_one_zero])
  have q1 := hval 1 cosA sinA (by rw [pow_one, zeta])
  have q4 := hval 4 cosA (-sinA) (zeta_pow_four hv)
  have q2 := hval 2 _ _ (zeta_sq hv)
  have q3 := hval 3 _ _ (zeta_pow_three hv)
  have hm1 : m ≤ 1 := by
    have h1 := sum_normSq_le hf.orth x
    have h2 := sum_two_le (m := fun l => normSq (J.qinner (f l) x)) (fun _ => normSq_nonneg) hij
    rw [hR.norm_eq x hx, one_pow] at h1
    exact h2.trans h1
  have h5 := sqrt5_sq
  have hsum : Q 0 + Q 1 + Q 4 + Q 2 + Q 3 = 5 * m / 2 := by
    rw [q0, q1, q4, q2, q3, cosA]; ring
  rcases five_cases (hG 0) (hG 1) (hG 4) (hG 2) (hG 3)
    (by rw [q1, q4, q2, q3, cosA]; ring)
    (by rw [q0, q1, q4, q2, q3, cosA]; linear_combination (α / 4) * h5)
    (by rw [hsum]; linarith) with h | ⟨e1, e2, e3, e4, h⟩ | ⟨hs, h⟩ | ⟨hs, -⟩
  · left; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  · have hβ : β = 0 := by
      have : 2 * sinA * β = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith [sinA_pos]
      · exact h'
    have hα : α = 0 := by
      have : (1 - cosA) * α = 0 := by rw [q0, q1, hβ] at e1; linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith [cosA_lt_one]
      · exact h'
    have hm : m = 2 * Q 0 := by linarith
    rcases h with h | h
    · right; left; exact ⟨by rw [hm, h]; norm_num, hα, hβ⟩
    · exfalso
      exact false_of_two_gm hR hv (hf.qinner_self i) (hf.qinner_self j) (hf.qinner_ne hij)
        (by simpa using hf.diag i j hij 0) (by simpa using hf.diag i j hij 1) hx hα hβ
        (show m = _ by rw [hm, h]; ring)
  · right; right; left
    refine ⟨by linarith, ?_⟩
    rcases h with h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨4, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · right; right; right
    rcases hs with hs | hs
    · left; linarith
    · right; linarith

end SymplecticReflectionGroup
