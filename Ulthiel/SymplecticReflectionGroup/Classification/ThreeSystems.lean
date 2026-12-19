/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionicInner

/-!
# Quaternionic `3`-systems

Let `J` be a quaternionic structure on `V`, and write `⟨a, v⟩` for the quaternionic inner product.
For a unit vector `a`, the reflection of order two in the quaternionic line of `a` is
`r_a v = v - 2 ⟨a, v⟩ • a` (`SymplecticReflectionGroup.qrefl`). A *quaternionic `3`-system* is a
set `R` of unit vectors, closed under multiplication by unit quaternions and under the reflections
`r_a` for `a ∈ R`, such that `|⟨a, b⟩|² ∈ {0, 1/4, 1}` for `a, b ∈ R`
(`SymplecticReflectionGroup.IsThreeSystem`). These are the quaternionic analogues of the
`3`-systems of [LT, Definition 7.6]: two reflections in `R` commute or generate a group of order
`6`.

Used for the case of angles in `{0, 1/4, 1}` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which leads to the systems `S₁` and
`U`. The arguments are our own.

## Local normalization

Fix `a ∈ R`. Every line of `R` with angle `1/4` to `a` has a unique unit vector `b` with
`⟨a, b⟩ = -1/2`; let `B` be the set of these vectors. For `b, c ∈ B` the quaternion
`t = 2 ⟨b, c⟩` is the product of the inner products around the triangle `a, b, c` of the
corresponding roots of norm `2`. Since `r_a c ∈ R`, it is `0`, `±1`, `2` or a unit quaternion
with real part `1/2`, a primitive sixth root of unity
(`SymplecticReflectionGroup.IsThreeSystem.tval`).
The value `t = 2` occurs only for `c = b`, the value `t = -1` only for the partner `c = -a - b`,
and for `t = 1` the reflection in `c - b` fixes `a`, maps `b` to `c` and preserves all values `t`.

## Commuting values

If at every `b ∈ B` the values `2 ⟨b, c⟩`, `c ∈ B`, commute with each other, then all values
commute (`SymplecticReflectionGroup.IsThreeSystem.commute_of_local`). The proof distinguishes the
value `2 ⟨b, d⟩`: transport along `t = 1`, the partner for `t ∈ {0, -1}`, and for a sixth root of
unity the fact that commuting with a non-real quaternion is transitive.

## The configuration

If two values at `b` do not commute, then there are `c, d ∈ B` with `2 ⟨c, d⟩ = 0` whose values at
`b` are non-commuting sixth roots of unity `s₁, s₂` with `Re (s̄₁ s₂) = 0`
(`SymplecticReflectionGroup.IsThreeSystem.hasConfig`,
`SymplecticReflectionGroup.IsThreeSystem.config_normal`). The tool is the vector
`X(P, Q) = t̄ • P - t̄² • Q` with `t = 2 ⟨P, Q⟩`, which spans the line of `r_P Q` and again lies
in `B` (`SymplecticReflectionGroup.IsThreeSystem.xvec`). If `2 ⟨c, d⟩` were a sixth root of unity,
then the values of `X(b, d)`, `X(b, -a - d)` and `X(b, c)` would force the imaginary parts of the
three values to be pairwise orthogonal, and then the norm of one of them contradicts the Gram
determinant (`SymplecticReflectionGroup.triangle`).

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- The reflection `r_a v = v - 2 ⟨a, v⟩ • a` of order two in the quaternionic line of a unit
vector `a`. -/
noncomputable def qrefl (J : QuaternionicStructure V) (a v : V) : V :=
  v - J.qsmul (2 * J.qinner a v) a

theorem qinner_qrefl (a b v : V) :
    J.qinner b (qrefl J a v) = J.qinner b v - 2 * J.qinner a v * J.qinner b a := by
  rw [qrefl, qinner_sub_right, qinner_qsmul_right]

/-- A *quaternionic `3`-system*. -/
structure IsThreeSystem (J : QuaternionicStructure V) (R : Set V) : Prop where
  norm_eq : ∀ a ∈ R, ‖a‖ = 1
  qsmul_mem : ∀ a ∈ R, ∀ q : ℍ, normSq q = 1 → J.qsmul q a ∈ R
  qrefl_mem : ∀ a ∈ R, ∀ b ∈ R, qrefl J a b ∈ R
  angle : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) = 0 ∨ normSq (J.qinner a b) = 1 / 4 ∨
    normSq (J.qinner a b) = 1

theorem qinner_self_of_norm {a : V} (ha : ‖a‖ = 1) : J.qinner a a = 1 := by
  rw [qinner_self, ha]; simp

/-- Equality in the Cauchy–Schwarz inequality: unit vectors `b`, `c` with `|⟨b, c⟩| = 1` satisfy
`c = ⟨b, c⟩ • b`. -/
theorem eq_qsmul_of_normSq {b c : V} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : normSq (J.qinner b c) = 1) : c = J.qsmul (J.qinner b c) b := by
  set s := J.qinner b c
  set w := c - J.qsmul s b
  have hw : J.qinner w w = 0 := by
    simp only [w, qinner_sub_left, qinner_sub_right, qinner_qsmul_left, qinner_qsmul_right,
      qinner_self_of_norm hb, qinner_self_of_norm hc]
    rw [J.qinner_comm b c]
    rw [show J.qinner b c = s from rfl, one_mul, sub_self, mul_zero, sub_zero, self_mul_star, h]
    simp
  have : ‖w‖ ^ 2 = 0 := by
    have h2 := congrArg (·.re) hw
    simp only [qinner_self, Quaternion.re_coe] at h2
    simpa using h2
  have : w = 0 := by simpa using this
  exact sub_eq_zero.mp this

/-! ### Quaternion arithmetic -/

theorem normSq_two_mul (q : ℍ) : normSq (2 * q) = 4 * normSq q := by
  rw [map_mul, show (2 : ℍ) = ((2 : ℕ) : ℍ) by norm_cast, normSq_natCast]; norm_num

theorem two_mul_star (q : ℍ) : 2 * star q = star (2 * q) := by
  rw [star_mul, star_ofNat]; exact (Commute.ofNat_left 2 (star q)).eq

theorem two_ne_zero_quat : (2 : ℍ) ≠ 0 := fun h => two_ne_zero (congrArg (·.re) h : (2 : ℝ) = 0)

theorem normSq_sub_one (x : ℍ) : normSq (x - 1) = normSq x - 2 * x.re + 1 := by
  simp only [normSq_def']; simp; ring

/-- A quaternion of norm `1` with real part `1` or `-1` is `1` or `-1`. -/
theorem eq_of_normSq_of_re {x : ℍ} (h : normSq x = 1) {r : ℝ} (hr : x.re = r) (hr2 : r ^ 2 = 1) :
    x = (r : ℍ) := by
  rw [normSq_def'] at h
  change x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 at h
  rw [hr] at h
  have h1 : x.imI = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imJ = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imK = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  ext <;> simp [hr, h1, h2, h3]

/-- Two quaternions commute if and only if their imaginary parts are parallel. -/
theorem commute_iff (x q : ℍ) : Commute x q ↔
    x.imJ * q.imK = x.imK * q.imJ ∧ x.imK * q.imI = x.imI * q.imK ∧
      x.imI * q.imJ = x.imJ * q.imI := by
  rw [Commute, SemiconjBy, Quaternion.ext_iff]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  constructor
  · rintro ⟨-, h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by ring, by linarith, by linarith, by linarith⟩

private theorem cross_core {xI xJ xK yI yJ yK qI qJ qK : ℝ} (hq : qI ≠ 0)
    (x2 : xK * qI = xI * qK) (x3 : xI * qJ = xJ * qI) (y2 : yK * qI = yI * qK)
    (y3 : yI * qJ = yJ * qI) :
    xJ * yK = xK * yJ ∧ xK * yI = xI * yK ∧ xI * yJ = xJ * yI := by
  refine ⟨mul_right_cancel₀ (pow_ne_zero 2 hq) ?_, mul_right_cancel₀ hq ?_,
    mul_right_cancel₀ hq ?_⟩
  · linear_combination (xJ * qI) * y2 - (yI * qK) * x3 - (yJ * qI) * x2 + (xI * qK) * y3
  · linear_combination yI * x2 - xI * y2
  · linear_combination yI * x3 - xI * y3

/-- Commuting with a non-real quaternion is transitive. -/
theorem commute_trans {x y q : ℍ} (hq : q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0) (hx : Commute x q)
    (hy : Commute y q) : Commute x y := by
  rw [commute_iff] at hx hy ⊢
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  rcases hq with h | h | h
  · exact cross_core h x2 x3 y2 y3
  · obtain ⟨c1, c2, c3⟩ := cross_core h x3 x1 y3 y1
    exact ⟨c3, c1, c2⟩
  · obtain ⟨c1, c2, c3⟩ := cross_core h x1 x2 y1 y2
    exact ⟨c2, c3, c1⟩

theorem commute_of_commute_star {x q : ℍ} (h : Commute x (star q)) : Commute x q := by
  have e : q = ((2 * q.re : ℝ) : ℍ) - star q := by rw [← Quaternion.self_add_star']; abel
  rw [e]; exact (Quaternion.coe_commute _ _).symm.sub_right h

/-- A quaternion with real part `1/2` and norm `1` is not real. -/
theorem im_ne_zero_of_re {q : ℍ} (h1 : q.re = 1 / 2) (h2 : normSq q = 1) :
    q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
  by_contra h
  push Not at h
  rw [normSq_def'] at h2
  change q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 at h2
  rw [h1, h.1, h.2.1, h.2.2] at h2
  norm_num at h2

/-! ### Sixth roots of unity -/

/-- A quaternion with real part `1/2` and norm `1`, that is, a primitive sixth root of unity. -/
def IsSixth (q : ℍ) : Prop := q.re = 1 / 2 ∧ normSq q = 1

theorem re_mul_comm (x y : ℍ) : (x * y).re = (y * x).re := by
  simp only [Quaternion.re_mul]; ring

theorem star_mul_self_of_normSq {q : ℍ} (h : normSq q = 1) : star q * q = 1 := by
  rw [star_mul_self, h]; simp

theorem mul_star_self_of_normSq {q : ℍ} (h : normSq q = 1) : q * star q = 1 := by
  rw [self_mul_star, h]; simp

theorem IsSixth.add_star {q : ℍ} (h : IsSixth q) : q + star q = 1 := by
  rw [Quaternion.self_add_star', h.1]; norm_num

theorem IsSixth.mul_self {q : ℍ} (h : IsSixth q) : q * q = q - 1 := by
  have e : star q = 1 - q := by rw [← h.add_star]; abel
  have := mul_star_self_of_normSq h.2
  rw [e, mul_sub, mul_one] at this
  rw [← this]; abel

theorem IsSixth.star {q : ℍ} (h : IsSixth q) : IsSixth (star q) :=
  ⟨by rw [Quaternion.re_star, h.1], by rw [Quaternion.normSq_star, h.2]⟩

theorem IsSixth.star' {q : ℍ} (h : IsSixth (Star.star q)) : IsSixth q := by
  simpa using h.star

/-- Three pairwise orthogonal vectors of squared length `3/4` in `ℝ³` have determinant
`± 3√3/8`: the square of the determinant is the Gram determinant. -/
theorem det_sq_of_orthogonal {a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ}
    (hn1 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 3 / 4) (hn2 : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 3 / 4)
    (hn3 : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 3 / 4) (hp12 : a1 * b1 + a2 * b2 + a3 * b3 = 0)
    (hp13 : a1 * c1 + a2 * c2 + a3 * c3 = 0) (hp23 : b1 * c1 + b2 * c2 + b3 * c3 = 0) :
    (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) ^ 2 =
      27 / 64 := by
  have key : (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) ^ 2 =
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) +
        2 * (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * c1 + a2 * c2 + a3 * c3) *
          (b1 * c1 + b2 * c2 + b3 * c3) -
        (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 * c1 + b2 * c2 + b3 * c3) ^ 2 -
        (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) * (a1 * c1 + a2 * c2 + a3 * c3) ^ 2 -
        (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) * (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 := by ring
  rw [key, hn1, hn2, hn3, hp12, hp13, hp23]; norm_num

/-- Three sixth roots `s₁, s₂, s₃` for which the three values below are sixth roots as well do
not exist. -/
theorem triangle {s1 s2 s3 : ℍ} (h1 : IsSixth s1) (h2 : IsSixth s2) (h3 : IsSixth s3)
    (hu : IsSixth (s1 * s2 - star s3 * (s2 * s2)))
    (hu' : IsSixth (s1 * (1 - s2) - (-(-1) - star s3) * ((1 - s2) * (1 - s2))))
    (hw : IsSixth (s2 * s1 - s3 * (s1 * s1))) : False := by
  have e : (1 - s2) * (1 - s2) = -s2 := by
    rw [show (1 - s2) * (1 - s2) = 1 - 2 * s2 + s2 * s2 by noncomm_ring, h2.mul_self]; noncomm_ring
  rw [h2.mul_self] at hu
  rw [e] at hu'
  rw [h1.mul_self] at hw
  obtain ⟨r1, a1, a2, a3⟩ := s1
  obtain ⟨r2, b1, b2, b3⟩ := s2
  obtain ⟨r3, c1, c2, c3⟩ := s3
  obtain ⟨e1, n1⟩ := h1
  obtain ⟨e2, n2⟩ := h2
  obtain ⟨e3, n3⟩ := h3
  change r1 = 1 / 2 at e1
  change r2 = 1 / 2 at e2
  change r3 = 1 / 2 at e3
  subst e1 e2 e3
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hu'1, -⟩ := hu'
  obtain ⟨hw1, -⟩ := hw
  simp only [normSq_def', Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one] at n1 n2 n3 hu1 hu2 hu'1 hw1
  -- the imaginary parts have squared length `3/4` and are pairwise orthogonal
  have hn1 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 3 / 4 := by linarith
  have hn2 : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 3 / 4 := by linarith
  have hn3 : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 3 / 4 := by linarith
  have hp12 : a1 * b1 + a2 * b2 + a3 * b3 = 0 := by
    linear_combination (1 / 2) * hu'1 - (1 / 2) * hu1
  have hp23 : b1 * c1 + b2 * c2 + b3 * c3 = 0 := by
    linear_combination -(1 / 2) * hu'1 - (1 / 2) * hu1
  have hp13 : a1 * c1 + a2 * c2 + a3 * c3 = 0 := by
    linear_combination hw1 + (1 / 2) * hu'1 - (1 / 2) * hu1
  -- the norm of `u` determines the determinant of the imaginary parts: it is `3/8`
  have hD : a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1) =
      3 / 8 := by
    linear_combination (-1 / 2) * hu2 + (1 / 2) * ((b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + 1 / 4) * hn1 +
      (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 3 / 4 + 2 * (a1 * c1 + a2 * c2 + a3 * c3)) * hn2 + hn3 +
      hp13 - hp12 - hp23)
  -- but its square is the Gram determinant `27/64`
  have hG := det_sq_of_orthogonal hn1 hn2 hn3 hp12 hp13 hp23
  rw [hD] at hG
  norm_num at hG

theorem commute_star_self (q : ℍ) : Commute q (star q) := by
  have e : star q = ((2 * q.re : ℝ) : ℍ) - q := by rw [← Quaternion.self_add_star']; abel
  rw [e]; exact (Quaternion.coe_commute _ _).symm.sub_right (Commute.refl q)

theorem normSq_sub_eq (x y : ℍ) : normSq (x - y) = normSq x + normSq y - 2 * (star x * y).re := by
  simp only [normSq_def', Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  simp; ring

/-- The unit vectors `b ∈ R` with `2 ⟨a, b⟩ = -1`; they represent the lines of `R` with angle
`1/4` to `a`. -/
def nbr (J : QuaternionicStructure V) (R : Set V) (a : V) : Set V :=
  {b | b ∈ R ∧ 2 * J.qinner a b = -1}

theorem qinner_swap_of_mem_nbr {R : Set V} {a b : V} (hb : b ∈ nbr J R a) :
    2 * J.qinner b a = -1 := by
  rw [J.qinner_comm, two_mul_star, hb.2, star_neg, star_one]

/-- The vector `X(P, Q) = t̄ • P - t̄² • Q` with `t = 2 ⟨P, Q⟩`. -/
noncomputable def xv (J : QuaternionicStructure V) (P Q : V) : V :=
  J.qsmul (star (2 * J.qinner P Q)) P -
    J.qsmul (star (2 * J.qinner P Q) * star (2 * J.qinner P Q)) Q

namespace IsThreeSystem

variable {R : Set V} (hR : IsThreeSystem J R)
include hR

theorem angle_two {a b : V} (ha : a ∈ R) (hb : b ∈ R) :
    normSq (2 * J.qinner a b) = 0 ∨ normSq (2 * J.qinner a b) = 1 ∨
      normSq (2 * J.qinner a b) = 4 := by
  rw [normSq_two_mul]
  rcases hR.angle a ha b hb with h | h | h <;> rw [h] <;> norm_num

/-- **The values `t = 2 ⟨b, c⟩`.** -/
theorem tval {a b c : V} (ha : a ∈ R) (hb : b ∈ nbr J R a) (hc : c ∈ nbr J R a) :
    2 * J.qinner b c = 0 ∨ 2 * J.qinner b c = 1 ∨ 2 * J.qinner b c = -1 ∨
      2 * J.qinner b c = 2 ∨ ((2 * J.qinner b c).re = 1 / 2 ∧ normSq (2 * J.qinner b c) = 1) := by
  have h1 := hR.angle_two hb.1 hc.1
  have h2 := hR.angle_two hb.1 (hR.qrefl_mem a ha c hc.1)
  have e : 2 * J.qinner b (qrefl J a c) = 2 * J.qinner b c - 1 := by
    rw [qinner_qrefl, mul_sub, show (2 : ℍ) * (2 * J.qinner a c * J.qinner b a) =
      (2 * J.qinner a c) * (2 * J.qinner b a) by noncomm_ring, hc.2, qinner_swap_of_mem_nbr hb]
    norm_num
  rw [e, normSq_sub_one] at h2
  have hcs : normSq (2 * J.qinner b c) = 4 → 2 * J.qinner b c = 2 := by
    intro h
    rw [normSq_two_mul] at h
    have heq := eq_qsmul_of_normSq (hR.norm_eq b hb.1) (hR.norm_eq c hc.1) (by linarith)
    have h' := hc.2
    rw [heq, qinner_qsmul_right, show (2 : ℍ) * (J.qinner b c * J.qinner a b) =
      J.qinner b c * (2 * J.qinner a b) by noncomm_ring, hb.2, mul_neg_one, neg_inj] at h'
    rw [h']; norm_num
  set t := 2 * J.qinner b c
  rcases h1 with h | h | h
  · left; exact normSq_eq_zero.mp h
  · rcases h2 with h' | h' | h'
    · right; left
      have := eq_of_normSq_of_re h (r := 1) (by linarith) (by norm_num); simpa using this
    · right; right; right; right; exact ⟨by linarith, h⟩
    · right; right; left
      have := eq_of_normSq_of_re h (r := -1) (by linarith) (by norm_num); simpa using this
  · right; right; right; left; exact hcs h


/-- The partner `-a - b` of `b`: the other line of the plane of `a` and `b`. -/
theorem neg_sub_mem_nbr {a b : V} (ha : a ∈ R) (hb : b ∈ nbr J R a) : -a - b ∈ nbr J R a := by
  refine ⟨?_, ?_⟩
  · have h := hR.qsmul_mem _ (hR.qrefl_mem a ha b hb.1) (-1) (by simp)
    have e : J.qsmul (-1) (qrefl J a b) = -a - b := by
      rw [qrefl, hb.2, neg_qsmul, one_qsmul, neg_qsmul, one_qsmul]; abel
    rwa [e] at h
  · rw [qinner_sub_right, qinner_neg_right, qinner_self_of_norm (hR.norm_eq a ha), mul_sub, hb.2]
    norm_num

omit hR in
theorem two_qinner_neg_sub (a b c : V) :
    2 * J.qinner (-a - b) c = -(2 * J.qinner a c) - 2 * J.qinner b c := by
  rw [qinner_sub_left, qinner_neg_left]; noncomm_ring

/-- `t = 2` only for `c = b`. -/
theorem eq_of_tval_eq_two {a b c : V} (hb : b ∈ nbr J R a) (hc : c ∈ nbr J R a)
    (h : 2 * J.qinner b c = 2) : c = b := by
  have hs : J.qinner b c = 1 := by
    have := congrArg (fun x : ℍ => (2 : ℍ)⁻¹ * x) h
    simpa [← mul_assoc, inv_mul_cancel₀ two_ne_zero_quat] using this
  have := eq_qsmul_of_normSq (hR.norm_eq b hb.1) (hR.norm_eq c hc.1) (by rw [hs]; simp)
  rwa [hs, one_qsmul] at this

/-- `t = -1` only for the partner `c = -a - b`. -/
theorem eq_of_tval_eq_neg_one {a b c : V} (ha : a ∈ R) (hb : b ∈ nbr J R a)
    (hc : c ∈ nbr J R a) (h : 2 * J.qinner b c = -1) : c = -a - b := by
  refine hR.eq_of_tval_eq_two (hR.neg_sub_mem_nbr ha hb) hc ?_
  rw [two_qinner_neg_sub, hc.2, h]; norm_num

/-- Reflections preserve the quaternionic inner product. -/
theorem qinner_qrefl_qrefl {x : V} (hx : x ∈ R) (y z : V) :
    J.qinner (qrefl J x y) (qrefl J x z) = J.qinner y z := by
  have h1 := qinner_self_of_norm (J := J) (hR.norm_eq x hx)
  simp only [qrefl, qinner_sub_left, qinner_sub_right, qinner_qsmul_left, qinner_qsmul_right, h1]
  rw [← two_mul_star, ← J.qinner_comm]
  noncomm_ring


omit hR in
theorem two_qinner_swap (b c : V) : 2 * J.qinner c b = star (2 * J.qinner b c) := by
  rw [J.qinner_comm, two_mul_star]

/-- **Transport along `t = 1`.** If `2 ⟨b, c⟩ = 1`, then `x = c - b` is a root orthogonal to
`a`, and `r_x` maps `b` to `c` and `nbr a` to itself. -/
theorem transport {a b c : V} (hb : b ∈ nbr J R a) (hc : c ∈ nbr J R a)
    (h : 2 * J.qinner b c = 1) {y : V} (hy : y ∈ nbr J R a) :
    qrefl J (c - b) y ∈ nbr J R a ∧
      2 * J.qinner c (qrefl J (c - b) y) = 2 * J.qinner b y := by
  have hx : c - b ∈ R := by
    have := hR.qrefl_mem b hb.1 c hc.1
    rwa [qrefl, h, one_qsmul] at this
  have hax : 2 * J.qinner a (c - b) = 0 := by rw [qinner_sub_right, mul_sub, hc.2, hb.2]; simp
  refine ⟨⟨hR.qrefl_mem _ hx y hy.1, ?_⟩, ?_⟩
  · rw [qinner_qrefl, mul_sub, show (2 : ℍ) * (2 * J.qinner (c - b) y * J.qinner a (c - b)) =
      2 * J.qinner (c - b) y * (2 * J.qinner a (c - b)) by noncomm_ring, hax, hy.2]
    simp
  · have hxb : qrefl J (c - b) b = c := by
      have e : 2 * J.qinner (c - b) b = -1 := by
        rw [qinner_sub_left, mul_sub, two_qinner_swap, h,
          qinner_self_of_norm (hR.norm_eq b hb.1)]
        norm_num
      rw [qrefl, e, neg_qsmul, one_qsmul]; abel
    rw [show 2 * J.qinner c (qrefl J (c - b) y) =
      2 * J.qinner (qrefl J (c - b) b) (qrefl J (c - b) y) by rw [hxb], hR.qinner_qrefl_qrefl hx]

/-- **From local to global commutation.** If at every `b ∈ nbr a` the values `2 ⟨b, c⟩` commute
with each other, then all values `2 ⟨b, c⟩` with `b, c ∈ nbr a` commute. -/
theorem commute_of_local {a : V} (ha : a ∈ R)
    (hloc : ∀ b ∈ nbr J R a, ∀ c ∈ nbr J R a, ∀ d ∈ nbr J R a,
      Commute (2 * J.qinner b c) (2 * J.qinner b d))
    {b c d e : V} (hb : b ∈ nbr J R a) (hc : c ∈ nbr J R a) (hd : d ∈ nbr J R a)
    (he : e ∈ nbr J R a) : Commute (2 * J.qinner b c) (2 * J.qinner d e) := by
  rcases hR.tval ha hb hd with h | h | h | h | ⟨h1, h2⟩
  · -- `b ⊥ d`: pass through the partner `b' = -a - b`, which has `t = 1` with `d`
    have hb' := hR.neg_sub_mem_nbr ha hb
    have h' : 2 * J.qinner (-a - b) d = 1 := by rw [two_qinner_neg_sub, hd.2, h]; norm_num
    obtain ⟨hy, hyv⟩ := hR.transport hb' hd h' hc
    have := hloc d hd _ hy e he
    rw [hyv, two_qinner_neg_sub, hc.2] at this
    have e1 : 2 * J.qinner b c = 1 - (-(-1) - 2 * J.qinner b c) := by abel
    rw [e1]; exact (Commute.one_left _).sub_left this
  · obtain ⟨hy, hyv⟩ := hR.transport hb hd h hc
    have := hloc d hd _ hy e he
    rwa [hyv] at this
  · have hdb := hR.eq_of_tval_eq_neg_one ha hb hd h
    subst hdb
    rw [two_qinner_neg_sub, he.2]
    have := hloc b hb c hc e he
    have e1 : -(-1 : ℍ) - 2 * J.qinner b e = 1 - 2 * J.qinner b e := by norm_num
    rw [e1]; exact (Commute.one_right _).sub_right this
  · have hdb := hR.eq_of_tval_eq_two hb hd h
    rw [hdb]
    exact hloc b hb c hc e he
  · have hq := im_ne_zero_of_re h1 h2
    have hx := hloc b hb c hc d hd
    have hy := hloc d hd e he b hb
    rw [two_qinner_swap b d] at hy
    exact commute_trans hq hx (commute_of_commute_star hy)


/-! ### The reflected root `X(P, Q)` -/

omit hR in
/-- Real values commute with everything. -/
theorem commute_of_real {q : ℍ} (h : q = 0 ∨ q = 1 ∨ q = -1 ∨ q = 2) (x : ℍ) : Commute q x := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Commute.zero_left x
  · exact Commute.one_left x
  · exact (Commute.one_left x).neg_left
  · exact Commute.ofNat_left 2 x

/-- If `2 ⟨b, c⟩` does not commute with some quaternion, it is a sixth root of unity. -/
theorem isSixth_of_not_commute {a b c : V} (ha : a ∈ R) (hb : b ∈ nbr J R a)
    (hc : c ∈ nbr J R a) {x : ℍ} (h : ¬ Commute (2 * J.qinner b c) x) :
    IsSixth (2 * J.qinner b c) := by
  rcases hR.tval ha hb hc with h' | h' | h' | h' | h'
  · exact absurd (commute_of_real (Or.inl h') x) h
  · exact absurd (commute_of_real (Or.inr (Or.inl h')) x) h
  · exact absurd (commute_of_real (Or.inr (Or.inr (Or.inl h'))) x) h
  · exact absurd (commute_of_real (Or.inr (Or.inr (Or.inr h'))) x) h
  · exact h'

/-- **The reflected root.** For `P, Q ∈ nbr a` with `t = 2 ⟨P, Q⟩` a sixth root of unity, the
vector `X(P, Q) = t̄ • P - t̄² • Q` spans the line of `r_P Q`; it lies in `nbr a`,
`2 ⟨P, X⟩ = t̄` and `2 ⟨X, v⟩ = 2 ⟨P, v⟩ t - 2 ⟨Q, v⟩ t²`. -/
theorem xvec {a P Q : V} (hP : P ∈ nbr J R a) (hQ : Q ∈ nbr J R a)
    (ht : IsSixth (2 * J.qinner P Q)) :
    xv J P Q ∈ nbr J R a ∧ 2 * J.qinner P (xv J P Q) = star (2 * J.qinner P Q) ∧
      ∀ v, 2 * J.qinner (xv J P Q) v =
        2 * J.qinner P v * (2 * J.qinner P Q) -
          2 * J.qinner Q v * ((2 * J.qinner P Q) * (2 * J.qinner P Q)) := by
  unfold xv
  set t := 2 * J.qinner P Q with htdef
  have hts := ht.star
  have h1 : star t * t = 1 := star_mul_self_of_normSq ht.2
  have h2 : star t * star t = star t - 1 := hts.mul_self
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hm := hR.qsmul_mem _ (hR.qrefl_mem P hP.1 Q hQ.1) (-(star t * star t))
      (by rw [normSq_neg, map_mul, Quaternion.normSq_star, ht.2]; norm_num)
    have e : J.qsmul (-(star t * star t)) (qrefl J P Q) = J.qsmul (star t) P -
        J.qsmul (star t * star t) Q := by
      rw [qrefl, ← htdef, qsmul_sub, ← mul_qsmul, neg_mul, mul_assoc, h1, mul_one, neg_qsmul,
        neg_qsmul]
      abel
    rwa [e] at hm
  · rw [qinner_sub_right, qinner_qsmul_right, qinner_qsmul_right, mul_sub,
      show (2 : ℍ) * (star t * J.qinner a P) = star t * (2 * J.qinner a P) by noncomm_ring,
      show (2 : ℍ) * (star t * star t * J.qinner a Q) = star t * star t * (2 * J.qinner a Q) by
        noncomm_ring, hP.2, hQ.2, h2]
    noncomm_ring
  · rw [qinner_sub_right, qinner_qsmul_right, qinner_qsmul_right, mul_sub,
      qinner_self_of_norm (hR.norm_eq P hP.1),
      show (2 : ℍ) * (star t * star t * J.qinner P Q) = star t * star t * t by
        rw [htdef]; noncomm_ring, mul_assoc, h1]
    noncomm_ring
  · intro v
    rw [qinner_sub_left, qinner_qsmul_left, qinner_qsmul_left, star_star, star_mul, star_star]
    noncomm_ring


/-! ### Reduction to the configuration -/

omit hR in
theorem one_sub_commute {x y : ℍ} (h : ¬ Commute x y) : ¬ Commute (1 - x) y :=
  fun h' => h (by simpa using (Commute.one_left y).sub_left h')

omit hR in
theorem star_not_commute {x y : ℍ} (h : ¬ Commute x y) : ¬ Commute (star x) y :=
  fun h' => h (commute_of_commute_star h'.symm).symm

omit hR in
/-- `2 ⟨b, -a - c⟩ = 1 - 2 ⟨b, c⟩` for `b ∈ nbr a`. -/
theorem tval_partner {a b c : V} (hb : b ∈ nbr J R a) :
    2 * J.qinner b (-a - c) = 1 - 2 * J.qinner b c := by
  rw [qinner_sub_right, qinner_neg_right, mul_sub, mul_neg, qinner_swap_of_mem_nbr hb]
  norm_num

/-- The configuration at `b`: two neighbours `c ⊥ d` of `a` whose values at `b` do not
commute. -/
def HasConfig (J : QuaternionicStructure V) (R : Set V) (a b : V) : Prop :=
  ∃ c ∈ nbr J R a, ∃ d ∈ nbr J R a, ¬ Commute (2 * J.qinner b c) (2 * J.qinner b d) ∧
    2 * J.qinner c d = 0

/-- If the values of `c` and `d` at `b` do not commute, then `2 ⟨c, d⟩` is a sixth root of
unity, or there is a configuration at `b`. -/
theorem isSixth_or_config {a b c d : V} (ha : a ∈ R) (hb : b ∈ nbr J R a)
    (hc : c ∈ nbr J R a) (hd : d ∈ nbr J R a)
    (h : ¬ Commute (2 * J.qinner b c) (2 * J.qinner b d)) :
    IsSixth (2 * J.qinner c d) ∨ HasConfig J R a b := by
  rcases hR.tval ha hc hd with h' | h' | h' | h' | h'
  · exact Or.inr ⟨c, hc, d, hd, h, h'⟩
  · -- replace `c` by its partner
    refine Or.inr ⟨-a - c, hR.neg_sub_mem_nbr ha hc, d, hd, ?_, ?_⟩
    · rw [tval_partner hb]; exact one_sub_commute h
    · rw [two_qinner_neg_sub, hd.2, h']; norm_num
  · rw [hR.eq_of_tval_eq_neg_one ha hc hd h', tval_partner hb] at h
    exact absurd ((Commute.one_right _).sub_right (Commute.refl _)) h
  · rw [hR.eq_of_tval_eq_two hc hd h'] at h
    exact absurd (Commute.refl _) h
  · exact Or.inl h'


/-- **Configuration.** If two values at `b` do not commute, there is a configuration at `b`. -/
theorem hasConfig {a b c d : V} (ha : a ∈ R) (hb : b ∈ nbr J R a)
    (hc : c ∈ nbr J R a) (hd : d ∈ nbr J R a)
    (h : ¬ Commute (2 * J.qinner b c) (2 * J.qinner b d)) : HasConfig J R a b := by
  by_contra hno
  have six : ∀ {c d : V}, c ∈ nbr J R a → d ∈ nbr J R a →
      ¬ Commute (2 * J.qinner b c) (2 * J.qinner b d) → IsSixth (2 * J.qinner c d) :=
    fun hc hd h => (hR.isSixth_or_config ha hb hc hd h).resolve_right hno
  have hs : ¬ Commute (2 * J.qinner b d) (2 * J.qinner b c) := fun h' => h h'.symm
  have h1 := hR.isSixth_of_not_commute ha hb hc h
  have h2 := hR.isSixth_of_not_commute ha hb hd hs
  have h3 := six hc hd h
  -- the reflected roots `X(b, d)`, `X(b, d*)` and `X(b, c)`
  have hd' := hR.neg_sub_mem_nbr ha hd
  have h2' : IsSixth (2 * J.qinner b (-a - d)) := by
    rw [tval_partner hb, show 1 - 2 * J.qinner b d = star (2 * J.qinner b d) by
      rw [← h2.add_star]; abel]
    exact h2.star
  obtain ⟨hX, hbX, hXv⟩ := hR.xvec hb hd h2
  obtain ⟨hX', hbX', hXv'⟩ := hR.xvec hb hd' h2'
  obtain ⟨hY, hbY, hYv⟩ := hR.xvec hb hc h1
  have hu := six hc hX (by rw [hbX]; exact fun h' => star_not_commute hs h'.symm)
  have hu' := six hc hX' (by
    rw [hbX', tval_partner hb]; exact fun h' => star_not_commute (one_sub_commute hs) h'.symm)
  have hw := six hY hd (by rw [hbY]; exact star_not_commute h)
  rw [two_qinner_swap, hXv, two_qinner_swap c d] at hu
  rw [two_qinner_swap, hXv', two_qinner_neg_sub, hc.2, tval_partner hb,
    two_qinner_swap c d] at hu'
  rw [hYv] at hw
  exact triangle h1 h2 h3 hu.star' hu'.star' hw


/-- **Normal form of the configuration.** In a configuration at `b` the two values at `b` are
sixth roots of unity with `Re (t̄_{bc} t_{bd}) = 0`. -/
theorem config_normal {a b c d : V} (ha : a ∈ R) (hb : b ∈ nbr J R a)
    (hc : c ∈ nbr J R a) (hd : d ∈ nbr J R a)
    (h : ¬ Commute (2 * J.qinner b c) (2 * J.qinner b d)) (h0 : 2 * J.qinner c d = 0) :
    IsSixth (2 * J.qinner b c) ∧ IsSixth (2 * J.qinner b d) ∧
      (star (2 * J.qinner b c) * (2 * J.qinner b d)).re = 0 := by
  have hs : ¬ Commute (2 * J.qinner b d) (2 * J.qinner b c) := fun h' => h h'.symm
  have h1 := hR.isSixth_of_not_commute ha hb hc h
  have h2 := hR.isSixth_of_not_commute ha hb hd hs
  refine ⟨h1, h2, ?_⟩
  obtain ⟨hY, -, hYv⟩ := hR.xvec hb hc h1
  have ht := hR.tval ha hY hd
  rw [hYv, h0, zero_mul, sub_zero] at ht
  set s1 := 2 * J.qinner b c
  set s2 := 2 * J.qinner b d
  have hn : normSq (s2 * s1) = 1 := by rw [map_mul, h1.2, h2.2, one_mul]
  have key : (s2 * s1).re + (star s1 * s2).re = 2 * s1.re * s2.re := by
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]; ring
  -- `s₂ s₁ = ±1` would force `s₂ = ± s̄₁`, which commutes with `s₁`
  rcases ht with ht | ht | ht | ht | ht
  · rw [ht, _root_.map_zero] at hn; exact absurd hn (by norm_num)
  · have e : s2 = star s1 := by
      rw [← mul_one s2, ← mul_star_self_of_normSq h1.2, ← mul_assoc, ht, one_mul]
    exact absurd (e ▸ (commute_star_self s1).symm) hs
  · have e : s2 = -star s1 := by
      rw [← mul_one s2, ← mul_star_self_of_normSq h1.2, ← mul_assoc, ht, neg_one_mul]
    exact absurd (e ▸ (commute_star_self s1).symm.neg_left) hs
  · rw [ht, show (2 : ℍ) = ((2 : ℕ) : ℍ) by norm_cast, normSq_natCast] at hn; norm_num at hn
  · rw [ht.1, h1.1, h2.1] at key; linarith

end IsThreeSystem

end SymplecticReflectionGroup
