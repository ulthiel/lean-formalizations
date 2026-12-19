/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.TSystemCoord
public import Ulthiel.SymplecticReflectionGroup.Classification.GoldenFour
public import Ulthiel.SymplecticReflectionGroup.Classification.CoordClass

/-!
# The roots of a golden group in coordinates

Let `G` be a symplectic reflection group acting primitively on `V` with `dim_ℂ V > 4`, such that
no two roots of reflections of order two have the squared angle `1/2`, and suppose that two roots
have the squared angle `(3 + √5)/8`. Then the roots contain a real `H₃` with orthonormal roots
`e₁, e₂, e₃`, a root `w` of trace `3/4` and a root `e₄` orthogonal to the `eᵢ` with
`⟨e₄, w⟩ = 1/2` (`SymplecticReflectionGroup.IsH3.fourth`). This file shows that after
multiplying `e₄` by a unit, the coordinate vectors of the roots with respect to
`(e₄, e₁, e₂, e₃)` form a `T`-system (`SymplecticReflectionGroup.exists_isTSystem`); hence they
are the system `T` of [Coh80, Table II] in a suitable frame
(`SymplecticReflectionGroup.roots2_eq_tSet`).

The only axiom of a `T`-system that needs work is the golden root: a root with real coordinates
whose first coordinate has the square `(3 ± √5)/8`.

1. If `w` has a golden value on a line `h` of `H₃`, the root `r_w(h)` has a golden fourth
   coordinate. Otherwise `w` has the value `1/4` on all lines of `H₃`, and three further
   reflections give a golden fourth coordinate (`SymplecticReflectionGroup.exists_gold_fourth`).
2. A root `v` with golden fourth coordinate has trace `(5 ∓ √5)/8` on `H₃`. Its values on the
   five orthonormal triples of `H₃` are then `0, 1/4` and a golden value, and the second moment
   of `H₃` (`SymplecticReflectionGroup.Sym3.moment`) shows that the Gram matrix of the
   coordinates `⟨eᵢ, v⟩` has rank one. So a unit multiple of `v` has real coordinates on `H₃`
   (`SymplecticReflectionGroup.exists_real_gold`), and a unit multiple of `e₄` makes the fourth
   coordinate real.

Used for the case of a golden angle `(3 ± √5)/8` without the angle `1/2` in the classification of
the primitive groups with `dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which
leads to the system `T`. The arguments are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### Arithmetic -/

/-- A golden squared angle `(3 ± √5)/8`. -/
def IsGold (t : ℝ) : Prop := t = (3 - Real.sqrt 5) / 8 ∨ t = (3 + Real.sqrt 5) / 8

/-- Three squared angles with sum `3/4` all equal `1/4`, or one of them is golden. -/
theorem triple_three {x y z : ℝ} (hx : IsGAngle x) (hy : IsGAngle y) (hz : IsGAngle z)
    (h : x + y + z = 3 / 4) :
    (x = 1 / 4 ∧ y = 1 / 4 ∧ z = 1 / 4) ∨ IsGold x ∨ IsGold y ∨ IsGold z := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; linarith)
    | (left; norm_num; done)
    | (right; left; simp [IsGold]; done)
    | (right; right; left; simp [IsGold])

/-- Three squared angles with sum `(5 ± √5)/8` satisfy `5 (x² + y² + z²) = 3 (x + y + z)²`. -/
theorem triple_sq {x y z : ℝ} (hx : IsGAngle x) (hy : IsGAngle y) (hz : IsGAngle z)
    (h : x + y + z = (5 + Real.sqrt 5) / 8 ∨ x + y + z = (5 - Real.sqrt 5) / 8) :
    5 * (x ^ 2 + y ^ 2 + z ^ 2) = 3 * (x + y + z) ^ 2 := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> rcases h with h | h <;>
    first | (exfalso; linarith) | ring5c

/-- **The second moment of `H₃`.** The squares of the values of a quadratic form on the fifteen
lines of `H₃` sum to `tr(M)² + 2 tr(M²)`. -/
theorem Sym3.moment (M : Sym3) :
    M.a ^ 2 + M.b ^ 2 + M.c ^ 2 +
      (M.q (1 / 2) gh gl ^ 2 + M.q (-gl) (1 / 2) (-gh) ^ 2 + M.q (-gh) gl (1 / 2) ^ 2) +
      (M.q (1 / 2) (-gh) gl ^ 2 + M.q gl (1 / 2) gh ^ 2 + M.q (-gh) (-gl) (1 / 2) ^ 2) +
      (M.q (1 / 2) (-gh) (-gl) ^ 2 + M.q gl (1 / 2) (-gh) ^ 2 + M.q gh gl (1 / 2) ^ 2) +
      (M.q (1 / 2) gh (-gl) ^ 2 + M.q (-gl) (1 / 2) gh ^ 2 + M.q gh (-gl) (1 / 2) ^ 2) =
    M.tr ^ 2 + 2 * (M.a ^ 2 + M.b ^ 2 + M.c ^ 2 + 2 * M.d ^ 2 + 2 * M.e ^ 2 + 2 * M.f ^ 2) := by
  simp only [Sym3.q, Sym3.tr, gh, gl]; ring5

/-- **Rank one.** A root form of trace `(5 ± √5)/8` has vanishing `2 × 2` minors on the
diagonal in sum. -/
theorem IsH3Form.minors {M : Sym3} (hM : IsH3Form M)
    (ht : M.tr = (5 + Real.sqrt 5) / 8 ∨ M.tr = (5 - Real.sqrt 5) / 8) :
    (M.a * M.b - M.d ^ 2) + (M.a * M.c - M.e ^ 2) + (M.b * M.c - M.f ^ 2) = 0 := by
  have h0 := triple_sq hM.f0.hx hM.f0.hy hM.f0.hz ht
  have h1 := triple_sq hM.f1.hx hM.f1.hy hM.f1.hz (by rw [M.tr_f1]; exact ht)
  have h2 := triple_sq hM.f2.hx hM.f2.hy hM.f2.hz (by rw [M.tr_f2]; exact ht)
  have h3 := triple_sq hM.f3.hx hM.f3.hy hM.f3.hz (by rw [M.tr_f3]; exact ht)
  have h4 := triple_sq hM.f4.hx hM.f4.hy hM.f4.hz (by rw [M.tr_f4]; exact ht)
  rw [M.tr_f1] at h1
  rw [M.tr_f2] at h2
  rw [M.tr_f3] at h3
  rw [M.tr_f4] at h4
  have hm := M.moment
  simp only [Sym3.tr] at *
  nlinarith

/-! ### Quaternions with real products -/

theorem normSq_mul_star_sub (c d : ℍ) :
    normSq c * normSq d - (c * star d).re ^ 2 =
      (c * star d).imI ^ 2 + (c * star d).imJ ^ 2 + (c * star d).imK ^ 2 := by
  rw [← normSq_star d, ← normSq.map_mul, normSq_def']; ring

theorem eq_re_of_minor {c d : ℍ} (h : normSq c * normSq d - (c * star d).re ^ 2 = 0) :
    c * star d = (((c * star d).re : ℝ) : ℍ) := by
  rw [normSq_mul_star_sub] at h
  have h1 := sq_nonneg (c * star d).imI
  have h2 := sq_nonneg (c * star d).imJ
  have h3 := sq_nonneg (c * star d).imK
  have hi : (c * star d).imI = 0 := by nlinarith
  have hj : (c * star d).imJ = 0 := by nlinarith
  have hk : (c * star d).imK = 0 := by nlinarith
  ext <;> simp only [Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, hi, hj, hk]

theorem minor_nonneg (c d : ℍ) : 0 ≤ normSq c * normSq d - (c * star d).re ^ 2 := by
  rw [normSq_mul_star_sub]; positivity

/-- If all products `cᵢ c̄ⱼ` are real and some `c_k ≠ 0`, a unit makes all `cᵢ` real. -/
theorem exists_unit_real {ι : Type*} {c : ι → ℍ} (k : ι) (hk : c k ≠ 0)
    (h : ∀ i, c i * star (c k) = (((c i * star (c k)).re : ℝ) : ℍ)) :
    ∃ s : ℍ, normSq s = 1 ∧ ∀ i, s * c i = (((s * c i).re : ℝ) : ℍ) := by
  set n := normSq (c k) with hn
  have hn0 : n ≠ 0 := fun h0 => hk (normSq_eq_zero.mp h0)
  have hnpos : 0 < n := lt_of_le_of_ne normSq_nonneg (Ne.symm hn0)
  set r := 1 / Real.sqrt n
  have hr : r ^ 2 * n = 1 := by
    simp only [r, div_pow, one_pow, Real.sq_sqrt hnpos.le]
    field_simp
  refine ⟨(r : ℍ) * star (c k), ?_, fun i => ?_⟩
  · rw [normSq.map_mul, normSq_coe, normSq_star, ← hn, ← hr]
  · set ρ := (c i * star (c k)).re
    have key : star (c k) * c i = (ρ : ℍ) := by
      have h1 : c i * (n : ℍ) = (ρ : ℍ) * c k := by
        rw [hn, ← star_mul_self, ← mul_assoc, h i]
      have h2 : star (c k) * c i * (n : ℍ) = (ρ : ℍ) * (n : ℍ) := by
        rw [mul_assoc, h1, ← mul_assoc, ← (Quaternion.coe_commute ρ (star (c k))).eq, mul_assoc, hn,
          star_mul_self]
      have hn' : (n : ℍ) ≠ 0 := fun h0 => hn0 (Quaternion.coe_injective h0)
      exact mul_right_cancel₀ hn' h2
    rw [mul_assoc, key, ← coe_mul]
    simp

/-- A root form with the values `1/4` on `e₁, e₂, e₃` and on three further lines of `H₃` is
`I/4`. -/
theorem Sym3.zero_of_quarter {M : Sym3} (ha : M.a = 1 / 4) (hb : M.b = 1 / 4) (hc : M.c = 1 / 4)
    (h1 : M.q (1 / 2) gh gl = 1 / 4) (h2 : M.q (1 / 2) (-gh) gl = 1 / 4)
    (h3 : M.q (1 / 2) (-gh) (-gl) = 1 / 4) : M.d = 0 ∧ M.e = 0 ∧ M.f = 0 := by
  have hsum : gh ^ 2 + gl ^ 2 = 3 / 4 := by simp only [gh, gl]; ring5
  have hprod : gh * gl = 1 / 4 := by simp only [gh, gl]; ring5
  have hgh : gh ≠ 0 := by simp only [gh]; positivity
  have hgl : gl ≠ 0 := by simp only [gl]; nlinarith [sqrt5_lo]
  simp only [Sym3.q, ha, hb, hc] at h1 h2 h3
  have he : gl * M.e = 0 := by linear_combination (h1 + h2) / 2 - hsum / 4
  have hd : gh * M.d = 0 := by linear_combination -(h2 + h3) / 2 + hsum / 4
  refine ⟨(mul_eq_zero.mp hd).resolve_left hgh, (mul_eq_zero.mp he).resolve_left hgl, ?_⟩
  linear_combination (h1 + h3) - hsum / 2 - 4 * M.f * hprod

/-- The real part in the construction of `gold_of_quarter`. -/
theorem re_quarter (c0 c1 c2 : ℍ) (hb : normSq c1 = 1 / 4)
    (hq : normSq (c0 * ((1 / 2 : ℝ) : ℍ) + c1 * (gh : ℍ) + c2 * (gl : ℍ)) = 1 / 4)
    (hd : (c0 * star c1).re = 0) (hf : (c1 * star c2).re = 0) :
    ((1 - 2 * (c0 * ((1 / 2 : ℝ) : ℍ) + c1 * (gh : ℍ) + c2 * (gl : ℍ)) *
        star (c0 * ((1 / 2 : ℝ) : ℍ) + c1 * (gh : ℍ) + c2 * (gl : ℍ))) -
      2 * (c1 - 2 * (c0 * ((1 / 2 : ℝ) : ℍ) + c1 * (gh : ℍ) + c2 * (gl : ℍ)) * (gh : ℍ)) *
        star c1 - 2 * ((1 / 2 : ℝ) : ℍ) * ((1 / 2 : ℝ) : ℍ)).re = -1 / 2 + gh ^ 2 := by
  simp only [normSq_def'] at hb hq
  simp only [re_sub, re_add, re_mul, imI_mul, imJ_mul, imK_mul, imI_add, imJ_add, imK_add,
    imI_sub, imJ_sub, imK_sub, re_star, imI_star, imJ_star, imK_star, re_coe, imI_coe, imJ_coe,
    imK_coe, re_one, QuaternionAlgebra.re_ofNat,
    QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]
    at hb hq hd hf ⊢
  linear_combination (-2) * hq + (-2 + 4 * gh ^ 2) * hb + 2 * gh * hd + 4 * gh * gl * hf

theorem normSq_half_sub (X : ℍ) :
    normSq (-((1 / 2 : ℝ) : ℍ) - 2 * X * ((1 / 2 : ℝ) : ℍ)) = 1 / 4 + X.re + normSq X := by
  simp only [normSq_def', re_sub, re_neg, re_mul, imI_sub, imJ_sub, imK_sub, imI_neg, imJ_neg,
    imK_neg, imI_mul, imJ_mul, imK_mul, re_coe, imI_coe, imJ_coe, imK_coe,
    QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat,
    QuaternionAlgebra.imK_ofNat]
  ring

theorem gold_arith {n : ℝ} (hn : IsGAngle n) (hN : IsGAngle (1 / 4 + (-1 / 2 + gh ^ 2) + n)) :
    1 / 4 + (-1 / 2 + gh ^ 2) + n = (3 + Real.sqrt 5) / 8 := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  rw [gh_sq] at hN ⊢
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    rcases hN with h' | h' | h' | h' | h' <;> first | ring5c | (exfalso; sqrt5_refute h')

theorem real_swap {c d : ℍ} (h : c * star d = (((c * star d).re : ℝ) : ℍ)) :
    d * star c = (((d * star c).re : ℝ) : ℍ) := by
  have e : d * star c = star (c * star d) := by rw [star_mul, star_star]
  rw [e, h, star_coe, re_coe]

/-- Three quaternions whose diagonal `2 × 2` minors sum to zero, not all zero, become real after
multiplication by a common unit. -/
theorem exists_unit_real3 (c : Fin 3 → ℍ) (hne : ∃ k, c k ≠ 0)
    (h : (normSq (c 0) * normSq (c 1) - (c 0 * star (c 1)).re ^ 2) +
      (normSq (c 0) * normSq (c 2) - (c 0 * star (c 2)).re ^ 2) +
      (normSq (c 1) * normSq (c 2) - (c 1 * star (c 2)).re ^ 2) = 0) :
    ∃ s : ℍ, normSq s = 1 ∧ ∀ i, s * c i = (((s * c i).re : ℝ) : ℍ) := by
  have m1 := minor_nonneg (c 0) (c 1)
  have m2 := minor_nonneg (c 0) (c 2)
  have m3 := minor_nonneg (c 1) (c 2)
  have r01 := eq_re_of_minor (show normSq (c 0) * normSq (c 1) - (c 0 * star (c 1)).re ^ 2 = 0 by
    linarith)
  have r02 := eq_re_of_minor (show normSq (c 0) * normSq (c 2) - (c 0 * star (c 2)).re ^ 2 = 0 by
    linarith)
  have r12 := eq_re_of_minor (show normSq (c 1) * normSq (c 2) - (c 1 * star (c 2)).re ^ 2 = 0 by
    linarith)
  have hreal : ∀ i j, c i * star (c j) = (((c i * star (c j)).re : ℝ) : ℍ) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact mul_star_eq_coe _
      | exact r01 | exact r02 | exact r12
      | exact real_swap r01 | exact real_swap r02 | exact real_swap r12
  obtain ⟨k, hk⟩ := hne
  exact exists_unit_real k hk fun i => hreal i k

/-! ### A root with golden fourth coordinate -/

section Gold

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {R : Set V} {e : Fin 3 → V}
  (hH : IsH3 J R e) (hR : IsRootSystem J R)
  (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {w e₄ : V} (hw : w ∈ R)
  (he₄ : e₄ ∈ R) (he₄o : ∀ i, J.qinner (e i) e₄ = 0)
  (hwe : J.qinner e₄ w = ((1 / 2 : ℝ) : ℍ))

include he₄o in
theorem qinner_e₄_h3v (x y z : ℝ) : J.qinner e₄ (h3v J e x y z) = 0 := by
  have h : ∀ i, J.qinner e₄ (e i) = 0 := fun i => by rw [J.qinner_comm, he₄o, star_zero]
  simp only [h3v, qinner_fcomb_right, Fin.sum_univ_three, h, mul_zero, add_zero]

include hH hR hw he₄o hwe in
/-- A golden value of `w` on a line of `H₃` gives a root with golden fourth coordinate. -/
theorem gold_of_value {x y z : ℝ} (hv : IsH3Vec x y z) (hg : IsGold ((formOf J e w).q x y z)) :
    ∃ v ∈ R, IsGold (normSq (J.qinner e₄ v)) := by
  refine ⟨_, hR.qrefl_mem _ hw _ (hH.mem _ _ _ hv), ?_⟩
  rw [qinner_qrefl, qinner_e₄_h3v he₄o, hwe, zero_sub, normSq_neg, normSq.map_mul,
    normSq.map_mul, normSq_half, J.qinner_comm (h3v J e x y z) w, normSq_star, normSq_qinner_h3v, two_eq_coe,
    normSq_coe]
  convert hg using 1
  ring

include hH hR hno hw he₄ he₄o hwe in
/-- If `w` has the value `1/4` on the coordinate lines and on three further lines of `H₃`, three
reflections give a root with fourth coordinate `(3 + √5)/8`. -/
theorem gold_of_quarter (ha : (formOf J e w).a = 1 / 4) (hb : (formOf J e w).b = 1 / 4)
    (hc : (formOf J e w).c = 1 / 4) (h1 : (formOf J e w).q (1 / 2) gh gl = 1 / 4)
    (h2 : (formOf J e w).q (1 / 2) (-gh) gl = 1 / 4)
    (h3 : (formOf J e w).q (1 / 2) (-gh) (-gl) = 1 / 4) :
    ∃ v ∈ R, IsGold (normSq (J.qinner e₄ v)) := by
  obtain ⟨hd, -, hf⟩ := Sym3.zero_of_quarter ha hb hc h1 h2 h3
  set h₂ := h3v J e (1 / 2) gh gl with hh₂def
  have hh₂ : h₂ ∈ R := hH.mem _ _ _ (by simp [IsH3Vec])
  set y2 := qrefl J h₂ w
  set y1 := qrefl J (e 1) y2
  set y := qrefl J e₄ y1
  have hy : y ∈ R :=
    hR.qrefl_mem _ he₄ _ (hR.qrefl_mem _ (hH.mem_e 1) _ (hR.qrefl_mem _ hh₂ _ hw))
  refine ⟨qrefl J w y, hR.qrefl_mem _ hw _ hy, ?_⟩
  have e4h : J.qinner e₄ h₂ = 0 := qinner_e₄_h3v he₄o _ _ _
  have e4e1 : J.qinner e₄ (e 1) = 0 := by rw [J.qinner_comm, he₄o, star_zero]
  have e1h : J.qinner (e 1) h₂ = (gh : ℍ) := by
    rw [← h3v_010 (J := J) e, qinner_h3v_h3v hH.orth]; simp
  have we4 : J.qinner w e₄ = ((1 / 2 : ℝ) : ℍ) := by rw [J.qinner_comm, hwe, star_coe]
  have e4e4 := hR.qinner_self he₄
  have ww := hR.qinner_self hw
  set β := J.qinner h₂ w with hβdef
  set c1 := J.qinner (e 1) w with hc1
  have wh : J.qinner w h₂ = star β := J.qinner_comm _ _
  have we1 : J.qinner w (e 1) = star c1 := J.qinner_comm _ _
  have a1 : J.qinner e₄ y1 = ((1 / 2 : ℝ) : ℍ) := by
    simp only [y1, y2, qinner_qrefl, e4h, e4e1, hwe, mul_zero, sub_zero]
  have a2 : J.qinner e₄ y = -((1 / 2 : ℝ) : ℍ) := by
    rw [qinner_qrefl, a1, e4e4, mul_one, two_eq_coe, ← coe_mul, ← coe_sub, ← coe_neg]; norm_num
  have a3 : J.qinner (e 1) y2 = c1 - 2 * β * (gh : ℍ) := by rw [qinner_qrefl, e1h]
  have a4 : J.qinner w y1 = (1 - 2 * β * star β) - 2 * (c1 - 2 * β * (gh : ℍ)) * star c1 := by
    rw [qinner_qrefl, a3, we1, qinner_qrefl, ww, wh]
  set X := J.qinner w y with hXdef
  have a5 : X = J.qinner w y1 - 2 * ((1 / 2 : ℝ) : ℍ) * ((1 / 2 : ℝ) : ℍ) := by
    rw [hXdef, qinner_qrefl, a1, we4]
  have a6 : J.qinner e₄ (qrefl J w y) = -((1 / 2 : ℝ) : ℍ) - 2 * X * ((1 / 2 : ℝ) : ℍ) := by
    rw [qinner_qrefl, a2, hwe]
  have hβ : β = J.qinner (e 0) w * ((1 / 2 : ℝ) : ℍ) + c1 * (gh : ℍ) +
      J.qinner (e 2) w * (gl : ℍ) := by
    simp only [hβdef, hh₂def, h3v, qinner_fcomb_left, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_coe, hc1]
  have hq : normSq β = 1 / 4 := by rw [hβdef, hh₂def, normSq_qinner_h3v, h1]
  have hre : X.re = -1 / 2 + gh ^ 2 := by
    rw [a5, a4, hβ]
    rw [hβ] at hq
    exact re_quarter _ _ _ hb hq hd hf
  have hXa := isGAngle_of_isAngle (hR.angle _ hw _ hy) (hno _ hw _ hy)
  have hNa := isGAngle_of_isAngle (hR.angle _ he₄ _ (hR.qrefl_mem _ hw _ hy))
    (hno _ he₄ _ (hR.qrefl_mem _ hw _ hy))
  rw [a6, normSq_half_sub, hre] at hNa ⊢
  exact Or.inr (gold_arith hXa hNa)

include hH hR hno hw he₄ he₄o hwe in
/-- A root `w` of trace `3/4` with `⟨e₄, w⟩ = 1/2` gives a root with golden fourth coordinate. -/
theorem exists_gold_fourth (hw3 : (formOf J e w).tr = 3 / 4) :
    ∃ v ∈ R, IsGold (normSq (J.qinner e₄ v)) := by
  have hF := hH.form hR hno hw
  rcases triple_three hF.f0.hx hF.f0.hy hF.f0.hz hw3 with ⟨ha, hb, hc⟩ | h | h | h
  rotate_left
  · exact gold_of_value hH hR hw he₄o hwe (x := 1) (y := 0) (z := 0) (by simp [IsH3Vec])
      (by rwa [Sym3.q_e1])
  · exact gold_of_value hH hR hw he₄o hwe (x := 0) (y := 1) (z := 0) (by simp [IsH3Vec])
      (by rwa [Sym3.q_e2])
  · exact gold_of_value hH hR hw he₄o hwe (x := 0) (y := 0) (z := 1) (by simp [IsH3Vec])
      (by rwa [Sym3.q_e3])
  rcases triple_three hF.f1.hx hF.f1.hy hF.f1.hz ((Sym3.tr_f1 _).trans hw3) with
    ⟨h1, -, -⟩ | h | h | h
  rotate_left
  any_goals exact gold_of_value hH hR hw he₄o hwe (by simp [IsH3Vec]) h
  rcases triple_three hF.f2.hx hF.f2.hy hF.f2.hz ((Sym3.tr_f2 _).trans hw3) with
    ⟨h2, -, -⟩ | h | h | h
  rotate_left
  any_goals exact gold_of_value hH hR hw he₄o hwe (by simp [IsH3Vec]) h
  rcases triple_three hF.f3.hx hF.f3.hy hF.f3.hz ((Sym3.tr_f3 _).trans hw3) with
    ⟨h3, -, -⟩ | h | h | h
  rotate_left
  any_goals exact gold_of_value hH hR hw he₄o hwe (by simp [IsH3Vec]) h
  exact gold_of_quarter hH hR hno hw he₄ he₄o hwe ha hb hc h1 h2 h3

include hH hR hno hw he₄ he₄o hwe in
/-- **A real golden root.** There is a root with golden fourth coordinate whose coordinates on
`e₁, e₂, e₃` are real. -/
theorem exists_real_gold (hw3 : (formOf J e w).tr = 3 / 4) :
    ∃ v ∈ R, IsGold (normSq (J.qinner e₄ v)) ∧
      ∀ i, J.qinner (e i) v = (((J.qinner (e i) v).re : ℝ) : ℍ) := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  obtain ⟨v, hv, hg⟩ := exists_gold_fourth hH hR hno hw he₄ he₄o hwe hw3
  have hwe' : J.qinner e₄ w = ((1 / 2 : ℝ) : ℍ) := hwe
  have hcase := frame4_cases hH hR hno hw hw3 he₄ he₄o hwe' hv
  have htr : (formOf J e v).tr = (5 + Real.sqrt 5) / 8 ∨
      (formOf J e v).tr = (5 - Real.sqrt 5) / 8 := by
    rcases hg with h | h <;> rw [h] at hcase <;> rcases hcase with h' | h'
    · exfalso; linarith [show 0 ≤ (formOf J e v).tr from by
        rw [tr_formOf]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg]
    · left; linarith
    · exfalso; linarith [show 0 ≤ (formOf J e v).tr from by
        rw [tr_formOf]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg]
    · right; linarith
  have hmin := (hH.form hR hno hv).minors htr
  obtain ⟨s, hs, hsr⟩ := exists_unit_real3 (fun i => J.qinner (e i) v) (by
    by_contra hcon
    push Not at hcon
    have : (formOf J e v).tr = 0 := by
      rw [tr_formOf]; simp [hcon]
    rcases htr with h | h <;> rw [h] at this <;> linarith) (by simpa only [formOf] using hmin)
  refine ⟨J.qsmul s v, hR.qsmul_mem _ hv _ hs, ?_, fun i => ?_⟩
  · rw [qinner_qsmul_right, normSq.map_mul, hs, one_mul]; exact hg
  · rw [qinner_qsmul_right]; exact hsr i

end Gold

/-! ### The coordinate system -/

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {e : Fin 3 → V} [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

open End UnitaryGroup in
/-- **The roots in coordinates.** Let `G` act primitively with `dim_ℂ V > 4` such that no two
roots of reflections of order two have the squared angle `1/2`. If two roots have the squared
angle `(3 + √5)/8`, then the coordinate vectors of the roots with respect to a suitable
orthonormal frame of four roots form a `T`-system. -/
theorem exists_isTSystem (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hno : ∀ a ∈ roots2 J G, ∀ b ∈ roots2 J G, normSq (J.qinner a b) ≠ 1 / 2)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = (3 + Real.sqrt 5) / 8) :
    ∃ f : Fin 4 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J f v = v) ∧ IsTSystem {w | fcomb J f w ∈ roots2 J G} := by
  have hR := isRootSystem_roots2 hG hprim hV
  obtain ⟨e, hH⟩ := exists_isH3_of_not_isPure hR hno isPureUnit_qI
    (not_isPure hG hprim hV hno ha hb hab)
  obtain ⟨z, hz, h0, h1⟩ := hH.exists_mixed hG hprim hV hno
  obtain ⟨w, hw, hw3⟩ := hH.exists_three_quarter hR hno hz h0 h1
  obtain ⟨he₄, he₄o, hwe⟩ := hH.fourth hR hw hw3
  set e₄ := qrefl J w (signFlip J e Finset.univ w)
  obtain ⟨v, hv, hg, hreal⟩ := exists_real_gold hH hR hno hw he₄ he₄o hwe hw3
  -- rephase `e₄` so that the golden root has a real fourth coordinate
  set d := J.qinner e₄ v
  set n := normSq d with hn
  have hnpos : 0 < n := by
    rcases hg with h | h <;> rw [h] <;> nlinarith [sqrt5_lo, sqrt5_hi]
  set r := 1 / Real.sqrt n
  have hr : r ^ 2 * n = 1 := by
    simp only [r, div_pow, one_pow, Real.sq_sqrt hnpos.le]
    field_simp
  set u : ℍ := (r : ℍ) * d
  have hu : normSq u = 1 := by rw [normSq.map_mul, normSq_coe, ← hn, hr]
  set e₄' := J.qsmul u e₄
  have he₄' : e₄' ∈ roots2 J G := hR.qsmul_mem _ he₄ _ hu
  have h4i : ∀ i, J.qinner (e i) e₄' = 0 := fun i => by
    rw [qinner_qsmul_right, he₄o, mul_zero]
  have hi4 : ∀ i, J.qinner e₄' (e i) = 0 := fun i => by rw [J.qinner_comm, h4i, star_zero]
  have h44 : J.qinner e₄' e₄' = 1 := hR.qinner_self he₄'
  have hnorm4 : ∀ x, normSq (J.qinner e₄' x) = normSq (J.qinner e₄ x) := fun x => by
    rw [qinner_qsmul_left, normSq.map_mul, normSq_star, hu, mul_one]
  set F : Fin 4 → V := ![e₄', e 0, e 1, e 2] with hFdef
  have hF : ∀ μ ν, J.qinner (F μ) (F ν) = if μ = ν then 1 else 0 := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [F, hH.orth, h4i, hi4, h44]
  have hFR : ∀ μ, F μ ∈ roots2 J G := by
    intro μ
    fin_cases μ <;> simp [F, hH.mem_e, he₄']
  have hsum : ∀ x, ∑ μ, normSq (J.qinner (F μ) x) =
      (formOf J e x).tr + normSq (J.qinner e₄ x) := fun x => by
    simp only [Fin.sum_univ_four, F, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hnorm4,
      tr_formOf, Fin.sum_univ_three]
    ring
  have hspan : ∀ x, fproj J F x = x := by
    rcases fproj_eq_or_mixed hG hprim hV hF with hspan | ⟨x, hx, hx0, hx1⟩
    · exact hspan
    · rw [hsum] at hx0 hx1
      rcases frame4_cases hH hR hno hw hw3 he₄ he₄o hwe hx with h | h <;> linarith
  have hcoord : ∀ x, fcomb J F (fun μ => J.qinner (F μ) x) = x := hspan
  refine ⟨F, hF, hspan, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    have := sum_eq_of_fproj hF hR hy (hspan _)
    simpa only [qinner_fcomb hF] using this
  · intro y hy q hq
    show fcomb J F (fun μ => q * y μ) ∈ roots2 J G
    rw [← qsmul_fcomb]
    exact hR.qsmul_mem _ hy q hq
  · intro x hx y hy
    show fcomb J F (fun i => y i - 2 * cinner x y * x i) ∈ roots2 J G
    rw [fcomb_sub, ← qsmul_fcomb, ← qinner_fcomb_fcomb hF]
    exact hR.qrefl_mem _ hx _ hy
  · intro x hx y hy
    rw [← qinner_fcomb_fcomb hF]
    exact isGAngle_of_isAngle (hR.angle _ hx _ hy) (hno _ hx _ hy)
  · intro μ
    simp only [Set.mem_ofPred_eq, rv_qb, fcomb_cbasis]
    exact hFR μ
  · intro x y z hxyz
    have : fcomb J F (rv ⟨0, x, y, z⟩) = h3v J e x y z := by
      simp [fcomb, h3v, Fin.sum_univ_four, Fin.sum_univ_three, rv, qcomp, F]
    simp only [Set.mem_ofPred_eq, this]
    exact hH.mem _ _ _ hxyz
  · -- the golden root
    refine ⟨⟨n * r, (J.qinner (e 0) v).re, (J.qinner (e 1) v).re, (J.qinner (e 2) v).re⟩, ?_, ?_⟩
    · have hc : rv ⟨n * r, (J.qinner (e 0) v).re, (J.qinner (e 1) v).re,
          (J.qinner (e 2) v).re⟩ = fun μ => J.qinner (F μ) v := by
        funext μ
        fin_cases μ
        · simp only [rv, qcomp, F]
          simp only [Fin.zero_eta, Matrix.cons_val_zero]
          rw [qinner_qsmul_left, star_mul, star_coe, ← mul_assoc, self_mul_star, ← Quaternion.coe_mul]
        · simp [rv, qcomp, F]; exact (hreal 0).symm
        · simp [rv, qcomp, F]; exact (hreal 1).symm
        · simp [rv, qcomp, F]; exact (hreal 2).symm
      simp only [Set.mem_ofPred_eq, hc, hcoord]
      exact hv
    · have : (n * r) ^ 2 = n := by linear_combination n * hr
      simp only [this]
      exact hg
  · -- a root orthogonal to `e₄'` lies in the span of `H₃`
    intro y hy hy0
    set x := fcomb J F y
    have hx : x ∈ roots2 J G := hy
    have hxy : ∀ μ, J.qinner (F μ) x = y μ := qinner_fcomb hF y
    have h40 : normSq (J.qinner e₄ x) = 0 := by
      rw [← hnorm4]; have := hxy 0; simp only [F, Matrix.cons_val_zero] at this
      rw [this, hy0, _root_.map_zero]
    have htr : (formOf J e x).tr = 1 := by
      have := sum_eq_of_fproj hF hR hx (hspan _)
      rw [hsum, h40, add_zero] at this
      exact this
    have hone : HasOne (formOf J e x) := by
      rcases (hH.form hR hno hx).cases with ⟨ha, hb, hc⟩ | h | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩
      · simp [Sym3.tr, ha, hb, hc] at htr
      · exact h
      all_goals rw [htr] at ht; linarith [sqrt5_lo, sqrt5_hi]
    obtain ⟨a, b, c, habc, s, hs, hsx⟩ := hH.of_hasOne hR hx hone
    refine ⟨star s, ⟨0, a, b, c⟩, by rwa [normSq_star], ?_, ?_⟩
    · rw [normSq_def']; simp only; linear_combination habc
    · funext μ
      have hss : star s * s = 1 := by rw [star_mul_self, hs, Quaternion.coe_one]
      rw [← hxy μ, lsmul, show J.qinner (F μ) x = star s * J.qinner (F μ) (J.qsmul s x) by
        rw [qinner_qsmul_right, ← mul_assoc, hss, one_mul], hsx]
      congr 1
      fin_cases μ
      · have h4h : J.qinner e₄' (h3v J e a b c) = 0 := by
          simp only [h3v, qinner_fcomb_right, Fin.sum_univ_three, hi4, mul_zero, add_zero]
        simp only [F, Fin.zero_eta, Matrix.cons_val_zero, h4h]
        simp [rv, qcomp]
      all_goals simp [F, h3v, qinner_fcomb hH.orth, rv, qcomp]
  · -- not every root is a unit multiple of a real vector
    by_contra hcon
    push Not at hcon
    refine false_of_complex hG hprim hV hF hspan fun x hx => ?_
    obtain ⟨q, h, hq, -, hy⟩ := hcon (fun μ => J.qinner (F μ) x) (by
      simp only [Set.mem_ofPred_eq, hcoord]; exact hx)
    refine ⟨star q, by rwa [normSq_star], fun μ => ?_⟩
    have hqq : star q * q = 1 := by rw [star_mul_self, hq, Quaternion.coe_one]
    have := congrFun hy μ
    simp only [lsmul] at this
    rw [qinner_qsmul_right, this, ← mul_assoc, hqq, one_mul]
    simp [rv, IsCx]

open End UnitaryGroup in
/-- **The roots of a golden group.** Let `G` be a symplectic reflection group acting primitively
on `V` with `dim_ℂ V > 4`, such that no two roots of reflections of order two have the squared
angle `1/2`. If two of these roots have the squared angle `(3 + √5)/8`, then in a suitable
orthonormal frame of four roots the coordinate vectors of the roots of order two form the system
`T` of [Coh80, Table II]. -/
theorem roots2_eq_tSet (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hno : ∀ a ∈ roots2 J G, ∀ b ∈ roots2 J G, normSq (J.qinner a b) ≠ 1 / 2)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = (3 + Real.sqrt 5) / 8) :
    ∃ f : Fin 4 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J f v = v) ∧ {w | fcomb J f w ∈ roots2 J G} = tSet := by
  obtain ⟨f, hf, hspan, hS⟩ := exists_isTSystem hG hprim hV hno ha hb hab
  obtain ⟨c, hc, h⟩ := hS.eq_tSet
  obtain ⟨hf', hspan', heq⟩ := frame_rmul hf hspan (d := fun _ => c) (fun _ => hc) (roots2 J G)
  exact ⟨_, hf', hspan', by rw [heq, h]⟩

end Group

end SymplecticReflectionGroup
