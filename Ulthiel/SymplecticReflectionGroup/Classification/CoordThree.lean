/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordS2

/-!
# Coordinate systems in `ℍ³`

Let `S ⊆ ℍ³` be a coordinate system (`SymplecticReflectionGroup.IsCoordSystem`). A root without
zero coordinates has squared coordinates `1/4, 1/4, 1/2` or `g₋, 1/4, g₊` in some order, where
`g± = (3 ± √5)/8`. This follows from the angles with the frame vectors and from the partial sums
(`SymplecticReflectionGroup.IsCoordSystem.isAngle_partial`).

If all phases are `±1`, the two coordinates of norm `1/4` of a root of the first kind agree up to
sign, and the quotient of a coordinate of norm `1/4` by the one of norm `1/2` is determined up to
sign (`SymplecticReflectionGroup.IsCoordSystem.half_axis`). A reflection turns a root of the second
kind into one of the first kind. Hence after conjugating this one quotient into `ℂ`, all quotients
of coordinates of roots become complex, and `S` is complex, which is excluded
(`SymplecticReflectionGroup.IsCoordSystem.not_phC2`).

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-- **Three squared coordinates.** Three positive angles with sum `1`, the first two of which
satisfy the partial-sum condition, are `1/4, 1/4, 1/2` or `g₋, 1/4, g₊` in some order. -/
theorem triple_pattern {m : Fin 3 → ℝ} (hA : ∀ i, IsAngle (m i)) (hpos : ∀ i, 0 < m i)
    (hsum : m 0 + m 1 + m 2 = 1) (h01 : IsAngle ((1 - 2 * (m 0 + m 1)) ^ 2)) :
    (∃ a, m a = 1 / 2 ∧ ∀ b, b ≠ a → m b = 1 / 4) ∨
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ m a = (3 - Real.sqrt 5) / 8 ∧ m b = 1 / 4 ∧
      m c = (3 + Real.sqrt 5) / 8) := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  have h2 : m 2 = 1 - (m 0 + m 1) := by linarith
  have hA2 := hA 2
  have hp0 := hpos 0
  have hp1 := hpos 1
  have hp2 := hpos 2
  rcases pair_cases (hA 0) (hA 1) (by linarith) (by linarith) h01 with
    ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ |
    ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ |
    ⟨e0, e1⟩ <;> rw [e0, e1] at h2
  all_goals first
    | (exfalso; linarith)
    | (exfalso; rw [h2] at hA2; rcases isAngle_cases hA2 with h | h | h | h | h | h <;> nlinarith)
    | (left; refine ⟨2, ?_, fun b hb => ?_⟩
       · rw [h2]; norm_num
       · fin_cases b <;> simp_all)
    | (left; refine ⟨1, e1, fun b hb => ?_⟩; fin_cases b <;> simp_all; linarith)
    | (left; refine ⟨0, e0, fun b hb => ?_⟩; fin_cases b <;> simp_all; linarith)
    | (right; refine ⟨0, 2, 1, by decide, by decide, by decide, e0, ?_, e1⟩; rw [h2]; ring)
    | (right; refine ⟨1, 2, 0, by decide, by decide, by decide, e1, ?_, e0⟩; rw [h2]; ring)
    | (right; refine ⟨1, 0, 2, by decide, by decide, by decide, e1, e0, ?_⟩; rw [h2]; ring)
    | (right; refine ⟨0, 1, 2, by decide, by decide, by decide, e0, e1, ?_⟩; rw [h2]; ring)
    | (right; refine ⟨2, 0, 1, by decide, by decide, by decide, ?_, e0, e1⟩; rw [h2]; ring)
    | (right; refine ⟨2, 1, 0, by decide, by decide, by decide, ?_, e1, e0⟩; rw [h2]; ring)

theorem pm_golden {t : ℝ} (h1 : IsAngle ((5 + Real.sqrt 5) / 16 + t))
    (h2 : IsAngle ((5 + Real.sqrt 5) / 16 - t)) :
    t = (1 + Real.sqrt 5) / 16 ∨ t = -(1 + Real.sqrt 5) / 16 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases h1 with h | h | h | h | h | h <;>
  rcases isAngle_cases h2 with h' | h' | h' | h' | h' | h' <;>
  first | (left; linarith) | (right; linarith)

/-- **The angle with `(eₗ + u eₘ)/√2`** for a phase `u`. -/
theorem IsCoordSystem.isAngle_phase {k : ℕ} {S : Set (Fin k → ℍ)} (hS : IsCoordSystem k S)
    {w : Fin k → ℍ} (hw : w ∈ S) {l m : Fin k} (hlm : l ≠ m) {v : ℍ} (hv : IsPhase S v) :
    IsAngle ((normSq (w l) + normSq (w m)) / 2 + (w l * v * star (w m)).re) := by
  have hvn := hS.normSq_of_pv hlm (hv l m hlm)
  have := hS.angle _ (hv l m hlm) _ hw
  rw [cinner_pv l m hlm, map_mul, normSq_isq, normSq_add, map_mul, normSq_star, hvn,
    star_mul, star_star, ← mul_assoc] at this
  convert this using 1; ring

/-- The angle with `(eₗ + eₘ)/√2` and `(eₗ - eₘ)/√2`. -/
theorem IsCoordSystem.isAngle_pm {k : ℕ} {S : Set (Fin k → ℍ)} (hS : IsCoordSystem k S)
    {w : Fin k → ℍ} (hw : w ∈ S) {l m : Fin k} (hlm : l ≠ m) :
    IsAngle ((normSq (w l) + normSq (w m)) / 2 + (star (w l) * w m).re) ∧
    IsAngle ((normSq (w l) + normSq (w m)) / 2 - (star (w l) * w m).re) := by
  have e : ∀ x y : ℍ, (x * star y).re = (star x * y).re := fun x y => by
    simp
  constructor
  · have := hS.isAngle_phase hw hlm hS.isPhase_one
    rwa [mul_one, e] at this
  · have := hS.isAngle_phase hw hlm (hS.isPhase_neg hS.isPhase_one)
    rwa [mul_neg, mul_one, neg_mul, Quaternion.re_neg, e, ← sub_eq_add_neg] at this

/-! ### Conjugation into `ℂ` -/

/-- `x` becomes complex after conjugation by `c`. -/
def ConjCx (c x : ℍ) : Prop := IsCx (c * x * star c)

theorem conjCx_coe {c : ℍ} (hc : normSq c = 1) (r : ℝ) : ConjCx c r := by
  unfold ConjCx
  rw [← coe_commutes, mul_assoc, self_mul_star, hc, coe_one, mul_one]; exact isCx_coe r

theorem ConjCx.add {c x y : ℍ} (hx : ConjCx c x) (hy : ConjCx c y) : ConjCx c (x + y) := by
  unfold ConjCx at *; rw [mul_add, add_mul]; exact hx.add hy

theorem ConjCx.star_mem {c x : ℍ} (hx : ConjCx c x) : ConjCx c (star x) := by
  unfold ConjCx at *
  have := hx.star
  rwa [star_mul, star_mul, star_star, ← mul_assoc] at this

theorem ConjCx.mul {c x y : ℍ} (hc : normSq c = 1) (hx : ConjCx c x) (hy : ConjCx c y) :
    ConjCx c (x * y) := by
  unfold ConjCx at *
  have e : c * (x * y) * star c = c * x * star c * (c * y * star c) := by
    rw [show c * x * star c * (c * y * star c) = c * x * (star c * c) * y * star c by noncomm_ring,
      star_mul_self, hc, coe_one, mul_one]; noncomm_ring
  rw [e]; exact hx.mul hy

theorem ConjCx.real_mul {c x : ℍ} (hx : ConjCx c x) (r : ℝ) : ConjCx c ((r : ℍ) * x) := by
  unfold ConjCx at *
  have := hx.real_mul r
  simp only [coe_mul_eq_smul, smul_mul_assoc, mul_smul_comm] at this ⊢
  exact this

theorem ConjCx.of_mul_left {c x y : ℍ} (hc : normSq c = 1) (hx : ConjCx c x)
    (hxy : ConjCx c (x * y)) (h0 : x ≠ 0) : ConjCx c y := by
  have hN : normSq x ≠ 0 := fun h => h0 (normSq_eq_zero.mp h)
  have e : y = (((normSq x)⁻¹ : ℝ) : ℍ) * (star x * (x * y)) := by
    rw [← mul_assoc (star x), star_mul_self, ← mul_assoc, ← coe_mul, inv_mul_cancel₀ hN, coe_one,
      one_mul]
  rw [e]; exact (hx.star_mem.mul hc hxy).real_mul _

/-- Every quaternion becomes complex after conjugation by a unit. -/
theorem exists_conjCx (Y : ℍ) : ∃ c : ℍ, normSq c = 1 ∧ ConjCx c Y := by
  by_cases h : IsCx Y
  · exact ⟨1, map_one _, by simpa [ConjCx] using h⟩
  set n := Real.sqrt (Y.imI ^ 2 + Y.imJ ^ 2 + Y.imK ^ 2)
  have hn : n ^ 2 = Y.imI ^ 2 + Y.imJ ^ 2 + Y.imK ^ 2 := Real.sq_sqrt (by positivity)
  set r : ℍ := ⟨0, Y.imI + n, Y.imJ, Y.imK⟩
  have hr : normSq r ≠ 0 := by
    intro h0
    have h1 := congrArg QuaternionAlgebra.imJ (normSq_eq_zero.mp h0)
    have h2 := congrArg QuaternionAlgebra.imK (normSq_eq_zero.mp h0)
    exact h ⟨by simpa [r] using h1, by simpa [r] using h2⟩
  have hrY : IsCx (r * Y * star r) := by
    constructor
    · simp [r]; linear_combination (-Y.imJ) * hn
    · simp [r]; linear_combination (-Y.imK) * hn
  set t : ℝ := (Real.sqrt (normSq r))⁻¹
  refine ⟨(t : ℍ) * r, ?_, ?_⟩
  · rw [map_mul, normSq_coe, inv_pow, Real.sq_sqrt normSq_nonneg, inv_mul_cancel₀ hr]
  · unfold ConjCx
    have := hrY.real_mul (t * t)
    rw [star_mul, Quaternion.star_coe]
    simp only [coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, Quaternion.coe_mul] at this ⊢
    exact this

/-- If all quotients `w̄ₗ wᵢ` become complex after conjugation by `c`, then a unit multiple of `w`
becomes complex after twisting by `c`. -/
theorem exists_unit_of_pivot {k : ℕ} {c : ℍ} (hc : normSq c = 1) {w : Fin k → ℍ} {l : Fin k}
    (hl : w l ≠ 0) (h : ∀ i, ConjCx c (star (w l) * w i)) :
    ∃ q : ℍ, normSq q = 1 ∧ ∀ i, IsCx (q * w i * star c) := by
  have hN : normSq (w l) ≠ 0 := fun h => hl (normSq_eq_zero.mp h)
  set t : ℝ := (Real.sqrt (normSq (w l)))⁻¹
  refine ⟨(t : ℍ) * (c * star (w l)), ?_, fun i => ?_⟩
  · rw [map_mul, map_mul, normSq_coe, normSq_star, hc, one_mul, inv_pow,
      Real.sq_sqrt normSq_nonneg, inv_mul_cancel₀ hN]
  · have := (h i).real_mul t
    unfold ConjCx at this
    simp only [coe_mul_eq_smul, smul_mul_assoc, mul_smul_comm, mul_assoc] at this ⊢
    exact this

/-- Quotients relative to one pivot coordinate give all quotients. -/
theorem conjCx_of_pivot {k : ℕ} {c : ℍ} (hc : normSq c = 1) {w : Fin k → ℍ} {l : Fin k}
    (hl : w l ≠ 0) (h : ∀ i, ConjCx c (star (w l) * w i)) (i j : Fin k) :
    ConjCx c (star (w i) * w j) := by
  have hN : normSq (w l) ≠ 0 := fun h => hl (normSq_eq_zero.mp h)
  have e : star (w i) * w j =
      (((normSq (w l))⁻¹ : ℝ) : ℍ) * (star (star (w l) * w i) * (star (w l) * w j)) := by
    rw [star_mul, star_star, show star (w i) * w l * (star (w l) * w j) =
      star (w i) * (w l * star (w l)) * w j by noncomm_ring, self_mul_star, ← coe_commutes,
      ← mul_assoc, ← mul_assoc, ← coe_mul, inv_mul_cancel₀ hN, coe_one, one_mul]
  rw [e]; exact ((h i).star_mem.mul hc (h j)).real_mul _

variable {S : Set (Fin 3 → ℍ)} (hS : IsCoordSystem 3 S)
include hS

/-- **Roots without zero coordinates.** -/
theorem IsCoordSystem.pattern_three {w : Fin 3 → ℍ} (hw : w ∈ S) (hne : ∀ i, w i ≠ 0) :
    (∃ a, normSq (w a) = 1 / 2 ∧ ∀ b, b ≠ a → normSq (w b) = 1 / 4) ∨
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ normSq (w a) = (3 - Real.sqrt 5) / 8 ∧
      normSq (w b) = 1 / 4 ∧ normSq (w c) = (3 + Real.sqrt 5) / 8) := by
  refine triple_pattern (m := fun i => normSq (w i)) (fun j => ?_) (fun j => ?_) ?_ ?_
  · have := hS.angle _ (hS.basis_mem j) _ hw
    rwa [cinner_cbasis] at this
  · exact lt_of_le_of_ne normSq_nonneg fun h => hne j (normSq_eq_zero.mp h.symm)
  · have := hS.norm_eq w hw
    rwa [Fin.sum_univ_three] at this
  · have := hS.isAngle_partial hw {0, 1}
    rwa [Finset.sum_pair (by decide)] at this

omit hS in
theorem cinner_cbasis_right (w : Fin 3 → ℍ) (c : Fin 3) : cinner w (cbasis c) = star (w c) := by
  simp [cinner, cbasis]

/-- **The phase of a root with a coordinate of norm `1/2`.** If `|w_c|² = 1/2` and `|wₐ|² = 1/4`,
the reflection of `e_c` in `w` is `(-2 w̄_c wᵢ)ᵢ` with `c`-th coordinate `0`; so `4 w̄ₐ w_b` is a
phase. -/
theorem IsCoordSystem.isPhase_of_half {w : Fin 3 → ℍ} (hw : w ∈ S) {a b c : Fin 3} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : normSq (w a) = 1 / 4) (hc : normSq (w c) = 1 / 2) :
    IsPhase S (4 * star (w a) * w b) := by
  have h := hS.refl_mem _ hw _ (hS.basis_mem c)
  rw [cinner_cbasis_right] at h
  have hcc : star (w c) * w c = ((1 / 2 : ℝ) : ℍ) := by rw [star_mul_self, hc]
  have hph := hS.isPhase_of_pair h hab (by
      simp only [cbasis, hac, ↓reduceIte, zero_sub, normSq_neg, map_mul, normSq_star, hc, ha]
      rw [two_coe, normSq_coe]; norm_num) (fun i hia hib => by
      have hi : i = c := by fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      subst hi
      simp only [cbasis, ↓reduceIte]
      rw [mul_assoc, hcc, two_coe, ← coe_mul]; norm_num)
  convert hph using 1
  have hc' : w c * star (w c) = ((1 / 2 : ℝ) : ℍ) := by rw [self_mul_star, hc]
  simp only [cbasis, hac, hbc, ↓reduceIte, zero_sub, star_neg, star_mul, star_star, neg_mul,
    mul_neg, neg_neg]
  rw [show star (2 : ℍ) = 2 by simp,
    show (2 : ℍ) * (star (w a) * (w c * 2)) * (2 * star (w c) * w b) =
      8 * star (w a) * (w c * star (w c)) * w b by noncomm_ring, hc',
    show (8 : ℍ) = ((8 : ℝ) : ℍ) by norm_cast, show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast]
  simp only [coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc, smul_smul]
  norm_num

/-- **Two roots of pattern `(1/4, 1/4, 1/2)`.** If `(1/2, σ/2, y)` and `(1/2, σ'/2, y')` are
roots with `σ, σ' = ±1` and `|y|² = |y'|² = 1/2`, then `y' = v y` for a phase `v`: with
`c = y' ȳ`, the reflection of `(1/2, -σ/2, y')` in `(1/2, σ/2, y)` is `(1/2 - c, -σ (1/2 + c), 0)`.
It is a multiple of `e₁` or `e₀` (then `2c = ±1`), or it has two coordinates of norm `1/2`; then
`Re c = 0` and its phase is `∓2σc`. -/
theorem IsCoordSystem.eq_phase_of_half {σ σ' : ℝ} {y y' : ℍ}
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hy : normSq y = 1 / 2)
    (hy' : normSq y' = 1 / 2) (hw : ![((1 / 2 : ℝ) : ℍ), ((σ / 2 : ℝ) : ℍ), y] ∈ S)
    (hw' : ![((1 / 2 : ℝ) : ℍ), ((σ' / 2 : ℝ) : ℍ), y'] ∈ S) : ∃ v, IsPhase S v ∧ y' = v * y := by
  have hu : ![((1 / 2 : ℝ) : ℍ), ((-σ / 2 : ℝ) : ℍ), y'] ∈ S := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · convert hS.neg_mem hw' 1 using 1; funext i; fin_cases i <;> norm_num
    · convert hw' using 3
    · convert hw' using 3; norm_num
    · convert hS.neg_mem hw' 1 using 1; funext i; fin_cases i <;> norm_num
  set c := y' * star y with hc_def
  have hcn : normSq c = 1 / 4 := by rw [hc_def, map_mul, normSq_star, hy, hy']; norm_num
  have hyy : star y * y = ((1 / 2 : ℝ) : ℍ) := by rw [star_mul_self, hy]
  have hcy : 2 * c * y = y' := by
    rw [hc_def, mul_assoc, mul_assoc, hyy, two_coe, ← coe_commutes, ← mul_assoc, ← coe_mul]
    norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hin : cinner ![((1 / 2 : ℝ) : ℍ), ((σ / 2 : ℝ) : ℍ), y]
      ![((1 / 2 : ℝ) : ℍ), ((-σ / 2 : ℝ) : ℍ), y'] = c := by
    simp only [cinner, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Quaternion.star_coe, ← coe_mul]
    rw [← Quaternion.coe_add, show (1 / 2 : ℝ) * (1 / 2) + -σ / 2 * (σ / 2) = 0 by
      linear_combination -hσ2 / 4, Quaternion.coe_zero, zero_add]
  have hr := hS.refl_mem _ hw _ hu
  rw [hin] at hr
  set R : Fin 3 → ℍ := fun i => ![((1 / 2 : ℝ) : ℍ), ((-σ / 2 : ℝ) : ℍ), y'] i -
    2 * c * ![((1 / 2 : ℝ) : ℍ), ((σ / 2 : ℝ) : ℍ), y] i with hR
  have R0 : R 0 = ((1 / 2 : ℝ) : ℍ) - c := by
    show ((1 / 2 : ℝ) : ℍ) - 2 * c * ((1 / 2 : ℝ) : ℍ) = _
    rw [two_coe, ← coe_commutes, ← mul_assoc, ← coe_mul]; norm_num
  have R1 : R 1 = ((-σ : ℝ) : ℍ) * (((1 / 2 : ℝ) : ℍ) + c) := by
    show ((-σ / 2 : ℝ) : ℍ) - 2 * c * ((σ / 2 : ℝ) : ℍ) = _
    rw [two_coe]; ext <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;> ring
  have R2 : R 2 = 0 := by
    show y' - 2 * c * y = 0
    rw [hcy, sub_self]
  have hσ0 : ((-σ : ℝ) : ℍ) ≠ 0 := by
    intro h
    have := congrArg (fun q : ℍ => q.re) h
    simp at this
    rcases hσ with rfl | rfl <;> norm_num at this
  clear_value R c
  rcases hS.support R hr with hne | ⟨l, hl, hrest⟩ | ⟨l, m, hlm, hl, hm, hrest⟩
  · exact absurd R2 (hne 2)
  · have h01 : R 0 = 0 ∨ R 1 = 0 := by
      fin_cases l
      · exact Or.inr (hrest 1 (by decide))
      · exact Or.inl (hrest 0 (by decide))
      · exact Or.inl (hrest 0 (by decide))
    rcases h01 with h0 | h1
    · refine ⟨1, hS.isPhase_one, ?_⟩
      rw [R0, sub_eq_zero] at h0
      rw [← hcy, ← h0, two_coe, ← coe_mul]; norm_num
    · refine ⟨-1, hS.isPhase_neg hS.isPhase_one, ?_⟩
      rw [R1] at h1
      have hc : c = -((1 / 2 : ℝ) : ℍ) :=
        eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h1).resolve_left hσ0)
      rw [← hcy, hc, mul_neg, neg_mul, two_coe, ← coe_mul]; norm_num
  · have hR2 : ∀ i, normSq (R i) = 1 / 2 → i ≠ 2 := fun i hi h2 => by
      subst h2; rw [R2, map_zero] at hi; norm_num at hi
    have hl2 := hR2 l hl
    have hm2 := hR2 m hm
    have hlm' : (l = 0 ∧ m = 1) ∨ (l = 1 ∧ m = 0) := by omega
    have hR0 : normSq (R 0) = 1 / 2 := by
      rcases hlm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl
      · exact hm
    rw [R0] at hR0
    simp only [normSq_def'] at hcn hR0
    have hc0 : c.re = 0 := by
      simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div] at hR0; nlinarith
    rw [hc0] at hcn
    have hph := hS.isPhase_of_pair hr hlm hl hrest
    refine ⟨2 * c, ?_, hcy.symm⟩
    have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsPhase S ((s : ℍ) * (2 * c)) → IsPhase S (2 * c) := by
      rintro s (rfl | rfl) h
      · simpa using h
      · simpa using hS.isPhase_neg h
    rcases hlm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine key (-σ) (by rcases hσ with rfl | rfl <;> norm_num) ?_
      convert hph using 1
      rw [R0, R1, two_coe]
      rcases hσ with rfl | rfl <;> ext <;>
        simp [hc0, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;>
        first | ring1 | linear_combination 2 * hcn | linear_combination -2 * hcn
    · refine key σ hσ ?_
      convert hph using 1
      rw [R0, R1, two_coe]
      rcases hσ with rfl | rfl <;> ext <;>
        simp [hc0, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;>
        first | ring1 | linear_combination 2 * hcn | linear_combination -2 * hcn

/-- **Two roots of pattern `(1/4, 1/4, 1/2)` with phases `±1`.** In
`SymplecticReflectionGroup.IsCoordSystem.eq_phase_of_half`, `y' = ±y`. -/
theorem IsCoordSystem.eq_pm_of_half (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) {σ σ' : ℝ} {y y' : ℍ}
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hy : normSq y = 1 / 2)
    (hy' : normSq y' = 1 / 2) (hw : ![((1 / 2 : ℝ) : ℍ), ((σ / 2 : ℝ) : ℍ), y] ∈ S)
    (hw' : ![((1 / 2 : ℝ) : ℍ), ((σ' / 2 : ℝ) : ℍ), y'] ∈ S) : y' = y ∨ y' = -y := by
  obtain ⟨v, hv, rfl⟩ := hS.eq_phase_of_half hσ hσ' hy hy' hw hw'
  rcases (hP v).mp hv with rfl | rfl
  · left; rw [one_mul]
  · right; rw [neg_one_mul]

/-- **Golden roots.** Let `(z₀, 1/2, z₂)` be a root with `|z₀|² = g₋`, `|z₂|² = g₊`. The angles
with `(e₁ ± e₂)/√2` give `Re z₂ = -ε (1 + √5)/8` with `ε = ±1`. For `c = (1 - √5)/4` the reflection
of `(z₀, ε z₂, ε/2)` in it is the root `((1 - 2c) z₀, ε z₂ - c, ε/2 - 2c z₂)`, of pattern
`(1/4, 1/2, 1/4)`. -/
theorem IsCoordSystem.golden_refl {z₀ z₂ : ℍ} (h0 : normSq z₀ = (3 - Real.sqrt 5) / 8)
    (h2 : normSq z₂ = (3 + Real.sqrt 5) / 8) (hz : ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] ∈ S) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ![(((1 + Real.sqrt 5) / 2 : ℝ) : ℍ) * z₀, (ε : ℍ) * z₂ - (((1 - Real.sqrt 5) / 4 : ℝ) : ℍ),
        ((ε / 2 : ℝ) : ℍ) - (((1 - Real.sqrt 5) / 2 : ℝ) : ℍ) * z₂] ∈ S ∧
      normSq ((((1 + Real.sqrt 5) / 2 : ℝ) : ℍ) * z₀) = 1 / 4 ∧
      normSq ((ε : ℍ) * z₂ - (((1 - Real.sqrt 5) / 4 : ℝ) : ℍ)) = 1 / 2 ∧
      normSq (((ε / 2 : ℝ) : ℍ) - (((1 - Real.sqrt 5) / 2 : ℝ) : ℍ) * z₂) = 1 / 4 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  obtain ⟨p1, p2⟩ := hS.isAngle_pm hz (show (1 : Fin 3) ≠ 2 by decide)
  have hre : (star ((1 / 2 : ℝ) : ℍ) * z₂).re = z₂.re / 2 := by
    rw [Quaternion.star_coe, coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]; ring
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, normSq_coe, h2, hre] at p1 p2
  have hpm := pm_golden (t := z₂.re / 2) (by convert p1 using 1; ring) (by convert p2 using 1; ring)
  obtain ⟨ε, hε, hεre⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ z₂.re = -ε * (1 + Real.sqrt 5) / 8 := by
    rcases hpm with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [map_mul, normSq_coe, h0]; nlinarith
  · simp only [normSq_def'] at h2
    rcases hε with rfl | rfl <;> simp [normSq_def', -Quaternion.coe_div, -Quaternion.coe_inv,
      -one_div] <;> nlinarith [h2, hεre]
  · simp only [normSq_def'] at h2
    rcases hε with rfl | rfl <;> simp [normSq_def', -Quaternion.coe_div, -Quaternion.coe_inv,
      -one_div] <;> nlinarith [h2, hεre]
  have hu : ![z₀, (ε : ℍ) * z₂, ((ε / 2 : ℝ) : ℍ)] ∈ S := by
    have hs := hS.swap_mem hz 1 2
    rcases hε with rfl | rfl
    · convert hs using 1; funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    · convert hS.neg_mem (hS.neg_mem hs 1) 2 using 1
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def, neg_div]
  have hin : cinner ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] ![z₀, (ε : ℍ) * z₂, ((ε / 2 : ℝ) : ℍ)] =
      (((1 - Real.sqrt 5) / 4 : ℝ) : ℍ) := by
    simp only [normSq_def'] at h0
    simp only [cinner, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rcases hε with rfl | rfl <;>
      ext <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;> nlinarith [h0, hεre]
  have hr := hS.refl_mem _ hz _ hu
  rw [hin] at hr
  convert hr using 1
  funext i
  fin_cases i <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;>
    first
    | (rw [two_coe]; ext <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div] <;> ring)
    | (left; rw [two_coe, ← Quaternion.coe_mul]; congr 1; ring)

/-- **Normal form of a root of pattern `(1/4, 1/4, 1/2)`.** With phases `±1`, `w₁ = σ w₀` for
`σ = ±1`, and `2 w̄₀ w = (1/2, σ/2, 2 w̄₀ w₂)` is a root. -/
theorem IsCoordSystem.half_normal (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) {w : Fin 3 → ℍ} (hw : w ∈ S)
    (h0 : normSq (w 0) = 1 / 4) (h2 : normSq (w 2) = 1 / 2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ w 1 = (σ : ℍ) * w 0 ∧
      ![((1 / 2 : ℝ) : ℍ), ((σ / 2 : ℝ) : ℍ), 2 * star (w 0) * w 2] ∈ S := by
  have hph := (hP _).mp (hS.isPhase_of_half hw (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) h0 h2)
  obtain ⟨σ, hσ, hσeq⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 4 * star (w 0) * w 1 = (σ : ℍ) := by
    rcases hph with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  have h00 : w 0 * star (w 0) = ((1 / 4 : ℝ) : ℍ) := by rw [self_mul_star, h0]
  have h1 : w 1 = (σ : ℍ) * w 0 := by
    have : w 0 * (4 * star (w 0) * w 1) = w 1 := by
      rw [show w 0 * (4 * star (w 0) * w 1) = 4 * (w 0 * star (w 0)) * w 1 by noncomm_ring, h00,
        show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, ← coe_mul]; norm_num
    rw [← this, hσeq, ← coe_commutes]
  refine ⟨σ, hσ, h1, ?_⟩
  have hq : normSq (2 * star (w 0)) = 1 := by
    rw [map_mul, normSq_star, h0, two_coe, normSq_coe]; norm_num
  have hs00 : 2 * star (w 0) * w 0 = ((1 / 2 : ℝ) : ℍ) := by
    rw [mul_assoc, star_mul_self, h0, two_coe, ← coe_mul]; norm_num
  convert hS.smul_mem _ hw _ hq using 1
  funext i
  fin_cases i
  · simp [hs00]
  · show ((σ / 2 : ℝ) : ℍ) = 2 * star (w 0) * w 1
    rw [h1, coe_commutes, ← mul_assoc, hs00, ← coe_mul]
    congr 1; ring
  · simp

/-- **The axis of a root of pattern `(1/4, 1/4, 1/2)`.** Two such roots `w, w'` (with the `1/2`
in the last coordinate) satisfy `w̄'₀ w'₂ = ± w̄₀ w₂`. -/
theorem IsCoordSystem.half_axis (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) {w w' : Fin 3 → ℍ}
    (hw : w ∈ S) (hw' : w' ∈ S) (h0 : normSq (w 0) = 1 / 4) (h2 : normSq (w 2) = 1 / 2)
    (h0' : normSq (w' 0) = 1 / 4) (h2' : normSq (w' 2) = 1 / 2) :
    star (w' 0) * w' 2 = star (w 0) * w 2 ∨ star (w' 0) * w' 2 = -(star (w 0) * w 2) := by
  obtain ⟨σ, hσ, -, hn⟩ := hS.half_normal hP hw h0 h2
  obtain ⟨σ', hσ', -, hn'⟩ := hS.half_normal hP hw' h0' h2'
  have hy : ∀ v : Fin 3 → ℍ, normSq (v 0) = 1 / 4 → normSq (v 2) = 1 / 2 →
      normSq (2 * star (v 0) * v 2) = 1 / 2 := fun v a b => by
    rw [map_mul, map_mul, normSq_star, a, b, two_coe, normSq_coe]; norm_num
  rcases hS.eq_pm_of_half hP hσ hσ' (hy w h0 h2) (hy w' h0' h2') hn hn' with h | h
  · left
    have := congrArg (fun x => ((1 / 2 : ℝ) : ℍ) * x) h
    simp only [mul_assoc] at this
    rwa [← mul_assoc, ← mul_assoc, two_coe, ← coe_mul, ← mul_assoc, ← coe_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, coe_one, one_mul, one_mul] at this
  · right
    have := congrArg (fun x => ((1 / 2 : ℝ) : ℍ) * x) h
    simp only [mul_assoc, mul_neg] at this
    rwa [← mul_assoc, ← mul_assoc, two_coe, ← coe_mul, ← mul_assoc, ← coe_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, coe_one, one_mul, one_mul] at this

omit hS in
theorem exists_others_three (p : Fin 3) : ∃ a b : Fin 3, a ≠ b ∧ a ≠ p ∧ b ≠ p := by
  fin_cases p
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- Rearranging the coordinates of a root. -/
theorem IsCoordSystem.perm3_mem {v : Fin 3 → ℍ} (hv : v ∈ S) {a b p : Fin 3} (hab : a ≠ b)
    (hap : a ≠ p) (hbp : b ≠ p) : ![v a, v b, v p] ∈ S := by
  have hf : Function.Injective ![a, b, p] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  convert hS.perm_mem hv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf)) using 1
  funext i; fin_cases i <;> rfl

/-- **Quotients of a root of pattern `(1/4, 1/4, 1/2)`.** Let `w⁰` be a root with
`|w⁰₀|² = |w⁰₁|² = 1/4`, `|w⁰₂|² = 1/2`, and let `c` make `w̄⁰₀ w⁰₂` complex. Then for every root `v`
with `|v_p|² = 1/2` and the other coordinates of norm `1/4`, `c` makes all `v̄_p vᵢ` complex. -/
theorem IsCoordSystem.conjCx_half (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) {c : ℍ} (hc : normSq c = 1)
    {w : Fin 3 → ℍ} (hw : w ∈ S) (h0 : normSq (w 0) = 1 / 4) (h2 : normSq (w 2) = 1 / 2)
    (hY : ConjCx c (star (w 0) * w 2)) {v : Fin 3 → ℍ} (hv : v ∈ S) {p : Fin 3}
    (hp : normSq (v p) = 1 / 2) (hq : ∀ i, i ≠ p → normSq (v i) = 1 / 4) (i : Fin 3) :
    ConjCx c (star (v p) * v i) := by
  by_cases hip : i = p
  · subst hip; rw [star_mul_self]; exact conjCx_coe hc _
  obtain ⟨b, hbi, hbp⟩ := exists_third le_rfl i p
  have hu := hS.perm3_mem hv hbi.symm hip hbp
  have ax := hS.half_axis hP hw hu h0 h2 (by simpa using hq i hip) (by simpa using hp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at ax
  have h : ConjCx c (star (v i) * v p) := by
    rcases ax with e | e
    · rw [e]; exact hY
    · rw [e]; simpa using hY.real_mul (-1)
  simpa using h.star_mem

/-- **The normalized golden root.** -/
theorem IsCoordSystem.golden_normal {v : Fin 3 → ℍ} (hv : v ∈ S) {a b e : Fin 3} (hab : a ≠ b)
    (hae : a ≠ e) (hbe : b ≠ e) (hb : normSq (v b) = 1 / 4) :
    ![2 * star (v b) * v a, ((1 / 2 : ℝ) : ℍ), 2 * star (v b) * v e] ∈ S := by
  have hq : normSq (2 * star (v b)) = 1 := by
    rw [map_mul, normSq_star, hb, two_coe, normSq_coe]; norm_num
  convert hS.perm3_mem (hS.smul_mem _ hv _ hq) hab hae hbe using 1
  funext i; fin_cases i
  · rfl
  · show ((1 / 2 : ℝ) : ℍ) = 2 * star (v b) * v b
    rw [mul_assoc, star_mul_self, hb, two_coe, ← coe_mul]; norm_num
  · rfl

/-- **Golden roots become complex.** If `c` makes the quotients of all roots of pattern
`(1/4, 1/4, 1/2)` complex, it makes the coordinates of a normalized golden root complex. -/
theorem IsCoordSystem.conjCx_golden {c : ℍ} (hc : normSq c = 1)
    (hA : ∀ v ∈ S, ∀ p, normSq (v p) = 1 / 2 → (∀ i, i ≠ p → normSq (v i) = 1 / 4) →
      ∀ i, ConjCx c (star (v p) * v i))
    {z₀ z₂ : ℍ} (h0 : normSq z₀ = (3 - Real.sqrt 5) / 8) (h2 : normSq z₂ = (3 + Real.sqrt 5) / 8)
    (hz : ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] ∈ S) : ConjCx c z₀ ∧ ConjCx c z₂ := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  obtain ⟨ε, hε, hr, hn0, hn1, hn2⟩ := hS.golden_refl h0 h2 hz
  obtain ⟨r, hr_def⟩ : ∃ r : Fin 3 → ℍ, r = ![(((1 + Real.sqrt 5) / 2 : ℝ) : ℍ) * z₀,
      (ε : ℍ) * z₂ - (((1 - Real.sqrt 5) / 4 : ℝ) : ℍ),
      ((ε / 2 : ℝ) : ℍ) - (((1 - Real.sqrt 5) / 2 : ℝ) : ℍ) * z₂] := ⟨_, rfl⟩
  have e0 : r 0 = (((1 + Real.sqrt 5) / 2 : ℝ) : ℍ) * z₀ := by rw [hr_def]; rfl
  have e1 : r 1 = (ε : ℍ) * z₂ - (((1 - Real.sqrt 5) / 4 : ℝ) : ℍ) := by rw [hr_def]; rfl
  have e2 : r 2 = ((ε / 2 : ℝ) : ℍ) - (((1 - Real.sqrt 5) / 2 : ℝ) : ℍ) * z₂ := by rw [hr_def]; rfl
  rw [← hr_def] at hr
  rw [← e0] at hn0
  rw [← e1] at hn1
  rw [← e2] at hn2
  have hne : ∀ x : ℍ, normSq x ≠ 0 → x ≠ 0 := fun x hx h => hx (by rw [h, map_zero])
  have hr1 : r 1 ≠ 0 := hne _ (by rw [hn1]; norm_num)
  have piv := hA r hr 1 hn1 (fun i hi => by
    fin_cases i
    · exact hn0
    · exact absurd rfl hi
    · exact hn2)
  have all := conjCx_of_pivot hc hr1 piv
  -- `d r₁ + ε r₂` is the real number `1/2 - d (1 - √5)/4`
  set d : ℝ := (1 - Real.sqrt 5) / 2
  have hκ : (d : ℍ) * r 1 + (ε : ℍ) * r 2 = ((1 / 2 - d * ((1 - Real.sqrt 5) / 4) : ℝ) : ℍ) := by
    rw [e1, e2]
    rcases hε with rfl | rfl <;> ext <;> simp [d, -Quaternion.coe_div, -Quaternion.coe_inv,
      -one_div] <;> ring
  have hκ0 : (1 / 2 - d * ((1 - Real.sqrt 5) / 4) : ℝ) ≠ 0 := by simp only [d]; nlinarith
  have hs : ConjCx c (star (r 0) * ((d : ℍ) * r 1 + (ε : ℍ) * r 2)) := by
    rw [mul_add, ← mul_assoc, ← coe_commutes, mul_assoc, ← mul_assoc _ (ε : ℍ), ← coe_commutes,
      mul_assoc]
    exact ((all 0 1).real_mul d).add ((all 0 2).real_mul ε)
  rw [hκ, ← coe_commutes] at hs
  have hcoe : ∀ t : ℝ, t ≠ 0 → (t : ℍ) ≠ 0 := fun t ht h => ht (by simpa using congrArg QuaternionAlgebra.re h)
  have h0' : ConjCx c (star (r 0)) := ConjCx.of_mul_left hc (conjCx_coe hc _) hs (hcoe _ hκ0)
  have hz0 : ConjCx c z₀ := by
    have := h0'.star_mem
    rw [star_star, e0] at this
    exact ConjCx.of_mul_left hc (conjCx_coe hc _) this (hcoe _ (by positivity))
  refine ⟨hz0, ?_⟩
  have h1' : ConjCx c (r 1) :=
    ConjCx.of_mul_left hc h0' (all 0 1) (star_ne_zero.mpr (hne _ (by rw [hn0]; norm_num)))
  have : ConjCx c ((ε : ℍ) * z₂) := by
    have := h1'.add (conjCx_coe hc ((1 - Real.sqrt 5) / 4))
    rwa [e1, sub_add_cancel] at this
  exact ConjCx.of_mul_left hc (conjCx_coe hc _) this (hcoe _ (by rcases hε with rfl | rfl <;> norm_num))

/-- **No coordinate system in rank 3 with phases `±1`.** -/
theorem IsCoordSystem.not_phC2 (hP : ∀ u, IsPhase S u ↔ u ∈ phC2) : False := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  -- a root of pattern `(1/4, 1/4, 1/2)`
  obtain ⟨w, hw, h0, h2⟩ : ∃ w ∈ S, normSq (w 0) = 1 / 4 ∧ normSq (w 2) = 1 / 2 := by
    obtain ⟨v, hv, hne⟩ := hS.full_mem
    rcases hS.pattern_three hv hne with ⟨p, hp, hq⟩ | ⟨a, b, e, hab, hae, hbe, ha, hb, he⟩
    · obtain ⟨a, b, hab, hap, hbp⟩ := exists_others_three p
      exact ⟨_, hS.perm3_mem hv hab hap hbp, by simpa using hq a hap, by simpa using hp⟩
    · have hg := hS.golden_normal hv hab hae hbe hb
      have hn : ∀ x, normSq (2 * star (v b) * v x) = 4 * (1 / 4) * normSq (v x) := fun x => by
        rw [map_mul, map_mul, normSq_star, hb, two_coe, normSq_coe]; norm_num
      obtain ⟨ε, -, hr, hn0, hn1, hn2⟩ := hS.golden_refl (by rw [hn, ha]; ring)
        (by rw [hn, he]; ring) hg
      exact ⟨_, hS.perm3_mem hr (a := 0) (b := 2) (p := 1) (by decide) (by decide) (by decide),
        by simpa using hn0, by simpa using hn1⟩
  obtain ⟨c, hc, hY⟩ := exists_conjCx (star (w 0) * w 2)
  have hA : ∀ v ∈ S, ∀ p, normSq (v p) = 1 / 2 → (∀ i, i ≠ p → normSq (v i) = 1 / 4) →
      ∀ i, ConjCx c (star (v p) * v i) := fun v hv p hp hq =>
    hS.conjCx_half hP hc hw h0 h2 hY hv hp hq
  have hzero : ∀ x y : ℍ, y = 0 → ConjCx c (x * y) := fun x y h => by
    have := conjCx_coe hc 0
    rwa [h, mul_zero, ← Quaternion.coe_zero]
  have hnz : ∀ x : ℍ, normSq x ≠ 0 → x ≠ 0 := fun x hx h => hx (by rw [h, map_zero])
  have h20 : (2 : ℍ) ≠ 0 := hnz _ (by rw [two_coe, normSq_coe]; norm_num)
  apply hS.not_complex
  refine ⟨fun _ => star c, fun _ => by rw [normSq_star, hc], fun v hv => ?_⟩
  rcases hS.support v hv with hne | ⟨l, hl, hrest⟩ | ⟨l, m, hlm, hl, hm, hrest⟩
  · rcases hS.pattern_three hv hne with ⟨p, hp, hq⟩ | ⟨a, b, e, hab, hae, hbe, ha, hb, he⟩
    · exact exists_unit_of_pivot hc (hne p) (hA v hv p hp hq)
    · have hn : ∀ x, normSq (2 * star (v b) * v x) = 4 * (1 / 4) * normSq (v x) := fun x => by
        rw [map_mul, map_mul, normSq_star, hb, two_coe, normSq_coe]; norm_num
      obtain ⟨ha', he'⟩ := hS.conjCx_golden hc hA (by rw [hn, ha]; ring) (by rw [hn, he]; ring)
        (hS.golden_normal hv hab hae hbe hb)
      have h2c : ConjCx c (2 : ℍ) := by rw [two_coe]; exact conjCx_coe hc 2
      refine exists_unit_of_pivot hc (hne b) fun i => ?_
      have : i = a ∨ i = b ∨ i = e := by omega
      rcases this with rfl | rfl | rfl
      · rw [mul_assoc] at ha'; exact ConjCx.of_mul_left hc h2c ha' h20
      · rw [star_mul_self]; exact conjCx_coe hc _
      · rw [mul_assoc] at he'; exact ConjCx.of_mul_left hc h2c he' h20
  · refine exists_unit_of_pivot hc (hnz _ (by rw [hl]; norm_num)) fun i => ?_
    by_cases hi : i = l
    · subst hi; rw [star_mul_self]; exact conjCx_coe hc _
    · exact hzero _ _ (hrest i hi)
  · refine exists_unit_of_pivot hc (hnz _ (by rw [hl]; norm_num)) fun i => ?_
    by_cases hi : i = l
    · subst hi; rw [star_mul_self]; exact conjCx_coe hc _
    by_cases him : i = m
    · subst him
      have hph := (hP _).mp (hS.isPhase_of_pair hv hlm hl hrest)
      have h2 : ConjCx c (2 * (star (v l) * v i)) := by
        rw [← mul_assoc]
        rcases hph with h | h <;> rw [h]
        · simpa using conjCx_coe hc 1
        · simpa using conjCx_coe hc (-1)
      exact ConjCx.of_mul_left hc (by rw [two_coe]; exact conjCx_coe hc 2) h2 h20
    · exact hzero _ _ (hrest i hi him)

end SymplecticReflectionGroup
