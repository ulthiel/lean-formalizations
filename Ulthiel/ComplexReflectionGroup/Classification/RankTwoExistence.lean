/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.RankTwoGroups

/-!
# Existence and distinctness of the primitive reflection groups of rank two

The groups `G₄, …, G₂₂` of `RankTwoGroups` (`stGroup`) are finite primitive unitary reflection
groups (`stGroup_spec`), their product with the scalars is the model group of their type
(`stGroup_sup_scalars`), and they are pairwise non-conjugate in the unitary group
(`stGroup_not_conj`) and not of the form `G(m, p, 2)` (`stGroup_ne_monomialGroup`). The invariants
which separate them are collected in `stGroup_invariants`.

With `RankTwoGroups` this completes the case of primitive groups of rank `2` in the classification
of Shephard and Todd. The groups are those of [LT, Tables 6.1–6.3]; the arguments are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped Pointwise

set_option linter.unusedSimpArgs false

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Coordinates

variable {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include he₁ he₂ h₁₂

omit he₂ in
theorem inner_e₁_pair (p q : ℂ) : inner ℂ e₁ (p • e₁ + q • e₂) = p := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁, h₁₂]
  simp

omit he₁ in
theorem inner_e₂_pair (p q : ℂ) : inner ℂ e₂ (p • e₁ + q • e₂) = q := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₂,
    inner_eq_zero_symm.mp h₁₂]
  simp

omit he₂ in
/-- The reflection with root `e₁` in coordinates. -/
theorem reflSet_e₁_apply {ζ : ℂ} {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet e₁ ζ) (p q : ℂ) :
    r (p • e₁ + q • e₂) = (ζ * p) • e₁ + q • e₂ := by
  have h : inner ℂ e₁ (p • e₁ + q • e₂) = p := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁, h₁₂]
    simp
  rw [hr, h]
  module

/-- The reflection with root `√c e₁ + √(1 - c) e₂` in coordinates. -/
theorem reflSet_normRoot_apply {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {ζ : ℂ} {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet (normRoot e₁ e₂ c) ζ) (p q : ℂ) :
    r (p • e₁ + q • e₂) = (p + (ζ - 1) * (c * p + ((√c * √(1 - c) : ℝ) : ℂ) * q)) • e₁ +
      (q + (ζ - 1) * (((√c * √(1 - c) : ℝ) : ℂ) * p + (1 - c) * q)) • e₂ := by
  set α : ℂ := ((√c : ℝ) : ℂ)
  set β : ℂ := ((√(1 - c) : ℝ) : ℂ)
  have hα : α * α = c := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc0]
  have hβ : β * β = 1 - c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have hαβ : α * β = ((√c * √(1 - c) : ℝ) : ℂ) := by push_cast; ring
  have hin : inner ℂ (normRoot e₁ e₂ c) (p • e₁ + q • e₂) = α * p + β * q := by
    rw [normRoot, inner_add_left, inner_smul_left, inner_smul_left, inner_e₁_pair he₁ h₁₂,
      inner_e₂_pair he₂ h₁₂]
    simp [α, β]
  have e1 : p + (ζ - 1) * (c * p + ((√c * √(1 - c) : ℝ) : ℂ) * q) =
      p + (ζ - 1) * (α * p + β * q) * α := by
    rw [← hαβ]; linear_combination (1 - ζ) * p * hα
  have e2 : q + (ζ - 1) * (((√c * √(1 - c) : ℝ) : ℂ) * p + (1 - c) * q) =
      q + (ζ - 1) * (α * p + β * q) * β := by
    rw [← hαβ]; linear_combination (1 - ζ) * q * hβ
  rw [hr, hin, normRoot, e1, e2]
  module

omit he₁ he₂ h₁₂ in
theorem pair_smul_eq {A B lam P Q : ℂ} (hA : A = lam * P) (hB : B = lam * Q) :
    A • e₁ + B • e₂ = lam • (P • e₁ + Q • e₂) := by
  rw [hA, hB]; module

end Coordinates

section Lines

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_span_singleton_linMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (g : V ≃ₗᵢ[ℂ] V) (x : V) : (ℂ ∙ x).map (linMap g) = ℂ ∙ g x := by
  rw [Submodule.map_span, Set.image_singleton, linMap_apply]

/-- If `g x = λ y` for a vector `x ≠ 0`, then `g` maps the line `ℂ x` to `ℂ y`. -/
theorem map_span_eq_of_apply_eq_smul {g : V ≃ₗᵢ[ℂ] V} {x y : V} {lam : ℂ} (hx : x ≠ 0)
    (h : g x = lam • y) : (ℂ ∙ x).map (linMap g) = ℂ ∙ y := by
  rw [map_span_singleton_linMap, h]
  have hlam : lam ≠ 0 := by
    rintro rfl
    rw [zero_smul, LinearIsometryEquiv.map_eq_zero_iff] at h
    exact hx h
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hlam) y

end Lines


section Constants

theorem zetaT_three_rel : zetaT 3 ^ 2 + zetaT 3 + 1 = 0 := by
  have := (zetaT_isPrimitiveRoot (t := 3) (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at this
  linear_combination this

theorem zetaT_five_rel :
    zetaT 5 ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := by
  have := (zetaT_isPrimitiveRoot (t := 5) (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at this
  linear_combination this

theorem sq_coe_sqrt_two : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem cT_nonneg (t : ℕ) : 0 ≤ cT t := by
  unfold cT; split_ifs <;> positivity

theorem cT_le_one (t : ℕ) : cT t ≤ 1 := by
  unfold cT
  have h5 : √5 ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  split_ifs <;> linarith

theorem coe_cT_three : ((cT 3 : ℝ) : ℂ) = 1 / 3 := by simp [cT]

theorem coe_cT_four : ((cT 4 : ℝ) : ℂ) = 1 / 2 := by simp [cT]

theorem coe_sqrt_cT_three : ((√(cT 3) * √(1 - cT 3) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) / 3 := by
  have : √(cT 3) * √(1 - cT 3) = √2 / 3 := by
    rw [← Real.sqrt_mul (cT_nonneg 3), show cT 3 * (1 - cT 3) = 2 / 9 by simp [cT]; norm_num,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 9), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [this]; push_cast; ring

theorem coe_sqrt_cT_four : ((√(cT 4) * √(1 - cT 4) : ℝ) : ℂ) = 1 / 2 := by
  have : √(cT 4) * √(1 - cT 4) = 1 / 2 := by
    rw [show 1 - cT 4 = cT 4 by simp [cT]; norm_num, Real.mul_self_sqrt (cT_nonneg 4)]
    simp [cT]
  rw [this]; push_cast; ring

/-- `√5 = 1 + 2 (ζ + ζ⁴)` for `ζ = exp(2πi/5)`. -/
theorem coe_sqrt_five : ((√5 : ℝ) : ℂ) = 1 + 2 * zetaT 5 + 2 * zetaT 5 ^ 4 := by
  have hz := zetaT_isPrimitiveRoot (t := 5) (by norm_num)
  have h4 : zetaT 5 ^ 4 = starRingEnd ℂ (zetaT 5) := by
    have hn : starRingEnd ℂ (zetaT 5) * zetaT 5 = 1 := by
      rw [Complex.conj_mul', norm_zetaT]; simp
    have h5 : zetaT 5 ^ 5 = 1 := hz.pow_eq_one
    linear_combination (-zetaT 5 ^ 4) * hn + starRingEnd ℂ (zetaT 5) * h5
  rw [h4]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, zetaT_re_five]
    norm_num; ring
  · simp [Complex.conj_im]

theorem coe_cT_five : ((cT 5 : ℝ) : ℂ) = (6 + 2 * zetaT 5 + 2 * zetaT 5 ^ 4) / 10 := by
  have : cT 5 = (5 + √5) / 10 := by simp [cT]
  rw [this]; push_cast; rw [coe_sqrt_five]; ring

theorem coe_sqrt_cT_five :
    ((√(cT 5) * √(1 - cT 5) : ℝ) : ℂ) = (1 + 2 * zetaT 5 + 2 * zetaT 5 ^ 4) / 5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : cT 5 * (1 - cT 5) = (√5 / 5) ^ 2 := by
    simp only [cT]; norm_num; linear_combination (-1 / 20 : ℝ) * h5
  have : √(cT 5) * √(1 - cT 5) = √5 / 5 := by
    rw [← Real.sqrt_mul (cT_nonneg 5), hc, Real.sqrt_sq (by positivity)]
  rw [this, Complex.ofReal_div, coe_sqrt_five]
  norm_num

end Constants

section Vertices

variable {e₁ e₂ : V}

/-- The four vertex vectors of the tetrahedral model. -/
noncomputable def vT (e₁ e₂ : V) : ℕ → V
  | 0 => (1 : ℂ) • e₁ + (0 : ℂ) • e₂
  | 1 => (1 : ℂ) • e₁ + ((√2 : ℝ) : ℂ) • e₂
  | 2 => (1 : ℂ) • e₁ + (((√2 : ℝ) : ℂ) * zetaT 3) • e₂
  | 3 => (1 : ℂ) • e₁ + (((√2 : ℝ) : ℂ) * zetaT 3 ^ 2) • e₂
  | _ => 0

/-- The six vertex vectors of the octahedral model. -/
noncomputable def vO (e₁ e₂ : V) : ℕ → V
  | 0 => (1 : ℂ) • e₁ + (0 : ℂ) • e₂
  | 1 => (0 : ℂ) • e₁ + (1 : ℂ) • e₂
  | 2 => (1 : ℂ) • e₁ + (1 : ℂ) • e₂
  | 3 => (1 : ℂ) • e₁ + (zetaT 4) • e₂
  | 4 => (1 : ℂ) • e₁ + (-1 : ℂ) • e₂
  | 5 => (1 : ℂ) • e₁ + (-zetaT 4) • e₂
  | _ => 0

/-- The twelve vertex vectors of the icosahedral model. -/
noncomputable def vI (e₁ e₂ : V) : ℕ → V
  | 0 => (1 : ℂ) • e₁ + (0 : ℂ) • e₂
  | 1 => (0 : ℂ) • e₁ + (1 : ℂ) • e₂
  | 2 => (1 : ℂ) • e₁ + (zetaT 5 + zetaT 5 ^ 4) • e₂
  | 3 => (1 : ℂ) • e₁ + (1 + zetaT 5 ^ 2) • e₂
  | 4 => (1 : ℂ) • e₁ + (zetaT 5 + zetaT 5 ^ 3) • e₂
  | 5 => (1 : ℂ) • e₁ + (zetaT 5 ^ 2 + zetaT 5 ^ 4) • e₂
  | 6 => (1 : ℂ) • e₁ + (1 + zetaT 5 ^ 3) • e₂
  | 7 => (1 : ℂ) • e₁ + (zetaT 5 ^ 2 + zetaT 5 ^ 3) • e₂
  | 8 => (1 : ℂ) • e₁ + (zetaT 5 ^ 3 + zetaT 5 ^ 4) • e₂
  | 9 => (1 : ℂ) • e₁ + (1 + zetaT 5 ^ 4) • e₂
  | 10 => (1 : ℂ) • e₁ + (1 + zetaT 5) • e₂
  | 11 => (1 : ℂ) • e₁ + (zetaT 5 + zetaT 5 ^ 2) • e₂
  | _ => 0

theorem vT_one_0 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    r (vT e₁ e₂ 0) = (((zetaT 3)) : ℂ) • vT e₁ e₂ 0 := by
  simp only [vT]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vT_one_1 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    r (vT e₁ e₂ 1) = (((zetaT 3)) : ℂ) • vT e₁ e₂ 3 := by
  have hz : (zetaT 3) ^ 2 + zetaT 3 + 1 = 0 := zetaT_three_rel
  simp only [vT]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (-(zetaT 3)*((√2 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ)) * hz

theorem vT_one_2 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    r (vT e₁ e₂ 2) = (((zetaT 3)) : ℂ) • vT e₁ e₂ 1 := by
  simp only [vT]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vT_one_3 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    r (vT e₁ e₂ 3) = (((zetaT 3)) : ℂ) • vT e₁ e₂ 2 := by
  simp only [vT]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vT_two_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    r (vT e₁ e₂ 0) = ((1/3*(zetaT 3) + 2/3) : ℂ) • vT e₁ e₂ 2 := by
  have hz : (zetaT 3) ^ 2 + zetaT 3 + 1 = 0 := zetaT_three_rel
  simp only [vT]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 3) (cT_le_one 3) hr, coe_cT_three, coe_sqrt_cT_three]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (-1/3*((√2 : ℝ) : ℂ)) * hz

theorem vT_two_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    r (vT e₁ e₂ 1) = (((zetaT 3)) : ℂ) • vT e₁ e₂ 1 := by
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sq_coe_sqrt_two
  simp only [vT]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 3) (cT_le_one 3) hr, coe_cT_three, coe_sqrt_cT_three]
  refine pair_smul_eq ?_ ?_
  · linear_combination (1/3*(zetaT 3) - 1/3) * hs2
  · ring

theorem vT_two_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    r (vT e₁ e₂ 2) = ((-(zetaT 3)) : ℂ) • vT e₁ e₂ 3 := by
  have hz : (zetaT 3) ^ 2 + zetaT 3 + 1 = 0 := zetaT_three_rel
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sq_coe_sqrt_two
  simp only [vT]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 3) (cT_le_one 3) hr, coe_cT_three, coe_sqrt_cT_three]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/3) * hz + (1/3*(zetaT 3)^2 - 1/3*(zetaT 3)) * hs2
  · linear_combination ((zetaT 3)*((√2 : ℝ) : ℂ) - 1/3*((√2 : ℝ) : ℂ)) * hz

theorem vT_two_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    r (vT e₁ e₂ 3) = (((zetaT 3) + 2) : ℂ) • vT e₁ e₂ 0 := by
  have hz : (zetaT 3) ^ 2 + zetaT 3 + 1 = 0 := zetaT_three_rel
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sq_coe_sqrt_two
  simp only [vT]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 3) (cT_le_one 3) hr, coe_cT_three, coe_sqrt_cT_three]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/3*(zetaT 3) - 4/3) * hz + (1/3*(zetaT 3)^3 - 1/3*(zetaT 3)^2) * hs2
  · linear_combination (2/3*(zetaT 3)*((√2 : ℝ) : ℂ) - 1/3*((√2 : ℝ) : ℂ)) * hz

theorem vO_one_0 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    r (vO e₁ e₂ 0) = (((zetaT 4)) : ℂ) • vO e₁ e₂ 0 := by
  simp only [vO]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vO_one_1 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    r (vO e₁ e₂ 1) = ((1) : ℂ) • vO e₁ e₂ 1 := by
  simp only [vO]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vO_one_2 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    r (vO e₁ e₂ 2) = (((zetaT 4)) : ℂ) • vO e₁ e₂ 5 := by
  have hz : (zetaT 4) ^ 2 = -1 := zetaT_sq_four
  simp only [vO]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (1) * hz

theorem vO_one_3 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    r (vO e₁ e₂ 3) = (((zetaT 4)) : ℂ) • vO e₁ e₂ 2 := by
  simp only [vO]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vO_one_4 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    r (vO e₁ e₂ 4) = (((zetaT 4)) : ℂ) • vO e₁ e₂ 3 := by
  have hz : (zetaT 4) ^ 2 = -1 := zetaT_sq_four
  simp only [vO]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (-1) * hz

theorem vO_one_5 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    r (vO e₁ e₂ 5) = (((zetaT 4)) : ℂ) • vO e₁ e₂ 4 := by
  simp only [vO]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vO_two_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    r (vO e₁ e₂ 0) = ((1/2*(zetaT 4) + 1/2) : ℂ) • vO e₁ e₂ 3 := by
  have hz : (zetaT 4) ^ 2 = -1 := zetaT_sq_four
  simp only [vO]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 4) (cT_le_one 4) hr, coe_cT_four, coe_sqrt_cT_four]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (-1/2) * hz

theorem vO_two_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    r (vO e₁ e₂ 1) = ((1/2*(zetaT 4) - 1/2) : ℂ) • vO e₁ e₂ 5 := by
  have hz : (zetaT 4) ^ 2 = -1 := zetaT_sq_four
  simp only [vO]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 4) (cT_le_one 4) hr, coe_cT_four, coe_sqrt_cT_four]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (1/2) * hz

theorem vO_two_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    r (vO e₁ e₂ 2) = (((zetaT 4)) : ℂ) • vO e₁ e₂ 2 := by
  simp only [vO]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 4) (cT_le_one 4) hr, coe_cT_four, coe_sqrt_cT_four]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vO_two_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    r (vO e₁ e₂ 3) = (((zetaT 4) - 1) : ℂ) • vO e₁ e₂ 1 := by
  have hz : (zetaT 4) ^ 2 = -1 := zetaT_sq_four
  simp only [vO]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 4) (cT_le_one 4) hr, coe_cT_four, coe_sqrt_cT_four]
  refine pair_smul_eq ?_ ?_
  · linear_combination (1/2) * hz
  · linear_combination (1/2) * hz

theorem vO_two_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    r (vO e₁ e₂ 4) = ((1) : ℂ) • vO e₁ e₂ 4 := by
  simp only [vO]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 4) (cT_le_one 4) hr, coe_cT_four, coe_sqrt_cT_four]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vO_two_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    r (vO e₁ e₂ 5) = (((zetaT 4) + 1) : ℂ) • vO e₁ e₂ 0 := by
  have hz : (zetaT 4) ^ 2 = -1 := zetaT_sq_four
  simp only [vO]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 4) (cT_le_one 4) hr, coe_cT_four, coe_sqrt_cT_four]
  refine pair_smul_eq ?_ ?_
  · linear_combination (-1/2) * hz
  · linear_combination (-1/2) * hz

theorem vI_one_0 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 0) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 0 := by
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vI_one_1 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 1) = ((1) : ℂ) • vI e₁ e₂ 1 := by
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vI_one_2 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 2) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 6 := by
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vI_one_3 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 3) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 2 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (-(zetaT 5) + 1) * hz

theorem vI_one_4 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 4) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 3 := by
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vI_one_5 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 5) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 4 := by
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vI_one_6 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 6) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 5 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (-(zetaT 5) + 1) * hz

theorem vI_one_7 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 7) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 11 := by
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vI_one_8 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 8) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 7 := by
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vI_one_9 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 9) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 8 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (-(zetaT 5) + 1) * hz

theorem vI_one_10 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 10) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 9 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · linear_combination (-(zetaT 5) + 1) * hz

theorem vI_one_11 (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    r (vI e₁ e₂ 11) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 10 := by
  simp only [vI]
  rw [reflSet_e₁_apply he₁ h₁₂ hr]
  refine pair_smul_eq ?_ ?_
  · ring
  · ring

theorem vI_two_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 0) = ((1/5*(zetaT 5)^3 + 2/5*(zetaT 5)^2 + 3/5*(zetaT 5) + 4/5) : ℂ) • vI e₁ e₂ 3 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (1/5*(zetaT 5) - 2/5) * hz
  · linear_combination (1/5*(zetaT 5) - 1) * hz

theorem vI_two_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 1) = ((2/5*(zetaT 5)^3 + 4/5*(zetaT 5)^2 + 1/5*(zetaT 5) + 3/5) : ℂ) • vI e₁ e₂ 8 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5) - 4/5) * hz
  · linear_combination (-2/5*(zetaT 5)^3 - 4/5*(zetaT 5)^2 + 3/5) * hz

theorem vI_two_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 2) = (((zetaT 5)) : ℂ) • vI e₁ e₂ 2 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^5 - 4/5*(zetaT 5)^4 + 2/5*(zetaT 5)^3 + 4/5*(zetaT 5)^2 - 6/5*(zetaT 5) + 2/5) * hz
  · linear_combination (-1/5*(zetaT 5)^5 + 2/5*(zetaT 5)^4 - 1/5*(zetaT 5)^3 - 2/5*(zetaT 5)^2 + 3/5*(zetaT 5) - 1/5) * hz

theorem vI_two_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 3) = (((zetaT 5)^2 + 1) : ℂ) • vI e₁ e₂ 10 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^3 - 4/5*(zetaT 5)^2 + (zetaT 5) - 4/5) * hz
  · linear_combination (-1/5*(zetaT 5)^3 + 2/5*(zetaT 5)^2 - 3/5) * hz

theorem vI_two_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 4) = (((zetaT 5)^3 + (zetaT 5) + 1) : ℂ) • vI e₁ e₂ 11 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^4 - 4/5*(zetaT 5)^3 + 4/5*(zetaT 5)^2 - 1/5*(zetaT 5) - 3/5) * hz
  · linear_combination (-1/5*(zetaT 5)^4 + 2/5*(zetaT 5)^3 - 2/5*(zetaT 5)^2 - 2/5*(zetaT 5) - 1/5) * hz

theorem vI_two_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 5) = ((-(zetaT 5)^3) : ℂ) • vI e₁ e₂ 4 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^5 - 4/5*(zetaT 5)^4 + 4/5*(zetaT 5)^3 - 2/5*(zetaT 5)^2 + 2/5) * hz
  · linear_combination (-1/5*(zetaT 5)^5 + 2/5*(zetaT 5)^4 - 2/5*(zetaT 5)^3 + 6/5*(zetaT 5)^2 - 1/5) * hz

theorem vI_two_6 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 6) = (((zetaT 5)^3 + (zetaT 5)^2 + (zetaT 5) + 2) : ℂ) • vI e₁ e₂ 0 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^4 - 4/5*(zetaT 5)^3 + 2/5*(zetaT 5)^2 + (zetaT 5) - 9/5) * hz
  · linear_combination (-1/5*(zetaT 5)^4 + 2/5*(zetaT 5)^3 - 1/5*(zetaT 5)^2 + 2/5) * hz

theorem vI_two_7 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 7) = ((1) : ℂ) • vI e₁ e₂ 7 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^4 - 2/5*(zetaT 5)^3 - 2/5*(zetaT 5)^2 + (zetaT 5) - 3/5) * hz
  · linear_combination (-1/5*(zetaT 5)^4 + 1/5*(zetaT 5)^3 + 1/5*(zetaT 5)^2 - 1/5) * hz

theorem vI_two_8 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 8) = (((zetaT 5) + 1) : ℂ) • vI e₁ e₂ 5 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^5 - 2/5*(zetaT 5)^4 - 2/5*(zetaT 5)^3 + 4/5*(zetaT 5)^2 - 3/5) * hz
  · linear_combination (-1/5*(zetaT 5)^5 + 1/5*(zetaT 5)^4 + 1/5*(zetaT 5)^3 - 2/5*(zetaT 5)^2 - 1/5) * hz

theorem vI_two_9 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 9) = (((zetaT 5)^2 + (zetaT 5) + 1) : ℂ) • vI e₁ e₂ 6 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^5 - 4/5*(zetaT 5)^4 + 2/5*(zetaT 5)^3 + 2/5*(zetaT 5)^2 - 4/5) * hz
  · linear_combination (-1/5*(zetaT 5)^5 + 2/5*(zetaT 5)^4 - 1/5*(zetaT 5)^3 - 1/5*(zetaT 5)^2 - 3/5) * hz

theorem vI_two_10 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 10) = (((zetaT 5)^3 + (zetaT 5)^2 + (zetaT 5) + 1) : ℂ) • vI e₁ e₂ 9 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^2 - 1/5*(zetaT 5) - 4/5) * hz
  · linear_combination (-(zetaT 5)^3 - 1/5*(zetaT 5)^2 + 3/5*(zetaT 5) - 3/5) * hz

theorem vI_two_11 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    r (vI e₁ e₂ 11) = (((zetaT 5)^3 + 2*(zetaT 5)^2 + (zetaT 5) + 1) : ℂ) • vI e₁ e₂ 1 := by
  have hz : (zetaT 5) ^ 4 + zetaT 5 ^ 3 + zetaT 5 ^ 2 + zetaT 5 + 1 = 0 := zetaT_five_rel
  simp only [vI]
  rw [reflSet_normRoot_apply he₁ he₂ h₁₂ (cT_nonneg 5) (cT_le_one 5) hr, coe_cT_five, coe_sqrt_cT_five]
  refine pair_smul_eq ?_ ?_
  · linear_combination (2/5*(zetaT 5)^3 - 2/5*(zetaT 5)^2 - 1/5*(zetaT 5) + 2/5) * hz
  · linear_combination (-1/5*(zetaT 5)^3 + 1/5*(zetaT 5)^2 + 3/5*(zetaT 5) - 6/5) * hz

theorem vT_one_all (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    ∀ i < 4, ∃ j < 4, ∃ lam : ℂ, r (vT e₁ e₂ i) = lam • vT e₁ e₂ j := by
  intro i hi
  interval_cases i
  · exact ⟨0, by norm_num, _, vT_one_0 he₁ h₁₂ hr⟩
  · exact ⟨3, by norm_num, _, vT_one_1 he₁ h₁₂ hr⟩
  · exact ⟨1, by norm_num, _, vT_one_2 he₁ h₁₂ hr⟩
  · exact ⟨2, by norm_num, _, vT_one_3 he₁ h₁₂ hr⟩

theorem vT_two_all (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    ∀ i < 4, ∃ j < 4, ∃ lam : ℂ, r (vT e₁ e₂ i) = lam • vT e₁ e₂ j := by
  intro i hi
  interval_cases i
  · exact ⟨2, by norm_num, _, vT_two_0 he₁ he₂ h₁₂ hr⟩
  · exact ⟨1, by norm_num, _, vT_two_1 he₁ he₂ h₁₂ hr⟩
  · exact ⟨3, by norm_num, _, vT_two_2 he₁ he₂ h₁₂ hr⟩
  · exact ⟨0, by norm_num, _, vT_two_3 he₁ he₂ h₁₂ hr⟩

theorem vO_one_all (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    ∀ i < 6, ∃ j < 6, ∃ lam : ℂ, r (vO e₁ e₂ i) = lam • vO e₁ e₂ j := by
  intro i hi
  interval_cases i
  · exact ⟨0, by norm_num, _, vO_one_0 he₁ h₁₂ hr⟩
  · exact ⟨1, by norm_num, _, vO_one_1 he₁ h₁₂ hr⟩
  · exact ⟨5, by norm_num, _, vO_one_2 he₁ h₁₂ hr⟩
  · exact ⟨2, by norm_num, _, vO_one_3 he₁ h₁₂ hr⟩
  · exact ⟨3, by norm_num, _, vO_one_4 he₁ h₁₂ hr⟩
  · exact ⟨4, by norm_num, _, vO_one_5 he₁ h₁₂ hr⟩

theorem vO_two_all (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    ∀ i < 6, ∃ j < 6, ∃ lam : ℂ, r (vO e₁ e₂ i) = lam • vO e₁ e₂ j := by
  intro i hi
  interval_cases i
  · exact ⟨3, by norm_num, _, vO_two_0 he₁ he₂ h₁₂ hr⟩
  · exact ⟨5, by norm_num, _, vO_two_1 he₁ he₂ h₁₂ hr⟩
  · exact ⟨2, by norm_num, _, vO_two_2 he₁ he₂ h₁₂ hr⟩
  · exact ⟨1, by norm_num, _, vO_two_3 he₁ he₂ h₁₂ hr⟩
  · exact ⟨4, by norm_num, _, vO_two_4 he₁ he₂ h₁₂ hr⟩
  · exact ⟨0, by norm_num, _, vO_two_5 he₁ he₂ h₁₂ hr⟩

theorem vI_one_all (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    ∀ i < 12, ∃ j < 12, ∃ lam : ℂ, r (vI e₁ e₂ i) = lam • vI e₁ e₂ j := by
  intro i hi
  interval_cases i
  · exact ⟨0, by norm_num, _, vI_one_0 he₁ h₁₂ hr⟩
  · exact ⟨1, by norm_num, _, vI_one_1 he₁ h₁₂ hr⟩
  · exact ⟨6, by norm_num, _, vI_one_2 he₁ h₁₂ hr⟩
  · exact ⟨2, by norm_num, _, vI_one_3 he₁ h₁₂ hr⟩
  · exact ⟨3, by norm_num, _, vI_one_4 he₁ h₁₂ hr⟩
  · exact ⟨4, by norm_num, _, vI_one_5 he₁ h₁₂ hr⟩
  · exact ⟨5, by norm_num, _, vI_one_6 he₁ h₁₂ hr⟩
  · exact ⟨11, by norm_num, _, vI_one_7 he₁ h₁₂ hr⟩
  · exact ⟨7, by norm_num, _, vI_one_8 he₁ h₁₂ hr⟩
  · exact ⟨8, by norm_num, _, vI_one_9 he₁ h₁₂ hr⟩
  · exact ⟨9, by norm_num, _, vI_one_10 he₁ h₁₂ hr⟩
  · exact ⟨10, by norm_num, _, vI_one_11 he₁ h₁₂ hr⟩

theorem vI_two_all (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    ∀ i < 12, ∃ j < 12, ∃ lam : ℂ, r (vI e₁ e₂ i) = lam • vI e₁ e₂ j := by
  intro i hi
  interval_cases i
  · exact ⟨3, by norm_num, _, vI_two_0 he₁ he₂ h₁₂ hr⟩
  · exact ⟨8, by norm_num, _, vI_two_1 he₁ he₂ h₁₂ hr⟩
  · exact ⟨2, by norm_num, _, vI_two_2 he₁ he₂ h₁₂ hr⟩
  · exact ⟨10, by norm_num, _, vI_two_3 he₁ he₂ h₁₂ hr⟩
  · exact ⟨11, by norm_num, _, vI_two_4 he₁ he₂ h₁₂ hr⟩
  · exact ⟨4, by norm_num, _, vI_two_5 he₁ he₂ h₁₂ hr⟩
  · exact ⟨0, by norm_num, _, vI_two_6 he₁ he₂ h₁₂ hr⟩
  · exact ⟨7, by norm_num, _, vI_two_7 he₁ he₂ h₁₂ hr⟩
  · exact ⟨5, by norm_num, _, vI_two_8 he₁ he₂ h₁₂ hr⟩
  · exact ⟨6, by norm_num, _, vI_two_9 he₁ he₂ h₁₂ hr⟩
  · exact ⟨9, by norm_num, _, vI_two_10 he₁ he₂ h₁₂ hr⟩
  · exact ⟨1, by norm_num, _, vI_two_11 he₁ he₂ h₁₂ hr⟩

end Vertices

section VertexSets

/-- The lines spanned by `v 0, …, v (N - 1)`. -/
def vtxSet (v : ℕ → V) (N : ℕ) : Set (Submodule ℂ V) := {ℓ | ∃ i < N, ℓ = ℂ ∙ v i}

theorem vtxSet_finite (v : ℕ → V) (N : ℕ) : (vtxSet v N).Finite := by
  have : vtxSet v N = (fun i => ℂ ∙ v i) '' Set.Iio N := by
    ext ℓ; simp only [vtxSet, Set.mem_setOf_eq, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  rw [this]; exact (Set.finite_Iio N).image _

theorem map_mem_vtxSet {v : ℕ → V} {N : ℕ} (hv : ∀ i < N, v i ≠ 0) {g : V ≃ₗᵢ[ℂ] V}
    (h : ∀ i < N, ∃ j < N, ∃ lam : ℂ, g (v i) = lam • v j) :
    ∀ ℓ ∈ vtxSet v N, ℓ.map (linMap g) ∈ vtxSet v N := by
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨j, hj, lam, hg⟩ := h i hi
  exact ⟨j, hj, map_span_eq_of_apply_eq_smul (hv i hi) hg⟩

/-- A finite set of subspaces mapped into itself by a set `S` of isometries is mapped into itself by
the group generated by `S`. -/
theorem map_mem_of_mem_closure {X : Set (Submodule ℂ V)} (hX : X.Finite)
    {S : Set (V ≃ₗᵢ[ℂ] V)} (hS : ∀ g ∈ S, ∀ ℓ ∈ X, ℓ.map (linMap g) ∈ X) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ Subgroup.closure S) : ∀ ℓ ∈ X, ℓ.map (linMap g) ∈ X := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => intro ℓ hℓ; rwa [map_linMap_one]
  | mul x y _ _ hx hy => intro ℓ hℓ; rw [map_linMap_mul]; exact hx _ (hy ℓ hℓ)
  | inv x _ hx =>
    intro ℓ hℓ
    have hinj : Set.InjOn (fun m : Submodule ℂ V => m.map (linMap x)) X := fun a _ b _ hab =>
      Submodule.map_injective_of_injective (f := linMap x) x.injective hab
    obtain ⟨m, hm, hmℓ⟩ := ((hX.injOn_iff_bijOn_of_mapsTo hx).mp hinj).surjOn hℓ
    rw [← hmℓ]
    change (m.map (linMap x)).map (linMap x⁻¹) ∈ X
    rwa [← map_linMap_mul, inv_mul_cancel, map_linMap_one]

/-- The same for the group generated by `S` and the scalars. -/
theorem map_mem_of_mem_closure_sup {X : Set (Submodule ℂ V)} (hX : X.Finite) [Nontrivial V]
    {S : Set (V ≃ₗᵢ[ℂ] V)} (hS : ∀ g ∈ S, ∀ ℓ ∈ X, ℓ.map (linMap g) ∈ X) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ Subgroup.closure S ⊔ scalars) : ∀ ℓ ∈ X, ℓ.map (linMap g) ∈ X := by
  obtain ⟨c, hc, k, hk, rfl⟩ := mem_sup_scalars_iff.mp hg
  intro ℓ hℓ
  rw [map_linMap_mul, map_eq_of_mem_scalars hc]
  exact map_mem_of_mem_closure hX hS hk ℓ hℓ

end VertexSets

section Finiteness

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2)
include hV

/-- The determinant of a unitary reflection with root `a` and eigenvalue `ζ` is `ζ`. -/
theorem det_of_mem_reflSet {a : V} (ha : ‖a‖ = 1) {ζ : ℂ} {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet a ζ) : LinearMap.det (linMap r) = ζ := by
  obtain ⟨w, hw, haw⟩ := exists_orth_unit hV ha
  set b := (pairBasis hV ha hw haw).toBasis
  have hb0 : b 0 = a := by simp [b, pairBasis_apply]
  have hb1 : b 1 = w := by simp [b, pairBasis_apply]
  have hra : linMap r (b 0) = ζ • b 0 := by rw [hb0, linMap_apply, reflSet_apply_self ha hr]
  have hrw : linMap r (b 1) = b 1 := by
    rw [hb1, linMap_apply, hr, haw, mul_zero, zero_smul, add_zero]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hra, hrw, map_smul, Basis.repr_self]
  simp

omit [FiniteDimensional ℂ V] in
/-- The determinant of a scalar `c` is `c²`. -/
theorem det_of_mem_scalars {g : V ≃ₗᵢ[ℂ] V} {c : ℂ} (hg : ∀ v, g v = c • v) :
    LinearMap.det (linMap g) = c ^ 2 := by
  have : linMap g = c • LinearMap.id := LinearMap.ext fun v => by simp [linMap_apply, hg]
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, hV]

omit hV in
/-- If every generator has determinant an `n`-th root of unity, so has every element. -/
theorem det_pow_eq_one_of_mem_closure {S : Set (V ≃ₗᵢ[ℂ] V)} {n : ℕ}
    (hS : ∀ g ∈ S, LinearMap.det (linMap g) ^ n = 1) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ Subgroup.closure S) : LinearMap.det (linMap g) ^ n = 1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => rw [show linMap (1 : V ≃ₗᵢ[ℂ] V) = 1 from rfl, map_one LinearMap.det, one_pow]
  | mul x y _ _ hx hy => rw [linMap_mul, LinearMap.det_comp, mul_pow, hx, hy, one_mul]
  | inv x _ hx =>
    have h1 : LinearMap.det (linMap x⁻¹) * LinearMap.det (linMap x) = 1 := by
      rw [← LinearMap.det_comp, ← linMap_mul, inv_mul_cancel]
      exact map_one LinearMap.det
    have : (LinearMap.det (linMap x⁻¹) * LinearMap.det (linMap x)) ^ n = 1 := by rw [h1, one_pow]
    rwa [mul_pow, hx, mul_one] at this

/-- A unitary transformation of a plane fixing three distinct lines is a scalar. -/
theorem mem_scalars_of_fix_three {g : V ≃ₗᵢ[ℂ] V} {ℓ₀ ℓ₁ ℓ₂ : Submodule ℂ V}
    (h₀ : finrank ℂ ℓ₀ = 1) (h₁ : finrank ℂ ℓ₁ = 1) (h₂ : finrank ℂ ℓ₂ = 1) (h01 : ℓ₀ ≠ ℓ₁)
    (h02 : ℓ₀ ≠ ℓ₂) (h12 : ℓ₁ ≠ ℓ₂) (hg₀ : ℓ₀.map (linMap g) = ℓ₀)
    (hg₁ : ℓ₁.map (linMap g) = ℓ₁) (hg₂ : ℓ₂.map (linMap g) = ℓ₂) : g ∈ scalars := by
  by_contra hs
  have e1 := eq_orthogonal_of_fixed hV hs h₀ h₁ hg₀ hg₁ h01
  have e2 := eq_orthogonal_of_fixed hV hs h₀ h₂ hg₀ hg₂ h02
  exact h12 (e1.trans e2.symm)

/-- The permutation of an invariant finite set of lines. -/
noncomputable def linePerm (K : Subgroup (V ≃ₗᵢ[ℂ] V)) (X : Set (Submodule ℂ V))
    (hK : ∀ g ∈ K, ∀ ℓ ∈ X, ℓ.map (linMap g) ∈ X) : K →* Equiv.Perm X where
  toFun g :=
    { toFun := fun ℓ => ⟨ℓ.1.map (linMap g.1), hK g.1 g.2 ℓ.1 ℓ.2⟩
      invFun := fun ℓ => ⟨ℓ.1.map (linMap g.1⁻¹), hK _ (K.inv_mem g.2) ℓ.1 ℓ.2⟩
      left_inv := fun ℓ => Subtype.ext (by
        change (ℓ.1.map (linMap g.1)).map (linMap g.1⁻¹) = ℓ.1
        rw [← map_linMap_mul, inv_mul_cancel, map_linMap_one])
      right_inv := fun ℓ => Subtype.ext (by
        change (ℓ.1.map (linMap g.1⁻¹)).map (linMap g.1) = ℓ.1
        rw [← map_linMap_mul, mul_inv_cancel, map_linMap_one]) }
  map_one' := Equiv.ext fun ℓ => Subtype.ext (map_linMap_one ℓ.1)
  map_mul' g h := Equiv.ext fun ℓ => Subtype.ext (map_linMap_mul ℓ.1 g.1 h.1)

/-- **Finiteness from an invariant set of lines.** A group of unitary transformations of a plane
whose determinants are `n`-th roots of unity and which permutes a finite set containing three
distinct lines is finite. -/
theorem finite_of_lines {K : Subgroup (V ≃ₗᵢ[ℂ] V)} {X : Set (Submodule ℂ V)} (hX : X.Finite)
    (hK : ∀ g ∈ K, ∀ ℓ ∈ X, ℓ.map (linMap g) ∈ X) {ℓ₀ ℓ₁ ℓ₂ : Submodule ℂ V} (hℓ₀ : ℓ₀ ∈ X)
    (hℓ₁ : ℓ₁ ∈ X) (hℓ₂ : ℓ₂ ∈ X) (h₀ : finrank ℂ ℓ₀ = 1) (h₁ : finrank ℂ ℓ₁ = 1)
    (h₂ : finrank ℂ ℓ₂ = 1) (h01 : ℓ₀ ≠ ℓ₁) (h02 : ℓ₀ ≠ ℓ₂) (h12 : ℓ₁ ≠ ℓ₂) {n : ℕ} (hn : 0 < n)
    (hdet : ∀ g ∈ K, LinearMap.det (linMap g) ^ n = 1) : Finite K := by
  have : Finite X := hX.to_subtype
  set σ := linePerm K X hK
  -- The kernel consists of scalars `c` with `c ^ (2 n) = 1`.
  have hker : ∀ g ∈ σ.ker, ∃ c : ℂ, c ^ (2 * n) = 1 ∧ ∀ v, g.1 v = c • v := by
    intro g hg
    have hfix : ∀ ℓ (hℓ : ℓ ∈ X), ℓ.map (linMap g.1) = ℓ := fun ℓ hℓ => by
      have e : ((σ g ⟨ℓ, hℓ⟩ : X) : Submodule ℂ V) = ℓ := by rw [MonoidHom.mem_ker.mp hg]; rfl
      exact e
    obtain ⟨c, hc⟩ := mem_scalars_of_fix_three hV h₀ h₁ h₂ h01 h02 h12 (hfix _ hℓ₀) (hfix _ hℓ₁)
      (hfix _ hℓ₂)
    refine ⟨c, ?_, hc⟩
    have := hdet g.1 g.2
    rw [det_of_mem_scalars hV hc, ← pow_mul] at this
    exact this
  have hkerfin : Finite σ.ker := by
    have hfin : (Polynomial.nthRootsFinset (2 * n) (1 : ℂ) : Set ℂ).Finite := Finset.finite_toSet _
    refine Finite.of_injective (β := Polynomial.nthRootsFinset (2 * n) (1 : ℂ))
      (fun g => ⟨(hker g.1 g.2).choose, ?_⟩) ?_
    · rw [Polynomial.mem_nthRootsFinset (by omega)]; exact (hker g.1 g.2).choose_spec.1
    · intro g h hgh
      have e := congrArg Subtype.val hgh
      simp only at e
      apply Subtype.ext; apply Subtype.ext
      refine LinearIsometryEquiv.ext fun v => ?_
      rw [(hker g.1 g.2).choose_spec.2, (hker h.1 h.2).choose_spec.2, e]
  have : Finite (K ⧸ σ.ker) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange σ).toEquiv.symm
  exact Finite.of_subgroup_quotient σ.ker

end Finiteness

section Models

variable {e₁ e₂ : V}

theorem pair_ne_zero_left (he₁ : ‖e₁‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {P Q : ℂ} (hP : P ≠ 0) :
    P • e₁ + Q • e₂ ≠ 0 := fun h => hP (by rw [← inner_e₁_pair he₁ h₁₂ P Q, h, inner_zero_right])

theorem pair_ne_zero_right (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {P Q : ℂ} (hQ : Q ≠ 0) :
    P • e₁ + Q • e₂ ≠ 0 := fun h => hQ (by rw [← inner_e₂_pair he₂ h₁₂ P Q, h, inner_zero_right])

/-- Lines spanned by non-proportional coordinate vectors are distinct. -/
theorem span_pair_ne (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {P Q P' Q' : ℂ} (h : P * Q' ≠ P' * Q) :
    (ℂ ∙ (P • e₁ + Q • e₂)) ≠ ℂ ∙ (P' • e₁ + Q' • e₂) := by
  intro heq
  have hmem : P • e₁ + Q • e₂ ∈ ℂ ∙ (P' • e₁ + Q' • e₂) :=
    heq ▸ Submodule.mem_span_singleton_self _
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
  have h1 := congrArg (inner ℂ e₁) hμ
  have h2 := congrArg (inner ℂ e₂) hμ
  rw [inner_smul_right, inner_e₁_pair he₁ h₁₂, inner_e₁_pair he₁ h₁₂] at h1
  rw [inner_smul_right, inner_e₂_pair he₂ h₁₂, inner_e₂_pair he₂ h₁₂] at h2
  exact h (by rw [← h1, ← h2]; ring)

/-- The vertex vectors of the model of type `t`. -/
noncomputable def vtx (t : ℕ) (e₁ e₂ : V) : ℕ → V :=
  if t = 3 then vT e₁ e₂ else if t = 4 then vO e₁ e₂ else vI e₁ e₂

/-- The number of vertices of the model of type `t`: `4`, `6`, `12`. -/
def nVtx (t : ℕ) : ℕ := if t = 3 then 4 else if t = 4 then 6 else 12

/-- The vertex lines of the model of type `t`. -/
noncomputable def vtxLines (t : ℕ) (e₁ e₂ : V) : Set (Submodule ℂ V) :=
  vtxSet (vtx t e₁ e₂) (nVtx t)

theorem vtx_three : vtx 3 e₁ e₂ = vT e₁ e₂ := if_pos rfl

theorem vtx_four : vtx 4 e₁ e₂ = vO e₁ e₂ := by simp [vtx]

theorem vtx_five : vtx 5 e₁ e₂ = vI e₁ e₂ := by simp [vtx]

theorem nVtx_three : nVtx 3 = 4 := rfl

theorem nVtx_four : nVtx 4 = 6 := rfl

theorem nVtx_five : nVtx 5 = 12 := rfl

variable (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include he₁ he₂ h₁₂

theorem vtx_ne_zero {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) :
    ∀ i < nVtx t, vtx t e₁ e₂ i ≠ 0 := by
  intro i hi
  rcases ht with rfl | rfl | rfl
  · rw [vtx_three]; rw [nVtx_three] at hi
    interval_cases i <;> exact pair_ne_zero_left he₁ h₁₂ one_ne_zero
  · rw [vtx_four]; rw [nVtx_four] at hi
    interval_cases i <;>
      first
      | exact pair_ne_zero_left he₁ h₁₂ one_ne_zero
      | exact pair_ne_zero_right he₂ h₁₂ one_ne_zero
  · rw [vtx_five]; rw [nVtx_five] at hi
    interval_cases i <;>
      first
      | exact pair_ne_zero_left he₁ h₁₂ one_ne_zero
      | exact pair_ne_zero_right he₂ h₁₂ one_ne_zero

omit he₂ in
theorem vtx_one_all {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT t)) :
    ∀ i < nVtx t, ∃ j < nVtx t, ∃ lam : ℂ, r (vtx t e₁ e₂ i) = lam • vtx t e₁ e₂ j := by
  rcases ht with rfl | rfl | rfl
  · simpa [vtx, nVtx] using vT_one_all he₁ h₁₂ hr
  · simpa [vtx, nVtx] using vO_one_all he₁ h₁₂ hr
  · simpa [vtx, nVtx] using vI_one_all he₁ h₁₂ hr

theorem vtx_two_all {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet (normRoot e₁ e₂ (cT t)) (zetaT t)) :
    ∀ i < nVtx t, ∃ j < nVtx t, ∃ lam : ℂ, r (vtx t e₁ e₂ i) = lam • vtx t e₁ e₂ j := by
  rcases ht with rfl | rfl | rfl
  · simpa [vtx, nVtx] using vT_two_all he₁ he₂ h₁₂ hr
  · simpa [vtx, nVtx] using vO_two_all he₁ he₂ h₁₂ hr
  · simpa [vtx, nVtx] using vI_two_all he₁ he₂ h₁₂ hr

/-- The generators of the model group permute its vertex lines. -/
theorem gen_mapsTo {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) :
    ∀ g ∈ reflSet e₁ (zetaT t) ∪ reflSet (normRoot e₁ e₂ (cT t)) (zetaT t),
      ∀ ℓ ∈ vtxLines t e₁ e₂, ℓ.map (linMap g) ∈ vtxLines t e₁ e₂ := by
  rintro g (hg | hg)
  · exact map_mem_vtxSet (vtx_ne_zero he₁ he₂ h₁₂ ht) (vtx_one_all he₁ h₁₂ ht hg)
  · exact map_mem_vtxSet (vtx_ne_zero he₁ he₂ h₁₂ ht) (vtx_two_all he₁ he₂ h₁₂ ht hg)

/-- **The model group permutes the vertex lines.** -/
theorem modelGroup_mapsTo [Nontrivial V] {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) :
    ∀ h ∈ modelGroup e₁ e₂ t, ∀ ℓ ∈ vtxLines t e₁ e₂, ℓ.map (linMap h) ∈ vtxLines t e₁ e₂ :=
  fun _ hh => map_mem_of_mem_closure_sup (vtxSet_finite _ _) (gen_mapsTo he₁ he₂ h₁₂ ht) hh

omit he₁ he₂ h₁₂ in
theorem vtx_zero {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) :
    vtx t e₁ e₂ 0 = (1 : ℂ) • e₁ + (0 : ℂ) • e₂ := by
  rcases ht with rfl | rfl | rfl <;> simp [vtx, vT, vO, vI]

/-- The first three vertex lines are distinct. -/
theorem vtx_lines_ne {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) :
    (ℂ ∙ vtx t e₁ e₂ 0) ≠ ℂ ∙ vtx t e₁ e₂ 1 ∧ (ℂ ∙ vtx t e₁ e₂ 0) ≠ ℂ ∙ vtx t e₁ e₂ 2 ∧
      (ℂ ∙ vtx t e₁ e₂ 1) ≠ ℂ ∙ vtx t e₁ e₂ 2 := by
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hz3 : zetaT 3 ≠ 1 := (zetaT_isPrimitiveRoot (by norm_num)).ne_one (by norm_num)
  have hz5 : zetaT 5 + zetaT 5 ^ 4 ≠ 0 := by
    intro h
    have := coe_sqrt_five
    rw [show 1 + 2 * zetaT 5 + 2 * zetaT 5 ^ 4 = 1 + 2 * (zetaT 5 + zetaT 5 ^ 4) by ring, h,
      mul_zero, add_zero] at this
    have h' : (√5 : ℝ) = 1 := by exact_mod_cast this
    have : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [h'] at this; norm_num at this
  rcases ht with rfl | rfl | rfl <;> simp only [vtx, vT, vO, vI] <;> norm_num <;>
    refine ⟨span_pair_ne he₁ he₂ h₁₂ ?_, span_pair_ne he₁ he₂ h₁₂ ?_,
      span_pair_ne he₁ he₂ h₁₂ ?_⟩
  · simpa using hs2
  · simp [hs2, (zetaT_isPrimitiveRoot (t := 3) (by norm_num)).ne_zero (by norm_num)]
  · intro h; apply hz3
    have : ((√2 : ℝ) : ℂ) * (zetaT 3 - 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs2)
  · simp
  · simp
  · simp
  · simp
  · simpa using hz5
  · simp

/-- The vertex lines are lines. -/
theorem finrank_of_mem_vtxLines {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ vtxLines t e₁ e₂) : finrank ℂ ℓ = 1 := by
  obtain ⟨i, hi, rfl⟩ := hℓ
  exact finrank_span_singleton (vtx_ne_zero he₁ he₂ h₁₂ ht i hi)

/-- **The groups `⟨r₁, r₂⟩` of the models are finite.** -/
theorem finite_modelClosure [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {t : ℕ}
    (ht : t = 3 ∨ t = 4 ∨ t = 5) :
    Finite (Subgroup.closure (reflSet e₁ (zetaT t) ∪ reflSet (normRoot e₁ e₂ (cT t)) (zetaT t))) := by
  obtain ⟨h01, h02, h12⟩ := vtx_lines_ne he₁ he₂ h₁₂ ht (e₁ := e₁) (e₂ := e₂)
  have hN : 2 < nVtx t := by rcases ht with rfl | rfl | rfl <;> simp [nVtx]
  have hmem : ∀ i < nVtx t, ℂ ∙ vtx t e₁ e₂ i ∈ vtxLines t e₁ e₂ := fun i hi => ⟨i, hi, rfl⟩
  have ha : ‖normRoot e₁ e₂ (cT t)‖ = 1 := norm_normRoot he₁ he₂ h₁₂ (cT_nonneg t) (cT_le_one t)
  have hζ : zetaT t ^ t = 1 := (zetaT_isPrimitiveRoot (by omega)).pow_eq_one
  refine finite_of_lines hV (vtxSet_finite _ _)
    (fun g hg => map_mem_of_mem_closure (vtxSet_finite _ _) (gen_mapsTo he₁ he₂ h₁₂ ht) hg)
    (hmem 0 (by omega)) (hmem 1 (by omega)) (hmem 2 (by omega))
    (finrank_of_mem_vtxLines he₁ he₂ h₁₂ ht (hmem 0 (by omega)))
    (finrank_of_mem_vtxLines he₁ he₂ h₁₂ ht (hmem 1 (by omega)))
    (finrank_of_mem_vtxLines he₁ he₂ h₁₂ ht (hmem 2 (by omega))) h01 h02 h12
    (n := t) (by omega) (fun g hg => det_pow_eq_one_of_mem_closure ?_ hg)
  rintro x (hx | hx)
  · rw [det_of_mem_reflSet hV he₁ hx, hζ]
  · rw [det_of_mem_reflSet hV ha hx, hζ]

end Models

section LineActions

variable {e₁ e₂ : V}

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_inv_of_map_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {g : V ≃ₗᵢ[ℂ] V} {ℓ m : Submodule ℂ V} (h : ℓ.map (linMap g) = m) :
    m.map (linMap g⁻¹) = ℓ := by
  calc m.map (linMap g⁻¹) = (ℓ.map (linMap g)).map (linMap g⁻¹) := by rw [h]
    _ = ℓ := by rw [← map_linMap_mul, inv_mul_cancel, map_linMap_one]

theorem vT_ne (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) :
    ∀ i < 4, vT e₁ e₂ i ≠ 0 := by
  simpa [vtx_three, nVtx_three] using vtx_ne_zero he₁ he₂ h₁₂ (t := 3) (Or.inl rfl)

theorem vO_ne (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) :
    ∀ i < 6, vO e₁ e₂ i ≠ 0 := by
  simpa [vtx_four, nVtx_four] using vtx_ne_zero he₁ he₂ h₁₂ (t := 4) (Or.inr (Or.inl rfl))

theorem vI_ne (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) :
    ∀ i < 12, vI e₁ e₂ i ≠ 0 := by
  simpa [vtx_five, nVtx_five] using vtx_ne_zero he₁ he₂ h₁₂ (t := 5) (Or.inr (Or.inr rfl))

theorem lT_one_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 0).map (linMap r) = ℂ ∙ vT e₁ e₂ 0 :=
  map_span_eq_of_apply_eq_smul (vT_ne he₁ he₂ h₁₂ 0 (by norm_num)) (vT_one_0 he₁ h₁₂ hr)

theorem lT_one_inv_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 0).map (linMap r⁻¹) = ℂ ∙ vT e₁ e₂ 0 :=
  map_inv_of_map_eq (lT_one_0 he₁ he₂ h₁₂ hr)

theorem lT_one_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 1).map (linMap r) = ℂ ∙ vT e₁ e₂ 3 :=
  map_span_eq_of_apply_eq_smul (vT_ne he₁ he₂ h₁₂ 1 (by norm_num)) (vT_one_1 he₁ h₁₂ hr)

theorem lT_one_inv_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 3).map (linMap r⁻¹) = ℂ ∙ vT e₁ e₂ 1 :=
  map_inv_of_map_eq (lT_one_1 he₁ he₂ h₁₂ hr)

theorem lT_one_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 2).map (linMap r) = ℂ ∙ vT e₁ e₂ 1 :=
  map_span_eq_of_apply_eq_smul (vT_ne he₁ he₂ h₁₂ 2 (by norm_num)) (vT_one_2 he₁ h₁₂ hr)

theorem lT_one_inv_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 1).map (linMap r⁻¹) = ℂ ∙ vT e₁ e₂ 2 :=
  map_inv_of_map_eq (lT_one_2 he₁ he₂ h₁₂ hr)

theorem lT_one_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 3).map (linMap r) = ℂ ∙ vT e₁ e₂ 2 :=
  map_span_eq_of_apply_eq_smul (vT_ne he₁ he₂ h₁₂ 3 (by norm_num)) (vT_one_3 he₁ h₁₂ hr)

theorem lT_one_inv_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 2).map (linMap r⁻¹) = ℂ ∙ vT e₁ e₂ 3 :=
  map_inv_of_map_eq (lT_one_3 he₁ he₂ h₁₂ hr)

theorem lT_two_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 0).map (linMap r) = ℂ ∙ vT e₁ e₂ 2 :=
  map_span_eq_of_apply_eq_smul (vT_ne he₁ he₂ h₁₂ 0 (by norm_num)) (vT_two_0 he₁ he₂ h₁₂ hr)

theorem lT_two_inv_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 2).map (linMap r⁻¹) = ℂ ∙ vT e₁ e₂ 0 :=
  map_inv_of_map_eq (lT_two_0 he₁ he₂ h₁₂ hr)

theorem lT_two_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 1).map (linMap r) = ℂ ∙ vT e₁ e₂ 1 :=
  map_span_eq_of_apply_eq_smul (vT_ne he₁ he₂ h₁₂ 1 (by norm_num)) (vT_two_1 he₁ he₂ h₁₂ hr)

theorem lT_two_inv_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 1).map (linMap r⁻¹) = ℂ ∙ vT e₁ e₂ 1 :=
  map_inv_of_map_eq (lT_two_1 he₁ he₂ h₁₂ hr)

theorem lT_two_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 2).map (linMap r) = ℂ ∙ vT e₁ e₂ 3 :=
  map_span_eq_of_apply_eq_smul (vT_ne he₁ he₂ h₁₂ 2 (by norm_num)) (vT_two_2 he₁ he₂ h₁₂ hr)

theorem lT_two_inv_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 3).map (linMap r⁻¹) = ℂ ∙ vT e₁ e₂ 2 :=
  map_inv_of_map_eq (lT_two_2 he₁ he₂ h₁₂ hr)

theorem lT_two_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 3).map (linMap r) = ℂ ∙ vT e₁ e₂ 0 :=
  map_span_eq_of_apply_eq_smul (vT_ne he₁ he₂ h₁₂ 3 (by norm_num)) (vT_two_3 he₁ he₂ h₁₂ hr)

theorem lT_two_inv_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3)) :
    (ℂ ∙ vT e₁ e₂ 0).map (linMap r⁻¹) = ℂ ∙ vT e₁ e₂ 3 :=
  map_inv_of_map_eq (lT_two_3 he₁ he₂ h₁₂ hr)

theorem lO_one_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 0).map (linMap r) = ℂ ∙ vO e₁ e₂ 0 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 0 (by norm_num)) (vO_one_0 he₁ h₁₂ hr)

theorem lO_one_inv_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 0).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 0 :=
  map_inv_of_map_eq (lO_one_0 he₁ he₂ h₁₂ hr)

theorem lO_one_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 1).map (linMap r) = ℂ ∙ vO e₁ e₂ 1 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 1 (by norm_num)) (vO_one_1 he₁ h₁₂ hr)

theorem lO_one_inv_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 1).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 1 :=
  map_inv_of_map_eq (lO_one_1 he₁ he₂ h₁₂ hr)

theorem lO_one_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 2).map (linMap r) = ℂ ∙ vO e₁ e₂ 5 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 2 (by norm_num)) (vO_one_2 he₁ h₁₂ hr)

theorem lO_one_inv_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 5).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 2 :=
  map_inv_of_map_eq (lO_one_2 he₁ he₂ h₁₂ hr)

theorem lO_one_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 3).map (linMap r) = ℂ ∙ vO e₁ e₂ 2 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 3 (by norm_num)) (vO_one_3 he₁ h₁₂ hr)

theorem lO_one_inv_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 2).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 3 :=
  map_inv_of_map_eq (lO_one_3 he₁ he₂ h₁₂ hr)

theorem lO_one_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 4).map (linMap r) = ℂ ∙ vO e₁ e₂ 3 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 4 (by norm_num)) (vO_one_4 he₁ h₁₂ hr)

theorem lO_one_inv_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 3).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 4 :=
  map_inv_of_map_eq (lO_one_4 he₁ he₂ h₁₂ hr)

theorem lO_one_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 5).map (linMap r) = ℂ ∙ vO e₁ e₂ 4 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 5 (by norm_num)) (vO_one_5 he₁ h₁₂ hr)

theorem lO_one_inv_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 4).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 5 :=
  map_inv_of_map_eq (lO_one_5 he₁ he₂ h₁₂ hr)

theorem lO_two_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 0).map (linMap r) = ℂ ∙ vO e₁ e₂ 3 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 0 (by norm_num)) (vO_two_0 he₁ he₂ h₁₂ hr)

theorem lO_two_inv_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 3).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 0 :=
  map_inv_of_map_eq (lO_two_0 he₁ he₂ h₁₂ hr)

theorem lO_two_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 1).map (linMap r) = ℂ ∙ vO e₁ e₂ 5 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 1 (by norm_num)) (vO_two_1 he₁ he₂ h₁₂ hr)

theorem lO_two_inv_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 5).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 1 :=
  map_inv_of_map_eq (lO_two_1 he₁ he₂ h₁₂ hr)

theorem lO_two_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 2).map (linMap r) = ℂ ∙ vO e₁ e₂ 2 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 2 (by norm_num)) (vO_two_2 he₁ he₂ h₁₂ hr)

theorem lO_two_inv_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 2).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 2 :=
  map_inv_of_map_eq (lO_two_2 he₁ he₂ h₁₂ hr)

theorem lO_two_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 3).map (linMap r) = ℂ ∙ vO e₁ e₂ 1 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 3 (by norm_num)) (vO_two_3 he₁ he₂ h₁₂ hr)

theorem lO_two_inv_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 1).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 3 :=
  map_inv_of_map_eq (lO_two_3 he₁ he₂ h₁₂ hr)

theorem lO_two_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 4).map (linMap r) = ℂ ∙ vO e₁ e₂ 4 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 4 (by norm_num)) (vO_two_4 he₁ he₂ h₁₂ hr)

theorem lO_two_inv_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 4).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 4 :=
  map_inv_of_map_eq (lO_two_4 he₁ he₂ h₁₂ hr)

theorem lO_two_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 5).map (linMap r) = ℂ ∙ vO e₁ e₂ 0 :=
  map_span_eq_of_apply_eq_smul (vO_ne he₁ he₂ h₁₂ 5 (by norm_num)) (vO_two_5 he₁ he₂ h₁₂ hr)

theorem lO_two_inv_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    (ℂ ∙ vO e₁ e₂ 0).map (linMap r⁻¹) = ℂ ∙ vO e₁ e₂ 5 :=
  map_inv_of_map_eq (lO_two_5 he₁ he₂ h₁₂ hr)

theorem lI_one_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 0).map (linMap r) = ℂ ∙ vI e₁ e₂ 0 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 0 (by norm_num)) (vI_one_0 he₁ h₁₂ hr)

theorem lI_one_inv_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 0).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 0 :=
  map_inv_of_map_eq (lI_one_0 he₁ he₂ h₁₂ hr)

theorem lI_one_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 1).map (linMap r) = ℂ ∙ vI e₁ e₂ 1 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 1 (by norm_num)) (vI_one_1 he₁ h₁₂ hr)

theorem lI_one_inv_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 1).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 1 :=
  map_inv_of_map_eq (lI_one_1 he₁ he₂ h₁₂ hr)

theorem lI_one_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 2).map (linMap r) = ℂ ∙ vI e₁ e₂ 6 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 2 (by norm_num)) (vI_one_2 he₁ h₁₂ hr)

theorem lI_one_inv_6 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 6).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 2 :=
  map_inv_of_map_eq (lI_one_2 he₁ he₂ h₁₂ hr)

theorem lI_one_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 3).map (linMap r) = ℂ ∙ vI e₁ e₂ 2 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 3 (by norm_num)) (vI_one_3 he₁ h₁₂ hr)

theorem lI_one_inv_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 2).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 3 :=
  map_inv_of_map_eq (lI_one_3 he₁ he₂ h₁₂ hr)

theorem lI_one_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 4).map (linMap r) = ℂ ∙ vI e₁ e₂ 3 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 4 (by norm_num)) (vI_one_4 he₁ h₁₂ hr)

theorem lI_one_inv_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 3).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 4 :=
  map_inv_of_map_eq (lI_one_4 he₁ he₂ h₁₂ hr)

theorem lI_one_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 5).map (linMap r) = ℂ ∙ vI e₁ e₂ 4 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 5 (by norm_num)) (vI_one_5 he₁ h₁₂ hr)

theorem lI_one_inv_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 4).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 5 :=
  map_inv_of_map_eq (lI_one_5 he₁ he₂ h₁₂ hr)

theorem lI_one_6 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 6).map (linMap r) = ℂ ∙ vI e₁ e₂ 5 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 6 (by norm_num)) (vI_one_6 he₁ h₁₂ hr)

theorem lI_one_inv_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 5).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 6 :=
  map_inv_of_map_eq (lI_one_6 he₁ he₂ h₁₂ hr)

theorem lI_one_7 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 7).map (linMap r) = ℂ ∙ vI e₁ e₂ 11 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 7 (by norm_num)) (vI_one_7 he₁ h₁₂ hr)

theorem lI_one_inv_11 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 11).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 7 :=
  map_inv_of_map_eq (lI_one_7 he₁ he₂ h₁₂ hr)

theorem lI_one_8 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 8).map (linMap r) = ℂ ∙ vI e₁ e₂ 7 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 8 (by norm_num)) (vI_one_8 he₁ h₁₂ hr)

theorem lI_one_inv_7 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 7).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 8 :=
  map_inv_of_map_eq (lI_one_8 he₁ he₂ h₁₂ hr)

theorem lI_one_9 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 9).map (linMap r) = ℂ ∙ vI e₁ e₂ 8 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 9 (by norm_num)) (vI_one_9 he₁ h₁₂ hr)

theorem lI_one_inv_8 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 8).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 9 :=
  map_inv_of_map_eq (lI_one_9 he₁ he₂ h₁₂ hr)

theorem lI_one_10 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 10).map (linMap r) = ℂ ∙ vI e₁ e₂ 9 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 10 (by norm_num)) (vI_one_10 he₁ h₁₂ hr)

theorem lI_one_inv_9 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 9).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 10 :=
  map_inv_of_map_eq (lI_one_10 he₁ he₂ h₁₂ hr)

theorem lI_one_11 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 11).map (linMap r) = ℂ ∙ vI e₁ e₂ 10 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 11 (by norm_num)) (vI_one_11 he₁ h₁₂ hr)

theorem lI_one_inv_10 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet e₁ (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 10).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 11 :=
  map_inv_of_map_eq (lI_one_11 he₁ he₂ h₁₂ hr)

theorem lI_two_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 0).map (linMap r) = ℂ ∙ vI e₁ e₂ 3 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 0 (by norm_num)) (vI_two_0 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 3).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 0 :=
  map_inv_of_map_eq (lI_two_0 he₁ he₂ h₁₂ hr)

theorem lI_two_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 1).map (linMap r) = ℂ ∙ vI e₁ e₂ 8 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 1 (by norm_num)) (vI_two_1 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_8 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 8).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 1 :=
  map_inv_of_map_eq (lI_two_1 he₁ he₂ h₁₂ hr)

theorem lI_two_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 2).map (linMap r) = ℂ ∙ vI e₁ e₂ 2 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 2 (by norm_num)) (vI_two_2 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_2 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 2).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 2 :=
  map_inv_of_map_eq (lI_two_2 he₁ he₂ h₁₂ hr)

theorem lI_two_3 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 3).map (linMap r) = ℂ ∙ vI e₁ e₂ 10 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 3 (by norm_num)) (vI_two_3 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_10 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 10).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 3 :=
  map_inv_of_map_eq (lI_two_3 he₁ he₂ h₁₂ hr)

theorem lI_two_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 4).map (linMap r) = ℂ ∙ vI e₁ e₂ 11 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 4 (by norm_num)) (vI_two_4 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_11 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 11).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 4 :=
  map_inv_of_map_eq (lI_two_4 he₁ he₂ h₁₂ hr)

theorem lI_two_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 5).map (linMap r) = ℂ ∙ vI e₁ e₂ 4 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 5 (by norm_num)) (vI_two_5 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_4 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 4).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 5 :=
  map_inv_of_map_eq (lI_two_5 he₁ he₂ h₁₂ hr)

theorem lI_two_6 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 6).map (linMap r) = ℂ ∙ vI e₁ e₂ 0 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 6 (by norm_num)) (vI_two_6 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_0 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 0).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 6 :=
  map_inv_of_map_eq (lI_two_6 he₁ he₂ h₁₂ hr)

theorem lI_two_7 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 7).map (linMap r) = ℂ ∙ vI e₁ e₂ 7 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 7 (by norm_num)) (vI_two_7 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_7 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 7).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 7 :=
  map_inv_of_map_eq (lI_two_7 he₁ he₂ h₁₂ hr)

theorem lI_two_8 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 8).map (linMap r) = ℂ ∙ vI e₁ e₂ 5 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 8 (by norm_num)) (vI_two_8 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_5 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 5).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 8 :=
  map_inv_of_map_eq (lI_two_8 he₁ he₂ h₁₂ hr)

theorem lI_two_9 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 9).map (linMap r) = ℂ ∙ vI e₁ e₂ 6 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 9 (by norm_num)) (vI_two_9 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_6 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 6).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 9 :=
  map_inv_of_map_eq (lI_two_9 he₁ he₂ h₁₂ hr)

theorem lI_two_10 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 10).map (linMap r) = ℂ ∙ vI e₁ e₂ 9 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 10 (by norm_num)) (vI_two_10 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_9 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 9).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 10 :=
  map_inv_of_map_eq (lI_two_10 he₁ he₂ h₁₂ hr)

theorem lI_two_11 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 11).map (linMap r) = ℂ ∙ vI e₁ e₂ 1 :=
  map_span_eq_of_apply_eq_smul (vI_ne he₁ he₂ h₁₂ 11 (by norm_num)) (vI_two_11 he₁ he₂ h₁₂ hr)

theorem lI_two_inv_1 (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5)) :
    (ℂ ∙ vI e₁ e₂ 1).map (linMap r⁻¹) = ℂ ∙ vI e₁ e₂ 11 :=
  map_inv_of_map_eq (lI_two_11 he₁ he₂ h₁₂ hr)

end LineActions

section LabelGroups

/-- The scalars of order dividing `n`. -/
def rootScalars (n : ℕ) : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | g ∈ scalars ∧ g ^ n = 1}
  mul_mem' := by
    rintro g h ⟨hg, hgn⟩ ⟨hh, hhn⟩
    exact ⟨scalars.mul_mem hg hh, by rw [(commute_of_mem_scalars hg h).mul_pow, hgn, hhn, one_mul]⟩
  one_mem' := ⟨scalars.one_mem, one_pow n⟩
  inv_mem' := by
    rintro g ⟨hg, hgn⟩
    exact ⟨scalars.inv_mem hg, by rw [inv_pow, hgn, inv_one]⟩

instance rootScalars_normal (n : ℕ) : (rootScalars n : Subgroup (V ≃ₗᵢ[ℂ] V)).Normal where
  conj_mem g hg h := by
    rw [← (commute_of_mem_scalars hg.1 h).eq, mul_inv_cancel_right]; exact hg

theorem finite_rootScalars [Nontrivial V] {n : ℕ} (hn : 0 < n) :
    Finite (rootScalars n : Subgroup (V ≃ₗᵢ[ℂ] V)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hc : ∀ g : (rootScalars n : Subgroup (V ≃ₗᵢ[ℂ] V)), ∃ c : ℂ, c ^ n = 1 ∧ ∀ w, g.1 w = c • w := by
    rintro ⟨g, ⟨c, hc⟩, hgn⟩
    refine ⟨c, ?_, hc⟩
    have h1 : (g ^ n) v = c ^ n • v := by
      have : ∀ m : ℕ, (g ^ m) v = c ^ m • v := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih,
            map_smul, hc, smul_smul, ← pow_succ]
      exact this n
    rw [hgn, LinearIsometryEquiv.coe_one, id] at h1
    have := congrArg (fun x => x) h1
    have h2 : (c ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv)
  refine Finite.of_injective (β := Polynomial.nthRootsFinset n (1 : ℂ))
    (fun g => ⟨(hc g).choose, by rw [Polynomial.mem_nthRootsFinset hn]; exact (hc g).choose_spec.1⟩) ?_
  intro g h hgh
  have e := congrArg Subtype.val hgh
  simp only at e
  apply Subtype.ext
  refine LinearIsometryEquiv.ext fun w => ?_
  rw [(hc g).choose_spec.2, (hc h).choose_spec.2, e]

/-- A finite group generated with the scalars of order dividing `n` is finite. -/
theorem finite_sup_rootScalars [Nontrivial V] (K : Subgroup (V ≃ₗᵢ[ℂ] V)) [Finite K] {n : ℕ}
    (hn : 0 < n) : Finite (K ⊔ rootScalars n : Subgroup (V ≃ₗᵢ[ℂ] V)) := by
  have := finite_rootScalars (V := V) hn
  set N : Subgroup (V ≃ₗᵢ[ℂ] V) := rootScalars n
  have hset : ((K ⊔ N : Subgroup (V ≃ₗᵢ[ℂ] V)) : Set (V ≃ₗᵢ[ℂ] V)) =
      (K : Set (V ≃ₗᵢ[ℂ] V)) * (N : Set (V ≃ₗᵢ[ℂ] V)) := Subgroup.mul_normal _ _
  have hfin : ((K : Set (V ≃ₗᵢ[ℂ] V)) * (N : Set (V ≃ₗᵢ[ℂ] V))).Finite :=
    (Set.toFinite _).mul (Set.toFinite _)
  rw [← hset] at hfin
  exact hfin.to_subtype

theorem stType_cases (k : ℕ) : stType k = 3 ∨ stType k = 4 ∨ stType k = 5 := by
  unfold stType; split_ifs <;> simp

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2)
include hV

omit [FiniteDimensional ℂ V] in
/-- A reflection whose `n`-th power is a scalar has `n`-th power `1`. -/
theorem pow_eq_one_of_pow_mem_scalars {r : V ≃ₗᵢ[ℂ] V} (hr : IsReflection (linMap r)) {n : ℕ}
    (h : r ^ n ∈ scalars) : r ^ n = 1 := by
  obtain ⟨a, ha, ζ, -, hra, hfix⟩ := exists_root r hr
  obtain ⟨w, hw, haw⟩ := exists_orth_unit hV ha
  obtain ⟨c, hc⟩ := h
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hrw : (r ^ n) w = w := by rw [pow_apply_of_root r ha hra hfix, haw]; simp
  have hc1 : c = 1 := by
    rw [hc] at hrw
    have : (c - 1) • w = 0 := by rw [sub_smul, one_smul, hrw, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw0)
  ext v; rw [hc, hc1, one_smul]; rfl

/-- A reflection of `K S`, `K` finite, has order dividing `|K|`. -/
theorem pow_card_eq_one_of_mem_sup {K : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite K] {r : V ≃ₗᵢ[ℂ] V}
    (hrH : r ∈ K ⊔ scalars) (hr : IsReflection (linMap r)) : r ^ Nat.card K = 1 := by
  obtain ⟨s, hs, k, hk, rfl⟩ := mem_sup_scalars_iff.mp hrH
  apply pow_eq_one_of_pow_mem_scalars hV hr
  have hk1 : k ^ Nat.card K = 1 := by
    have := pow_card_eq_one' (G := K) (x := ⟨k, hk⟩)
    exact congrArg Subtype.val this
  rw [(commute_of_mem_scalars hs k).mul_pow, hk1, mul_one]
  exact scalars.pow_mem hs _

/-- Every reflection of `K S`, `K` finite, lies in the finite group `K ⊔ μ_{|K|}`. -/
theorem mem_sup_rootScalars_of_isReflection {K : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite K]
    {r : V ≃ₗᵢ[ℂ] V} (hrH : r ∈ K ⊔ scalars) (hr : IsReflection (linMap r)) :
    r ∈ K ⊔ rootScalars (Nat.card K) := by
  have hN := pow_card_eq_one_of_mem_sup hV hrH hr
  obtain ⟨s, hs, k, hk, rfl⟩ := mem_sup_scalars_iff.mp hrH
  have hk1 : k ^ Nat.card K = 1 := by
    have := pow_card_eq_one' (G := K) (x := ⟨k, hk⟩)
    exact congrArg Subtype.val this
  have hsN : s ^ Nat.card K = 1 := by
    rw [(commute_of_mem_scalars hs k).mul_pow, hk1, mul_one] at hN; exact hN
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨hs, hsN⟩) (Subgroup.mem_sup_left hk)

/-- **The label groups are finite unitary reflection groups.** -/
theorem isUnitaryReflectionGroup_labelGroup {K : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite K] (e₁ e₂ : V)
    (D : ℕ → Prop → Prop → Prop) : IsUnitaryReflectionGroup (labelGroup (K ⊔ scalars) e₁ e₂ D) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have hle : labelGroup (K ⊔ scalars) e₁ e₂ D ≤ K ⊔ rootScalars (Nat.card K) :=
    (Subgroup.closure_le _).mpr fun r ⟨hrH, hr, _⟩ => mem_sup_rootScalars_of_isReflection hV hrH hr
  have := finite_sup_rootScalars K (n := Nat.card K) Nat.card_pos
  refine ⟨Finite.of_injective _ (Subgroup.inclusion_injective hle), le_antisymm ?_ ?_⟩
  · exact (Subgroup.closure_le _).mpr fun r hr => hr.1
  · exact Subgroup.closure_mono fun r ⟨hrH, hr, hD⟩ => ⟨Subgroup.subset_closure ⟨hrH, hr, hD⟩, hr⟩

/-- **The groups `G₄, …, G₂₂` are finite unitary reflection groups.** -/
theorem isUnitaryReflectionGroup_stGroup {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℂ e₁ e₂ = 0) (k : ℕ) : IsUnitaryReflectionGroup (stGroup k e₁ e₂) := by
  have := finite_modelClosure he₁ he₂ h₁₂ hV (stType_cases k)
  exact isUnitaryReflectionGroup_labelGroup hV e₁ e₂ (stLabel k)

end LabelGroups

section Relations

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- An element fixing three vertex lines of a model is a scalar. -/
theorem mem_scalars_of_fix_vtx {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) {g : V ≃ₗᵢ[ℂ] V}
    (h0 : (ℂ ∙ vtx t e₁ e₂ 0).map (linMap g) = ℂ ∙ vtx t e₁ e₂ 0)
    (h1 : (ℂ ∙ vtx t e₁ e₂ 1).map (linMap g) = ℂ ∙ vtx t e₁ e₂ 1)
    (h2 : (ℂ ∙ vtx t e₁ e₂ 2).map (linMap g) = ℂ ∙ vtx t e₁ e₂ 2) : g ∈ scalars := by
  obtain ⟨h01, h02, h12⟩ := vtx_lines_ne he₁ he₂ h₁₂ ht (e₁ := e₁) (e₂ := e₂)
  have hN : 2 < nVtx t := by rcases ht with rfl | rfl | rfl <;> simp [nVtx]
  exact mem_scalars_of_fix_three hV
    (finrank_span_singleton (vtx_ne_zero he₁ he₂ h₁₂ ht 0 (by omega)))
    (finrank_span_singleton (vtx_ne_zero he₁ he₂ h₁₂ ht 1 (by omega)))
    (finrank_span_singleton (vtx_ne_zero he₁ he₂ h₁₂ ht 2 (by omega))) h01 h02 h12 h0 h1 h2

theorem mem_scalars_of_fix_vT {g : V ≃ₗᵢ[ℂ] V}
    (h0 : (ℂ ∙ vT e₁ e₂ 0).map (linMap g) = ℂ ∙ vT e₁ e₂ 0)
    (h1 : (ℂ ∙ vT e₁ e₂ 1).map (linMap g) = ℂ ∙ vT e₁ e₂ 1)
    (h2 : (ℂ ∙ vT e₁ e₂ 2).map (linMap g) = ℂ ∙ vT e₁ e₂ 2) : g ∈ scalars :=
  mem_scalars_of_fix_vtx hV he₁ he₂ h₁₂ (Or.inl rfl) (by rwa [vtx_three]) (by rwa [vtx_three])
    (by rwa [vtx_three])

theorem mem_scalars_of_fix_vO {g : V ≃ₗᵢ[ℂ] V}
    (h0 : (ℂ ∙ vO e₁ e₂ 0).map (linMap g) = ℂ ∙ vO e₁ e₂ 0)
    (h1 : (ℂ ∙ vO e₁ e₂ 1).map (linMap g) = ℂ ∙ vO e₁ e₂ 1)
    (h2 : (ℂ ∙ vO e₁ e₂ 2).map (linMap g) = ℂ ∙ vO e₁ e₂ 2) : g ∈ scalars :=
  mem_scalars_of_fix_vtx hV he₁ he₂ h₁₂ (Or.inr (Or.inl rfl)) (by rwa [vtx_four])
    (by rwa [vtx_four]) (by rwa [vtx_four])

theorem mem_scalars_of_fix_vI {g : V ≃ₗᵢ[ℂ] V}
    (h0 : (ℂ ∙ vI e₁ e₂ 0).map (linMap g) = ℂ ∙ vI e₁ e₂ 0)
    (h1 : (ℂ ∙ vI e₁ e₂ 1).map (linMap g) = ℂ ∙ vI e₁ e₂ 1)
    (h2 : (ℂ ∙ vI e₁ e₂ 2).map (linMap g) = ℂ ∙ vI e₁ e₂ 2) : g ∈ scalars :=
  mem_scalars_of_fix_vtx hV he₁ he₂ h₁₂ (Or.inr (Or.inr rfl)) (by rwa [vtx_five])
    (by rwa [vtx_five]) (by rwa [vtx_five])

variable {r₁ r₂ : V ≃ₗᵢ[ℂ] V}

section Tetrahedral

variable (h1 : r₁ ∈ reflSet e₁ (zetaT 3)) (h2 : r₂ ∈ reflSet (normRoot e₁ e₂ (cT 3)) (zetaT 3))
include h1 h2

theorem T_sq : (r₁ * r₂⁻¹) ^ 2 ∈ scalars := by
  refine mem_scalars_of_fix_vT hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [pow_two, map_linMap_mul, lT_one_0 he₁ he₂ h₁₂ h1, lT_one_inv_0 he₁ he₂ h₁₂ h1, lT_one_1 he₁ he₂ h₁₂ h1, lT_one_inv_3 he₁ he₂ h₁₂ h1, lT_one_2 he₁ he₂ h₁₂ h1, lT_one_inv_1 he₁ he₂ h₁₂ h1, lT_one_3 he₁ he₂ h₁₂ h1, lT_one_inv_2 he₁ he₂ h₁₂ h1, lT_two_0 he₁ he₂ h₁₂ h2, lT_two_inv_2 he₁ he₂ h₁₂ h2, lT_two_1 he₁ he₂ h₁₂ h2, lT_two_inv_1 he₁ he₂ h₁₂ h2, lT_two_2 he₁ he₂ h₁₂ h2, lT_two_inv_3 he₁ he₂ h₁₂ h2, lT_two_3 he₁ he₂ h₁₂ h2, lT_two_inv_0 he₁ he₂ h₁₂ h2]

theorem T_move : (ℂ ∙ vT e₁ e₂ 0).map (linMap (r₁ * r₂⁻¹)) = ℂ ∙ vT e₁ e₂ 2 := by
  simp only [map_linMap_mul, lT_one_0 he₁ he₂ h₁₂ h1, lT_one_inv_0 he₁ he₂ h₁₂ h1, lT_one_1 he₁ he₂ h₁₂ h1, lT_one_inv_3 he₁ he₂ h₁₂ h1, lT_one_2 he₁ he₂ h₁₂ h1, lT_one_inv_1 he₁ he₂ h₁₂ h1, lT_one_3 he₁ he₂ h₁₂ h1, lT_one_inv_2 he₁ he₂ h₁₂ h1, lT_two_0 he₁ he₂ h₁₂ h2, lT_two_inv_2 he₁ he₂ h₁₂ h2, lT_two_1 he₁ he₂ h₁₂ h2, lT_two_inv_1 he₁ he₂ h₁₂ h2, lT_two_2 he₁ he₂ h₁₂ h2, lT_two_inv_3 he₁ he₂ h₁₂ h2, lT_two_3 he₁ he₂ h₁₂ h2, lT_two_inv_0 he₁ he₂ h₁₂ h2]

theorem T_orbit : (ℂ ∙ vT e₁ e₂ 0).map (linMap (r₁ * r₂)) = ℂ ∙ vT e₁ e₂ 1 := by
  simp only [map_linMap_mul, lT_one_0 he₁ he₂ h₁₂ h1, lT_one_inv_0 he₁ he₂ h₁₂ h1, lT_one_1 he₁ he₂ h₁₂ h1, lT_one_inv_3 he₁ he₂ h₁₂ h1, lT_one_2 he₁ he₂ h₁₂ h1, lT_one_inv_1 he₁ he₂ h₁₂ h1, lT_one_3 he₁ he₂ h₁₂ h1, lT_one_inv_2 he₁ he₂ h₁₂ h1, lT_two_0 he₁ he₂ h₁₂ h2, lT_two_inv_2 he₁ he₂ h₁₂ h2, lT_two_1 he₁ he₂ h₁₂ h2, lT_two_inv_1 he₁ he₂ h₁₂ h2, lT_two_2 he₁ he₂ h₁₂ h2, lT_two_inv_3 he₁ he₂ h₁₂ h2, lT_two_3 he₁ he₂ h₁₂ h2, lT_two_inv_0 he₁ he₂ h₁₂ h2]

end Tetrahedral

section Octahedral

variable (h1 : r₁ ∈ reflSet e₁ (zetaT 4)) (h2 : r₂ ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4))
include h1 h2

theorem O_sq : (r₁ * r₁ * r₂) ^ 2 ∈ scalars := by
  refine mem_scalars_of_fix_vO hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [pow_two, map_linMap_mul, lO_one_0 he₁ he₂ h₁₂ h1, lO_one_inv_0 he₁ he₂ h₁₂ h1, lO_one_1 he₁ he₂ h₁₂ h1, lO_one_inv_1 he₁ he₂ h₁₂ h1, lO_one_2 he₁ he₂ h₁₂ h1, lO_one_inv_5 he₁ he₂ h₁₂ h1, lO_one_3 he₁ he₂ h₁₂ h1, lO_one_inv_2 he₁ he₂ h₁₂ h1, lO_one_4 he₁ he₂ h₁₂ h1, lO_one_inv_3 he₁ he₂ h₁₂ h1, lO_one_5 he₁ he₂ h₁₂ h1, lO_one_inv_4 he₁ he₂ h₁₂ h1, lO_two_0 he₁ he₂ h₁₂ h2, lO_two_inv_3 he₁ he₂ h₁₂ h2, lO_two_1 he₁ he₂ h₁₂ h2, lO_two_inv_5 he₁ he₂ h₁₂ h2, lO_two_2 he₁ he₂ h₁₂ h2, lO_two_inv_2 he₁ he₂ h₁₂ h2, lO_two_3 he₁ he₂ h₁₂ h2, lO_two_inv_1 he₁ he₂ h₁₂ h2, lO_two_4 he₁ he₂ h₁₂ h2, lO_two_inv_4 he₁ he₂ h₁₂ h2, lO_two_5 he₁ he₂ h₁₂ h2, lO_two_inv_0 he₁ he₂ h₁₂ h2]

theorem O_cube : (r₁ * r₂) ^ 3 ∈ scalars := by
  refine mem_scalars_of_fix_vO hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [pow_succ, pow_zero, one_mul, map_linMap_mul, lO_one_0 he₁ he₂ h₁₂ h1, lO_one_inv_0 he₁ he₂ h₁₂ h1, lO_one_1 he₁ he₂ h₁₂ h1, lO_one_inv_1 he₁ he₂ h₁₂ h1, lO_one_2 he₁ he₂ h₁₂ h1, lO_one_inv_5 he₁ he₂ h₁₂ h1, lO_one_3 he₁ he₂ h₁₂ h1, lO_one_inv_2 he₁ he₂ h₁₂ h1, lO_one_4 he₁ he₂ h₁₂ h1, lO_one_inv_3 he₁ he₂ h₁₂ h1, lO_one_5 he₁ he₂ h₁₂ h1, lO_one_inv_4 he₁ he₂ h₁₂ h1, lO_two_0 he₁ he₂ h₁₂ h2, lO_two_inv_3 he₁ he₂ h₁₂ h2, lO_two_1 he₁ he₂ h₁₂ h2, lO_two_inv_5 he₁ he₂ h₁₂ h2, lO_two_2 he₁ he₂ h₁₂ h2, lO_two_inv_2 he₁ he₂ h₁₂ h2, lO_two_3 he₁ he₂ h₁₂ h2, lO_two_inv_1 he₁ he₂ h₁₂ h2, lO_two_4 he₁ he₂ h₁₂ h2, lO_two_inv_4 he₁ he₂ h₁₂ h2, lO_two_5 he₁ he₂ h₁₂ h2, lO_two_inv_0 he₁ he₂ h₁₂ h2]

theorem O_move : (ℂ ∙ vO e₁ e₂ 0).map (linMap (r₁ * r₂)) = ℂ ∙ vO e₁ e₂ 2 := by
  simp only [map_linMap_mul, lO_one_0 he₁ he₂ h₁₂ h1, lO_one_inv_0 he₁ he₂ h₁₂ h1, lO_one_1 he₁ he₂ h₁₂ h1, lO_one_inv_1 he₁ he₂ h₁₂ h1, lO_one_2 he₁ he₂ h₁₂ h1, lO_one_inv_5 he₁ he₂ h₁₂ h1, lO_one_3 he₁ he₂ h₁₂ h1, lO_one_inv_2 he₁ he₂ h₁₂ h1, lO_one_4 he₁ he₂ h₁₂ h1, lO_one_inv_3 he₁ he₂ h₁₂ h1, lO_one_5 he₁ he₂ h₁₂ h1, lO_one_inv_4 he₁ he₂ h₁₂ h1, lO_two_0 he₁ he₂ h₁₂ h2, lO_two_inv_3 he₁ he₂ h₁₂ h2, lO_two_1 he₁ he₂ h₁₂ h2, lO_two_inv_5 he₁ he₂ h₁₂ h2, lO_two_2 he₁ he₂ h₁₂ h2, lO_two_inv_2 he₁ he₂ h₁₂ h2, lO_two_3 he₁ he₂ h₁₂ h2, lO_two_inv_1 he₁ he₂ h₁₂ h2, lO_two_4 he₁ he₂ h₁₂ h2, lO_two_inv_4 he₁ he₂ h₁₂ h2, lO_two_5 he₁ he₂ h₁₂ h2, lO_two_inv_0 he₁ he₂ h₁₂ h2]

/-- `r₁ r₁ r₂` fixes no vertex line. -/
theorem O_fix_free : ∀ i < 6,
    (ℂ ∙ vO e₁ e₂ i).map (linMap (r₁ * r₁ * r₂)) ≠ ℂ ∙ vO e₁ e₂ i := by
  have hz : zetaT 4 ≠ 0 := (zetaT_isPrimitiveRoot (t := 4) (by norm_num)).ne_zero (by norm_num)
  intro i hi
  interval_cases i <;> simp only [map_linMap_mul, lO_one_0 he₁ he₂ h₁₂ h1, lO_one_inv_0 he₁ he₂ h₁₂ h1, lO_one_1 he₁ he₂ h₁₂ h1, lO_one_inv_1 he₁ he₂ h₁₂ h1, lO_one_2 he₁ he₂ h₁₂ h1, lO_one_inv_5 he₁ he₂ h₁₂ h1, lO_one_3 he₁ he₂ h₁₂ h1, lO_one_inv_2 he₁ he₂ h₁₂ h1, lO_one_4 he₁ he₂ h₁₂ h1, lO_one_inv_3 he₁ he₂ h₁₂ h1, lO_one_5 he₁ he₂ h₁₂ h1, lO_one_inv_4 he₁ he₂ h₁₂ h1, lO_two_0 he₁ he₂ h₁₂ h2, lO_two_inv_3 he₁ he₂ h₁₂ h2, lO_two_1 he₁ he₂ h₁₂ h2, lO_two_inv_5 he₁ he₂ h₁₂ h2, lO_two_2 he₁ he₂ h₁₂ h2, lO_two_inv_2 he₁ he₂ h₁₂ h2, lO_two_3 he₁ he₂ h₁₂ h2, lO_two_inv_1 he₁ he₂ h₁₂ h2, lO_two_4 he₁ he₂ h₁₂ h2, lO_two_inv_4 he₁ he₂ h₁₂ h2, lO_two_5 he₁ he₂ h₁₂ h2, lO_two_inv_0 he₁ he₂ h₁₂ h2] <;>
    refine span_pair_ne he₁ he₂ h₁₂ ?_ <;> norm_num [hz]

theorem O_relation {s : V ≃ₗᵢ[ℂ] V}
    (hs : ∀ ℓ : Submodule ℂ V, ℓ.map (linMap s) = ℓ.map (linMap (r₁ * r₁ * r₂))) :
    r₁⁻¹ * (s * (r₁ * s * r₁⁻¹) * (r₂ * s * r₂⁻¹)) ∈ scalars := by
  refine mem_scalars_of_fix_vO hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [map_linMap_mul, hs, lO_one_0 he₁ he₂ h₁₂ h1, lO_one_inv_0 he₁ he₂ h₁₂ h1, lO_one_1 he₁ he₂ h₁₂ h1, lO_one_inv_1 he₁ he₂ h₁₂ h1, lO_one_2 he₁ he₂ h₁₂ h1, lO_one_inv_5 he₁ he₂ h₁₂ h1, lO_one_3 he₁ he₂ h₁₂ h1, lO_one_inv_2 he₁ he₂ h₁₂ h1, lO_one_4 he₁ he₂ h₁₂ h1, lO_one_inv_3 he₁ he₂ h₁₂ h1, lO_one_5 he₁ he₂ h₁₂ h1, lO_one_inv_4 he₁ he₂ h₁₂ h1, lO_two_0 he₁ he₂ h₁₂ h2, lO_two_inv_3 he₁ he₂ h₁₂ h2, lO_two_1 he₁ he₂ h₁₂ h2, lO_two_inv_5 he₁ he₂ h₁₂ h2, lO_two_2 he₁ he₂ h₁₂ h2, lO_two_inv_2 he₁ he₂ h₁₂ h2, lO_two_3 he₁ he₂ h₁₂ h2, lO_two_inv_1 he₁ he₂ h₁₂ h2, lO_two_4 he₁ he₂ h₁₂ h2, lO_two_inv_4 he₁ he₂ h₁₂ h2, lO_two_5 he₁ he₂ h₁₂ h2, lO_two_inv_0 he₁ he₂ h₁₂ h2]

theorem O_conj : r₂⁻¹ * ((r₁ * r₂) * r₁ * (r₁ * r₂)⁻¹) ∈ scalars := by
  refine mem_scalars_of_fix_vO hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [mul_inv_rev, map_linMap_mul, lO_one_0 he₁ he₂ h₁₂ h1, lO_one_inv_0 he₁ he₂ h₁₂ h1, lO_one_1 he₁ he₂ h₁₂ h1, lO_one_inv_1 he₁ he₂ h₁₂ h1, lO_one_2 he₁ he₂ h₁₂ h1, lO_one_inv_5 he₁ he₂ h₁₂ h1, lO_one_3 he₁ he₂ h₁₂ h1, lO_one_inv_2 he₁ he₂ h₁₂ h1, lO_one_4 he₁ he₂ h₁₂ h1, lO_one_inv_3 he₁ he₂ h₁₂ h1, lO_one_5 he₁ he₂ h₁₂ h1, lO_one_inv_4 he₁ he₂ h₁₂ h1, lO_two_0 he₁ he₂ h₁₂ h2, lO_two_inv_3 he₁ he₂ h₁₂ h2, lO_two_1 he₁ he₂ h₁₂ h2, lO_two_inv_5 he₁ he₂ h₁₂ h2, lO_two_2 he₁ he₂ h₁₂ h2, lO_two_inv_2 he₁ he₂ h₁₂ h2, lO_two_3 he₁ he₂ h₁₂ h2, lO_two_inv_1 he₁ he₂ h₁₂ h2, lO_two_4 he₁ he₂ h₁₂ h2, lO_two_inv_4 he₁ he₂ h₁₂ h2, lO_two_5 he₁ he₂ h₁₂ h2, lO_two_inv_0 he₁ he₂ h₁₂ h2]

end Octahedral

section Icosahedral

variable (h1 : r₁ ∈ reflSet e₁ (zetaT 5)) (h2 : r₂ ∈ reflSet (normRoot e₁ e₂ (cT 5)) (zetaT 5))
include h1 h2

theorem I_sq : (r₁ * r₁ * r₂) ^ 2 ∈ scalars := by
  refine mem_scalars_of_fix_vI hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [pow_two, map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ h1, lI_one_inv_0 he₁ he₂ h₁₂ h1, lI_one_1 he₁ he₂ h₁₂ h1, lI_one_inv_1 he₁ he₂ h₁₂ h1, lI_one_2 he₁ he₂ h₁₂ h1, lI_one_inv_6 he₁ he₂ h₁₂ h1, lI_one_3 he₁ he₂ h₁₂ h1, lI_one_inv_2 he₁ he₂ h₁₂ h1, lI_one_4 he₁ he₂ h₁₂ h1, lI_one_inv_3 he₁ he₂ h₁₂ h1, lI_one_5 he₁ he₂ h₁₂ h1, lI_one_inv_4 he₁ he₂ h₁₂ h1, lI_one_6 he₁ he₂ h₁₂ h1, lI_one_inv_5 he₁ he₂ h₁₂ h1, lI_one_7 he₁ he₂ h₁₂ h1, lI_one_inv_11 he₁ he₂ h₁₂ h1, lI_one_8 he₁ he₂ h₁₂ h1, lI_one_inv_7 he₁ he₂ h₁₂ h1, lI_one_9 he₁ he₂ h₁₂ h1, lI_one_inv_8 he₁ he₂ h₁₂ h1, lI_one_10 he₁ he₂ h₁₂ h1, lI_one_inv_9 he₁ he₂ h₁₂ h1, lI_one_11 he₁ he₂ h₁₂ h1, lI_one_inv_10 he₁ he₂ h₁₂ h1, lI_two_0 he₁ he₂ h₁₂ h2, lI_two_inv_3 he₁ he₂ h₁₂ h2, lI_two_1 he₁ he₂ h₁₂ h2, lI_two_inv_8 he₁ he₂ h₁₂ h2, lI_two_2 he₁ he₂ h₁₂ h2, lI_two_inv_2 he₁ he₂ h₁₂ h2, lI_two_3 he₁ he₂ h₁₂ h2, lI_two_inv_10 he₁ he₂ h₁₂ h2, lI_two_4 he₁ he₂ h₁₂ h2, lI_two_inv_11 he₁ he₂ h₁₂ h2, lI_two_5 he₁ he₂ h₁₂ h2, lI_two_inv_4 he₁ he₂ h₁₂ h2, lI_two_6 he₁ he₂ h₁₂ h2, lI_two_inv_0 he₁ he₂ h₁₂ h2, lI_two_7 he₁ he₂ h₁₂ h2, lI_two_inv_7 he₁ he₂ h₁₂ h2, lI_two_8 he₁ he₂ h₁₂ h2, lI_two_inv_5 he₁ he₂ h₁₂ h2, lI_two_9 he₁ he₂ h₁₂ h2, lI_two_inv_6 he₁ he₂ h₁₂ h2, lI_two_10 he₁ he₂ h₁₂ h2, lI_two_inv_9 he₁ he₂ h₁₂ h2, lI_two_11 he₁ he₂ h₁₂ h2, lI_two_inv_1 he₁ he₂ h₁₂ h2]

theorem I_cube : (r₁ * r₂) ^ 3 ∈ scalars := by
  refine mem_scalars_of_fix_vI hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [pow_succ, pow_zero, one_mul, map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ h1, lI_one_inv_0 he₁ he₂ h₁₂ h1, lI_one_1 he₁ he₂ h₁₂ h1, lI_one_inv_1 he₁ he₂ h₁₂ h1, lI_one_2 he₁ he₂ h₁₂ h1, lI_one_inv_6 he₁ he₂ h₁₂ h1, lI_one_3 he₁ he₂ h₁₂ h1, lI_one_inv_2 he₁ he₂ h₁₂ h1, lI_one_4 he₁ he₂ h₁₂ h1, lI_one_inv_3 he₁ he₂ h₁₂ h1, lI_one_5 he₁ he₂ h₁₂ h1, lI_one_inv_4 he₁ he₂ h₁₂ h1, lI_one_6 he₁ he₂ h₁₂ h1, lI_one_inv_5 he₁ he₂ h₁₂ h1, lI_one_7 he₁ he₂ h₁₂ h1, lI_one_inv_11 he₁ he₂ h₁₂ h1, lI_one_8 he₁ he₂ h₁₂ h1, lI_one_inv_7 he₁ he₂ h₁₂ h1, lI_one_9 he₁ he₂ h₁₂ h1, lI_one_inv_8 he₁ he₂ h₁₂ h1, lI_one_10 he₁ he₂ h₁₂ h1, lI_one_inv_9 he₁ he₂ h₁₂ h1, lI_one_11 he₁ he₂ h₁₂ h1, lI_one_inv_10 he₁ he₂ h₁₂ h1, lI_two_0 he₁ he₂ h₁₂ h2, lI_two_inv_3 he₁ he₂ h₁₂ h2, lI_two_1 he₁ he₂ h₁₂ h2, lI_two_inv_8 he₁ he₂ h₁₂ h2, lI_two_2 he₁ he₂ h₁₂ h2, lI_two_inv_2 he₁ he₂ h₁₂ h2, lI_two_3 he₁ he₂ h₁₂ h2, lI_two_inv_10 he₁ he₂ h₁₂ h2, lI_two_4 he₁ he₂ h₁₂ h2, lI_two_inv_11 he₁ he₂ h₁₂ h2, lI_two_5 he₁ he₂ h₁₂ h2, lI_two_inv_4 he₁ he₂ h₁₂ h2, lI_two_6 he₁ he₂ h₁₂ h2, lI_two_inv_0 he₁ he₂ h₁₂ h2, lI_two_7 he₁ he₂ h₁₂ h2, lI_two_inv_7 he₁ he₂ h₁₂ h2, lI_two_8 he₁ he₂ h₁₂ h2, lI_two_inv_5 he₁ he₂ h₁₂ h2, lI_two_9 he₁ he₂ h₁₂ h2, lI_two_inv_6 he₁ he₂ h₁₂ h2, lI_two_10 he₁ he₂ h₁₂ h2, lI_two_inv_9 he₁ he₂ h₁₂ h2, lI_two_11 he₁ he₂ h₁₂ h2, lI_two_inv_1 he₁ he₂ h₁₂ h2]

theorem I_move_sq : (ℂ ∙ vI e₁ e₂ 0).map (linMap (r₁ * r₁ * r₂)) = ℂ ∙ vI e₁ e₂ 6 := by
  simp only [map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ h1, lI_one_inv_0 he₁ he₂ h₁₂ h1, lI_one_1 he₁ he₂ h₁₂ h1, lI_one_inv_1 he₁ he₂ h₁₂ h1, lI_one_2 he₁ he₂ h₁₂ h1, lI_one_inv_6 he₁ he₂ h₁₂ h1, lI_one_3 he₁ he₂ h₁₂ h1, lI_one_inv_2 he₁ he₂ h₁₂ h1, lI_one_4 he₁ he₂ h₁₂ h1, lI_one_inv_3 he₁ he₂ h₁₂ h1, lI_one_5 he₁ he₂ h₁₂ h1, lI_one_inv_4 he₁ he₂ h₁₂ h1, lI_one_6 he₁ he₂ h₁₂ h1, lI_one_inv_5 he₁ he₂ h₁₂ h1, lI_one_7 he₁ he₂ h₁₂ h1, lI_one_inv_11 he₁ he₂ h₁₂ h1, lI_one_8 he₁ he₂ h₁₂ h1, lI_one_inv_7 he₁ he₂ h₁₂ h1, lI_one_9 he₁ he₂ h₁₂ h1, lI_one_inv_8 he₁ he₂ h₁₂ h1, lI_one_10 he₁ he₂ h₁₂ h1, lI_one_inv_9 he₁ he₂ h₁₂ h1, lI_one_11 he₁ he₂ h₁₂ h1, lI_one_inv_10 he₁ he₂ h₁₂ h1, lI_two_0 he₁ he₂ h₁₂ h2, lI_two_inv_3 he₁ he₂ h₁₂ h2, lI_two_1 he₁ he₂ h₁₂ h2, lI_two_inv_8 he₁ he₂ h₁₂ h2, lI_two_2 he₁ he₂ h₁₂ h2, lI_two_inv_2 he₁ he₂ h₁₂ h2, lI_two_3 he₁ he₂ h₁₂ h2, lI_two_inv_10 he₁ he₂ h₁₂ h2, lI_two_4 he₁ he₂ h₁₂ h2, lI_two_inv_11 he₁ he₂ h₁₂ h2, lI_two_5 he₁ he₂ h₁₂ h2, lI_two_inv_4 he₁ he₂ h₁₂ h2, lI_two_6 he₁ he₂ h₁₂ h2, lI_two_inv_0 he₁ he₂ h₁₂ h2, lI_two_7 he₁ he₂ h₁₂ h2, lI_two_inv_7 he₁ he₂ h₁₂ h2, lI_two_8 he₁ he₂ h₁₂ h2, lI_two_inv_5 he₁ he₂ h₁₂ h2, lI_two_9 he₁ he₂ h₁₂ h2, lI_two_inv_6 he₁ he₂ h₁₂ h2, lI_two_10 he₁ he₂ h₁₂ h2, lI_two_inv_9 he₁ he₂ h₁₂ h2, lI_two_11 he₁ he₂ h₁₂ h2, lI_two_inv_1 he₁ he₂ h₁₂ h2]

theorem I_move_cube : (ℂ ∙ vI e₁ e₂ 0).map (linMap (r₁ * r₂)) = ℂ ∙ vI e₁ e₂ 2 := by
  simp only [map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ h1, lI_one_inv_0 he₁ he₂ h₁₂ h1, lI_one_1 he₁ he₂ h₁₂ h1, lI_one_inv_1 he₁ he₂ h₁₂ h1, lI_one_2 he₁ he₂ h₁₂ h1, lI_one_inv_6 he₁ he₂ h₁₂ h1, lI_one_3 he₁ he₂ h₁₂ h1, lI_one_inv_2 he₁ he₂ h₁₂ h1, lI_one_4 he₁ he₂ h₁₂ h1, lI_one_inv_3 he₁ he₂ h₁₂ h1, lI_one_5 he₁ he₂ h₁₂ h1, lI_one_inv_4 he₁ he₂ h₁₂ h1, lI_one_6 he₁ he₂ h₁₂ h1, lI_one_inv_5 he₁ he₂ h₁₂ h1, lI_one_7 he₁ he₂ h₁₂ h1, lI_one_inv_11 he₁ he₂ h₁₂ h1, lI_one_8 he₁ he₂ h₁₂ h1, lI_one_inv_7 he₁ he₂ h₁₂ h1, lI_one_9 he₁ he₂ h₁₂ h1, lI_one_inv_8 he₁ he₂ h₁₂ h1, lI_one_10 he₁ he₂ h₁₂ h1, lI_one_inv_9 he₁ he₂ h₁₂ h1, lI_one_11 he₁ he₂ h₁₂ h1, lI_one_inv_10 he₁ he₂ h₁₂ h1, lI_two_0 he₁ he₂ h₁₂ h2, lI_two_inv_3 he₁ he₂ h₁₂ h2, lI_two_1 he₁ he₂ h₁₂ h2, lI_two_inv_8 he₁ he₂ h₁₂ h2, lI_two_2 he₁ he₂ h₁₂ h2, lI_two_inv_2 he₁ he₂ h₁₂ h2, lI_two_3 he₁ he₂ h₁₂ h2, lI_two_inv_10 he₁ he₂ h₁₂ h2, lI_two_4 he₁ he₂ h₁₂ h2, lI_two_inv_11 he₁ he₂ h₁₂ h2, lI_two_5 he₁ he₂ h₁₂ h2, lI_two_inv_4 he₁ he₂ h₁₂ h2, lI_two_6 he₁ he₂ h₁₂ h2, lI_two_inv_0 he₁ he₂ h₁₂ h2, lI_two_7 he₁ he₂ h₁₂ h2, lI_two_inv_7 he₁ he₂ h₁₂ h2, lI_two_8 he₁ he₂ h₁₂ h2, lI_two_inv_5 he₁ he₂ h₁₂ h2, lI_two_9 he₁ he₂ h₁₂ h2, lI_two_inv_6 he₁ he₂ h₁₂ h2, lI_two_10 he₁ he₂ h₁₂ h2, lI_two_inv_9 he₁ he₂ h₁₂ h2, lI_two_11 he₁ he₂ h₁₂ h2, lI_two_inv_1 he₁ he₂ h₁₂ h2]

theorem I_relation {m s : V ≃ₗᵢ[ℂ] V} (hm : m = r₁ * r₁ * r₂ ∨ m = r₁ * r₂)
    (hs : ∀ ℓ : Submodule ℂ V, ℓ.map (linMap s) = ℓ.map (linMap m)) :
    r₁⁻¹ * ((r₂⁻¹ * s * r₂) * (r₁ * r₁ * r₂⁻¹ * s * r₂ * r₁⁻¹ * r₁⁻¹)) ∈ scalars := by
  rcases hm with rfl | rfl <;>
  refine mem_scalars_of_fix_vI hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [map_linMap_mul, hs, lI_one_0 he₁ he₂ h₁₂ h1, lI_one_inv_0 he₁ he₂ h₁₂ h1, lI_one_1 he₁ he₂ h₁₂ h1, lI_one_inv_1 he₁ he₂ h₁₂ h1, lI_one_2 he₁ he₂ h₁₂ h1, lI_one_inv_6 he₁ he₂ h₁₂ h1, lI_one_3 he₁ he₂ h₁₂ h1, lI_one_inv_2 he₁ he₂ h₁₂ h1, lI_one_4 he₁ he₂ h₁₂ h1, lI_one_inv_3 he₁ he₂ h₁₂ h1, lI_one_5 he₁ he₂ h₁₂ h1, lI_one_inv_4 he₁ he₂ h₁₂ h1, lI_one_6 he₁ he₂ h₁₂ h1, lI_one_inv_5 he₁ he₂ h₁₂ h1, lI_one_7 he₁ he₂ h₁₂ h1, lI_one_inv_11 he₁ he₂ h₁₂ h1, lI_one_8 he₁ he₂ h₁₂ h1, lI_one_inv_7 he₁ he₂ h₁₂ h1, lI_one_9 he₁ he₂ h₁₂ h1, lI_one_inv_8 he₁ he₂ h₁₂ h1, lI_one_10 he₁ he₂ h₁₂ h1, lI_one_inv_9 he₁ he₂ h₁₂ h1, lI_one_11 he₁ he₂ h₁₂ h1, lI_one_inv_10 he₁ he₂ h₁₂ h1, lI_two_0 he₁ he₂ h₁₂ h2, lI_two_inv_3 he₁ he₂ h₁₂ h2, lI_two_1 he₁ he₂ h₁₂ h2, lI_two_inv_8 he₁ he₂ h₁₂ h2, lI_two_2 he₁ he₂ h₁₂ h2, lI_two_inv_2 he₁ he₂ h₁₂ h2, lI_two_3 he₁ he₂ h₁₂ h2, lI_two_inv_10 he₁ he₂ h₁₂ h2, lI_two_4 he₁ he₂ h₁₂ h2, lI_two_inv_11 he₁ he₂ h₁₂ h2, lI_two_5 he₁ he₂ h₁₂ h2, lI_two_inv_4 he₁ he₂ h₁₂ h2, lI_two_6 he₁ he₂ h₁₂ h2, lI_two_inv_0 he₁ he₂ h₁₂ h2, lI_two_7 he₁ he₂ h₁₂ h2, lI_two_inv_7 he₁ he₂ h₁₂ h2, lI_two_8 he₁ he₂ h₁₂ h2, lI_two_inv_5 he₁ he₂ h₁₂ h2, lI_two_9 he₁ he₂ h₁₂ h2, lI_two_inv_6 he₁ he₂ h₁₂ h2, lI_two_10 he₁ he₂ h₁₂ h2, lI_two_inv_9 he₁ he₂ h₁₂ h2, lI_two_11 he₁ he₂ h₁₂ h2, lI_two_inv_1 he₁ he₂ h₁₂ h2]

theorem I_conj : r₂⁻¹ * ((r₁ * r₂) * r₁ * (r₁ * r₂)⁻¹) ∈ scalars := by
  refine mem_scalars_of_fix_vI hV he₁ he₂ h₁₂ ?_ ?_ ?_ <;>
    simp only [mul_inv_rev, map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ h1, lI_one_inv_0 he₁ he₂ h₁₂ h1, lI_one_1 he₁ he₂ h₁₂ h1, lI_one_inv_1 he₁ he₂ h₁₂ h1, lI_one_2 he₁ he₂ h₁₂ h1, lI_one_inv_6 he₁ he₂ h₁₂ h1, lI_one_3 he₁ he₂ h₁₂ h1, lI_one_inv_2 he₁ he₂ h₁₂ h1, lI_one_4 he₁ he₂ h₁₂ h1, lI_one_inv_3 he₁ he₂ h₁₂ h1, lI_one_5 he₁ he₂ h₁₂ h1, lI_one_inv_4 he₁ he₂ h₁₂ h1, lI_one_6 he₁ he₂ h₁₂ h1, lI_one_inv_5 he₁ he₂ h₁₂ h1, lI_one_7 he₁ he₂ h₁₂ h1, lI_one_inv_11 he₁ he₂ h₁₂ h1, lI_one_8 he₁ he₂ h₁₂ h1, lI_one_inv_7 he₁ he₂ h₁₂ h1, lI_one_9 he₁ he₂ h₁₂ h1, lI_one_inv_8 he₁ he₂ h₁₂ h1, lI_one_10 he₁ he₂ h₁₂ h1, lI_one_inv_9 he₁ he₂ h₁₂ h1, lI_one_11 he₁ he₂ h₁₂ h1, lI_one_inv_10 he₁ he₂ h₁₂ h1, lI_two_0 he₁ he₂ h₁₂ h2, lI_two_inv_3 he₁ he₂ h₁₂ h2, lI_two_1 he₁ he₂ h₁₂ h2, lI_two_inv_8 he₁ he₂ h₁₂ h2, lI_two_2 he₁ he₂ h₁₂ h2, lI_two_inv_2 he₁ he₂ h₁₂ h2, lI_two_3 he₁ he₂ h₁₂ h2, lI_two_inv_10 he₁ he₂ h₁₂ h2, lI_two_4 he₁ he₂ h₁₂ h2, lI_two_inv_11 he₁ he₂ h₁₂ h2, lI_two_5 he₁ he₂ h₁₂ h2, lI_two_inv_4 he₁ he₂ h₁₂ h2, lI_two_6 he₁ he₂ h₁₂ h2, lI_two_inv_0 he₁ he₂ h₁₂ h2, lI_two_7 he₁ he₂ h₁₂ h2, lI_two_inv_7 he₁ he₂ h₁₂ h2, lI_two_8 he₁ he₂ h₁₂ h2, lI_two_inv_5 he₁ he₂ h₁₂ h2, lI_two_9 he₁ he₂ h₁₂ h2, lI_two_inv_6 he₁ he₂ h₁₂ h2, lI_two_10 he₁ he₂ h₁₂ h2, lI_two_inv_9 he₁ he₂ h₁₂ h2, lI_two_11 he₁ he₂ h₁₂ h2, lI_two_inv_1 he₁ he₂ h₁₂ h2]

end Icosahedral

end Relations

section FullImage

theorem isReflection_of_mem_reflSet {a : V} (ha : ‖a‖ = 1) {ζ : ℂ} (hζ1 : ζ ≠ 1) {n : ℕ}
    (hn : 0 < n) (hζn : ζ ^ n = 1) {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ reflSet a ζ) :
    IsReflection (linMap r) := by
  refine ⟨(isOfFinOrder_linMap_iff r).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩), ?_⟩
  · have := pow_mem_reflSet ha hr n
    rw [hζn] at this
    ext x; rw [this x]; simp
  · rw [range_one_sub_eq_span ha hζ1 hr]
    exact finrank_span_singleton (by rintro rfl; simp at ha)

theorem orderOf_eq_of_mem_reflSet {a : V} (ha : ‖a‖ = 1) {ζ : ℂ} {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ reflSet a ζ) : orderOf r = orderOf ζ :=
  (isPrimitiveRoot_of_root r ha (reflSet_apply_self ha hr)
    (fun v hv => by rw [hr v, hv, mul_zero, zero_smul, add_zero])).eq_orderOf

/-- A label group is normalized by its ambient group. -/
theorem conj_mem_labelGroup {H : Subgroup (V ≃ₗᵢ[ℂ] V)} {e₁ e₂ : V} {D : ℕ → Prop → Prop → Prop}
    {h : V ≃ₗᵢ[ℂ] V} (hh : h ∈ H) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ labelGroup H e₁ e₂ D) :
    h * g * h⁻¹ ∈ labelGroup H e₁ e₂ D := by
  have horb : ∀ (ℓ m : Submodule ℂ V), InOrbit H ℓ (m.map (linMap h)) ↔ InOrbit H ℓ m := by
    intro ℓ m
    constructor
    · rintro ⟨h', hh', e⟩
      refine ⟨h⁻¹ * h', H.mul_mem (H.inv_mem hh) hh', ?_⟩
      rw [map_linMap_mul, ← e, ← map_linMap_mul, inv_mul_cancel, map_linMap_one]
    · rintro ⟨h', hh', rfl⟩
      exact ⟨h * h', H.mul_mem hh hh', by rw [map_linMap_mul]⟩
  induction hg using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨hrH, hrr, hD⟩ := hr
    refine Subgroup.subset_closure ⟨H.mul_mem (H.mul_mem hh hrH) (H.inv_mem hh),
      isReflection_conj h hrr, ?_⟩
    rw [show h * r * h⁻¹ = MulAut.conj h r from rfl, MulEquiv.orderOf_eq,
      show (MulAut.conj h r : V ≃ₗᵢ[ℂ] V) = h * r * h⁻¹ from rfl, range_one_sub_conj, horb,
      horb]
    exact hD
  | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    rw [show h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) by group]
    exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    rw [show h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ by group]
    exact Subgroup.inv_mem _ hx

/-- If `G` is normalized by `H`, so is `G S`. -/
theorem conj_mem_sup_scalars {G H : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGH : ∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G) {h : V ≃ₗᵢ[ℂ] V} (hh : h ∈ H) {x : V ≃ₗᵢ[ℂ] V}
    (hx : x ∈ G ⊔ scalars) : h * x * h⁻¹ ∈ G ⊔ scalars := by
  obtain ⟨s, hs, g, hg, rfl⟩ := mem_sup_scalars_iff.mp hx
  rw [show h * (s * g) * h⁻¹ = h * s * (g * h⁻¹) by group, ← (commute_of_mem_scalars hs h).eq,
    show s * h * (g * h⁻¹) = s * (h * g * h⁻¹) by group]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hs) (Subgroup.mem_sup_left (hGH h hh g hg))

theorem mem_of_inv_mul_mem_scalars {K : Subgroup (V ≃ₗᵢ[ℂ] V)} (hSK : scalars ≤ K)
    {x w : V ≃ₗᵢ[ℂ] V} (h : x⁻¹ * w ∈ scalars) (hw : w ∈ K) : x ∈ K := by
  rw [show x = w * (x⁻¹ * w)⁻¹ by group]
  exact K.mul_mem hw (K.inv_mem (hSK h))

/-- A unitary transformation of the plane which is not a scalar becomes a reflection after
multiplication by a scalar. -/
theorem exists_scalar_mul_mem_reflSet [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2)
    {m : V ≃ₗᵢ[ℂ] V} (hm : m ∉ scalars) :
    ∃ c ∈ scalars, ∃ v : V, ‖v‖ = 1 ∧ ∃ ζ : ℂ, ζ ≠ 1 ∧ c * m ∈ reflSet v ζ := by
  obtain ⟨u, w, hu, hw, huw, α, β, hmu, hmw⟩ := exists_eigenbasis hV m
  have hαβ := ne_of_not_mem_scalars hV hm hu hw huw hmu hmw
  have hβ : ‖β‖ = 1 := by
    have := m.norm_map w
    rwa [hmw, norm_smul, hw, mul_one] at this
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hβi : ‖β⁻¹‖ = 1 := by rw [norm_inv, hβ, inv_one]
  refine ⟨scalarIso β⁻¹ hβi, scalarIso_mem _ _, u, hu, α / β, ?_, ?_⟩
  · intro h; exact hαβ (by rw [div_eq_one_iff_eq hβ0] at h; exact h)
  · refine mem_reflSet_of_apply hV hu hw huw ?_ ?_
    · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hmu, scalarIso_apply,
        smul_smul]
      rw [div_eq_inv_mul]
    · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hmw, scalarIso_apply,
        smul_smul, inv_mul_cancel₀ hβ0, one_smul]

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2)
include hV

/-- A reflection obtained from an element `m` of `H` with `m ^ p ∈ S` for a prime `p`. -/
theorem exists_reflection_of_pow {H : Subgroup (V ≃ₗᵢ[ℂ] V)} (hSH : scalars ≤ H)
    {m : V ≃ₗᵢ[ℂ] V} (hmH : m ∈ H) (hm : m ∉ scalars) {p : ℕ} (hp : p.Prime)
    (hmp : m ^ p ∈ scalars) :
    ∃ s ∈ H, IsReflection (linMap s) ∧ orderOf s = p ∧
      (∀ ℓ : Submodule ℂ V, ℓ.map (linMap s) = ℓ.map (linMap m)) ∧
      (LinearMap.range (1 - linMap s)).map (linMap m) = LinearMap.range (1 - linMap s) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨c, hc, v, hv, ζ, hζ1, hs⟩ := exists_scalar_mul_mem_reflSet hV hm
  have hsp : (c * m) ^ p ∈ scalars := by
    rw [(commute_of_mem_scalars hc m).mul_pow]; exact scalars.mul_mem (scalars.pow_mem hc _) hmp
  have hζp : ζ ^ p = 1 := by
    have h1 := pow_mem_reflSet hv hs p
    obtain ⟨d, hd⟩ := hsp
    obtain ⟨w, hw, hvw⟩ := exists_orth_unit hV hv
    have hw' : ((c * m) ^ p) w = w := by rw [h1 w, hvw]; simp
    have hv' : ((c * m) ^ p) v = ζ ^ p • v := reflSet_apply_self hv h1
    rw [hd] at hw' hv'
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hd1 : d = 1 := by
      have : (d - 1) • w = 0 := by rw [sub_smul, one_smul, hw', sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw0)
    rw [hd1, one_smul] at hv'
    have : (ζ ^ p - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv', sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv0))
  have hrefl := isReflection_of_mem_reflSet hv hζ1 hp.pos hζp hs
  refine ⟨c * m, H.mul_mem (hSH hc) hmH, hrefl, ?_, fun ℓ => ?_, ?_⟩
  · haveI := Fact.mk hp
    rw [orderOf_eq_of_mem_reflSet hv hs]
    exact orderOf_eq_prime hζp hζ1
  · rw [map_linMap_mul, map_eq_of_mem_scalars hc]
  · have h : (LinearMap.range (1 - linMap (c * m))).map (linMap (c * m)) =
        LinearMap.range (1 - linMap (c * m)) := mem_stab_of_range_le le_rfl
    rw [map_linMap_mul, map_eq_of_mem_scalars hc] at h
    exact h

end FullImage

section StGroups

variable {e₁ e₂ : V}

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem span_pair_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {e₁ e₂ : V}
    {p q κ : ℂ} (hp : p ≠ 0) (hq : q = p * κ) :
    ℂ ∙ (p • e₁ + q • e₂) = ℂ ∙ ((1 : ℂ) • e₁ + κ • e₂) := by
  rw [show p • e₁ + q • e₂ = p • ((1 : ℂ) • e₁ + κ • e₂) by rw [hq]; module]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 p hp) _

theorem cT_pos (t : ℕ) : 0 < cT t := by
  unfold cT; split_ifs <;> positivity

theorem cT_lt_one (t : ℕ) : cT t < 1 := by
  unfold cT
  have h5 : √5 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  split_ifs <;> linarith

theorem coe_sqrt_cT_ne_zero (t : ℕ) : ((√(cT t) : ℝ) : ℂ) ≠ 0 := by
  have := Real.sqrt_pos.mpr (cT_pos t)
  exact_mod_cast this.ne'

/-- The root line of the second generator is a vertex line. -/
theorem span_normRoot_three : ℂ ∙ normRoot e₁ e₂ (cT 3) = ℂ ∙ vT e₁ e₂ 1 := by
  simp only [normRoot, vT]
  refine span_pair_smul (coe_sqrt_cT_ne_zero 3) ?_
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (cT_nonneg 3)]
  congr 2; simp [cT]; norm_num

theorem span_normRoot_four : ℂ ∙ normRoot e₁ e₂ (cT 4) = ℂ ∙ vO e₁ e₂ 2 := by
  simp only [normRoot, vO]
  refine span_pair_smul (coe_sqrt_cT_ne_zero 4) ?_
  rw [mul_one]; congr 3; simp [cT]; norm_num

theorem span_normRoot_five : ℂ ∙ normRoot e₁ e₂ (cT 5) = ℂ ∙ vI e₁ e₂ 2 := by
  simp only [normRoot, vI]
  refine span_pair_smul (coe_sqrt_cT_ne_zero 5) ?_
  have hs := coe_sqrt_cT_five
  have hc := coe_cT_five
  have hcc : ((√(cT 5) : ℝ) : ℂ) * ((√(cT 5) : ℝ) : ℂ) = ((cT 5 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (cT_nonneg 5)]
  push_cast at hs
  apply mul_left_cancel₀ (coe_sqrt_cT_ne_zero 5)
  rw [hs, ← mul_assoc, hcc, hc]
  linear_combination (-1 / 5 : ℂ) * zetaT_five_rel +
    (-(2 / 5) - zetaT 5 ^ 3 / 5) * (zetaT_isPrimitiveRoot (t := 5) (by norm_num)).pow_eq_one

theorem stLabel_direct {k : ℕ} (hk : (4 ≤ k ∧ k ≤ 11) ∨ (16 ≤ k ∧ k ≤ 19)) {p q : Prop}
    (hp : p) : stLabel k (stType k) p q := by
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> interval_cases k <;> simp [stLabel, stType, hp]

theorem stLabel_octa {k : ℕ} (hk1 : 12 ≤ k) (hk2 : k ≤ 15) {p q : Prop} (hp : ¬ p) :
    stLabel k 2 p q := by
  interval_cases k <;> simp [stLabel, hp]

theorem stLabel_ico_three {k : ℕ} (hk1 : 20 ≤ k) (hk2 : k ≤ 21) {p q : Prop} :
    stLabel k 3 p q := by
  interval_cases k <;> simp [stLabel]

theorem stLabel_ico_two {p q : Prop} : stLabel 22 2 p q := by simp [stLabel]

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
  (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- **The groups `G₄, …, G₂₂` have the full image `H / S`.** -/
theorem stGroup_sup_scalars {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    stGroup k e₁ e₂ ⊔ scalars = modelGroup e₁ e₂ (stType k) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  set t := stType k with htdef
  have ht : t = 3 ∨ t = 4 ∨ t = 5 := stType_cases k
  set H := modelGroup e₁ e₂ t
  set G := stGroup k e₁ e₂
  have hGdef : G = labelGroup H e₁ e₂ (stLabel k) := rfl
  have hSH : scalars ≤ H := le_sup_right
  have hGH : G ≤ H := (Subgroup.closure_le _).mpr fun r hr => hr.1
  have hnorm : ∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G := fun h hh g hg => conj_mem_labelGroup hh hg
  have hSG : scalars ≤ G ⊔ scalars := le_sup_right
  have hζ : IsPrimitiveRoot (zetaT t) t := zetaT_isPrimitiveRoot (by omega)
  have hζ1 : zetaT t ≠ 1 := hζ.ne_one (by omega)
  have ha : ‖normRoot e₁ e₂ (cT t)‖ = 1 := norm_normRoot he₁ he₂ h₁₂ (cT_nonneg t) (cT_le_one t)
  set r₁ := reflIso e₁ (zetaT t) he₁ (norm_zetaT t)
  set r₂ := reflIso (normRoot e₁ e₂ (cT t)) (zetaT t) ha (norm_zetaT t)
  have hr₁ : r₁ ∈ reflSet e₁ (zetaT t) := reflIso_mem _ _ _ _
  have hr₂ : r₂ ∈ reflSet (normRoot e₁ e₂ (cT t)) (zetaT t) := reflIso_mem _ _ _ _
  have hr₁H : r₁ ∈ H := Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl hr₁))
  have hr₂H : r₂ ∈ H := Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inr hr₂))
  have hr₁r : IsReflection (linMap r₁) :=
    isReflection_of_mem_reflSet he₁ hζ1 (by omega : 0 < t) hζ.pow_eq_one hr₁
  have hr₂r : IsReflection (linMap r₂) :=
    isReflection_of_mem_reflSet ha hζ1 (by omega : 0 < t) hζ.pow_eq_one hr₂
  have hr₁o : orderOf r₁ = t := by rw [orderOf_eq_of_mem_reflSet he₁ hr₁, ← hζ.eq_orderOf]
  have hr₂o : orderOf r₂ = t := by rw [orderOf_eq_of_mem_reflSet ha hr₂, ← hζ.eq_orderOf]
  have hl₁ : LinearMap.range (1 - linMap r₁) = ℂ ∙ e₁ := range_one_sub_eq_span he₁ hζ1 hr₁
  have hl₂ : LinearMap.range (1 - linMap r₂) = ℂ ∙ normRoot e₁ e₂ (cT t) :=
    range_one_sub_eq_span ha hζ1 hr₂
  have he₁v : ℂ ∙ e₁ = ℂ ∙ vtx t e₁ e₂ 0 := by rw [vtx_zero ht]; simp
  -- `ℂ a` lies in the orbit of `ℂ e₁`.
  have horb₂ : InOrbit H (ℂ ∙ e₁) (ℂ ∙ normRoot e₁ e₂ (cT t)) := by
    refine ⟨r₁ * r₂, H.mul_mem hr₁H hr₂H, ?_⟩
    rw [he₁v]
    rcases ht with h3 | h4 | h5
    · rw [h3] at hr₁ hr₂ ⊢; rw [vtx_three, T_orbit hV he₁ he₂ h₁₂ hr₁ hr₂, span_normRoot_three]
    · rw [h4] at hr₁ hr₂ ⊢; rw [vtx_four, O_move hV he₁ he₂ h₁₂ hr₁ hr₂, span_normRoot_four]
    · rw [h5] at hr₁ hr₂ ⊢; rw [vtx_five, I_move_cube hV he₁ he₂ h₁₂ hr₁ hr₂, span_normRoot_five]
  -- It suffices to show `r₁, r₂ ∈ G S`.
  suffices h12 : r₁ ∈ G ⊔ scalars ∧ r₂ ∈ G ⊔ scalars by
    refine le_antisymm (sup_le hGH hSH) (sup_le ((Subgroup.closure_le _).mpr ?_) hSG)
    rintro x (hx | hx)
    · rw [eq_of_mem_reflSet hx hr₁]; exact h12.1
    · rw [eq_of_mem_reflSet hx hr₂]; exact h12.2
  have horb₁ : InOrbit H (ℂ ∙ e₁) (ℂ ∙ e₁) := ⟨1, H.one_mem, (map_linMap_one _).symm⟩
  rcases (by omega : ((4 ≤ k ∧ k ≤ 11) ∨ (16 ≤ k ∧ k ≤ 19)) ∨ (12 ≤ k ∧ k ≤ 15) ∨
      (20 ≤ k ∧ k ≤ 22)) with hk | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · -- `r₁` and `r₂` lie in `G`.
    refine ⟨Subgroup.mem_sup_left (Subgroup.subset_closure ⟨hr₁H, hr₁r, ?_⟩),
      Subgroup.mem_sup_left (Subgroup.subset_closure ⟨hr₂H, hr₂r, ?_⟩)⟩
    · rw [hr₁o, hl₁]; exact stLabel_direct hk horb₁
    · rw [hr₂o, hl₂]; exact stLabel_direct hk horb₂
  · -- Octahedral type without reflections of order `4`.
    have h4 : t = 4 := by simp only [htdef, stType]; split_ifs <;> omega
    rw [h4] at hr₁ hr₂
    have hmH : r₁ * r₁ * r₂ ∈ H := H.mul_mem (H.mul_mem hr₁H hr₁H) hr₂H
    have hm : r₁ * r₁ * r₂ ∉ scalars := fun hs =>
      O_fix_free hV he₁ he₂ h₁₂ hr₁ hr₂ 0 (by norm_num) (map_eq_of_mem_scalars hs _)
    obtain ⟨s, hsH, hsr, hso, hsmap, hsfix⟩ :=
      exists_reflection_of_pow hV hSH hmH hm Nat.prime_two (O_sq hV he₁ he₂ h₁₂ hr₁ hr₂)
    have hsG : s ∈ G := by
      refine Subgroup.subset_closure ⟨hsH, hsr, ?_⟩
      rw [hso]
      refine stLabel_octa hk1 hk2 ?_
      rintro ⟨h, hh, he⟩
      have hmem : LinearMap.range (1 - linMap s) ∈ vtxLines 4 e₁ e₂ := by
        rw [he, he₁v, h4]
        refine modelGroup_mapsTo he₁ he₂ h₁₂ (Or.inr (Or.inl rfl)) h (h4 ▸ hh) _ ⟨0, ?_, rfl⟩
        simp [nVtx]
      obtain ⟨i, hi, hie⟩ := hmem
      rw [vtx_four] at hie
      rw [nVtx_four] at hi
      exact O_fix_free hV he₁ he₂ h₁₂ hr₁ hr₂ i hi (by rw [← hie]; exact hsfix)
    have hwG : s * (r₁ * s * r₁⁻¹) * (r₂ * s * r₂⁻¹) ∈ G :=
      G.mul_mem (G.mul_mem hsG (hnorm _ hr₁H _ hsG)) (hnorm _ hr₂H _ hsG)
    have h1 : r₁ ∈ G ⊔ scalars := mem_of_inv_mul_mem_scalars hSG
      (O_relation hV he₁ he₂ h₁₂ hr₁ hr₂ hsmap) (Subgroup.mem_sup_left hwG)
    exact ⟨h1, mem_of_inv_mul_mem_scalars hSG (O_conj hV he₁ he₂ h₁₂ hr₁ hr₂)
      (conj_mem_sup_scalars hnorm (H.mul_mem hr₁H hr₂H) h1)⟩
  · -- Icosahedral type without reflections of order `5`.
    have h5 : t = 5 := by simp only [htdef, stType]; split_ifs <;> omega
    rw [h5] at hr₁ hr₂
    have hz5 := zetaT_isPrimitiveRoot (t := 5) (by norm_num)
    have hne6 : (ℂ ∙ vI e₁ e₂ 6) ≠ ℂ ∙ vI e₁ e₂ 0 := by
      simp only [vI]
      refine span_pair_ne he₁ he₂ h₁₂ ?_
      intro h
      have h3 : zetaT 5 ^ 3 = -1 := by linear_combination -h
      have : zetaT 5 = 1 := by
        linear_combination (-zetaT 5) * hz5.pow_eq_one + (zetaT 5 ^ 3 - 1) * h3
      exact hz5.ne_one (by norm_num) this
    have hne2 : (ℂ ∙ vI e₁ e₂ 2) ≠ ℂ ∙ vI e₁ e₂ 0 := by
      have := (vtx_lines_ne he₁ he₂ h₁₂ (t := 5) (Or.inr (Or.inr rfl)) (e₁ := e₁) (e₂ := e₂)).2.1
      rw [vtx_five] at this; exact this.symm
    -- A reflection of order `3` or `2` with the generators of `G`.
    obtain ⟨m, hmw, hmH, hm, p, hp, hmp, hlab⟩ : ∃ m, (m = r₁ * r₁ * r₂ ∨ m = r₁ * r₂) ∧ m ∈ H ∧
        m ∉ scalars ∧ ∃ p, p.Prime ∧ m ^ p ∈ scalars ∧ ∀ q r : Prop, stLabel k p q r := by
      rcases (by omega : k ≤ 21 ∨ k = 22) with hk | rfl
      · refine ⟨r₁ * r₂, Or.inr rfl, H.mul_mem hr₁H hr₂H, fun hs => hne2 ?_, 3,
          Nat.prime_three, I_cube hV he₁ he₂ h₁₂ hr₁ hr₂, fun q r => stLabel_ico_three hk1 hk⟩
        rw [← I_move_cube hV he₁ he₂ h₁₂ hr₁ hr₂, map_eq_of_mem_scalars hs]
      · refine ⟨r₁ * r₁ * r₂, Or.inl rfl, H.mul_mem (H.mul_mem hr₁H hr₁H) hr₂H,
          fun hs => hne6 ?_, 2, Nat.prime_two, I_sq hV he₁ he₂ h₁₂ hr₁ hr₂,
          fun q r => stLabel_ico_two⟩
        rw [← I_move_sq hV he₁ he₂ h₁₂ hr₁ hr₂, map_eq_of_mem_scalars hs]
    obtain ⟨s, hsH, hsr, hso, hsmap, -⟩ := exists_reflection_of_pow hV hSH hmH hm hp hmp
    have hsG : s ∈ G := Subgroup.subset_closure ⟨hsH, hsr, by rw [hso]; exact hlab _ _⟩
    have hwG : (r₂⁻¹ * s * r₂) * (r₁ * r₁ * r₂⁻¹ * s * r₂ * r₁⁻¹ * r₁⁻¹) ∈ G := by
      refine G.mul_mem ?_ ?_
      · have := hnorm _ (H.inv_mem hr₂H) _ hsG; rwa [inv_inv] at this
      · have := hnorm (r₁ * r₁ * r₂⁻¹) (H.mul_mem (H.mul_mem hr₁H hr₁H) (H.inv_mem hr₂H)) _ hsG
        rwa [show r₁ * r₁ * r₂⁻¹ * s * (r₁ * r₁ * r₂⁻¹)⁻¹ =
          r₁ * r₁ * r₂⁻¹ * s * r₂ * r₁⁻¹ * r₁⁻¹ by group] at this
    have h1 : r₁ ∈ G ⊔ scalars := mem_of_inv_mul_mem_scalars hSG
      (I_relation hV he₁ he₂ h₁₂ hr₁ hr₂ hmw hsmap) (Subgroup.mem_sup_left hwG)
    exact ⟨h1, mem_of_inv_mul_mem_scalars hSG (I_conj hV he₁ he₂ h₁₂ hr₁ hr₂)
      (conj_mem_sup_scalars hnorm (H.mul_mem hr₁H hr₂H) h1)⟩

end StGroups

section Primitive

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2)
include hV

/-- In rank `2`, a primitive group of unitary transformations acts irreducibly. -/
theorem isIrreducible_of_isPrimitive {G : Set (V ≃ₗᵢ[ℂ] V)}
    (hG : Module.End.IsPrimitive (linMaps G)) : Module.End.IsIrreducible (linMaps G) := by
  intro E hE
  by_contra hne
  push_neg at hne
  refine hG (isImprimitive_of_pair E hne.1 hne.2 fun g hg => Or.inl ?_)
  exact Submodule.eq_of_le_of_finrank_eq (hE _ ⟨g, hg, rfl⟩)
    (LinearEquiv.finrank_map_eq g.toLinearEquiv E)

omit hV in
theorem inner_eq_zero_of_mem_span {x y z : V} (hx : x ∈ ℂ ∙ y) (hz : inner ℂ z y = 0) :
    inner ℂ z x = 0 := by
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [inner_smul_right, hz, mul_zero]

/-- **A group with the full image of a model group is primitive.** -/
theorem isPrimitive_of_sup_eq_modelGroup {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℂ e₁ e₂ = 0) {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : G ⊔ scalars = modelGroup e₁ e₂ t) :
    Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  intro himp
  obtain ⟨x, y, hxy, hx, hy, hpair⟩ := exists_pair_of_isImprimitive hV himp
  -- Every element of `G S` preserves the pair `{x, y}`.
  have hpair' : ∀ h ∈ modelGroup e₁ e₂ t, (x.map (linMap h) = x ∧ y.map (linMap h) = y) ∨
      (x.map (linMap h) = y ∧ y.map (linMap h) = x) := by
    intro h hh
    rw [← hG] at hh
    obtain ⟨s, hs, g, hg, rfl⟩ := mem_sup_scalars_iff.mp hh
    simp only [map_linMap_mul, map_eq_of_mem_scalars hs]
    exact hpair g hg
  have hζ : IsPrimitiveRoot (zetaT t) t := zetaT_isPrimitiveRoot (by omega)
  have hζ2 : zetaT t ^ 2 ≠ 1 ^ 2 := by
    rw [one_pow]; intro h
    have := hζ.dvd_of_pow_eq_one 2 h
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have ha : ‖normRoot e₁ e₂ (cT t)‖ = 1 := norm_normRoot he₁ he₂ h₁₂ (cT_nonneg t) (cT_le_one t)
  set a := normRoot e₁ e₂ (cT t)
  obtain ⟨a', ha', haa'⟩ := exists_orth_unit hV ha
  set r₁ := reflIso e₁ (zetaT t) he₁ (norm_zetaT t)
  set r₂ := reflIso a (zetaT t) ha (norm_zetaT t)
  have hr₁ : r₁ ∈ reflSet e₁ (zetaT t) := reflIso_mem _ _ _ _
  have hr₂ : r₂ ∈ reflSet a (zetaT t) := reflIso_mem _ _ _ _
  have hr₁H : r₁ ∈ modelGroup e₁ e₂ t := Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl hr₁))
  have hr₂H : r₂ ∈ modelGroup e₁ e₂ t := Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inr hr₂))
  have h1 := mem_pair_of_swap hV he₁ he₂ h₁₂ (reflSet_apply_self he₁ hr₁)
    (show r₁ e₂ = (1 : ℂ) • e₂ by rw [hr₁, h₁₂]; simp) hζ2 hx hy (hpair' r₁ hr₁H)
  have h2 := mem_pair_of_swap hV ha ha' haa' (reflSet_apply_self ha hr₂)
    (show r₂ a' = (1 : ℂ) • a' by rw [hr₂, haa']; simp) hζ2 hx hy (hpair' r₂ hr₂H)
  -- The coordinates of `a` are nonzero.
  have hae₁ : inner ℂ e₁ a ≠ 0 := by
    rw [show a = ((√(cT t) : ℝ) : ℂ) • e₁ + ((√(1 - cT t) : ℝ) : ℂ) • e₂ from rfl,
      inner_e₁_pair he₁ h₁₂]
    exact coe_sqrt_cT_ne_zero t
  have hae₂ : inner ℂ e₂ a ≠ 0 := by
    rw [show a = ((√(cT t) : ℝ) : ℂ) • e₁ + ((√(1 - cT t) : ℝ) : ℂ) • e₂ from rfl,
      inner_e₂_pair he₂ h₁₂]
    have := Real.sqrt_pos.mpr (sub_pos.mpr (cT_lt_one t))
    exact_mod_cast this.ne'
  have ha'a : inner ℂ a' a = 0 := by rw [← inner_conj_symm, haa', map_zero]
  have n11 : (ℂ ∙ e₁) ≠ ℂ ∙ a := fun heq => hae₂
    (inner_eq_zero_of_mem_span (heq ▸ Submodule.mem_span_singleton_self _)
      (inner_eq_zero_symm.mp h₁₂))
  have n12 : (ℂ ∙ e₁) ≠ ℂ ∙ a' := fun heq => hae₁ (by
    have := inner_eq_zero_of_mem_span (heq ▸ Submodule.mem_span_singleton_self e₁) haa'
    rw [← inner_conj_symm, this, map_zero])
  have n21 : (ℂ ∙ e₂) ≠ ℂ ∙ a := fun heq => hae₁
    (inner_eq_zero_of_mem_span (heq ▸ Submodule.mem_span_singleton_self _) h₁₂)
  have n22 : (ℂ ∙ e₂) ≠ ℂ ∙ a' := fun heq => hae₂ (by
    have := inner_eq_zero_of_mem_span (heq ▸ Submodule.mem_span_singleton_self e₂) haa'
    rw [← inner_conj_symm, this, map_zero])
  rcases h1.1 with hx1 | hx1 <;> rcases h2.1 with hx2 | hx2
  · exact n11 (hx1.symm.trans hx2)
  · exact n12 (hx1.symm.trans hx2)
  · exact n21 (hx1.symm.trans hx2)
  · exact n22 (hx1.symm.trans hx2)

/-- **The groups `G₄, …, G₂₂` are finite primitive unitary reflection groups.** -/
theorem stGroup_spec {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    IsUnitaryReflectionGroup (stGroup k e₁ e₂) ∧
      Module.End.IsPrimitive (linMaps (stGroup k e₁ e₂ : Set (V ≃ₗᵢ[ℂ] V))) ∧
      Module.End.IsIrreducible (linMaps (stGroup k e₁ e₂ : Set (V ≃ₗᵢ[ℂ] V))) := by
  have hprim := isPrimitive_of_sup_eq_modelGroup hV he₁ he₂ h₁₂ (stType_cases k)
    (stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22)
  exact ⟨isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k, hprim,
    isIrreducible_of_isPrimitive hV hprim⟩

end Primitive

section Types

/-- The order `|G / Z|` of a primitive group of type `t`. -/
def typeCard (t : ℕ) : ℕ := if t = 3 then 12 else if t = 4 then 24 else 60

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- The first generator `r₁` of the model group lies in `G S`. -/
theorem reflIso_mem_sup {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    reflIso e₁ (zetaT (stType k)) he₁ (norm_zetaT _) ∈ stGroup k e₁ e₂ ⊔ scalars := by
  rw [stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22]
  exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl (reflIso_mem _ _ _ _)))

theorem span_e₁_mem_poles {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    ℂ ∙ e₁ ∈ poles (stGroup k e₁ e₂) := by
  have ht := stType_cases k
  have hζ : IsPrimitiveRoot (zetaT (stType k)) (stType k) := zetaT_isPrimitiveRoot (by omega)
  have hr := reflIso_mem _ _ he₁ (norm_zetaT (stType k))
  have := rootLine_mem_poles hV (reflIso_mem_sup hV he₁ he₂ h₁₂ hk4 hk22)
    (isReflection_of_mem_reflSet he₁ (hζ.ne_one (by omega)) (by omega) hζ.pow_eq_one hr)
  rwa [range_one_sub_eq_span he₁ (hζ.ne_one (by omega)) hr] at this

omit hV he₁ he₂ h₁₂ in
theorem nVtx_pos (t : ℕ) : 0 < nVtx t := by unfold nVtx; split_ifs <;> norm_num

/-- **The type of `G_k`.** `|G_k / Z| = 12, 24, 60` according to the type of `G_k`, and the
stabilizer of the pole `ℂ e₁` has order `t |Z|`. -/
theorem stGroup_card {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    Nat.card (stGroup k e₁ e₂) =
        typeCard (stType k) * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) ∧
      Nat.card (MulAction.stabilizer (stGroup k e₁ e₂)
        (⟨ℂ ∙ e₁, span_e₁_mem_poles hV he₁ he₂ h₁₂ hk4 hk22⟩ : poles (stGroup k e₁ e₂))) =
        stType k * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have ht := stType_cases k
  obtain ⟨hfin, -⟩ := isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k
  have hprim := (stGroup_spec hV he₁ he₂ h₁₂ hk4 hk22).2.1
  obtain ⟨tG, htG, hcard, htypes, -⟩ := poleType hV hprim
  set ℓ : poles (stGroup k e₁ e₂) := ⟨ℂ ∙ e₁, span_e₁_mem_poles hV he₁ he₂ h₁₂ hk4 hk22⟩
  obtain ⟨d, hd, hdcard⟩ := htypes ℓ
  -- `t ∣ d`, since `r₁ ∈ (stGroup k e₁ e₂) S` fixes `ℂ e₁` and has order `t` modulo scalars.
  have hζ : IsPrimitiveRoot (zetaT (stType k)) (stType k) := zetaT_isPrimitiveRoot (by omega)
  set r₁ := reflIso e₁ (zetaT (stType k)) he₁ (norm_zetaT (stType k))
  have hr₁ : r₁ ∈ reflSet e₁ (zetaT (stType k)) := reflIso_mem _ _ _ _
  have htd : stType k ∣ d := by
    obtain ⟨s, hs, g, hg, hsg₀⟩ := mem_sup_scalars_iff.mp (reflIso_mem_sup hV he₁ he₂ h₁₂ hk4 hk22)
    have hsg : r₁ = s * g := hsg₀
    have hgℓ : (⟨g, hg⟩ : (stGroup k e₁ e₂)) ∈ MulAction.stabilizer (stGroup k e₁ e₂) ℓ := by
      apply Subtype.ext
      change (ℂ ∙ e₁).map (linMap g) = ℂ ∙ e₁
      have h1 : (ℂ ∙ e₁).map (linMap r₁) = ℂ ∙ e₁ :=
        map_span_eigen (by rintro rfl; simp at he₁) (reflSet_apply_self he₁ hr₁)
      rw [hsg, map_linMap_mul, map_eq_of_mem_scalars hs] at h1
      exact h1
    have hgd := pow_mem_scalars_of_mem_stabilizer hV ℓ hdcard hgℓ
    have hrd : r₁ ^ d ∈ scalars := by
      rw [hsg, (commute_of_mem_scalars hs g).mul_pow]
      exact scalars.mul_mem (scalars.pow_mem hs _) hgd
    have hrd1 := pow_eq_one_of_pow_mem_scalars hV
      (isReflection_of_mem_reflSet he₁ (hζ.ne_one (by omega)) (by omega) hζ.pow_eq_one hr₁) hrd
    have := pow_mem_reflSet he₁ hr₁ d
    rw [hrd1] at this
    have hζd : zetaT (stType k) ^ d = 1 := by
      have h := this e₁
      simp only [LinearIsometryEquiv.coe_one, id, inner_self_eq_norm_sq_to_K, he₁] at h
      have he0 : e₁ ≠ 0 := by rintro rfl; simp at he₁
      have : ((zetaT (stType k) ^ d - 1) * 1) • e₁ = 0 := by
        have h' : e₁ + ((zetaT (stType k) ^ d - 1) * ((1 : ℝ) : ℂ) ^ 2) • e₁ = e₁ := h.symm
        simpa using h'
      simpa [sub_eq_zero, he0] using this
    exact hζ.dvd_of_pow_eq_one d hζd
  -- The orbit of `ℂ e₁` consists of vertex lines.
  have horb : (MulAction.orbit (stGroup k e₁ e₂) ℓ).ncard ≤ nVtx (stType k) := by
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    have hsub : (Subtype.val '' MulAction.orbit (stGroup k e₁ e₂) ℓ : Set (Submodule ℂ V)) ⊆ vtxLines (stType k) e₁ e₂ := by
      rintro _ ⟨m, ⟨g, rfl⟩, rfl⟩
      have hgH : g.1 ∈ modelGroup e₁ e₂ (stType k) := by
        rw [← stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22]; exact Subgroup.mem_sup_left g.2
      refine modelGroup_mapsTo he₁ he₂ h₁₂ ht g.1 hgH _ ⟨0, ?_, ?_⟩
      · exact nVtx_pos _
      · change ℂ ∙ e₁ = _; rw [vtx_zero ht]; simp
    have h1 : (Subtype.val '' MulAction.orbit (stGroup k e₁ e₂) ℓ).ncard = (MulAction.orbit (stGroup k e₁ e₂) ℓ).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    have h2 : (vtxLines (stType k) e₁ e₂).ncard ≤ nVtx (stType k) := by
      have : vtxLines (stType k) e₁ e₂ =
          (fun i => ℂ ∙ vtx (stType k) e₁ e₂ i) '' Set.Iio (nVtx (stType k)) := by
        ext m; simp only [vtxLines, vtxSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
      rw [this]
      exact (Set.ncard_image_le (Set.finite_Iio _)).trans
        (by rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range])
    rw [← h1]
    exact (Set.ncard_le_ncard hsub (vtxSet_finite _ _)).trans h2
  have hmul := ncard_orbit_mul hdcard hcard
  -- Determine `t_G` and `d`.
  have hN3 : (if (3 : ℕ) = 3 then 12 else if (3 : ℕ) = 4 then 24 else 60) = 12 := by norm_num
  have hN4 : (if (4 : ℕ) = 3 then 12 else if (4 : ℕ) = 4 then 24 else 60) = 24 := by norm_num
  have hN5 : (if (5 : ℕ) = 3 then 12 else if (5 : ℕ) = 4 then 24 else 60) = 60 := by norm_num
  have key : tG = stType k ∧ d = stType k := by
    rcases ht with h3 | h4 | h5
    · rw [h3] at htd horb ⊢
      rw [nVtx_three] at horb
      have hd3 : d = 3 := by
        rcases hd with hd | hd | hd
        · rw [hd] at htd; norm_num at htd
        · exact hd
        · rcases htG with h | h | h
          · rw [hd, h]
          · rw [hd, h] at htd; norm_num at htd
          · rw [hd, h] at htd; norm_num at htd
      rw [hd3] at hmul
      refine ⟨?_, hd3⟩
      rcases htG with h | h | h
      · exact h
      · rw [h, hN4] at hmul; omega
      · rw [h, hN5] at hmul; omega
    · rw [h4] at htd ⊢
      rcases hd with hd | hd | hd
      · rw [hd] at htd; norm_num at htd
      · rw [hd] at htd; norm_num at htd
      · rcases htG with h | h | h
        · rw [hd, h] at htd; norm_num at htd
        · exact ⟨h, hd.trans h⟩
        · rw [hd, h] at htd; norm_num at htd
    · rw [h5] at htd ⊢
      rcases hd with hd | hd | hd
      · rw [hd] at htd; norm_num at htd
      · rw [hd] at htd; norm_num at htd
      · rcases htG with h | h | h
        · rw [hd, h] at htd; norm_num at htd
        · rw [hd, h] at htd; norm_num at htd
        · exact ⟨h, hd.trans h⟩
  obtain ⟨h1, h2⟩ := key
  refine ⟨?_, ?_⟩
  · rw [hcard, h1]; rfl
  · rw [hdcard, h2]

end Types

section Saturation

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- An involution moving exactly six points is odd. -/
theorem sign_eq_neg_one_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (h2 : σ ^ 2 = 1) (hs : σ.support.card = 6) : Equiv.Perm.sign σ = -1 := by
  have hall : ∀ n ∈ σ.cycleType, n = 2 := fun n hn => by
    have h1 := Equiv.Perm.dvd_of_mem_cycleType hn
    have h2' := Equiv.Perm.two_le_of_mem_cycleType hn
    have h3 : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have := Nat.le_of_dvd two_pos (h1.trans h3)
    omega
  set c := Multiset.card σ.cycleType
  have hrep : σ.cycleType = Multiset.replicate c 2 := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hsum := Equiv.Perm.sum_cycleType σ
  rw [hrep, Multiset.sum_replicate, hs, smul_eq_mul] at hsum
  rw [Equiv.Perm.sign_of_cycleType, hrep, Multiset.sum_replicate, Multiset.card_replicate,
    smul_eq_mul]
  have hc : c = 3 := by omega
  rw [hc, show 3 * 2 + 3 = 2 * 4 + 1 by norm_num, pow_succ, pow_mul, Int.units_sq, one_pow,
    one_mul]

/-- The determinant as a character with values in `ℂˣ`. -/
noncomputable def detUnit : (V ≃ₗᵢ[ℂ] V) →* ℂˣ :=
  LinearEquiv.det.comp
    { toFun := fun g => g.toLinearEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

theorem coe_detUnit (g : V ≃ₗᵢ[ℂ] V) : (detUnit g : ℂ) = LinearMap.det (linMap g) := by
  simp only [detUnit, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
    LinearEquiv.coe_det]
  rfl

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2)
include hV

/-- The determinant of a reflection is its eigenvalue `ζ`, a primitive root of unity of order
`orderOf r`. -/
theorem exists_det_of_isReflection {r : V ≃ₗᵢ[ℂ] V} (hr : IsReflection (linMap r)) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ (orderOf r) ∧ LinearMap.det (linMap r) = ζ := by
  obtain ⟨a, ha, ζ, -, hra, hfix⟩ := exists_root r hr
  have hmem : r ∈ reflSet a ζ := fun x => by
    have := pow_apply_of_root r ha hra hfix 1 x; simpa using this
  exact ⟨ζ, isPrimitiveRoot_of_root r ha hra hfix, det_of_mem_reflSet hV ha hmem⟩

/-- **Orders of reflections.** If the generating reflections have orders dividing `b`, then so
have all reflections of the group they generate: the determinant of a reflection of order `n` is a
primitive `n`-th root of unity. -/
theorem orderOf_dvd_of_mem_closure {S : Set (V ≃ₗᵢ[ℂ] V)} {b : ℕ}
    (hS : ∀ r ∈ S, IsReflection (linMap r) ∧ orderOf r ∣ b) {r : V ≃ₗᵢ[ℂ] V}
    (hr : r ∈ Subgroup.closure S) (hrr : IsReflection (linMap r)) : orderOf r ∣ b := by
  have hdet : LinearMap.det (linMap r) ^ b = 1 := by
    refine det_pow_eq_one_of_mem_closure (fun x hx => ?_) hr
    obtain ⟨ζ, hζ, hd⟩ := exists_det_of_isReflection hV (hS x hx).1
    rw [hd]
    obtain ⟨c, hc⟩ := (hS x hx).2
    rw [hc, pow_mul, hζ.pow_eq_one, one_pow]
  obtain ⟨ζ, hζ, hd⟩ := exists_det_of_isReflection hV hrr
  rw [hd] at hdet
  exact hζ.dvd_of_pow_eq_one b hdet

end Saturation

section Characters

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
include hV

/-- A homomorphism on a group generated by `S` which is trivial on `S` is trivial. -/
theorem eq_one_of_closure {S : Set (V ≃ₗᵢ[ℂ] V)} {M : Type*} [Group M]
    (χ : Subgroup.closure S →* M) (hχ : ∀ s (hs : s ∈ S), χ ⟨s, Subgroup.subset_closure hs⟩ = 1)
    (x : Subgroup.closure S) : χ x = 1 := by
  obtain ⟨x, hx⟩ := x
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact hχ s hs
  | one => exact map_one χ
  | mul a b ha hb iha ihb =>
    rw [show (⟨a * b, Subgroup.mul_mem _ ha hb⟩ : Subgroup.closure S) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl,
      map_mul, iha, ihb, mul_one]
  | inv a ha iha =>
    rw [show (⟨a⁻¹, Subgroup.inv_mem _ ha⟩ : Subgroup.closure S) = (⟨a, ha⟩)⁻¹ from rfl, map_inv,
      iha, inv_one]

/-- **The sign character on an orbit of six poles.** Let `O` be an orbit of six poles with
stabilizers of order `4 |Z|` which is closed under `ℓ ↦ ℓᗮ`. The sign of the permutation of `O`
is `-1` on reflections of order `4` and on reflections of order `2` with root line outside `O`,
and `1` on reflections of order `2` with root line in `O` and on reflections of order `3`. -/
theorem exists_sign_char [Finite G] {ℓ₀ : poles G} (hcard : (MulAction.orbit G ℓ₀).ncard = 6)
    (hperp : orthPole hV ℓ₀ ∈ MulAction.orbit G ℓ₀) :
    ∃ χ : G →* ℤˣ, ∀ (r : V ≃ₗᵢ[ℂ] V) (hrG : r ∈ G) (hr : IsReflection (linMap r)),
      (rootPole hV (le_sup_left (b := scalars) hrG) hr ∈ MulAction.orbit G ℓ₀ →
        orderOf r = 4 → χ ⟨r, hrG⟩ = -1) ∧
      (rootPole hV (le_sup_left (b := scalars) hrG) hr ∈ MulAction.orbit G ℓ₀ →
        orderOf r = 2 → χ ⟨r, hrG⟩ = 1) ∧
      (rootPole hV (le_sup_left (b := scalars) hrG) hr ∉ MulAction.orbit G ℓ₀ →
        orderOf r = 2 → χ ⟨r, hrG⟩ = -1) ∧
      (orderOf r = 3 → χ ⟨r, hrG⟩ = 1) := by
  classical
  set O := MulAction.orbit G ℓ₀
  have : Finite (poles G) := (poles_finite hV G).to_subtype
  have : Fintype O := Fintype.ofFinite _
  have hO : Fintype.card O = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  set σ := MulAction.toPermHom G O
  refine ⟨Equiv.Perm.sign.comp σ, ?_⟩
  -- `O` is closed under `ℓ ↦ ℓᗮ`.
  have horth : ∀ m ∈ O, orthPole hV m ∈ O := by
    rintro m ⟨g, rfl⟩
    rw [orthPole_smul]
    exact MulAction.mem_orbit_of_mem_orbit g hperp
  intro r hrG hr
  set x : G := ⟨r, hrG⟩
  set ℓ := rootPole hV (le_sup_left (b := scalars) hrG) hr
  have hxℓ : x ∈ MulAction.stabilizer G ℓ := by
    apply Subtype.ext
    change (LinearMap.range (1 - linMap r)).map (linMap r) = _
    exact mem_stab_of_range_le le_rfl
  -- The fixed points of a power `x ^ j ∉ S` in `O` are `O ∩ {ℓ, ℓᗮ}`.
  have hfix : ∀ j : ℕ, (x ^ j).1 ∉ scalars → ∀ p : O, (σ (x ^ j)) p = p ↔
      (p : poles G) = ℓ ∨ (p : poles G) = orthPole hV ℓ := by
    intro j hj p
    have hxj : x ^ j ∈ MulAction.stabilizer G ℓ := Subgroup.pow_mem _ hxℓ j
    constructor
    · intro hp
      exact eq_or_eq_orthPole_of_fixed hV hxj hj (congrArg Subtype.val hp)
    · rintro (h | h) <;> apply Subtype.ext
      · change x ^ j • (p : poles G) = p
        rw [h]; exact hxj
      · change x ^ j • (p : poles G) = p
        rw [h, ← orthPole_smul]
        exact congrArg _ hxj
  have hsupp : ∀ j : ℕ, (x ^ j).1 ∉ scalars →
      (ℓ ∈ O → (σ (x ^ j)).support.card = 4) ∧ (ℓ ∉ O → (σ (x ^ j)).support.card = 6) := by
    intro j hj
    have hne : ℓ ≠ orthPole hV ℓ := ne_orthPole hV ℓ
    constructor
    · intro hℓ
      have hsupp_eq : (σ (x ^ j)).support = Finset.univ \ {⟨ℓ, hℓ⟩, ⟨orthPole hV ℓ, horth ℓ hℓ⟩} := by
        ext p
        simp only [Equiv.Perm.mem_support, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, ne_eq, hfix j hj p]
        constructor
        · rintro h (h' | h') <;> apply h
          · exact Or.inl (congrArg Subtype.val h')
          · exact Or.inr (congrArg Subtype.val h')
        · rintro h (h' | h') <;> apply h
          · exact Or.inl (Subtype.ext h')
          · exact Or.inr (Subtype.ext h')
      rw [hsupp_eq, Finset.card_univ_diff, hO,
        Finset.card_pair (fun e => hne (congrArg Subtype.val e))]
    · intro hℓ
      have hsupp_eq : (σ (x ^ j)).support = Finset.univ := by
        ext p
        simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, ne_eq, hfix j hj p]
        rintro (h | h)
        · exact hℓ (h ▸ p.2)
        · apply hℓ
          have := horth _ p.2
          rw [h, show orthPole hV (orthPole hV ℓ) = ℓ from Subtype.ext
            (Submodule.orthogonal_orthogonal _)] at this
          exact this
      rw [hsupp_eq, Finset.card_univ, hO]
  have hns : ∀ j : ℕ, 0 < j → j < orderOf r → (x ^ j).1 ∉ scalars := by
    intro j hj0 hjo hs
    have := pow_eq_one_of_pow_mem_scalars hV hr (by simpa using hs)
    exact absurd (orderOf_le_of_pow_eq_one hj0 this) (by omega)
  have hxo : x ^ orderOf r = 1 := Subtype.ext (by simp [x, pow_orderOf_eq_one])
  refine ⟨fun hℓ h4 => ?_, fun hℓ h2 => ?_, fun hℓ h2 => ?_, fun h3 => ?_⟩
  · change Equiv.Perm.sign (σ x) = -1
    rw [h4] at hns hxo
    refine sign_eq_neg_one_of_pow_four (by rw [← map_pow, hxo, map_one]) ?_ ?_
    · simpa using (hsupp 1 (hns 1 (by norm_num) (by norm_num))).1 hℓ
    · rw [← map_pow]; exact (hsupp 2 (hns 2 (by norm_num) (by norm_num))).1 hℓ
  · change Equiv.Perm.sign (σ x) = 1
    rw [h2] at hns hxo
    refine sign_eq_one_of_sq_eq_one (by rw [← map_pow, hxo, map_one]) ?_
    simpa using (hsupp 1 (hns 1 (by norm_num) (by norm_num))).1 hℓ
  · change Equiv.Perm.sign (σ x) = -1
    rw [h2] at hns hxo
    refine sign_eq_neg_one_of_sq_eq_one (by rw [← map_pow, hxo, map_one]) ?_
    simpa using (hsupp 1 (hns 1 (by norm_num) (by norm_num))).2 hℓ
  · change Equiv.Perm.sign (σ x) = 1
    rw [h3] at hxo
    have h3' : Equiv.Perm.sign (σ x) ^ 3 = 1 := by rw [← map_pow, ← map_pow, hxo, map_one, map_one]
    calc Equiv.Perm.sign (σ x) = Equiv.Perm.sign (σ x) ^ 3 * (Equiv.Perm.sign (σ x) ^ 2)⁻¹ := by
          group
      _ = 1 := by rw [h3', Int.units_sq, inv_one, mul_one]

end Characters

section Transfer

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
include hV

/-- **Tetrahedral type: the transfer character.** Let `ℓ = ℂ e₁` be a pole whose stabilizer has
order `3 |Z|` and whose orbit has `4` elements and does not contain `ℓᗮ`. The transfer of the
ratio of eigenvalues on the stabilizer of `ℓ` is a character `Ψ` of order dividing `3` with
`Ψ(g) = (λ₁ / λ₂)⁴` for `g` fixing `ℓ` with eigenvalues `λ₁, λ₂` on `e₁, e₂`. -/
theorem exists_transfer_char [Finite G] {ℓ : poles G}
    (hn : Nat.card (MulAction.stabilizer G ℓ) = 3 * Nat.card (scalars.subgroupOf G))
    (hcard : (MulAction.orbit G ℓ).ncard = 4) (hperp : orthPole hV ℓ ∉ MulAction.orbit G ℓ)
    {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    (hℓ : (ℓ : Submodule ℂ V) = ℂ ∙ e₁) :
    ∃ Ψ : G →* ℂˣ, (∀ x, Ψ x ^ 3 = 1) ∧ ∀ (g : G), g ∈ MulAction.stabilizer G ℓ →
      (Ψ g : ℂ) = (inner ℂ e₁ (g.1 e₁) / inner ℂ e₂ (g.1 e₂)) ^ 4 := by
  set K := MulAction.stabilizer G ℓ
  set ϕ₀ := ratioHom hV he₁ he₂ h₁₂ hℓ
  have hcube : ∀ x : K, ϕ₀ x ∈ rootsOfUnity 3 ℂ := by
    intro x
    rw [mem_rootsOfUnity, ← map_pow]
    have : (x ^ 3).1.1 ∈ scalars := by
      simpa using pow_mem_scalars_of_mem_stabilizer hV ℓ hn x.2
    exact ratioHom_eq_one_of_mem_scalars hV he₁ he₂ h₁₂ hℓ _ this
  set ϕ : K →* rootsOfUnity 3 ℂ := ϕ₀.codRestrict _ hcube
  set Ψ₀ := MonoidHom.transfer ϕ
  refine ⟨(rootsOfUnity 3 ℂ).subtype.comp Ψ₀, fun x => ?_, fun g hg => ?_⟩
  · have := (Ψ₀ x).2
    rw [mem_rootsOfUnity] at this
    simpa using this
  · -- The hypothesis of `transfer_eq_pow`.
    have key : ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * g ^ k * g₀ ∈ K → g₀⁻¹ * g ^ k * g₀ = g ^ k := by
      intro k g₀ hk
      by_cases hs : (g ^ k).1 ∈ scalars
      · have hc := commute_of_mem_scalars hs g₀.1
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_assoc, hc.eq, inv_mul_cancel_left]
      · have hgk : g ^ k ∈ K := K.pow_mem hg k
        have hfix : (g ^ k) • (g₀ • ℓ) = g₀ • ℓ := by
          have := MulAction.mem_stabilizer_iff.mp hk
          rw [mul_smul, mul_smul] at this
          calc (g ^ k) • (g₀ • ℓ) = g₀ • (g₀⁻¹ • (g ^ k) • (g₀ • ℓ)) := by rw [smul_inv_smul]
            _ = g₀ • ℓ := by rw [this]
        have hg₀ : g₀ ∈ K := by
          rcases eq_or_eq_orthPole_of_fixed hV hgk hs hfix with h | h
          · exact MulAction.mem_stabilizer_iff.mpr h
          · exact absurd (h ▸ MulAction.mem_orbit ℓ g₀) hperp
        rw [mul_assoc, ← (commute_of_mem_stabilizer hV hg₀ hgk).eq, inv_mul_cancel_left]
    have hidx : K.index = 4 := by rw [MulAction.index_stabilizer, hcard]
    have htr := MonoidHom.transfer_eq_pow ϕ g key
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
    rw [htr]
    rw [show (⟨g ^ K.index, MonoidHom.transfer_eq_pow_aux g key⟩ : K) = ⟨g, hg⟩ ^ K.index
      from rfl, map_pow, hidx]
    simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
    rw [show ((ϕ ⟨g, hg⟩ : rootsOfUnity 3 ℂ) : ℂˣ) = ϕ₀ ⟨g, hg⟩ from rfl, ratioHom_apply]

end Transfer

section PoleData

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- **The poles of `G_k`.** Every pole has a stabilizer of order `2 |Z|`, `3 |Z|` or `t |Z|`; for
`t = 4, 5` the poles with stabilizer of order `t |Z|` form the orbit of `ℂ e₁`, and the poles with
stabilizer of order `3 |Z|` form one orbit; for `t = 3` the poles with stabilizer of order `3 |Z|`
form the two orbits of `ℂ e₁` and `ℂ e₂`, which have four elements each. -/
theorem stGroup_poles {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    let G := stGroup k e₁ e₂
    let z := Nat.card (scalars.subgroupOf G)
    let ℓ₁ : poles G := ⟨ℂ ∙ e₁, span_e₁_mem_poles hV he₁ he₂ h₁₂ hk4 hk22⟩
    (∀ m : poles G, ∃ d, (d = 2 ∨ d = 3 ∨ d = stType k) ∧
      Nat.card (MulAction.stabilizer G m) = d * z) ∧
    (stType k ≠ 3 → ∀ m : poles G, Nat.card (MulAction.stabilizer G m) = stType k * z →
      m ∈ MulAction.orbit G ℓ₁) ∧
    (stType k ≠ 3 → ∀ m m' : poles G, Nat.card (MulAction.stabilizer G m) = 3 * z →
      Nat.card (MulAction.stabilizer G m') = 3 * z → m' ∈ MulAction.orbit G m) ∧
    (stType k = 3 → (MulAction.orbit G ℓ₁).ncard = 4 ∧ orthPole hV ℓ₁ ∉ MulAction.orbit G ℓ₁ ∧
      ∀ m : poles G, Nat.card (MulAction.stabilizer G m) = 3 * z →
        m ∈ MulAction.orbit G ℓ₁ ∨ m ∈ MulAction.orbit G (orthPole hV ℓ₁)) ∧
    (stType k = 4 → (MulAction.orbit G ℓ₁).ncard = 6 ∧ orthPole hV ℓ₁ ∈ MulAction.orbit G ℓ₁) := by
  intro G z ℓ₁
  have : Finite G := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
  have hprim := (stGroup_spec hV he₁ he₂ h₁₂ hk4 hk22).2.1
  obtain ⟨hcardG, hℓ₁⟩ := stGroup_card hV he₁ he₂ h₁₂ hk4 hk22
  obtain ⟨t', ht', hcard', p₂, p₃, pₜ, h₂, h₃, hₜ, hall, hnot⟩ := poleOrbits hV hprim
  have hz : 0 < z := Nat.card_pos
  have ht := stType_cases k
  -- `t' = t`.
  have htt : t' = stType k := by
    have : typeCard t' * z = typeCard (stType k) * z := by
      rw [← hcardG]; exact hcard'.symm
    have := Nat.eq_of_mul_eq_mul_right hz this
    rcases ht' with rfl | rfl | rfl <;> rcases ht with h | h | h <;> rw [h] at this ⊢ <;>
      simp [typeCard] at this ⊢
  subst htt
  have hcard_of : ∀ {m x : poles G}, m ∈ MulAction.orbit G x →
      Nat.card (MulAction.stabilizer G m) = Nat.card (MulAction.stabilizer G x) :=
    fun h => card_stabilizer_of_mem_orbit h
  have hcancel : ∀ {a b : ℕ}, a * z = b * z → a = b := fun h => Nat.eq_of_mul_eq_mul_right hz h
  have htypes : ∀ m : poles G, ∃ d, (d = 2 ∨ d = 3 ∨ d = (stType k)) ∧
      Nat.card (MulAction.stabilizer G m) = d * z := fun m => by
    rcases hall m with h | h | h
    · exact ⟨2, Or.inl rfl, (hcard_of h).trans h₂⟩
    · exact ⟨3, Or.inr (Or.inl rfl), (hcard_of h).trans h₃⟩
    · exact ⟨(stType k), Or.inr (Or.inr rfl), (hcard_of h).trans hₜ⟩
  -- Poles with stabilizer `(stType k) |Z|`, `(stType k) ≠ 3`, lie in the orbit of `pₜ`.
  have horbt : (stType k) ≠ 3 → ∀ m : poles G, Nat.card (MulAction.stabilizer G m) = (stType k) * z →
      m ∈ MulAction.orbit G pₜ := fun h3 m hm => by
    rcases hall m with h | h | h
    · have := hcancel ((hcard_of h).symm.trans hm |>.symm.trans h₂ |>.symm); omega
    · have := hcancel ((hcard_of h).symm.trans hm |>.symm.trans h₃ |>.symm); omega
    · exact h
  have horb3 : (stType k) ≠ 3 → ∀ m : poles G, Nat.card (MulAction.stabilizer G m) = 3 * z →
      m ∈ MulAction.orbit G p₃ := fun h3 m hm => by
    rcases hall m with h | h | h
    · have := hcancel ((hcard_of h).symm.trans hm |>.symm.trans h₂ |>.symm); omega
    · exact h
    · have := hcancel ((hcard_of h).symm.trans hm |>.symm.trans hₜ |>.symm); omega
  refine ⟨htypes, fun h3 m hm => ?_, fun h3 m m' hm hm' => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · have h1 := horbt h3 _ hℓ₁
    have h2 := horbt h3 m hm
    rw [MulAction.orbit_eq_iff.mpr h1]; exact h2
  · rw [MulAction.orbit_eq_iff.mpr (horb3 h3 m hm)]; exact horb3 h3 m' hm'
  · -- tetrahedral type
    have hcard12 : Nat.card G = 12 * z := by rw [hcardG, h3]; rfl
    have hn₁ : Nat.card (MulAction.stabilizer G ℓ₁) = 3 * z := by rw [hℓ₁, h3]
    have hc4 : (MulAction.orbit G ℓ₁).ncard = 4 := by
      have := ncard_orbit_mul hn₁ hcard12; omega
    have hperp := orthPole_not_mem_orbit hV hn₁ hc4
    refine ⟨hc4, hperp, fun m hm => ?_⟩
    have hn₁' : Nat.card (MulAction.stabilizer G (orthPole hV ℓ₁)) = 3 * z := by
      rw [stabilizer_orthPole]; exact hn₁
    -- The poles with stabilizer `3 |Z|` lie in the orbits of `p₃` and `pₜ`.
    have h33 : ∀ m : poles G, Nat.card (MulAction.stabilizer G m) = 3 * z →
        m ∈ MulAction.orbit G p₃ ∨ m ∈ MulAction.orbit G pₜ := fun m hm => by
      rcases hall m with h | h | h
      · have := hcancel ((hcard_of h).symm.trans hm |>.symm.trans h₂ |>.symm); omega
      · exact Or.inl h
      · exact Or.inr h
    rcases h33 _ hn₁ with ha | ha <;> rcases h33 _ hn₁' with hb | hb <;> rcases h33 m hm with hc | hc
    · exact absurd (by rw [MulAction.orbit_eq_iff.mpr ha]; exact hb) hperp
    · exact absurd (by rw [MulAction.orbit_eq_iff.mpr ha]; exact hb) hperp
    · left; rw [MulAction.orbit_eq_iff.mpr ha]; exact hc
    · right; rw [MulAction.orbit_eq_iff.mpr hb]; exact hc
    · right; rw [MulAction.orbit_eq_iff.mpr hb]; exact hc
    · left; rw [MulAction.orbit_eq_iff.mpr ha]; exact hc
    · exact absurd (by rw [MulAction.orbit_eq_iff.mpr ha]; exact hb) hperp
    · exact absurd (by rw [MulAction.orbit_eq_iff.mpr ha]; exact hb) hperp
  · -- octahedral type
    have hcard24 : Nat.card G = 24 * z := by rw [hcardG, h4]; rfl
    have hn₁ : Nat.card (MulAction.stabilizer G ℓ₁) = 4 * z := by rw [hℓ₁, h4]
    have hc6 : (MulAction.orbit G ℓ₁).ncard = 6 := by
      have := ncard_orbit_mul hn₁ hcard24; omega
    refine ⟨hc6, ?_⟩
    have hn₁' : Nat.card (MulAction.stabilizer G (orthPole hV ℓ₁)) = 4 * z := by
      rw [stabilizer_orthPole]; exact hn₁
    have h1 := horbt (by omega) _ (by rw [h4]; exact hn₁)
    have h2 := horbt (by omega) _ (by rw [h4]; exact hn₁')
    rw [MulAction.orbit_eq_iff.mpr h1]; exact h2

end PoleData

section Invariants

/-- `G` contains a reflection of order `n` whose root line has a stabilizer of order `d |Z|`. -/
def HasRefl (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (n d : ℕ) : Prop :=
  ∃ r ∈ G, IsReflection (linMap r) ∧ orderOf r = n ∧
    ∃ hℓ : LinearMap.range (1 - linMap r) ∈ poles G,
      Nat.card (MulAction.stabilizer G (⟨_, hℓ⟩ : poles G)) = d * Nat.card (scalars.subgroupOf G)

/-- `G` contains two reflections of order `3` whose root lines lie in different orbits. -/
def TwoOrbits (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∃ r ∈ G, ∃ r' ∈ G, IsReflection (linMap r) ∧ IsReflection (linMap r') ∧ orderOf r = 3 ∧
    orderOf r' = 3 ∧ ∃ (hℓ : LinearMap.range (1 - linMap r) ∈ poles G)
      (hℓ' : LinearMap.range (1 - linMap r') ∈ poles G),
      (⟨_, hℓ'⟩ : poles G) ∉ MulAction.orbit G (⟨_, hℓ⟩ : poles G)

/-- A common multiple of the orders of the reflections of `G_k`. -/
def stOrd : ℕ → ℕ
  | 4 => 3 | 5 => 3 | 6 => 6 | 7 => 6 | 8 => 4 | 9 => 4 | 10 => 12 | 11 => 12 | 12 => 2
  | 13 => 2 | 14 => 6 | 15 => 6 | 16 => 5 | 17 => 10 | 18 => 15 | 19 => 30 | 20 => 3
  | 21 => 6 | 22 => 2 | _ => 0

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- The order of a reflection of `G_k S` divides `2`, `3` or `t`, according to the stabilizer of
its root line. -/
theorem orderOf_dvd_of_mem_modelGroup {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) {x : V ≃ₗᵢ[ℂ] V}
    (hxH : x ∈ stGroup k e₁ e₂ ⊔ scalars) (hx : IsReflection (linMap x)) :
    ∃ d, (d = 2 ∨ d = 3 ∨ d = stType k) ∧ orderOf x ∣ d ∧
      Nat.card (MulAction.stabilizer (stGroup k e₁ e₂) (rootPole hV hxH hx)) =
        d * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := by
  have : Finite (stGroup k e₁ e₂) := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
  obtain ⟨d, hd, hcard⟩ := (stGroup_poles hV he₁ he₂ h₁₂ hk4 hk22).1 (rootPole hV hxH hx)
  exact ⟨d, hd, orderOf_dvd_of_mem_sup hV hxH hx hcard, hcard⟩

/-- A reflection of `G_k S` whose root line lies in the orbit of `ℂ e₁` has order dividing `t`. -/
theorem orderOf_dvd_of_inOrbit {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) {x : V ≃ₗᵢ[ℂ] V}
    (hxH : x ∈ stGroup k e₁ e₂ ⊔ scalars) (hx : IsReflection (linMap x))
    (hp : InOrbit (stGroup k e₁ e₂ ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap x))) :
    orderOf x ∣ stType k ∧ Nat.card (MulAction.stabilizer (stGroup k e₁ e₂) (rootPole hV hxH hx)) =
        stType k * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := by
  have : Finite (stGroup k e₁ e₂) := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
  set ℓ₁ : poles (stGroup k e₁ e₂) := ⟨ℂ ∙ e₁, span_e₁_mem_poles hV he₁ he₂ h₁₂ hk4 hk22⟩
  have hmem : rootPole hV hxH hx ∈ MulAction.orbit (stGroup k e₁ e₂) ℓ₁ :=
    (inOrbit_iff_mem_orbit hV (ℓ := ℓ₁) (m := rootPole hV hxH hx)).mp hp
  have hcard := (card_stabilizer_of_mem_orbit hmem).trans (stGroup_card hV he₁ he₂ h₁₂ hk4 hk22).2
  exact ⟨orderOf_dvd_of_mem_sup hV hxH hx hcard, hcard⟩

/-- **The orders of the reflections of `G_k` divide `stOrd k`.** -/
theorem orderOf_dvd_stOrd {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) {r : V ≃ₗᵢ[ℂ] V}
    (hrG : r ∈ stGroup k e₁ e₂) (hr : IsReflection (linMap r)) : orderOf r ∣ stOrd k := by
  have hH := stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22
  refine orderOf_dvd_of_mem_closure hV (S := {r | r ∈ modelGroup e₁ e₂ (stType k) ∧
    IsReflection (linMap r) ∧ stLabel k (orderOf r)
      (InOrbit (modelGroup e₁ e₂ (stType k)) (ℂ ∙ e₁) (LinearMap.range (1 - linMap r)))
      (InOrbit (modelGroup e₁ e₂ (stType k)) (ℂ ∙ e₂) (LinearMap.range (1 - linMap r)))}) ?_ hrG hr
  rintro x ⟨hxH, hx, hlab⟩
  refine ⟨hx, ?_⟩
  rw [← hH] at hxH hlab
  obtain ⟨d, hd, hxd, -⟩ := orderOf_dvd_of_mem_modelGroup hV he₁ he₂ h₁₂ hk4 hk22 hxH hx
  have hp := fun h => (orderOf_dvd_of_inOrbit hV he₁ he₂ h₁₂ hk4 hk22 hxH hx h).1
  have h2 := two_le_orderOf hV hx
  have ho : orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = stType k := by
    have ht := stType_cases k
    rcases hd with rfl | rfl | rfl
    · have := Nat.le_of_dvd (by norm_num) hxd; omega
    · have := Nat.le_of_dvd (by norm_num) hxd; omega
    · rcases ht with h | h | h <;> rw [h] at hxd ⊢ <;>
        have := Nat.le_of_dvd (by norm_num) hxd <;> interval_cases (orderOf x) <;> omega
  generalize orderOf x = o at hlab hp ho ⊢
  generalize InOrbit (stGroup k e₁ e₂ ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap x)) = P
    at hlab hp
  interval_cases k <;> simp only [stLabel, stOrd, stType] at hlab hp ho ⊢ <;>
    norm_num at hp ho ⊢ <;> rcases ho with rfl | rfl | rfl <;> simp_all

end Invariants

section Witnesses

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- A reflection of `G_k S` with a label of `G_k` lies in `G_k`. -/
theorem mem_stGroup_of_label {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) {x : V ≃ₗᵢ[ℂ] V}
    (hxH : x ∈ stGroup k e₁ e₂ ⊔ scalars) (hx : IsReflection (linMap x))
    (hlab : ∀ q : Prop, stLabel k (orderOf x)
      (InOrbit (stGroup k e₁ e₂ ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap x))) q) :
    x ∈ stGroup k e₁ e₂ := by
  have hH := stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22
  rw [hH] at hxH hlab
  exact Subgroup.subset_closure ⟨hxH, hx, hlab _⟩

/-- A reflection `x ∈ G_k` gives `HasRefl` for its order and the stabilizer of its root line. -/
theorem hasRefl_of_mem {k : ℕ} {x : V ≃ₗᵢ[ℂ] V} (hxG : x ∈ stGroup k e₁ e₂)
    (hx : IsReflection (linMap x)) {d : ℕ}
    (hd : Nat.card (MulAction.stabilizer (stGroup k e₁ e₂)
      (rootPole hV (le_sup_left (b := scalars) hxG) hx)) =
      d * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂))) :
    HasRefl (stGroup k e₁ e₂) (orderOf x) d :=
  ⟨x, hxG, hx, rfl, rootLine_mem_poles hV (le_sup_left (b := scalars) hxG) hx, hd⟩

/-- **Witness: the first generator.** -/
theorem hasRefl_r₁ {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    (hlab : ∀ q : Prop, stLabel k (stType k) True q) :
    HasRefl (stGroup k e₁ e₂) (stType k) (stType k) ∧
      ∃ x ∈ stGroup k e₁ e₂, ∃ hx : IsReflection (linMap x), orderOf x = stType k ∧
        LinearMap.range (1 - linMap x) = ℂ ∙ e₁ := by
  have ht := stType_cases k
  have hζ : IsPrimitiveRoot (zetaT (stType k)) (stType k) := zetaT_isPrimitiveRoot (by omega)
  set r₁ := reflIso e₁ (zetaT (stType k)) he₁ (norm_zetaT _)
  have hr₁ : r₁ ∈ reflSet e₁ (zetaT (stType k)) := reflIso_mem _ _ _ _
  have hr : IsReflection (linMap r₁) :=
    isReflection_of_mem_reflSet he₁ (hζ.ne_one (by omega)) (by omega) hζ.pow_eq_one hr₁
  have ho : orderOf r₁ = stType k := by
    rw [orderOf_eq_of_mem_reflSet he₁ hr₁, ← hζ.eq_orderOf]
  have hl : LinearMap.range (1 - linMap r₁) = ℂ ∙ e₁ :=
    range_one_sub_eq_span he₁ (hζ.ne_one (by omega)) hr₁
  have hxH := reflIso_mem_sup hV he₁ he₂ h₁₂ hk4 hk22
  have hG : r₁ ∈ stGroup k e₁ e₂ := mem_stGroup_of_label hV he₁ he₂ h₁₂ hk4 hk22 hxH hr
    (fun q => by
      rw [ho, hl]
      have : InOrbit (stGroup k e₁ e₂ ⊔ scalars) (ℂ ∙ e₁) (ℂ ∙ e₁) :=
        ⟨1, Subgroup.one_mem _, (map_linMap_one _).symm⟩
      simpa [this] using hlab q)
  refine ⟨?_, r₁, hG, hr, ho, hl⟩
  have h := (stGroup_card hV he₁ he₂ h₁₂ hk4 hk22).2
  have hp : rootPole hV (le_sup_left (b := scalars) hG) hr =
      ⟨ℂ ∙ e₁, span_e₁_mem_poles hV he₁ he₂ h₁₂ hk4 hk22⟩ := Subtype.ext hl
  have hh := hasRefl_of_mem hV he₁ he₂ h₁₂ hG hr (d := stType k) (by rw [hp]; exact h)
  rwa [ho] at hh

end Witnesses

section Witnesses2

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- The generators of the model group lie in `G_k S`. -/
theorem gens_mem_sup {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    ∃ r₁ r₂ : V ≃ₗᵢ[ℂ] V, r₁ ∈ reflSet e₁ (zetaT (stType k)) ∧
      r₂ ∈ reflSet (normRoot e₁ e₂ (cT (stType k))) (zetaT (stType k)) ∧
      r₁ ∈ stGroup k e₁ e₂ ⊔ scalars ∧ r₂ ∈ stGroup k e₁ e₂ ⊔ scalars := by
  have ha := norm_normRoot he₁ he₂ h₁₂ (cT_nonneg (stType k)) (cT_le_one (stType k))
  have hH := stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22
  refine ⟨reflIso e₁ _ he₁ (norm_zetaT _), reflIso _ _ ha (norm_zetaT _), reflIso_mem _ _ _ _,
    reflIso_mem _ _ _ _, ?_, ?_⟩ <;> rw [hH]
  · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl (reflIso_mem _ _ _ _)))
  · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inr (reflIso_mem _ _ _ _)))

/-- A reflection obtained from `m ∈ G_k S` with `m ^ p ∈ S` and a label of `G_k` gives
`HasRefl`, provided the stabilizer of its root line is determined. -/
theorem hasRefl_of_pow {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) {m : V ≃ₗᵢ[ℂ] V}
    (hmH : m ∈ stGroup k e₁ e₂ ⊔ scalars) (hm : m ∉ scalars) {p : ℕ} (hp : p.Prime)
    (hmp : m ^ p ∈ scalars) {d : ℕ}
    (hlab : ∀ (s : V ≃ₗᵢ[ℂ] V) (hsH : s ∈ stGroup k e₁ e₂ ⊔ scalars)
      (hs : IsReflection (linMap s)), orderOf s = p →
      (LinearMap.range (1 - linMap s)).map (linMap m) = LinearMap.range (1 - linMap s) →
      (∀ q : Prop, stLabel k p
        (InOrbit (stGroup k e₁ e₂ ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap s))) q) ∧
      Nat.card (MulAction.stabilizer (stGroup k e₁ e₂) (rootPole hV hsH hs)) =
        d * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂))) :
    HasRefl (stGroup k e₁ e₂) p d := by
  obtain ⟨s, hsH, hs, hso, -, hsfix⟩ := exists_reflection_of_pow hV le_sup_right hmH hm hp hmp
  obtain ⟨hl, hd⟩ := hlab s hsH hs hso hsfix
  have hsG := mem_stGroup_of_label hV he₁ he₂ h₁₂ hk4 hk22 hsH hs (by rw [hso]; exact hl)
  have := hasRefl_of_mem hV he₁ he₂ h₁₂ hsG hs (d := d) hd
  rwa [hso] at this

/-- **Witness: reflections of order `2` with root lines of stabilizer `2 |Z|`.** -/
theorem hasRefl_two_two {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    (hk : k ∈ ({6, 7, 9, 11, 12, 13, 14, 15, 17, 19, 21, 22} : Finset ℕ)) :
    HasRefl (stGroup k e₁ e₂) 2 2 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁H, hr₂H⟩ := gens_mem_sup hV he₁ he₂ h₁₂ hk4 hk22
  set H := stGroup k e₁ e₂ ⊔ scalars
  have hdiv : ∀ (s : V ≃ₗᵢ[ℂ] V) (hsH : s ∈ H) (hs : IsReflection (linMap s)), orderOf s = 2 →
      ∃ d, (d = 2 ∨ d = 3 ∨ d = stType k) ∧ 2 ∣ d ∧
        Nat.card (MulAction.stabilizer (stGroup k e₁ e₂) (rootPole hV hsH hs)) =
          d * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := fun s hsH hs hso => by
    obtain ⟨d, hd, hdvd, hc⟩ := orderOf_dvd_of_mem_modelGroup hV he₁ he₂ h₁₂ hk4 hk22 hsH hs
    exact ⟨d, hd, hso ▸ hdvd, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases (by omega : (k = 6 ∨ k = 7) ∨ (9 ≤ k ∧ k ≤ 15) ∨ 17 ≤ k) with hT | hO | hI
  · -- tetrahedral type
    have h3 : stType k = 3 := by rcases hT with rfl | rfl <;> rfl
    rw [h3] at hr₁ hr₂
    have hm : r₁ * r₂⁻¹ ∉ scalars := fun hs => by
      have h := T_move hV he₁ he₂ h₁₂ hr₁ hr₂
      rw [map_eq_of_mem_scalars hs] at h
      have := (vtx_lines_ne he₁ he₂ h₁₂ (t := 3) (Or.inl rfl) (e₁ := e₁) (e₂ := e₂)).2.1
      rw [vtx_three] at this
      exact this h
    refine hasRefl_of_pow hV he₁ he₂ h₁₂ hk4 hk22 (H.mul_mem hr₁H (H.inv_mem hr₂H)) hm
      Nat.prime_two (T_sq hV he₁ he₂ h₁₂ hr₁ hr₂) fun s hsH hs hso _ => ⟨fun q => ?_, ?_⟩
    · rcases hT with rfl | rfl <;> simp [stLabel]
    · obtain ⟨d, hd, hdvd, hc⟩ := hdiv s hsH hs hso
      rw [h3] at hd
      rcases hd with rfl | rfl | rfl
      · exact hc
      · norm_num at hdvd
      · norm_num at hdvd
  · -- octahedral type
    have h4 : stType k = 4 := by simp only [stType]; split_ifs <;> omega
    rw [h4] at hr₁ hr₂
    have hmH : r₁ * r₁ * r₂ ∈ H := H.mul_mem (H.mul_mem hr₁H hr₁H) hr₂H
    have hm : r₁ * r₁ * r₂ ∉ scalars := fun hs =>
      O_fix_free hV he₁ he₂ h₁₂ hr₁ hr₂ 0 (by norm_num) (map_eq_of_mem_scalars hs _)
    -- The root line of the reflection is not a vertex line.
    have hnp : ∀ (s : V ≃ₗᵢ[ℂ] V),
        (LinearMap.range (1 - linMap s)).map (linMap (r₁ * r₁ * r₂)) =
          LinearMap.range (1 - linMap s) →
        ¬ InOrbit (stGroup k e₁ e₂ ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap s)) := by
      rintro s hsfix ⟨h, hh, he⟩
      have hhH : h ∈ modelGroup e₁ e₂ 4 := by
        rw [← h4, ← stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22]; exact hh
      have hmem : LinearMap.range (1 - linMap s) ∈ vtxLines 4 e₁ e₂ := by
        rw [he]
        refine modelGroup_mapsTo he₁ he₂ h₁₂ (Or.inr (Or.inl rfl)) h hhH _ ⟨0, by simp [nVtx], ?_⟩
        rw [vtx_zero (Or.inr (Or.inl rfl))]; simp
      obtain ⟨i, hi, hie⟩ := hmem
      rw [vtx_four] at hie
      rw [nVtx_four] at hi
      exact O_fix_free hV he₁ he₂ h₁₂ hr₁ hr₂ i hi (by rw [← hie]; exact hsfix)
    refine hasRefl_of_pow hV he₁ he₂ h₁₂ hk4 hk22 hmH hm Nat.prime_two
      (O_sq hV he₁ he₂ h₁₂ hr₁ hr₂) fun s hsH hs hso hsfix => ⟨fun q => ?_, ?_⟩
    · have := hnp s hsfix
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | omega | (simp only [stLabel]; done) | (simp only [stLabel]; tauto)
    · obtain ⟨d, hd, hdvd, hc⟩ := hdiv s hsH hs hso
      rw [h4] at hd
      rcases hd with rfl | rfl | rfl
      · exact hc
      · norm_num at hdvd
      · exfalso
        apply hnp s hsfix
        have := (stGroup_poles hV he₁ he₂ h₁₂ hk4 hk22).2.1 (by omega) (rootPole hV hsH hs)
          (by rw [h4]; exact hc)
        exact (inOrbit_iff_mem_orbit hV).mpr this
  · -- icosahedral type
    have h5 : stType k = 5 := by simp only [stType]; split_ifs <;> omega
    rw [h5] at hr₁ hr₂
    have hz5 := zetaT_isPrimitiveRoot (t := 5) (by norm_num)
    have hne6 : (ℂ ∙ vI e₁ e₂ 6) ≠ ℂ ∙ vI e₁ e₂ 0 := by
      simp only [vI]
      refine span_pair_ne he₁ he₂ h₁₂ ?_
      intro h
      have h3 : zetaT 5 ^ 3 = -1 := by linear_combination -h
      have : zetaT 5 = 1 := by
        linear_combination (-zetaT 5) * hz5.pow_eq_one + (zetaT 5 ^ 3 - 1) * h3
      exact hz5.ne_one (by norm_num) this
    have hm : r₁ * r₁ * r₂ ∉ scalars := fun hs => hne6 (by
      rw [← I_move_sq hV he₁ he₂ h₁₂ hr₁ hr₂, map_eq_of_mem_scalars hs])
    refine hasRefl_of_pow hV he₁ he₂ h₁₂ hk4 hk22 (H.mul_mem (H.mul_mem hr₁H hr₁H) hr₂H) hm
      Nat.prime_two (I_sq hV he₁ he₂ h₁₂ hr₁ hr₂) fun s hsH hs hso _ => ⟨fun q => ?_, ?_⟩
    · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | omega | simp [stLabel]
    · obtain ⟨d, hd, hdvd, hc⟩ := hdiv s hsH hs hso
      rw [h5] at hd
      rcases hd with rfl | rfl | rfl
      · exact hc
      · norm_num at hdvd
      · norm_num at hdvd

end Witnesses2

section Witnesses3

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- **Witness: reflections of order `3`.** -/
theorem hasRefl_three_three {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    (hk : k ∈ ({4, 5, 6, 7, 10, 11, 14, 15, 18, 19, 20, 21} : Finset ℕ)) :
    HasRefl (stGroup k e₁ e₂) 3 3 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases (by omega : k ≤ 7 ∨ (10 ≤ k ∧ k ≤ 15) ∨ 18 ≤ k) with hT | hO | hI
  · have h3 : stType k = 3 := by simp only [stType]; split_ifs <;> omega
    have := (hasRefl_r₁ hV he₁ he₂ h₁₂ hk4 hk22 (fun q => by
      rw [h3]; rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl <;>
        simp [stLabel])).1
    rwa [h3] at this
  all_goals
    obtain ⟨r₁, r₂, hr₁, hr₂, hr₁H, hr₂H⟩ := gens_mem_sup hV he₁ he₂ h₁₂ hk4 hk22
    have hmH : r₁ * r₂ ∈ stGroup k e₁ e₂ ⊔ scalars := Subgroup.mul_mem _ hr₁H hr₂H
  · have h4 : stType k = 4 := by simp only [stType]; split_ifs <;> omega
    rw [h4] at hr₁ hr₂
    have hm : r₁ * r₂ ∉ scalars := fun hs => by
      have h := O_move hV he₁ he₂ h₁₂ hr₁ hr₂
      rw [map_eq_of_mem_scalars hs] at h
      have := (vtx_lines_ne he₁ he₂ h₁₂ (t := 4) (Or.inr (Or.inl rfl)) (e₁ := e₁) (e₂ := e₂)).2.1
      rw [vtx_four] at this
      exact this h
    refine hasRefl_of_pow hV he₁ he₂ h₁₂ hk4 hk22 hmH hm Nat.prime_three
      (O_cube hV he₁ he₂ h₁₂ hr₁ hr₂) fun s hsH hs hso _ => ⟨fun q => ?_, ?_⟩
    · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | omega | simp [stLabel]
    · obtain ⟨d, hd, hdvd, hc⟩ := orderOf_dvd_of_mem_modelGroup hV he₁ he₂ h₁₂ hk4 hk22 hsH hs
      rw [h4, hso] at *
      rcases hd with rfl | rfl | rfl
      · norm_num at hdvd
      · exact hc
      · norm_num at hdvd
  · have h5 : stType k = 5 := by simp only [stType]; split_ifs <;> omega
    rw [h5] at hr₁ hr₂
    have hm : r₁ * r₂ ∉ scalars := fun hs => by
      have h := I_move_cube hV he₁ he₂ h₁₂ hr₁ hr₂
      rw [map_eq_of_mem_scalars hs] at h
      have := (vtx_lines_ne he₁ he₂ h₁₂ (t := 5) (Or.inr (Or.inr rfl)) (e₁ := e₁) (e₂ := e₂)).2.1
      rw [vtx_five] at this
      exact this h
    refine hasRefl_of_pow hV he₁ he₂ h₁₂ hk4 hk22 hmH hm Nat.prime_three
      (I_cube hV he₁ he₂ h₁₂ hr₁ hr₂) fun s hsH hs hso _ => ⟨fun q => ?_, ?_⟩
    · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | omega | simp [stLabel]
    · obtain ⟨d, hd, hdvd, hc⟩ := orderOf_dvd_of_mem_modelGroup hV he₁ he₂ h₁₂ hk4 hk22 hsH hs
      rw [h5, hso] at *
      rcases hd with rfl | rfl | rfl
      · norm_num at hdvd
      · exact hc
      · norm_num at hdvd

/-- **Witness: the reflection `r₁²` of order `2` at the pole `ℂ e₁` (octahedral type).** -/
theorem hasRefl_two_four {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    (hk : k ∈ ({8, 9, 10, 11, 13, 15} : Finset ℕ)) : HasRefl (stGroup k e₁ e₂) 2 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have h4 : stType k = 4 := by simp only [stType]; split_ifs <;> omega
  obtain ⟨r₁, -, hr₁, -, hr₁H, -⟩ := gens_mem_sup hV he₁ he₂ h₁₂ hk4 hk22
  rw [h4] at hr₁
  have hζ : IsPrimitiveRoot (zetaT 4) 4 := zetaT_isPrimitiveRoot (by norm_num)
  have hx := pow_mem_reflSet he₁ hr₁ 2
  have hz2 : zetaT 4 ^ 2 = -1 := zetaT_sq_four
  rw [hz2] at hx
  have hxr : IsReflection (linMap (r₁ ^ 2)) :=
    isReflection_of_mem_reflSet he₁ (by norm_num) (by norm_num : 0 < 2) (by norm_num) hx
  have hxo : orderOf (r₁ ^ 2) = 2 := by
    rw [orderOf_eq_of_mem_reflSet he₁ hx, orderOf_neg_one, ringChar.eq_zero]; rfl
  have hl : LinearMap.range (1 - linMap (r₁ ^ 2)) = ℂ ∙ e₁ := range_one_sub_eq_span he₁ (by norm_num) hx
  have hxH : r₁ ^ 2 ∈ stGroup k e₁ e₂ ⊔ scalars := Subgroup.pow_mem _ hr₁H 2
  have hp : InOrbit (stGroup k e₁ e₂ ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap (r₁ ^ 2))) := by
    rw [hl]; exact ⟨1, Subgroup.one_mem _, (map_linMap_one _).symm⟩
  have hxG := mem_stGroup_of_label hV he₁ he₂ h₁₂ hk4 hk22 hxH hxr (fun q => by
    rw [hxo]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stLabel, hp])
  have hc := (orderOf_dvd_of_inOrbit hV he₁ he₂ h₁₂ hk4 hk22 hxH hxr hp).2
  have := hasRefl_of_mem hV he₁ he₂ h₁₂ hxG hxr (d := 4) (by rw [← h4]; exact hc)
  rwa [hxo] at this

/-- **Witness: the reflection of order `3` at `ℂ e₂` (tetrahedral type).** -/
theorem twoOrbits_of {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) (hk : k = 5 ∨ k = 7) :
    TwoOrbits (stGroup k e₁ e₂) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have h3 : stType k = 3 := by rcases hk with rfl | rfl <;> rfl
  obtain ⟨-, x₁, hx₁G, hx₁, hx₁o, hx₁l⟩ := hasRefl_r₁ hV he₁ he₂ h₁₂ hk4 hk22 (fun q => by
    rw [h3]; rcases hk with rfl | rfl <;> simp [stLabel])
  obtain ⟨r₁, -, hr₁, -, hr₁H, -⟩ := gens_mem_sup hV he₁ he₂ h₁₂ hk4 hk22
  rw [h3] at hr₁ hx₁o
  have hζ : IsPrimitiveRoot (zetaT 3) 3 := zetaT_isPrimitiveRoot (by norm_num)
  set q := reflIso e₂ (zetaT 3) he₂ (norm_zetaT 3)
  have hq : q ∈ reflSet e₂ (zetaT 3) := reflIso_mem _ _ _ _
  have h₂₁ : inner ℂ e₂ e₁ = 0 := inner_eq_zero_symm.mp h₁₂
  -- `q r₁` is the scalar `ζ`.
  have hqr : q * r₁ ∈ scalars := by
    refine ⟨zetaT 3, fun v => ?_⟩
    rw [expand_pair hV he₁ he₂ h₁₂ v]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [reflSet_e₁_apply he₁ h₁₂ hr₁, add_comm, reflSet_e₁_apply he₂ h₂₁ hq]
    module
  have hqH : q ∈ stGroup k e₁ e₂ ⊔ scalars := by
    rw [show q = (q * r₁) * r₁⁻¹ by group]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hqr) (Subgroup.inv_mem _ hr₁H)
  have hqr' : IsReflection (linMap q) :=
    isReflection_of_mem_reflSet he₂ (hζ.ne_one (by norm_num)) (by norm_num) hζ.pow_eq_one hq
  have hqo : orderOf q = 3 := by rw [orderOf_eq_of_mem_reflSet he₂ hq, ← hζ.eq_orderOf]
  have hql : LinearMap.range (1 - linMap q) = ℂ ∙ e₂ :=
    range_one_sub_eq_span he₂ (hζ.ne_one (by norm_num)) hq
  set ℓ₁ : poles (stGroup k e₁ e₂) := ⟨ℂ ∙ e₁, span_e₁_mem_poles hV he₁ he₂ h₁₂ hk4 hk22⟩
  have hperp := ((stGroup_poles hV he₁ he₂ h₁₂ hk4 hk22).2.2.2.1 h3).2.1
  have he₂ℓ : ((orthPole hV ℓ₁ : poles (stGroup k e₁ e₂)) : Submodule ℂ V) = ℂ ∙ e₂ := by
    change (ℂ ∙ e₁)ᗮ = _; exact orthogonal_span_eq hV he₁ he₂ h₁₂
  have hnp : ¬ InOrbit (stGroup k e₁ e₂ ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap q)) := by
    intro h
    apply hperp
    have := (inOrbit_iff_mem_orbit hV (ℓ := ℓ₁) (m := orthPole hV ℓ₁)).mp (by
      rw [he₂ℓ, ← hql]; exact h)
    exact this
  have hqG := mem_stGroup_of_label hV he₁ he₂ h₁₂ hk4 hk22 hqH hqr' (fun q' => by
    rw [hqo]; rcases hk with rfl | rfl <;> simp [stLabel])
  refine ⟨x₁, hx₁G, q, hqG, hx₁, hqr', hx₁o, hqo, rootLine_mem_poles hV (le_sup_left (b := scalars) hx₁G) hx₁,
    rootLine_mem_poles hV (le_sup_left (b := scalars) hqG) hqr', ?_⟩
  have e1 : (⟨_, rootLine_mem_poles hV (le_sup_left (b := scalars) hx₁G) hx₁⟩ :
      poles (stGroup k e₁ e₂)) = ℓ₁ := Subtype.ext hx₁l
  have e2 : (⟨_, rootLine_mem_poles hV (le_sup_left (b := scalars) hqG) hqr'⟩ :
      poles (stGroup k e₁ e₂)) = orthPole hV ℓ₁ := Subtype.ext (hql.trans he₂ℓ.symm)
  rw [e1, e2]; exact hperp

end Witnesses3

section Exclusions

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2)

omit [FiniteDimensional ℂ V] hV in
/-- A reflection whose root line is `ℂ e` multiplies `e` by a primitive root of unity and fixes
`eᗮ`. -/
theorem eigen_of_range_eq {r : V ≃ₗᵢ[ℂ] V} (hr : IsReflection (linMap r)) {e : V} (he : ‖e‖ = 1)
    (hl : LinearMap.range (1 - linMap r) = ℂ ∙ e) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ (orderOf r) ∧ r e = ζ • e ∧ ∀ v, inner ℂ e v = 0 → r v = v := by
  obtain ⟨a, ha, ζ, hζ1, hra, hfix⟩ := exists_root r hr
  have hrange : LinearMap.range (1 - linMap r) = ℂ ∙ a := by
    refine range_one_sub_eq_span ha hζ1 fun x => ?_
    have := pow_apply_of_root r ha hra hfix 1 x; simpa using this
  rw [hl] at hrange
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hrange ▸ Submodule.mem_span_singleton_self e)
  refine ⟨ζ, isPrimitiveRoot_of_root r ha hra hfix, ?_, fun v hv => hfix v ?_⟩
  · rw [← hc, map_smul, hra, smul_comm]
  · have hc0 : c ≠ 0 := by rintro rfl; simp at hc; rw [← hc] at he; simp at he
    have : inner ℂ (c • a) v = 0 := by rw [hc]; exact hv
    rw [inner_smul_left] at this
    exact (mul_eq_zero.mp this).resolve_left (by simpa using hc0)

include hV

theorem det_of_eigen {r : V ≃ₗᵢ[ℂ] V} {e : V} (he : ‖e‖ = 1) {ζ : ℂ} (hre : r e = ζ • e)
    (hfix : ∀ v, inner ℂ e v = 0 → r v = v) : LinearMap.det (linMap r) = ζ := by
  refine det_of_mem_reflSet hV he fun x => ?_
  have := pow_apply_of_root r he hre hfix 1 x; simpa using this

variable {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include he₁ he₂ h₁₂

/-- **Octahedral exclusions by the sign character.** `G₈, G₁₀` contain no reflection of order
`2` at a pole with stabilizer `2 |Z|`, and `G₁₂, G₁₄` none at a pole with stabilizer `4 |Z|`. -/
theorem not_hasRefl_sign {k : ℕ} (hk : k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) :
    ¬ HasRefl (stGroup k e₁ e₂) 2 (if k = 8 ∨ k = 10 then 2 else 4) := by
  have hk4 : 4 ≤ k := by omega
  have hk22 : k ≤ 22 := by omega
  have h4 : stType k = 4 := by rcases hk with rfl | rfl | rfl | rfl <;> rfl
  set G := stGroup k e₁ e₂
  have : Finite G := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
  set z := Nat.card (scalars.subgroupOf G)
  have hz : 0 < z := Nat.card_pos
  set ℓ₁ : poles G := ⟨ℂ ∙ e₁, span_e₁_mem_poles hV he₁ he₂ h₁₂ hk4 hk22⟩
  have hP := stGroup_poles hV he₁ he₂ h₁₂ hk4 hk22
  obtain ⟨hc6, hperp⟩ := hP.2.2.2.2 h4
  obtain ⟨χ, hχ⟩ := exists_sign_char hV hc6 hperp
  set b : ℕ := if k = 8 then 2 else if k = 10 then 6 else if k = 12 then 1 else 3
  set ψ : G →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ *
    (detUnit.comp G.subtype) ^ b
  have hψ : ∀ x : G, (ψ x : ℂ) = ((χ x : ℤ) : ℂ) * LinearMap.det (linMap x.1) ^ b := by
    intro x
    simp only [ψ, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.coe_comp,
      Function.comp_apply, Units.val_mul, Units.val_pow_eq_pow_val, Subgroup.coe_subtype,
      coe_detUnit]
    rfl
  -- Values on reflections.
  have hval : ∀ (x : V ≃ₗᵢ[ℂ] V) (hxG : x ∈ G) (hx : IsReflection (linMap x)),
      ∃ ζ : ℂ, IsPrimitiveRoot ζ (orderOf x) ∧ (ψ ⟨x, hxG⟩ : ℂ) = ((χ ⟨x, hxG⟩ : ℤ) : ℂ) * ζ ^ b :=
    fun x hxG hx => by
      obtain ⟨ζ, hζ, hd⟩ := exists_det_of_isReflection hV hx
      exact ⟨ζ, hζ, by rw [hψ, hd]⟩
  -- The root line lies in the orbit of `ℂ e₁` iff its stabilizer has order `4 |Z|`.
  have horb : ∀ (x : V ≃ₗᵢ[ℂ] V) (hxG : x ∈ G) (hx : IsReflection (linMap x)),
      (rootPole hV (le_sup_left (b := scalars) hxG) hx ∈ MulAction.orbit G ℓ₁ ↔
        Nat.card (MulAction.stabilizer G (rootPole hV (le_sup_left (b := scalars) hxG) hx)) =
          4 * z) := fun x hxG hx => by
    constructor
    · intro h
      rw [card_stabilizer_of_mem_orbit h, (stGroup_card hV he₁ he₂ h₁₂ hk4 hk22).2, h4]
    · intro h
      exact hP.2.1 (by omega) _ (by rw [h4]; exact h)
  -- `ψ` is trivial on `G`.
  have hgen : ∀ x : G, ψ x = 1 := by
    refine eq_one_of_closure hV (S := {r | r ∈ modelGroup e₁ e₂ (stType k) ∧
      IsReflection (linMap r) ∧ stLabel k (orderOf r)
        (InOrbit (modelGroup e₁ e₂ (stType k)) (ℂ ∙ e₁) (LinearMap.range (1 - linMap r)))
        (InOrbit (modelGroup e₁ e₂ (stType k)) (ℂ ∙ e₂) (LinearMap.range (1 - linMap r)))})
      ψ ?_
    rintro x ⟨hxH, hx, hlab⟩
    have hxG : x ∈ G := Subgroup.subset_closure ⟨hxH, hx, hlab⟩
    rw [← stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22] at hxH hlab
    have hp : InOrbit (G ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap x)) ↔
        rootPole hV (le_sup_left (b := scalars) hxG) hx ∈ MulAction.orbit G ℓ₁ :=
      inOrbit_iff_mem_orbit hV (ℓ := ℓ₁) (m := rootPole hV (le_sup_left (b := scalars) hxG) hx)
    obtain ⟨ζ, hζ, hv⟩ := hval x hxG hx
    obtain ⟨h1, h2, h3, h4'⟩ := hχ x hxG hx
    obtain ⟨d, hd, hdvd, hdc⟩ := orderOf_dvd_of_mem_modelGroup hV he₁ he₂ h₁₂ hk4 hk22
      (le_sup_left (b := scalars) hxG) hx
    have hle := two_le_orderOf hV hx
    have hpo : ∀ (hpx : InOrbit (G ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap x))),
        orderOf x = 2 ∨ orderOf x = 4 := fun hpx => by
      have := (orderOf_dvd_of_inOrbit hV he₁ he₂ h₁₂ hk4 hk22 (le_sup_left (b := scalars) hxG)
        hx hpx).1
      rw [h4] at this
      have hle4 := Nat.le_of_dvd (by norm_num) this
      clear hP hχ hval horb hψ
      interval_cases h : orderOf x
      · exact Or.inl rfl
      · norm_num at this
      · exact Or.inr rfl
    apply Units.ext
    change (ψ ⟨x, hxG⟩ : ℂ) = 1
    rw [hv]
    have e2 : orderOf x = 2 → ζ = -1 := fun ho => (ho ▸ hζ).eq_neg_one_of_two_right
    have e4 : orderOf x = 4 → ζ ^ 2 = -1 := fun ho =>
      ((ho ▸ hζ).pow_of_dvd (by norm_num) (by norm_num)).eq_neg_one_of_two_right
    have e3 : orderOf x = 3 → ζ ^ 3 = 1 := fun ho => (ho ▸ hζ).pow_eq_one
    rcases hk with rfl | rfl | rfl | rfl <;> simp only [stLabel] at hlab
    · -- `G₈`: labels `p`
      rcases hpo hlab with ho | ho
      · rw [h2 (hp.mp hlab) ho, e2 ho]; norm_num [b]
      · rw [h1 (hp.mp hlab) ho]; simp only [b]; norm_num; rw [e4 ho]; norm_num
    · -- `G₁₀`: labels `p ∨ n = 3`
      rcases hlab with hlab | ho
      · rcases hpo hlab with ho | ho
        · rw [h2 (hp.mp hlab) ho, e2 ho]; norm_num [b]
        · rw [h1 (hp.mp hlab) ho]; simp only [b]; norm_num
          rw [show ζ ^ 6 = (ζ ^ 2) ^ 3 by ring, e4 ho]; norm_num
      · rw [h4' ho]; simp only [b]; norm_num
        rw [show ζ ^ 6 = (ζ ^ 3) ^ 2 by ring, e3 ho]; norm_num
    · -- `G₁₂`: labels `n = 2 ∧ ¬ p`
      obtain ⟨ho, hnp⟩ := hlab
      rw [h3 (fun h => hnp (hp.mpr h)) ho, e2 ho]; norm_num [b]
    · -- `G₁₄`: labels `(n = 2 ∧ ¬ p) ∨ n = 3`
      rcases hlab with ⟨ho, hnp⟩ | ho
      · rw [h3 (fun h => hnp (hp.mpr h)) ho, e2 ho]; norm_num [b]
      · rw [h4' ho]; simp only [b]; norm_num [e3 ho]
  -- The excluded reflection.
  rintro ⟨r, hrG, hr, hro, hℓ, hc⟩
  have hroot : rootPole hV (le_sup_left (b := scalars) hrG) hr = ⟨_, hℓ⟩ := rfl
  obtain ⟨ζ, hζ, hv⟩ := hval r hrG hr
  obtain ⟨h1, h2, h3, -⟩ := hχ r hrG hr
  rw [hro] at hζ
  have hζ1 := hζ.eq_neg_one_of_two_right
  have hone := congrArg Units.val (hgen ⟨r, hrG⟩)
  rw [Units.val_one, hv, hζ1] at hone
  have hor := horb r hrG hr
  rw [hroot] at hor
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show (if (8 : ℕ) = 8 ∨ (8 : ℕ) = 10 then 2 else 4) = 2 by norm_num] at hc
    have hnot : (⟨_, hℓ⟩ : poles G) ∉ MulAction.orbit G ℓ₁ := by
      rw [hor, hc]; intro h; have := Nat.eq_of_mul_eq_mul_right hz h; omega
    rw [h3 hnot hro] at hone; norm_num [b] at hone
  · rw [show (if (10 : ℕ) = 8 ∨ (10 : ℕ) = 10 then 2 else 4) = 2 by norm_num] at hc
    have hnot : (⟨_, hℓ⟩ : poles G) ∉ MulAction.orbit G ℓ₁ := by
      rw [hor, hc]; intro h; have := Nat.eq_of_mul_eq_mul_right hz h; omega
    rw [h3 hnot hro] at hone; norm_num [b] at hone
  · rw [show (if (12 : ℕ) = 8 ∨ (12 : ℕ) = 10 then 2 else 4) = 4 by norm_num] at hc
    have hin : (⟨_, hℓ⟩ : poles G) ∈ MulAction.orbit G ℓ₁ := by
      rw [hor, hc]
    rw [h2 hin hro] at hone; norm_num [b] at hone
  · rw [show (if (14 : ℕ) = 8 ∨ (14 : ℕ) = 10 then 2 else 4) = 4 by norm_num] at hc
    have hin : (⟨_, hℓ⟩ : poles G) ∈ MulAction.orbit G ℓ₁ := by
      rw [hor, hc]
    rw [h2 hin hro] at hone; norm_num [b] at hone

end Exclusions

section Exclusions2

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- **Tetrahedral exclusion by the transfer.** In `G₄` and `G₆` the root lines of the reflections
of order `3` lie in one orbit. -/
theorem not_twoOrbits {k : ℕ} (hk : k = 4 ∨ k = 6) : ¬ TwoOrbits (stGroup k e₁ e₂) := by
  have hk4 : 4 ≤ k := by omega
  have hk22 : k ≤ 22 := by omega
  have h3 : stType k = 3 := by rcases hk with rfl | rfl <;> rfl
  set G := stGroup k e₁ e₂
  have : Finite G := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
  set z := Nat.card (scalars.subgroupOf G)
  set ℓ₁ : poles G := ⟨ℂ ∙ e₁, span_e₁_mem_poles hV he₁ he₂ h₁₂ hk4 hk22⟩
  have hP := stGroup_poles hV he₁ he₂ h₁₂ hk4 hk22
  obtain ⟨hc4, hperp, hcover⟩ := hP.2.2.2.1 h3
  have hn : Nat.card (MulAction.stabilizer G ℓ₁) = 3 * z := by
    rw [(stGroup_card hV he₁ he₂ h₁₂ hk4 hk22).2, h3]
  obtain ⟨Ψ, hΨ3, hΨ⟩ := exists_transfer_char hV hn hc4 hperp he₁ he₂ h₁₂ rfl
  set ψ : G →* ℂˣ := Ψ * (detUnit.comp G.subtype) ^ 2
  have hψ : ∀ x : G, (ψ x : ℂ) = (Ψ x : ℂ) * LinearMap.det (linMap x.1) ^ 2 := by
    intro x
    simp only [ψ, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.coe_comp,
      Function.comp_apply, Units.val_mul, Units.val_pow_eq_pow_val, Subgroup.coe_subtype,
      coe_detUnit]
  have he₂ℓ : ((orthPole hV ℓ₁ : poles G) : Submodule ℂ V) = ℂ ∙ e₂ := by
    change (ℂ ∙ e₁)ᗮ = _; exact orthogonal_span_eq hV he₁ he₂ h₁₂
  have h₂₁ : inner ℂ e₂ e₁ = 0 := inner_eq_zero_symm.mp h₁₂
  -- Values on reflections of order `3` with root line `ℂ e₁` or `ℂ e₂`.
  have hval₀ : ∀ (x : V ≃ₗᵢ[ℂ] V) (hxG : x ∈ G) (hx : IsReflection (linMap x)), orderOf x = 3 →
      (LinearMap.range (1 - linMap x) = ℂ ∙ e₁ → ψ ⟨x, hxG⟩ = 1) ∧
      (LinearMap.range (1 - linMap x) = ℂ ∙ e₂ → ψ ⟨x, hxG⟩ ≠ 1) := by
    intro x hxG hx ho
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · obtain ⟨ζ, hζ, hxe, hfix⟩ := eigen_of_range_eq hx he₁ hl
      rw [ho] at hζ
      have hxe₂ : x e₂ = e₂ := hfix e₂ h₁₂
      have hst : (⟨x, hxG⟩ : G) ∈ MulAction.stabilizer G ℓ₁ := by
        apply Subtype.ext
        change (ℂ ∙ e₁).map (linMap x) = ℂ ∙ e₁
        exact map_span_eigen (by rintro rfl; simp at he₁) hxe
      apply Units.ext
      rw [hψ, hΨ _ hst, det_of_eigen hV he₁ hxe hfix]
      have hr1 : inner ℂ e₁ (x e₁) = ζ := by
        rw [hxe, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁]; simp
      have hr2 : inner ℂ e₂ (x e₂) = 1 := by rw [hxe₂, inner_self_eq_norm_sq_to_K, he₂]; simp
      change (inner ℂ e₁ (x e₁) / inner ℂ e₂ (x e₂)) ^ 4 * ζ ^ 2 = 1
      rw [hr1, hr2, div_one]
      linear_combination (ζ ^ 3 + 1) * hζ.pow_eq_one
    · obtain ⟨ζ, hζ, hxe, hfix⟩ := eigen_of_range_eq hx he₂ hl
      rw [ho] at hζ
      have hxe₁ : x e₁ = e₁ := hfix e₁ h₂₁
      have hst : (⟨x, hxG⟩ : G) ∈ MulAction.stabilizer G ℓ₁ := by
        apply Subtype.ext
        change (ℂ ∙ e₁).map (linMap x) = ℂ ∙ e₁
        exact map_span_eigen (by rintro rfl; simp at he₁) (by rw [hxe₁, one_smul])
      intro h1
      have h1' := congrArg Units.val h1
      rw [hψ, hΨ _ hst, det_of_eigen hV he₂ hxe hfix] at h1'
      have hr1 : inner ℂ e₁ (x e₁) = 1 := by rw [hxe₁, inner_self_eq_norm_sq_to_K, he₁]; simp
      have hr2 : inner ℂ e₂ (x e₂) = ζ := by
        rw [hxe, inner_smul_right, inner_self_eq_norm_sq_to_K, he₂]; simp
      change (inner ℂ e₁ (x e₁) / inner ℂ e₂ (x e₂)) ^ 4 * ζ ^ 2 = (1 : ℂˣ) at h1'
      rw [hr1, hr2, Units.val_one] at h1'
      have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
      have key : (1 / ζ) ^ 4 * ζ ^ 2 * ζ ^ 4 = ζ ^ 2 := by field_simp
      rw [h1', one_mul] at key
      have h' : ζ * (ζ - 1) = 0 := by linear_combination (-1 : ℂ) * key + ζ * hζ.pow_eq_one
      exact hζ.ne_one (by norm_num)
        (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hζ0))
  -- Conjugating the root line into `ℂ e₁` or `ℂ e₂`.
  have hval : ∀ (x : V ≃ₗᵢ[ℂ] V) (hxG : x ∈ G) (hx : IsReflection (linMap x)), orderOf x = 3 →
      (rootPole hV (le_sup_left (b := scalars) hxG) hx ∈ MulAction.orbit G ℓ₁ →
        ψ ⟨x, hxG⟩ = 1) ∧
      (rootPole hV (le_sup_left (b := scalars) hxG) hx ∈ MulAction.orbit G (orthPole hV ℓ₁) →
        ψ ⟨x, hxG⟩ ≠ 1) := by
    intro x hxG hx ho
    have hconj : ∀ g : G, ψ (g⁻¹ * ⟨x, hxG⟩ * g) = ψ ⟨x, hxG⟩ := fun g => by
      rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
    have hroot : ∀ (g : G), LinearMap.range (1 - linMap (g.1⁻¹ * x * g.1)) =
        (LinearMap.range (1 - linMap x)).map (linMap g.1⁻¹) := fun g => by
      have := range_one_sub_conj g.1⁻¹ x
      rwa [inv_inv] at this
    have hx' : ∀ g : G, IsReflection (linMap (g.1⁻¹ * x * g.1)) := fun g => by
      have := isReflection_conj g.1⁻¹ hx; rwa [inv_inv] at this
    have ho' : ∀ g : G, orderOf (g.1⁻¹ * x * g.1) = 3 := fun g => by
      rw [show g.1⁻¹ * x * g.1 = MulAut.conj g.1⁻¹ x by simp [MulAut.conj_apply],
        MulEquiv.orderOf_eq, ho]
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨g, hg⟩ := hm
      have hl : LinearMap.range (1 - linMap (g.1⁻¹ * x * g.1)) = ℂ ∙ e₁ := by
        rw [hroot]
        have := congrArg Subtype.val hg
        change (ℂ ∙ e₁).map (linMap g.1) = LinearMap.range (1 - linMap x) at this
        exact map_inv_of_map_eq this
      have hmem : g.1⁻¹ * x * g.1 ∈ G := G.mul_mem (G.mul_mem (G.inv_mem g.2) hxG) g.2
      rw [← hconj g]
      exact (hval₀ _ hmem (hx' g) (ho' g)).1 hl
    · obtain ⟨g, hg⟩ := hm
      have hl : LinearMap.range (1 - linMap (g.1⁻¹ * x * g.1)) = ℂ ∙ e₂ := by
        rw [hroot]
        have := congrArg Subtype.val hg
        change ((orthPole hV ℓ₁ : poles G) : Submodule ℂ V).map (linMap g.1) =
          LinearMap.range (1 - linMap x) at this
        rw [map_inv_of_map_eq this, he₂ℓ]
      have hmem : g.1⁻¹ * x * g.1 ∈ G := G.mul_mem (G.mul_mem (G.inv_mem g.2) hxG) g.2
      rw [← hconj g]
      exact (hval₀ _ hmem (hx' g) (ho' g)).2 hl
  -- `ψ` is trivial on `G`.
  have hgen : ∀ x : G, ψ x = 1 := by
    refine eq_one_of_closure hV (S := {r | r ∈ modelGroup e₁ e₂ (stType k) ∧
      IsReflection (linMap r) ∧ stLabel k (orderOf r)
        (InOrbit (modelGroup e₁ e₂ (stType k)) (ℂ ∙ e₁) (LinearMap.range (1 - linMap r)))
        (InOrbit (modelGroup e₁ e₂ (stType k)) (ℂ ∙ e₂) (LinearMap.range (1 - linMap r)))})
      ψ ?_
    rintro x ⟨hxH, hx, hlab⟩
    have hxG : x ∈ G := Subgroup.subset_closure ⟨hxH, hx, hlab⟩
    change ψ ⟨x, hxG⟩ = 1
    rw [← stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22] at hxH hlab
    have hp : InOrbit (G ⊔ scalars) (ℂ ∙ e₁) (LinearMap.range (1 - linMap x)) →
        rootPole hV (le_sup_left (b := scalars) hxG) hx ∈ MulAction.orbit G ℓ₁ :=
      (inOrbit_iff_mem_orbit hV (ℓ := ℓ₁) (m := rootPole hV (le_sup_left (b := scalars) hxG) hx)).mp
    have hord2 : orderOf x = 2 → ψ ⟨x, hxG⟩ = 1 := by
      intro ho
      have h2 : Ψ ⟨x, hxG⟩ ^ 2 = 1 := by
        rw [← map_pow]
        have : (⟨x, hxG⟩ : G) ^ 2 = 1 := Subtype.ext (by rw [← ho]; simp [pow_orderOf_eq_one])
        rw [this, map_one]
      have hΨ1 : Ψ ⟨x, hxG⟩ = 1 := by
        calc Ψ ⟨x, hxG⟩ = Ψ ⟨x, hxG⟩ ^ 3 * (Ψ ⟨x, hxG⟩ ^ 2)⁻¹ := by group
          _ = 1 := by rw [hΨ3, h2, inv_one, mul_one]
      obtain ⟨ζ, hζ, hd⟩ := exists_det_of_isReflection hV hx
      rw [ho] at hζ
      apply Units.ext
      rw [hψ, hΨ1, hd, hζ.eq_neg_one_of_two_right]; norm_num
    rcases hk with rfl | rfl <;> simp only [stLabel] at hlab
    · exact (hval x hxG hx hlab.1).1 (hp hlab.2)
    · rcases hlab with ⟨ho, hpx⟩ | ho
      · exact (hval x hxG hx ho).1 (hp hpx)
      · exact hord2 ho
  -- Two orbits of root lines contradict `ψ = 1`.
  rintro ⟨r, hrG, r', hr'G, hr, hr', hro, hr'o, hℓ, hℓ', hnot⟩
  have htype : ∀ (x : V ≃ₗᵢ[ℂ] V) (hxG : x ∈ G) (hx : IsReflection (linMap x)), orderOf x = 3 →
      Nat.card (MulAction.stabilizer G (rootPole hV (le_sup_left (b := scalars) hxG) hx)) =
        3 * z := fun x hxG hx ho => by
    obtain ⟨d, hd, hdvd, hdc⟩ := orderOf_dvd_of_mem_modelGroup hV he₁ he₂ h₁₂ hk4 hk22
      (le_sup_left (b := scalars) hxG) hx
    rw [h3, ho] at *
    rcases hd with rfl | rfl | rfl
    · norm_num at hdvd
    · exact hdc
    · exact hdc
  rcases hcover _ (htype r hrG hr hro) with hm | hm
  · rcases hcover _ (htype r' hr'G hr' hr'o) with hm' | hm'
    · apply hnot
      change rootPole hV (le_sup_left (b := scalars) hr'G) hr' ∈
        MulAction.orbit G (rootPole hV (le_sup_left (b := scalars) hrG) hr)
      rw [MulAction.orbit_eq_iff.mpr hm]; exact hm'
    · exact (hval r' hr'G hr' hr'o).2 hm' (hgen _)
  · exact (hval r hrG hr hro).2 hm (hgen _)

end Exclusions2

section Distinct

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2)

/-- The invariants determine `k`. -/
theorem eq_of_invariants {k k' : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) (hk4' : 4 ≤ k')
    (hk22' : k' ≤ 22) (ht : typeCard (stType k) = typeCard (stType k'))
    (h22 : k ∈ ({6, 7, 9, 11, 12, 13, 14, 15, 17, 19, 21, 22} : Finset ℕ) ↔
      k' ∈ ({6, 7, 9, 11, 12, 13, 14, 15, 17, 19, 21, 22} : Finset ℕ))
    (h33 : k ∈ ({4, 5, 6, 7, 10, 11, 14, 15, 18, 19, 20, 21} : Finset ℕ) ↔
      k' ∈ ({4, 5, 6, 7, 10, 11, 14, 15, 18, 19, 20, 21} : Finset ℕ))
    (h44 : k ∈ ({8, 9, 10, 11} : Finset ℕ) ↔ k' ∈ ({8, 9, 10, 11} : Finset ℕ))
    (h24 : k ∈ ({8, 9, 10, 11, 13, 15} : Finset ℕ) ↔ k' ∈ ({8, 9, 10, 11, 13, 15} : Finset ℕ))
    (h55 : k ∈ ({16, 17, 18, 19} : Finset ℕ) ↔ k' ∈ ({16, 17, 18, 19} : Finset ℕ))
    (hto : (k = 5 ∨ k = 7) ↔ (k' = 5 ∨ k' = 7)) : k = k' := by
  have htk : ∀ n, typeCard (stType n) = if n ≤ 7 then 12 else if n ≤ 15 then 24 else 60 := by
    intro n; unfold stType typeCard; split_ifs <;> omega
  rw [htk, htk] at ht
  have ht' : (k ≤ 7 ↔ k' ≤ 7) ∧ (k ≤ 15 ↔ k' ≤ 15) := by split_ifs at ht <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at h22 h33 h44 h24 h55
  omega

end Distinct

section Injective

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
include hV he₁ he₂ h₁₂

/-- The stabilizer orders of the root lines of `HasRefl` are `2`, `3` or `t`. -/
theorem hasRefl_type {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) {n d : ℕ}
    (h : HasRefl (stGroup k e₁ e₂) n d) :
    (d = 2 ∨ d = 3 ∨ d = stType k) ∧ n ∣ stOrd k ∧ n ∣ d := by
  have : Finite (stGroup k e₁ e₂) := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
  obtain ⟨r, hrG, hr, rfl, hℓ, hc⟩ := h
  obtain ⟨d', hd', hdvd, hc'⟩ := orderOf_dvd_of_mem_modelGroup hV he₁ he₂ h₁₂ hk4 hk22
    (le_sup_left (b := scalars) hrG) hr
  have hz : 0 < Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := Nat.card_pos
  have hdd : d' = d := Nat.eq_of_mul_eq_mul_right hz (hc'.symm.trans hc)
  subst hdd
  exact ⟨hd', orderOf_dvd_stOrd hV he₁ he₂ h₁₂ hk4 hk22 hrG hr, hdvd⟩

/-- **The invariants of `G_k`.** -/
theorem stGroup_invariants {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    (HasRefl (stGroup k e₁ e₂) 2 2 ↔
      k ∈ ({6, 7, 9, 11, 12, 13, 14, 15, 17, 19, 21, 22} : Finset ℕ)) ∧
    (HasRefl (stGroup k e₁ e₂) 3 3 ↔
      k ∈ ({4, 5, 6, 7, 10, 11, 14, 15, 18, 19, 20, 21} : Finset ℕ)) ∧
    (HasRefl (stGroup k e₁ e₂) 4 4 ↔ k ∈ ({8, 9, 10, 11} : Finset ℕ)) ∧
    (HasRefl (stGroup k e₁ e₂) 2 4 ↔ k ∈ ({8, 9, 10, 11, 13, 15} : Finset ℕ)) ∧
    (HasRefl (stGroup k e₁ e₂) 5 5 ↔ k ∈ ({16, 17, 18, 19} : Finset ℕ)) ∧
    (TwoOrbits (stGroup k e₁ e₂) ↔ k = 5 ∨ k = 7) := by
  have hst : ∀ n, stType n = if n ≤ 7 then 3 else if n ≤ 15 then 4 else 5 := fun n => rfl
  have hty := fun {n d : ℕ} (h : HasRefl (stGroup k e₁ e₂) n d) =>
    hasRefl_type hV he₁ he₂ h₁₂ hk4 hk22 h
  refine ⟨⟨fun h => ?_, hasRefl_two_two hV he₁ he₂ h₁₂ hk4 hk22⟩,
    ⟨fun h => ?_, hasRefl_three_three hV he₁ he₂ h₁₂ hk4 hk22⟩,
    ⟨fun h => ?_, fun hk => ?_⟩, ⟨fun h => ?_, hasRefl_two_four hV he₁ he₂ h₁₂ hk4 hk22⟩,
    ⟨fun h => ?_, fun hk => ?_⟩, ⟨fun h => ?_, twoOrbits_of hV he₁ he₂ h₁₂ hk4 hk22⟩⟩
  · -- `(2, 2)`
    obtain ⟨-, hd, -⟩ := hty h
    have h8 : k ≠ 8 := fun e => not_hasRefl_sign hV he₁ he₂ h₁₂ (Or.inl e)
      (by subst e; simpa using h)
    have h10 : k ≠ 10 := fun e => not_hasRefl_sign hV he₁ he₂ h₁₂ (Or.inr (Or.inl e))
      (by subst e; simpa using h)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k <;> simp only [stOrd] at hd <;> first | omega | (norm_num at hd)
  · -- `(3, 3)`
    obtain ⟨-, hd, -⟩ := hty h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k <;> simp only [stOrd] at hd <;> first | omega | (norm_num at hd)
  · -- `(4, 4)`
    obtain ⟨ht, hd, -⟩ := hty h
    rw [hst] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k <;> simp only [stOrd] at hd ht <;> first | omega | (norm_num at hd ht)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have h4 : stType k = 4 := by rw [hst]; split_ifs <;> omega
    have := (hasRefl_r₁ hV he₁ he₂ h₁₂ hk4 hk22 (fun q => by
      rw [h4]; rcases hk with rfl | rfl | rfl | rfl <;> simp [stLabel])).1
    rwa [h4] at this
  · -- `(2, 4)`
    obtain ⟨ht, -, -⟩ := hty h
    rw [hst] at ht
    have h12 : k ≠ 12 := fun e => not_hasRefl_sign hV he₁ he₂ h₁₂ (Or.inr (Or.inr (Or.inl e)))
      (by subst e; simpa using h)
    have h14 : k ≠ 14 := fun e => not_hasRefl_sign hV he₁ he₂ h₁₂ (Or.inr (Or.inr (Or.inr e)))
      (by subst e; simpa using h)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at ht <;> omega
  · -- `(5, 5)`
    obtain ⟨ht, hd, -⟩ := hty h
    rw [hst] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k <;> simp only [stOrd] at hd ht <;> first | omega | (norm_num at hd ht)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have h5 : stType k = 5 := by rw [hst]; split_ifs <;> omega
    have := (hasRefl_r₁ hV he₁ he₂ h₁₂ hk4 hk22 (fun q => by
      rw [h5]; rcases hk with rfl | rfl | rfl | rfl <;> simp [stLabel])).1
    rwa [h5] at this
  · -- two orbits
    have h4 : k ≠ 4 := fun e => not_twoOrbits hV he₁ he₂ h₁₂ (Or.inl e) (e ▸ h)
    have h6 : k ≠ 6 := fun e => not_twoOrbits hV he₁ he₂ h₁₂ (Or.inr e) (e ▸ h)
    by_contra hne
    have h3 : stType k ≠ 3 := by rw [hst]; split_ifs <;> omega
    have : Finite (stGroup k e₁ e₂) := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
    obtain ⟨r, hrG, r', hr'G, hr, hr', hro, hr'o, hℓ, hℓ', hnot⟩ := h
    have htype : ∀ (x : V ≃ₗᵢ[ℂ] V) (hxG : x ∈ stGroup k e₁ e₂) (hx : IsReflection (linMap x)),
        orderOf x = 3 → Nat.card (MulAction.stabilizer (stGroup k e₁ e₂)
          (rootPole hV (le_sup_left (b := scalars) hxG) hx)) =
          3 * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := fun x hxG hx ho => by
      obtain ⟨d, hd, hdvd, hdc⟩ := orderOf_dvd_of_mem_modelGroup hV he₁ he₂ h₁₂ hk4 hk22
        (le_sup_left (b := scalars) hxG) hx
      rw [ho] at hdvd
      rcases hd with rfl | rfl | hd
      · norm_num at hdvd
      · exact hdc
      · rw [hd] at hdvd hdc
        rw [hst] at hdvd h3
        split_ifs at hdvd h3 <;> first | exact absurd rfl h3 | (norm_num at hdvd)
    exact hnot ((stGroup_poles hV he₁ he₂ h₁₂ hk4 hk22).2.2.1 h3 _ _ (htype r hrG hr hro)
      (htype r' hr'G hr' hr'o))

end Injective

/-- **The groups `G₄, …, G₂₂` are pairwise distinct.** If `G_k` and `G_{k'}`, built from possibly
different orthonormal bases, are the same subgroup of the unitary group, then `k = k'`. The proof
compares invariants of the group: the order of `G / Z`, and for which orders `n` and stabilizer
orders `d |Z|` of root lines the group contains reflections. -/
theorem stGroup_injective [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ e₁' e₂' : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) (he₁' : ‖e₁'‖ = 1)
    (he₂' : ‖e₂'‖ = 1) (h₁₂' : inner ℂ e₁' e₂' = 0) {k k' : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    (hk4' : 4 ≤ k') (hk22' : k' ≤ 22) (h : stGroup k e₁ e₂ = stGroup k' e₁' e₂') : k = k' := by
  have c := (stGroup_card hV he₁ he₂ h₁₂ hk4 hk22).1
  have c' := (stGroup_card hV he₁' he₂' h₁₂' hk4' hk22').1
  rw [← h] at c'
  have : Finite (stGroup k e₁ e₂) := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
  have hz : 0 < Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := Nat.card_pos
  have ht : typeCard (stType k) = typeCard (stType k') :=
    Nat.eq_of_mul_eq_mul_right hz (c.symm.trans c')
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := stGroup_invariants hV he₁ he₂ h₁₂ hk4 hk22
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := stGroup_invariants hV he₁' he₂' h₁₂' hk4' hk22'
  rw [← h] at b1 b2 b3 b4 b5 b6
  exact eq_of_invariants hk4 hk22 hk4' hk22' ht (a1.symm.trans b1) (a2.symm.trans b2)
    (a3.symm.trans b3) (a4.symm.trans b4) (a5.symm.trans b5) (a6.symm.trans b6)

/-- **The groups `G₄, …, G₂₂` are not monomial.** They are primitive, whereas `G(m, p, 2)` is
imprimitive. -/
theorem stGroup_ne_monomialGroup [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {k : ℕ} (hk4 : 4 ≤ k)
    (hk22 : k ≤ 22) {ι : Type*} [Fintype ι] (hι : 1 < Fintype.card ι)
    (b : OrthonormalBasis ι ℂ V) (m p : ℕ) : stGroup k e₁ e₂ ≠ monomialGroup b m p := by
  intro h
  apply (stGroup_spec hV he₁ he₂ h₁₂ hk4 hk22).2.1
  rw [h]
  exact Module.End.isImprimitive_iff.mpr ⟨_, isSystemOfImprimitivity_monomialGroup b m p hι⟩

section Conjugation

variable (u : V ≃ₗᵢ[ℂ] V)

theorem conj_mem_reflSet_iff {a : V} {ζ : ℂ} {r : V ≃ₗᵢ[ℂ] V} :
    u * r * u⁻¹ ∈ reflSet (u a) ζ ↔ r ∈ reflSet a ζ := by
  constructor
  · intro h x
    have := h (u x)
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map] at this
    apply u.injective
    rw [this, map_add, map_smul]
  · intro h x
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv]
    rw [h, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, ← u.inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]

theorem conj_mem_scalars_iff {g : V ≃ₗᵢ[ℂ] V} : u * g * u⁻¹ ∈ scalars ↔ g ∈ scalars := by
  constructor
  · intro h
    have := scalars_normal.conj_mem _ h u⁻¹
    rwa [show u⁻¹ * (u * g * u⁻¹) * u⁻¹⁻¹ = g by group] at this
  · intro h; exact scalars_normal.conj_mem _ h u

theorem normRoot_map (e₁ e₂ : V) (c : ℝ) : normRoot (u e₁) (u e₂) c = u (normRoot e₁ e₂ c) := by
  rw [normRoot, normRoot, map_add, map_smul, map_smul]

/-- Conjugation by `u` as an automorphism. -/
theorem map_conj_closure_sup (S : Set (V ≃ₗᵢ[ℂ] V)) :
    (Subgroup.closure S ⊔ scalars).map (MulAut.conj u).toMonoidHom =
      Subgroup.closure ((MulAut.conj u) '' S) ⊔ scalars := by
  rw [Subgroup.map_sup, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact (conj_mem_scalars_iff u).mpr hh
  · intro hg
    refine ⟨u⁻¹ * g * u, (conj_mem_scalars_iff u).mp (by rwa [show u * (u⁻¹ * g * u) * u⁻¹ = g by
      group]), by group⟩

theorem map_conj_modelGroup (e₁ e₂ : V) (t : ℕ) :
    (modelGroup e₁ e₂ t).map (MulAut.conj u).toMonoidHom = modelGroup (u e₁) (u e₂) t := by
  rw [modelGroup, map_conj_closure_sup, modelGroup, normRoot_map]
  congr 2
  ext g
  simp only [Set.mem_image, Set.mem_union, MulAut.conj_apply]
  constructor
  · rintro ⟨r, hr | hr, rfl⟩
    · exact Or.inl ((conj_mem_reflSet_iff u).mpr hr)
    · exact Or.inr ((conj_mem_reflSet_iff u).mpr hr)
  · intro hg
    refine ⟨u⁻¹ * g * u, ?_, by group⟩
    have hg' : u * (u⁻¹ * g * u) * u⁻¹ = g := by group
    rcases hg with hg | hg
    · exact Or.inl ((conj_mem_reflSet_iff u).mp (by rw [hg']; exact hg))
    · exact Or.inr ((conj_mem_reflSet_iff u).mp (by rw [hg']; exact hg))

theorem map_conj_labelGroup (H : Subgroup (V ≃ₗᵢ[ℂ] V)) (e₁ e₂ : V)
    (D : ℕ → Prop → Prop → Prop) :
    (labelGroup H e₁ e₂ D).map (MulAut.conj u).toMonoidHom =
      labelGroup (H.map (MulAut.conj u).toMonoidHom) (u e₁) (u e₂) D := by
  rw [labelGroup, MonoidHom.map_closure, labelGroup]
  congr 1
  -- Orbits are transported.
  have horb : ∀ (ℓ m : Submodule ℂ V), InOrbit (H.map (MulAut.conj u).toMonoidHom)
      (ℓ.map (linMap u)) (m.map (linMap u)) ↔ InOrbit H ℓ m := by
    intro ℓ m
    constructor
    · rintro ⟨h', ⟨h, hh, rfl⟩, he⟩
      refine ⟨h, hh, ?_⟩
      have := congrArg (fun W => W.map (linMap u⁻¹)) he
      rw [← map_linMap_mul, ← map_linMap_mul, ← map_linMap_mul, inv_mul_cancel, map_linMap_one,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
      convert this using 3
      group
    · rintro ⟨h, hh, rfl⟩
      refine ⟨u * h * u⁻¹, ⟨h, hh, rfl⟩, ?_⟩
      rw [← map_linMap_mul, ← map_linMap_mul, show u * h * u⁻¹ * u = u * h by group]
  have hspan : ∀ e : V, ℂ ∙ u e = (ℂ ∙ e).map (linMap u) := fun e => by
    rw [Submodule.map_span, Set.image_singleton, linMap_apply]
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, MulAut.conj_apply, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨r, ⟨hrH, hr, hD⟩, rfl⟩
    refine ⟨⟨r, hrH, rfl⟩, isReflection_conj u hr, ?_⟩
    rw [show u * r * u⁻¹ = MulAut.conj u r from rfl, MulEquiv.orderOf_eq,
      show (MulAut.conj u r : V ≃ₗᵢ[ℂ] V) = u * r * u⁻¹ from rfl, range_one_sub_conj, hspan,
      hspan, horb, horb]
    exact hD
  · rintro ⟨⟨r, hrH, rfl⟩, hr, hD⟩
    refine ⟨r, ⟨hrH, ?_, ?_⟩, rfl⟩
    · have := isReflection_conj u⁻¹ hr
      rwa [show u⁻¹ * (u * r * u⁻¹) * u⁻¹⁻¹ = r by group] at this
    · rw [show u * r * u⁻¹ = MulAut.conj u r from rfl, MulEquiv.orderOf_eq,
        show (MulAut.conj u r : V ≃ₗᵢ[ℂ] V) = u * r * u⁻¹ from rfl, range_one_sub_conj, hspan,
        hspan, horb, horb] at hD
      exact hD

/-- Conjugating `G_k` by `u` gives `G_k` in the basis `u e₁, u e₂`. -/
theorem map_conj_stGroup (k : ℕ) (e₁ e₂ : V) :
    (stGroup k e₁ e₂).map (MulAut.conj u).toMonoidHom = stGroup k (u e₁) (u e₂) := by
  rw [stGroup, map_conj_labelGroup, map_conj_modelGroup, stGroup]

end Conjugation

/-- **The groups `G₄, …, G₂₂` are pairwise non-conjugate** in the unitary group. -/
theorem stGroup_not_conj [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ e₁' e₂' : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) (he₁' : ‖e₁'‖ = 1)
    (he₂' : ‖e₂'‖ = 1) (h₁₂' : inner ℂ e₁' e₂' = 0) {k k' : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    (hk4' : 4 ≤ k') (hk22' : k' ≤ 22) (u : V ≃ₗᵢ[ℂ] V)
    (h : (stGroup k e₁ e₂).map (MulAut.conj u).toMonoidHom = stGroup k' e₁' e₂') : k = k' := by
  rw [map_conj_stGroup] at h
  refine stGroup_injective hV (by simpa using he₁) (by simpa using he₂) ?_ he₁' he₂' h₁₂' hk4
    hk22 hk4' hk22' h
  rw [LinearIsometryEquiv.inner_map_map, h₁₂]

end ComplexReflectionGroup
