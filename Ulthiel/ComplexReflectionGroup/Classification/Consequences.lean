/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Basic
public import Ulthiel.LinearAlgebra.UnitaryGroup.Blichfeldt

/-!
# Consequences of Blichfeldt's theorem

Let `G` be a finite primitive group of unitary transformations of a complex inner product space
`V`. If `dim V ≥ 2`, every reflection in `G` has order `2`, `3`, `4` or `5` [LT, Theorem 8.3].
If `dim V ≥ 3`, we show that every reflection in `G` has order `2` or `3`
[LT, Theorem 8.4 (ii)] and that the product of two reflections of order `2` in `G` has order at
most `5` [LT, Corollary 8.6].

The last two statements rest on one observation. Let `p, q ∈ G` act by `p x = x + α (v, x) v` and
`q x = x + β (w, x) w` for unit vectors `v`, `w` with `(1 + α)(1 + β) = 1`. Then `pq` is the
identity on `{v, w}ᗮ`, which is nonzero since `dim V ≥ 3`, and `pq` has determinant `1` on the
span of `v` and `w`. Its eigenvalues are therefore `1`, `μ` and `μ⁻¹` for some `μ`, where
`μ + μ⁻¹ = T := 2 + α + β + αβ |(v, w)|²` is the trace of `pq` on the plane. If `μ` had order
`N ≥ 6`, a power of `pq` would have the eigenvalues `1` and `exp(± 2πi/N)`, which lie within
distance `1` of `1`; by Blichfeldt's theorem this power is central, hence the identity, which is
absurd (`UnitaryGroup.orderOf_le_five`). So `pq` has order at most `5`, and `T` is a root of
`tracePoly y = (y - 2)(y + 2)(y + 1) y (y² + y - 1)`.

These results start the case of primitive groups of rank at least `3` in the classification of
Shephard and Todd: the bound on products shows that the root lines form a `k`-system with `k ≤ 5`
(`exists_isKSystem_rootLines`), and the trace argument is used again for reflections of order `3`
(`TernarySystems`).

## Comparison with the literature

[LT] prove Theorem 8.4 (ii) using the classification of primitive reflection groups of rank `2`
(Chapter 6), and Corollary 8.6 using Theorem 8.5, which rests on the classification of imprimitive
reflection groups (Theorem 2.14). The argument above avoids both. It is the trace computation in
the proof of [LT, Lemma 7.7], combined with Blichfeldt's theorem.

[LT] state Corollary 8.6 as: the lines spanned by the roots of the reflections form an `m`-system
for some `m ≤ 5` [LT, Definition 7.6]. We prove the bound on the orders of products of two
reflections, `orderOf_mul_le_five_of_orderOf_eq_two`, which is condition (ii) of that definition.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

/-- The polynomial `(y - 2)(y + 2)(y + 1) y (y² + y - 1)`. Its roots are the numbers `μ + μ⁻¹`
for the complex roots of unity `μ` of order at most `5`. -/
def tracePoly {R : Type*} [CommRing R] (y : R) : R :=
  (y - 2) * (y + 2) * (y + 1) * y * (y ^ 2 + y - 1)

theorem ofReal_tracePoly (y : ℝ) : ((tracePoly y : ℝ) : ℂ) = tracePoly (y : ℂ) := by
  simp only [tracePoly]; push_cast; ring

/-- If `μ ^ n = 1` with `1 ≤ n ≤ 5`, then `μ + μ⁻¹` is a root of `tracePoly`. -/
theorem tracePoly_add_inv_eq_zero {μ : ℂ} {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) (h : μ ^ n = 1) :
    tracePoly (μ + μ⁻¹) = 0 := by
  have hμ : μ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at h; exact zero_ne_one h
  have key : tracePoly (μ + μ⁻¹) * μ ^ 6 = (μ - 1) ^ 2 * (μ + 1) ^ 2 * (μ ^ 2 + μ + 1) *
      (μ ^ 2 + 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) := by
    simp only [tracePoly]; field_simp; ring
  have hz : (μ - 1) ^ 2 * (μ + 1) ^ 2 * (μ ^ 2 + μ + 1) * (μ ^ 2 + 1) *
      (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) = 0 := by
    interval_cases n
    · linear_combination
        (μ - 1) * (μ + 1) ^ 2 * (μ ^ 2 + μ + 1) * (μ ^ 2 + 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) * h
    · linear_combination
        (μ - 1) * (μ + 1) * (μ ^ 2 + μ + 1) * (μ ^ 2 + 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) * h
    · linear_combination
        (μ - 1) * (μ + 1) ^ 2 * (μ ^ 2 + 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) * h
    · linear_combination
        (μ - 1) * (μ + 1) * (μ ^ 2 + μ + 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) * h
    · linear_combination (μ - 1) * (μ + 1) ^ 2 * (μ ^ 2 + μ + 1) * (μ ^ 2 + 1) * h
  rw [hz] at key
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 6 hμ)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- [LT, Theorem 8.3] In a finite primitive group of unitary transformations of a space of
dimension at least `2`, every reflection has order `2`, `3`, `4` or `5`. -/
theorem orderOf_isReflection {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 1 < finrank ℂ V)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsReflection (linMap r)) :
    2 ≤ orderOf r ∧ orderOf r ≤ 5 := by
  obtain ⟨a, ha, ζ, hζ1, hra, hfix⟩ := exists_root r hr
  have hpow := pow_apply_of_root r ha hra hfix
  have haa : inner ℂ a a = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hfin : IsOfFinOrder r := G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨r, hrG⟩ : G))
  set m := orderOf r with hm
  have hm0 : 0 < m := hfin.orderOf_pos
  have hζprim : IsPrimitiveRoot ζ m := isPrimitiveRoot_of_root r ha hra hfix
  have hm1 : m ≠ 1 := fun h => hζ1 (IsPrimitiveRoot.one_right_iff.mp (h ▸ hζprim))
  refine ⟨by omega, ?_⟩
  by_contra! hm6
  have : NeZero m := ⟨hm0.ne'⟩
  set e : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have heprim : IsPrimitiveRoot e m := Complex.isPrimitiveRoot_exp m hm0.ne'
  obtain ⟨j, -, hj⟩ := hζprim.eq_pow_of_pow_eq_one heprim.pow_eq_one
  -- The eigenvalues of `r ^ j` are `1` and `e`, both within distance `1` of `1`.
  have he : ‖e - 1‖ ≤ 1 := norm_exp_two_pi_I_div_sub_one_le hm6
  have heig : ∀ μ, (linMap (r ^ j)).HasEigenvalue μ → ‖μ - 1‖ ≤ 1 := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have e₁ := mem_eigenspace_iff.mp hv.1
    simp only [linMap_apply, hpow, hj] at e₁
    by_cases hav : inner ℂ a v = 0
    · rw [hav, mul_zero, zero_smul, add_zero] at e₁
      have : (1 - μ) • v = 0 := by rw [sub_smul, one_smul, ← e₁, sub_self]
      rw [smul_eq_zero, sub_eq_zero] at this
      rw [← this.resolve_right hv.2, sub_self, norm_zero]
      exact zero_le_one
    · have e₂ := congrArg (inner ℂ a) e₁
      rw [inner_add_right, inner_smul_right, inner_smul_right, haa, mul_one] at e₂
      have : (e - μ) * inner ℂ a v = 0 := by linear_combination e₂
      rw [(sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hav)).symm]
      exact he
  -- `r ^ j` has the eigenvalue `1` on the orthogonal complement of `a`.
  have hc : (linMap (r ^ j)).HasEigenvalue 1 := by
    have hne : (ℂ ∙ a)ᗮ ≠ ⊥ := by
      intro h
      have := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ a)
      rw [h, finrank_bot, add_zero, finrank_span_singleton ha0] at this
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hav : inner ℂ a v = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)
    refine hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [mem_eigenspace_iff, linMap_apply, hpow, hav, mul_zero, zero_smul, add_zero, one_smul]
  have hcent := blichfeldt hG (G.pow_mem hrG j) hc heig
  have hscal := apply_eq_smul_of_commute hG hcent hc a
  rw [hpow, hj, haa, mul_one, one_smul, add_eq_left, smul_eq_zero] at hscal
  exact heprim.ne_one (by omega) (sub_eq_zero.mp (hscal.resolve_right ha0))

section TwoReflections

variable {p q : V ≃ₗᵢ[ℂ] V} {v w : V} {α β : ℂ}

omit [FiniteDimensional ℂ V] in
/-- Let `p x = x + α (v, x) v` and `q x = x + β (w, x) w` for unit vectors `v`, `w`, where
`(1 + α)(1 + β) = 1`. Every eigenvalue `μ ≠ 1` of `pq` is a root of `μ² - Tμ + 1` with
`T = 2 + α + β + αβ (v, w)(w, v)`. -/
theorem sq_sub_mul_add_one_eq_zero (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hαβ : (1 + α) * (1 + β) = 1) (hp : ∀ x, p x = x + (α * inner ℂ v x) • v)
    (hq : ∀ x, q x = x + (β * inner ℂ w x) • w) {μ : ℂ} (hμ : (linMap (p * q)).HasEigenvalue μ)
    (hμ1 : μ ≠ 1) :
    μ ^ 2 - (2 + α + β + α * β * (inner ℂ v w * inner ℂ w v)) * μ + 1 = 0 := by
  obtain ⟨e, he⟩ := hμ.exists_hasEigenvector
  have h := mem_eigenspace_iff.mp he.1
  have hvv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hww : inner ℂ w w = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  simp only [linMap_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply, hp, hq,
    inner_add_right, inner_smul_right] at h
  have h1 := congrArg (inner ℂ v) h
  have h2 := congrArg (inner ℂ w) h
  simp only [inner_add_right, inner_smul_right, hvv, hww] at h1 h2
  set X := inner ℂ v e
  set Y := inner ℂ w e
  set c := inner ℂ v w
  set d := inner ℂ w v
  set D := μ ^ 2 - (2 + α + β + α * β * (c * d)) * μ + 1
  have hX : D * X = 0 := by
    linear_combination -(μ - 1 - β - α * β * c * d) * h1 - (α * β + β) * c * h2 - X * hαβ
  have hY : D * Y = 0 := by
    linear_combination -α * d * h1 - (μ - 1 - α) * h2 - Y * hαβ
  by_contra hD
  have hX0 := (mul_eq_zero.mp hX).resolve_left hD
  have hY0 := (mul_eq_zero.mp hY).resolve_left hD
  rw [hX0, hY0] at h
  simp only [mul_zero, zero_mul, zero_smul, add_zero] at h
  have : (1 - μ) • e = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact hμ1 (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right he.2)).symm

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]

/-- In the situation of `sq_sub_mul_add_one_eq_zero`, if `p, q` lie in a finite primitive group
and `dim V ≥ 3`, then `pq` has the eigenvalue `1`. -/
theorem hasEigenvalue_one_mul (hV : 3 ≤ finrank ℂ V) (hp : ∀ x, p x = x + (α * inner ℂ v x) • v)
    (hq : ∀ x, q x = x + (β * inner ℂ w x) • w) : (linMap (p * q)).HasEigenvalue 1 := by
  set P := span ℂ (Set.range ![v, w])
  have hne : Pᗮ ≠ ⊥ := by
    intro h
    have := Submodule.finrank_add_finrank_orthogonal P
    rw [h, finrank_bot, add_zero] at this
    have := finrank_range_le_card (R := ℂ) ![v, w]
    rw [Fintype.card_fin] at this
    change finrank ℂ P ≤ 2 at this
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hvP : v ∈ P := subset_span (Set.mem_range.mpr ⟨0, rfl⟩)
  have hwP : w ∈ P := subset_span (Set.mem_range.mpr ⟨1, rfl⟩)
  have hvx : inner ℂ v x = 0 := Submodule.inner_right_of_mem_orthogonal hvP hx
  have hwx : inner ℂ w x = 0 := Submodule.inner_right_of_mem_orthogonal hwP hx
  refine hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hx0⟩
  rw [mem_eigenspace_iff, linMap_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply, hq,
    hwx, mul_zero, zero_smul, add_zero, hp, hvx, mul_zero, zero_smul, add_zero, one_smul]

/-- In the situation of `sq_sub_mul_add_one_eq_zero`, if `p, q` lie in a finite primitive group
and `dim V ≥ 3`, then `pq` has order at most `5`. -/
theorem orderOf_mul_le_five (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 3 ≤ finrank ℂ V) (hpG : p ∈ G) (hqG : q ∈ G) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hαβ : (1 + α) * (1 + β) = 1) (hp : ∀ x, p x = x + (α * inner ℂ v x) • v)
    (hq : ∀ x, q x = x + (β * inner ℂ w x) • w) : orderOf (p * q) ≤ 5 := by
  have hpq := G.mul_mem hpG hqG
  have hfin : IsOfFinOrder (p * q) :=
    G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨p * q, hpq⟩ : G))
  by_cases hall : ∀ ν, (linMap (p * q)).HasEigenvalue ν → ν = 1
  · rw [eq_one_of_hasEigenvalue hfin hall, orderOf_one]; norm_num
  push Not at hall
  obtain ⟨μ, hμ, hμ1⟩ := hall
  refine orderOf_le_five hG hpq (hasEigenvalue_one_mul hV hp hq) hμ fun ρ hρ => ?_
  by_cases hρ1 : ρ = 1
  · exact Or.inl hρ1
  right
  have e1 := sq_sub_mul_add_one_eq_zero hv hw hαβ hp hq hμ hμ1
  have e2 := sq_sub_mul_add_one_eq_zero hv hw hαβ hp hq hρ hρ1
  have : (ρ - μ) * (ρ * μ - 1) = 0 := by linear_combination μ * e2 - ρ * e1
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h))

/-- In the situation of `sq_sub_mul_add_one_eq_zero`, suppose that `p, q` lie in a finite
primitive group, `dim V ≥ 3`, `α ≠ 0` and `(v, w)(w, v) ≠ 1`. Then the trace
`T = 2 + α + β + αβ (v, w)(w, v)` of `pq` on the span of `v` and `w` is a root of `tracePoly`. -/
theorem tracePoly_eq_zero (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 3 ≤ finrank ℂ V) (hpG : p ∈ G) (hqG : q ∈ G) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hαβ : (1 + α) * (1 + β) = 1) (hp : ∀ x, p x = x + (α * inner ℂ v x) • v)
    (hq : ∀ x, q x = x + (β * inner ℂ w x) • w) (hα : α ≠ 0)
    (hk : inner ℂ v w * inner ℂ w v ≠ 1) :
    tracePoly (2 + α + β + α * β * (inner ℂ v w * inner ℂ w v)) = 0 := by
  have hpq := G.mul_mem hpG hqG
  have hfin : IsOfFinOrder (p * q) :=
    G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨p * q, hpq⟩ : G))
  have hvv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  -- `pq` is not the identity, since it moves `v`.
  have hne : p * q ≠ 1 := by
    intro h1
    have h := congrArg (fun f : V ≃ₗᵢ[ℂ] V => inner ℂ v (f v)) h1
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hp, hq, inner_add_right,
      inner_smul_right, hvv, LinearIsometryEquiv.coe_one, id] at h
    apply hk
    have : α * (1 - inner ℂ v w * inner ℂ w v) = 0 := by
      linear_combination h - inner ℂ v w * inner ℂ w v * hαβ
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα)).symm
  have hall : ∃ μ, (linMap (p * q)).HasEigenvalue μ ∧ μ ≠ 1 := by
    by_contra! h
    exact hne (eq_one_of_hasEigenvalue hfin h)
  obtain ⟨μ, hμ, hμ1⟩ := hall
  have e1 := sq_sub_mul_add_one_eq_zero hv hw hαβ hp hq hμ hμ1
  have hμ0 : μ ≠ 0 := by rintro rfl; norm_num at e1
  have hT : 2 + α + β + α * β * (inner ℂ v w * inner ℂ w v) = μ + μ⁻¹ := by
    field_simp; linear_combination -e1
  rw [hT]
  have hord := orderOf_mul_le_five hG hV hpG hqG hv hw hαβ hp hq
  exact tracePoly_add_inv_eq_zero hfin.orderOf_pos hord
    (pow_orderOf_eq_one_of_hasEigenvalue _ hμ)

end TwoReflections

/-- If `0 < x < 1`, then `2x` and `4x - 2` are not both roots of `tracePoly`. -/
theorem not_tracePoly_eq_zero_four {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hA : tracePoly (2 * x) = 0) (hB : tracePoly (4 * x - 2) = 0) : False := by
  simp only [tracePoly] at hA hB
  have hq : (2 * x) ^ 2 + 2 * x - 1 = 0 := by
    refine (mul_eq_zero.mp hA).resolve_left ?_
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> intro h <;> linarith
  simp only [mul_eq_zero] at hB
  rcases hB with (((hB | hB) | hB) | hB) | hB
  · linarith
  · linarith
  · have : x = 1 / 4 := by linarith
    subst this; norm_num at hq
  · have : x = 1 / 2 := by linarith
    subst this; norm_num at hq
  · have : x = 1 / 4 := by nlinarith
    subst this; norm_num at hq

/-- If `s > 0`, `s² + s = 1` and `0 < x < 1`, then `s + (2 - s) x` is not a root of
`tracePoly`. -/
theorem tracePoly_ne_zero_five {s x : ℝ} (hs : 0 < s) (hs2 : s ^ 2 + s - 1 = 0) (h0 : 0 < x)
    (h1 : x < 1) : tracePoly (s + (2 - s) * x) ≠ 0 := by
  have hs1 : s < 1 := by nlinarith
  set T := s + (2 - s) * x
  have hT0 : s < T := by nlinarith
  have hT2 : T < 2 := by nlinarith
  simp only [tracePoly]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;> nlinarith

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]

/-- [LT, Theorem 8.4 (ii)] In a finite primitive group of unitary transformations of a space of
dimension at least `3`, every reflection has order `2` or `3`. -/
theorem orderOf_isReflection_le_three (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 3 ≤ finrank ℂ V) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsReflection (linMap r)) :
    2 ≤ orderOf r ∧ orderOf r ≤ 3 := by
  obtain ⟨h2, h5⟩ := orderOf_isReflection hG (by omega) hrG hr
  refine ⟨h2, ?_⟩
  by_contra! h4
  obtain ⟨a, ha, ζ, -, hra, hfix⟩ := exists_root r hr
  have hζ := isPrimitiveRoot_of_root r ha hra hfix
  set m := orderOf r
  obtain ⟨g, hg, hc0, hc1⟩ := exists_inner_ne_zero_norm_lt_one hG (by omega) ha
  have hga : ‖g a‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ha]
  set c := inner ℂ a (g a)
  -- `x = |c|²` lies strictly between `0` and `1`.
  set x : ℝ := ‖c‖ ^ 2
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    have := norm_nonneg c
    simp only [x]; nlinarith
  have hk : c * inner ℂ (g a) a = (x : ℂ) := by
    rw [← inner_conj_symm (g a) a, RCLike.mul_conj]; simp only [x]; push_cast; rfl
  have hkne : c * inner ℂ (g a) a ≠ 1 := by
    rw [hk]; exact_mod_cast hx1.ne
  -- For `0 < i < m`, apply `tracePoly_eq_zero` to `r ^ i` and `(g r g⁻¹) ^ (m - i)`.
  have key : ∀ i, 0 < i → i < m → tracePoly (2 + (ζ ^ i - 1) + (ζ ^ (m - i) - 1) +
      (ζ ^ i - 1) * (ζ ^ (m - i) - 1) * (x : ℂ)) = 0 := by
    intro i hi0 him
    rw [← hk]
    refine tracePoly_eq_zero hG hV (G.pow_mem hrG i)
      (G.pow_mem (G.mul_mem (G.mul_mem hg hrG) (G.inv_mem hg)) (m - i)) ha hga ?_
      (pow_apply_of_root r ha hra hfix i) (conj_pow_apply_of_root r g ha hra hfix (m - i))
      (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hi0.ne' him)) hkne
    rw [add_sub_cancel, add_sub_cancel, ← pow_add, Nat.add_sub_cancel' him.le, hζ.pow_eq_one]
  have hm : m = 4 ∨ m = 5 := by omega
  rcases hm with hm | hm
  · -- `m = 4`: then `ζ² = -1`, and the traces for `i = 1, 2` are `2x` and `4x - 2`.
    rw [hm] at hζ key
    have hζ2 : ζ ^ 2 = -1 := by
      have h4 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hζ.pow_eq_one
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt
          (by norm_num) (by norm_num))))
    have k1 := key 1 (by norm_num) (by norm_num)
    have k2 := key 2 (by norm_num) (by norm_num)
    norm_num at k1 k2
    rw [show 2 + (ζ - 1) + (ζ ^ 3 - 1) + (ζ - 1) * (ζ ^ 3 - 1) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by
      push_cast; linear_combination (ζ + (x : ℂ) * (ζ ^ 2 - ζ - 1)) * hζ2,
      ← ofReal_tracePoly] at k1
    rw [show 2 + (ζ ^ 2 - 1) + (ζ ^ 2 - 1) + (ζ ^ 2 - 1) * (ζ ^ 2 - 1) * (x : ℂ) =
      ((4 * x - 2 : ℝ) : ℂ) by
      push_cast; linear_combination (2 + (ζ ^ 2 - 3) * (x : ℂ)) * hζ2,
      ← ofReal_tracePoly] at k2
    exact not_tracePoly_eq_zero_four hx0 hx1 (by exact_mod_cast k1) (by exact_mod_cast k2)
  · -- `m = 5`: one of `s₁ = ζ + ζ⁴` and `s₂ = ζ² + ζ³` equals `(√5 - 1)/2`.
    rw [hm] at hζ key
    have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
      have := hζ.geom_sum_eq_zero (by norm_num)
      simpa [Finset.sum_range_succ, add_assoc] using this
    have h5 := hζ.pow_eq_one
    set r₀ : ℝ := (Real.sqrt 5 - 1) / 2
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hr0 : 0 < r₀ := by
      have : 1 < Real.sqrt 5 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simp only [r₀]; linarith
    have hr2 : r₀ ^ 2 + r₀ - 1 = 0 := by simp only [r₀]; nlinarith
    -- The trace for exponent `i` is `s + (2 - s) x` with `s = ζ ^ i + ζ ^ (5 - i)`.
    have hT : ∀ i, 0 < i → i < 5 → ζ ^ i + ζ ^ (5 - i) = (r₀ : ℂ) → False := by
      intro i hi0 hi5 hs
      have k := key i hi0 hi5
      have hprod : ζ ^ i * ζ ^ (5 - i) = 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hi5.le, h5]
      rw [show 2 + (ζ ^ i - 1) + (ζ ^ (5 - i) - 1) + (ζ ^ i - 1) * (ζ ^ (5 - i) - 1) * (x : ℂ) =
        ((r₀ + (2 - r₀) * x : ℝ) : ℂ) by
        push_cast; linear_combination (1 - (x : ℂ)) * hs + (x : ℂ) * hprod,
        ← ofReal_tracePoly] at k
      exact tracePoly_ne_zero_five hr0 hr2 hx0 hx1 (by exact_mod_cast k)
    have hs1 : (ζ + ζ ^ 4 - r₀) * (ζ + ζ ^ 4 + 1 + r₀) = 0 := by
      have hr2' : (r₀ : ℂ) ^ 2 + r₀ - 1 = 0 := by exact_mod_cast hr2
      linear_combination hsum + (ζ ^ 3 + 2) * h5 - hr2'
    rcases mul_eq_zero.mp hs1 with h | h
    · exact hT 1 (by norm_num) (by norm_num) (by norm_num; linear_combination h)
    · exact hT 2 (by norm_num) (by norm_num) (by norm_num; linear_combination -h + hsum)

/-- [LT, Theorems 8.3 and 8.4 (ii)] If `dim V ≥ 3` and the finite primitive group `G` contains no
reflection of order `3`, then every reflection in `G` has order `2`. -/
theorem orderOf_isReflection_eq_two (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 3 ≤ finrank ℂ V) (h3 : ∀ r ∈ G, IsReflection (linMap r) → orderOf r ≠ 3)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsReflection (linMap r)) : orderOf r = 2 := by
  have := orderOf_isReflection_le_three hG hV hrG hr
  have := h3 r hrG hr
  omega

omit [FiniteDimensional ℂ V] in
/-- A unitary reflection of order `2` with unit root `a` acts by `x ↦ x - 2 (a, x) a`. -/
theorem apply_of_orderOf_eq_two {r : V ≃ₗᵢ[ℂ] V} (hr : IsReflection (linMap r))
    (hr2 : orderOf r = 2) : ∃ a : V, ‖a‖ = 1 ∧ ∀ x, r x = x + ((-1 - 1) * inner ℂ a x) • a := by
  obtain ⟨a, ha, ζ, -, hra, hfix⟩ := exists_root r hr
  have hζ := isPrimitiveRoot_of_root r ha hra hfix
  rw [hr2] at hζ
  refine ⟨a, ha, fun x => ?_⟩
  have := pow_apply_of_root r ha hra hfix 1 x
  rwa [pow_one, pow_one, hζ.eq_neg_one_of_two_right] at this

/-- [LT, Corollary 8.6, condition (ii) of Definition 7.6] In a finite primitive group of unitary
transformations of a space of dimension at least `3`, the product of two reflections of order `2`
has order at most `5`. -/
theorem orderOf_mul_le_five_of_orderOf_eq_two
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 3 ≤ finrank ℂ V)
    {r s : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hsG : s ∈ G) (hr : IsReflection (linMap r))
    (hs : IsReflection (linMap s)) (hr2 : orderOf r = 2) (hs2 : orderOf s = 2) :
    orderOf (r * s) ≤ 5 := by
  obtain ⟨a, ha, hra⟩ := apply_of_orderOf_eq_two hr hr2
  obtain ⟨b, hb, hsb⟩ := apply_of_orderOf_eq_two hs hs2
  exact orderOf_mul_le_five hG hV hrG hsG ha hb (by norm_num) hra hsb

end ComplexReflectionGroup
