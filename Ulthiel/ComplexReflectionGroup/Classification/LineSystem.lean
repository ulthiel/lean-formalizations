/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Consequences
public import Ulthiel.ComplexReflectionGroup.Classification.Imprimitive
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Line systems

A *line system* is a set of lines through the origin of `V` [LT, Definition 7.1]. For a line
`ℓ`, let `r_ℓ` be the reflection of order two that fixes `ℓᗮ` pointwise; for a unit vector `a`
spanning `ℓ`, `r_ℓ v = v - 2 (a, v) a`. A line system `L` is *star-closed* if `r_ℓ m ∈ L` for all
`ℓ, m ∈ L` [LT, Definition 7.4], and it is a *`k`-system* if moreover the products `r_ℓ r_m`
have order at most `k`, with equality for some pair [LT, Definition 7.6].

We show:

* the order of `r_a r_b`, for unit vectors `a`, `b` with `r_a r_b` of finite order, determines
  `|(a, b)|` for orders `2`, …, `5` [LT, Lemma 7.7];
* the lines spanned by the roots of a finite unitary reflection group whose reflections have
  order two form a star-closed line system whose reflections generate the group
  [LT, Theorem 7.9].

The file also contains the notions for the classification of line systems by extensions:
decomposable systems, star-closures and simple extensions [LT, Definitions 7.8, 7.11, 7.12,
Theorems 7.10, 7.13], the systems `D_n^{(m)}` of the groups `G(m, m, n)` [LT, §7.5], and the
coordinates of [LT, Lemma 7.16].

By [LT, Theorem 7.9, Corollary 8.6], a primitive unitary reflection group of rank at least `3`
without reflections of order `3` is the group `W(L)` of the `k`-system `L` of its root lines,
`k ≤ 5` (`exists_isKSystem_rootLines`, `lineReflectionGroup_rootLines`). The classification of these
`k`-systems is the main step of the classification of Shephard and Todd in rank at least `3`.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The reflection of order two in the hyperplane orthogonal to the line `ℓ`
([LT, §7.3]): it fixes `ℓᗮ` pointwise and acts as `-1` on `ℓ`. -/
noncomputable def lineReflection (ℓ : Submodule ℂ V) : V ≃ₗᵢ[ℂ] V := ℓᗮ.reflection

/-- `r_ℓ x = x - 2 P_ℓ x`. -/
theorem lineReflection_apply (ℓ : Submodule ℂ V) (x : V) :
    lineReflection ℓ x = x - (2 : ℂ) • ℓ.starProjection x := by
  rw [lineReflection, reflection_orthogonal_apply, reflection_apply, two_smul, two_smul]
  abel

theorem lineReflection_apply_of_eq_span {ℓ : Submodule ℂ V} {a : V} (ha : ‖a‖ = 1)
    (hℓ : ℓ = ℂ ∙ a) (x : V) : lineReflection ℓ x = x - (2 * inner ℂ a x) • a := by
  subst hℓ
  rw [lineReflection, reflection_orthogonal_apply, reflection_apply,
    Submodule.starProjection_singleton, ha]
  simp only [one_pow, RCLike.ofReal_one, div_one]
  rw [mul_smul, two_smul, two_smul]
  abel

section RootsOfUnity

/-- A root of unity `μ` has order `2` if and only if `μ + μ⁻¹ = -2`. -/
theorem orderOf_eq_two_iff_add_inv {μ : ℂ} (hμ : μ ≠ 0) : orderOf μ = 2 ↔ μ + μ⁻¹ = -2 := by
  constructor
  · intro h
    have h2 : μ ^ 2 = 1 := h ▸ pow_orderOf_eq_one μ
    have h1 : μ ≠ 1 := by rintro rfl; rw [orderOf_one] at h; exact absurd h (by norm_num)
    have : (μ - 1) * (μ + 1) = 0 := by linear_combination h2
    have hm : μ = -1 := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1))
    rw [hm]; norm_num
  · intro h
    have : (μ + 1) ^ 2 = 0 := by field_simp at h; linear_combination h
    have hm : μ = -1 := eq_neg_of_add_eq_zero_left (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
    rw [hm]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by norm_num) (by norm_num)

/-- A root of unity `μ` has order `3` if and only if `μ + μ⁻¹ = -1`. -/
theorem orderOf_eq_three_iff_add_inv {μ : ℂ} (hμ : μ ≠ 0) : orderOf μ = 3 ↔ μ + μ⁻¹ = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · intro h
    have h3 : μ ^ 3 = 1 := h ▸ pow_orderOf_eq_one μ
    have h1 : μ ≠ 1 := by rintro rfl; rw [orderOf_one] at h; exact absurd h (by norm_num)
    have : (μ - 1) * (μ ^ 2 + μ + 1) = 0 := by linear_combination h3
    have hq := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)
    field_simp; linear_combination hq
  · intro h
    have hq : μ ^ 2 + μ + 1 = 0 := by field_simp at h; linear_combination h
    refine orderOf_eq_prime (by linear_combination (μ - 1) * hq) ?_
    rintro rfl; norm_num at hq

/-- A root of unity `μ` has order `4` if and only if `μ + μ⁻¹ = 0`. -/
theorem orderOf_eq_four_iff_add_inv {μ : ℂ} (hμ : μ ≠ 0) : orderOf μ = 4 ↔ μ + μ⁻¹ = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro h
    have h4 : μ ^ 4 = 1 := h ▸ pow_orderOf_eq_one μ
    have h2 : μ ^ 2 ≠ 1 := fun h2 => by
      have := orderOf_dvd_of_pow_eq_one h2; rw [h] at this; norm_num at this
    have : (μ ^ 2 - 1) * (μ ^ 2 + 1) = 0 := by linear_combination h4
    have hq := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h2)
    field_simp; linear_combination hq
  · intro h
    have hq : μ ^ 2 = -1 := by field_simp at h; linear_combination h
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := μ) (by rw [pow_one, hq]; norm_num)
      (by rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hq]; norm_num)
    simpa using this

/-- A root of unity `μ` has order `5` if and only if `T = μ + μ⁻¹` satisfies `T² + T - 1 = 0`. -/
theorem orderOf_eq_five_iff_add_inv {μ : ℂ} (hμ : μ ≠ 0) :
    orderOf μ = 5 ↔ (μ + μ⁻¹) ^ 2 + (μ + μ⁻¹) - 1 = 0 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  constructor
  · intro h
    have h5 : μ ^ 5 = 1 := h ▸ pow_orderOf_eq_one μ
    have h1 : μ ≠ 1 := by rintro rfl; rw [orderOf_one] at h; exact absurd h (by norm_num)
    have : (μ - 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) = 0 := by linear_combination h5
    have hq := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)
    field_simp; linear_combination hq
  · intro h
    have hq : μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1 = 0 := by field_simp at h; linear_combination h
    refine orderOf_eq_prime (by linear_combination (μ - 1) * hq) ?_
    rintro rfl; norm_num at hq

end RootsOfUnity

section TwoReflections

variable {p q : V ≃ₗᵢ[ℂ] V} {v w : V} {α β : ℂ}

omit [FiniteDimensional ℂ V] in
/-- In the situation of `sq_sub_mul_add_one_eq_zero`, if `pq = 1` and `α ≠ 0`, then
`(v, w)(w, v) = 1`. -/
theorem inner_mul_inner_eq_one_of_mul_eq_one (hv : ‖v‖ = 1) (hαβ : (1 + α) * (1 + β) = 1)
    (hp : ∀ x, p x = x + (α * inner ℂ v x) • v) (hq : ∀ x, q x = x + (β * inner ℂ w x) • w)
    (hα : α ≠ 0) (h1 : p * q = 1) : inner ℂ v w * inner ℂ w v = 1 := by
  have hvv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have h := congrArg (fun f : V ≃ₗᵢ[ℂ] V => inner ℂ v (f v)) h1
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hp, hq, inner_add_right,
    inner_smul_right, hvv, LinearIsometryEquiv.coe_one, id] at h
  have : α * (1 - inner ℂ v w * inner ℂ w v) = 0 := by
    linear_combination h - inner ℂ v w * inner ℂ w v * hαβ
  exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα)).symm

/-- In the situation of `sq_sub_mul_add_one_eq_zero`, if `pq ≠ 1` has finite order, then `pq`
has an eigenvalue `μ` with `μ + μ⁻¹ = T` and `orderOf (p * q) = orderOf μ`. -/
theorem exists_eigenvalue_orderOf_eq (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hαβ : (1 + α) * (1 + β) = 1) (hp : ∀ x, p x = x + (α * inner ℂ v x) • v)
    (hq : ∀ x, q x = x + (β * inner ℂ w x) • w) (hfin : IsOfFinOrder (p * q))
    (hne : p * q ≠ 1) :
    ∃ μ : ℂ, μ ≠ 0 ∧ μ + μ⁻¹ = 2 + α + β + α * β * (inner ℂ v w * inner ℂ w v) ∧
      orderOf (p * q) = orderOf μ := by
  obtain ⟨μ, hμ, hμ1⟩ : ∃ μ, (linMap (p * q)).HasEigenvalue μ ∧ μ ≠ 1 := by
    by_contra! h
    exact hne (eq_one_of_hasEigenvalue hfin h)
  have e1 := sq_sub_mul_add_one_eq_zero hv hw hαβ hp hq hμ hμ1
  have hμ0 : μ ≠ 0 := by rintro rfl; norm_num at e1
  have hρ : ∀ ρ, (linMap (p * q)).HasEigenvalue ρ → ρ = 1 ∨ ρ = μ ∨ ρ = μ⁻¹ := by
    intro ρ hρ
    by_cases hρ1 : ρ = 1
    · exact Or.inl hρ1
    right
    have e2 := sq_sub_mul_add_one_eq_zero hv hw hαβ hp hq hρ hρ1
    have : (ρ - μ) * (ρ * μ - 1) = 0 := by linear_combination μ * e2 - ρ * e1
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h))
  refine ⟨μ, hμ0, by field_simp; linear_combination e1, orderOf_eq_orderOf_iff.mpr fun n => ?_⟩
  have hlin : linMap ((p * q) ^ n) = linMap (p * q) ^ n := map_pow linMapHom (p * q) n
  constructor
  · intro h
    have := hμ.pow n
    rw [← hlin, h] at this
    exact eq_of_hasEigenvalue_of_apply_eq_smul (fun x => by simp) this
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact pow_zero _
    refine eq_one_of_hasEigenvalue hfin.pow fun ν hν => ?_
    obtain ⟨ρ, hρν, rfl⟩ := exists_hasEigenvalue_of_hasEigenvalue_pow (p * q) hn hν
    rcases hρ ρ hρν with rfl | rfl | rfl
    · exact one_pow n
    · exact h
    · rw [inv_pow, h, inv_one]

end TwoReflections

/-- [LT, Lemma 7.7] Let `a`, `b` be unit vectors such that `r_a r_b` has finite order. This order
determines `|(a, b)|` as follows: it is `2` if and only if `(a, b) = 0`, `3` if and only if
`|(a, b)|² = 1/4`, `4` if and only if `|(a, b)|² = 1/2`, and `5` if and only if
`|(a, b)|² = (3 ± √5)/8`. ([LT] use roots of norm `√2`, for which these values are multiplied
by `4`.) -/
theorem orderOf_lineReflection_mul {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hfin : IsOfFinOrder (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b))) :
    (orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 2 ↔ inner ℂ a b = 0) ∧
    (orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 3 ↔
      ‖inner ℂ a b‖ ^ 2 = 1 / 4) ∧
    (orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 4 ↔
      ‖inner ℂ a b‖ ^ 2 = 1 / 2) ∧
    (orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 5 ↔
      ‖inner ℂ a b‖ ^ 2 = (3 + √5) / 8 ∨ ‖inner ℂ a b‖ ^ 2 = (3 - √5) / 8) := by
  set u := lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)
  have hp : ∀ x, lineReflection (ℂ ∙ a) x = x + (-2 * inner ℂ a x) • a := fun x => by
    rw [lineReflection_apply_of_eq_span ha rfl, neg_mul, neg_smul, sub_eq_add_neg]
  have hq : ∀ x, lineReflection (ℂ ∙ b) x = x + (-2 * inner ℂ b x) • b := fun x => by
    rw [lineReflection_apply_of_eq_span hb rfl, neg_mul, neg_smul, sub_eq_add_neg]
  have hαβ : (1 + (-2 : ℂ)) * (1 + -2) = 1 := by norm_num
  set k : ℝ := ‖inner ℂ a b‖ ^ 2
  have hk : inner ℂ a b * inner ℂ b a = (k : ℂ) := by
    rw [← inner_conj_symm b a, RCLike.mul_conj]; simp only [k]; push_cast; rfl
  have hk0 : inner ℂ a b = 0 ↔ k = 0 := by
    simp only [k]; constructor
    · intro h; rw [h]; simp
    · intro h; exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)
  have hsqrt : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  by_cases hu : u = 1
  · -- Then `k = 1`, and none of the conditions holds.
    have h1 := inner_mul_inner_eq_one_of_mul_eq_one ha hαβ hp hq (by norm_num) hu
    rw [hk] at h1
    have hk1 : k = 1 := by exact_mod_cast h1
    rw [hu, orderOf_one, hk0, hk1]
    have h5 : √5 ≠ 5 := fun h => by rw [h] at hsqrt; norm_num at hsqrt
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    constructor
    · intro h; norm_num at h
    · rintro (h | h) <;> [exact absurd (by linarith : √5 = 5) h5; nlinarith [Real.sqrt_nonneg 5]]
  obtain ⟨μ, hμ0, hμT, hord⟩ := exists_eigenvalue_orderOf_eq ha hb hαβ hp hq hfin hu
  rw [hk] at hμT
  have hT : μ + μ⁻¹ = ((4 * k - 2 : ℝ) : ℂ) := by rw [hμT]; push_cast; ring
  rw [hord, orderOf_eq_two_iff_add_inv hμ0, orderOf_eq_three_iff_add_inv hμ0,
    orderOf_eq_four_iff_add_inv hμ0, orderOf_eq_five_iff_add_inv hμ0, hT, hk0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; have : (4 * k - 2 : ℝ) = -2 := by exact_mod_cast h
      linarith
    · intro h; rw [h]; norm_num
  · constructor
    · intro h; have : (4 * k - 2 : ℝ) = -1 := by exact_mod_cast h
      linarith
    · intro h; rw [h]; norm_num
  · constructor
    · intro h; have : (4 * k - 2 : ℝ) = 0 := by exact_mod_cast h
      linarith
    · intro h; rw [h]; norm_num
  · have hiff : (4 * k - 2) ^ 2 + (4 * k - 2) - 1 = 0 ↔
        k = (3 + √5) / 8 ∨ k = (3 - √5) / 8 := by
      constructor
      · intro h
        have : (k - (3 + √5) / 8) * (k - (3 - √5) / 8) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · rintro (h | h) <;> rw [h] <;> nlinarith
    rw [← hiff]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h

section Powers

variable {a b : V}

/-- For unit vectors `a`, `b` and `u = r_a r_b`, the images `u a`, `u b` lie in the span of `a`
and `b`, and so does `u x - x` for every `x`. -/
theorem lineReflection_mul_apply_left (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) a =
      (4 * (inner ℂ a b * starRingEnd ℂ (inner ℂ a b)) - 1) • a -
        (2 * starRingEnd ℂ (inner ℂ a b)) • b := by
  have hp := lineReflection_apply_of_eq_span ha rfl
  have hq := lineReflection_apply_of_eq_span hb rfl
  have haa : inner ℂ a a = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hba : inner ℂ b a = starRingEnd ℂ (inner ℂ a b) := (inner_conj_symm b a).symm
  change lineReflection (ℂ ∙ a) (lineReflection (ℂ ∙ b) a) = _
  rw [hq, hba, hp, inner_sub_right, inner_smul_right, haa]
  module

theorem lineReflection_mul_apply_right (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) b = -b + (2 * inner ℂ a b) • a := by
  have hp := lineReflection_apply_of_eq_span ha rfl
  have hq := lineReflection_apply_of_eq_span hb rfl
  have hbb : inner ℂ b b = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hb]; simp
  change lineReflection (ℂ ∙ a) (lineReflection (ℂ ∙ b) b) = _
  rw [hq, hbb, hp, inner_sub_right, inner_smul_right]
  module

theorem lineReflection_mul_apply_sub (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : V) :
    ∃ s t : ℂ, (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) x - x = s • a + t • b := by
  have hp := lineReflection_apply_of_eq_span ha rfl
  have hq := lineReflection_apply_of_eq_span hb rfl
  refine ⟨-2 * inner ℂ a (lineReflection (ℂ ∙ b) x), -2 * inner ℂ b x, ?_⟩
  change lineReflection (ℂ ∙ a) (lineReflection (ℂ ∙ b) x) - x = _
  rw [hp, hq]; module

/-- `u = r_a r_b` satisfies `(u² - T u + 1)(u - 1) = 0` with `T = 4 |(a, b)|² - 2`: the operator
`u - 1` maps into the span of `a` and `b`, on which `u` has trace `T` and determinant `1`. -/
theorem lineReflection_mul_cayley (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : V) :
    let u := lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)
    u (u (u x)) - ((4 * ‖inner ℂ a b‖ ^ 2 - 1 : ℝ) : ℂ) • u (u x) +
      ((4 * ‖inner ℂ a b‖ ^ 2 - 1 : ℝ) : ℂ) • u x - x = 0 := by
  intro u
  have hk : ((‖inner ℂ a b‖ : ℂ)) ^ 2 = inner ℂ a b * starRingEnd ℂ (inner ℂ a b) :=
    (RCLike.mul_conj _).symm
  obtain ⟨s, t, hst⟩ := lineReflection_mul_apply_sub ha hb x
  have hua : u a = (4 * (inner ℂ a b * starRingEnd ℂ (inner ℂ a b)) - 1) • a -
      (2 * starRingEnd ℂ (inner ℂ a b)) • b := lineReflection_mul_apply_left ha hb
  have hub : u b = -b + (2 * inner ℂ a b) • a := lineReflection_mul_apply_right ha hb
  have hux : u x = x + (s • a + t • b) := sub_eq_iff_eq_add'.mp hst
  simp only [hux, map_add, map_smul, map_sub, map_neg, hua, hub]
  push_cast
  rw [hk]
  module

/-- If `a ⟂ b`, then `(r_a r_b)² = 1`. -/
theorem lineReflection_mul_sq_of_inner_eq_zero (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : inner ℂ a b = 0) : (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 2 = 1 := by
  ext x
  obtain ⟨s, t, hst⟩ := lineReflection_mul_apply_sub ha hb x
  have hua := lineReflection_mul_apply_left ha hb
  have hub := lineReflection_mul_apply_right ha hb
  rw [h] at hua hub
  have hux := sub_eq_iff_eq_add'.mp hst
  change (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b))
    ((lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) x) = x
  rw [hux]
  simp only [map_add, map_smul, hua, hub, hux]
  simp only [map_zero, mul_zero, zero_sub, zero_smul, sub_zero]
  module

/-- The powers of `u = r_a r_b` that are `1`, determined by `|(a, b)|²` (compare
`orderOf_lineReflection_mul`, which assumes that `u` has finite order). -/
theorem lineReflection_mul_pow_eq_one (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (‖inner ℂ a b‖ ^ 2 = 0 →
      (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 2 = 1) ∧
    (‖inner ℂ a b‖ ^ 2 = 1 / 4 →
      (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 3 = 1) ∧
    (‖inner ℂ a b‖ ^ 2 = 1 / 2 →
      (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 4 = 1) ∧
    (‖inner ℂ a b‖ ^ 2 = (3 + √5) / 8 ∨ ‖inner ℂ a b‖ ^ 2 = (3 - √5) / 8 →
      (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 5 = 1) := by
  set u := lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)
  set S : ℂ := ((4 * ‖inner ℂ a b‖ ^ 2 - 1 : ℝ) : ℂ) with hSdef
  have Z : ∀ x, u (u (u x)) - S • u (u x) + S • u x - x = 0 := lineReflection_mul_cayley ha hb
  have h3 : ∀ x, (u ^ 3) x = u (u (u x)) := fun x => by
    simp only [pow_succ, pow_zero, one_mul]; rfl
  have h4 : ∀ x, (u ^ 4) x = u (u (u (u x))) := fun x => by
    simp only [pow_succ, pow_zero, one_mul]; rfl
  have h5 : ∀ x, (u ^ 5) x = u (u (u (u (u x)))) := fun x => by
    simp only [pow_succ, pow_zero, one_mul]; rfl
  refine ⟨fun h => lineReflection_mul_sq_of_inner_eq_zero ha hb (by simpa using h), ?_, ?_, ?_⟩
  · intro h
    have hS : S = 0 := by rw [hSdef, h]; norm_num
    ext x
    rw [h3]
    change _ = x
    linear_combination (norm := module) Z x + hS • (u (u x) - u x)
  · intro h
    have hS : S = 1 := by rw [hSdef, h]; norm_num
    ext x
    rw [h4]
    change _ = x
    linear_combination (norm := module) Z x + Z (u x) +
      hS • (u (u (u x)) - u (u x) + u (u x) - u x)
  · intro h
    have hS : S ^ 2 - S - 1 = 0 := by
      have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have : (4 * ‖inner ℂ a b‖ ^ 2 - 1) ^ 2 - (4 * ‖inner ℂ a b‖ ^ 2 - 1) - 1 = 0 := by
        rcases h with h | h <;> rw [h] <;> nlinarith
      rw [hSdef]; exact_mod_cast this
    ext x
    rw [h5]
    change _ = x
    linear_combination (norm := module) Z (u (u x)) + S • Z (u x) + Z x +
      hS • (u (u (u x)) - u (u x))

end Powers

section LineSystems

/-- A *line system*: a set of one-dimensional subspaces [LT, Definition 7.1]. -/
def IsLineSystem (L : Set (Submodule ℂ V)) : Prop := ∀ ℓ ∈ L, finrank ℂ ℓ = 1

/-- A line system `L` is *star-closed* if `r_ℓ m ∈ L` for all `ℓ, m ∈ L`
[LT, Definition 7.4]. -/
def IsStarClosed (L : Set (Submodule ℂ V)) : Prop :=
  ∀ ℓ ∈ L, ∀ m ∈ L, m.map (linMap (lineReflection ℓ)) ∈ L

/-- A *`k`-system* is a star-closed line system in which every product `r_ℓ r_m` has finite order
at most `k`, with equality for some pair [LT, Definition 7.6]. -/
def IsKSystem (k : ℕ) (L : Set (Submodule ℂ V)) : Prop :=
  IsLineSystem L ∧ IsStarClosed L ∧
    (∀ ℓ ∈ L, ∀ m ∈ L, IsOfFinOrder (lineReflection ℓ * lineReflection m) ∧
      orderOf (lineReflection ℓ * lineReflection m) ≤ k) ∧
    ∃ ℓ ∈ L, ∃ m ∈ L, orderOf (lineReflection ℓ * lineReflection m) = k

/-- The group `W(L)` generated by the reflections `r_ℓ`, `ℓ ∈ L` [LT, §7.3]. -/
noncomputable def lineReflectionGroup (L : Set (Submodule ℂ V)) : Subgroup (V ≃ₗᵢ[ℂ] V) :=
  Subgroup.closure (lineReflection '' L)

/-- The lines spanned by the roots of the reflections of `G`: for a reflection `r`, the line
spanned by its roots is the image of `1 - r` [LT, Chapter 7, after Definition 7.1]. -/
def rootLines (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Set (Submodule ℂ V) :=
  {ℓ | ∃ r ∈ G, IsReflection (linMap r) ∧ LinearMap.range (1 - linMap r) = ℓ}

omit [FiniteDimensional ℂ V] in
/-- The image of `1 - r` is the line spanned by a root of the reflection `r`. -/
theorem range_one_sub_eq_span {r : V ≃ₗᵢ[ℂ] V} {a : V} (ha : ‖a‖ = 1) {ζ : ℂ} (hζ1 : ζ ≠ 1)
    (hr1 : ∀ x, r x = x + ((ζ - 1) * inner ℂ a x) • a) :
    LinearMap.range (1 - linMap r) = ℂ ∙ a := by
  have haa : inner ℂ a a = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨-((ζ - 1) * inner ℂ a x), ?_⟩
    simp [hr1, neg_smul]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨(1 - ζ)⁻¹ • a, ?_⟩
    have h0 : (1 - ζ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
    simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, map_smul, hr1, haa]
    rw [show a - (a + ((ζ - 1) * 1) • a) = (1 - ζ) • a by module, smul_smul,
      inv_mul_cancel₀ h0, one_smul]

/-- A reflection of order two is the reflection `r_ℓ` in the line `ℓ` spanned by its roots. -/
theorem eq_lineReflection {r : V ≃ₗᵢ[ℂ] V} (hr : IsReflection (linMap r)) (hr2 : orderOf r = 2) :
    r = lineReflection (LinearMap.range (1 - linMap r)) := by
  obtain ⟨a, ha, hra⟩ := apply_of_orderOf_eq_two hr hr2
  have hrange := range_one_sub_eq_span ha (ζ := -1) (by norm_num) hra
  ext x
  rw [hra, lineReflection_apply_of_eq_span ha hrange]
  module

end LineSystems

section Groups

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

omit [FiniteDimensional ℂ V] in
theorem isLineSystem_rootLines : IsLineSystem (rootLines G) := by
  rintro _ ⟨r, -, hr, rfl⟩
  exact hr.2

/-- [LT, Theorem 7.9] If every reflection of `G` has order two, then the lines spanned by the
roots of the reflections of `G` form a star-closed line system. -/
theorem isStarClosed_rootLines (h2 : ∀ r ∈ G, IsReflection (linMap r) → orderOf r = 2) :
    IsStarClosed (rootLines G) := by
  rintro _ ⟨r, hrG, hr, rfl⟩ _ ⟨s, hsG, hs, rfl⟩
  rw [← eq_lineReflection hr (h2 r hrG hr)]
  exact ⟨r * s * r⁻¹, G.mul_mem (G.mul_mem hrG hsG) (G.inv_mem hrG), isReflection_conj r hs,
    range_one_sub_conj r s⟩

/-- The reflections `r_ℓ`, `ℓ` a root line of `G`, are the reflections of `G`, if all of these
have order two. -/
theorem lineReflection_image_rootLines
    (h2 : ∀ r ∈ G, IsReflection (linMap r) → orderOf r = 2) :
    lineReflection '' rootLines G = {r | r ∈ G ∧ IsReflection (linMap r)} := by
  ext g
  constructor
  · rintro ⟨_, ⟨r, hrG, hr, rfl⟩, rfl⟩
    rw [← eq_lineReflection hr (h2 r hrG hr)]
    exact ⟨hrG, hr⟩
  · rintro ⟨hgG, hg⟩
    exact ⟨_, ⟨g, hgG, hg, rfl⟩, (eq_lineReflection hg (h2 g hgG hg)).symm⟩

/-- [LT, Theorem 7.9] A unitary reflection group whose reflections have order two is the group
`W(L)` of its root lines `L`. -/
theorem lineReflectionGroup_rootLines (hG : IsUnitaryReflectionGroup G)
    (h2 : ∀ r ∈ G, IsReflection (linMap r) → orderOf r = 2) :
    lineReflectionGroup (rootLines G) = G := by
  rw [lineReflectionGroup, lineReflection_image_rootLines h2, hG.2]

/-- [LT, Theorem 7.9] If every reflection of `G` has order two, then the root lines of `G` form a
`k`-system if and only if `k` is the maximal order of a product of two reflections of `G`. -/
theorem isKSystem_rootLines_iff [Finite G]
    (h2 : ∀ r ∈ G, IsReflection (linMap r) → orderOf r = 2)
    (k : ℕ) : IsKSystem k (rootLines G) ↔
      (∀ r ∈ G, IsReflection (linMap r) → ∀ s ∈ G, IsReflection (linMap s) →
        orderOf (r * s) ≤ k) ∧
      ∃ r ∈ G, IsReflection (linMap r) ∧ ∃ s ∈ G, IsReflection (linMap s) ∧
        orderOf (r * s) = k := by
  have key : ∀ ℓ ∈ rootLines G, ∃ r ∈ G, IsReflection (linMap r) ∧ lineReflection ℓ = r := by
    rintro _ ⟨r, hrG, hr, rfl⟩
    exact ⟨r, hrG, hr, (eq_lineReflection hr (h2 r hrG hr)).symm⟩
  have key' : ∀ r ∈ G, IsReflection (linMap r) →
      ∃ ℓ ∈ rootLines G, lineReflection ℓ = r := fun r hrG hr =>
    ⟨_, ⟨r, hrG, hr, rfl⟩, (eq_lineReflection hr (h2 r hrG hr)).symm⟩
  constructor
  · rintro ⟨-, -, hle, ℓ, hℓ, m, hm, heq⟩
    refine ⟨fun r hrG hr s hsG hs => ?_, ?_⟩
    · obtain ⟨ℓ, hℓ, rfl⟩ := key' r hrG hr
      obtain ⟨m, hm, rfl⟩ := key' s hsG hs
      exact (hle ℓ hℓ m hm).2
    · obtain ⟨r, hrG, hr, hrℓ⟩ := key ℓ hℓ
      obtain ⟨s, hsG, hs, hsm⟩ := key m hm
      exact ⟨r, hrG, hr, s, hsG, hs, by rw [← hrℓ, ← hsm, heq]⟩
  · rintro ⟨hle, r, hrG, hr, s, hsG, hs, heq⟩
    refine ⟨isLineSystem_rootLines, isStarClosed_rootLines h2, fun ℓ hℓ m hm => ?_, ?_⟩
    · obtain ⟨r, hrG, hr, hrℓ⟩ := key ℓ hℓ
      obtain ⟨s, hsG, hs, hsm⟩ := key m hm
      rw [hrℓ, hsm]
      exact ⟨G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨r * s, G.mul_mem hrG hsG⟩ : G)),
        hle r hrG hr s hsG hs⟩
    · exact ⟨_, ⟨r, hrG, hr, rfl⟩, _, ⟨s, hsG, hs, rfl⟩, by
        rw [← eq_lineReflection hr (h2 r hrG hr), ← eq_lineReflection hs (h2 s hsG hs), heq]⟩

/-- [LT, Corollary 8.6] Let `G` be a finite primitive unitary reflection group with
`dim V ≥ 3` and without reflections of order `3`. Then the lines spanned by the roots of the
reflections of `G` form a `k`-system for some `k ≤ 5`. -/
theorem exists_isKSystem_rootLines (hG : IsUnitaryReflectionGroup G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 3 ≤ finrank ℂ V)
    (h3 : ∀ r ∈ G, IsReflection (linMap r) → orderOf r ≠ 3) :
    ∃ k ≤ 5, IsKSystem k (rootLines G) := by
  classical
  have : Finite G := hG.1
  have h2 : ∀ r ∈ G, IsReflection (linMap r) → orderOf r = 2 := fun r hrG hr =>
    orderOf_isReflection_eq_two hprim hV h3 hrG hr
  -- `G` contains a reflection, since the trivial group is imprimitive.
  obtain ⟨r₀, hr₀G, hr₀⟩ : ∃ r ∈ G, IsReflection (linMap r) := by
    by_contra! hno
    have hGbot : G = ⊥ := by
      rw [← hG.2, Subgroup.closure_eq_bot_iff]
      rintro g ⟨hgG, hg⟩
      exact absurd hg (hno g hgG)
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega : 0 < finrank ℂ V)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    refine hprim (isImprimitive_of_map_eq (ℂ ∙ x) ?_ ?_ fun g hg => ?_)
    · exact fun h => hx (Submodule.span_singleton_eq_bot.mp h)
    · intro h
      have := finrank_span_singleton (K := ℂ) hx
      rw [h, finrank_top] at this
      omega
    · rw [hGbot] at hg
      rw [Subgroup.mem_bot.mp hg]; exact Submodule.map_id _
  set R := {r : V ≃ₗᵢ[ℂ] V | r ∈ G ∧ IsReflection (linMap r)}
  set S : Set ℕ := (fun x : (V ≃ₗᵢ[ℂ] V) × (V ≃ₗᵢ[ℂ] V) => orderOf (x.1 * x.2)) '' (R ×ˢ R)
  have hRfin : R.Finite := (Set.toFinite (G : Set (V ≃ₗᵢ[ℂ] V))).subset fun r hr => hr.1
  have hSfin : S.Finite := (hRfin.prod hRfin).image _
  have hSne : S.Nonempty := ⟨_, (r₀, r₀), ⟨⟨hr₀G, hr₀⟩, ⟨hr₀G, hr₀⟩⟩, rfl⟩
  have hSle : ∀ n ∈ S, n ≤ 5 := by
    rintro _ ⟨⟨r, s⟩, ⟨⟨hrG, hr⟩, ⟨hsG, hs⟩⟩, rfl⟩
    exact orderOf_mul_le_five_of_orderOf_eq_two hprim hV hrG hsG hr hs (h2 r hrG hr)
      (h2 s hsG hs)
  have hbdd : BddAbove S := ⟨5, hSle⟩
  refine ⟨sSup S, csSup_le hSne hSle, (isKSystem_rootLines_iff h2 _).mpr ⟨?_, ?_⟩⟩
  · exact fun r hrG hr s hsG hs => le_csSup hbdd ⟨(r, s), ⟨⟨hrG, hr⟩, ⟨hsG, hs⟩⟩, rfl⟩
  · obtain ⟨⟨r, s⟩, ⟨⟨hrG, hr⟩, ⟨hsG, hs⟩⟩, hrs⟩ := Nat.sSup_mem hSne hbdd
    exact ⟨r, hrG, hr, s, hsG, hs, hrs⟩

end Groups

section Decomposition

/-- `r_ℓ` is an involution. -/
@[simp] theorem lineReflection_inv (ℓ : Submodule ℂ V) : (lineReflection ℓ)⁻¹ = lineReflection ℓ :=
  reflection_inv

/-- `r_ℓ` acts as `-1` on `ℓ`. -/
theorem lineReflection_apply_of_mem {ℓ : Submodule ℂ V} {x : V} (hx : x ∈ ℓ) :
    lineReflection ℓ x = -x := by
  rw [lineReflection_apply, Submodule.starProjection_eq_self_iff.mpr hx, two_smul]; abel

/-- `r_ℓ` fixes every line orthogonal to `ℓ`. -/
theorem map_lineReflection_of_isOrtho {ℓ m : Submodule ℂ V} (h : ℓ ⟂ m) :
    m.map (linMap (lineReflection ℓ)) = m := by
  have hfix : ∀ x ∈ m, lineReflection ℓ x = x := fun x hx =>
    reflection_mem_subspace_eq_self (h.symm.le hx)
  refine le_antisymm ?_ fun x hx => ⟨x, hx, by rw [linMap_apply, hfix x hx]⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [linMap_apply, hfix x hx]
  exact hx

/-- If `r_ℓ m` is orthogonal to `ℓ`, then so is `m`. -/
theorem isOrtho_of_isOrtho_map_lineReflection {ℓ m : Submodule ℂ V}
    (h : ℓ ⟂ m.map (linMap (lineReflection ℓ))) : ℓ ⟂ m := by
  rw [Submodule.isOrtho_iff_inner_eq] at h ⊢
  intro x hx y hy
  have := h x hx (lineReflection ℓ y) ⟨y, hy, rfl⟩
  rw [← LinearIsometryEquiv.inner_map_map (lineReflection ℓ), lineReflection_apply_of_mem hx,
    inner_neg_left, show lineReflection ℓ (lineReflection ℓ y) = y from
      reflection_reflection _ y] at this
  exact neg_eq_zero.mp this

/-- A line system is *decomposable* if it is the union of two nonempty disjoint subsets, every
line of the first orthogonal to every line of the second [LT, Definition 7.8]. -/
def IsDecomposable (L : Set (Submodule ℂ V)) : Prop :=
  ∃ A B : Set (Submodule ℂ V), A ∪ B = L ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
    ∀ a ∈ A, ∀ b ∈ B, a ⟂ b

/-- `W(L)` acts transitively on `L`. -/
def IsTransitive (L : Set (Submodule ℂ V)) : Prop :=
  ∀ ℓ ∈ L, ∀ m ∈ L, ∃ g ∈ lineReflectionGroup L, ℓ.map (linMap g) = m

/-- [LT, proof of Theorem 7.10] If `W(L)` acts transitively on the line system `L`, then `L` is
indecomposable. -/
theorem not_isDecomposable_of_isTransitive {L : Set (Submodule ℂ V)} (hL : IsLineSystem L)
    (htr : IsTransitive L) : ¬ IsDecomposable L := by
  rintro ⟨A, B, hAB, -, ⟨a, ha⟩, ⟨b, hb⟩, horth⟩
  set S := sSup A
  have hLA : ∀ ℓ ∈ L, S.map (linMap (lineReflection ℓ)) ≤ S := by
    intro ℓ hℓ
    rw [← hAB] at hℓ
    rcases hℓ with hℓA | hℓB
    · rintro _ ⟨x, hx, rfl⟩
      rw [linMap_apply, lineReflection_apply]
      exact S.sub_mem hx (S.smul_mem _ (le_sSup hℓA (ℓ.starProjection_apply_mem x)))
    · have hSℓ : S ⟂ ℓ := (Submodule.isOrtho_sSup_left).mpr fun a' ha' => horth a' ha' ℓ hℓB
      rw [map_lineReflection_of_isOrtho hSℓ.symm]
  have hW : ∀ g ∈ lineReflectionGroup L, S.map (linMap g) ≤ S := by
    intro g hg
    induction hg using Subgroup.closure_induction'' with
    | mem g hg => obtain ⟨ℓ, hℓ, rfl⟩ := hg; exact hLA ℓ hℓ
    | inv_mem g hg => obtain ⟨ℓ, hℓ, rfl⟩ := hg; rw [lineReflection_inv]; exact hLA ℓ hℓ
    | one => exact (Submodule.map_id S).le
    | mul g h _ _ hg hh =>
      rw [map_linMap_mul]
      exact (Submodule.map_mono hh).trans hg
  obtain ⟨g, hg, hgab⟩ := htr a (hAB ▸ Or.inl ha) b (hAB ▸ Or.inr hb)
  have hbS : b ≤ S := hgab ▸ (Submodule.map_mono (le_sSup ha)).trans (hW g hg)
  have hSb : S ⟂ b := (Submodule.isOrtho_sSup_left).mpr fun a' ha' => horth a' ha' b hb
  have hb0 : b = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot ℂ).mpr ((hSb.symm.le hx) x (hbS hx) |> fun h =>
      inner_self_eq_zero.mp (by rw [h]))
  have := hL b (hAB ▸ Or.inr hb)
  rw [hb0, finrank_bot] at this
  exact zero_ne_one this

/-- The line `ℓ` is the image of `1 - r_ℓ`. -/
theorem range_one_sub_lineReflection {ℓ : Submodule ℂ V} (hℓ : finrank ℂ ℓ = 1) :
    LinearMap.range (1 - linMap (lineReflection ℓ)) = ℓ := by
  obtain ⟨a, ha, rfl⟩ := exists_norm_eq_one_eq_span hℓ
  exact range_one_sub_eq_span ha (ζ := -1) (by norm_num) fun x => by
    rw [lineReflection_apply_of_eq_span ha rfl]; module

/-- Two lines are equal if their reflections are. -/
theorem eq_of_lineReflection_eq {ℓ m : Submodule ℂ V} (hℓ : finrank ℂ ℓ = 1)
    (hm : finrank ℂ m = 1) (h : lineReflection ℓ = lineReflection m) : ℓ = m := by
  rw [← range_one_sub_lineReflection hℓ, ← range_one_sub_lineReflection hm, h]

/-- [LT, Lemma 7.5] Let `a`, `b` be unit vectors with `|(a, b)|² = 1/4`, that is, lines at `60°`.
The reflection in the third line `r_b ⟨a⟩` of their star maps `⟨a⟩` to `⟨b⟩`. -/
theorem map_lineReflection_third {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ‖inner ℂ a b‖ ^ 2 = 1 / 4) :
    (ℂ ∙ a).map (linMap (lineReflection ((ℂ ∙ a).map (linMap (lineReflection (ℂ ∙ b)))))) =
      ℂ ∙ b := by
  set c := lineReflection (ℂ ∙ b) a
  have hc : ‖c‖ = 1 := by simp [c, ha]
  have hcspan : (ℂ ∙ a).map (linMap (lineReflection (ℂ ∙ b))) = ℂ ∙ c := by
    rw [Submodule.map_span, Set.image_singleton, linMap_apply]
  have haa : inner ℂ a a = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hk : inner ℂ b a * inner ℂ a b = 1 / 4 := by
    have h4 : ((‖inner ℂ a b‖ ^ 2 : ℝ) : ℂ) = 1 / 4 := by rw [hab]; norm_num
    rw [← inner_conj_symm a b, RCLike.mul_conj, norm_inner_symm]; exact_mod_cast h4
  have hcdef : c = a - (2 * inner ℂ b a) • b := lineReflection_apply_of_eq_span hb rfl a
  have hca : inner ℂ c a = 1 / 2 := by
    rw [hcdef, inner_sub_left, inner_smul_left, haa, map_mul, inner_conj_symm]
    simp only [map_ofNat]
    linear_combination (-2) * hk
  have hba : inner ℂ b a ≠ 0 := by
    intro h; rw [h, zero_mul] at hk; norm_num at hk
  rw [hcspan, Submodule.map_span, Set.image_singleton, linMap_apply,
    lineReflection_apply_of_eq_span hc rfl, hca]
  have : a - (2 * (1 / 2 : ℂ)) • c = (2 * inner ℂ b a) • b := by rw [hcdef]; module
  rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mul_ne_zero two_ne_zero hba))]

/-- [LT, Theorem 7.10] A `3`-system `L` is indecomposable if and only if `W(L)` acts
transitively on `L`. -/
theorem not_isDecomposable_iff_isTransitive {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) :
    ¬ IsDecomposable L ↔ IsTransitive L := by
  refine ⟨fun hind => ?_, not_isDecomposable_of_isTransitive hL.1⟩
  -- Distinct lines that are not orthogonal are at `60°`, and a reflection of `W(L)` maps one to
  -- the other.
  have hstep : ∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m → ¬ ℓ ⟂ m →
      ∃ g ∈ lineReflectionGroup L, ℓ.map (linMap g) = m := by
    intro ℓ hℓ m hm hne hnortho
    obtain ⟨a, ha, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 ℓ hℓ)
    obtain ⟨b, hb, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 m hm)
    obtain ⟨hfin, hle⟩ := hL.2.2.1 _ hℓ _ hm
    have h77 := orderOf_lineReflection_mul ha hb hfin
    have hab : inner ℂ a b ≠ 0 := fun h => hnortho
      ((Submodule.isOrtho_span).mpr fun u hu v hv => by
        rw [Set.mem_singleton_iff] at hu hv; rw [hu, hv]; exact h)
    have hpos := hfin.orderOf_pos
    have h1 : orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ≠ 1 := by
      intro h
      rw [orderOf_eq_one_iff, mul_eq_one_iff_eq_inv, lineReflection_inv] at h
      exact hne (eq_of_lineReflection_eq (hL.1 _ hℓ) (hL.1 _ hm) h)
    have h2 : orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ≠ 2 :=
      fun h => hab (h77.1.mp h)
    have h3 : orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 3 := by omega
    have hab4 := h77.2.1.mp h3
    refine ⟨lineReflection ((ℂ ∙ a).map (linMap (lineReflection (ℂ ∙ b)))),
      Subgroup.subset_closure ⟨_, hL.2.1 _ hm _ hℓ, rfl⟩, map_lineReflection_third ha hb hab4⟩
  intro ℓ hℓ
  by_contra! hnot
  obtain ⟨m₀, hm₀, hm₀'⟩ := hnot
  set O := {m ∈ L | ∃ g ∈ lineReflectionGroup L, ℓ.map (linMap g) = m}
  apply hind
  refine ⟨O, L \ O, ?_, Set.disjoint_sdiff_right, ⟨ℓ, hℓ, 1, Subgroup.one_mem _,
    Submodule.map_id ℓ⟩, ⟨m₀, hm₀, fun ⟨_, g, hg, hgm⟩ => hm₀' g hg hgm⟩, ?_⟩
  · exact Set.union_sdiff_cancel fun m hm => hm.1
  · rintro m ⟨hm, g, hg, hgm⟩ m' ⟨hm', hm'O⟩
    by_contra hnortho
    have hne : m ≠ m' := by rintro rfl; exact hm'O ⟨hm, g, hg, hgm⟩
    obtain ⟨g', hg', hg'm⟩ := hstep m hm m' hm' hne hnortho
    exact hm'O ⟨hm', g' * g, Subgroup.mul_mem _ hg' hg, by rw [map_linMap_mul, hgm, hg'm]⟩

end Decomposition

section Extensions

/-- The *star-closure* in `M` of a subset `X`: the intersection of the star-closed subsets of `M`
containing `X` [LT, Definition 7.11]. -/
def starClosure (M X : Set (Submodule ℂ V)) : Set (Submodule ℂ V) :=
  ⋂₀ {N | N ⊆ M ∧ IsStarClosed N ∧ X ⊆ N}

/-- `M` is a *simple extension* of `L` if `L ⊊ M` are star-closed and `M` is the star-closure of
`L` and one further line [LT, Definition 7.12]. -/
def IsSimpleExtension (L M : Set (Submodule ℂ V)) : Prop :=
  L ⊆ M ∧ L ≠ M ∧ IsStarClosed L ∧ IsStarClosed M ∧ ∃ ℓ ∈ M, starClosure M (insert ℓ L) = M

variable {L M X : Set (Submodule ℂ V)}

theorem subset_starClosure : X ⊆ starClosure M X := fun _ hx =>
  Set.mem_sInter.mpr fun _ hN => hN.2.2 hx

theorem starClosure_subset_of {N : Set (Submodule ℂ V)} (hNM : N ⊆ M) (hN : IsStarClosed N)
    (hXN : X ⊆ N) : starClosure M X ⊆ N :=
  Set.sInter_subset_of_mem ⟨hNM, hN, hXN⟩

theorem isStarClosed_starClosure : IsStarClosed (starClosure M X) := by
  intro ℓ hℓ m hm
  rw [starClosure, Set.mem_sInter] at hℓ hm ⊢
  exact fun N hN => hN.2.1 ℓ (hℓ N hN) m (hm N hN)

/-- In an orthogonal decomposition of a star-closed line system, each part is star-closed. -/
theorem isStarClosed_of_decomposition {N A B : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hAB : A ∪ B = N) (hdis : Disjoint A B) (horth : ∀ a ∈ A, ∀ b ∈ B, a ⟂ b) :
    IsStarClosed A := by
  intro a ha a' ha'
  have hmem : a'.map (linMap (lineReflection a)) ∈ N :=
    hN a (hAB ▸ Or.inl ha) a' (hAB ▸ Or.inl ha')
  rw [← hAB] at hmem
  rcases hmem with h | h
  · exact h
  · have ha'a : a ⟂ a' := isOrtho_of_isOrtho_map_lineReflection (horth a ha _ h)
    rw [map_lineReflection_of_isOrtho ha'a] at h
    exact absurd ha' (Set.disjoint_left.mp hdis |> fun hd => fun h' => hd h' h)

/-- The star-closure of an indecomposable subset is indecomposable. -/
theorem not_isDecomposable_starClosure (hM : IsStarClosed M) (hXM : X ⊆ M)
    (hX : ¬ IsDecomposable X) : ¬ IsDecomposable (starClosure M X) := by
  rintro ⟨A, B, hAB, hdis, hA, hB, horth⟩
  have hNM : starClosure M X ⊆ M := starClosure_subset_of le_rfl hM hXM
  have hAs := isStarClosed_of_decomposition isStarClosed_starClosure hAB hdis horth
  have hBs := isStarClosed_of_decomposition isStarClosed_starClosure
    ((Set.union_comm B A).trans hAB) hdis.symm fun b hb a ha => (horth a ha b hb).symm
  have hXAB : X ⊆ A ∪ B := hAB ▸ subset_starClosure
  by_cases hXB : (X ∩ B).Nonempty
  · by_cases hXA : (X ∩ A).Nonempty
    · refine hX ⟨X ∩ A, X ∩ B, ?_, hdis.mono Set.inter_subset_right Set.inter_subset_right,
        hXA, hXB, fun a ha b hb => horth a ha.2 b hb.2⟩
      rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hXAB]
    · -- `X ⊆ B`, so the star-closure lies in `B`.
      have hXsub : X ⊆ B := fun x hx => (hXAB hx).resolve_left fun h => hXA ⟨x, hx, h⟩
      have : starClosure M X ⊆ B :=
        starClosure_subset_of (fun x hx => hNM (hAB ▸ Or.inr hx)) hBs hXsub
      obtain ⟨a, ha⟩ := hA
      exact Set.disjoint_left.mp hdis ha (this (hAB ▸ Or.inl ha))
  · have hXsub : X ⊆ A := fun x hx => (hXAB hx).resolve_right fun h => hXB ⟨x, hx, h⟩
    have : starClosure M X ⊆ A :=
      starClosure_subset_of (fun x hx => hNM (hAB ▸ Or.inl hx)) hAs hXsub
    obtain ⟨b, hb⟩ := hB
    exact Set.disjoint_left.mp hdis (this (hAB ▸ Or.inr hb)) hb

omit [FiniteDimensional ℂ V] in
/-- Adding to an indecomposable line system a line that is not orthogonal to all of its lines
gives an indecomposable line system. -/
theorem not_isDecomposable_insert (hL : ¬ IsDecomposable L) {ℓ a : Submodule ℂ V}
    (hℓ : ℓ ∉ L) (ha : a ∈ L) (haℓ : ¬ a ⟂ ℓ) : ¬ IsDecomposable (insert ℓ L) := by
  rintro ⟨A, B, hAB, hdis, hA, hB, horth⟩
  have hℓAB : ℓ ∈ A ∪ B := hAB ▸ Set.mem_insert ℓ L
  -- The part not containing `ℓ` lies in `L`; together with the rest of `L` it decomposes `L`.
  have key : ∀ A B : Set (Submodule ℂ V), A ∪ B = insert ℓ L → Disjoint A B → B.Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, a ⟂ b) → ℓ ∈ A → False := by
    intro A B hAB hdis hB horth hℓA
    have hBL : B ⊆ L := fun b hb => by
      have : b ∈ insert ℓ L := hAB ▸ Or.inr hb
      rcases this with rfl | h
      · exact absurd hℓA (Set.disjoint_right.mp hdis hb)
      · exact h
    by_cases hAL : (A ∩ L).Nonempty
    · refine hL ⟨A ∩ L, B, ?_, hdis.mono_left Set.inter_subset_left, hAL, hB,
        fun a ha b hb => horth a ha.1 b hb⟩
      apply Set.Subset.antisymm
      · exact Set.union_subset Set.inter_subset_right hBL
      · intro x hx
        have : x ∈ A ∪ B := hAB ▸ Or.inr hx
        rcases this with h | h
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr h
    · have haB : a ∈ B := by
        have : a ∈ A ∪ B := hAB ▸ Or.inr ha
        exact this.resolve_left fun h => hAL ⟨a, h, ha⟩
      exact haℓ (horth ℓ hℓA a haB).symm
  rcases hℓAB with h | h
  · exact key A B hAB hdis hB horth h
  · exact key B A ((Set.union_comm B A).trans hAB) hdis.symm hA
      (fun b hb a ha => (horth a ha b hb).symm) h

/-- [LT, Theorem 7.13] Let `L ⊆ M` be indecomposable star-closed line systems with `L` nonempty
and `M` finite. Then `M` is reached from `L` by a chain of simple extensions by indecomposable
star-closed line systems. ([LT] state this for `k`-systems, which are finite by [LT, Theorem 7.2];
we assume finiteness.) -/
theorem reflTransGen_isSimpleExtension (hLs : IsStarClosed L) (hMs : IsStarClosed M)
    (hLM : L ⊆ M) (hL : ¬ IsDecomposable L) (hM : ¬ IsDecomposable M) (hLne : L.Nonempty)
    (hMfin : M.Finite) :
    Relation.ReflTransGen (fun L₁ L₂ => IsSimpleExtension L₁ L₂ ∧ ¬ IsDecomposable L₂) L M := by
  induction hn : (M \ L).ncard using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  by_cases hEq : L = M
  · rw [hEq]
  -- Some line of `M \ L` is not orthogonal to `L`.
  obtain ⟨ℓ, ⟨hℓM, hℓL⟩, a, ha, haℓ⟩ : ∃ ℓ ∈ M \ L, ∃ a ∈ L, ¬ a ⟂ ℓ := by
    by_contra! h
    obtain ⟨m, hmM, hmL⟩ : ∃ m ∈ M, m ∉ L := by
      by_contra! h'
      exact hEq (Set.Subset.antisymm hLM h')
    exact hM ⟨L, M \ L, Set.union_sdiff_cancel hLM, Set.disjoint_sdiff_right, hLne,
      ⟨m, hmM, hmL⟩, fun a ha b hb => h b hb a ha⟩
  set L₁ := starClosure M (insert ℓ L)
  have hXM : insert ℓ L ⊆ M := Set.insert_subset hℓM hLM
  have hL₁M : L₁ ⊆ M := starClosure_subset_of le_rfl hMs hXM
  have hLL₁ : L ⊆ L₁ := (Set.subset_insert ℓ L).trans subset_starClosure
  have hℓL₁ : ℓ ∈ L₁ := subset_starClosure (Set.mem_insert ℓ L)
  have hL₁ind : ¬ IsDecomposable L₁ :=
    not_isDecomposable_starClosure hMs hXM (not_isDecomposable_insert hL hℓL ha haℓ)
  have hL₁s : IsStarClosed L₁ := isStarClosed_starClosure
  have hsimple : IsSimpleExtension L L₁ := by
    refine ⟨hLL₁, fun h => hℓL (h ▸ hℓL₁), hLs, hL₁s, ℓ, hℓL₁, ?_⟩
    refine Set.Subset.antisymm (starClosure_subset_of le_rfl hL₁s
      (Set.insert_subset hℓL₁ hLL₁)) ?_
    exact starClosure_subset_of ((starClosure_subset_of le_rfl hL₁s
      (Set.insert_subset hℓL₁ hLL₁)).trans hL₁M) isStarClosed_starClosure subset_starClosure
  have hlt : (M \ L₁).ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ?_ (hMfin.subset Set.sdiff_subset)
    refine ⟨Set.sdiff_subset_sdiff_right hLL₁, fun h => ?_⟩
    exact (h ⟨hℓM, hℓL⟩).2 hℓL₁
  exact Relation.ReflTransGen.head ⟨hsimple, hL₁ind⟩
    (ih _ hlt hL₁s hL₁M hL₁ind (hLne.mono hLL₁) rfl)

end Extensions

section Examples

/-- Two line systems are *equivalent* if a unitary transformation maps one onto the other
[LT, Definition 7.12]. ([LT] ask for a unitary map between the spans of the two systems; in a
common space `V` this extends to a unitary transformation of `V`.) -/
def IsEquivalent (L₁ L₂ : Set (Submodule ℂ V)) : Prop :=
  ∃ ψ : V ≃ₗᵢ[ℂ] V, (fun ℓ => ℓ.map (linMap ψ)) '' L₁ = L₂

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The line system `D_n^{(m)}` with respect to the family `e` (in applications orthonormal):
the lines spanned by `e h - ζ e j`, `h ≠ j`, `ζ ^ m = 1` [LT, §7.5]. For `m = 1` this is
`A_{n-1}`. -/
def dLines (e : ι → V) (m : ℕ) : Set (Submodule ℂ V) :=
  {ℓ | ∃ h j, h ≠ j ∧ ∃ ζ : ℂ, ζ ^ m = 1 ∧ ℓ = ℂ ∙ (e h - ζ • e j)}

omit [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι] in
/-- A linear map sending each `e k` to `θ k • e (σ k)` with `θ k ^ m = 1` maps `D^{(m)}(e)` into
itself. -/
theorem map_mem_dLines {e : ι → V} {m : ℕ} (hm : 0 < m) {g : V →ₗ[ℂ] V} {σ : Equiv.Perm ι}
    {θ : ι → ℂ} (hθ : ∀ k, θ k ^ m = 1) (hg : ∀ k, g (e k) = θ k • e (σ k)) {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ dLines e m) : ℓ.map g ∈ dLines e m := by
  obtain ⟨k, l, hkl, η, hη, rfl⟩ := hℓ
  have hθ0 : ∀ k, θ k ≠ 0 := fun k h => by have := hθ k; rw [h, zero_pow hm.ne'] at this; simp at this
  refine ⟨σ k, σ l, σ.injective.ne hkl, η * θ l / θ k, ?_, ?_⟩
  · rw [div_pow, mul_pow, hη, hθ, hθ, one_mul, div_one]
  · rw [Submodule.map_span, Set.image_singleton, map_sub, map_smul, hg, hg]
    have hk0 := hθ0 k
    rw [show θ k • e (σ k) - η • θ l • e (σ l) = θ k • (e (σ k) - (η * θ l / θ k) • e (σ l)) by
      rw [smul_sub, smul_smul, smul_smul]; congr 2; field_simp]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hθ0 k)) _

omit [Fintype ι] [DecidableEq ι] in
/-- For a vector `w` with `(w, w) = 2`, `r_⟨w⟩ x = x - (w, x) w`. -/
theorem lineReflection_apply_of_inner_self_eq_two {w : V} (hw : inner ℂ w w = (2 : ℂ)) (x : V) :
    lineReflection (ℂ ∙ w) x = x - inner ℂ w x • w := by
  have hw2 : ‖w‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hw]; simp
  rw [lineReflection_apply, Submodule.starProjection_singleton, smul_smul, hw2]
  congr 2; push_cast; ring

omit [Fintype ι] [DecidableEq ι] in
/-- [LT, §7.5] For an orthonormal family `e`, the line system `D^{(m)}(e)` is star-closed. -/
theorem isStarClosed_dLines {e : ι → V} (he : Orthonormal ℂ e) {m : ℕ} (hm : 0 < m) :
    IsStarClosed (dLines e m) := by
  classical
  rintro _ ⟨h, j, hhj, ζ, hζ, rfl⟩ m' hm'
  have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow hm hζ
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  have hee : ∀ i k, inner ℂ (e i) (e k) = if i = k then (1 : ℂ) else 0 := fun i k =>
    orthonormal_iff_ite.mp he i k
  set w := e h - ζ • e j
  have hw : inner ℂ w w = (2 : ℂ) := by
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee,
      hhj, hhj.symm, ↓reduceIte, mul_zero, sub_zero, zero_sub, mul_one]
    rw [mul_neg, sub_neg_eq_add, RCLike.mul_conj, hζn]; norm_num
  let θ : ι → ℂ := fun k => if k = h then ζ else if k = j then ζ⁻¹ else 1
  refine map_mem_dLines hm (σ := Equiv.swap h j) (θ := θ) (fun k => ?_) (fun k => ?_) hm'
  · simp only [θ]; split_ifs <;> simp [hζ]
  · rw [linMap_apply, lineReflection_apply_of_inner_self_eq_two hw]
    simp only [w, inner_sub_left, inner_smul_left, hee, θ]
    by_cases hkh : k = h
    · subst hkh; simp [hhj.symm]
    by_cases hkj : k = j
    · subst hkj
      simp only [hkh, ↓reduceIte, hhj, Equiv.swap_apply_right, zero_sub, mul_one]
      rw [show (starRingEnd ℂ) ζ = ζ⁻¹ from by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζn]; simp]
      rw [neg_smul, sub_neg_eq_add, smul_sub, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
      abel
    · simp [hkh, hkj, Equiv.swap_apply_of_ne_of_ne hkh hkj, Ne.symm hkh, Ne.symm hkj]

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
/-- A map of finite dimensional image contained in a line and not zero has this line as image. -/
theorem range_eq_span_of_le {f : V →ₗ[ℂ] V} {v : V} (b : OrthonormalBasis ι ℂ V)
    (hle : ∀ i, f (b i) ∈ ℂ ∙ v) (hne : ∃ i, f (b i) ≠ 0) : LinearMap.range f = ℂ ∙ v := by
  have : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  have hle' : LinearMap.range f ≤ ℂ ∙ v := by
    rw [LinearMap.range_eq_map, ← b.toBasis.span_eq, Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    simpa using hle i
  obtain ⟨i, hi⟩ := hne
  have hv : v ≠ 0 := by
    rintro rfl
    have := hle i
    rw [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
    exact hi this
  refine Submodule.eq_of_le_of_finrank_eq hle' ?_
  rw [finrank_span_singleton hv]
  refine le_antisymm ?_ ?_
  · have := Submodule.finrank_mono hle'; rwa [finrank_span_singleton hv] at this
  · exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨f (b i), ⟨b i, rfl⟩⟩, fun h => hi (congrArg Subtype.val h)⟩

omit [FiniteDimensional ℂ V] in
/-- The line spanned by the roots of the reflection `b i ↦ θ b j`, `b j ↦ θ⁻¹ b i` is spanned by
`b i - θ b j`. -/
theorem range_one_sub_of_swap (b : OrthonormalBasis ι ℂ V) {r : V ≃ₗᵢ[ℂ] V} {i j : ι}
    (hij : i ≠ j) {θ : ℂ} (hθ0 : θ ≠ 0) (hri : r (b i) = θ • b j) (hrj : r (b j) = θ⁻¹ • b i)
    (hrk : ∀ k, k ≠ i → k ≠ j → r (b k) = b k) :
    LinearMap.range (1 - linMap r) = ℂ ∙ (b i - θ • b j) := by
  refine range_eq_span_of_le b (fun k => ?_) ⟨i, ?_⟩
  · simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply]
    by_cases hki : k = i
    · subst hki; rw [hri]; exact Submodule.mem_span_singleton_self _
    by_cases hkj : k = j
    · subst hkj; rw [hrj]
      exact Submodule.mem_span_singleton.mpr ⟨-θ⁻¹, by
        rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hθ0]; module⟩
    · rw [hrk k hki hkj, sub_self]; exact Submodule.zero_mem _
  · simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, hri, sub_ne_zero]
    intro h
    exact hij (eq_of_apply_basis_eq b (σ := 1) (k := j) (l := i) (c := 1) hθ0
      (by simpa using h.symm)).1.symm

omit [FiniteDimensional ℂ V] in
/-- `D_n^{(m)}` is the line system of the roots of the reflections of `G(m, m, n)`
[LT, §7.5]. -/
theorem rootLines_monomialGroup (b : OrthonormalBasis ι ℂ V) {m : ℕ} (hm : 0 < m) :
    rootLines (monomialGroup b m m) = dLines b m := by
  ext ℓ
  constructor
  · rintro ⟨r, hrM, hr, rfl⟩
    rcases (isReflection_iff_of_mem_monomialGroup b hm hrM).mp hr with
      ⟨i, θ, hθ1, hθ, -, -⟩ | ⟨i, j, θ, hij, hθ, hri, hrj, hrk⟩
    · rw [Nat.div_self hm, pow_one] at hθ; exact absurd hθ hθ1
    · have hθ0 : θ ≠ 0 := ne_zero_of_apply_basis_eq b hri
      exact ⟨i, j, hij, θ, hθ, range_one_sub_of_swap b hij hθ0 hri hrj hrk⟩
  · rintro ⟨h, j, hhj, ζ, hζ, rfl⟩
    have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow hm hζ
    have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
    let t : ι → ℂ := fun k => if k = h then ζ else if k = j then ζ⁻¹ else 1
    have ht : ∀ k, ‖t k‖ = 1 := fun k => by simp only [t]; split_ifs <;> simp [hζn]
    set r := monomial b t ht (Equiv.swap h j)
    have hri : r (b h) = ζ • b j := by simp [r, t]
    have hrj : r (b j) = ζ⁻¹ • b h := by simp [r, t, hhj.symm]
    have hrk : ∀ k, k ≠ h → k ≠ j → r (b k) = b k := fun k hkh hkj => by
      simp [r, t, hkh, hkj, Equiv.swap_apply_of_ne_of_ne hkh hkj]
    have hrM : r ∈ monomialGroup b m m := by
      refine ⟨Equiv.swap h j, t, fun k => ?_, ?_, fun k => monomial_apply_basis _ _ _ _ _⟩
      · simp only [t]; split_ifs <;> simp [hζ]
      · rw [Finset.prod_eq_mul h j hhj (fun c _ hc => by simp [t, hc.1, hc.2]) (by simp)
          (by simp)]
        simp [t, hhj.symm, hζ0]
    refine ⟨r, hrM, (isReflection_iff_of_mem_monomialGroup b hm hrM).mpr
      (Or.inr ⟨h, j, ζ, hhj, hζ, hri, hrj, hrk⟩), range_one_sub_of_swap b hhj hζ0 hri hrj hrk⟩

omit [FiniteDimensional ℂ V] in
/-- The reflections of `G(m, m, n)` have order two. -/
theorem orderOf_eq_two_of_mem_monomialGroup (b : OrthonormalBasis ι ℂ V) {m : ℕ} (hm : 0 < m)
    {r : V ≃ₗᵢ[ℂ] V} (hrM : r ∈ monomialGroup b m m) (hr : IsReflection (linMap r)) :
    orderOf r = 2 := by
  rcases (isReflection_iff_of_mem_monomialGroup b hm hrM).mp hr with
    ⟨i, θ, hθ1, hθ, -, -⟩ | ⟨i, j, θ, hij, -, hri, hrj, hrk⟩
  · rw [Nat.div_self hm, pow_one] at hθ; exact absurd hθ hθ1
  have hθ0 : θ ≠ 0 := ne_zero_of_apply_basis_eq b hri
  have hr2 : r ^ 2 = 1 := ext_basis b fun k => by
    rw [pow_two, LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_one,
      id]
    by_cases hki : k = i
    · subst hki; rw [hri, map_smul, hrj, smul_smul, mul_inv_cancel₀ hθ0, one_smul]
    by_cases hkj : k = j
    · subst hkj; rw [hrj, map_smul, hri, smul_smul, inv_mul_cancel₀ hθ0, one_smul]
    · rw [hrk k hki hkj, hrk k hki hkj]
  have hr1 : r ≠ 1 := by
    rintro rfl
    exact hij (eq_of_apply_basis_eq b (σ := 1) (k := j) (l := i) (c := 1) hθ0
      (by simpa using hri.symm)).1.symm
  exact orderOf_eq_prime hr2 hr1

/-- [LT, §7.5] `D_n^{(m)}` is a star-closed line system with `W(D_n^{(m)}) = G(m, m, n)`. -/
theorem dLines_spec (b : OrthonormalBasis ι ℂ V) {m : ℕ} (hm : 0 < m) :
    IsLineSystem (dLines b m) ∧ IsStarClosed (dLines b m) ∧
      lineReflectionGroup (dLines b m) = monomialGroup b m m := by
  rw [← rootLines_monomialGroup b hm]
  have h2 := fun r hrM hr => orderOf_eq_two_of_mem_monomialGroup b hm (r := r) hrM hr
  exact ⟨isLineSystem_rootLines, isStarClosed_rootLines h2,
    lineReflectionGroup_rootLines (isUnitaryReflectionGroup_monomialGroup b hm (dvd_refl m)) h2⟩

end Examples

section Stars

/-- If `|θ| = |1 + θ| = 1`, then `θ` is a primitive cube root of unity, that is,
`θ² + θ + 1 = 0` [LT, proof of Lemma 7.16]. -/
theorem sq_add_add_one_eq_zero_of_norm {θ : ℂ} (h1 : ‖θ‖ = 1) (h2 : ‖1 + θ‖ = 1) :
    θ ^ 2 + θ + 1 = 0 := by
  have hc : (starRingEnd ℂ) θ * θ = 1 := by rw [RCLike.conj_mul, h1]; simp
  have hc' : (starRingEnd ℂ) (1 + θ) * (1 + θ) = 1 := by rw [RCLike.conj_mul, h2]; simp
  have hθ0 : θ ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hconj : (starRingEnd ℂ) θ = θ⁻¹ := by
    field_simp; linear_combination hc
  rw [map_add, map_one, hconj] at hc'
  field_simp at hc'
  linear_combination hc'

omit [FiniteDimensional ℂ V] in
/-- [LT, Lemma 7.16] Let `a`, `b`, `v` be vectors with `(a, a) = (b, b) = (v, v) = 2`,
`(a, b) = -1` and `(a, v) = 1`, so that `⟨a⟩`, `⟨b⟩` lie in a star and `⟨v⟩` is at `60°` to `⟨a⟩`.
Suppose that `β = (b, v)` is `0` (case (i)) or a primitive cube root of unity (case (ii)). Then
there is an orthonormal family `f₀, f₁, f₂` with `a = f₀ - f₁`, `b = f₁ - f₂` and
`v = -f₁ + γ f₂`, where `γ = -1 - β`. (In the notation of [LT], whose form is linear in the first
argument, `γ = (b, v)`.) -/
theorem exists_orthonormal_of_star {a b v : V} (haa : inner ℂ a a = (2 : ℂ))
    (hbb : inner ℂ b b = (2 : ℂ)) (hvv : inner ℂ v v = (2 : ℂ)) (hab : inner ℂ a b = (-1 : ℂ))
    (hav : inner ℂ a v = (1 : ℂ))
    (hβ : inner ℂ b v = 0 ∨ (inner ℂ b v) ^ 2 + inner ℂ b v + 1 = 0) :
    ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ a = f 0 - f 1 ∧ b = f 1 - f 2 ∧
      v = -f 1 + (-1 - inner ℂ b v) • f 2 := by
  set β := inner ℂ b v with hβdef
  set γ : ℂ := -1 - β with hγdef
  have hba : inner ℂ b a = (-1 : ℂ) := by rw [← inner_conj_symm, hab]; simp
  have hva : inner ℂ v a = (1 : ℂ) := by rw [← inner_conj_symm, hav]; simp
  have hvb : inner ℂ v b = (starRingEnd ℂ) β := by rw [hβdef, ← inner_conj_symm]
  -- `|γ| = 1` and `γ ≠ 1`.
  obtain ⟨hγγ, hγ1⟩ : (starRingEnd ℂ) γ * γ = 1 ∧ γ - 1 ≠ 0 := by
    rcases hβ with h | h
    · rw [hγdef, h]; norm_num
    · have hβ3 : β ^ 3 = 1 := by linear_combination (β - 1) * h
      have hγn : ‖γ‖ = 1 := by
        have : γ = β ^ 2 := by rw [hγdef]; linear_combination -h
        rw [this, norm_pow, Complex.norm_eq_one_of_pow_eq_one hβ3 (by norm_num), one_pow]
      refine ⟨by rw [RCLike.conj_mul, hγn]; simp, ?_⟩
      rw [hγdef]; intro h0
      have : β = -2 := by linear_combination -h0
      rw [this] at h; norm_num at h
  have hcβ : (starRingEnd ℂ) β = -1 - (starRingEnd ℂ) γ := by rw [hγdef]; simp
  have hβγ : β = -1 - γ := by rw [hγdef]; ring
  clear_value γ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ * (γ - 1) = 1 := ⟨(γ - 1)⁻¹, inv_mul_cancel₀ hγ1⟩
  have hcδ : (starRingEnd ℂ) δ * ((starRingEnd ℂ) γ - 1) = 1 := by
    have := congrArg (starRingEnd ℂ) hδ; simpa using this
  set f₁ : V := δ • (v + γ • b) with hf₁
  have h11 : inner ℂ f₁ f₁ = (1 : ℂ) := by
    simp only [f₁, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hvv, hvb,
      hbb, ← hβdef, hβγ, map_sub, map_neg, map_one]
    linear_combination ((starRingEnd ℂ) δ * ((starRingEnd ℂ) γ - 1)) * hδ + hcδ -
      ((starRingEnd ℂ) δ * δ) * hγγ
  have ha1 : inner ℂ a f₁ = -1 := by
    simp only [f₁, inner_smul_right, inner_add_right, hav, hab]
    linear_combination -hδ
  have h1a : inner ℂ f₁ a = -1 := by rw [← inner_conj_symm, ha1]; simp
  have hb1 : inner ℂ b f₁ = 1 := by
    simp only [f₁, inner_smul_right, inner_add_right, hbb, ← hβdef, hβγ]
    linear_combination hδ
  have h1b : inner ℂ f₁ b = 1 := by rw [← inner_conj_symm, hb1]; simp
  refine ⟨![a + f₁, f₁, f₁ - b], ?_, by simp, by simp, ?_⟩
  · have e00 : inner ℂ (a + f₁) (a + f₁) = (1 : ℂ) := by
      rw [inner_add_left, inner_add_right, inner_add_right, haa, ha1, h1a, h11]; norm_num
    have e01 : inner ℂ (a + f₁) f₁ = (0 : ℂ) := by rw [inner_add_left, ha1, h11]; norm_num
    have e02 : inner ℂ (a + f₁) (f₁ - b) = (0 : ℂ) := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, ha1, hab, h11, h1b]; norm_num
    have e12 : inner ℂ f₁ (f₁ - b) = (0 : ℂ) := by rw [inner_sub_right, h11, h1b]; norm_num
    have e22 : inner ℂ (f₁ - b) (f₁ - b) = (1 : ℂ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h11, h1b, hb1, hbb]; norm_num
    have e10 : inner ℂ f₁ (a + f₁) = (0 : ℂ) := by rw [← inner_conj_symm, e01]; simp
    have e20 : inner ℂ (f₁ - b) (a + f₁) = (0 : ℂ) := by rw [← inner_conj_symm, e02]; simp
    have e21 : inner ℂ (f₁ - b) f₁ = (0 : ℂ) := by rw [← inner_conj_symm, e12]; simp
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, e00, e01,
        e02, e10, h11, e12, e20, e21, e22] <;> rfl
  · simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero]
    rw [show -f₁ + γ • (f₁ - b) = ((γ - 1) * δ) • (v + γ • b) - γ • b by
      simp only [hf₁]; module, mul_comm, hδ, one_smul]
    abel

/-- One step of star-closure: if `⟨w⟩` and `⟨x⟩` lie in a star-closed `N` and `(w, w) = 2`, then
`⟨x - (w, x) w⟩ ∈ N`. -/
theorem span_reflect_mem {N : Set (Submodule ℂ V)} (hN : IsStarClosed N) {w x : V}
    (hw : inner ℂ w w = (2 : ℂ)) (hwN : ℂ ∙ w ∈ N) (hxN : ℂ ∙ x ∈ N) :
    ℂ ∙ (x - inner ℂ w x • w) ∈ N := by
  have := hN _ hwN _ hxN
  rwa [Submodule.map_span, Set.image_singleton, linMap_apply,
    lineReflection_apply_of_inner_self_eq_two hw] at this

omit [FiniteDimensional ℂ V] in
theorem span_smul_mem {N : Set (Submodule ℂ V)} {x : V} {c : ℂ} (hc : c ≠ 0)
    (h : ℂ ∙ x ∈ N) : ℂ ∙ (c • x) ∈ N := by
  rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

omit [FiniteDimensional ℂ V] in
/-- The line of `f h - ζ f j` is the line of `f j - ζ⁻¹ f h`. -/
theorem span_sub_smul_comm {x y : V} {ζ : ℂ} (hζ : ζ ≠ 0) :
    ℂ ∙ (x - ζ • y) = ℂ ∙ (y - ζ⁻¹ • x) := by
  rw [show x - ζ • y = (-ζ) • (y - ζ⁻¹ • x) by
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hζ]; module]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (neg_ne_zero.mpr hζ)) _

set_option linter.unusedSimpArgs false in
/-- [LT, Lemma 7.16 (i)] Let `f₀, f₁, f₂` be orthonormal. A star-closed line system containing
the lines of `f₀ - f₁`, `f₁ - f₂` and `f₁ + f₂` contains `D_3^{(2)}`. -/
theorem dLines_two_subset {f : Fin 3 → V} (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (ha : ℂ ∙ (f 0 - f 1) ∈ N) (hb : ℂ ∙ (f 1 - f 2) ∈ N)
    (hv : ℂ ∙ (-f 1 + (-1 : ℂ) • f 2) ∈ N) : dLines f 2 ⊆ N := by
  have hff : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hb2 : inner ℂ (f 1 - f 2) (f 1 - f 2) = (2 : ℂ) := by
    simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; norm_num
  have hv2 : inner ℂ (-f 1 + (-1 : ℂ) • f 2) (-f 1 + (-1 : ℂ) • f 2) = (2 : ℂ) := by
    simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; norm_num
  -- The six lines `f h ∓ f j`, `h < j`.
  have l01m : ℂ ∙ (f 0 - (1 : ℂ) • f 1) ∈ N := by rwa [one_smul]
  have l12m : ℂ ∙ (f 1 - (1 : ℂ) • f 2) ∈ N := by rwa [one_smul]
  have l02m : ℂ ∙ (f 0 - (1 : ℂ) • f 2) ∈ N := by
    have := span_reflect_mem hN hb2 hb ha
    rwa [show f 0 - f 1 - inner ℂ (f 1 - f 2) (f 0 - f 1) • (f 1 - f 2) = f 0 - (1 : ℂ) • f 2 by
      simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; module] at this
  have l12p : ℂ ∙ (f 1 - (-1 : ℂ) • f 2) ∈ N := by
    have := span_smul_mem (c := -1) (by norm_num) hv
    rwa [show (-1 : ℂ) • (-f 1 + (-1 : ℂ) • f 2) = f 1 - (-1 : ℂ) • f 2 by module] at this
  have l02p : ℂ ∙ (f 0 - (-1 : ℂ) • f 2) ∈ N := by
    have := span_reflect_mem hN hv2 hv ha
    rwa [show f 0 - f 1 - inner ℂ (-f 1 + (-1 : ℂ) • f 2) (f 0 - f 1) • (-f 1 + (-1 : ℂ) • f 2) =
      f 0 - (-1 : ℂ) • f 2 by
      simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; module] at this
  have l01p : ℂ ∙ (f 0 - (-1 : ℂ) • f 1) ∈ N := by
    have := span_reflect_mem hN hv2 hv l02m
    rwa [show f 0 - (1 : ℂ) • f 2 - inner ℂ (-f 1 + (-1 : ℂ) • f 2) (f 0 - (1 : ℂ) • f 2) •
      (-f 1 + (-1 : ℂ) • f 2) = f 0 - (-1 : ℂ) • f 1 by
      simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; module] at this
  rintro _ ⟨h, j, hhj, ζ, hζ, rfl⟩
  have hζ' : ζ = 1 ∨ ζ = -1 := by
    have : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hinv : ∀ ζ : ℂ, ζ = 1 ∨ ζ = -1 → ζ⁻¹ = ζ := by
    rintro ζ (rfl | rfl) <;> norm_num
  fin_cases h <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hhj ⊢ <;>
    first
    | exact absurd rfl hhj
    | (rcases hζ' with rfl | rfl <;> assumption)
    | (rw [span_sub_smul_comm (by rcases hζ' with rfl | rfl <;> norm_num), hinv ζ hζ'];
       rcases hζ' with rfl | rfl <;> assumption)

set_option linter.unusedSimpArgs false in
/-- [LT, Lemma 7.16 (ii)] Let `f₀, f₁, f₂` be orthonormal and `β` a primitive cube root of unity,
`γ = -1 - β`. A star-closed line system containing the lines of `f₀ - f₁`, `f₁ - f₂` and
`-f₁ + γ f₂` contains `D_3^{(3)}`. -/
theorem dLines_three_subset {f : Fin 3 → V} (hf : Orthonormal ℂ f) {β : ℂ}
    (hβ : β ^ 2 + β + 1 = 0) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (ha : ℂ ∙ (f 0 - f 1) ∈ N) (hb : ℂ ∙ (f 1 - f 2) ∈ N)
    (hv : ℂ ∙ (-f 1 + (-1 - β) • f 2) ∈ N) : dLines f 3 ⊆ N := by
  have hff : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hβ3 : β ^ 3 = 1 := by linear_combination (β - 1) * hβ
  have hβn : ‖β‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hβ3 (by norm_num)
  have hβ0 : β ≠ 0 := fun h => by rw [h, norm_zero] at hβn; exact zero_ne_one hβn
  set γ := -1 - β with hγ
  have hγβ : γ = β ^ 2 := by rw [hγ]; linear_combination -hβ
  have hβγ : β * γ = 1 := by rw [hγβ]; linear_combination hβ3
  have hγ0 : γ ≠ 0 := right_ne_zero_of_mul_eq_one hβγ
  have hcβ : (starRingEnd ℂ) β = γ := by
    have : (starRingEnd ℂ) β * β = 1 := by rw [RCLike.conj_mul, hβn]; simp
    have h2 : (starRingEnd ℂ) β * β = γ * β := by rw [this, mul_comm, hβγ]
    exact mul_right_cancel₀ hβ0 h2
  have hcγ : (starRingEnd ℂ) γ = β := by
    rw [hγ, map_sub, map_neg, map_one, hcβ, hγ]; ring
  clear_value γ
  have hb2 : inner ℂ (f 1 - f 2) (f 1 - f 2) = (2 : ℂ) := by
    simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; norm_num
  have hv2 : inner ℂ (-f 1 + γ • f 2) (-f 1 + γ • f 2) = (2 : ℂ) := by
    simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]
    rw [hcγ]; linear_combination hβγ
  have hw2 : inner ℂ (-f 1 + β • f 2) (-f 1 + β • f 2) = (2 : ℂ) := by
    simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]
    rw [hcβ]; linear_combination hβγ
  -- The nine lines `f h - ζ f j`, `h < j`, `ζ ∈ {1, β, γ}`.
  have l01 : ℂ ∙ (f 0 - (1 : ℂ) • f 1) ∈ N := by rwa [one_smul]
  have l12 : ℂ ∙ (f 1 - (1 : ℂ) • f 2) ∈ N := by rwa [one_smul]
  have l02 : ℂ ∙ (f 0 - (1 : ℂ) • f 2) ∈ N := by
    have := span_reflect_mem hN hb2 hb ha
    rwa [show f 0 - f 1 - inner ℂ (f 1 - f 2) (f 0 - f 1) • (f 1 - f 2) = f 0 - (1 : ℂ) • f 2 by
      simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; module] at this
  have l12γ : ℂ ∙ (f 1 - γ • f 2) ∈ N := by
    have := span_smul_mem (c := -1) (by norm_num) hv
    rwa [show (-1 : ℂ) • (-f 1 + γ • f 2) = f 1 - γ • f 2 by module] at this
  have l12β : ℂ ∙ (f 1 - β • f 2) ∈ N := by
    have := span_smul_mem (c := β) hβ0 (span_reflect_mem hN hb2 hb hv)
    have e : inner ℂ (f 1 - f 2) (-f 1 + γ • f 2) = β := by
      simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; rw [hγ]; ring
    rwa [e, show β • (-f 1 + γ • f 2 - β • (f 1 - f 2)) = f 1 - β • f 2 by
      linear_combination (norm := module) -(hβ • f 1) + hβγ • f 2 + hβ • f 2] at this
  have hw : ℂ ∙ (-f 1 + β • f 2) ∈ N := by
    have := span_smul_mem (c := -1) (by norm_num) l12β
    rwa [show (-1 : ℂ) • (f 1 - β • f 2) = -f 1 + β • f 2 by module] at this
  have l02γ : ℂ ∙ (f 0 - γ • f 2) ∈ N := by
    have := span_reflect_mem hN hv2 hv ha
    rwa [show f 0 - f 1 - inner ℂ (-f 1 + γ • f 2) (f 0 - f 1) • (-f 1 + γ • f 2) =
      f 0 - γ • f 2 by simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; module] at this
  have l02β : ℂ ∙ (f 0 - β • f 2) ∈ N := by
    have := span_reflect_mem hN hw2 hw ha
    rwa [show f 0 - f 1 - inner ℂ (-f 1 + β • f 2) (f 0 - f 1) • (-f 1 + β • f 2) =
      f 0 - β • f 2 by simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; module] at this
  have l01β : ℂ ∙ (f 0 - β • f 1) ∈ N := by
    have := span_reflect_mem hN hv2 hv l02
    have e : inner ℂ (-f 1 + γ • f 2) (f 0 - (1 : ℂ) • f 2) = -β := by
      simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; rw [hcγ]; ring
    rwa [e, show f 0 - (1 : ℂ) • f 2 - (-β) • (-f 1 + γ • f 2) = f 0 - β • f 1 by
      linear_combination (norm := module) hβγ • f 2] at this
  have l01γ : ℂ ∙ (f 0 - γ • f 1) ∈ N := by
    have := span_reflect_mem hN hw2 hw l02
    have e : inner ℂ (-f 1 + β • f 2) (f 0 - (1 : ℂ) • f 2) = -γ := by
      simp +decide only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, hff, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, neg_neg, neg_zero, add_zero, zero_add, map_neg, map_one]; rw [hcβ]; ring
    rwa [e, show f 0 - (1 : ℂ) • f 2 - (-γ) • (-f 1 + β • f 2) = f 0 - γ • f 1 by
      linear_combination (norm := module) hβγ • f 2] at this
  rintro _ ⟨h, j, hhj, ζ, hζ, rfl⟩
  have hζ' : ζ = 1 ∨ ζ = β ∨ ζ = γ := by
    have hs : β + γ + 1 = 0 := by rw [hγ]; ring
    have : (ζ - 1) * ((ζ - β) * (ζ - γ)) = 0 := by
      linear_combination hζ - ((ζ - 1) * ζ) * hs + (ζ - 1) * hβγ
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  have hinvβ : β⁻¹ = γ := inv_eq_of_mul_eq_one_right hβγ
  have hinvγ : γ⁻¹ = β := inv_eq_of_mul_eq_one_left hβγ
  have hζ0 : ζ ≠ 0 := by rcases hζ' with rfl | rfl | rfl <;> simp [hβ0, hγ0]
  fin_cases h <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hhj ⊢ <;>
    first
    | exact absurd rfl hhj
    | (rcases hζ' with rfl | rfl | rfl <;> assumption)
    | (rw [span_sub_smul_comm hζ0]
       rcases hζ' with rfl | rfl | rfl
       · rw [inv_one]; assumption
       · rw [hinvβ]; assumption
       · rw [hinvγ]; assumption)

omit [FiniteDimensional ℂ V] in
/-- Coordinates of a vector in the span of an orthonormal family `f₀, f₁, f₂`. -/
theorem exists_coord_three {f : Fin 3 → V} (hf : Orthonormal ℂ f) {v : V}
    (hv : v ∈ span ℂ (Set.range f)) :
    ∃ c : Fin 3 → ℂ, (∀ h, inner ℂ (f h) v = c h) ∧
      ‖v‖ ^ 2 = ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 + ‖c 2‖ ^ 2 := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  have hff : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hx : ∀ h, inner ℂ (f h) (∑ i, c i • f i) = c h := fun h => by
    rw [inner_sum]; simp [inner_smul_right, hff]
  refine ⟨c, hx, ?_⟩
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  conv_lhs => rw [Fin.sum_univ_three]
  simp +decide only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hff,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  rw [Complex.mul_conj', Complex.mul_conj', Complex.mul_conj']
  simp only [RCLike.re_to_complex, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Theorem 7.18] `D_3^{(2)}` has no simple extension in its span: no nonzero
vector of the span of `f₀, f₁, f₂` is at `60°` or `90°` to every line of `D_3^{(2)}`. ([LT]
argue with coordinates; we sum `|x_h - x_j|² + |x_h + x_j|² = 2(|x_h|² + |x_j|²)` over the
three pairs.) -/
theorem false_of_dLines_two {f : Fin 3 → V} (hf : Orthonormal ℂ f) {v : V}
    (hv : v ∈ span ℂ (Set.range f)) (hv0 : v ≠ 0)
    (hang : ∀ h j, h ≠ j → ∀ ζ : ℂ, ζ ^ 2 = 1 →
      ‖inner ℂ (f h - ζ • f j) v‖ ^ 2 = 0 ∨ ‖inner ℂ (f h - ζ • f j) v‖ ^ 2 = ‖v‖ ^ 2 / 2) :
    False := by
  obtain ⟨c, hx, hn⟩ := exists_coord_three hf hv
  have hval : ∀ h j (ζ : ℂ), inner ℂ (f h - ζ • f j) v = c h - (starRingEnd ℂ) ζ * c j :=
    fun h j ζ => by rw [inner_sub_left, inner_smul_left, hx, hx]
  have hn0 : 0 ≤ ‖v‖ ^ 2 := by positivity
  -- For each pair, `2 (|c h|² + |c j|²) ≤ ‖v‖²`.
  have hpair : ∀ h j, h ≠ j → 2 * (‖c h‖ ^ 2 + ‖c j‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    intro h j hhj
    have h1 := hang h j hhj 1 (by norm_num)
    have h2 := hang h j hhj (-1) (by norm_num)
    rw [hval] at h1 h2
    simp only [map_one, one_mul, map_neg, neg_mul, sub_neg_eq_add] at h1 h2
    have hpar := parallelogram_law_with_norm ℂ (c h) (c j)
    have b1 : ‖c h - c j‖ ^ 2 ≤ ‖v‖ ^ 2 / 2 := by rcases h1 with h1 | h1 <;> linarith
    have b2 : ‖c h + c j‖ ^ 2 ≤ ‖v‖ ^ 2 / 2 := by rcases h2 with h2 | h2 <;> linarith
    nlinarith
  have p01 := hpair 0 1 (by decide)
  have p02 := hpair 0 2 (by decide)
  have p12 := hpair 1 2 (by decide)
  have : ‖v‖ ^ 2 = 0 := by linarith
  exact hv0 (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Theorem 7.18] `D_3^{(3)}` has no simple extension in its span. (We sum
`|x_h - ζ x_j|²` over the cube roots of unity `ζ`.) -/
theorem false_of_dLines_three {f : Fin 3 → V} (hf : Orthonormal ℂ f) {v : V}
    (hv : v ∈ span ℂ (Set.range f)) (hv0 : v ≠ 0)
    (hang : ∀ h j, h ≠ j → ∀ ζ : ℂ, ζ ^ 3 = 1 →
      ‖inner ℂ (f h - ζ • f j) v‖ ^ 2 = 0 ∨ ‖inner ℂ (f h - ζ • f j) v‖ ^ 2 = ‖v‖ ^ 2 / 2) :
    False := by
  obtain ⟨c, hx, hn⟩ := exists_coord_three hf hv
  have hval : ∀ h j (ζ : ℂ), inner ℂ (f h - ζ • f j) v = c h - (starRingEnd ℂ) ζ * c j :=
    fun h j ζ => by rw [inner_sub_left, inner_smul_left, hx, hx]
  have hn0 : 0 ≤ ‖v‖ ^ 2 := by positivity
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hωq : ω ^ 2 + ω + 1 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using this
  have hωn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω3 (by norm_num)
  have hcω : (starRingEnd ℂ) ω = ω ^ 2 := by
    have h1 : (starRingEnd ℂ) ω * ω = 1 := by rw [RCLike.conj_mul, hωn]; simp
    have hω0 : ω ≠ 0 := hω.ne_zero (by norm_num)
    have : (starRingEnd ℂ) ω * ω = ω ^ 2 * ω := by rw [h1]; linear_combination -hω3
    exact mul_right_cancel₀ hω0 this
  have hcω2 : (starRingEnd ℂ) (ω ^ 2) = ω := by
    rw [map_pow, hcω]; linear_combination ω * hω3
  -- `|x - y|² + |x - ω² y|² + |x - ω y|² = 3 (|x|² + |y|²)`.
  have hsum : ∀ x y : ℂ, ‖x - y‖ ^ 2 + ‖x - ω ^ 2 * y‖ ^ 2 + ‖x - ω * y‖ ^ 2 =
      3 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have key : ((‖x - y‖ ^ 2 + ‖x - ω ^ 2 * y‖ ^ 2 + ‖x - ω * y‖ ^ 2 : ℝ) : ℂ) =
        ((3 * (‖x‖ ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      simp only [← Complex.conj_mul', map_sub, map_mul, hcω, hcω2]
      linear_combination (-((starRingEnd ℂ) x * y) - (starRingEnd ℂ) y * x) * hωq +
        (2 * (starRingEnd ℂ) y * y) * hω3
    exact_mod_cast key
  have hpair : ∀ h j, h ≠ j → 3 * (‖c h‖ ^ 2 + ‖c j‖ ^ 2) ≤ 3 * (‖v‖ ^ 2 / 2) := by
    intro h j hhj
    have h1 := hang h j hhj 1 (by norm_num)
    have h2 := hang h j hhj ω hω3
    have h3 := hang h j hhj (ω ^ 2) (by rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3,
      one_pow])
    rw [hval] at h1 h2 h3
    simp only [map_one, one_mul, hcω, hcω2] at h1 h2 h3
    have := hsum (c h) (c j)
    have b1 : ‖c h - c j‖ ^ 2 ≤ ‖v‖ ^ 2 / 2 := by rcases h1 with h1 | h1 <;> linarith
    have b2 : ‖c h - ω ^ 2 * c j‖ ^ 2 ≤ ‖v‖ ^ 2 / 2 := by
      rcases h2 with h2 | h2 <;> linarith
    have b3 : ‖c h - ω * c j‖ ^ 2 ≤ ‖v‖ ^ 2 / 2 := by
      rcases h3 with h3 | h3 <;> linarith
    linarith
  have p01 := hpair 0 1 (by decide)
  have p02 := hpair 0 2 (by decide)
  have p12 := hpair 1 2 (by decide)
  have : ‖v‖ ^ 2 = 0 := by linarith
  exact hv0 (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))

end Stars

end ComplexReflectionGroup
