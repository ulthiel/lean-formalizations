/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.TernarySystems

/-!
# Reflections of orders two and three

Let `G` be a finite primitive group of unitary transformations of a space of dimension at least
`3` containing reflections `s` of order `3` and `t` of order `2`, with unit roots `a` and `b`.
Lemma 8.19 (i) of [LT], applied to `s` and `tst⁻¹`, whose root is `t(a)`, shows that
`y = |(a, b)|²` is one of `0`, `1/2`, `1` and `(3 ± √3)/6` (`isMixedValue`).

In the coordinates of an orthonormal frame `f` this bound decides where `b` can lie. If the tall
roots of the reflections of order `3` form `L₃(f)`, the line of `b` belongs to `D_3^{(3)}(f)`
(`mem_dLines_of_l3`); if they form `L₄(f)`, there is no such `b` (`false_of_l4`). A nonempty set of
lines of `D_3^{(3)}(f)` with the closure properties of the lines of the reflections of order `2`
is all of `D_3^{(3)}(f)` (`dLines_subset_of_closed`). These are the steps of the proof of
[LT, Theorem 8.26 (ii)], the case of primitive groups with reflections of orders `2` and `3`, in
`eq_reflGroup_of_order_three` (`PrimitiveRankThree`).

## Comparison with the literature

[LT] prove Theorem 8.26 (ii) with Lemma 8.19 (ii), which gives `y = 1/2` for non-commuting `s`,
`t` and rests on the classification of the primitive reflection groups of rank `2`. The weaker
statement `isMixedValue` suffices.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

/-- The possible values of `|(a, b)|²` for unit roots `a` of a reflection of order `3` and `b`
of a reflection of order `2` in a finite primitive group of rank at least `3`. -/
def IsMixedValue (y : ℝ) : Prop :=
  y = 0 ∨ y = 1 / 2 ∨ y = 1 ∨ y = (3 + √3) / 6 ∨ y = (3 - √3) / 6

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]

/-- Let `s` be a reflection of order `3` with unit root `a` and `t` a reflection of order `2`
with unit root `b` in a finite primitive group `G`, `dim V ≥ 3`. Then `|(a, b)|²` is one of
`0`, `1/2`, `1` and `(3 ± √3)/6`. -/
theorem isMixedValue (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 3 ≤ finrank ℂ V) {s t : V ≃ₗᵢ[ℂ] V} (hsG : s ∈ G) (htG : t ∈ G) {a b : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hsa : s a = ζ • a) (hsfix : ∀ v, inner ℂ a v = 0 → s v = v)
    (ht : ∀ x, t x = x + ((-1 - 1) * inner ℂ b x) • b) :
    IsMixedValue (‖inner ℂ a b‖ ^ 2) := by
  set y : ℝ := ‖inner ℂ a b‖ ^ 2 with hy
  have hab : inner ℂ b a * inner ℂ a b = (y : ℂ) := by
    rw [← inner_conj_symm b a, RCLike.conj_mul]; simp only [y]; push_cast; rfl
  have haa : inner ℂ a a = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) a b
    rw [ha, hb, one_mul] at this
    have := norm_nonneg (inner ℂ a b)
    simp only [y]; nlinarith
  have hata : inner ℂ a (t a) = ((1 - 2 * y : ℝ) : ℂ) := by
    rw [ht, inner_add_right, inner_smul_right, haa]; push_cast; linear_combination (-2) * hab
  have hta : ‖t a‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ha]
  have huG : t * s * t⁻¹ ∈ G := G.mul_mem (G.mul_mem htG hsG) (G.inv_mem htG)
  have hua : (t * s * t⁻¹) (t a) = ζ • t a := by
    simp [LinearIsometryEquiv.coe_inv, hsa]
  have hufix : ∀ v, inner ℂ (t a) v = 0 → (t * s * t⁻¹) v = v := by
    intro v hv
    have h' : inner ℂ a (t⁻¹ v) = 0 := by
      rw [← LinearIsometryEquiv.inner_map_map t, LinearIsometryEquiv.coe_inv,
        LinearIsometryEquiv.apply_symm_apply]
      exact hv
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hsfix _ h']
    rw [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
  have hn : ‖inner ℂ a (t a)‖ = |1 - 2 * y| := by
    rw [hata, Complex.norm_real, Real.norm_eq_abs]
  by_cases h0 : inner ℂ a (t a) = 0
  · right; left
    rw [hata] at h0
    have : (1 - 2 * y : ℝ) = 0 := by exact_mod_cast h0
    linarith
  by_cases h1 : ‖inner ℂ a (t a)‖ < 1
  · have e := norm_inner_sq_of_order_three hG hV hsG huG ha hta hζ hζ hsa hsfix hua hufix h0 h1
    rw [hn, sq_abs] at e
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : (y - (3 + √3) / 6) * (y - (3 - √3) / 6) = 0 := by
      linear_combination e / 4 - h3 / 36
    rcases mul_eq_zero.mp this with h | h
    · right; right; right; left; linarith
    · right; right; right; right; linarith
  · push Not at h1
    rw [hn] at h1
    rcases le_abs'.mp h1 with h | h
    · right; right; left; linarith
    · left; linarith

section Coordinates

theorem sqrt_three_bounds : 1.732 < √3 ∧ √3 < 1.7321 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- A nonzero value of `IsMixedValue` is `1/2`, `(3 - √3)/6` or at least `(3 + √3)/6`. -/
theorem isMixedValue_cases {a : ℝ} (ha : IsMixedValue a) (ha0 : a ≠ 0) :
    a = 1 / 2 ∨ a = (3 - √3) / 6 ∨ (3 + √3) / 6 ≤ a := by
  obtain ⟨l, u⟩ := sqrt_three_bounds
  rcases ha with h | h | h | h | h
  · exact absurd h ha0
  · exact Or.inl h
  · right; right; linarith
  · right; right; linarith
  · exact Or.inr (Or.inl h)

theorem IsMixedValue.nonneg {a : ℝ} (ha : IsMixedValue a) : 0 ≤ a := by
  obtain ⟨l, u⟩ := sqrt_three_bounds
  rcases ha with h | h | h | h | h <;> linarith

/-- Three nonzero values of `IsMixedValue` and a fourth do not sum to `1`. -/
theorem three_nonzero_false {a b c d : ℝ} (ha : IsMixedValue a) (hb : IsMixedValue b)
    (hc : IsMixedValue c) (hd : IsMixedValue d) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hs : a + b + c + d = 1) : False := by
  obtain ⟨l, u⟩ := sqrt_three_bounds
  have d0 := hd.nonneg
  rcases isMixedValue_cases ha ha0 with h | h | h <;>
  rcases isMixedValue_cases hb hb0 with h' | h' | h' <;>
  rcases isMixedValue_cases hc hc0 with h'' | h'' | h'' <;>
  first
  | linarith only [h, h', h'', d0, hs, l, u]
  | rcases hd with k | k | k | k | k <;> linarith only [h, h', h'', k, hs, l, u]

/-- If `y ≠ 0` is a value of `IsMixedValue`, then `y / 3` is not. -/
theorem not_isMixedValue_div_three {y : ℝ} (hy : IsMixedValue y) (hy0 : y ≠ 0) :
    ¬ IsMixedValue (y / 3) := by
  obtain ⟨l, u⟩ := sqrt_three_bounds
  intro h
  rcases hy with k | k | k | k | k
  · exact hy0 k
  all_goals rcases h with h | h | h | h | h
  all_goals linarith

/-- The values `z` with `(z - 1)² ≤ 1` for which `z / 3` is a value of `IsMixedValue`. -/
theorem mixed_third_cases {z : ℝ} (h : IsMixedValue (z / 3)) (hz : (z - 1) ^ 2 ≤ 1) :
    z = 0 ∨ z = 3 / 2 ∨ z = (3 - √3) / 2 := by
  obtain ⟨l, u⟩ := sqrt_three_bounds
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases h with h | h | h | h | h
  · left; linarith
  · right; left; linarith
  · exfalso; nlinarith
  · exfalso
    have : z = (3 + √3) / 2 := by linarith
    subst this; nlinarith
  · right; right; linarith

/-- For complex `u`, `w` with `‖w‖ = 1`: `(‖u + w v‖² - ‖u‖² - ‖v‖²)² ≤ 4 ‖u‖² ‖v‖²`. -/
theorem sq_norm_add_sub_le {u v w : ℂ} (hw : ‖w‖ = 1) :
    (‖u + w * v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 ≤ 4 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have e : ‖u + w * v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2 = 2 * (u * starRingEnd ℂ (w * v)).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
      Complex.normSq_mul, ← Complex.sq_norm w, hw]
    ring
  rw [e]
  have h1 := Complex.abs_re_le_norm (u * starRingEnd ℂ (w * v))
  rw [norm_mul, Complex.norm_conj, norm_mul, hw, one_mul] at h1
  have h2 : (u * starRingEnd ℂ (w * v)).re ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

/-- `‖u + v‖² + ‖u + ω v‖² + ‖u + ω² v‖² = 3 (‖u‖² + ‖v‖²)`. -/
theorem sum_sq_norm_omega (u v : ℂ) :
    ‖u + omegaC ^ 0 * v‖ ^ 2 + ‖u + omegaC ^ 1 * v‖ ^ 2 + ‖u + omegaC ^ 2 * v‖ ^ 2 =
      3 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hw : ∀ m : ℕ, ‖omegaC ^ m‖ = 1 := fun m => by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one omegaC_cube (by norm_num), one_pow]
  have e : ∀ m : ℕ, ‖u + omegaC ^ m * v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * starRingEnd ℂ (omegaC ^ m * v)).re := fun m => by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
      Complex.normSq_mul, ← Complex.sq_norm (omegaC ^ m), hw]
    ring
  rw [e, e, e]
  have hz : u * starRingEnd ℂ (omegaC ^ 0 * v) + u * starRingEnd ℂ (omegaC ^ 1 * v) +
      u * starRingEnd ℂ (omegaC ^ 2 * v) = 0 := by
    simp only [map_mul, map_pow, conj_omegaC]
    linear_combination (u * starRingEnd ℂ v) * omegaC_sq_add +
      u * starRingEnd ℂ v * omegaC * omegaC_cube
  have := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.zero_re] at this
  linarith

/-- Let `‖u‖² + ‖v‖² = 1`, where the numbers `‖u + ωᵐ v‖² / 3` (`m < 3`) are values of
`IsMixedValue`. Then `u + ωᵐ v = 0` for some `m < 3`. -/
theorem exists_add_omega_eq_zero {u v : ℂ} (hs : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1)
    (hz : ∀ m < 3, IsMixedValue (‖u + omegaC ^ m * v‖ ^ 2 / 3)) :
    ∃ m < 3, u + omegaC ^ m * v = 0 := by
  obtain ⟨l, u'⟩ := sqrt_three_bounds
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw : ∀ m : ℕ, ‖omegaC ^ m‖ = 1 := fun m => by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one omegaC_cube (by norm_num), one_pow]
  set p := ‖u‖ ^ 2
  set q := ‖v‖ ^ 2
  have hb : ∀ m : ℕ, (‖u + omegaC ^ m * v‖ ^ 2 - 1) ^ 2 ≤ 4 * p * q := fun m => by
    have := sq_norm_add_sub_le (u := u) (v := v) (hw m)
    rwa [show ‖u + omegaC ^ m * v‖ ^ 2 - p - q = ‖u + omegaC ^ m * v‖ ^ 2 - 1 by linarith] at this
  have hpq : 4 * p * q ≤ 1 := by nlinarith [sq_nonneg (p - q)]
  have hS := sum_sq_norm_omega u v
  rw [hs] at hS
  have c0 := mixed_third_cases (hz 0 (by norm_num)) ((hb 0).trans hpq)
  have c1 := mixed_third_cases (hz 1 (by norm_num)) ((hb 1).trans hpq)
  have c2 := mixed_third_cases (hz 2 (by norm_num)) ((hb 2).trans hpq)
  have hz0 : ∀ m : ℕ, ‖u + omegaC ^ m * v‖ ^ 2 = 0 → ∃ m < 3, u + omegaC ^ m * v = 0 := by
    intro m hm
    refine ⟨m % 3, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← Nat.div_add_mod m 3, pow_add, pow_mul, omegaC_cube, one_pow, one_mul] at hm
    simpa using hm
  rcases c0 with c0 | c0 | c0
  · exact hz0 0 c0
  all_goals rcases c1 with c1 | c1 | c1
  all_goals try exact hz0 1 c1
  all_goals rcases c2 with c2 | c2 | c2
  all_goals try exact hz0 2 c2
  all_goals exfalso; linarith

/-- Coordinates in `L₃`: if `Σ |xᵢ|² = 1` and the values `|xᵢ|²` and
`|x₀ + ωᵖ x₁ + ω^q x₂|² / 3` all satisfy `IsMixedValue`, then one coordinate vanishes and the
other two satisfy `x + ωᵐ x' = 0`. -/
theorem l3_coords {x0 x1 x2 : ℂ} (hs : ‖x0‖ ^ 2 + ‖x1‖ ^ 2 + ‖x2‖ ^ 2 = 1)
    (h0 : IsMixedValue (‖x0‖ ^ 2)) (h1 : IsMixedValue (‖x1‖ ^ 2)) (h2 : IsMixedValue (‖x2‖ ^ 2))
    (hpq : ∀ p < 3, ∀ q < 3,
      IsMixedValue (‖x0 + omegaC ^ p * x1 + omegaC ^ q * x2‖ ^ 2 / 3)) :
    (x0 = 0 ∧ ∃ m < 3, x1 + omegaC ^ m * x2 = 0) ∨ (x1 = 0 ∧ ∃ m < 3, x0 + omegaC ^ m * x2 = 0) ∨
      (x2 = 0 ∧ ∃ m < 3, x0 + omegaC ^ m * x1 = 0) := by
  by_cases e0 : x0 = 0
  · subst e0
    refine Or.inl ⟨rfl, exists_add_omega_eq_zero (by simpa using hs) fun m hm => ?_⟩
    simpa using hpq 0 (by norm_num) m hm
  by_cases e1 : x1 = 0
  · subst e1
    refine Or.inr (Or.inl ⟨rfl, exists_add_omega_eq_zero (by simpa using hs) fun m hm => ?_⟩)
    simpa using hpq 0 (by norm_num) m hm
  by_cases e2 : x2 = 0
  · subst e2
    refine Or.inr (Or.inr ⟨rfl, exists_add_omega_eq_zero (by simpa using hs) fun m hm => ?_⟩)
    simpa using hpq m hm 0 (by norm_num)
  exact (three_nonzero_false h0 h1 h2 (Or.inl rfl) (by simpa using e0) (by simpa using e1)
    (by simpa using e2) (by linarith)).elim

/-- Coordinates in `L₄`: there are no `x₀, …, x₃` with `Σ |xᵢ|² = 1` such that the values
`|xᵢ|²`, `|x₀ + x₁ + x₂|² / 3`, `|x₁ - x₂ - x₃|² / 3`, `|x₂ - x₀ - x₃|² / 3` and
`|x₀ - x₁ - x₃|² / 3` all satisfy `IsMixedValue`. -/
theorem l4_coords_false {x0 x1 x2 x3 : ℂ}
    (hs : ‖x0‖ ^ 2 + ‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖x3‖ ^ 2 = 1)
    (h0 : IsMixedValue (‖x0‖ ^ 2)) (h1 : IsMixedValue (‖x1‖ ^ 2)) (h2 : IsMixedValue (‖x2‖ ^ 2))
    (h3 : IsMixedValue (‖x3‖ ^ 2)) (t3 : IsMixedValue (‖x0 + x1 + x2‖ ^ 2 / 3))
    (t0 : IsMixedValue (‖x1 - x2 - x3‖ ^ 2 / 3)) (t1 : IsMixedValue (‖x2 - x0 - x3‖ ^ 2 / 3))
    (t2 : IsMixedValue (‖x0 - x1 - x3‖ ^ 2 / 3)) : False := by
  have n : ∀ x : ℂ, x ≠ 0 → ‖x‖ ^ 2 ≠ 0 := fun x hx => by simpa using hx
  by_cases e0 : x0 = 0 <;> by_cases e1 : x1 = 0 <;> by_cases e2 : x2 = 0 <;>
    by_cases e3 : x3 = 0 <;>
    (try simp only [e0, e1, e2, e3, add_zero, zero_add, sub_zero, zero_sub, norm_neg, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hs t0 t1 t2 t3 h0 h1 h2 h3) <;>
    first
    | (norm_num at hs; done)
    | exact three_nonzero_false h0 h1 h2 h3 (n _ e0) (n _ e1) (n _ e2) (by linarith)
    | exact three_nonzero_false h0 h1 h3 h2 (n _ e0) (n _ e1) (n _ e3) (by linarith)
    | exact three_nonzero_false h0 h2 h3 h1 (n _ e0) (n _ e2) (n _ e3) (by linarith)
    | exact three_nonzero_false h1 h2 h3 h0 (n _ e1) (n _ e2) (n _ e3) (by linarith)
    | exact not_isMixedValue_div_three h0 (n _ e0) t3
    | exact not_isMixedValue_div_three h0 (n _ e0) t1
    | exact not_isMixedValue_div_three h0 (n _ e0) t2
    | exact not_isMixedValue_div_three h1 (n _ e1) t3
    | exact not_isMixedValue_div_three h1 (n _ e1) t2
    | exact not_isMixedValue_div_three h2 (n _ e2) t3
    | exact not_isMixedValue_div_three h3 (n _ e3) t0

end Coordinates

section Lines

theorem norm_omegaC_pow (m : ℕ) : ‖omegaC ^ m‖ = 1 := by
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one omegaC_cube (by norm_num), one_pow]

theorem sq_norm_thetaC : ‖thetaC‖ ^ 2 = 3 := by
  have := thetaC_conj_mul
  rw [Complex.conj_mul'] at this
  exact_mod_cast this

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Theorem 8.26 (ii)] Let `b` be a unit vector in the span of the orthonormal
family `f₀, f₁, f₂` such that `|(a, b)|² / 3` satisfies `IsMixedValue` for every tall root `a`
of `L₃(f)`. Then the line of `b` belongs to `D_3^{(3)}(f)`. -/
theorem mem_dLines_of_l3 {f : Fin 3 → V} (hf : Orthonormal ℂ f) {b : V} (hb : ‖b‖ = 1)
    (hbs : b ∈ span ℂ (Set.range f))
    (H : ∀ a : V, inner ℂ a a = (3 : ℂ) → ℂ ∙ a ∈ l3Lines f →
      IsMixedValue (‖inner ℂ a b‖ ^ 2 / 3)) :
    ℂ ∙ b ∈ dLines f 3 := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hii : ∀ i, inner ℂ (f i) (f i) = (1 : ℂ) := fun i => by rw [hee, ite_eq_left rfl]
  have hij : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i j h => by rw [hee, ite_eq_right h]
  obtain ⟨c, hc, hn⟩ := exists_coord_three hf hbs
  obtain ⟨d, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hbs
  have hcd : ∀ i, d i = c i := fun i => by
    rw [← hc i, inner_sum]; simp [inner_smul_right, hee]
  rw [Fin.sum_univ_three, hcd, hcd, hcd] at *
  rw [hb, one_pow] at hn
  -- The coordinates.
  have hcoord : ∀ i, IsMixedValue (‖c i‖ ^ 2) := by
    intro i
    have h := H (thetaC • f i) (inner_theta_smul (hii i)) (by
      rw [span_theta_smul]; exact Or.inl ⟨i, rfl⟩)
    rwa [inner_smul_left, hc i, norm_mul,
      Complex.norm_conj, mul_pow, sq_norm_thetaC, mul_div_cancel_left₀ _ (by norm_num)] at h
  have hconj : ∀ p : ℕ, starRingEnd ℂ (omegaC ^ (2 * p)) = omegaC ^ p := fun p => by
    rw [map_pow, conj_omegaC, ← pow_mul, show 2 * (2 * p) = p + 3 * p by ring, pow_add, pow_mul,
      omegaC_cube, one_pow, mul_one]
  have hpq : ∀ p < 3, ∀ q < 3,
      IsMixedValue (‖c 0 + omegaC ^ p * c 1 + omegaC ^ q * c 2‖ ^ 2 / 3) := by
    intro p _ q _
    set a := f 0 + omegaC ^ (2 * p) • f 1 + omegaC ^ (2 * q) • f 2
    have haa : inner ℂ a a = (3 : ℂ) := by
      simp only [a, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hii,
        hij 0 1 (by decide), hij 0 2 (by decide), hij 1 0 (by decide), hij 1 2 (by decide),
        hij 2 0 (by decide), hij 2 1 (by decide)]
      have hn1 : ∀ m : ℕ, omegaC ^ m * starRingEnd ℂ (omegaC ^ m) = 1 := fun m => by
        rw [Complex.mul_conj', norm_omegaC_pow]; simp
      linear_combination hn1 (2 * p) + hn1 (2 * q)
    have h := H a haa (Or.inr ⟨(2 * p, 2 * q), rfl⟩)
    have hab : inner ℂ a (c 0 • f 0 + c 1 • f 1 + c 2 • f 2) =
        c 0 + omegaC ^ p * c 1 + omegaC ^ q * c 2 := by
      simp only [a, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hii,
        hij 0 1 (by decide), hij 0 2 (by decide), hij 1 0 (by decide), hij 1 2 (by decide),
        hij 2 0 (by decide), hij 2 1 (by decide), hconj]
      ring
    rwa [hab] at h
  have hb0 : ∀ x : ℂ, ∀ v : V, x • v = c 0 • f 0 + c 1 • f 1 + c 2 • f 2 →
      ℂ ∙ (c 0 • f 0 + c 1 • f 1 + c 2 • f 2) = ℂ ∙ v := by
    intro x v hxv
    have hx : x ≠ 0 := by
      rintro rfl; rw [zero_smul] at hxv
      rw [← hxv] at hb; simp at hb
    rw [← hxv, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hx)]
  rcases l3_coords (by linarith) (hcoord 0) (hcoord 1) (hcoord 2) hpq with
    ⟨h0, m, -, hm⟩ | ⟨h1, m, -, hm⟩ | ⟨h2, m, -, hm⟩
  · refine ⟨2, 1, by decide, omegaC ^ m, by rw [← pow_mul, mul_comm, pow_mul, omegaC_cube,
      one_pow], hb0 (c 2) _ ?_⟩
    rw [h0, show c 1 = -(omegaC ^ m * c 2) by linear_combination hm]
    module
  · refine ⟨2, 0, by decide, omegaC ^ m, by rw [← pow_mul, mul_comm, pow_mul, omegaC_cube,
      one_pow], hb0 (c 2) _ ?_⟩
    rw [h1, show c 0 = -(omegaC ^ m * c 2) by linear_combination hm]
    module
  · refine ⟨1, 0, by decide, omegaC ^ m, by rw [← pow_mul, mul_comm, pow_mul, omegaC_cube,
      one_pow], hb0 (c 1) _ ?_⟩
    rw [h2, show c 0 = -(omegaC ^ m * c 1) by linear_combination hm]
    module

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Theorem 8.26 (ii)] There is no unit vector `b` in the span of the orthonormal
family `f₀, …, f₃` such that `|(a, b)|² / 3` satisfies `IsMixedValue` for every tall root `a`
of `L₄(f)`. -/
theorem false_of_l4 {f : Fin 4 → V} (hf : Orthonormal ℂ f) {b : V} (hb : ‖b‖ = 1)
    (hbs : b ∈ span ℂ (Set.range f))
    (H : ∀ a : V, inner ℂ a a = (3 : ℂ) → ℂ ∙ a ∈ l4Lines f →
      IsMixedValue (‖inner ℂ a b‖ ^ 2 / 3)) : False := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hii : ∀ i, inner ℂ (f i) (f i) = (1 : ℂ) := fun i => by rw [hee, ite_eq_left rfl]
  have hij : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i j h => by rw [hee, ite_eq_right h]
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hbs
  have hc : ∀ i, inner ℂ (f i) (∑ j, c j • f j) = c i := fun i => by
    rw [inner_sum]; simp [inner_smul_right, hee]
  have hn : ‖∑ j, c j • f j‖ ^ 2 = ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 + ‖c 2‖ ^ 2 + ‖c 3‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    conv_lhs => rw [Fin.sum_univ_four]
    simp +decide only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    rw [Complex.mul_conj', Complex.mul_conj', Complex.mul_conj', Complex.mul_conj']
    simp only [RCLike.re_to_complex, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hb, one_pow] at hn
  set b := ∑ j, c j • f j
  have mf : ∀ i, ℂ ∙ f i ∈ l4Lines f := by
    intro i; fin_cases i
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨0, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨1, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨2, rfl⟩)))
    · have : ℂ ∙ (-f 3) = ℂ ∙ f 3 := by
        rw [show -f 3 = (-1 : ℂ) • f 3 by simp,
          Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))]
      exact Or.inl (Or.inl (Or.inr (Or.inl ⟨2, this⟩)))
  have hcoord : ∀ i, IsMixedValue (‖c i‖ ^ 2) := by
    intro i
    have h := H (thetaC • f i) (inner_theta_smul (hii i)) (by rw [span_theta_smul]; exact mf i)
    rwa [inner_smul_left, hc i, norm_mul, Complex.norm_conj, mul_pow, sq_norm_thetaC,
      mul_div_cancel_left₀ _ (by norm_num)] at h
  have pt : ∀ g : Fin 3 → V, ℂ ∙ (g 0 + g 1 + g 2) ∈ l3Lines g := fun g =>
    Or.inr ⟨(0, 0), by simp⟩
  have mb : ℂ ∙ (f 0 + f 1 + f 2) ∈ l4Lines f := Or.inl (Or.inl (Or.inl (pt ![f 0, f 1, f 2])))
  have mg0 : ℂ ∙ (f 1 - f 2 - f 3) ∈ l4Lines f := Or.inl (Or.inl (Or.inr (by
    simpa [sub_eq_add_neg, add_assoc] using pt ![f 1, -f 2, -f 3])))
  have mg1 : ℂ ∙ (f 2 - f 0 - f 3) ∈ l4Lines f := Or.inl (Or.inr (by
    simpa [sub_eq_add_neg, add_assoc] using pt ![f 2, -f 0, -f 3]))
  have mg2 : ℂ ∙ (f 0 - f 1 - f 3) ∈ l4Lines f := Or.inr (by
    simpa [sub_eq_add_neg, add_assoc] using pt ![f 0, -f 1, -f 3])
  have n3 : ∀ a b' d : Fin 4, a ≠ b' → a ≠ d → b' ≠ d → ∀ (s t : ℂ), (s = 1 ∨ s = -1) →
      (t = 1 ∨ t = -1) →
      inner ℂ (f a + s • f b' + t • f d) (f a + s • f b' + t • f d) = (3 : ℂ) := by
    intro a b' d hab had hbd s t hs ht
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hii,
      hij a b' hab, hij a d had, hij b' d hbd, hij b' a hab.symm, hij d a had.symm,
      hij d b' hbd.symm]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  have hval : ∀ a b' d : Fin 4, ∀ s t : ℂ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      inner ℂ (f a + s • f b' + t • f d) b = c a + s * c b' + t * c d := by
    intro a b' d s t hs ht
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hc, hc, hc]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  have T : ∀ a b' d : Fin 4, a ≠ b' → a ≠ d → b' ≠ d → ∀ s t : ℂ, (s = 1 ∨ s = -1) →
      (t = 1 ∨ t = -1) → ℂ ∙ (f a + s • f b' + t • f d) ∈ l4Lines f →
      IsMixedValue (‖c a + s * c b' + t * c d‖ ^ 2 / 3) := by
    intro a b' d hab had hbd s t hs ht hm
    rw [← hval a b' d s t hs ht]
    exact H _ (n3 a b' d hab had hbd s t hs ht) hm
  have t3 := T 0 1 2 (by decide) (by decide) (by decide) 1 1 (Or.inl rfl) (Or.inl rfl)
    (by simpa using mb)
  have t0 := T 1 2 3 (by decide) (by decide) (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by simpa [sub_eq_add_neg, add_assoc] using mg0)
  have t1 := T 2 0 3 (by decide) (by decide) (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by simpa [sub_eq_add_neg, add_assoc] using mg1)
  have t2 := T 0 1 3 (by decide) (by decide) (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by simpa [sub_eq_add_neg, add_assoc] using mg2)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at t0 t1 t2 t3
  exact l4_coords_false (by linarith) (hcoord 0) (hcoord 1) (hcoord 2) (hcoord 3) t3 t0 t1 t2

/-- [LT, proof of Theorem 8.26 (ii)] Let `D ⊆ D_3^{(3)}(f)` be a nonempty set of lines which is
star-closed, closed under multiplying a coordinate by `ω`, and not orthogonal to any `f_l`. Then
`D = D_3^{(3)}(f)`. -/
theorem dLines_subset_of_closed {f : Fin 3 → V} (hf : Orthonormal ℂ f)
    {D : Set (Submodule ℂ V)} (hD : D ⊆ dLines f 3)
    (hM : ∀ i : Fin 3, ∀ x : V, ℂ ∙ x ∈ D →
      ℂ ∙ (x + ((omegaC - 1) * inner ℂ (f i) x) • f i) ∈ D)
    (hR : ∀ ℓ ∈ D, ∀ m ∈ D, m.map (linMap (lineReflection ℓ)) ∈ D)
    (hspan : ∀ l : Fin 3, ∃ ℓ ∈ D, ¬ ℓ ⟂ ℂ ∙ f l) : dLines f 3 ⊆ D := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hii : ∀ i, inner ℂ (f i) (f i) = (1 : ℂ) := fun i => by rw [hee, ite_eq_left rfl]
  have hij : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i j h => by rw [hee, ite_eq_right h]
  have cube : ∀ ζ : ℂ, ζ ^ 3 = 1 → ζ = 1 ∨ ζ = omegaC ∨ ζ = omegaC ^ 2 := by
    intro ζ h
    have : (ζ - 1) * (ζ - omegaC) * (ζ - omegaC ^ 2) = 0 := by
      linear_combination h + (ζ - ζ ^ 2) * omegaC_sq_add + (ζ - 1) * omegaC_cube
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact Or.inl (sub_eq_zero.mp h'')
      · exact Or.inr (Or.inl (sub_eq_zero.mp h''))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h'))
  -- `P h j`: all lines `⟨f h - ζ f j⟩` lie in `D`.
  set P : Fin 3 → Fin 3 → Prop := fun h j => ∀ ζ : ℂ, ζ ^ 3 = 1 → ℂ ∙ (f h - ζ • f j) ∈ D
  have stepA : ∀ h j, h ≠ j → ∀ ζ : ℂ, ζ ^ 3 = 1 → ℂ ∙ (f h - ζ • f j) ∈ D → P h j := by
    intro h j hhj ζ hζ hD0
    have mul : ∀ ξ : ℂ, ℂ ∙ (f h - ξ • f j) ∈ D → ℂ ∙ (f h - (ξ * omegaC) • f j) ∈ D := by
      intro ξ hξ
      have := hM j _ hξ
      rwa [inner_sub_right, inner_smul_right, hii, hij j h (Ne.symm hhj),
        show f h - ξ • f j + ((omegaC - 1) * (0 - ξ * 1)) • f j = f h - (ξ * omegaC) • f j by
          module] at this
    have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
    intro ξ hξ
    have hq : (ξ / ζ) ^ 3 = 1 := by rw [div_pow, hξ, hζ, div_one]
    have e : ξ = ζ * (ξ / ζ) := by field_simp
    rcases cube _ hq with h1 | h1 | h1 <;> rw [e, h1]
    · rwa [mul_one]
    · exact mul ζ hD0
    · rw [show ζ * omegaC ^ 2 = ζ * omegaC * omegaC by ring]; exact mul _ (mul ζ hD0)
  have symm : ∀ h j, P h j → P j h := by
    intro h j hP ζ hζ
    have := hP (ζ ^ 2) (by rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hζ, one_pow])
    have e : f j - ζ • f h = (-ζ) • (f h - ζ ^ 2 • f j) := by
      rw [smul_sub, smul_smul, show -ζ * ζ ^ 2 = -(ζ ^ 3) by ring, hζ]; module
    rwa [e, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by
      rintro e0; rw [neg_eq_zero] at e0; rw [e0] at hζ; norm_num at hζ))]
  have stepR : ∀ h j l, h ≠ j → h ≠ l → j ≠ l → P h j → P j l → P h l := by
    intro h j l hhj hhl hjl Phj Pjl ξ hξ
    have hw : inner ℂ (f h - (1 : ℂ) • f j) (f h - (1 : ℂ) • f j) = (2 : ℂ) := by
      simp only [one_smul, inner_sub_left, inner_sub_right, hii, hij h j hhj, hij j h hhj.symm]
      norm_num
    have := hR _ (Phj 1 (by norm_num)) _ (Pjl ξ hξ)
    have e1 : inner ℂ (f h - (1 : ℂ) • f j) (f j) = -1 := by
      rw [one_smul, inner_sub_left, hii, hij h j hhj]; ring
    have e2 : inner ℂ (f h - (1 : ℂ) • f j) (f l) = 0 := by
      rw [one_smul, inner_sub_left, hij h l hhl, hij j l hjl, sub_zero]
    rwa [Submodule.map_span, Set.image_singleton, linMap_apply,
      lineReflection_apply_of_inner_self_eq_two hw, inner_sub_right, inner_smul_right, e1, e2,
      show f j - ξ • f l - (-1 - ξ * 0) • (f h - (1 : ℂ) • f j) = f h - ξ • f l by module] at this
  -- Two lines of `D` with different pairs of indices.
  obtain ⟨ℓ, hℓ, -⟩ := hspan 0
  obtain ⟨h, j, hhj, ζ, hζ, rfl⟩ := hD hℓ
  have Phj := stepA h j hhj ζ hζ hℓ
  have hthird : ∃ l, l ≠ h ∧ l ≠ j := by
    fin_cases h <;> fin_cases j <;> simp_all <;> decide
  obtain ⟨l, hlh, hlj⟩ := hthird
  obtain ⟨ℓ', hℓ', hno⟩ := hspan l
  obtain ⟨h', j', hhj', ζ', hζ', rfl⟩ := hD hℓ'
  have Phj' := stepA h' j' hhj' ζ' hζ' hℓ'
  have hl' : l = h' ∨ l = j' := by
    by_contra hc
    push Not at hc
    apply hno
    rw [isOrtho_iff_inner, inner_sub_right, inner_smul_right, hij l h' hc.1, hij l j' hc.2]
    simp
  -- `P` holds for all pairs.
  have Pall : ∀ x y, x ≠ y → P x y := by
    have Plh : P l h ∧ P l j := by
      rcases hl' with rfl | rfl
      · have : j' = h ∨ j' = j := by omega
        rcases this with rfl | rfl
        · exact ⟨Phj', stepR l j' j hhj' hlj hhj Phj' Phj⟩
        · exact ⟨stepR l j' h hhj' hlh hhj.symm Phj' (symm _ _ Phj), Phj'⟩
      · have : h' = h ∨ h' = j := by omega
        rcases this with rfl | rfl
        · exact ⟨symm _ _ Phj', stepR l h' j (Ne.symm hhj') hlj hhj (symm _ _ Phj') Phj⟩
        · exact ⟨stepR l h' h (Ne.symm hhj') hlh hhj.symm (symm _ _ Phj') (symm _ _ Phj),
            symm _ _ Phj'⟩
    intro x y hxy
    have hx : x = h ∨ x = j ∨ x = l := by omega
    have hy : y = h ∨ y = j ∨ y = l := by omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact Phj
      | exact symm _ _ Phj
      | exact Plh.1
      | exact symm _ _ Plh.1
      | exact Plh.2
      | exact symm _ _ Plh.2
  rintro _ ⟨x, y, hxy, ξ, hξ, rfl⟩
  exact Pall x y hxy ξ hξ

end Lines

end ComplexReflectionGroup
