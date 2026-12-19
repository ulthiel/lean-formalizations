/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Consequences
public import Ulthiel.ComplexReflectionGroup.Classification.FiveSystems

/-!
# Reflections of order three

Let `G` be a finite primitive group of unitary transformations of a space of dimension at least
`3`. We determine the inner products of the roots of two reflections of order `3` in `G`
[LT, Lemma 8.19 (i)] (`norm_inner_sq_of_order_three`). This leads to *ternary systems*: line
systems closed under the reflections `t_a x = x + (ω - 1)/3 (a, x) a` of order `3` in their tall
roots, whose tall roots are orthogonal or have `|(a, b)|² = 3`. We classify the indecomposable
ternary systems: `L₁`, `L₂`, `L₃` and `L₄` [LT, Lemmas 8.22–8.25]
(`ternarySystem_classification`). `L₃` and `L₄` are described in orthonormal frames; `L₄` is the
union of four copies of `L₃`.

This is the first step for primitive groups of rank at least `3` with reflections of order `3`
(`PrimitiveRankThree`).

## Comparison with the literature

[LT] prove Lemma 8.19 with Theorem 8.4 (i), which rests on the classification of the primitive
reflection groups of rank `2`. We apply the trace argument of `tracePoly_eq_zero` to two pairs of
reflections instead.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

/-- The real roots of `tracePoly`. -/
theorem tracePoly_eq_zero_iff {y : ℝ} (h : tracePoly y = 0) :
    y = 2 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = (-1 + √5) / 2 ∨ y = (-1 - √5) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [tracePoly] at h
  have hq : y ^ 2 + y - 1 = (y - (-1 + √5) / 2) * (y - (-1 - √5) / 2) := by
    linear_combination (1 / 4 : ℝ) * h5
  rw [hq] at h
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · left; linarith
        · right; left; linarith
      · right; right; left; linarith
    · right; right; right; left; exact h
  · rcases mul_eq_zero.mp h with h | h
    · right; right; right; right; left; linarith
    · right; right; right; right; right; linarith

/-- A primitive cube root `ζ'` of unity is `ζ` or `ζ²` for another one `ζ`; in both cases
`ζ ζ'^j = 1` for some `j ∈ {1, 2}`. -/
theorem exists_mul_pow_eq_one {ζ ζ' : ℂ} (h : ζ ^ 2 + ζ + 1 = 0) (h' : ζ' ^ 2 + ζ' + 1 = 0) :
    ∃ j, 0 < j ∧ j < 3 ∧ ζ * ζ' ^ j = 1 := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * h
  have : (ζ' - ζ) * (ζ' - ζ ^ 2) = 0 := by linear_combination h' - ζ' * h + h3
  rcases mul_eq_zero.mp this with e | e
  · exact ⟨2, by norm_num, by norm_num, by rw [sub_eq_zero.mp e]; linear_combination h3⟩
  · exact ⟨1, by norm_num, by norm_num, by rw [sub_eq_zero.mp e]; linear_combination h3⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- `tracePoly (-1 + 3x) = 0` for `0 < x < 1` forces `x = 1/3` or `x = (1 + √5)/6`. -/
theorem trace_three_cases {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (h : tracePoly (-1 + 3 * x) = 0) :
    x = 1 / 3 ∨ x = (1 + √5) / 6 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have l : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have u : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  rcases tracePoly_eq_zero_iff h with e | e | e | e | e | e
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · left; linarith
  · right; linarith
  · exfalso; linarith

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]

/-- [LT, Lemma 8.19 (i)] Let `s, t` be reflections of order `3` in a finite primitive group `G`,
`dim V ≥ 3`, with unit roots `a, b` spanning distinct lines that are not orthogonal. Then
`|(a, b)|² = 1/3`. -/
theorem norm_inner_sq_of_order_three (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 3 ≤ finrank ℂ V) {s t : V ≃ₗᵢ[ℂ] V} (hsG : s ∈ G) (htG : t ∈ G) {a b : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {ζ ζ' : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ' : ζ' ^ 2 + ζ' + 1 = 0)
    (hsa : s a = ζ • a) (hsfix : ∀ v, inner ℂ a v = 0 → s v = v) (htb : t b = ζ' • b)
    (htfix : ∀ v, inner ℂ b v = 0 → t v = v) (h0 : inner ℂ a b ≠ 0) (h1 : ‖inner ℂ a b‖ < 1) :
    ‖inner ℂ a b‖ ^ 2 = 1 / 3 := by
  set x : ℝ := ‖inner ℂ a b‖ ^ 2 with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by have := norm_nonneg (inner ℂ a b); nlinarith
  have hab : inner ℂ a b * inner ℂ b a = (x : ℂ) := by
    rw [← inner_conj_symm b a, RCLike.mul_conj]; simp only [x]; push_cast; rfl
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have h3' : ζ' ^ 3 = 1 := by linear_combination (ζ' - 1) * hζ'
  have hζ1 : ζ - 1 ≠ 0 := by
    intro e; rw [sub_eq_zero.mp e] at hζ; norm_num at hζ
  have hs1 := pow_apply_of_root s ha hsa hsfix 1
  simp only [pow_one] at hs1
  -- First pair: `s` and `t^j` with `ζ ζ'^j = 1`.
  obtain ⟨j, -, -, hj⟩ := exists_mul_pow_eq_one hζ hζ'
  have hζj : ζ' ^ j = ζ ^ 2 := by linear_combination ζ ^ 2 * hj - ζ' ^ j * h3
  have e1 := tracePoly_eq_zero hG hV hsG (G.pow_mem htG j) ha hb
    (by rw [add_sub_cancel, add_sub_cancel, hj]) hs1 (pow_apply_of_root t hb htb htfix j) hζ1
    (by rw [hab]; exact_mod_cast hx1.ne)
  rw [hab, hζj] at e1
  have e1' : tracePoly (((-1 + 3 * x : ℝ)) : ℂ) = 0 := by
    rw [← e1]; congr 1; push_cast; linear_combination ((x : ℂ) - 1) * hζ - (x : ℂ) * h3
  rw [← ofReal_tracePoly] at e1'
  have c1 := trace_three_cases hx0 hx1 (by exact_mod_cast e1')
  -- Second pair: `s` and `(t s t⁻¹)²`, with root `t a`.
  have hta : ‖t a‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ha]
  have ht1 := pow_apply_of_root t hb htb htfix 1
  simp only [pow_one] at ht1
  have hata : inner ℂ a (t a) = 1 + (ζ' - 1) * (x : ℂ) := by
    rw [ht1, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha, ← hab]
    push_cast; ring
  have hc' : starRingEnd ℂ ζ' = ζ' ^ 2 := by
    have hn : starRingEnd ℂ ζ' * ζ' = 1 := by
      rw [Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one h3' (by norm_num)]; simp
    linear_combination (-(starRingEnd ℂ ζ')) * h3' + ζ' ^ 2 * hn
  set x' : ℝ := 1 - 3 * x + 3 * x ^ 2 with hx'def
  have hk : inner ℂ a (t a) * inner ℂ (t a) a = (x' : ℂ) := by
    rw [← inner_conj_symm (t a) a, hata, map_add, map_one, map_mul, map_sub, map_one, hc',
      Complex.conj_ofReal]
    simp only [x']; push_cast
    linear_combination ((x : ℂ) - (x : ℂ) ^ 2) * hζ' + (x : ℂ) ^ 2 * h3'
  have hx'0 : 0 < x' := by nlinarith
  have hx'1 : x' < 1 := by nlinarith
  have e2 := tracePoly_eq_zero hG hV hsG
    (G.pow_mem (G.mul_mem (G.mul_mem htG hsG) (G.inv_mem htG)) 2) ha hta
    (by rw [add_sub_cancel, add_sub_cancel]; linear_combination h3) hs1
    (conj_pow_apply_of_root s t ha hsa hsfix 2) hζ1 (by rw [hk]; exact_mod_cast hx'1.ne)
  rw [hk] at e2
  have e2' : tracePoly (((-1 + 3 * x' : ℝ)) : ℂ) = 0 := by
    rw [← e2]; congr 1; push_cast; linear_combination ((x' : ℂ) - 1) * hζ - (x' : ℂ) * h3
  rw [← ofReal_tracePoly] at e2'
  have c2 := trace_three_cases hx'0 hx'1 (by exact_mod_cast e2')
  rcases c1 with c1 | c1
  · exact c1
  · exfalso
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have l : 2.236 < √5 := by nlinarith [Real.sqrt_nonneg 5]
    have u : √5 < 2.2361 := by nlinarith [Real.sqrt_nonneg 5]
    rw [hx'def, c1] at c2
    rcases c2 with c2 | c2 <;> nlinarith

section TernaryLines

/-- `ω = e^{2πi/3}`. -/
noncomputable def omegaC : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem omegaC_sq_add : omegaC ^ 2 + omegaC + 1 = 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [omegaC, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith [h3]

theorem omegaC_cube : omegaC ^ 3 = 1 := by linear_combination (omegaC - 1) * omegaC_sq_add

theorem conj_omegaC : starRingEnd ℂ omegaC = omegaC ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [omegaC, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith [h3]

/-- The ternary reflection `t_a x = x + (ω - 1)/3 (a, x) a` for a tall root `a`, `(a, a) = 3`. -/
noncomputable def tref (a x : V) : V := x + ((omegaC - 1) / 3 * inner ℂ a x) • a

/-- A set of lines is *ternary closed* if it is closed under the ternary reflections in its
lines [LT, Definition 8.20 (i)]. -/
def IsTernaryClosed (M : Set (Submodule ℂ V)) : Prop :=
  ∀ a x : V, inner ℂ a a = (3 : ℂ) → ℂ ∙ a ∈ M → ℂ ∙ x ∈ M → ℂ ∙ tref a x ∈ M

/-- Tall roots of distinct lines of `M` are orthogonal or have `|(a, b)|² = 3`
[LT, Lemma 8.19 (i)]. -/
def IsTernaryAngled (M : Set (Submodule ℂ V)) : Prop :=
  ∀ a b : V, inner ℂ a a = (3 : ℂ) → inner ℂ b b = (3 : ℂ) → ℂ ∙ a ∈ M → ℂ ∙ b ∈ M →
    ℂ ∙ a ≠ ℂ ∙ b → inner ℂ a b = 0 ∨ ‖inner ℂ a b‖ ^ 2 = 3

/-- A *ternary system*: a ternary closed, ternary angled line system. -/
def IsTernarySystem (M : Set (Submodule ℂ V)) : Prop :=
  IsLineSystem M ∧ IsTernaryClosed M ∧ IsTernaryAngled M

omit [FiniteDimensional ℂ V] in
/-- Ternary reflections are unitary. -/
theorem inner_tref_tref {a : V} (ha : inner ℂ a a = (3 : ℂ)) (x y : V) :
    inner ℂ (tref a x) (tref a y) = inner ℂ x y := by
  simp only [tref, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ha,
    map_mul, map_div₀, map_sub, map_one, map_ofNat, conj_omegaC]
  rw [← inner_conj_symm x a]
  linear_combination (starRingEnd ℂ (inner ℂ a x) * inner ℂ a y / 3) * omegaC_cube

omit [FiniteDimensional ℂ V] in
theorem tref_tref (a x : V) (ha : inner ℂ a a = (3 : ℂ)) :
    tref a (tref a x) = x + ((omegaC ^ 2 - 1) / 3 * inner ℂ a x) • a := by
  simp only [tref, inner_add_right, inner_smul_right, ha]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

/-- Unit complex numbers `u, v, w` with `u + v + w = 0` form an equilateral triangle. -/
theorem unit_sum_zero {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : u + v + w = 0) : (v = omegaC * u ∧ w = omegaC ^ 2 * u) ∨
      (v = omegaC ^ 2 * u ∧ w = omegaC * u) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have huu : starRingEnd ℂ u * u = 1 := by rw [Complex.conj_mul', hu]; simp
  set z := starRingEnd ℂ u * v
  have hvz : v = z * u := by simp only [z]; linear_combination (-v) * huu
  have hz : ‖z‖ = 1 := by simp [z, hu, hv]
  have hw' : w = -(u + v) := by linear_combination h
  have hre : z.re = -1 / 2 := by
    have e := Complex.normSq_add u v
    have h1 : Complex.normSq (u + v) = 1 := by
      rw [show u + v = -w by linear_combination h, Complex.normSq_neg, ← Complex.sq_norm, hw]
      norm_num
    rw [h1, ← Complex.sq_norm, ← Complex.sq_norm, hu, hv] at e
    have : (u * starRingEnd ℂ v).re = z.re := by
      simp only [z, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    linarith
  have him : z.im ^ 2 = 3 / 4 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this; nlinarith
  have him' : (z.im - √3 / 2) * (z.im + √3 / 2) = 0 := by linear_combination him - h3 / 4
  rcases mul_eq_zero.mp him' with e | e
  · left
    have hzo : z = omegaC := Complex.ext (by simp [omegaC, hre]) (by simp [omegaC]; linarith)
    refine ⟨by rw [hvz, hzo], ?_⟩
    rw [hw', hvz, hzo]; linear_combination (-u) * omegaC_sq_add
  · right
    have hzo : z = omegaC ^ 2 := by
      rw [← conj_omegaC]; exact Complex.ext (by simp [omegaC, hre]) (by simp [omegaC]; linarith)
    refine ⟨by rw [hvz, hzo], ?_⟩
    rw [hw', hvz, hzo]; linear_combination (-u) * omegaC_sq_add

/-- The scalar core of [LT, Lemma 8.22]. -/
theorem L2_scalar {q u : ℂ} (hq : ‖q‖ ^ 2 = 3) (hu : ‖u‖ ^ 2 = 9)
    (h1 : ‖q + (omegaC ^ 2 - 1) / 3 * u‖ ^ 2 = 3) (h2 : ‖q + (omegaC - 1) / 3 * u‖ ^ 2 = 3) :
    False := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ho2 : omegaC ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by rw [← conj_omegaC]; rfl
  rw [ho2] at h1
  simp only [Complex.sq_norm, Complex.normSq_apply, omegaC, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.div_re,
    Complex.div_im, Complex.one_re, Complex.one_im] at hq hu h1 h2
  norm_num at h1 h2
  have hXY : (q.re * u.re + q.im * u.im) ^ 2 + (q.re * u.im - q.im * u.re) ^ 2 = 27 := by
    linear_combination (q.re * q.re + q.im * q.im) * hu + 9 * hq
  have eA : (q.re * u.re + q.im * u.im) - √3 / 3 * (q.re * u.im - q.im * u.re) = 3 := by
    linear_combination (-1) * h1 + hq + (1 / 3) * hu + ((u.re * u.re + u.im * u.im) / 36) * h3
  have eB : (q.re * u.re + q.im * u.im) + √3 / 3 * (q.re * u.im - q.im * u.re) = 3 := by
    linear_combination (-1) * h2 + hq + (1 / 3) * hu + ((u.re * u.re + u.im * u.im) / 36) * h3
  have hX : q.re * u.re + q.im * u.im = 3 := by linarith
  have hY : √3 * (q.re * u.im - q.im * u.re) = 0 := by linarith
  have hY' : q.re * u.im - q.im * u.re = 0 :=
    (mul_eq_zero.mp hY).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hX, hY'] at hXY; norm_num at hXY

omit [FiniteDimensional ℂ V] in
/-- [LT, Lemma 8.22] Let `a, b` be tall roots of non-orthogonal lines of a ternary angled `M`.
A tall root `c` of `M` is orthogonal to one of the four lines `⟨a⟩, ⟨b⟩, ⟨t_a b⟩, ⟨t_a² b⟩`, or
spans one of them. -/
theorem orth_L2 {M : Set (Submodule ℂ V)} (hM : IsTernaryAngled M) {a b c : V}
    (ha : inner ℂ a a = (3 : ℂ)) (hb : inner ℂ b b = (3 : ℂ)) (hc : inner ℂ c c = (3 : ℂ))
    (hbM : ℂ ∙ b ∈ M) (hcM : ℂ ∙ c ∈ M) (haM : ℂ ∙ a ∈ M) (h1M : ℂ ∙ tref a b ∈ M)
    (h2M : ℂ ∙ tref a (tref a b) ∈ M) (hab : ‖inner ℂ a b‖ ^ 2 = 3)
    (hn : ℂ ∙ c ≠ ℂ ∙ a ∧ ℂ ∙ c ≠ ℂ ∙ b ∧ ℂ ∙ c ≠ ℂ ∙ tref a b ∧ ℂ ∙ c ≠ ℂ ∙ tref a (tref a b)) :
    inner ℂ a c = 0 ∨ inner ℂ b c = 0 ∨ inner ℂ (tref a b) c = 0 ∨
      inner ℂ (tref a (tref a b)) c = 0 := by
  have hconj : ∀ z : ℂ, starRingEnd ℂ ((omegaC - 1) / 3 * z) = (omegaC ^ 2 - 1) / 3 * starRingEnd ℂ z
      := fun z => by rw [map_mul, map_div₀, map_sub, conj_omegaC, map_one, map_ofNat]
  have hconj2 : ∀ z : ℂ, starRingEnd ℂ ((omegaC ^ 2 - 1) / 3 * z) =
      (omegaC - 1) / 3 * starRingEnd ℂ z := fun z => by
    rw [map_mul, map_div₀, map_sub, map_pow, conj_omegaC, map_one, map_ofNat]
    congr 2; linear_combination (omegaC ^ 2 - omegaC) * omegaC_sq_add
  have hn2 : ∀ z : ℂ, ‖(omegaC - 1) / 3 * z‖ ^ 2 = ‖z‖ ^ 2 / 3 := fun z => by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    simp [omegaC]; ring_nf; rw [h3]; ring
  have hab' : ‖starRingEnd ℂ (inner ℂ a b)‖ ^ 2 = 3 := by rw [Complex.norm_conj]; exact hab
  have e1 : inner ℂ (tref a b) c = inner ℂ b c +
      (omegaC ^ 2 - 1) / 3 * (starRingEnd ℂ (inner ℂ a b) * inner ℂ a c) := by
    rw [tref, inner_add_left, inner_smul_left, hconj]; ring
  have e2 : inner ℂ (tref a (tref a b)) c = inner ℂ b c +
      (omegaC - 1) / 3 * (starRingEnd ℂ (inner ℂ a b) * inner ℂ a c) := by
    rw [tref_tref a b ha, inner_add_left, inner_smul_left, hconj2]; ring
  by_contra! hall
  obtain ⟨n1, n2, n3, n4⟩ := hall
  have t1 : inner ℂ (tref a b) (tref a b) = (3 : ℂ) := by rw [inner_tref_tref ha, hb]
  have t2 : inner ℂ (tref a (tref a b)) (tref a (tref a b)) = (3 : ℂ) := by
    rw [inner_tref_tref ha, t1]
  have v1 := (hM a c ha hc haM hcM (Ne.symm hn.1)).resolve_left n1
  have v2 := (hM b c hb hc hbM hcM (Ne.symm hn.2.1)).resolve_left n2
  have v3 := (hM _ c t1 hc h1M hcM (Ne.symm hn.2.2.1)).resolve_left n3
  have v4 := (hM _ c t2 hc h2M hcM (Ne.symm hn.2.2.2)).resolve_left n4
  rw [e1] at v3; rw [e2] at v4
  refine L2_scalar v2 ?_ v3 v4
  rw [norm_mul, mul_pow, hab', v1]; norm_num

end TernaryLines

section L3Model

omit [FiniteDimensional ℂ V] in
theorem norm_one_of_inner {f : V} (h : inner ℂ f f = (1 : ℂ)) : ‖f‖ = 1 := by
  have : ((‖f‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← h, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ‖f‖ ^ 2 = 1 := by exact_mod_cast this
  nlinarith [norm_nonneg f]

/-- `θ = ω - ω² = i√3`. -/
noncomputable def thetaC : ℂ := omegaC - omegaC ^ 2

theorem thetaC_conj_mul : starRingEnd ℂ thetaC * thetaC = 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : thetaC = ⟨0, √3⟩ := by
    rw [thetaC, ← conj_omegaC]; apply Complex.ext <;> simp [omegaC]
  rw [this]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem thetaC_ne_zero : thetaC ≠ 0 := by
  intro h; have := thetaC_conj_mul; rw [h, mul_zero] at this; norm_num at this

omit [FiniteDimensional ℂ V] in
/-- The ternary reflection in a line `⟨f⟩`, `‖f‖ = 1`, multiplies the `f`-coordinate by `ω`. -/
theorem tref_unit {f : V} (_hf : inner ℂ f f = (1 : ℂ)) {μ : ℂ} (hμ : starRingEnd ℂ μ * μ = 3)
    (x : V) : tref (μ • f) x = x + ((omegaC - 1) * inner ℂ f x) • f := by
  simp only [tref, inner_smul_left, smul_smul]
  congr 2
  linear_combination (omegaC - 1) * inner ℂ f x / 3 * hμ

omit [FiniteDimensional ℂ V] in
theorem inner_theta_smul {f : V} (hf : inner ℂ f f = (1 : ℂ)) :
    inner ℂ (thetaC • f) (thetaC • f) = (3 : ℂ) := by
  rw [inner_smul_left, inner_smul_right, hf, mul_one, thetaC_conj_mul]

omit [FiniteDimensional ℂ V] in
theorem span_theta_smul (f : V) : ℂ ∙ (thetaC • f) = ℂ ∙ f :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 _ thetaC_ne_zero) f

/-- The line system `L₃` for an orthonormal family `f₀, f₁, f₂` [LT, §8.5.3]: the lines of the
`f_i` and the nine lines `⟨f₀ + ω^p f₁ + ω^q f₂⟩`. -/
noncomputable def l3Lines (f : Fin 3 → V) : Set (Submodule ℂ V) :=
  Set.range (fun i => ℂ ∙ f i) ∪
    Set.range (fun pq : ℕ × ℕ => ℂ ∙ (f 0 + omegaC ^ pq.1 • f 1 + omegaC ^ pq.2 • f 2))

omit [FiniteDimensional ℂ V] in
/-- `L₃(f)` is generated by the lines of `f₀`, `f₁` and `f₀ + f₁ + f₂`. -/
theorem l3Lines_subset {f : Fin 3 → V} (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsTernaryClosed N) (h0 : ℂ ∙ f 0 ∈ N) (h1 : ℂ ∙ f 1 ∈ N)
    (hb : ℂ ∙ (f 0 + f 1 + f 2) ∈ N) : l3Lines f ⊆ N := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have h00 : inner ℂ (f 0) (f 0) = (1 : ℂ) := by rw [hee, ite_eq_left rfl]
  have h11 : inner ℂ (f 1) (f 1) = (1 : ℂ) := by rw [hee, ite_eq_left rfl]
  have h22 : inner ℂ (f 2) (f 2) = (1 : ℂ) := by rw [hee, ite_eq_left rfl]
  set v : ℂ → ℂ → ℂ → V := fun x y z => x • f 0 + y • f 1 + z • f 2
  -- Multiplying a coordinate by `ω`.
  have m0 : ∀ x y z, ℂ ∙ v x y z ∈ N → ℂ ∙ v (omegaC * x) y z ∈ N := fun x y z h => by
    have := hN _ _ (inner_theta_smul h00) ((span_theta_smul (f 0)).symm ▸ h0) h
    rwa [tref_unit h00 thetaC_conj_mul,
      show v x y z + ((omegaC - 1) * inner ℂ (f 0) (v x y z)) • f 0 = v (omegaC * x) y z by
        simp only [v, inner_add_right, inner_smul_right, hee]; simp; module] at this
  have m1 : ∀ x y z, ℂ ∙ v x y z ∈ N → ℂ ∙ v x (omegaC * y) z ∈ N := fun x y z h => by
    have := hN _ _ (inner_theta_smul h11) ((span_theta_smul (f 1)).symm ▸ h1) h
    rwa [tref_unit h11 thetaC_conj_mul,
      show v x y z + ((omegaC - 1) * inner ℂ (f 1) (v x y z)) • f 1 = v x (omegaC * y) z by
        simp only [v, inner_add_right, inner_smul_right, hee]; simp; module] at this
  have hb' : ℂ ∙ v 1 1 1 ∈ N := by simpa [v] using hb
  -- `ℂ f₂` from `t_{(ω,1,1)} (1, ω², 1) = (0, 0, 1 - ω²)`.
  have h2 : ℂ ∙ f 2 ∈ N := by
    have hu := m0 _ _ _ hb'
    have hw := m1 _ _ _ (m1 _ _ _ hb')
    have huu : inner ℂ (v (omegaC * 1) 1 1) (v (omegaC * 1) 1 1) = (3 : ℂ) := by
      simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee]
      simp [conj_omegaC]; linear_combination omegaC_cube
    have := hN _ _ huu hu hw
    rw [show tref (v (omegaC * 1) 1 1) (v 1 (omegaC * (omegaC * 1)) 1) =
        (1 - omegaC ^ 2) • f 2 by
      simp only [tref, v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee]
      simp [conj_omegaC]
      linear_combination (norm := module)
        (-omegaC_cube + omegaC * ((2 / 3 : ℂ) * omegaC_cube + (1 / 3 : ℂ) * omegaC_sq_add)) • f 0 +
        ((2 / 3 : ℂ) * omegaC_cube + (1 / 3 : ℂ) * omegaC_sq_add) • f 1 +
        ((2 / 3 : ℂ) * omegaC_cube + (1 / 3 : ℂ) * omegaC_sq_add) • f 2] at this
    have hne : (1 : ℂ) - omegaC ^ 2 ≠ 0 := by
      intro e
      have h1 : omegaC = 1 := by linear_combination omegaC_cube + omegaC * e
      have := omegaC_sq_add; rw [h1] at this; norm_num at this
    rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hne)] at this
  have m2 : ∀ x y z, ℂ ∙ v x y z ∈ N → ℂ ∙ v x y (omegaC * z) ∈ N := fun x y z h => by
    have := hN _ _ (inner_theta_smul h22) ((span_theta_smul (f 2)).symm ▸ h2) h
    rwa [tref_unit h22 thetaC_conj_mul,
      show v x y z + ((omegaC - 1) * inner ℂ (f 2) (v x y z)) • f 2 = v x y (omegaC * z) by
        simp only [v, inner_add_right, inner_smul_right, hee]; simp; module] at this
  have hpq : ∀ p q : ℕ, ℂ ∙ v 1 (omegaC ^ p) (omegaC ^ q) ∈ N := by
    intro p q
    induction p with
    | zero =>
      induction q with
      | zero => simpa using hb'
      | succ q ih => rw [pow_succ', ]; exact m2 _ _ _ ih
    | succ p ih => rw [pow_succ']; exact m1 _ _ _ ih
  rintro ℓ (⟨i, rfl⟩ | ⟨⟨p, q⟩, rfl⟩)
  · fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · simpa [v] using hpq p q

omit [FiniteDimensional ℂ V] in
/-- [LT, Lemma 8.23] Tall roots `a, b, c` of a ternary closed `N` with `(a, c) = 0` and
`|(a, b)|² = |(b, c)|² = 3` give an orthonormal frame `f` with `L₃(f) ⊆ N`, `⟨a⟩ = ⟨f₀⟩`,
`⟨c⟩ = ⟨f₁⟩` and `b = f₀ + f₁ + f₂`. -/
theorem exists_l3Lines {N : Set (Submodule ℂ V)} (hN : IsTernaryClosed N) {a b c : V}
    (ha : inner ℂ a a = (3 : ℂ)) (hb : inner ℂ b b = (3 : ℂ)) (hc : inner ℂ c c = (3 : ℂ))
    (haN : ℂ ∙ a ∈ N) (hbN : ℂ ∙ b ∈ N) (hcN : ℂ ∙ c ∈ N) (hac : inner ℂ a c = 0)
    (hab : ‖inner ℂ a b‖ ^ 2 = 3) (hcb : ‖inner ℂ c b‖ ^ 2 = 3) :
    ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ l3Lines f ⊆ N ∧ ℂ ∙ f 0 = ℂ ∙ a ∧ ℂ ∙ f 1 = ℂ ∙ c ∧
      f 0 + f 1 + f 2 = b := by
  set k := inner ℂ a b
  set k' := inner ℂ c b
  have hk : starRingEnd ℂ k * k = 3 := by
    rw [Complex.conj_mul']; exact_mod_cast hab
  have hk' : starRingEnd ℂ k' * k' = 3 := by
    rw [Complex.conj_mul']; exact_mod_cast hcb
  have hk0 : k / 3 ≠ 0 := by
    intro e; have : k = 0 := by linear_combination 3 * e
    rw [this, mul_zero] at hk; norm_num at hk
  have hk0' : k' / 3 ≠ 0 := by
    intro e; have : k' = 0 := by linear_combination 3 * e
    rw [this, mul_zero] at hk'; norm_num at hk'
  have hca : inner ℂ c a = 0 := by rw [← inner_conj_symm, hac, map_zero]
  have hba : inner ℂ b a = starRingEnd ℂ k := by rw [← inner_conj_symm]
  have hbc : inner ℂ b c = starRingEnd ℂ k' := by rw [← inner_conj_symm]
  set f0 := (k / 3) • a
  set f1 := (k' / 3) • c
  set f2 := b - f0 - f1
  have e00 : inner ℂ f0 f0 = (1 : ℂ) := by
    simp only [f0, inner_smul_left, inner_smul_right, ha, map_div₀, map_ofNat]
    linear_combination hk / 3
  have e11 : inner ℂ f1 f1 = (1 : ℂ) := by
    simp only [f1, inner_smul_left, inner_smul_right, hc, map_div₀, map_ofNat]
    linear_combination hk' / 3
  have e01 : inner ℂ f0 f1 = 0 := by simp [f0, f1, inner_smul_left, inner_smul_right, hac]
  have e0b : inner ℂ f0 b = 1 := by
    simp only [f0, inner_smul_left, map_div₀, map_ofNat]; linear_combination hk / 3
  have e1b : inner ℂ f1 b = 1 := by
    simp only [f1, inner_smul_left, map_div₀, map_ofNat]; linear_combination hk' / 3
  have e10 : inner ℂ f1 f0 = 0 := by rw [← inner_conj_symm, e01, map_zero]
  have eb0 : inner ℂ b f0 = 1 := by rw [← inner_conj_symm, e0b, map_one]
  have eb1 : inner ℂ b f1 = 1 := by rw [← inner_conj_symm, e1b, map_one]
  have e02 : inner ℂ f0 f2 = 0 := by simp only [f2, inner_sub_right, e0b, e00, e01]; ring
  have e12 : inner ℂ f1 f2 = 0 := by simp only [f2, inner_sub_right, e1b, e10, e11]; ring
  have e20 : inner ℂ f2 f0 = 0 := by rw [← inner_conj_symm, e02, map_zero]
  have e21 : inner ℂ f2 f1 = 0 := by rw [← inner_conj_symm, e12, map_zero]
  have e22 : inner ℂ f2 f2 = (1 : ℂ) := by
    simp only [f2, inner_sub_left, inner_sub_right, hb, eb0, eb1, e0b, e00, e01, e1b, e10, e11]
    ring
  have hf : Orthonormal ℂ ![f0, f1, f2] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e01, e02, e10, e12, e20, e21, norm_one_of_inner e00, norm_one_of_inner e11,
        norm_one_of_inner e22]
  have l0 : ℂ ∙ f0 = ℂ ∙ a := Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hk0) a
  have l1 : ℂ ∙ f1 = ℂ ∙ c := Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hk0') c
  have hsum : f0 + f1 + f2 = b := by simp only [f2]; abel
  refine ⟨![f0, f1, f2], hf, l3Lines_subset hf hN (by simpa [l0] using haN)
    (by simpa [l1] using hcN) (by simpa [hsum] using hbN), l0, l1, hsum⟩

omit [FiniteDimensional ℂ V] in
/-- The pattern line `⟨f₀ + ω^p f₁ + ω^q f₂⟩` of `L₃(f)` through any nonzero multiple. -/
theorem l3_pattern_mem {f : Fin 3 → V} {c : ℂ} (hc : c ≠ 0) (p q : ℕ) :
    ℂ ∙ (c • (f 0 + omegaC ^ p • f 1 + omegaC ^ q • f 2)) ∈ l3Lines f := by
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc)]; exact Or.inr ⟨(p, q), rfl⟩

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Lemma 8.24] A tall root of a ternary system `L ⊇ L₃(f)` in the span of `f` spans
a line of `L₃(f)`. -/
theorem mem_l3Lines_of_span {L : Set (Submodule ℂ V)} (hL : IsTernarySystem L) {f : Fin 3 → V}
    (hf : Orthonormal ℂ f) (h3 : l3Lines f ⊆ L) {x : V} (hx : inner ℂ x x = (3 : ℂ))
    (hxL : ℂ ∙ x ∈ L)
    (hspan : x = inner ℂ (f 0) x • f 0 + inner ℂ (f 1) x • f 1 + inner ℂ (f 2) x • f 2) :
    ℂ ∙ x ∈ l3Lines f := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hii : ∀ i, inner ℂ (f i) (f i) = (1 : ℂ) := fun i => by rw [hee, ite_eq_left rfl]
  set α0 := inner ℂ (f 0) x
  set α1 := inner ℂ (f 1) x
  set α2 := inner ℂ (f 2) x
  -- Each coordinate is `0`, of absolute value `1`, or `x` is a coordinate line.
  have coord : ∀ i, ℂ ∙ x = ℂ ∙ f i ∨ inner ℂ (f i) x = 0 ∨ ‖inner ℂ (f i) x‖ = 1 := by
    intro i
    by_cases he : ℂ ∙ (thetaC • f i) = ℂ ∙ x
    · left; rw [← he, span_theta_smul]
    right
    rcases hL.2.2 _ _ (inner_theta_smul (hii i)) hx
      ((span_theta_smul (f i)).symm ▸ h3 (Or.inl ⟨i, rfl⟩)) hxL he with e | e
    · left; rw [inner_smul_left] at e
      exact (mul_eq_zero.mp e).resolve_left (by simpa using thetaC_ne_zero)
    · right; rw [inner_smul_left, norm_mul, Complex.norm_conj, mul_pow] at e
      have ht : ‖thetaC‖ ^ 2 = 3 := by
        have := thetaC_conj_mul; rw [Complex.conj_mul'] at this; exact_mod_cast this
      rw [ht] at e
      have : ‖inner ℂ (f i) x‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (inner ℂ (f i) x)]
  by_cases hc : ∃ i, ℂ ∙ x = ℂ ∙ f i
  · obtain ⟨i, hi⟩ := hc; rw [hi]; exact Or.inl ⟨i, rfl⟩
  push Not at hc
  have hn : ∀ i, inner ℂ (f i) x = 0 ∨ ‖inner ℂ (f i) x‖ = 1 := fun i =>
    (coord i).resolve_left (hc i)
  -- The sum of the squares of the coordinates is `3`.
  have hsum : ‖α0‖ ^ 2 + ‖α1‖ ^ 2 + ‖α2‖ ^ 2 = 3 := by
    obtain ⟨-, hn2⟩ := norm_sq_eq_sum_add hf x
    rw [Fin.sum_univ_three, Fin.sum_univ_three, ← hspan, sub_self, norm_zero] at hn2
    have hxx : ‖x‖ ^ 2 = 3 := by
      have : ((‖x‖ ^ 2 : ℝ) : ℂ) = 3 := by rw [← hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      exact_mod_cast this
    linarith
  have hn' : ∀ i, ‖inner ℂ (f i) x‖ = 0 ∨ ‖inner ℂ (f i) x‖ = 1 := fun i => by
    rcases hn i with h | h
    · left; rw [h, norm_zero]
    · right; exact h
  have u : ‖α0‖ = 1 ∧ ‖α1‖ = 1 ∧ ‖α2‖ = 1 := by
    rcases hn' 0 with h0 | h0 <;> rcases hn' 1 with h1 | h1 <;> rcases hn' 2 with h2 | h2 <;>
      (simp only [α0, α1, α2] at hsum; rw [h0, h1, h2] at hsum) <;>
      first | (norm_num at hsum; done) | exact ⟨h0, h1, h2⟩
  have i0b : inner ℂ (f 0) (f 0 + f 1 + f 2) = 1 := by
    simp only [inner_add_right, hee]; simp
  set b := f 0 + f 1 + f 2
  have hbb : inner ℂ b b = (3 : ℂ) := by
    simp only [b, inner_add_left, inner_add_right, hee]; simp; norm_num
  have t1 : tref (thetaC • f 0) b = omegaC • (f 0 + omegaC ^ 2 • f 1 + omegaC ^ 2 • f 2) := by
    rw [tref_unit (hii 0) thetaC_conj_mul, i0b]
    linear_combination (norm := module) (-omegaC_cube) • f 1 + (-omegaC_cube) • f 2
  have t2 : tref (thetaC • f 0) (tref (thetaC • f 0) b) =
      omegaC ^ 2 • (f 0 + omegaC • f 1 + omegaC • f 2) := by
    rw [tref_tref _ _ (inner_theta_smul (hii 0)), inner_smul_left, i0b, mul_one]
    simp only [b, smul_smul]
    have hθ := thetaC_conj_mul
    linear_combination (norm := module) ((omegaC ^ 2 - 1) / 3 * hθ) • f 0 +
      (-omegaC_cube) • f 1 + (-omegaC_cube) • f 2
  have hω0 : omegaC ≠ 0 := by
    intro e; have := omegaC_cube; rw [e] at this; norm_num at this
  have hα0 : α0 ≠ 0 := by intro e; rw [e, norm_zero] at u; norm_num at u
  have key : ∀ p q : ℕ, α1 = omegaC ^ p * α0 → α2 = omegaC ^ q * α0 → ℂ ∙ x ∈ l3Lines f := by
    intro p q e1 e2
    have : x = α0 • (f 0 + omegaC ^ p • f 1 + omegaC ^ q • f 2) := by
      rw [hspan, e1, e2]; module
    rw [this]; exact l3_pattern_mem hα0 p q
  have m0 : ℂ ∙ (thetaC • f 0) ∈ L := (span_theta_smul (f 0)).symm ▸ h3 (Or.inl ⟨0, rfl⟩)
  have mb : ℂ ∙ b ∈ L := h3 (by simpa [b] using l3_pattern_mem one_ne_zero (f := f) 0 0)
  have m1 : ℂ ∙ tref (thetaC • f 0) b ∈ L := t1 ▸ h3 (l3_pattern_mem hω0 2 2)
  have m2 : ℂ ∙ tref (thetaC • f 0) (tref (thetaC • f 0) b) ∈ L :=
    t2 ▸ h3 (by simpa only [pow_one] using l3_pattern_mem (f := f) (pow_ne_zero 2 hω0) 1 1)
  have hab : ‖inner ℂ (thetaC • f 0) b‖ ^ 2 = 3 := by
    rw [inner_smul_left, i0b, mul_one, Complex.norm_conj]
    have := thetaC_conj_mul; rw [Complex.conj_mul'] at this; exact_mod_cast this
  by_cases e0 : ℂ ∙ x = ℂ ∙ (thetaC • f 0)
  · exact absurd (e0.trans (span_theta_smul _)) (hc 0)
  by_cases eb : ℂ ∙ x = ℂ ∙ b
  · rw [eb]; simpa [b] using l3_pattern_mem one_ne_zero (f := f) 0 0
  by_cases e1 : ℂ ∙ x = ℂ ∙ tref (thetaC • f 0) b
  · rw [e1, t1]; exact l3_pattern_mem hω0 2 2
  by_cases e2 : ℂ ∙ x = ℂ ∙ tref (thetaC • f 0) (tref (thetaC • f 0) b)
  · rw [e2, t2]; simpa only [pow_one] using l3_pattern_mem (f := f) (pow_ne_zero 2 hω0) 1 1
  have h5 : ‖omegaC‖ = 1 := Complex.norm_eq_one_of_pow_eq_one omegaC_cube (by norm_num)
  have hc2 : starRingEnd ℂ (omegaC ^ 2) = omegaC := by
    rw [map_pow, conj_omegaC, ← pow_mul]; linear_combination omegaC * omegaC_cube
  rcases orth_L2 hL.2.2 (inner_theta_smul (hii 0)) hbb hx mb hxL m0 m1 m2 hab
    ⟨e0, eb, e1, e2⟩ with e | e | e | e
  · rw [inner_smul_left] at e
    exact absurd ((mul_eq_zero.mp e).resolve_left (by simpa using thetaC_ne_zero)) hα0
  · have hs : α0 + α1 + α2 = 0 := by simpa [b, inner_add_left] using e
    rcases unit_sum_zero u.1 u.2.1 u.2.2 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact key 1 2 (by rw [e1, pow_one]) e2
    · exact key 2 1 e1 (by rw [e2, pow_one])
  · rw [t1] at e
    simp only [inner_smul_left, inner_add_left, conj_omegaC, hc2] at e
    have hs : α0 + omegaC * α1 + omegaC * α2 = 0 := by
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h (pow_ne_zero 2 hω0)
      · exact h
    have hn1 : ‖omegaC * α1‖ = 1 := by rw [norm_mul, h5, u.2.1, one_mul]
    have hn2 : ‖omegaC * α2‖ = 1 := by rw [norm_mul, h5, u.2.2, one_mul]
    rcases unit_sum_zero u.1 hn1 hn2 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact key 0 1 (by linear_combination omegaC ^ 2 * e1 - α1 * omegaC_cube + α0 * omegaC_cube)
        (by linear_combination omegaC ^ 2 * e2 - α2 * omegaC_cube + α0 * omegaC * omegaC_cube)
    · exact key 1 0 (by linear_combination omegaC ^ 2 * e1 - α1 * omegaC_cube + α0 * omegaC * omegaC_cube)
        (by linear_combination omegaC ^ 2 * e2 - α2 * omegaC_cube + α0 * omegaC_cube)
  · rw [t2] at e
    simp only [inner_smul_left, inner_add_left, map_pow, conj_omegaC, ← pow_mul] at e
    have hs : α0 + omegaC ^ 2 * α1 + omegaC ^ 2 * α2 = 0 := by
      have h4 : omegaC ^ (2 * 2) = omegaC := by
        rw [show 2 * 2 = 3 + 1 by norm_num, pow_succ, omegaC_cube, one_mul]
      rw [h4] at e
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h hω0
      · linear_combination h + (α1 + α2) * omegaC_cube * 0
    have hn1 : ‖omegaC ^ 2 * α1‖ = 1 := by rw [norm_mul, norm_pow, h5, u.2.1]; norm_num
    have hn2 : ‖omegaC ^ 2 * α2‖ = 1 := by rw [norm_mul, norm_pow, h5, u.2.2]; norm_num
    rcases unit_sum_zero u.1 hn1 hn2 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact key 2 0 (by linear_combination omegaC * e1 - α1 * omegaC_cube)
        (by linear_combination omegaC * e2 - α2 * omegaC_cube + α0 * omegaC_cube)
    · exact key 0 2 (by linear_combination omegaC * e1 - α1 * omegaC_cube + α0 * omegaC_cube)
        (by linear_combination omegaC * e2 - α2 * omegaC_cube)

end L3Model

section L4Model

/-- The line system `L₄` for an orthonormal family `f₀, …, f₃` [LT, §8.5.4], as the union of four
copies of `L₃`: `L₃(f₀, f₁, f₂)` and `L₃(f_{i+1}, -f_{i+2}, -f₃)` (indices mod `3`). -/
noncomputable def l4Lines (f : Fin 4 → V) : Set (Submodule ℂ V) :=
  l3Lines ![f 0, f 1, f 2] ∪ l3Lines ![f 1, -f 2, -f 3] ∪ l3Lines ![f 2, -f 0, -f 3] ∪
    l3Lines ![f 0, -f 1, -f 3]

omit [FiniteDimensional ℂ V] in
/-- Multiplying a coordinate by `ω` with the ternary reflection in its line. -/
theorem coord_mul_mem {N : Set (Submodule ℂ V)} (hN : IsTernaryClosed N) {g : V}
    (hg : inner ℂ g g = (1 : ℂ)) (hgN : ℂ ∙ g ∈ N) {x : V} (hxN : ℂ ∙ x ∈ N) :
    ℂ ∙ (x + ((omegaC - 1) * inner ℂ g x) • g) ∈ N := by
  have := hN _ _ (inner_theta_smul hg) ((span_theta_smul g).symm ▸ hgN) hxN
  rwa [tref_unit hg thetaC_conj_mul] at this

omit [FiniteDimensional ℂ V] in
theorem orthonormal_three_of {g0 g1 g2 : V} (h00 : inner ℂ g0 g0 = (1 : ℂ))
    (h11 : inner ℂ g1 g1 = (1 : ℂ)) (h22 : inner ℂ g2 g2 = (1 : ℂ)) (h01 : inner ℂ g0 g1 = 0)
    (h02 : inner ℂ g0 g2 = 0) (h12 : inner ℂ g1 g2 = 0) : Orthonormal ℂ ![g0, g1, g2] := by
  have h10 : inner ℂ g1 g0 = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h20 : inner ℂ g2 g0 = 0 := by rw [← inner_conj_symm, h02, map_zero]
  have h21 : inner ℂ g2 g1 = 0 := by rw [← inner_conj_symm, h12, map_zero]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h10, h12, h20, h21, norm_one_of_inner h00, norm_one_of_inner h11,
      norm_one_of_inner h22]

omit [FiniteDimensional ℂ V] in
/-- [LT, §8.5.4] `L₄(f)` is generated by `L₃(f₀, f₁, f₂)` and the line of `f₁ - f₂ - f₃`. -/
theorem l4Lines_subset {f : Fin 4 → V} (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsTernaryClosed N) (h3 : l3Lines ![f 0, f 1, f 2] ⊆ N)
    (hx : ℂ ∙ (f 1 - f 2 - f 3) ∈ N) : l4Lines f ⊆ N := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hii : ∀ i, inner ℂ (f i) (f i) = (1 : ℂ) := fun i => by rw [hee, ite_eq_left rfl]
  have hij : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i j h => by rw [hee, ite_eq_right h]
  have nn : ∀ i, inner ℂ (-f i) (-f i) = (1 : ℂ) := fun i => by rw [inner_neg_neg, hii]
  have neg : ∀ v : V, ℂ ∙ (-v) = ℂ ∙ v := fun v => by
    rw [show -v = (-1 : ℂ) • v by simp, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))]
  have c : ∀ i : Fin 3, ℂ ∙ (![f 0, f 1, f 2] i) ∈ N := fun i => h3 (Or.inl ⟨i, rfl⟩)
  have c0 : ℂ ∙ f 0 ∈ N := c 0
  have c1 : ℂ ∙ f 1 ∈ N := c 1
  have c2 : ℂ ∙ f 2 ∈ N := c 2
  have pat : ∀ p q : ℕ, ℂ ∙ (f 0 + omegaC ^ p • f 1 + omegaC ^ q • f 2) ∈ N := fun p q =>
    h3 (Or.inr ⟨(p, q), rfl⟩)
  -- The first copy `L₃(f₁, -f₂, -f₃)`.
  have o1 := orthonormal_three_of (hii 1) (nn 2) (nn 3) (by simp [hij]) (by simp [hij])
    (by simp [hij])
  have A := l3Lines_subset o1 hN (by simpa using c1) (by simpa [neg] using c2)
    (by simpa [sub_eq_add_neg, add_assoc] using hx)
  have c3 : ℂ ∙ f 3 ∈ N := by simpa [neg] using A (Or.inl ⟨2, rfl⟩)
  have hpq : ∀ p q : ℕ, inner ℂ (f 0 + omegaC ^ p • f 1 + omegaC ^ q • f 2)
      (f 0 + omegaC ^ p • f 1 + omegaC ^ q • f 2) = (3 : ℂ) := fun p q => by
    have hn : ∀ k : ℕ, omegaC ^ k * (omegaC ^ 2) ^ k = 1 := fun k => by
      rw [← pow_mul, ← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, omegaC_cube, one_pow]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hii,
      hij 0 1 (by decide), hij 0 2 (by decide), hij 1 0 (by decide), hij 1 2 (by decide),
      hij 2 0 (by decide), hij 2 1 (by decide), map_pow, conj_omegaC]
    simp only [mul_zero, add_zero, zero_add, mul_one]
    rw [hn, hn]; norm_num
  have i3 : ∀ i : Fin 4, i ≠ 3 → inner ℂ (f i) (f 3) = 0 := fun i h => hij i 3 h
  -- The second copy `L₃(f₂, -f₀, -f₃)`.
  have y1 := hN _ _ (hpq 0 1) (pat 0 1) hx
  rw [show tref (f 0 + omegaC ^ 0 • f 1 + omegaC ^ 1 • f 2) (f 1 - f 2 - f 3) =
      -f 0 + omegaC ^ 2 • f 2 - f 3 by
    simp only [tref, inner_add_left, inner_sub_right, inner_smul_left, hii, hij 0 1 (by decide),
      hij 0 2 (by decide), hij 1 2 (by decide), hij 2 1 (by decide), i3 0 (by decide),
      i3 1 (by decide), i3 2 (by decide), pow_zero, pow_one, conj_omegaC, map_one]
    linear_combination (norm := module)
      ((omegaC_sq_add - omegaC_cube) / 3) • f 0 + ((omegaC_sq_add - omegaC_cube) / 3) • f 1 +
      (-omegaC_sq_add + omegaC * ((omegaC_sq_add - omegaC_cube) / 3)) • f 2] at y1
  have y1' := coord_mul_mem hN (hii 2) c2 y1
  rw [show -f 0 + omegaC ^ 2 • f 2 - f 3 + ((omegaC - 1) * inner ℂ (f 2) (-f 0 + omegaC ^ 2 • f 2 -
      f 3)) • f 2 = f 2 + -f 0 + -f 3 by
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right, hii,
      hij 2 0 (by decide), i3 2 (by decide)]
    linear_combination (norm := module) (omegaC_cube) • f 2] at y1'
  have o2 := orthonormal_three_of (hii 2) (nn 0) (nn 3) (by simp [hij]) (by simp [hij])
    (by simp [hij])
  have B := l3Lines_subset o2 hN (by simpa using c2) (by simpa [neg] using c0) (by simpa using y1')
  -- The third copy `L₃(f₀, -f₁, -f₃)`.
  have y2 := hN _ _ (hpq 2 2) (pat 2 2) y1'
  rw [show tref (f 0 + omegaC ^ 2 • f 1 + omegaC ^ 2 • f 2) (f 2 + -f 0 + -f 3) =
      omegaC ^ 2 • f 0 - f 1 - f 3 by
    simp only [tref, inner_add_left, inner_add_right, inner_neg_right, inner_smul_left, hii,
      hij 0 2 (by decide), hij 1 2 (by decide), hij 2 0 (by decide),
      hij 1 0 (by decide), i3 0 (by decide), i3 1 (by decide), i3 2 (by decide), map_pow,
      conj_omegaC]
    linear_combination (norm := module)
      (-omegaC_sq_add + ((omegaC ^ 2 - omegaC) * omegaC_cube + omegaC_sq_add) / 3) • f 0 +
      (-omegaC_cube + omegaC ^ 2 * (((omegaC ^ 2 - omegaC) * omegaC_cube + omegaC_sq_add) / 3)) •
        f 1 +
      (-omegaC_cube + omegaC ^ 2 * (((omegaC ^ 2 - omegaC) * omegaC_cube + omegaC_sq_add) / 3)) •
        f 2] at y2
  have y2' := coord_mul_mem hN (hii 0) c0 y2
  rw [show omegaC ^ 2 • f 0 - f 1 - f 3 + ((omegaC - 1) * inner ℂ (f 0) (omegaC ^ 2 • f 0 - f 1 -
      f 3)) • f 0 = f 0 + -f 1 + -f 3 by
    simp only [inner_sub_right, inner_smul_right, hii, hij 0 1 (by decide), i3 0 (by decide)]
    linear_combination (norm := module) (omegaC_cube) • f 0] at y2'
  have o3 := orthonormal_three_of (hii 0) (nn 1) (nn 3) (by simp [hij]) (by simp [hij])
    (by simp [hij])
  have C := l3Lines_subset o3 hN (by simpa using c0) (by simpa [neg] using c1) (by simpa using y2')
  exact Set.union_subset (Set.union_subset (Set.union_subset h3 A) B) C

omit [FiniteDimensional ℂ V] in
/-- [LT, Lemma 8.25] A tall root of a ternary system `L ⊇ L₄(f)` that is not orthogonal to all
`f_i` spans a line of `L₄(f)`. -/
theorem mem_l4Lines {L : Set (Submodule ℂ V)} (hL : IsTernarySystem L) {f : Fin 4 → V}
    (hf : Orthonormal ℂ f) (h4 : l4Lines f ⊆ L) {x : V} (hx : inner ℂ x x = (3 : ℂ))
    (hxL : ℂ ∙ x ∈ L) (hn : ¬ ∀ i, ℂ ∙ x ⟂ ℂ ∙ f i) : ℂ ∙ x ∈ l4Lines f := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hii : ∀ i, inner ℂ (f i) (f i) = (1 : ℂ) := fun i => by rw [hee, ite_eq_left rfl]
  have hij : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i j h => by rw [hee, ite_eq_right h]
  set α := fun i => inner ℂ (f i) x
  -- The lines of the `f i` and four further roots of `L₄(f)`.
  have mf : ∀ i, ℂ ∙ f i ∈ l4Lines f := by
    intro i; fin_cases i
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨0, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨1, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨2, rfl⟩)))
    · have : ℂ ∙ (-f 3) = ℂ ∙ f 3 := by
        rw [show -f 3 = (-1 : ℂ) • f 3 by simp,
          Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))]
      exact Or.inl (Or.inl (Or.inr (Or.inl ⟨2, this⟩)))
  have pt : ∀ g : Fin 3 → V, ℂ ∙ (g 0 + g 1 + g 2) ∈ l3Lines g := fun g =>
    Or.inr ⟨(0, 0), by simp⟩
  have mb : ℂ ∙ (f 0 + f 1 + f 2) ∈ l4Lines f := Or.inl (Or.inl (Or.inl (pt ![f 0, f 1, f 2])))
  have mg0 : ℂ ∙ (f 1 - f 2 - f 3) ∈ l4Lines f := Or.inl (Or.inl (Or.inr (by
    simpa [sub_eq_add_neg, add_assoc] using pt ![f 1, -f 2, -f 3])))
  have mg1 : ℂ ∙ (f 2 - f 0 - f 3) ∈ l4Lines f := Or.inl (Or.inr (by
    simpa [sub_eq_add_neg, add_assoc] using pt ![f 2, -f 0, -f 3]))
  have mg2 : ℂ ∙ (f 0 - f 1 - f 3) ∈ l4Lines f := Or.inr (by
    simpa [sub_eq_add_neg, add_assoc] using pt ![f 0, -f 1, -f 3])
  -- A root of `L₄(f)` whose inner product with `x` has absolute value `1` spans the line of `x`.
  have hang : ∀ r, inner ℂ r r = (3 : ℂ) → ℂ ∙ r ∈ l4Lines f → ‖inner ℂ r x‖ = 1 →
      ℂ ∙ x ∈ l4Lines f := by
    intro r hr hrL h1
    by_cases he : ℂ ∙ r = ℂ ∙ x
    · rw [← he]; exact hrL
    rcases hL.2.2 r x hr hx (h4 hrL) hxL he with e | e
    · rw [e, norm_zero] at h1; norm_num at h1
    · rw [h1] at e; norm_num at e
  have n3 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
      ∀ (s t : ℂ), (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      inner ℂ (f a + s • f b + t • f c) (f a + s • f b + t • f c) = (3 : ℂ) := by
    intro a b c d hab hac hbc _ _ _ s t hs ht
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hii,
      hij a b hab, hij a c hac, hij b c hbc, hij b a hab.symm, hij c a hac.symm, hij c b hbc.symm]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  have rb : inner ℂ (f 0 + f 1 + f 2) (f 0 + f 1 + f 2) = (3 : ℂ) := by
    simpa using n3 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      1 1 (Or.inl rfl) (Or.inl rfl)
  have r0 : inner ℂ (f 1 - f 2 - f 3) (f 1 - f 2 - f 3) = (3 : ℂ) := by
    simpa [sub_eq_add_neg] using n3 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have r1 : inner ℂ (f 2 - f 0 - f 3) (f 2 - f 0 - f 3) = (3 : ℂ) := by
    simpa [sub_eq_add_neg] using n3 2 0 3 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have r2 : inner ℂ (f 0 - f 1 - f 3) (f 0 - f 1 - f 3) = (3 : ℂ) := by
    simpa [sub_eq_add_neg] using n3 0 1 3 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have ib : inner ℂ (f 0 + f 1 + f 2) x = α 0 + α 1 + α 2 := by
    simp only [inner_add_left, α]
  have i0 : inner ℂ (f 1 - f 2 - f 3) x = α 1 - α 2 - α 3 := by simp only [inner_sub_left, α]
  have i1 : inner ℂ (f 2 - f 0 - f 3) x = α 2 - α 0 - α 3 := by simp only [inner_sub_left, α]
  have i2 : inner ℂ (f 0 - f 1 - f 3) x = α 0 - α 1 - α 3 := by simp only [inner_sub_left, α]
  -- Each coordinate is `0` or of absolute value `1`, unless `x` is a coordinate line.
  have coord : ∀ i, ℂ ∙ x = ℂ ∙ f i ∨ α i = 0 ∨ ‖α i‖ = 1 := by
    intro i
    by_cases he : ℂ ∙ (thetaC • f i) = ℂ ∙ x
    · left; rw [← he, span_theta_smul]
    right
    rcases hL.2.2 _ _ (inner_theta_smul (hii i)) hx
      ((span_theta_smul (f i)).symm ▸ h4 (mf i)) hxL he with e | e
    · left; rw [inner_smul_left] at e
      exact (mul_eq_zero.mp e).resolve_left (by simpa using thetaC_ne_zero)
    · right; rw [inner_smul_left, norm_mul, Complex.norm_conj, mul_pow] at e
      have ht : ‖thetaC‖ ^ 2 = 3 := by
        have := thetaC_conj_mul; rw [Complex.conj_mul'] at this; exact_mod_cast this
      rw [ht] at e
      have : ‖α i‖ ^ 2 = 1 := by simp only [α]; linarith
      nlinarith [norm_nonneg (α i)]
  by_cases hc : ∃ i, ℂ ∙ x = ℂ ∙ f i
  · obtain ⟨i, hi⟩ := hc; rw [hi]; exact mf i
  push Not at hc
  have c : ∀ i, α i = 0 ∨ ‖α i‖ = 1 := fun i => (coord i).resolve_left (hc i)
  -- Decomposition of `x`.
  obtain ⟨-, hdec⟩ := norm_sq_eq_sum_add hf x
  rw [Fin.sum_univ_four] at hdec
  have hxx : ‖x‖ ^ 2 = 3 := by
    have : ((‖x‖ ^ 2 : ℝ) : ℂ) = 3 := by rw [← hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    exact_mod_cast this
  have hw0 : ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 + ‖α 2‖ ^ 2 + ‖α 3‖ ^ 2 = 3 →
      x = α 0 • f 0 + α 1 • f 1 + α 2 • f 2 + α 3 • f 3 := fun h => by
    have : ‖x - ∑ j, inner ℂ (f j) x • f j‖ = 0 := by
      have := hdec; simp only [α] at h; nlinarith [norm_nonneg (x - ∑ j, inner ℂ (f j) x • f j)]
    rw [norm_eq_zero, sub_eq_zero, Fin.sum_univ_four] at this; exact this
  have ortho : ∀ i, α i = 0 → ℂ ∙ x ⟂ ℂ ∙ f i := fun i h =>
    isOrtho_span_of_inner (by rw [← inner_conj_symm]; simp only [α] at h; rw [h, map_zero])
  -- The four copies of `L₃` lie in `L`.
  have nn : ∀ i, inner ℂ (-f i) (-f i) = (1 : ℂ) := fun i => by rw [inner_neg_neg, hii]
  have spanL3 : ∀ g : Fin 3 → V, Orthonormal ℂ g → l3Lines g ⊆ l4Lines f →
      x = inner ℂ (g 0) x • g 0 + inner ℂ (g 1) x • g 1 + inner ℂ (g 2) x • g 2 →
      ℂ ∙ x ∈ l4Lines f := fun g hg hgL hs =>
    hgL (mem_l3Lines_of_span hL hg (hgL.trans h4) hx hxL hs)
  -- Three unit coordinates: `x` lies in the span of one of the four frames.
  have o012 : Orthonormal ℂ ![f 0, f 1, f 2] := orthonormal_three_of (hii 0) (hii 1) (hii 2)
    (hij 0 1 (by decide)) (hij 0 2 (by decide)) (hij 1 2 (by decide))
  have o123 : Orthonormal ℂ ![f 1, -f 2, -f 3] := orthonormal_three_of (hii 1) (nn 2) (nn 3)
    (by simp [hij]) (by simp [hij]) (by simp [hij])
  have o203 : Orthonormal ℂ ![f 2, -f 0, -f 3] := orthonormal_three_of (hii 2) (nn 0) (nn 3)
    (by simp [hij]) (by simp [hij]) (by simp [hij])
  have o013 : Orthonormal ℂ ![f 0, -f 1, -f 3] := orthonormal_three_of (hii 0) (nn 1) (nn 3)
    (by simp [hij]) (by simp [hij]) (by simp [hij])
  rcases c 0 with h0 | h0 <;> rcases c 1 with h1 | h1 <;> rcases c 2 with h2 | h2 <;>
    rcases c 3 with h3 | h3
  all_goals try first
    | (exfalso; apply hn; intro i; fin_cases i <;>
       first | exact ortho 0 h0 | exact ortho 1 h1 | exact ortho 2 h2 | exact ortho 3 h3)
    | (exfalso; simp only [α] at h0 h1 h2 h3; rw [h0, h1, h2, h3] at hdec;
       nlinarith [norm_nonneg (x - ∑ j, inner ℂ (f j) x • f j)])
    | (refine hang _ rb mb ?_; rw [ib]; simp [h0, h1, h2]; done)
    | (refine hang _ r0 mg0 ?_; rw [i0]; simp [h1, h2, h3]; done)
    | (refine hang _ r1 mg1 ?_; rw [i1]; simp [h0, h2, h3]; done)
    | (refine hang _ r2 mg2 ?_; rw [i2]; simp [h0, h1, h3]; done)
  all_goals
    have hs := hw0 (by simp only [α] at h0 h1 h2 h3 ⊢; rw [h0, h1, h2, h3]; norm_num)
    simp only [α] at hs h0 h1 h2 h3
    first
    | (refine spanL3 _ o012 (fun ℓ h => Or.inl (Or.inl (Or.inl h))) ?_
       simp []
       conv_lhs => rw [hs]
       rw [h3]; module)
    | (refine spanL3 _ o123 (fun ℓ h => Or.inl (Or.inl (Or.inr h))) ?_
       simp [inner_neg_left]
       conv_lhs => rw [hs]
       rw [h0]; module)
    | (refine spanL3 _ o203 (fun ℓ h => Or.inl (Or.inr h)) ?_
       simp [inner_neg_left]
       conv_lhs => rw [hs]
       rw [h1]; module)
    | (refine spanL3 _ o013 (fun ℓ h => Or.inr h) ?_
       simp [inner_neg_left]
       conv_lhs => rw [hs]
       rw [h2]; module)

omit [FiniteDimensional ℂ V] in
/-- A line `⟨u f_z + v f_j + w f_k⟩` with `u, v, w` powers of `ω` and `{z, j, k} = {0, 1, 2}` lies in
`L₃(f)`. -/
theorem l3_unit_mem (f : Fin 3 → V) {z j k : Fin 3} (hjk : (z = 0 ∧ j = 1 ∧ k = 2) ∨
    (z = 1 ∧ j = 2 ∧ k = 0) ∨ (z = 2 ∧ j = 0 ∧ k = 1)) (r : ℕ) :
    ℂ ∙ (f z + f j + omegaC ^ r • f k) ∈ l3Lines f := by
  have hω0 : omegaC ≠ 0 := by
    intro e; have := omegaC_cube; rw [e] at this; norm_num at this
  rcases hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using l3_pattern_mem (f := f) one_ne_zero 0 r
  · have := l3_pattern_mem (f := f) (pow_ne_zero r hω0) (2 * r) (2 * r)
    convert this using 2
    have e : omegaC ^ r * omegaC ^ (2 * r) = 1 := by
      rw [← pow_add, show r + 2 * r = 3 * r by ring, pow_mul, omegaC_cube, one_pow]
    simp only [smul_add, smul_smul, e, one_smul]; abel
  · simpa [add_comm, add_left_comm, add_assoc] using l3_pattern_mem (f := f) one_ne_zero r 0

omit [FiniteDimensional ℂ V] in
/-- [LT, Lemma 8.24] A tall root `x` of a ternary system `L ⊇ L₃(f)` outside the span of `f` and not
orthogonal to it gives an orthonormal family `g` of length `4` with `L₄(g) ⊆ L`. -/
theorem exists_l4Lines {L : Set (Submodule ℂ V)} (hL : IsTernarySystem L) {f : Fin 3 → V}
    (hf : Orthonormal ℂ f) (h3 : l3Lines f ⊆ L) {x : V} (hx : inner ℂ x x = (3 : ℂ))
    (hxL : ℂ ∙ x ∈ L) (hn : ¬ ∀ i, ℂ ∙ x ⟂ ℂ ∙ f i)
    (hw : x ≠ inner ℂ (f 0) x • f 0 + inner ℂ (f 1) x • f 1 + inner ℂ (f 2) x • f 2) :
    ∃ g : Fin 4 → V, Orthonormal ℂ g ∧ l4Lines g ⊆ L := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hii : ∀ i, inner ℂ (f i) (f i) = (1 : ℂ) := fun i => by rw [hee, ite_eq_left rfl]
  have hij : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i j h => by rw [hee, ite_eq_right h]
  set α := fun i => inner ℂ (f i) x
  set w := x - (α 0 • f 0 + α 1 • f 1 + α 2 • f 2) with hwdef
  have hw0 : w ≠ 0 := fun h => hw (sub_eq_zero.mp h)
  have hfw : ∀ i, inner ℂ (f i) w = 0 := by
    intro i; fin_cases i <;>
      simp [w, α, inner_sub_right, inner_add_right, inner_smul_right, hee, hf.1 0, hf.1 1, hf.1 2]
  -- `x` lies on no line of the span of `f`.
  have hxspan : ∀ v : V, (∃ a b c : ℂ, v = a • f 0 + b • f 1 + c • f 2) → ℂ ∙ v ≠ ℂ ∙ x := by
    rintro v ⟨a, b, c, rfl⟩ he
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (he ▸ Submodule.mem_span_singleton_self x : x ∈ ℂ ∙ (a • f 0 + b • f 1 + c • f 2))
    apply hw0
    rw [hwdef]
    simp only [α, ← ht, inner_smul_right, inner_add_right, inner_smul_right, hee]
    simp; module
  have hnorm : ∀ r : ℕ, ‖omegaC ^ r‖ = 1 := fun r => by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one omegaC_cube (by norm_num), one_pow]
  have hωr : ∀ r : ℕ, starRingEnd ℂ (omegaC ^ r) * omegaC ^ r = 1 := fun r => by
    rw [Complex.conj_mul', hnorm]; simp
  have hdec : ∀ z j k : Fin 3, ((z = 0 ∧ j = 1 ∧ k = 2) ∨ (z = 1 ∧ j = 2 ∧ k = 0) ∨
      (z = 2 ∧ j = 0 ∧ k = 1)) → x = α z • f z + α j • f j + α k • f k + w := by
    rintro z j k (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp only [w] <;> abel
  -- The final step: a new frame `f_z, f_j, ω^r f_k, -α_j⁻¹ w`.
  have fin : ∀ z j k : Fin 3, ((z = 0 ∧ j = 1 ∧ k = 2) ∨ (z = 1 ∧ j = 2 ∧ k = 0) ∨
      (z = 2 ∧ j = 0 ∧ k = 1)) → ∀ r : ℕ, α z = 0 → ‖α j‖ = 1 → α k = -(omegaC ^ r * α j) →
      ‖w‖ = 1 → ∃ g : Fin 4 → V, Orthonormal ℂ g ∧ l4Lines g ⊆ L := by
    intro z j k hzjk r hz hj hk hwn
    have hzj : z ≠ j := by rcases hzjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hzk : z ≠ k := by rcases hzjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hjk : j ≠ k := by rcases hzjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hα0 : α j ≠ 0 := by intro e; rw [e, norm_zero] at hj; norm_num at hj
    set g3 := -(α j)⁻¹ • w
    have hww : inner ℂ w w = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hwn]; norm_num
    have hαα : starRingEnd ℂ (α j) * α j = 1 := by rw [Complex.conj_mul', hj]; simp
    have g33 : inner ℂ g3 g3 = (1 : ℂ) := by
      rw [inner_smul_left, inner_smul_right, hww, mul_one, map_neg, map_inv₀, neg_mul_neg,
        ← mul_inv, hαα, inv_one]
    have fg3 : ∀ i, inner ℂ (f i) g3 = 0 := fun i => by simp [g3, inner_smul_right, hfw]
    have fk : inner ℂ (omegaC ^ r • f k) (omegaC ^ r • f k) = (1 : ℂ) := by
      rw [inner_smul_left, inner_smul_right, hii, mul_one, hωr]
    set g : Fin 4 → V := ![f z, f j, omegaC ^ r • f k, g3]
    have hg : Orthonormal ℂ g := by
      have e : ∀ a b : V, inner ℂ a b = 0 → inner ℂ b a = 0 := fun a b h => by
        rw [← inner_conj_symm, h, map_zero]
      have z2 : inner ℂ (f z) (omegaC ^ r • f k) = 0 := by rw [inner_smul_right, hij z k hzk, mul_zero]
      have j2 : inner ℂ (f j) (omegaC ^ r • f k) = 0 := by rw [inner_smul_right, hij j k hjk, mul_zero]
      have k3 : inner ℂ (omegaC ^ r • f k) g3 = 0 := by rw [inner_smul_left, fg3, mul_zero]
      rw [orthonormal_iff_ite]
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [g, hij z j hzj, e _ _ (hij z j hzj), z2, e _ _ z2, j2, e _ _ j2, fg3,
          e _ _ (fg3 _), k3, e _ _ k3, hf.1 z, hf.1 j, hf.1 k, norm_smul, hnorm,
          norm_one_of_inner g33]
    have h3' : l3Lines ![g 0, g 1, g 2] ⊆ L := by
      have o := orthonormal_three_of (hii z) (hii j) fk (hij z j hzj)
        (by rw [inner_smul_right, hij z k hzk, mul_zero])
        (by rw [inner_smul_right, hij j k hjk, mul_zero])
      refine l3Lines_subset o hL.2.1 (h3 (Or.inl ⟨z, rfl⟩)) (h3 (Or.inl ⟨j, rfl⟩))
        (h3 (l3_unit_mem f hzjk r))
    refine ⟨g, hg, l4Lines_subset hg hL.2.1 h3' ?_⟩
    have : g 1 - g 2 - g 3 = (α j)⁻¹ • x := by
      rw [hdec z j k hzjk, hz, hk]
      simp only [g, g3, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have e := inv_mul_cancel₀ hα0
      show f j - omegaC ^ r • f k - -(α j)⁻¹ • w = _
      linear_combination (norm := module) (-e) • f j + (omegaC ^ r * e) • f k
    rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hα0))]
    exact hxL
  -- Coordinates are `0` or of absolute value `1`.
  have ht3 : ‖thetaC‖ ^ 2 = 3 := by
    have := thetaC_conj_mul; rw [Complex.conj_mul'] at this; exact_mod_cast this
  have coord : ∀ i, α i = 0 ∨ ‖α i‖ = 1 := by
    intro i
    have he : ℂ ∙ (thetaC • f i) ≠ ℂ ∙ x := by
      rw [span_theta_smul]
      refine hxspan (f i) ?_
      fin_cases i
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    rcases hL.2.2 _ _ (inner_theta_smul (hii i)) hx
      ((span_theta_smul (f i)).symm ▸ h3 (Or.inl ⟨i, rfl⟩)) hxL he with e | e
    · left; rw [inner_smul_left] at e
      exact (mul_eq_zero.mp e).resolve_left (by simpa using thetaC_ne_zero)
    · right; rw [inner_smul_left, norm_mul, Complex.norm_conj, mul_pow, ht3] at e
      have : ‖α i‖ ^ 2 = 1 := by simp only [α]; linarith
      nlinarith [norm_nonneg (α i)]
  have hsum : ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 + ‖α 2‖ ^ 2 + ‖w‖ ^ 2 = 3 := by
    obtain ⟨-, hn2⟩ := norm_sq_eq_sum_add hf x
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hn2
    have hxx : ‖x‖ ^ 2 = 3 := by
      have : ((‖x‖ ^ 2 : ℝ) : ℂ) = 3 := by rw [← hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      exact_mod_cast this
    have : w = x - (inner ℂ (f 0) x • f 0 + inner ℂ (f 1) x • f 1 + inner ℂ (f 2) x • f 2) := rfl
    rw [← this] at hn2; simp only [α]; linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  -- A root `r` in the span of `f` with `|(r, x)| = 1` is impossible.
  have hang : ∀ r : V, (∃ a b c : ℂ, r = a • f 0 + b • f 1 + c • f 2) → inner ℂ r r = (3 : ℂ) →
      ℂ ∙ r ∈ L → ‖inner ℂ r x‖ ≠ 1 := by
    intro r hr hrr hrL h1
    rcases hL.2.2 r x hrr hx hrL hxL (hxspan r hr) with e | e
    · rw [e, norm_zero] at h1; norm_num at h1
    · rw [h1] at e; norm_num at e
  have hb3 : inner ℂ (f 0 + f 1 + f 2) (f 0 + f 1 + f 2) = (3 : ℂ) := by
    simp only [inner_add_left, inner_add_right, hee]; simp; norm_num
  have hbL : ℂ ∙ (f 0 + f 1 + f 2) ∈ L := h3 (by simpa using l3_pattern_mem (f := f) one_ne_zero 0 0)
  have hbx : inner ℂ (f 0 + f 1 + f 2) x = α 0 + α 1 + α 2 := by simp only [inner_add_left, α]
  have hbcomb : ∃ a b c : ℂ, f 0 + f 1 + f 2 = a • f 0 + b • f 1 + c • f 2 := ⟨1, 1, 1, by simp⟩
  have hspan' : ∀ v ∈ span ℂ (Set.range f), ∃ a b c : ℂ, v = a • f 0 + b • f 1 + c • f 2 := by
    intro v hv
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp hv
    exact ⟨c 0, c 1, c 2, by rw [← hc, Fin.sum_univ_three]⟩
  have mem : ∀ i, f i ∈ span ℂ (Set.range f) := fun i => subset_span ⟨i, rfl⟩
  -- Two unit coordinates.
  have two : ∀ z j k : Fin 3, ((z = 0 ∧ j = 1 ∧ k = 2) ∨ (z = 1 ∧ j = 2 ∧ k = 0) ∨
      (z = 2 ∧ j = 0 ∧ k = 1)) → α z = 0 → ‖α j‖ = 1 → ‖α k‖ = 1 →
      ∃ g : Fin 4 → V, Orthonormal ℂ g ∧ l4Lines g ⊆ L := by
    intro z j k hzjk hz hj hk
    have hzj : z ≠ j := by rcases hzjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hzk : z ≠ k := by rcases hzjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hjk : j ≠ k := by rcases hzjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hs : ‖α z‖ ^ 2 + ‖α j‖ ^ 2 + ‖α k‖ ^ 2 = ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 + ‖α 2‖ ^ 2 := by
      rcases hzjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring
    have hwn : ‖w‖ = 1 := by
      rw [hz, norm_zero, hj, hk] at hs
      have : ‖w‖ ^ 2 = 1 := by linarith
      nlinarith
    set b : ℕ → V := fun r => f z + f j + omegaC ^ r • f k
    have hbb : ∀ r, inner ℂ (b r) (b r) = (3 : ℂ) := fun r => by
      simp only [b, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hii,
        hij z j hzj, hij z k hzk, hij j k hjk, hij j z hzj.symm, hij k z hzk.symm,
        hij k j hjk.symm]
      norm_num
      rw [mul_comm, ← map_pow, hωr]; norm_num
    have hbm : ∀ r, b r ∈ span ℂ (Set.range f) := fun r =>
      add_mem (add_mem (mem z) (mem j)) (smul_mem _ _ (mem k))
    have hbL : ∀ r, ℂ ∙ b r ∈ L := fun r => h3 (l3_unit_mem f hzjk r)
    have hkb : ∀ r, inner ℂ (f k) (b r) = omegaC ^ r := fun r => by
      simp only [b, inner_add_right, inner_smul_right, hii, hij k z hzk.symm, hij k j hjk.symm]
      ring
    have t1 : tref (thetaC • f k) (b 0) = b 1 := by
      rw [tref_unit (hii k) thetaC_conj_mul, hkb]; simp only [b]; module
    have t2 : tref (thetaC • f k) (tref (thetaC • f k) (b 0)) = b 2 := by
      rw [t1, tref_unit (hii k) thetaC_conj_mul, hkb]; simp only [b]
      linear_combination (norm := module) (omegaC_sq_add * 0) • f k
    have hab : ‖inner ℂ (thetaC • f k) (b 0)‖ ^ 2 = 3 := by
      rw [inner_smul_left, hkb, norm_mul, Complex.norm_conj, hnorm, mul_one, ht3]
    have hm0 : ℂ ∙ (thetaC • f k) ∈ L := (span_theta_smul (f k)).symm ▸ h3 (Or.inl ⟨k, rfl⟩)
    have hne : ∀ v ∈ span ℂ (Set.range f), ℂ ∙ x ≠ ℂ ∙ v := fun v hv he =>
      hxspan v (hspan' v hv) he.symm
    rcases orth_L2 hL.2.2 (inner_theta_smul (hii k)) (hbb 0) hx (hbL 0) hxL hm0 (t1 ▸ hbL 1)
      (t2 ▸ hbL 2) hab ⟨hne _ (smul_mem _ _ (mem k)), hne _ (hbm 0), t1 ▸ hne _ (hbm 1),
        t2 ▸ hne _ (hbm 2)⟩ with e | e | e | e
    · exfalso; rw [inner_smul_left] at e
      have : α k = 0 := (mul_eq_zero.mp e).resolve_left (by simpa using thetaC_ne_zero)
      rw [this, norm_zero] at hk; norm_num at hk
    · simp only [b, inner_add_left, inner_smul_left, map_pow, conj_omegaC] at e
      exact fin z j k hzjk 0 hz hj (by simp only [α] at hz ⊢; linear_combination e - hz) hwn
    · rw [t1] at e
      simp only [b, inner_add_left, inner_smul_left, map_pow, conj_omegaC] at e
      exact fin z j k hzjk 1 hz hj (by
        simp only [α] at hz ⊢; linear_combination omegaC * e - omegaC * hz -
          inner ℂ (f k) x * omegaC_cube) hwn
    · rw [t2] at e
      simp only [b, inner_add_left, inner_smul_left, map_pow, conj_omegaC] at e
      exact fin z j k hzjk 2 hz hj (by
        simp only [α] at hz ⊢; linear_combination omegaC ^ 2 * e - omegaC ^ 2 * hz -
          (omegaC ^ 2 + omegaC + 1) * inner ℂ (f k) x * omegaC_cube * 0 -
          inner ℂ (f k) x * (omegaC ^ 3 + 1) * omegaC_cube) hwn
  have ortho : ∀ i, α i = 0 → ℂ ∙ x ⟂ ℂ ∙ f i := fun i h =>
    isOrtho_span_of_inner (by rw [← inner_conj_symm]; simp only [α] at h; rw [h, map_zero])
  rcases coord 0 with h0 | h0 <;> rcases coord 1 with h1 | h1 <;> rcases coord 2 with h2 | h2
  · exfalso; apply hn; intro i; fin_cases i
    · exact ortho 0 h0
    · exact ortho 1 h1
    · exact ortho 2 h2
  · exfalso; exact hang _ hbcomb hb3 hbL (by rw [hbx, h0, h1]; simpa using h2)
  · exfalso; exact hang _ hbcomb hb3 hbL (by rw [hbx, h0, h2]; simpa using h1)
  · exact two 0 1 2 (Or.inl ⟨rfl, rfl, rfl⟩) h0 h1 h2
  · exfalso; exact hang _ hbcomb hb3 hbL (by rw [hbx, h1, h2]; simpa using h0)
  · exact two 1 2 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h1 h2 h0
  · exact two 2 0 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h2 h0 h1
  · exfalso; rw [h0, h1, h2] at hsum
    have : ‖w‖ ^ 2 = 0 := by linarith
    nlinarith

end L4Model

section Classification

/-- The line system `L₂` of four lines generated by tall roots `a, b` [LT, §8.5.2]. -/
noncomputable def l2Lines (a b : V) : Set (Submodule ℂ V) :=
  {ℂ ∙ a, ℂ ∙ b, ℂ ∙ tref a b, ℂ ∙ tref a (tref a b)}

theorem two_add_omega_ne : (2 : ℂ) + omegaC ≠ 0 ∧ (2 : ℂ) + omegaC ^ 2 ≠ 0 := by
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have ho2 : omegaC ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by rw [← conj_omegaC]; rfl
  constructor <;> intro e <;> have := congrArg Complex.im e
  · simp [omegaC] at this
  · rw [ho2] at this; simp at this

omit [FiniteDimensional ℂ V] in
/-- The roots of `L₂` have nonzero inner products with `a` and `b`. -/
theorem l2_inner_ne {a b : V} (ha : inner ℂ a a = (3 : ℂ)) (hb : inner ℂ b b = (3 : ℂ))
    (hab : ‖inner ℂ a b‖ ^ 2 = 3) :
    inner ℂ b a ≠ 0 ∧ inner ℂ (tref a b) a ≠ 0 ∧ inner ℂ (tref a (tref a b)) a ≠ 0 ∧
      inner ℂ a b ≠ 0 ∧ inner ℂ (tref a b) b ≠ 0 ∧ inner ℂ (tref a (tref a b)) b ≠ 0 := by
  have hk : starRingEnd ℂ (inner ℂ a b) * inner ℂ a b = 3 := by
    rw [Complex.conj_mul']; exact_mod_cast hab
  have hk0 : inner ℂ a b ≠ 0 := by intro e; rw [e, mul_zero] at hk; norm_num at hk
  have hba : inner ℂ b a = starRingEnd ℂ (inner ℂ a b) := by rw [← inner_conj_symm]
  have hconj0 : starRingEnd ℂ (inner ℂ a b) ≠ 0 := (map_ne_zero _).mpr hk0
  have hk0' : inner ℂ b a ≠ 0 := by rw [hba]; exact hconj0
  have hω0 : omegaC ≠ 0 := by intro e; have := omegaC_cube; rw [e] at this; norm_num at this
  obtain ⟨n1, n2⟩ := two_add_omega_ne
  have c1 : starRingEnd ℂ ((omegaC - 1) / 3 * inner ℂ a b) = (omegaC ^ 2 - 1) / 3 *
      starRingEnd ℂ (inner ℂ a b) := by
    rw [map_mul, map_div₀, map_sub, conj_omegaC, map_one, map_ofNat]
  have c2 : starRingEnd ℂ ((omegaC ^ 2 - 1) / 3 * inner ℂ a b) = (omegaC - 1) / 3 *
      starRingEnd ℂ (inner ℂ a b) := by
    rw [map_mul, map_div₀, map_sub, map_pow, conj_omegaC, map_one, map_ofNat]
    congr 2; linear_combination (omegaC ^ 2 - omegaC) * omegaC_sq_add
  have e1 : inner ℂ (tref a b) a = starRingEnd ℂ (inner ℂ a b) * omegaC ^ 2 := by
    rw [tref, inner_add_left, inner_smul_left, c1, ha, hba]; ring
  have e2 : inner ℂ (tref a (tref a b)) a = starRingEnd ℂ (inner ℂ a b) * omegaC := by
    rw [tref_tref _ _ ha, inner_add_left, inner_smul_left, c2, ha, hba]; ring
  have e3 : inner ℂ (tref a b) b = 2 + omegaC ^ 2 := by
    rw [tref, inner_add_left, inner_smul_left, c1, hb]
    linear_combination (omegaC ^ 2 - 1) / 3 * hk
  have e4 : inner ℂ (tref a (tref a b)) b = 2 + omegaC := by
    rw [tref_tref _ _ ha, inner_add_left, inner_smul_left, c2, hb]
    linear_combination (omegaC - 1) / 3 * hk
  refine ⟨hk0', ?_, ?_, hk0, by rw [e3]; exact n2, by rw [e4]; exact n1⟩
  · rw [e1]; exact mul_ne_zero hconj0 (pow_ne_zero 2 hω0)
  · rw [e2]; exact mul_ne_zero hconj0 hω0

/-- Every line of a line system is spanned by a tall root, of norm `√3`. -/
theorem exists_tall_root_of_mem {L : Set (Submodule ℂ V)} (hL : IsLineSystem L)
    {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ L) : ∃ x : V, inner ℂ x x = (3 : ℂ) ∧ ℓ = ℂ ∙ x := by
  obtain ⟨e, he, rfl⟩ := exists_norm_eq_one_eq_span (hL ℓ hℓ)
  refine ⟨((√3 : ℝ) : ℂ) • e, ?_, ?_⟩
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he, Complex.conj_ofReal]
    have h3 : ((√3 : ℝ) : ℂ) * (√3 : ℝ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
    norm_num; exact h3
  · exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simp)) e).symm

omit [FiniteDimensional ℂ V] in
theorem isOrtho_iff_inner {x v : V} : ℂ ∙ x ⟂ ℂ ∙ v ↔ inner ℂ v x = 0 := by
  rw [Submodule.isOrtho_span]
  constructor
  · intro h; rw [← inner_conj_symm, h rfl rfl, map_zero]
  · rintro h a ha b hb
    rw [Set.mem_singleton_iff] at ha hb; subst ha hb
    rw [← inner_conj_symm, h, map_zero]

omit [FiniteDimensional ℂ V] in
theorem l3Lines_le {f : Fin 3 → V} {W : Submodule ℂ V} (hW : ∀ i, f i ∈ W) :
    ∀ ℓ ∈ l3Lines f, ℓ ≤ W := by
  rintro ℓ (⟨i, rfl⟩ | ⟨⟨p, q⟩, rfl⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (hW i)
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (add_mem (add_mem (hW 0) (smul_mem _ _ (hW 1))) (smul_mem _ _ (hW 2)))

omit [FiniteDimensional ℂ V] in
theorem l4Lines_le {f : Fin 4 → V} :
    ∀ ℓ ∈ l4Lines f, ℓ ≤ span ℂ (Set.range f) := by
  have m : ∀ i, f i ∈ span ℂ (Set.range f) := fun i => subset_span ⟨i, rfl⟩
  have mn : ∀ i, -f i ∈ span ℂ (Set.range f) := fun i => neg_mem (m i)
  rintro ℓ (((h | h) | h) | h)
  · exact l3Lines_le (fun i => by fin_cases i <;> simp [m]) ℓ h
  · exact l3Lines_le (fun i => by fin_cases i <;> simp [m, mn]) ℓ h
  · exact l3Lines_le (fun i => by fin_cases i <;> simp [m, mn]) ℓ h
  · exact l3Lines_le (fun i => by fin_cases i <;> simp [m, mn]) ℓ h

/-- [LT, Lemmas 8.24, 8.25] An indecomposable ternary system containing `L₃(f)` is `L₃(f)` or
some `L₄(g)`. -/
theorem eq_l3_or_l4 {L : Set (Submodule ℂ V)} (hL : IsTernarySystem L) (hind : ¬ IsDecomposable L)
    {f : Fin 3 → V} (hf : Orthonormal ℂ f) (h3 : l3Lines f ⊆ L) :
    L = l3Lines f ∨ ∃ g : Fin 4 → V, Orthonormal ℂ g ∧ L = l4Lines g := by
  have hne3 : ∃ ℓ ∈ l3Lines f, ¬ ∀ i, ℓ ⟂ ℂ ∙ f i := ⟨_, Or.inl ⟨0, rfl⟩, fun h => by
    have := h 0; rw [isOrtho_iff_inner] at this
    rw [inner_self_eq_zero] at this; exact hf.ne_zero 0 this⟩
  by_cases hx : ∃ x : V, inner ℂ x x = (3 : ℂ) ∧ ℂ ∙ x ∈ L ∧ (¬ ∀ i, ℂ ∙ x ⟂ ℂ ∙ f i) ∧
      x ≠ inner ℂ (f 0) x • f 0 + inner ℂ (f 1) x • f 1 + inner ℂ (f 2) x • f 2
  · obtain ⟨x, hx3, hxL, hxn, hxw⟩ := hx
    obtain ⟨g, hg, h4⟩ := exists_l4Lines hL hf h3 hx3 hxL hxn hxw
    right
    refine ⟨g, hg, eq_of_classification g hind h4 l4Lines_le (fun ℓ hℓ hn => ?_) ?_⟩
    · obtain ⟨y, hy, rfl⟩ := exists_tall_root_of_mem hL.1 hℓ
      exact mem_l4Lines hL hg h4 hy hℓ hn
    · refine ⟨_, Or.inl (Or.inl (Or.inl (Or.inl ⟨0, rfl⟩))), fun h => ?_⟩
      have := h 0; rw [isOrtho_iff_inner] at this
      simp only [Matrix.cons_val_zero] at this
      rw [inner_self_eq_zero] at this; exact hg.ne_zero 0 this
  · push Not at hx
    left
    refine eq_of_classification f hind h3
      (l3Lines_le fun i => subset_span ⟨i, rfl⟩) (fun ℓ hℓ hn => ?_) hne3
    obtain ⟨y, hy, rfl⟩ := exists_tall_root_of_mem hL.1 hℓ
    exact mem_l3Lines_of_span hL hf h3 hy hℓ (hx y hy hℓ (by push Not at hn; exact hn))

/-- [LT, Lemmas 8.22–8.25] An indecomposable ternary system is `L₁`, `L₂`, `L₃` or `L₄`. -/
theorem ternarySystem_classification {L : Set (Submodule ℂ V)} (hL : IsTernarySystem L)
    (hind : ¬ IsDecomposable L) (hne : L.Nonempty) :
    (∃ a : V, inner ℂ a a = (3 : ℂ) ∧ L = {ℂ ∙ a}) ∨
    (∃ a b : V, inner ℂ a a = (3 : ℂ) ∧ inner ℂ b b = (3 : ℂ) ∧ ‖inner ℂ a b‖ ^ 2 = 3 ∧
      L = l2Lines a b) ∨
    (∃ f : Fin 3 → V, Orthonormal ℂ f ∧ L = l3Lines f) ∨
    (∃ f : Fin 4 → V, Orthonormal ℂ f ∧ L = l4Lines f) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hne
  obtain ⟨a, ha, rfl⟩ := exists_tall_root_of_mem hL.1 hℓ₀
  -- `L₁`.
  by_cases h1 : ∃ ℓ ∈ L, ℓ ≠ ℂ ∙ a ∧ ¬ ℓ ⟂ ℂ ∙ a
  swap
  · push Not at h1
    left
    refine ⟨a, ha, eq_of_classification ![a] hind (by simpa using hℓ₀)
      (fun ℓ hℓ => by rw [Set.mem_singleton_iff.mp hℓ]; exact
        (Submodule.span_singleton_le_iff_mem _ _).mpr (subset_span ⟨0, rfl⟩))
      (fun ℓ hℓ hn => ?_) ⟨_, rfl, fun h0 => ?_⟩⟩
    · by_contra hne'
      exact hn (fun i => by fin_cases i; exact h1 ℓ hℓ hne')
    · have := h0 0; rw [isOrtho_iff_inner] at this
      simp only [Matrix.cons_val_zero] at this; rw [ha] at this; norm_num at this
  right
  obtain ⟨ℓ, hℓ, hℓa, hℓo⟩ := h1
  obtain ⟨b, hb, rfl⟩ := exists_tall_root_of_mem hL.1 hℓ
  have hab0 : inner ℂ a b ≠ 0 := fun h => hℓo (isOrtho_iff_inner.mpr h)
  have hab : ‖inner ℂ a b‖ ^ 2 = 3 :=
    (hL.2.2 a b ha hb hℓ₀ hℓ (Ne.symm hℓa)).resolve_left hab0
  have hb1 : ℂ ∙ tref a b ∈ L := hL.2.1 a b ha hℓ₀ hℓ
  have hb2 : ℂ ∙ tref a (tref a b) ∈ L := hL.2.1 a _ ha hℓ₀ hb1
  have t1 : inner ℂ (tref a b) (tref a b) = (3 : ℂ) := by rw [inner_tref_tref ha, hb]
  have t2 : inner ℂ (tref a (tref a b)) (tref a (tref a b)) = (3 : ℂ) := by
    rw [inner_tref_tref ha, t1]
  have hL2 : l2Lines a b ⊆ L := by
    rintro m (rfl | rfl | rfl | rfl)
    · exact hℓ₀
    · exact hℓ
    · exact hb1
    · exact hb2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := l2_inner_ne ha hb hab
  by_cases h2 : ∃ c : V, inner ℂ c c = (3 : ℂ) ∧ ℂ ∙ c ∈ L ∧ ℂ ∙ c ∉ l2Lines a b ∧
      ¬ (inner ℂ a c = 0 ∧ inner ℂ b c = 0)
  swap
  · push Not at h2
    left
    have ma : a ∈ span ℂ (Set.range ![a, b]) := subset_span ⟨0, rfl⟩
    have mb : b ∈ span ℂ (Set.range ![a, b]) := subset_span ⟨1, rfl⟩
    have m1 : tref a b ∈ span ℂ (Set.range ![a, b]) := add_mem mb (smul_mem _ _ ma)
    have m2 : tref a (tref a b) ∈ span ℂ (Set.range ![a, b]) := add_mem m1 (smul_mem _ _ ma)
    refine ⟨a, b, ha, hb, hab, eq_of_classification ![a, b] hind hL2 ?_ (fun m hm hn => ?_)
      ⟨_, Or.inl rfl, fun h => ?_⟩⟩
    · rintro m (rfl | rfl | rfl | rfl)
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ma
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr mb
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr m1
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr m2
    · obtain ⟨c, hc, rfl⟩ := exists_tall_root_of_mem hL.1 hm
      by_contra hcL
      obtain ⟨e1, e2⟩ := h2 c hc hm hcL
      exact hn (fun i => by
        fin_cases i
        · exact isOrtho_iff_inner.mpr e1
        · exact isOrtho_iff_inner.mpr e2)
    · have := h 0; rw [isOrtho_iff_inner] at this
      simp only [Matrix.cons_val_zero] at this; rw [ha] at this; norm_num at this
  obtain ⟨c, hc, hcL, hcL2, hco⟩ := h2
  -- `c` is orthogonal to a line `⟨p⟩` of `L₂` and not to `⟨q⟩`, `q ∈ {a, b}`.
  have mk3 : ∀ p q : V, inner ℂ p p = (3 : ℂ) → ℂ ∙ p ∈ L → inner ℂ q q = (3 : ℂ) →
      ℂ ∙ q ∈ l2Lines a b → inner ℂ p c = 0 → inner ℂ q c ≠ 0 → inner ℂ p q ≠ 0 →
      ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ l3Lines f ⊆ L := by
    intro p q hp hpL hq hqL2 hpc hqc hpq
    have hpq' : ℂ ∙ p ≠ ℂ ∙ q := by
      intro he
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (he ▸ Submodule.mem_span_singleton_self q : q ∈ ℂ ∙ p)
      apply hqc; rw [← ht, inner_smul_left, hpc, mul_zero]
    have h3pq := (hL.2.2 p q hp hq hpL (hL2 hqL2) hpq').resolve_left hpq
    have hcq0 : inner ℂ c q ≠ 0 := by rw [← inner_conj_symm]; exact (map_ne_zero _).mpr hqc
    have hcq' : ℂ ∙ c ≠ ℂ ∙ q := fun he => hcL2 (he ▸ hqL2)
    have h3cq := (hL.2.2 c q hc hq hcL (hL2 hqL2) hcq').resolve_left hcq0
    obtain ⟨f, hf, h3, -⟩ := exists_l3Lines hL.2.1 hp hq hc hpL (hL2 hqL2) hcL hpc h3pq h3cq
    exact ⟨f, hf, h3⟩
  have hdist : ℂ ∙ c ≠ ℂ ∙ a ∧ ℂ ∙ c ≠ ℂ ∙ b ∧ ℂ ∙ c ≠ ℂ ∙ tref a b ∧
      ℂ ∙ c ≠ ℂ ∙ tref a (tref a b) := by
    refine ⟨fun e => hcL2 (e ▸ Or.inl rfl), fun e => hcL2 (e ▸ Or.inr (Or.inl rfl)),
      fun e => hcL2 (e ▸ Or.inr (Or.inr (Or.inl rfl))),
      fun e => hcL2 (e ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
  have hqa : ℂ ∙ a ∈ l2Lines a b := Or.inl rfl
  have hqb : ℂ ∙ b ∈ l2Lines a b := Or.inr (Or.inl rfl)
  obtain ⟨f, hf, h3⟩ : ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ l3Lines f ⊆ L := by
    rcases orth_L2 hL.2.2 ha hb hc hℓ hcL hℓ₀ hb1 hb2 hab hdist with e | e | e | e
    · -- `c ⟂ a`, hence `(b, c) ≠ 0`.
      have hbc : inner ℂ b c ≠ 0 := fun h => hco ⟨e, h⟩
      exact mk3 a b ha hℓ₀ hb hqb e hbc hab0
    · have hac : inner ℂ a c ≠ 0 := fun h => hco ⟨h, e⟩
      exact mk3 b a hb hℓ ha hqa e hac n1
    · by_cases hac : inner ℂ a c = 0
      · exact mk3 _ b t1 hb1 hb hqb e (fun h => hco ⟨hac, h⟩) n5
      · exact mk3 _ a t1 hb1 ha hqa e hac n2
    · by_cases hac : inner ℂ a c = 0
      · exact mk3 _ b t2 hb2 hb hqb e (fun h => hco ⟨hac, h⟩) n6
      · exact mk3 _ a t2 hb2 ha hqa e hac n3
  right
  rcases eq_l3_or_l4 hL hind hf h3 with e | ⟨g, hg, e⟩
  · exact Or.inl ⟨f, hf, e⟩
  · exact Or.inr ⟨g, hg, e⟩

end Classification

end ComplexReflectionGroup
