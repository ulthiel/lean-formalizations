/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.RealThreeSystems

/-!
# The indecomposable `4`-systems

The classification of the indecomposable `4`-systems [LT, Theorem 7.42]
(`fourSystem_classification`) is a step of the classification of the primitive groups of rank at
least `3` whose reflections have order `2`. The systems `B_n^{(k)}` (`k = 2, 4`) consist of the
lines of `D_n^{(k)}` and the coordinate lines.

The systems are built from a maximal `D_m^{(4)}` or `B_m^{(2)}` and described by orthonormal
families and pattern lines `⟨∑ ζ i f i⟩`, instead of a chain of extensions from a star as in [LT].
The extension steps follow the proofs of
[LT, Lemmas 7.32–7.35 and Theorems 7.36, 7.39 and 7.40].

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section BLines

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The line system `B_n^{(k)}`: the lines of `D_n^{(k)}` and the lines spanned by the `f i`
[LT, §7.5]. -/
def bLines (f : ι → V) (k : ℕ) : Set (Submodule ℂ V) :=
  dLines f k ∪ Set.range fun i => ℂ ∙ f i

omit [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι] in
theorem dLines_subset_bLines (f : ι → V) (k : ℕ) : dLines f k ⊆ bLines f k :=
  Set.subset_union_left

omit [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι] in
theorem span_mem_bLines (f : ι → V) (k : ℕ) (i : ι) : ℂ ∙ f i ∈ bLines f k :=
  Or.inr ⟨i, rfl⟩

omit [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι] in
/-- A monomial linear map preserves `B^{(k)}`. -/
theorem map_mem_bLines {e : ι → V} {m : ℕ} (hm : 0 < m) {g : V →ₗ[ℂ] V} {σ : Equiv.Perm ι}
    {θ : ι → ℂ} (hθ : ∀ k, θ k ^ m = 1) (hg : ∀ k, g (e k) = θ k • e (σ k)) {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ bLines e m) : ℓ.map g ∈ bLines e m := by
  rcases hℓ with hℓ | ⟨k, rfl⟩
  · exact Or.inl (map_mem_dLines hm hθ hg hℓ)
  · right
    refine ⟨σ k, ?_⟩
    have hθ0 : θ k ≠ 0 := fun h => by have := hθ k; rw [h, zero_pow hm.ne'] at this; simp at this
    rw [Submodule.map_span, Set.image_singleton, hg,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hθ0)]

omit [Fintype ι] in
/-- [LT, §7.5] For an orthonormal family and even `k`, `B^{(k)}` is star-closed. -/
theorem isStarClosed_bLines {e : ι → V} (he : Orthonormal ℂ e) {m : ℕ} (hm : 0 < m)
    (heven : Even m) : IsStarClosed (bLines e m) := by
  have hee : ∀ i k, inner ℂ (e i) (e k) = if i = k then (1 : ℂ) else 0 := fun i k =>
    orthonormal_iff_ite.mp he i k
  rintro ℓ hℓ m' hm'
  rcases hℓ with hℓ | ⟨h, rfl⟩
  · -- Reflection in a line of `D^{(m)}`: as in `isStarClosed_dLines`.
    obtain ⟨h, j, hhj, ζ, hζ, rfl⟩ := hℓ
    have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow hm hζ
    have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
    set w := e h - ζ • e j
    have hw : inner ℂ w w = (2 : ℂ) := by
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee,
        hhj, hhj.symm, ↓reduceIte, mul_zero, sub_zero, zero_sub, mul_one]
      rw [mul_neg, sub_neg_eq_add, RCLike.mul_conj, hζn]; norm_num
    let θ : ι → ℂ := fun k => if k = h then ζ else if k = j then ζ⁻¹ else 1
    refine map_mem_bLines hm (σ := Equiv.swap h j) (θ := θ) (fun k => ?_) (fun k => ?_) hm'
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
  · -- Reflection in a coordinate line: `e h ↦ -e h`.
    have hr : ∀ k, lineReflection (ℂ ∙ e h) (e k) = (if k = h then (-1 : ℂ) else 1) • e (Equiv.refl ι k) := by
      intro k
      rw [lineReflection_apply_of_eq_span (he.1 h) rfl, hee]
      by_cases hk : h = k
      · subst hk; simp; module
      · simp [hk, Ne.symm hk]
    refine map_mem_bLines hm (σ := Equiv.refl ι) (θ := fun k => if k = h then -1 else 1)
      (fun k => ?_) (fun k => by rw [linMap_apply, hr]) hm'
    split_ifs
    · exact heven.neg_one_pow
    · exact one_pow m

end BLines

section DFourCoords

/-- The four values `|α - ζ β|²`, `ζ⁴ = 1`, in terms of `a = |α|²`, `b = |β|²` and
`ᾱ β = P + i Q`: if all lie in `{0, 1, 2}` and `a, b > 0`, then `a + b ≥ 3/2`, or `a = b = ½`
and `β = ζ α` for a fourth root of unity `ζ`. -/
theorem pair_dichotomy {a b P Q : ℝ} (ha : 0 < a) (hb : 0 < b) (hPQ : P ^ 2 + Q ^ 2 = a * b)
    (h1 : a + b - 2 * P = 0 ∨ a + b - 2 * P = 1 ∨ a + b - 2 * P = 2)
    (h2 : a + b + 2 * P = 0 ∨ a + b + 2 * P = 1 ∨ a + b + 2 * P = 2)
    (h3 : a + b + 2 * Q = 0 ∨ a + b + 2 * Q = 1 ∨ a + b + 2 * Q = 2)
    (h4 : a + b - 2 * Q = 0 ∨ a + b - 2 * Q = 1 ∨ a + b - 2 * Q = 2) :
    (a = 1 / 2 ∧ b = 1 / 2 ∧ ((P = 1 / 2 ∨ P = -1 / 2) ∧ Q = 0 ∨ P = 0 ∧ (Q = 1 / 2 ∨ Q = -1 / 2)))
      ∨ 3 / 2 ≤ a + b := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
    first
    | (right; linarith)
    | (exfalso; nlinarith [sq_nonneg (a - b), sq_nonneg P, sq_nonneg Q])
    | (left
       have hs : a + b = 1 := by linarith
       have hab : a * b = 1 / 4 := by nlinarith
       have ha' : a = 1 / 2 := by nlinarith [sq_nonneg (a - b)]
       refine ⟨ha', by linarith, ?_⟩
       first
       | (left; exact ⟨by first | (left; linarith) | (right; linarith), by nlinarith⟩)
       | (right; exact ⟨by nlinarith, by first | (left; linarith) | (right; linarith)⟩))

/-- `pair_dichotomy` when `a = ½` and `b ≤ 1`: then `b = ½` and `β = ζ α`. -/
theorem pair_half {b P Q : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hPQ : P ^ 2 + Q ^ 2 = 1 / 2 * b)
    (h1 : 1 / 2 + b - 2 * P = 0 ∨ 1 / 2 + b - 2 * P = 1 ∨ 1 / 2 + b - 2 * P = 2)
    (h2 : 1 / 2 + b + 2 * P = 0 ∨ 1 / 2 + b + 2 * P = 1 ∨ 1 / 2 + b + 2 * P = 2)
    (h3 : 1 / 2 + b + 2 * Q = 0 ∨ 1 / 2 + b + 2 * Q = 1 ∨ 1 / 2 + b + 2 * Q = 2)
    (h4 : 1 / 2 + b - 2 * Q = 0 ∨ 1 / 2 + b - 2 * Q = 1 ∨ 1 / 2 + b - 2 * Q = 2) :
    b = 1 / 2 ∧ ((P = 1 / 2 ∨ P = -1 / 2) ∧ Q = 0 ∨ P = 0 ∧ (Q = 1 / 2 ∨ Q = -1 / 2)) := by
  rcases pair_dichotomy (by norm_num) hb hPQ h1 h2 h3 h4 with ⟨-, hb', h⟩ | hs
  · exact ⟨hb', h⟩
  · exfalso
    have hb' : b = 1 := by linarith
    subst hb'
    have hP : P = 1 / 4 ∨ P = -1 / 4 := by
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        first | (left; linarith) | (right; linarith)
    have hQ : Q = 1 / 4 ∨ Q = -1 / 4 := by
      rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
        first | (left; linarith) | (right; linarith)
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;> norm_num at hPQ

theorem norm_sub_sq_eq (p q : ℂ) :
    ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (starRingEnd ℂ p * q).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

omit [Fintype ι] in
/-- In a `4`-system containing `D_n^{(4)}(f)`, the values `|α_h - ζ α_j|²` (`α = (f ·, x)`) are
`0`, `1` or `2`. -/
theorem dFour_value (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L)
    (hDL : dLines f 4 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L)
    (hxD : ℂ ∙ x ∉ dLines f 4) {h j : ι} (hhj : h ≠ j) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ‖inner ℂ (f h) x - starRingEnd ℂ ζ * inner ℂ (f j) x‖ ^ 2 = 0 ∨
      ‖inner ℂ (f h) x - starRingEnd ℂ ζ * inner ℂ (f j) x‖ ^ 2 = 1 ∨
      ‖inner ℂ (f h) x - starRingEnd ℂ ζ * inner ℂ (f j) x‖ ^ 2 = 2 := by
  have hζn : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hζ]; simp
  have hD : ℂ ∙ (f h - ζ • f j) ∈ dLines f 4 := ⟨h, j, hhj, ζ, hζ, rfl⟩
  have hne : (ℂ ∙ (f h - ζ • f j)) ≠ ℂ ∙ x := fun he => hxD (he ▸ hD)
  have hin : inner ℂ (f h - ζ • f j) x = inner ℂ (f h) x - starRingEnd ℂ ζ * inner ℂ (f j) x := by
    rw [inner_sub_left, inner_smul_left]
  rcases norm_inner_sq_of_isKSystem (by norm_num) hL (inner_self_sub_smul hf hhj hζn) hx2
    (hDL hD) hxL hne with h0 | ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h5⟩
  · exact Or.inl (hin ▸ h0)
  · exact Or.inr (Or.inl (hin ▸ h1))
  · exact Or.inr (Or.inr (hin ▸ h2))
  · omega

omit [Fintype ι] in
/-- The four values for `ζ = 1, -1, i, -i` in terms of `P + i Q = ᾱ β`. -/
theorem dFour_values (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L)
    (hDL : dLines f 4 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L)
    (hxD : ℂ ∙ x ∉ dLines f 4) {h j : ι} (hhj : h ≠ j) :
    let a := ‖inner ℂ (f h) x‖ ^ 2
    let b := ‖inner ℂ (f j) x‖ ^ 2
    let P := (starRingEnd ℂ (inner ℂ (f h) x) * inner ℂ (f j) x).re
    let Q := (starRingEnd ℂ (inner ℂ (f h) x) * inner ℂ (f j) x).im
    P ^ 2 + Q ^ 2 = a * b ∧
    (a + b - 2 * P = 0 ∨ a + b - 2 * P = 1 ∨ a + b - 2 * P = 2) ∧
    (a + b + 2 * P = 0 ∨ a + b + 2 * P = 1 ∨ a + b + 2 * P = 2) ∧
    (a + b + 2 * Q = 0 ∨ a + b + 2 * Q = 1 ∨ a + b + 2 * Q = 2) ∧
    (a + b - 2 * Q = 0 ∨ a + b - 2 * Q = 1 ∨ a + b - 2 * Q = 2) := by
  intro a b P Q
  set α := inner ℂ (f h) x
  set β := inner ℂ (f j) x
  have hPQ : P ^ 2 + Q ^ 2 = a * b := by
    have : ‖starRingEnd ℂ α * β‖ ^ 2 = P ^ 2 + Q ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← this, norm_mul, Complex.norm_conj, mul_pow]
  have key : ∀ c : ℂ, ‖c‖ = 1 → ‖α - c * β‖ ^ 2 = a + b - 2 * (c * (starRingEnd ℂ α * β)).re := by
    intro c hc
    rw [norm_sub_sq_eq, norm_mul, hc, one_mul]
    congr 3; ring
  have v : ∀ ζ : ℂ, ζ ^ 4 = 1 → (a + b - 2 * (starRingEnd ℂ ζ * (starRingEnd ℂ α * β)).re = 0 ∨
      a + b - 2 * (starRingEnd ℂ ζ * (starRingEnd ℂ α * β)).re = 1 ∨
      a + b - 2 * (starRingEnd ℂ ζ * (starRingEnd ℂ α * β)).re = 2) := by
    intro ζ hζ
    rw [← key _ (by rw [Complex.norm_conj]; exact norm_eq_one_of_pow (by norm_num) hζ)]
    exact dFour_value hf hL hDL hx2 hxL hxD hhj hζ
  have e1 := v 1 (one_pow 4)
  have e2 := v (-1) (by norm_num)
  have e3 := v Complex.I (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num)
  have e4 := v (-Complex.I) (by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num)
  have hPz : P = (starRingEnd ℂ α * β).re := rfl
  have hQz : Q = (starRingEnd ℂ α * β).im := rfl
  have r1 : (starRingEnd ℂ 1 * (starRingEnd ℂ α * β)).re = P := by rw [hPz, map_one, one_mul]
  have r2 : (starRingEnd ℂ (-1) * (starRingEnd ℂ α * β)).re = -P := by
    rw [hPz, map_neg, map_one, neg_mul, one_mul, Complex.neg_re]
  have r3 : (starRingEnd ℂ Complex.I * (starRingEnd ℂ α * β)).re = Q := by
    rw [hQz, Complex.conj_I, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have r4 : (starRingEnd ℂ (-Complex.I) * (starRingEnd ℂ α * β)).re = -Q := by
    rw [hQz, map_neg, Complex.conj_I, neg_neg, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  rw [r1] at e1
  rw [r2] at e2
  rw [r3] at e3
  rw [r4] at e4
  refine ⟨hPQ, e1, ?_, ?_, e3⟩
  · convert e2 using 2 <;> ring
  · convert e4 using 2 <;> ring

/-- [LT, proof of Theorem 7.39] In a `4`-system containing `D_n^{(4)}(f)`, `n ≥ 3`, the
coordinates of a further root `x` with no vanishing coordinate satisfy `|α_l|² = ½` and
`α_l = ζ_l α_{h₀}` with `ζ_l⁴ = 1`; in particular `n ≤ 4`. -/
theorem coords_of_dFour (hf : Orthonormal ℂ f) (h3 : ∃ h j l : ι, h ≠ j ∧ h ≠ l ∧ j ≠ l)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) (hDL : dLines f 4 ⊆ L) {x : V}
    (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) (hxD : ℂ ∙ x ∉ dLines f 4)
    (h0 : ∀ s, inner ℂ (f s) x ≠ 0) :
    Fintype.card ι ≤ 4 ∧ ∃ h₀ : ι, ∀ l, ‖inner ℂ (f l) x‖ ^ 2 = 1 / 2 ∧
      ∃ ζ : ℂ, ζ ^ 4 = 1 ∧ inner ℂ (f l) x = ζ * inner ℂ (f h₀) x := by
  set α := fun l => inner ℂ (f l) x with hα
  have hxx : ‖x‖ ^ 2 = 2 := norm_sq_of_inner_self (r := 2) (by rw [hx2]; simp)
  have hB : ∀ s : Finset ι, ∑ l ∈ s, ‖α l‖ ^ 2 ≤ 2 := fun s => by
    rw [← hxx]; exact hf.sum_inner_products_le x
  have hpos : ∀ l, 0 < ‖α l‖ ^ 2 := fun l => by
    have := norm_pos_iff.mpr (h0 l); positivity
  have hpair : ∀ {h j : ι}, h ≠ j → (‖α h‖ ^ 2 = 1 / 2 ∧ ‖α j‖ ^ 2 = 1 / 2 ∧
      (((starRingEnd ℂ (α h) * α j).re = 1 / 2 ∨ (starRingEnd ℂ (α h) * α j).re = -1 / 2) ∧
        (starRingEnd ℂ (α h) * α j).im = 0 ∨ (starRingEnd ℂ (α h) * α j).re = 0 ∧
        ((starRingEnd ℂ (α h) * α j).im = 1 / 2 ∨ (starRingEnd ℂ (α h) * α j).im = -1 / 2)))
      ∨ 3 / 2 ≤ ‖α h‖ ^ 2 + ‖α j‖ ^ 2 := fun {h j} hhj => by
    obtain ⟨hPQ, e1, e2, e3, e4⟩ := dFour_values hf hL hDL hx2 hxL hxD hhj
    exact pair_dichotomy (hpos h) (hpos j) hPQ e1 e2 e3 e4
  -- A pair with `|α_h|² = |α_j|² = ½`.
  obtain ⟨h₀, j₀, hhj₀, hh₀, hj₀⟩ : ∃ h j : ι, h ≠ j ∧ ‖α h‖ ^ 2 = 1 / 2 ∧ ‖α j‖ ^ 2 = 1 / 2 := by
    obtain ⟨h, j, l, hhj, hhl, hjl⟩ := h3
    rcases hpair hhj with ⟨a, b, -⟩ | h1
    · exact ⟨h, j, hhj, a, b⟩
    rcases hpair hhl with ⟨a, b, -⟩ | h2
    · exact ⟨h, l, hhl, a, b⟩
    rcases hpair hjl with ⟨a, b, -⟩ | h3'
    · exact ⟨j, l, hjl, a, b⟩
    exfalso
    have := hB {h, j, l}
    rw [Finset.sum_insert (by simp [hhj, hhl]), Finset.sum_insert (by simp [hjl]),
      Finset.sum_singleton] at this
    linarith
  have hall : ∀ l, ‖α l‖ ^ 2 = 1 / 2 ∧ ∃ ζ : ℂ, ζ ^ 4 = 1 ∧ α l = ζ * α h₀ := by
    intro l
    by_cases hl : l = h₀
    · subst hl; exact ⟨hh₀, 1, one_pow 4, (one_mul _).symm⟩
    have hb1 : ‖α l‖ ^ 2 ≤ 1 := by
      by_cases hlj : l = j₀
      · rw [hlj, hj₀]; norm_num
      have := hB {h₀, j₀, l}
      rw [Finset.sum_insert (by simp [hhj₀, Ne.symm hl]), Finset.sum_insert (by simp [Ne.symm hlj]),
        Finset.sum_singleton] at this
      linarith
    obtain ⟨hPQ, e1, e2, e3, e4⟩ := dFour_values hf hL hDL hx2 hxL hxD (Ne.symm hl)
    simp only [show ‖inner ℂ (f h₀) x‖ ^ 2 = 1 / 2 from hh₀] at hPQ e1 e2 e3 e4
    obtain ⟨hb, hc⟩ := pair_half (hpos l) hb1 hPQ e1 e2 e3 e4
    refine ⟨hb, 2 * (starRingEnd ℂ (α h₀) * α l), ?_, ?_⟩
    · have hcz : ∀ c : ℂ, c.re ^ 2 = 1 / 4 ∧ c.im = 0 ∨ c.re = 0 ∧ c.im ^ 2 = 1 / 4 →
          (2 * c) ^ 4 = 1 := by
        intro c hc
        have hc' : c = 1 / 2 ∨ c = -1 / 2 ∨ c = Complex.I / 2 ∨ c = -Complex.I / 2 := by
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : c.re = 1 / 2 ∨ c.re = -1 / 2 := by
              have : (c.re - 1 / 2) * (c.re + 1 / 2) = 0 := by linear_combination h1
              rcases mul_eq_zero.mp this with h | h
              · left; linarith
              · right; linarith
            rcases this with h | h
            · left; apply Complex.ext <;> simp [h, h2]
            · right; left; apply Complex.ext <;> simp [h, h2]
          · have : c.im = 1 / 2 ∨ c.im = -1 / 2 := by
              have : (c.im - 1 / 2) * (c.im + 1 / 2) = 0 := by linear_combination h2
              rcases mul_eq_zero.mp this with h | h
              · left; linarith
              · right; linarith
            rcases this with h | h
            · right; right; left; apply Complex.ext <;> simp [h, h1]
            · right; right; right; apply Complex.ext <;> simp [h, h1]
        rcases hc' with rfl | rfl | rfl | rfl <;> ring_nf <;> simp
      apply hcz
      rcases hc with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
      · left; exact ⟨by rw [h1]; norm_num, h2⟩
      · left; exact ⟨by rw [h1]; norm_num, h2⟩
      · right; exact ⟨h1, by rw [h2]; norm_num⟩
      · right; exact ⟨h1, by rw [h2]; norm_num⟩
    · have hn : starRingEnd ℂ (α h₀) * α h₀ = 1 / 2 := by
        rw [Complex.conj_mul']
        have : ((‖α h₀‖ : ℝ) : ℂ) ^ 2 = ((‖α h₀‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, hh₀]; push_cast; ring
      linear_combination (-2 * α l) * hn
  refine ⟨?_, h₀, hall⟩
  have := hB Finset.univ
  rw [Finset.sum_congr rfl fun l _ => (hall l).1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at this
  have : (Fintype.card ι : ℝ) ≤ 4 := by linarith
  exact_mod_cast this

end DFourCoords

section DFourExtension

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

omit [Fintype ι] in
/-- The star-closure of `D_n^{(k)}` and a coordinate line is `B_n^{(k)}` (`k` even). -/
theorem eq_bLines_of_starClosure (hf : Orthonormal ℂ f) {k : ℕ} (hk : 0 < k) (heven : Even k)
    {L : Set (Submodule ℂ V)} (hLs : IsStarClosed L) {j : ι}
    (hL : L = starClosure L (dLines f k ∪ {ℂ ∙ f j})) : L = bLines f k := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  refine eq_of_eq_starClosure hL hLs (isStarClosed_bLines hf hk heven) ?_ ?_
  · rintro _ (h | rfl)
    · exact Or.inl h
    · exact span_mem_bLines f k j
  set N := starClosure (bLines f k) (dLines f k ∪ {ℂ ∙ f j})
  rintro _ (h | ⟨l, rfl⟩)
  · exact subset_starClosure (Or.inl h)
  by_cases hl : l = j
  · subst hl; exact subset_starClosure (Or.inr rfl)
  -- Reflect `√2 f j` in `f j - f l`.
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hr : inner ℂ (f j - (1 : ℂ) • f l) (f j - (1 : ℂ) • f l) = (2 : ℂ) :=
    inner_self_sub_smul hf (Ne.symm hl) (by simp)
  have hrN : ℂ ∙ (f j - (1 : ℂ) • f l) ∈ N :=
    subset_starClosure (Or.inl ⟨j, l, Ne.symm hl, 1, one_pow k, rfl⟩)
  have hvN : ℂ ∙ (((√2 : ℝ) : ℂ) • f j) ∈ N :=
    span_smul_mem hs0 (subset_starClosure (Or.inr rfl))
  have := span_reflect_mem isStarClosed_starClosure hr hrN hvN
  have hin : inner ℂ (f j - (1 : ℂ) • f l) (((√2 : ℝ) : ℂ) • f j) = ((√2 : ℝ) : ℂ) := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, hee, hee, ite_eq_left rfl, ite_eq_right hl]
    simp
  rw [hin, show ((√2 : ℝ) : ℂ) • f j - ((√2 : ℝ) : ℂ) • (f j - (1 : ℂ) • f l) =
    ((√2 : ℝ) : ℂ) • f l by module] at this
  rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0)] at this

/-- [LT, Theorem 7.39] The indecomposable simple extensions of `D_n^{(4)}`, `n ≥ 3`, in
`4`-systems: `B_n^{(4)}`, `D_{n+1}^{(4)}`, for `n = 3` a system containing `D_4^{(4)}`, and for
`n = 4` the star-closure of `D_4^{(4)}` and a line `⟨∑ ζ i f i⟩` with `ζ i⁴ = 1`. -/
theorem dFour_extension {n : ℕ} (hn : 3 ≤ n) {f : Fin n → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) (hind : ¬ IsDecomposable L)
    (hDL : dLines f 4 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L)
    (hxD : ℂ ∙ x ∉ dLines f 4) (hLeq : L = starClosure L (dLines f 4 ∪ {ℂ ∙ x})) :
    L = bLines f 4 ∨
    (∃ g : V, ‖g‖ = 1 ∧ (∀ i, inner ℂ (f i) g = 0) ∧ L = dLines (extendFamily f g) 4) ∨
    (n = 3 ∧ HasDLines 4 L 4) ∨
    (n = 4 ∧ ∃ ζ : Fin n → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℂ ∙ x = ℂ ∙ ∑ i, ζ i • f i) := by
  have hn2 : ∃ h j : Fin n, h ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have h3 : ∃ h j l : Fin n, h ≠ j ∧ h ≠ l ∧ j ≠ l :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]⟩
  by_cases h0 : ∃ s, inner ℂ (f s) x = 0
  · obtain ⟨s, hs⟩ := h0
    rcases dLines_extension_of_inner_eq_zero hf hn2 (k := 4) (m := 4) (by norm_num) le_rfl
      (by norm_num) hL hDL hx2 hxL hxD (hLeq ▸ hind) hs with ⟨j, hxj, -⟩ | ⟨j, g, hg, hfg, hxg⟩ |
      ⟨h2, -⟩
    · left
      rw [hxj] at hLeq
      exact eq_bLines_of_starClosure hf (by norm_num) ⟨2, rfl⟩ hL.2.1 hLeq
    · right; left
      rw [hxg] at hLeq
      exact ⟨g, hg, hfg, eq_dLines_extendFamily hf hn2 (by norm_num) hg hfg hL.2.1 hLeq⟩
    · omega
  push Not at h0
  obtain ⟨hn4, h₀, hall⟩ := coords_of_dFour hf h3 hL hDL hx2 hxL hxD h0
  simp only [Fintype.card_fin] at hn4
  choose hnorm ζ hζ hαζ using hall
  set α := inner ℂ (f h₀) x with hα
  have hζn : ∀ i, starRingEnd ℂ (ζ i) * ζ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hζ i)]; simp
  set f' : Fin n → V := fun i => ζ i • f i with hf'def
  have hf' : Orthonormal ℂ f' := orthonormal_smul_family hf hζn
  have hD' : dLines f' 4 = dLines f 4 := dLines_smul_eq (by norm_num) hζ
  have hf'x : ∀ i, inner ℂ (f' i) x = α := fun i => by
    rw [hf'def, inner_smul_left, hαζ i, ← mul_assoc, hζn, one_mul]
  have hαn : starRingEnd ℂ α * α = 1 / 2 := by
    rw [Complex.conj_mul']
    have : ((‖α‖ : ℝ) : ℂ) ^ 2 = ((‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, hnorm h₀]; push_cast; ring
  have hee : ∀ i j, inner ℂ (f' i) (f' j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf' i j
  set z := x - α • ∑ i, f' i with hz
  have hf'z : ∀ i, inner ℂ (f' i) z = 0 := fun i => by
    rw [hz, inner_sub_right, inner_smul_right, inner_sum, hf'x]
    simp [hee]
  have hzf' : ∀ i, inner ℂ z (f' i) = 0 := fun i => by rw [← inner_conj_symm, hf'z, map_zero]
  have hss : inner ℂ (∑ i, f' i) (∑ i, f' i) = n := by
    rw [sum_inner]; simp [inner_sum, hee]
  have hzz : inner ℂ z z = 2 - n / 2 := by
    have hxz : x = α • ∑ i, f' i + z := by rw [hz]; abel
    have := hx2
    rw [hxz, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hss, sum_inner, inner_sum] at this
    simp only [hzf', hf'z, Finset.sum_const_zero, mul_zero, add_zero, zero_add] at this
    rw [← mul_assoc, hαn] at this
    linear_combination this
  obtain rfl | rfl : n = 3 ∨ n = 4 := by omega
  · -- `n = 3`: a reflection gives a root `f' 2 - g`, hence `D_4^{(4)}`.
    right; right; left
    refine ⟨rfl, ?_⟩
    set g : V := (-(2 * starRingEnd ℂ α)) • z with hg
    have hgg : inner ℂ g g = (1 : ℂ) := by
      rw [hg, inner_smul_left, inner_smul_right, hzz, map_neg, map_mul, Complex.conj_conj,
        map_ofNat]
      linear_combination 2 * hαn
    have hg1 := norm_eq_one_of_inner_self hgg
    have hf'g : ∀ i, inner ℂ (f' i) g = 0 := fun i => by rw [hg, inner_smul_right, hf'z, mul_zero]
    -- The reflection of `f' 0 + f' 1` in `x`.
    have h01 : (0 : Fin 3) ≠ 1 := by simp
    have haL : ℂ ∙ (f' 0 - (-1 : ℂ) • f' 1) ∈ L := by
      rw [← hD'] at hDL; exact hDL ⟨0, 1, h01, -1, by norm_num, rfl⟩
    have hxa : inner ℂ x (f' 0 - (-1 : ℂ) • f' 1) = 2 * starRingEnd ℂ α := by
      have hxf' : ∀ i, inner ℂ x (f' i) = starRingEnd ℂ α := fun i => by
        rw [← inner_conj_symm, hf'x]
      rw [inner_sub_right, hxf' 0, inner_smul_right, hxf' 1]; ring
    have hrefl := span_reflect_mem hL.2.1 hx2 hxL haL
    rw [hxa] at hrefl
    have heq : f' 0 - (-1 : ℂ) • f' 1 - (2 * starRingEnd ℂ α) • x = (-1 : ℂ) • (f' 2 - g) := by
      have hxz : x = α • ∑ i, f' i + z := by rw [hz]; abel
      rw [hxz, hg, Fin.sum_univ_three, smul_add, smul_smul, smul_smul]
      rw [show 2 * starRingEnd ℂ α * α = 1 by linear_combination 2 * hαn]
      module
    rw [heq, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))] at hrefl
    have hSL : dLines f' 4 ∪ {ℂ ∙ (f' 2 - g)} ⊆ L :=
      Set.union_subset (hD' ▸ hDL) (Set.singleton_subset_iff.mpr hrefl)
    have hN := eq_dLines_extendFamily hf' ⟨0, 1, h01⟩ (by norm_num) hg1 hf'g isStarClosed_starClosure
      (starClosure_starClosure hL.2.1 hSL)
    have hNL : starClosure L (dLines f' 4 ∪ {ℂ ∙ (f' 2 - g)}) ⊆ L :=
      starClosure_subset_of le_rfl hL.2.1 hSL
    rw [hN] at hNL
    simpa using hasDLines_of (orthonormal_extendFamily hf' hg1 hf'g) hNL
  · -- `n = 4`: `x` is a multiple of `∑ f' i`.
    right; right; right
    refine ⟨rfl, ζ, hζ, ?_⟩
    have hz0 : z = 0 := inner_self_eq_zero.mp (by rw [hzz]; norm_num)
    have hα0 : α ≠ 0 := fun h => by rw [h] at hαn; simp at hαn
    have hxz : x = α • ∑ i, f' i := by rw [← sub_eq_zero, ← hz, hz0]
    rw [hxz, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hα0)]

end DFourExtension

section Patterns

theorem fourth_root_cases {z : ℂ} (hz : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination hz - (z ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.mp this with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; linear_combination h
      · right; left; linear_combination h
    · right; right; left; linear_combination h
  · right; right; right; linear_combination h

/-- [LT, proof of Theorem 7.39] For fourth roots of unity `ρ₀, …, ρ₃`, if `|∑ ρ l|² / 4` is
`0, 1, 2` or `4`, then `(∏ ρ l)² = 1`. -/
theorem prod_sq_eq_one_of_sum {ρ : Fin 4 → ℂ} (hρ : ∀ l, ρ l ^ 4 = 1)
    (h : ((∑ l, ρ l).re ^ 2 + (∑ l, ρ l).im ^ 2) / 4 = 0 ∨
      ((∑ l, ρ l).re ^ 2 + (∑ l, ρ l).im ^ 2) / 4 = 1 ∨
      ((∑ l, ρ l).re ^ 2 + (∑ l, ρ l).im ^ 2) / 4 = 2 ∨
      ((∑ l, ρ l).re ^ 2 + (∑ l, ρ l).im ^ 2) / 4 = 4) :
    (∏ l, ρ l) ^ 2 = 1 := by
  have hI8 : Complex.I ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, Complex.I_pow_four, one_pow]
  rw [Fin.sum_univ_four] at h
  rw [Fin.prod_univ_four]
  rcases fourth_root_cases (hρ 0) with h0 | h0 | h0 | h0 <;>
  rcases fourth_root_cases (hρ 1) with h1 | h1 | h1 | h1 <;>
  rcases fourth_root_cases (hρ 2) with h2 | h2 | h2 | h2 <;>
  rcases fourth_root_cases (hρ 3) with h3 | h3 | h3 | h3 <;>
  rw [h0, h1, h2, h3] at h ⊢
  all_goals (try (norm_num at h; done))
  all_goals ring_nf
  all_goals first | exact Complex.I_pow_four | exact hI8

end Patterns

section DFourMax

/-- A star-closed subsystem of a `4`-system containing `D_m^{(4)}`, `m ≥ 2`, is a `4`-system. -/
theorem isKSystem_four_of_dLines_subset {m : ℕ} (hm : 2 ≤ m) {g : Fin m → V}
    (hg : Orthonormal ℂ g) {L N : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) (hNL : N ⊆ L)
    (hNs : IsStarClosed N) (hDN : dLines g 4 ⊆ N) : IsKSystem 4 N := by
  have i0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h1n : starRingEnd ℂ (1 : ℂ) * 1 = 1 := by simp
  have hIn : starRingEnd ℂ Complex.I * Complex.I = 1 := by simp
  refine IsKSystem.of_subset hL hNL hNs (hDN ⟨_, _, i0, 1, one_pow 4, rfl⟩)
    (hDN ⟨_, _, i0, Complex.I, hI4, rfl⟩) ?_
  refine (orderOf_lineReflection_mul_of_inner_self_eq_two (inner_self_sub_smul hg i0 h1n)
    (inner_self_sub_smul hg i0 hIn)).2.1 ?_
  rw [inner_sub_smul_sub_smul hg]
  simp [i0, Ne.symm i0]
  rw [show (1 : ℂ) + Complex.I = ⟨1, 1⟩ by apply Complex.ext <;> simp, Complex.sq_norm,
    Complex.normSq_mk]
  norm_num

omit [FiniteDimensional ℂ V] in
/-- If a root `x` has a nonzero coordinate, `⟨x⟩` is not orthogonal to all of `D_m^{(4)}`. -/
theorem exists_dLines_four_not_isOrtho {m : ℕ} (hm : 2 ≤ m) {g : Fin m → V} {x : V}
    {i : Fin m} (hi : inner ℂ (g i) x ≠ 0) : ∃ a ∈ dLines g 4, ¬ a ⟂ ℂ ∙ x := by
  obtain ⟨a, ⟨h, j, hhj, ζ, hζ, rfl⟩, hax⟩ := exists_dLines_two_not_isOrtho hm hi
  exact ⟨_, ⟨h, j, hhj, ζ, by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hζ, one_pow], rfl⟩, hax⟩

/-- [LT, proof of Theorem 7.42] If `m ≥ 3` is maximal with `D_m^{(4)} ⊆ L`, every line of the
indecomposable `4`-system `L` lies in `B_m^{(4)}` or, for `m = 4`, is a line `⟨∑ ζ i f i⟩` with
`ζ i⁴ = 1`. -/
theorem lines_of_max_dFour {m : ℕ} (hm : 3 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) (hind : ¬ IsDecomposable L)
    (hDL : dLines f 4 ⊆ L) (hmax : ∀ k, m < k → ¬ HasDLines 4 L k) :
    ∀ ℓ ∈ L, ℓ ∈ bLines f 4 ∨
      (m = 4 ∧ ∃ ζ : Fin m → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℓ = ℂ ∙ ∑ i, ζ i • f i) := by
  have hcard : 3 ≤ Fintype.card (Fin m) := by simpa using hm
  -- Lines with a nonzero coordinate.
  have hstep : ∀ ℓ ∈ L, (¬ ∀ i, ℓ ⟂ ℂ ∙ f i) → ℓ ∈ bLines f 4 ∨
      (m = 4 ∧ ∃ ζ : Fin m → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℓ = ℂ ∙ ∑ i, ζ i • f i) := by
    intro ℓ hℓL hℓ
    obtain ⟨x, hx2, rfl⟩ := exists_root_of_mem hL.1 hℓL
    push Not at hℓ
    obtain ⟨i, hi⟩ := hℓ
    have hxi : inner ℂ (f i) x ≠ 0 := by
      intro h0
      apply hi
      rw [Submodule.isOrtho_span]
      intro u hu v hv
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, ← inner_conj_symm, h0,
        map_zero]
    by_cases hxD : ℂ ∙ x ∈ dLines f 4
    · exact Or.inl (Or.inl hxD)
    have hSL : dLines f 4 ∪ {ℂ ∙ x} ⊆ L :=
      Set.union_subset hDL (Set.singleton_subset_iff.mpr hℓL)
    set N := starClosure L (dLines f 4 ∪ {ℂ ∙ x})
    have hNL : N ⊆ L := starClosure_subset_of le_rfl hL.2.1 hSL
    have hDN : dLines f 4 ⊆ N := fun ℓ h => subset_starClosure (Or.inl h)
    have hXind : ¬ IsDecomposable (dLines f 4 ∪ {ℂ ∙ x}) := by
      rw [Set.union_singleton]
      obtain ⟨a, ha, hax⟩ := exists_dLines_four_not_isOrtho (by omega) hxi
      exact not_isDecomposable_insert (not_isDecomposable_dLines hf hcard (by norm_num)) hxD ha
        hax
    have hNind := not_isDecomposable_starClosure hL.2.1 hSL hXind
    have hN4 := isKSystem_four_of_dLines_subset (by omega) hf hL hNL isStarClosed_starClosure hDN
    rcases dFour_extension hm hf hN4 hNind hDN hx2 (subset_starClosure (Or.inr rfl)) hxD
      (starClosure_starClosure hL.2.1 hSL) with hB | ⟨g, hg, hfg, hNeq⟩ | ⟨hm3, hD4⟩ | h4
    · left; rw [← hB]; exact subset_starClosure (Or.inr rfl)
    · exact absurd (by simpa using hasDLines_of (orthonormal_extendFamily hf hg hfg) (hNeq ▸ hNL))
        (hmax (m + 1) (by omega))
    · exact absurd (hD4.mono hNL) (hmax 4 (by omega))
    · exact Or.inr h4
  -- Lines orthogonal to all `f i` do not occur.
  intro ℓ hℓL
  by_cases hℓ : ∀ i, ℓ ⟂ ℂ ∙ f i
  · exfalso
    have hspan : ∀ ℓ' ∈ L, (¬ ∀ i, ℓ' ⟂ ℂ ∙ f i) → ℓ' ≤ span ℂ (Set.range f) := by
      intro ℓ' hℓ' hn
      rcases hstep ℓ' hℓ' hn with (⟨h, j, -, ζ, -, rfl⟩ | ⟨j, rfl⟩) | ⟨-, ζ, -, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact sub_mem (subset_span ⟨h, rfl⟩) (smul_mem _ _ (subset_span ⟨j, rfl⟩))
      · rw [Submodule.span_singleton_le_iff_mem]; exact subset_span ⟨j, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
    have hi01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hD0 : ℂ ∙ (f ⟨0, by omega⟩ - (1 : ℂ) • f ⟨1, by omega⟩) ∈ dLines f 4 :=
      ⟨_, _, hi01, 1, one_pow 4, rfl⟩
    refine hind ⟨{ℓ' ∈ L | ¬ ∀ i, ℓ' ⟂ ℂ ∙ f i}, {ℓ' ∈ L | ∀ i, ℓ' ⟂ ℂ ∙ f i}, ?_, ?_,
      ⟨_, hDL hD0, ?_⟩, ⟨ℓ, hℓL, hℓ⟩, ?_⟩
    · ext ℓ'; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
    · rw [Set.disjoint_left]; rintro ℓ' ⟨-, h1⟩ ⟨-, h2⟩; exact h1 h2
    · intro h0
      have := h0 ⟨0, by omega⟩
      rw [Submodule.isOrtho_span] at this
      have := this rfl rfl
      simp [inner_sub_left, orthonormal_iff_ite.mp hf] at this
      exact hf.ne_zero _ this
    · rintro a ⟨haL, ha⟩ b ⟨-, hb⟩
      have hle := hspan a haL ha
      refine Submodule.IsOrtho.mono_left hle ?_
      rw [Submodule.span_range_eq_iSup] at *
      exact (Submodule.isOrtho_iSup_left).mpr fun i => (hb i).symm
  · exact hstep ℓ hℓL hℓ

end DFourMax

section PatternGeneration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

/-- The vector `∑ ζ i f i`. -/
noncomputable def patternVec (f : ι → V) (ζ : ι → ℂ) : V := ∑ i, ζ i • f i

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
theorem patternVec_sub_two {a b : ι} (hab : a ≠ b) (ζ τ : ι → ℂ)
    (h : ∀ l, l ≠ a → l ≠ b → τ l = ζ l) :
    patternVec f τ = patternVec f ζ + (τ a - ζ a) • f a + (τ b - ζ b) • f b := by
  calc patternVec f τ = patternVec f ζ + ∑ l, (τ l - ζ l) • f l := by
        simp only [patternVec, sub_smul, Finset.sum_sub_distrib]; abel
    _ = patternVec f ζ + (τ a - ζ a) • f a + (τ b - ζ b) • f b := by
        rw [Fintype.sum_eq_add a b hab fun l ⟨hla, hlb⟩ => by rw [h l hla hlb, sub_self,
          zero_smul]]
        abel

omit [FiniteDimensional ℂ V] in
theorem inner_f_patternVec (hf : Orthonormal ℂ f) (j : ι) (ζ : ι → ℂ) :
    inner ℂ (f j) (patternVec f ζ) = ζ j := by
  simp [patternVec, inner_sum, inner_smul_right, orthonormal_iff_ite.mp hf]

/-- The reflection in `f a - η f b` maps the line of `∑ ζ i f i` to the line of the pattern with
`ζ a, ζ b` replaced by `η̄ ζ b, η ζ a`. -/
theorem patternVec_reflect_mem (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) {a b : ι} (hab : a ≠ b) {η : ℂ} (hη : starRingEnd ℂ η * η = 1)
    (hwN : ℂ ∙ (f a - η • f b) ∈ N) {ζ τ : ι → ℂ} (hζN : ℂ ∙ patternVec f ζ ∈ N)
    (hτa : τ a = starRingEnd ℂ η * ζ b) (hτb : τ b = η * ζ a)
    (hτ : ∀ l, l ≠ a → l ≠ b → τ l = ζ l) : ℂ ∙ patternVec f τ ∈ N := by
  have hr := span_reflect_mem hN (inner_self_sub_smul hf hab hη) hwN hζN
  have hin : inner ℂ (f a - η • f b) (patternVec f ζ) = ζ a - starRingEnd ℂ η * ζ b := by
    rw [inner_sub_left, inner_smul_left, inner_f_patternVec hf, inner_f_patternVec hf]
  rw [hin] at hr
  have heq : patternVec f ζ - (ζ a - starRingEnd ℂ η * ζ b) • (f a - η • f b) =
      patternVec f τ := by
    rw [patternVec_sub_two hab ζ τ hτ, hτa, hτb]
    linear_combination (norm := module) (-(ζ b)) • hη • f b
  rwa [heq] at hr

/-- Two reflections multiply `ζ a, ζ b` by `η, η̄`. -/
theorem patternVec_diag_mem (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) {a b : ι} (hab : a ≠ b) {η : ℂ} (hη : starRingEnd ℂ η * η = 1)
    (hwN : ℂ ∙ (f a - η • f b) ∈ N) (hw1N : ℂ ∙ (f a - (1 : ℂ) • f b) ∈ N) {ζ τ : ι → ℂ}
    (hζN : ℂ ∙ patternVec f ζ ∈ N) (hτa : τ a = η * ζ a) (hτb : τ b = starRingEnd ℂ η * ζ b)
    (hτ : ∀ l, l ≠ a → l ≠ b → τ l = ζ l) : ℂ ∙ patternVec f τ ∈ N := by
  set μ : ι → ℂ := fun l => if l = a then starRingEnd ℂ η * ζ b else
    if l = b then η * ζ a else ζ l
  have h1 : ℂ ∙ patternVec f μ ∈ N :=
    patternVec_reflect_mem hf hN hab hη hwN hζN (by simp [μ]) (by simp [μ, Ne.symm hab])
      (fun l hla hlb => by simp [μ, hla, hlb])
  exact patternVec_reflect_mem hf hN hab (by simp) hw1N h1
    (by rw [hτa]; simp [μ, Ne.symm hab]) (by rw [hτb]; simp [μ])
    (fun l hla hlb => by rw [hτ l hla hlb]; simp [μ, hla, hlb])

/-- All patterns `θ ζ` with `∏ θ i = 1` are generated by `D_4^{(4)}` and `ζ`. -/
theorem patternVec_mul_mem {f : Fin 4 → V} (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (hDN : dLines f 4 ⊆ N) {ζ : Fin 4 → ℂ} (hζN : ℂ ∙ patternVec f ζ ∈ N)
    {θ : Fin 4 → ℂ} (hθ : ∀ i, θ i ^ 4 = 1) (hθp : ∏ i, θ i = 1) :
    ℂ ∙ patternVec f (fun i => θ i * ζ i) ∈ N := by
  have hn : ∀ i, starRingEnd ℂ (θ i) * θ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hθ i)]; simp
  have hD : ∀ {a b : Fin 4}, a ≠ b → ∀ {η : ℂ}, η ^ 4 = 1 → ℂ ∙ (f a - η • f b) ∈ N :=
    fun hab _ hη => hDN ⟨_, _, hab, _, hη, rfl⟩
  set c := fun i => starRingEnd ℂ (θ i)
  have h1 : ℂ ∙ patternVec f ![θ 0 * ζ 0, ζ 1, ζ 2, c 0 * ζ 3] ∈ N :=
    patternVec_diag_mem hf hN (a := 0) (b := 3) (by simp) (hn 0) (hD (by simp) (hθ 0))
      (hD (by simp) (one_pow 4)) hζN rfl rfl (fun l h0 h3 => by fin_cases l <;> simp_all)
  have h2 : ℂ ∙ patternVec f ![θ 0 * ζ 0, θ 1 * ζ 1, ζ 2, c 1 * (c 0 * ζ 3)] ∈ N :=
    patternVec_diag_mem hf hN (a := 1) (b := 3) (by simp) (hn 1) (hD (by simp) (hθ 1))
      (hD (by simp) (one_pow 4)) h1 rfl rfl (fun l h0 h3 => by fin_cases l <;> simp_all)
  have h3 : ℂ ∙ patternVec f ![θ 0 * ζ 0, θ 1 * ζ 1, θ 2 * ζ 2, c 2 * (c 1 * (c 0 * ζ 3))] ∈ N :=
    patternVec_diag_mem hf hN (a := 2) (b := 3) (by simp) (hn 2) (hD (by simp) (hθ 2))
      (hD (by simp) (one_pow 4)) h2 rfl rfl (fun l h0 h3 => by fin_cases l <;> simp_all)
  have h3' : θ 3 = c 0 * c 1 * c 2 := by
    rw [Fin.prod_univ_four] at hθp
    linear_combination (c 0 * c 1 * c 2) * hθp -
      θ 3 * (c 1 * θ 1 * c 2 * θ 2) * hn 0 - θ 3 * (c 2 * θ 2) * hn 1 - θ 3 * hn 2
  have hfun : (![θ 0 * ζ 0, θ 1 * ζ 1, θ 2 * ζ 2, c 2 * (c 1 * (c 0 * ζ 3))] : Fin 4 → ℂ) =
      fun i => θ i * ζ i := by
    funext l; fin_cases l <;> simp [h3']; ring
  rwa [hfun] at h3

end PatternGeneration

section CaseA

variable {f : Fin 4 → V}

omit [FiniteDimensional ℂ V] in
theorem inner_patternVec (hf : Orthonormal ℂ f) (ζ ζ' : Fin 4 → ℂ) :
    inner ℂ (patternVec f ζ) (patternVec f ζ') = ∑ l, starRingEnd ℂ (ζ l) * ζ' l := by
  simp only [patternVec]
  rw [hf.inner_sum]

/-- In a `4`-system, two roots have inner product of squared absolute value `0, 1, 2` or `4`. -/
theorem norm_inner_sq_of_four {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) {u v : V}
    (hu : inner ℂ u u = (2 : ℂ)) (hv : inner ℂ v v = (2 : ℂ)) (huL : ℂ ∙ u ∈ L)
    (hvL : ℂ ∙ v ∈ L) : ‖inner ℂ u v‖ ^ 2 = 0 ∨ ‖inner ℂ u v‖ ^ 2 = 1 ∨
      ‖inner ℂ u v‖ ^ 2 = 2 ∨ ‖inner ℂ u v‖ ^ 2 = 4 := by
  by_cases hne : (ℂ ∙ u) = ℂ ∙ v
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hne ▸ Submodule.mem_span_singleton_self v)
    rw [inner_smul_left, inner_smul_right, hu] at hv
    rw [inner_smul_right, hu]
    right; right; right
    have ht : ‖t‖ ^ 2 = 1 := by
      have h1 : starRingEnd ℂ t * t = 1 := by linear_combination hv / 2
      have := congrArg norm h1
      rwa [norm_mul, Complex.norm_conj, norm_one, ← sq] at this
    rw [norm_mul, mul_pow, ht]; norm_num
  · rcases norm_inner_sq_of_isKSystem (by norm_num) hL hu hv huL hvL hne with h | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · omega

/-- The normalised root `(1/√2) ∑ ζ i f i` of a pattern line. -/
noncomputable def patternRoot (f : Fin 4 → V) (ζ : Fin 4 → ℂ) : V :=
  (((√2 : ℝ) : ℂ)⁻¹) • patternVec f ζ

theorem sqrt_two_inv_sq : starRingEnd ℂ (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

omit [FiniteDimensional ℂ V] in
theorem inner_patternRoot (hf : Orthonormal ℂ f) (ζ ζ' : Fin 4 → ℂ) :
    inner ℂ (patternRoot f ζ) (patternRoot f ζ') = (1 / 2) * ∑ l, starRingEnd ℂ (ζ l) * ζ' l := by
  rw [patternRoot, patternRoot, inner_smul_left, inner_smul_right, inner_patternVec hf,
    ← mul_assoc, sqrt_two_inv_sq]

omit [FiniteDimensional ℂ V] in
theorem inner_self_patternRoot (hf : Orthonormal ℂ f) {ζ : Fin 4 → ℂ} (hζ : ∀ i, ζ i ^ 4 = 1) :
    inner ℂ (patternRoot f ζ) (patternRoot f ζ) = 2 := by
  rw [inner_patternRoot hf]
  have : ∀ l, starRingEnd ℂ (ζ l) * ζ l = 1 := fun l => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hζ l)]; simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num

omit [FiniteDimensional ℂ V] in
theorem span_patternRoot (ζ : Fin 4 → ℂ) : ℂ ∙ patternRoot f ζ = ℂ ∙ patternVec f ζ :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simp)) _

/-- [LT, proof of Theorem 7.39] Two pattern lines of a `4`-system have the same `(∏ ζ i)²`. -/
theorem prod_sq_eq_of_patterns (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) {ζ ζ' : Fin 4 → ℂ} (hζ : ∀ i, ζ i ^ 4 = 1) (hζ' : ∀ i, ζ' i ^ 4 = 1)
    (hζL : ℂ ∙ patternVec f ζ ∈ L) (hζ'L : ℂ ∙ patternVec f ζ' ∈ L) :
    (∏ i, ζ i) ^ 2 = (∏ i, ζ' i) ^ 2 := by
  have h := norm_inner_sq_of_four hL (inner_self_patternRoot hf hζ) (inner_self_patternRoot hf hζ')
    (by rw [span_patternRoot]; exact hζL) (by rw [span_patternRoot]; exact hζ'L)
  rw [inner_patternRoot hf] at h
  set ρ := fun l => starRingEnd ℂ (ζ l) * ζ' l with hρ
  have hρ4 : ∀ l, ρ l ^ 4 = 1 := fun l => by rw [hρ]; simp [mul_pow, ← map_pow, hζ, hζ']
  have key : ‖(1 / 2 : ℂ) * ∑ l, ρ l‖ ^ 2 = ((∑ l, ρ l).re ^ 2 + (∑ l, ρ l).im ^ 2) / 4 := by
    rw [norm_mul, mul_pow, sq_norm_eq (∑ l, ρ l)]; norm_num; ring
  rw [key] at h
  have hsq := prod_sq_eq_one_of_sum hρ4 h
  have hn : (starRingEnd ℂ (∏ i, ζ i)) * ∏ i, ζ i = 1 := by
    rw [Complex.conj_mul', norm_eq_one_of_pow (m := 4) (by norm_num) (by
      rw [← Finset.prod_pow]; simp [hζ])]; simp
  rw [hρ, Finset.prod_mul_distrib, ← map_prod] at hsq
  linear_combination (-(∏ i, ζ i) ^ 2) * hsq +
    (∏ i, ζ' i) ^ 2 * (starRingEnd ℂ (∏ i, ζ i) * ∏ i, ζ i + 1) * hn

/-- With `D_4^{(4)}`, two pattern lines with products `c` and `-c` produce a coordinate line. -/
theorem coord_mem_of_patterns (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (hDN : dLines f 4 ⊆ N) {ζ ζ' : Fin 4 → ℂ} (hζ : ∀ i, ζ i ^ 4 = 1)
    (hζ' : ∀ i, ζ' i ^ 4 = 1) (hζN : ℂ ∙ patternVec f ζ ∈ N) (hζ'N : ℂ ∙ patternVec f ζ' ∈ N)
    (hp : ∏ i, ζ' i = -∏ i, ζ i) : ℂ ∙ f 3 ∈ N := by
  have hn : ∀ {z : ℂ}, z ^ 4 = 1 → starRingEnd ℂ z * z = 1 := fun hz => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hz]; simp
  set ζ'' : Fin 4 → ℂ := ![ζ 0, ζ 1, ζ 2, -ζ 3] with hζ''
  have hζ''4 : ∀ i, ζ'' i ^ 4 = 1 := fun i => by
    fin_cases i <;> simp [hζ'', hζ, neg_pow, show ((-1 : ℂ)) ^ 4 = 1 by norm_num]
  have hp'' : ∏ i, ζ'' i = ∏ i, ζ' i := by
    rw [hp, Fin.prod_univ_four, Fin.prod_univ_four]; simp [hζ'']
  -- `ζ''` is obtained from `ζ'` by a pattern with product `1`.
  have h'' : ℂ ∙ patternVec f ζ'' ∈ N := by
    have := patternVec_mul_mem hf hN hDN hζ'N (θ := fun i => ζ'' i * starRingEnd ℂ (ζ' i))
      (fun i => by rw [mul_pow, ← map_pow, hζ''4, hζ', map_one, one_mul])
      (by rw [Finset.prod_mul_distrib, ← map_prod, hp'', mul_comm, hn (by
        rw [← Finset.prod_pow]; simp [hζ'])])
    have hfun : (fun i => ζ'' i * starRingEnd ℂ (ζ' i) * ζ' i) = ζ'' := funext fun i => by
      rw [mul_assoc, hn (hζ' i), mul_one]
    rwa [hfun] at this
  have hr := span_reflect_mem hN (inner_self_patternRoot hf hζ)
    (by rw [span_patternRoot]; exact hζN) (by rw [span_patternRoot]; exact h'')
  have hin : inner ℂ (patternRoot f ζ) (patternRoot f ζ'') = 1 := by
    rw [inner_patternRoot hf, Fin.sum_univ_four]
    simp only [hζ'', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_neg, hn (hζ 0), hn (hζ 1),
      hn (hζ 2), hn (hζ 3)]
    norm_num
  rw [hin, one_smul] at hr
  have heq : patternRoot f ζ'' - patternRoot f ζ =
      (-(2 * ζ 3) * ((√2 : ℝ) : ℂ)⁻¹) • f 3 := by
    simp only [patternRoot, patternVec, Fin.sum_univ_four, hζ'', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    module
  have h30 : ζ 3 ≠ 0 := fun h0 => by have := hζ 3; rw [h0] at this; norm_num at this
  rwa [heq, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simp [h30]))] at hr

/-- The reflection in a coordinate line `⟨f j⟩` negates `ζ j`. -/
theorem patternVec_flip_mem (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) {j : Fin 4} (hjN : ℂ ∙ f j ∈ N) {ζ τ : Fin 4 → ℂ}
    (hζN : ℂ ∙ patternVec f ζ ∈ N) (hτj : τ j = -ζ j) (hτ : ∀ l, l ≠ j → τ l = ζ l) :
    ℂ ∙ patternVec f τ ∈ N := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hw : inner ℂ (((√2 : ℝ) : ℂ) • f j) (((√2 : ℝ) : ℂ) • f j) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 j]; simp [h2]
  have hr := span_reflect_mem hN hw (span_smul_mem hs0 hjN) hζN
  have hin : inner ℂ (((√2 : ℝ) : ℂ) • f j) (patternVec f ζ) = ((√2 : ℝ) : ℂ) * ζ j := by
    rw [inner_smul_left, inner_f_patternVec hf, Complex.conj_ofReal]
  rw [hin] at hr
  have heq : patternVec f ζ - (((√2 : ℝ) : ℂ) * ζ j) • (((√2 : ℝ) : ℂ) • f j) = patternVec f τ := by
    have : patternVec f τ = patternVec f ζ + (τ j - ζ j) • f j := by
      have hs : patternVec f τ = patternVec f ζ + ∑ i, (τ i - ζ i) • f i := by
        simp only [patternVec, sub_smul, Finset.sum_sub_distrib]; abel
      rw [hs, Fintype.sum_eq_single j fun l hl => by rw [hτ l hl, sub_self, zero_smul]]
    rw [this, hτj, smul_smul, show ((√2 : ℝ) : ℂ) * ζ j * ((√2 : ℝ) : ℂ) = 2 * ζ j by
      rw [mul_comm, ← mul_assoc, h2]]
    module
  rwa [heq] at hr

/-- With `D_n^{(k)}`, one coordinate line generates all coordinate lines. -/
theorem span_mem_of_span_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → V}
    (he : Orthonormal ℂ e) {k : ℕ} {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hDN : dLines e k ⊆ N) {j : ι} (hj : ℂ ∙ e j ∈ N) (l : ι) : ℂ ∙ e l ∈ N := by
  by_cases hl : l = j
  · rw [hl]; exact hj
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hr : inner ℂ (e j - (1 : ℂ) • e l) (e j - (1 : ℂ) • e l) = (2 : ℂ) :=
    inner_self_sub_smul he (Ne.symm hl) (by simp)
  have := span_reflect_mem hN hr (hDN ⟨j, l, Ne.symm hl, 1, one_pow k, rfl⟩)
    (span_smul_mem hs0 hj)
  have hin : inner ℂ (e j - (1 : ℂ) • e l) (((√2 : ℝ) : ℂ) • e j) = ((√2 : ℝ) : ℂ) := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, hee, hee, ite_eq_left rfl, ite_eq_right hl]
    simp
  rw [hin, show ((√2 : ℝ) : ℂ) • e j - ((√2 : ℝ) : ℂ) • (e j - (1 : ℂ) • e l) =
    ((√2 : ℝ) : ℂ) • e l by module] at this
  rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0)] at this

/-- The pattern lines `⟨∑ ζ i f i⟩`, `ζ i⁴ = 1`, with `∏ ζ i` satisfying `P`. -/
def patternLines (f : Fin 4 → V) (P : ℂ → Prop) : Set (Submodule ℂ V) :=
  {ℓ | ∃ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ P (∏ i, ζ i) ∧ ℓ = ℂ ∙ patternVec f ζ}

/-- The model of `N_4`: `D_4^{(4)}` and the pattern lines with `∏ ζ i = c`. -/
def n4Model (f : Fin 4 → V) (c : ℂ) : Set (Submodule ℂ V) :=
  dLines f 4 ∪ patternLines f (· = c)

/-- The model of `O_4`: `B_4^{(4)}` and the pattern lines with `(∏ ζ i)² = ε`. -/
def o4Model (f : Fin 4 → V) (ε : ℂ) : Set (Submodule ℂ V) :=
  bLines f 4 ∪ patternLines f (fun p => p ^ 2 = ε)

/-- With `D_4^{(4)}`, a pattern line generates all pattern lines with the same product. -/
theorem pattern_mem_of_prod_eq (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (hDN : dLines f 4 ⊆ N) {ζ₀ ζ : Fin 4 → ℂ} (hζ₀ : ∀ i, ζ₀ i ^ 4 = 1)
    (hζ : ∀ i, ζ i ^ 4 = 1) (h₀N : ℂ ∙ patternVec f ζ₀ ∈ N) (hp : ∏ i, ζ i = ∏ i, ζ₀ i) :
    ℂ ∙ patternVec f ζ ∈ N := by
  have hn : ∀ {z : ℂ}, z ^ 4 = 1 → starRingEnd ℂ z * z = 1 := fun hz => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hz]; simp
  have := patternVec_mul_mem hf hN hDN h₀N (θ := fun i => ζ i * starRingEnd ℂ (ζ₀ i))
    (fun i => by rw [mul_pow, ← map_pow, hζ, hζ₀, map_one, one_mul])
    (by rw [Finset.prod_mul_distrib, ← map_prod, hp, mul_comm, hn (by
      rw [← Finset.prod_pow]; simp [hζ₀])])
  have hfun : (fun i => ζ i * starRingEnd ℂ (ζ₀ i) * ζ₀ i) = ζ := funext fun i => by
    rw [mul_assoc, hn (hζ₀ i), mul_one]
  rwa [hfun] at this

theorem eq_or_eq_neg_of_sq_eq {z c : ℂ} (h : z ^ 2 = c ^ 2) : z = c ∨ z = -c := by
  have : (z - c) * (z + c) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- [LT, proofs of Theorems 7.39, 7.40 and Corollaries 7.38, 7.41] A `4`-system containing
`D_4^{(4)}` whose lines lie in `B_4^{(4)}` or are pattern lines is `D_4^{(4)}`, `B_4^{(4)}`, `N_4`
or `O_4`. -/
theorem eq_of_lines_dFour_four (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hDL : dLines f 4 ⊆ L)
    (hlines : ∀ ℓ ∈ L, ℓ ∈ bLines f 4 ∨
      ∃ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℓ = ℂ ∙ patternVec f ζ) :
    L = dLines f 4 ∨ L = bLines f 4 ∨ (∃ c : ℂ, c ^ 4 = 1 ∧ L = n4Model f c) ∨
      (∃ ε : ℂ, ε ^ 2 = 1 ∧ L = o4Model f ε) := by
  have hLs := hL.2.1
  have hcoord : (∃ j, ℂ ∙ f j ∈ L) → ∀ l, ℂ ∙ f l ∈ L := fun ⟨j, hj⟩ l =>
    span_mem_of_span_mem hf hLs hDL hj l
  by_cases hP : ∃ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℂ ∙ patternVec f ζ ∈ L
  · obtain ⟨ζ₀, hζ₀, h₀L⟩ := hP
    set c := ∏ i, ζ₀ i with hc
    have hc4 : c ^ 4 = 1 := by rw [hc, ← Finset.prod_pow]; simp [hζ₀]
    have hcomp : ∀ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 4 = 1) → ℂ ∙ patternVec f ζ ∈ L →
        (∏ i, ζ i) ^ 2 = c ^ 2 := fun ζ hζ hζL => prod_sq_eq_of_patterns hf hL hζ hζ₀ hζL h₀L
    by_cases hO : (∃ j, ℂ ∙ f j ∈ L) ∨
        ∃ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℂ ∙ patternVec f ζ ∈ L ∧ ∏ i, ζ i = -c
    · right; right; right
      refine ⟨c ^ 2, by rw [← pow_mul, hc4], ?_⟩
      have hco : ∀ l, ℂ ∙ f l ∈ L := by
        apply hcoord
        rcases hO with h | ⟨ζ, hζ, hζL, hp⟩
        · exact h
        · exact ⟨3, coord_mem_of_patterns hf hLs hDL hζ₀ hζ h₀L hζL hp⟩
      ext ℓ
      constructor
      · intro hℓ
        rcases hlines ℓ hℓ with h | ⟨ζ, hζ, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨ζ, hζ, hcomp ζ hζ hℓ, rfl⟩
      · rintro (h | ⟨ζ, hζ, hp, rfl⟩)
        · rcases h with h | ⟨j, rfl⟩
          · exact hDL h
          · exact hco j
        · rcases eq_or_eq_neg_of_sq_eq hp with hp | hp
          · exact pattern_mem_of_prod_eq hf hLs hDL hζ₀ hζ h₀L hp
          · -- Flip one sign of `ζ₀`.
            set ζ₁ : Fin 4 → ℂ := fun i => if i = 0 then -ζ₀ i else ζ₀ i with hζ₁
            have hζ₁4 : ∀ i, ζ₁ i ^ 4 = 1 := fun i => by
              simp only [hζ₁]; split_ifs
              · rw [neg_pow, hζ₀]; norm_num
              · exact hζ₀ i
            have h₁L : ℂ ∙ patternVec f ζ₁ ∈ L :=
              patternVec_flip_mem hf hLs (hco 0) h₀L (by simp [hζ₁]) (fun l hl => by simp [hζ₁, hl])
            refine pattern_mem_of_prod_eq hf hLs hDL hζ₁4 hζ h₁L ?_
            rw [hp, hc, Fin.prod_univ_four, Fin.prod_univ_four]; simp [hζ₁]
    · right; right; left
      push Not at hO
      obtain ⟨hnc, hnp⟩ := hO
      refine ⟨c, hc4, ?_⟩
      ext ℓ
      constructor
      · intro hℓ
        rcases hlines ℓ hℓ with (h | ⟨j, rfl⟩) | ⟨ζ, hζ, rfl⟩
        · exact Or.inl h
        · exact absurd hℓ (hnc j)
        · refine Or.inr ⟨ζ, hζ, ?_, rfl⟩
          rcases eq_or_eq_neg_of_sq_eq (hcomp ζ hζ hℓ) with h | h
          · exact h
          · exact absurd h (hnp ζ hζ hℓ)
      · rintro (h | ⟨ζ, hζ, hp, rfl⟩)
        · exact hDL h
        · exact pattern_mem_of_prod_eq hf hLs hDL hζ₀ hζ h₀L hp
  · push Not at hP
    by_cases hc : ∃ j, ℂ ∙ f j ∈ L
    · right; left
      ext ℓ
      constructor
      · intro hℓ
        rcases hlines ℓ hℓ with h | ⟨ζ, hζ, rfl⟩
        · exact h
        · exact absurd hℓ (hP ζ hζ)
      · rintro (h | ⟨j, rfl⟩)
        · exact hDL h
        · exact hcoord hc j
    · left
      push Not at hc
      ext ℓ
      constructor
      · intro hℓ
        rcases hlines ℓ hℓ with (h | ⟨j, rfl⟩) | ⟨ζ, hζ, rfl⟩
        · exact h
        · exact absurd hℓ (hc j)
        · exact absurd hℓ (hP ζ hζ)
      · exact fun h => hDL h

end CaseA

section CaseATheorem

/-- [LT, Theorem 7.39 and proof of Theorem 7.40] An indecomposable `4`-system containing
`D_3^{(4)}` is `D_m^{(4)}`, `B_m^{(4)}` (`m ≥ 3`), `N_4` or `O_4`, given by their models; part of
[LT, Theorem 7.42]. -/
theorem fourSystem_dFour {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L)
    (hind : ¬ IsDecomposable L) (h3 : HasDLines 4 L 3) :
    (∃ m, 3 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 4) ∨
    (∃ m, 3 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = bLines g 4) ∨
    (∃ g : Fin 4 → V, Orthonormal ℂ g ∧ ∃ c : ℂ, c ^ 4 = 1 ∧ L = n4Model g c) ∨
    (∃ g : Fin 4 → V, Orthonormal ℂ g ∧ ∃ ε : ℂ, ε ^ 2 = 1 ∧ L = o4Model g ε) := by
  classical
  have hm : HasDLines 4 L (Nat.findGreatest (HasDLines 4 L) (finrank ℂ V)) :=
    Nat.findGreatest_spec h3.le_finrank h3
  have hm3 : 3 ≤ Nat.findGreatest (HasDLines 4 L) (finrank ℂ V) :=
    Nat.le_findGreatest h3.le_finrank h3
  have hmax : ∀ k, Nat.findGreatest (HasDLines 4 L) (finrank ℂ V) < k → ¬ HasDLines 4 L k :=
    fun k hk hD => Nat.findGreatest_is_greatest hk hD.le_finrank hD
  obtain ⟨g, hg, hDL⟩ := hm
  generalize Nat.findGreatest (HasDLines 4 L) (finrank ℂ V) = m at hm3 hmax g hg hDL
  have hlines := lines_of_max_dFour hm3 hg hL hind hDL hmax
  by_cases h4 : m = 4
  · subst h4
    have hl : ∀ ℓ ∈ L, ℓ ∈ bLines g 4 ∨
        ∃ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℓ = ℂ ∙ patternVec g ζ := fun ℓ hℓ => by
      rcases hlines ℓ hℓ with h | ⟨-, ζ, hζ, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨ζ, hζ, h⟩
    rcases eq_of_lines_dFour_four hg hL hDL hl with h | h | h | h
    · exact Or.inl ⟨4, by norm_num, g, hg, h⟩
    · exact Or.inr (Or.inl ⟨4, by norm_num, g, hg, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g, hg, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨g, hg, h⟩))
  · have hB : L ⊆ bLines g 4 := fun ℓ hℓ => by
      rcases hlines ℓ hℓ with h | ⟨h, -⟩
      · exact h
      · exact absurd h h4
    by_cases hc : ∃ j, ℂ ∙ g j ∈ L
    · obtain ⟨j, hj⟩ := hc
      refine Or.inr (Or.inl ⟨m, hm3, g, hg, le_antisymm hB ?_⟩)
      rintro _ (h | ⟨l, rfl⟩)
      · exact hDL h
      · exact span_mem_of_span_mem hg hL.2.1 hDL hj l
    · push Not at hc
      refine Or.inl ⟨m, hm3, g, hg, le_antisymm (fun ℓ hℓ => ?_) hDL⟩
      rcases hB hℓ with h | ⟨j, rfl⟩
      · exact h
      · exact absurd hℓ (hc j)

end CaseATheorem

section CaseBTools

/-- `L` contains `B_m^{(k)}` for some orthonormal family indexed by `Fin m`. -/
def HasBLines (k : ℕ) (L : Set (Submodule ℂ V)) (m : ℕ) : Prop :=
  ∃ g : Fin m → V, Orthonormal ℂ g ∧ bLines g k ⊆ L

theorem HasBLines.le_finrank {k : ℕ} {L : Set (Submodule ℂ V)} {m : ℕ} (h : HasBLines k L m) :
    m ≤ finrank ℂ V := by
  obtain ⟨g, hg, -⟩ := h
  simpa using hg.linearIndependent.fintype_card_le_finrank

omit [FiniteDimensional ℂ V] in
theorem hasBLines_of {κ : Type*} [Fintype κ] {k : ℕ} {L : Set (Submodule ℂ V)} {g : κ → V}
    (hg : Orthonormal ℂ g) (hB : bLines g k ⊆ L) : HasBLines k L (Fintype.card κ) := by
  let e := Fintype.equivFin κ
  refine ⟨g ∘ e.symm, hg.comp _ e.symm.injective, ?_⟩
  rintro _ (⟨a, b, hab, ζ, hζ, rfl⟩ | ⟨a, rfl⟩)
  · exact hB (Or.inl ⟨e.symm a, e.symm b, e.symm.injective.ne hab, ζ, hζ, rfl⟩)
  · exact hB (Or.inr ⟨e.symm a, rfl⟩)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

/-- With `B_n^{(2)}`, a root `f j - g` (`g` a unit vector orthogonal to `f`) gives
`B_{n+1}^{(2)}`. -/
theorem bLines_extendFamily_subset (hf : Orthonormal ℂ f) (hn : ∃ h j : ι, h ≠ j)
    {L : Set (Submodule ℂ V)} (hLs : IsStarClosed L) (hBL : bLines f 2 ⊆ L) {g : V}
    (hg : ‖g‖ = 1) (hfg : ∀ i, inner ℂ (f i) g = 0) {j : ι} (hjL : ℂ ∙ (f j - g) ∈ L) :
    bLines (extendFamily f g) 2 ⊆ L := by
  have hSL : dLines f 2 ∪ {ℂ ∙ (f j - g)} ⊆ L :=
    Set.union_subset ((dLines_subset_bLines f 2).trans hBL) (Set.singleton_subset_iff.mpr hjL)
  have hN := eq_dLines_extendFamily hf hn (by norm_num) hg hfg isStarClosed_starClosure
    (starClosure_starClosure hLs hSL)
  have hNL : starClosure L (dLines f 2 ∪ {ℂ ∙ (f j - g)}) ⊆ L := starClosure_subset_of le_rfl hLs hSL
  rw [hN] at hNL
  -- The coordinate line of `g`.
  have hgL : ℂ ∙ g ∈ L := by
    have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
    have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
    have hr : inner ℂ (f j - (1 : ℂ) • g) (f j - (1 : ℂ) • g) = (2 : ℂ) := by
      have := inner_self_sub_smul (orthonormal_extendFamily hf hg hfg) (h := some j) (j := none)
        (by simp) (η := 1) (by simp)
      simpa [extendFamily] using this
    have := span_reflect_mem hLs hr (by rw [one_smul]; exact hjL)
      (span_smul_mem hs0 (hBL (span_mem_bLines f 2 j)))
    have hin : inner ℂ (f j - (1 : ℂ) • g) (((√2 : ℝ) : ℂ) • f j) = ((√2 : ℝ) : ℂ) := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, ← inner_conj_symm g, hfg,
        inner_self_eq_norm_sq_to_K, hf.1 j]; simp
    rw [hin, show ((√2 : ℝ) : ℂ) • f j - ((√2 : ℝ) : ℂ) • (f j - (1 : ℂ) • g) =
      ((√2 : ℝ) : ℂ) • g by module] at this
    rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0)] at this
  rintro _ (h | ⟨(_ | i), rfl⟩)
  · exact hNL h
  · exact hgL
  · exact hBL (span_mem_bLines f 2 i)

omit [Fintype ι] in
/-- With `B_n^{(2)}`, one line `f h - i f j` gives `D_n^{(4)}`. -/
theorem dLines_four_subset_of_bTwo (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hLs : IsStarClosed L) (hBL : bLines f 2 ⊆ L) {h j : ι} (hhj : h ≠ j) {ζ : ℂ}
    (hζ : ζ = Complex.I ∨ ζ = -Complex.I) (hL : ℂ ∙ (f h - ζ • f j) ∈ L) : dLines f 4 ⊆ L := by
  -- The lines of `B_n^{(4)}` form the orbit closure; we show `B^{(4)}` is the star-closure.
  set N := starClosure L (bLines f 2 ∪ {ℂ ∙ (f h - ζ • f j)})
  have hSL : bLines f 2 ∪ {ℂ ∙ (f h - ζ • f j)} ⊆ L :=
    Set.union_subset hBL (Set.singleton_subset_iff.mpr hL)
  have hNL : N ⊆ L := starClosure_subset_of le_rfl hLs hSL
  -- `N` is a star-closed subset of `B^{(4)}`, invariant under the monomial maps of `B^{(2)}`;
  -- every line of `D^{(4)}` lies in the orbit of `f h - ζ f j`.
  have hNs : IsStarClosed N := isStarClosed_starClosure
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  -- Images under a monomial map `f k ↦ θ k f (σ k)` with `θ k = ±1` lie in `N` once they are
  -- images under reflections; we use the reflections in `f a - f b` and in `f a`.
  have hswap : ∀ {a b : ι}, a ≠ b → ∀ ℓ ∈ N, ℓ.map (linMap (lineReflection (ℂ ∙ (f a - (1 : ℂ) • f b)))) ∈ N :=
    fun hab ℓ hℓ => hNs _ (subset_starClosure (Or.inl (Or.inl ⟨_, _, hab, 1, one_pow 2, rfl⟩))) _ hℓ
  have hflip : ∀ a, ∀ ℓ ∈ N, ℓ.map (linMap (lineReflection (ℂ ∙ f a))) ∈ N :=
    fun a ℓ hℓ => hNs _ (subset_starClosure (Or.inl (span_mem_bLines f 2 a))) _ hℓ
  -- Action on the lines `f x - ζ' f y`.
  have hmapswap : ∀ {a b : ι}, a ≠ b → ∀ {x y : ι} (ζ' : ℂ),
      (ℂ ∙ (f x - ζ' • f y)).map (linMap (lineReflection (ℂ ∙ (f a - (1 : ℂ) • f b)))) =
        ℂ ∙ (f (Equiv.swap a b x) - ζ' • f (Equiv.swap a b y)) := by
    intro a b hab x y ζ'
    have hr : inner ℂ (f a - (1 : ℂ) • f b) (f a - (1 : ℂ) • f b) = (2 : ℂ) :=
      inner_self_sub_smul hf hab (by simp)
    have hk : ∀ k, lineReflection (ℂ ∙ (f a - (1 : ℂ) • f b)) (f k) = f (Equiv.swap a b k) := by
      intro k
      rw [lineReflection_apply_of_inner_self_eq_two hr]
      simp only [inner_sub_left, inner_smul_left, hee, map_one, one_mul]
      by_cases hka : k = a
      · subst hka; simp [Ne.symm hab]
      by_cases hkb : k = b
      · subst hkb; simp [hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]; simp [Ne.symm hka, Ne.symm hkb]
    rw [Submodule.map_span, Set.image_singleton, linMap_apply, map_sub, map_smul, hk, hk]
  have hmapflip : ∀ a {x y : ι}, x ≠ y → (ζ' : ℂ) →
      (ℂ ∙ (f x - ζ' • f y)).map (linMap (lineReflection (ℂ ∙ f a))) =
        ℂ ∙ (f x - ((if y = a then -1 else 1) * (if x = a then -1 else 1) * ζ') • f y) := by
    intro a x y hxy ζ'
    have hk : ∀ k, lineReflection (ℂ ∙ f a) (f k) = (if k = a then (-1 : ℂ) else 1) • f k := by
      intro k
      rw [lineReflection_apply_of_eq_span (hf.1 a) rfl, hee]
      by_cases hk : a = k
      · subst hk; simp; module
      · simp [hk, Ne.symm hk]
    rw [Submodule.map_span, Set.image_singleton, linMap_apply, map_sub, map_smul, hk, hk]
    have hx0 : (if x = a then (-1 : ℂ) else 1) ≠ 0 := by split_ifs <;> norm_num
    rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hx0)]
    congr 2
    split_ifs <;> module
  have hstep : ∀ {x y : ι} (ζ' : ℂ), ℂ ∙ (f x - ζ' • f y) ∈ N → ∀ {a b : ι}, a ≠ b →
      ℂ ∙ (f (Equiv.swap a b x) - ζ' • f (Equiv.swap a b y)) ∈ N := fun ζ' hm _ _ hab => by
    rw [← hmapswap hab ζ']; exact hswap hab _ hm
  have h0 : ℂ ∙ (f h - ζ • f j) ∈ N := subset_starClosure (Or.inr rfl)
  -- Every `f c - ζ f d`.
  have hcdN : ∀ {c d : ι}, c ≠ d → ℂ ∙ (f c - ζ • f d) ∈ N := by
    intro c d hcd
    obtain ⟨j₁, hj₁c, h₁⟩ : ∃ j₁, j₁ ≠ c ∧ ℂ ∙ (f c - ζ • f j₁) ∈ N := by
      by_cases hhc : h = c
      · subst hhc; exact ⟨j, Ne.symm hhj, h0⟩
      · refine ⟨Equiv.swap h c j, ?_, ?_⟩
        · intro he
          apply hhj
          have := congrArg (Equiv.swap h c) he
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact this.symm
        · have := hstep ζ h0 hhc
          rwa [Equiv.swap_apply_left] at this
    by_cases hj₁d : j₁ = d
    · rw [← hj₁d]; exact h₁
    · have := hstep ζ h₁ hj₁d
      rwa [Equiv.swap_apply_of_ne_of_ne (Ne.symm hj₁c) hcd, Equiv.swap_apply_left]
        at this
  have hcd' : ∀ {c d : ι}, c ≠ d → ℂ ∙ (f c - (-ζ) • f d) ∈ N := by
    intro c d hcd
    have := hflip d _ (hcdN hcd)
    rw [hmapflip d hcd ζ] at this
    simpa [hcd] using this
  rintro _ ⟨c, d, hcd₀, η, hη, rfl⟩
  rcases fourth_root_cases hη with rfl | rfl | rfl | rfl
  · exact hBL (Or.inl ⟨c, d, hcd₀, 1, one_pow 2, rfl⟩)
  · exact hBL (Or.inl ⟨c, d, hcd₀, -1, by norm_num, rfl⟩)
  · rcases hζ with rfl | rfl
    · exact hNL (hcdN hcd₀)
    · simpa using hNL (hcd' hcd₀)
  · rcases hζ with rfl | rfl
    · exact hNL (hcd' hcd₀)
    · exact hNL (hcdN hcd₀)

omit [FiniteDimensional ℂ V] in
/-- `D_2^{(4)}` is indecomposable. -/
theorem not_isDecomposable_dLines_two_four {e : Fin 2 → V} (he : Orthonormal ℂ e) :
    ¬ IsDecomposable (dLines e 4) := by
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  have hI : Complex.I ^ 4 = 1 := Complex.I_pow_four
  -- Every line is `e a - η e b`; normalise to `a = 0`.
  have hnorm : ∀ ℓ ∈ dLines e 4, ∃ η : ℂ, η ^ 4 = 1 ∧ ℓ = ℂ ∙ (e 0 - η • e 1) := by
    rintro _ ⟨a, b, hab, η, hη, rfl⟩
    have hη0 : η ≠ 0 := fun h => by rw [h] at hη; norm_num at hη
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨η, hη, rfl⟩
    · refine ⟨η⁻¹, by rw [inv_pow, hη, inv_one], ?_⟩
      exact span_sub_smul_comm hη0
    · exact absurd rfl hab
  have hin : ∀ η η' : ℂ, inner ℂ (e 0 - η • e 1) (e 0 - η' • e 1) =
      1 + starRingEnd ℂ η * η' := by
    intro η η'
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee]
    simp; ring
  apply not_isDecomposable_of_connected
  intro ℓ hℓ ℓ' hℓ'
  obtain ⟨η, hη, rfl⟩ := hnorm ℓ hℓ
  obtain ⟨η', hη', rfl⟩ := hnorm ℓ' hℓ'
  have hn : ∀ {z : ℂ}, z ^ 4 = 1 → starRingEnd ℂ z * z = 1 := fun hz => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hz]; simp
  have hη0 : η ≠ 0 := fun h => by rw [h] at hη; norm_num at hη
  -- Join through `e 0 - μ e 1` with `μ = i η` or `μ = -i η`.
  have key : ∀ μ : ℂ, μ ^ 4 = 1 → μ ≠ -η → μ ≠ -η' →
      ∃ m ∈ dLines e 4, ¬ (ℂ ∙ (e 0 - η • e 1)) ⟂ m ∧ ¬ m ⟂ ℂ ∙ (e 0 - η' • e 1) := by
    intro μ hμ h1 h2
    refine ⟨_, ⟨0, 1, by simp, μ, hμ, rfl⟩, not_isOrtho_span ?_, not_isOrtho_span ?_⟩
    · rw [hin]; intro h0
      apply h1
      have := hn hη
      linear_combination η * h0 - μ * this
    · rw [hin]; intro h0
      apply h2
      have := hn hμ
      linear_combination μ * h0 - η' * this
  by_cases hc : Complex.I * η = -η'
  · refine key (-Complex.I * η) (by rw [mul_pow, hη, neg_pow, hI]; norm_num) ?_ ?_
    · intro h; apply hη0
      linear_combination ((1 + Complex.I) / 2) * h + (η / 2) * Complex.I_sq
    · intro h; apply hη0
      linear_combination (Complex.I / 2) * h - (Complex.I / 2) * hc + η * Complex.I_sq
  · refine key (Complex.I * η) (by rw [mul_pow, hη, hI]; norm_num) ?_ hc
    intro h; apply hη0
    linear_combination ((1 - Complex.I) / 2) * h + (η / 2) * Complex.I_sq

omit [Fintype ι] in
/-- [LT, proof of Lemma 7.32 and Theorem 7.36] If `B_n^{(2)} ⊆ L` and a root `x` of `L` has
`(f j, x) = ζ (f h, x) ≠ 0` with `ζ = ±i` and is not in the plane of `f h, f j`, then `L` contains
`D_3^{(4)}`. -/
theorem hasDLines_four_three_of_complex_pair (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hBL : bLines f 2 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ))
    (hxL : ℂ ∙ x ∈ L) {h j : ι} (hhj : h ≠ j) {ζ : ℂ} (hζ : ζ = Complex.I ∨ ζ = -Complex.I)
    (hα0 : inner ℂ (f h) x ≠ 0) (hαj : inner ℂ (f j) x = ζ * inner ℂ (f h) x)
    (hout : ‖inner ℂ (f h) x‖ ^ 2 + ‖inner ℂ (f j) x‖ ^ 2 < 2) : HasDLines 4 L 3 := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hζ2 : ζ ^ 2 = -1 := by rcases hζ with rfl | rfl <;> simp
  have hcζ : starRingEnd ℂ ζ = -ζ := by rcases hζ with rfl | rfl <;> simp
  have hζn : starRingEnd ℂ ζ * ζ = 1 := by rw [hcζ]; linear_combination -hζ2
  set c : ℂ := ((√2 : ℝ) : ℂ)⁻¹ with hc
  have hcc : starRingEnd ℂ c * c = 1 / 2 := sqrt_two_inv_sq
  have hc0 : c ≠ 0 := by simp [hc]
  set e : Fin 2 → V := ![c • (f h + ζ • f j), c • (f h + (-ζ) • f j)] with he
  have he0 : e 0 = c • (f h + ζ • f j) := rfl
  have he1 : e 1 = c • (f h + (-ζ) • f j) := rfl
  have hinn : ∀ a b : ℂ, inner ℂ (f h + a • f j) (f h + b • f j) = 1 + starRingEnd ℂ a * b := by
    intro a b
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee, hhj,
      Ne.symm hhj, ite_true, ite_false]; ring
  have G : ∀ a b : ℂ, inner ℂ (c • (f h + a • f j)) (c • (f h + b • f j)) =
      (1 / 2) * (1 + starRingEnd ℂ a * b) := by
    intro a b; rw [inner_smul_left, inner_smul_right, hinn, ← mul_assoc, hcc]
  have G00 : inner ℂ (e 0) (e 0) = 1 := by rw [he0, G, hζn]; norm_num
  have G11 : inner ℂ (e 1) (e 1) = 1 := by rw [he1, G, map_neg, neg_mul_neg, hζn]; norm_num
  have G01 : inner ℂ (e 0) (e 1) = 0 := by rw [he0, he1, G, mul_neg, hζn]; norm_num
  have G10 : inner ℂ (e 1) (e 0) = 0 := by rw [he0, he1, G, map_neg, neg_mul, hζn]; norm_num
  have heo : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b
    · exact G00
    · exact G01
    · exact G10
    · exact G11
  have hx0 : inner ℂ (e 1) x = 0 := by
    rw [he1, inner_smul_left, inner_add_left, inner_smul_left, hαj, map_neg, hcζ]
    linear_combination (starRingEnd ℂ c * inner ℂ (f h) x) * hζ2
  have hx1 : inner ℂ (e 0) x ≠ 0 := by
    rw [he0, inner_smul_left, inner_add_left, inner_smul_left, hαj, hcζ]
    intro h0
    have : starRingEnd ℂ c * (2 * inner ℂ (f h) x) = 0 := by linear_combination h0 + (starRingEnd ℂ c * inner ℂ (f h) x) * hζ2
    rcases mul_eq_zero.mp this with h1 | h1
    · simp [hc] at h1
    · exact hα0 (by linear_combination h1 / 2)
  -- `D_2^{(4)}(e) = B_2^{(2)}` of `f h, f j`.
  have hDL : dLines e 4 ⊆ L := by
    rintro _ ⟨a, b, hab, η, hη, rfl⟩
    have hmem : ∀ v : V, ∀ t : ℂ, t ≠ 0 → ℂ ∙ v ∈ L → ℂ ∙ (t • v) ∈ L := fun v t ht hv =>
      span_smul_mem ht hv
    have hfh : ℂ ∙ f h ∈ L := hBL (span_mem_bLines f 2 h)
    have hfj : ℂ ∙ f j ∈ L := hBL (span_mem_bLines f 2 j)
    have hpm : ∀ s : ℂ, s = 1 ∨ s = -1 → ℂ ∙ (f h - s • f j) ∈ L := fun s hs =>
      hBL (Or.inl ⟨h, j, hhj, s, by rcases hs with rfl | rfl <;> norm_num, rfl⟩)
    -- In each case the line is a multiple of a line of `B_2^{(2)}`.
    have key : ∀ η : ℂ, η ^ 4 = 1 → ℂ ∙ (e 0 - η • e 1) ∈ L := by
      intro η hη
      rcases fourth_root_cases hη with rfl | rfl | rfl | rfl
      · rw [show e 0 - (1 : ℂ) • e 1 = (2 * c * ζ) • f j by rw [he0, he1]; module]
        exact hmem _ _ (by rcases hζ with rfl | rfl <;> simp [hc0]) hfj
      · rw [show e 0 - (-1 : ℂ) • e 1 = (2 * c) • f h by rw [he0, he1]; module]
        exact hmem _ _ (by simp [hc0]) hfh
      · have hs : -(ζ * Complex.I) = 1 ∨ -(ζ * Complex.I) = -1 := by
          rcases hζ with rfl | rfl <;> simp
        have := hmem _ ((1 - Complex.I) * c) (by simp [hc0, sub_eq_zero, Complex.ext_iff])
          (hpm _ hs)
        rwa [show ((1 - Complex.I) * c) • (f h - (-(ζ * Complex.I)) • f j) =
            e 0 - Complex.I • e 1 by
          rw [he0, he1]
          linear_combination (norm := module) (-(c * ζ)) • Complex.I_sq • f j] at this
      · have hs : ζ * Complex.I = 1 ∨ ζ * Complex.I = -1 := by
          rcases hζ with rfl | rfl <;> simp
        have := hmem _ ((1 + Complex.I) * c) (by simp [hc0, Complex.ext_iff]) (hpm _ hs)
        rwa [show ((1 + Complex.I) * c) • (f h - (ζ * Complex.I) • f j) =
            e 0 - (-Complex.I) • e 1 by
          rw [he0, he1]
          linear_combination (norm := module) (-(c * ζ)) • Complex.I_sq • f j] at this
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact key η hη
    · have hη0 : η ≠ 0 := fun h0 => by rw [h0] at hη; norm_num at hη
      show ℂ ∙ (e 1 - η • e 0) ∈ L
      rw [span_sub_smul_comm hη0]
      exact key η⁻¹ (by rw [inv_pow, hη, inv_one])
    · exact absurd rfl hab
  -- `x` is not in the plane of `f h, f j`.
  have hplane : ∀ a b : ℂ, ℂ ∙ x ≠ ℂ ∙ (a • f h + b • f j) := by
    intro a b heq
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (heq ▸ Submodule.mem_span_singleton_self x)
    have hah : inner ℂ (f h) x = t * a := by
      rw [← ht, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hee, hee,
        ite_eq_left rfl, ite_eq_right hhj]; ring
    have haj : inner ℂ (f j) x = t * b := by
      rw [← ht, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hee, hee,
        ite_eq_left rfl, ite_eq_right (Ne.symm hhj)]; ring
    have hxx : inner ℂ x x = starRingEnd ℂ t * t * (starRingEnd ℂ a * a + starRingEnd ℂ b * b) := by
      rw [← ht]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hee, hhj,
        Ne.symm hhj, ite_true, ite_false]
      ring
    rw [hah, haj, Complex.norm_mul, Complex.norm_mul, mul_pow, mul_pow] at hout
    have h2 : ((‖t‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ) = 2 := by
      rw [← hx2, hxx]
      push_cast
      rw [← Complex.conj_mul', ← Complex.conj_mul', ← Complex.conj_mul']
    have : ‖t‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) = 2 := by exact_mod_cast h2
    linarith
  have hxD : ℂ ∙ x ∉ dLines e 4 := by
    rintro ⟨a, b, hab, η, hη, hxe⟩
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · exact hplane (c - η * c) (c * ζ - η * (c * -ζ)) (by
        rw [hxe]; show ℂ ∙ (e 0 - η • e 1) = _; rw [he0, he1]; congr 2; module)
    · exact hplane (c - η * c) (c * -ζ - η * (c * ζ)) (by
        rw [hxe]; show ℂ ∙ (e 1 - η • e 0) = _; rw [he0, he1]; congr 2; module)
    · exact hab rfl
  have hSL : dLines e 4 ∪ {ℂ ∙ x} ⊆ L := Set.union_subset hDL (Set.singleton_subset_iff.mpr hxL)
  have hind : ¬ IsDecomposable (starClosure L (dLines e 4 ∪ {ℂ ∙ x})) := by
    refine not_isDecomposable_starClosure hL.2.1 hSL ?_
    rw [Set.union_singleton]
    refine not_isDecomposable_insert (not_isDecomposable_dLines_two_four heo) hxD
      (⟨0, 1, by simp, 1, one_pow 4, rfl⟩ : ℂ ∙ (e 0 - (1 : ℂ) • e 1) ∈ dLines e 4)
      (not_isOrtho_span ?_)
    rw [inner_sub_left, one_smul, hx0, sub_zero]; exact hx1
  rcases dLines_extension_of_inner_eq_zero heo ⟨0, 1, by simp⟩ (k := 4) (m := 4) (by norm_num)
    le_rfl (by norm_num) hL hDL hx2 hxL hxD hind hx0 with ⟨j', hxj, -⟩ | ⟨j', g, hg, hfg, hxg⟩ |
    ⟨h2, -⟩
  · exfalso
    fin_cases j'
    · exact hplane c (c * ζ) (by rw [hxj]; show ℂ ∙ e 0 = _; rw [he0]; congr 2; module)
    · exact hplane c (c * -ζ) (by rw [hxj]; show ℂ ∙ e 1 = _; rw [he1]; congr 2; module)
  · have hSL' : dLines e 4 ∪ {ℂ ∙ (e j' - g)} ⊆ L :=
      Set.union_subset hDL (Set.singleton_subset_iff.mpr (hxg ▸ hxL))
    have hN := eq_dLines_extendFamily heo ⟨0, 1, by simp⟩ (by norm_num) hg hfg
      isStarClosed_starClosure (starClosure_starClosure hL.2.1 hSL')
    have hNL : starClosure L (dLines e 4 ∪ {ℂ ∙ (e j' - g)}) ⊆ L :=
      starClosure_subset_of le_rfl hL.2.1 hSL'
    rw [hN] at hNL
    simpa using hasDLines_of (orthonormal_extendFamily heo hg hfg) hNL
  · omega

end CaseBTools

section BTwoCoords

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

omit [Fintype ι] [DecidableEq ι] in
/-- In a `4`-system containing `B_n^{(2)}(f)`, a root `x` with `⟨x⟩ ∉ B_n^{(2)}` has
`2|α_h|² ∈ {0, 1, 2}`. -/
theorem bTwo_coord (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L)
    (hBL : bLines f 2 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L)
    (hxB : ℂ ∙ x ∉ bLines f 2) (h : ι) :
    ‖inner ℂ (f h) x‖ ^ 2 = 0 ∨ ‖inner ℂ (f h) x‖ ^ 2 = 1 / 2 ∨ ‖inner ℂ (f h) x‖ ^ 2 = 1 := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hw : inner ℂ (((√2 : ℝ) : ℂ) • f h) (((√2 : ℝ) : ℂ) • f h) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 h]; simp [h2]
  have hwL : ℂ ∙ (((√2 : ℝ) : ℂ) • f h) ∈ L := span_smul_mem hs0 (hBL (span_mem_bLines f 2 h))
  have hne : (ℂ ∙ (((√2 : ℝ) : ℂ) • f h)) ≠ ℂ ∙ x := by
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0)]
    exact fun he => hxB (he ▸ span_mem_bLines f 2 h)
  have hval : ‖inner ℂ (((√2 : ℝ) : ℂ) • f h) x‖ ^ 2 = 2 * ‖inner ℂ (f h) x‖ ^ 2 := by
    rw [inner_smul_left, Complex.conj_ofReal, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  rcases norm_inner_sq_of_isKSystem (by norm_num) hL hw hx2 hwL hxL hne with h0 | ⟨h1, -⟩ |
    ⟨h2', -⟩ | ⟨-, h5⟩
  · left; rw [hval] at h0; linarith
  · right; left; rw [hval] at h1; linarith
  · right; right; rw [hval] at h2'; linarith
  · omega

omit [Fintype ι] in
/-- The values `|α_h ∓ α_j|² = a + b ∓ 2 Re(ᾱ_h α_j)` lie in `{0, 1, 2}`. -/
theorem bTwo_pair (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L)
    (hBL : bLines f 2 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L)
    (hxB : ℂ ∙ x ∉ bLines f 2) {h j : ι} (hhj : h ≠ j) :
    let a := ‖inner ℂ (f h) x‖ ^ 2
    let b := ‖inner ℂ (f j) x‖ ^ 2
    let P := (starRingEnd ℂ (inner ℂ (f h) x) * inner ℂ (f j) x).re
    (a + b - 2 * P = 0 ∨ a + b - 2 * P = 1 ∨ a + b - 2 * P = 2) ∧
    (a + b + 2 * P = 0 ∨ a + b + 2 * P = 1 ∨ a + b + 2 * P = 2) := by
  intro a b P
  have v : ∀ η : ℂ, η = 1 ∨ η = -1 →
      ‖inner ℂ (f h) x - η * inner ℂ (f j) x‖ ^ 2 = 0 ∨
      ‖inner ℂ (f h) x - η * inner ℂ (f j) x‖ ^ 2 = 1 ∨
      ‖inner ℂ (f h) x - η * inner ℂ (f j) x‖ ^ 2 = 2 := by
    intro η hη
    have hηn : starRingEnd ℂ η * η = 1 := by rcases hη with rfl | rfl <;> simp
    have hcη : starRingEnd ℂ η = η := by rcases hη with rfl | rfl <;> simp
    have hD : ℂ ∙ (f h - η • f j) ∈ bLines f 2 :=
      Or.inl ⟨h, j, hhj, η, by rcases hη with rfl | rfl <;> norm_num, rfl⟩
    have hne : (ℂ ∙ (f h - η • f j)) ≠ ℂ ∙ x := fun he => hxB (he ▸ hD)
    have hin : inner ℂ (f h - η • f j) x = inner ℂ (f h) x - η * inner ℂ (f j) x := by
      rw [inner_sub_left, inner_smul_left, hcη]
    rcases norm_inner_sq_of_isKSystem (by norm_num) hL (inner_self_sub_smul hf hhj hηn) hx2
      (hBL hD) hxL hne with h0 | ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h5⟩
    · exact Or.inl (hin ▸ h0)
    · exact Or.inr (Or.inl (hin ▸ h1))
    · exact Or.inr (Or.inr (hin ▸ h2))
    · omega
  have e1 := v 1 (Or.inl rfl)
  have e2 := v (-1) (Or.inr rfl)
  rw [one_mul, norm_sub_sq_eq] at e1
  rw [neg_one_mul, sub_neg_eq_add, show inner ℂ (f h) x + inner ℂ (f j) x =
    inner ℂ (f h) x - -inner ℂ (f j) x by ring, norm_sub_sq_eq, norm_neg, mul_neg,
    Complex.neg_re] at e2
  refine ⟨e1, ?_⟩
  simp only [a, b, P]
  rcases e2 with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- Two coordinates with `|α|² = |β|² = ½` and `|α ∓ β|² ∈ {0, 1, 2}` satisfy `β = ±α` or
`β = ±i α`. -/
theorem half_pair {α β : ℂ} (ha : ‖α‖ ^ 2 = 1 / 2) (hb : ‖β‖ ^ 2 = 1 / 2)
    (h1 : 1 / 2 + 1 / 2 - 2 * (starRingEnd ℂ α * β).re = 0 ∨
      1 / 2 + 1 / 2 - 2 * (starRingEnd ℂ α * β).re = 1 ∨
      1 / 2 + 1 / 2 - 2 * (starRingEnd ℂ α * β).re = 2)
    (h2 : 1 / 2 + 1 / 2 + 2 * (starRingEnd ℂ α * β).re = 0 ∨
      1 / 2 + 1 / 2 + 2 * (starRingEnd ℂ α * β).re = 1 ∨
      1 / 2 + 1 / 2 + 2 * (starRingEnd ℂ α * β).re = 2) :
    β = α ∨ β = -α ∨ β = Complex.I * α ∨ β = -Complex.I * α := by
  set w := starRingEnd ℂ α * β with hw
  have hww : w.re ^ 2 + w.im ^ 2 = 1 / 4 := by
    rw [← sq_norm_eq, hw, norm_mul, Complex.norm_conj, mul_pow, ha, hb]; norm_num
  have hαα : starRingEnd ℂ α * α = 1 / 2 := by
    rw [Complex.conj_mul']
    have : ((‖α‖ : ℝ) : ℂ) ^ 2 = ((‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ha]; push_cast; ring
  -- `β = 2 w α`.
  have hβ : β = 2 * w * α := by rw [hw]; linear_combination (-2 * β) * hαα
  have hP : w.re = 1 / 2 ∨ w.re = -1 / 2 ∨ w.re = 0 := by
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      first | (left; linarith) | (right; left; linarith) | (right; right; linarith)
  rcases hP with hP | hP | hP
  · left
    have hQ : w.im = 0 := by nlinarith
    rw [hβ, show w = 1 / 2 by apply Complex.ext <;> simp [hP, hQ]]; ring
  · right; left
    have hQ : w.im = 0 := by nlinarith
    rw [hβ, show w = -1 / 2 by apply Complex.ext <;> simp [hP, hQ]]; ring
  · have hQ : w.im = 1 / 2 ∨ w.im = -1 / 2 := by
      have : (w.im - 1 / 2) * (w.im + 1 / 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hQ with hQ | hQ
    · right; right; left
      rw [hβ, show w = Complex.I / 2 by apply Complex.ext <;> simp [hP, hQ]]; ring
    · right; right; right
      rw [hβ, show w = -Complex.I / 2 by apply Complex.ext <;> simp [hP, hQ]]; ring

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
/-- The decomposition `x = ∑ (f l, x) f l + z` with `z ⟂ f`. -/
theorem decomp_orthonormal (hf : Orthonormal ℂ f) (x : V) :
    let z := x - ∑ l, inner ℂ (f l) x • f l
    (∀ i, inner ℂ (f i) z = 0) ∧
      inner ℂ z z = inner ℂ x x - ((∑ l, ‖inner ℂ (f l) x‖ ^ 2 : ℝ) : ℂ) := by
  intro z
  classical
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hfz : ∀ i, inner ℂ (f i) z = 0 := fun i => by
    simp [z, inner_sub_right, inner_sum, inner_smul_right, hee]
  refine ⟨hfz, ?_⟩
  have hzf : ∀ i, inner ℂ z (f i) = 0 := fun i => by rw [← inner_conj_symm, hfz, map_zero]
  have hxz : x = ∑ l, inner ℂ (f l) x • f l + z := by simp [z]
  have hss : inner ℂ (∑ l, inner ℂ (f l) x • f l) (∑ l, inner ℂ (f l) x • f l) =
      ((∑ l, ‖inner ℂ (f l) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hf.inner_sum]; push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.conj_mul']
  have hxx : inner ℂ x x = ((∑ l, ‖inner ℂ (f l) x‖ ^ 2 : ℝ) : ℂ) + inner ℂ z z := by
    conv_lhs => rw [hxz]
    rw [inner_add_left, inner_add_right, inner_add_right, hss, sum_inner, inner_sum]
    simp only [inner_smul_left, inner_smul_right, hzf, hfz, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add]
  rw [hxx]; ring

end BTwoCoords

section BTwoCases

/-- A root `x` with `(f j, x) = α ≠ 0` and a vector `y ⟂ f` with `x = α f j + y`, `|y|² = |α|²`:
then `B_{n+1}^{(2)}` lies in `L`. -/
theorem hasBLines_succ_of_root {m : ℕ} (hm : 2 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hLs : IsStarClosed L) (hBL : bLines f 2 ⊆ L) {j : Fin m}
    {α : ℂ} (hα : α ≠ 0) {y : V} (hfy : ∀ i, inner ℂ (f i) y = 0)
    (hy : inner ℂ y y = ((‖α‖ ^ 2 : ℝ) : ℂ)) (hL : ℂ ∙ (α • f j + y) ∈ L) :
    HasBLines 2 L (m + 1) := by
  set g : V := -(α⁻¹ • y) with hg
  have hgg : inner ℂ g g = (1 : ℂ) := by
    rw [hg, inner_neg_left, inner_neg_right, neg_neg, inner_smul_left, inner_smul_right, hy,
      ← mul_assoc, Complex.conj_mul']
    have hα0 : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα
    rw [norm_inv]
    have : ((‖α‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hα0
    push_cast
    field_simp
  have hg1 := norm_eq_one_of_inner_self hgg
  have hfg : ∀ i, inner ℂ (f i) g = 0 := fun i => by
    rw [hg, inner_neg_right, inner_smul_right, hfy, mul_zero, neg_zero]
  have hjL : ℂ ∙ (f j - g) ∈ L := by
    have := span_smul_mem (inv_ne_zero hα) hL
    rwa [show α⁻¹ • (α • f j + y) = f j - g by rw [hg, smul_add, smul_smul,
      inv_mul_cancel₀ hα, one_smul, sub_neg_eq_add]] at this
  simpa using hasBLines_of (orthonormal_extendFamily hf hg1 hfg)
    (bLines_extendFamily_subset hf ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ hLs hBL
      hg1 hfg hjL)

theorem norm_sq_pos_cases {z : ℂ} (hz : z ≠ 0)
    (h : ‖z‖ ^ 2 = 0 ∨ ‖z‖ ^ 2 = 1 / 2 ∨ ‖z‖ ^ 2 = 1) : ‖z‖ ^ 2 = 1 / 2 ∨ ‖z‖ ^ 2 = 1 := by
  rcases h with h | h | h
  · exact absurd (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)) hz
  · exact Or.inl h
  · exact Or.inr h

theorem conj_mul_self_of_norm_sq {z : ℂ} {r : ℝ} (h : ‖z‖ ^ 2 = r) : starRingEnd ℂ z * z = r := by
  rw [Complex.conj_mul', ← h]; push_cast; ring

/-- [LT, Lemma 7.32] For `B_2^{(2)}` maximal in a `4`-system without `D_3^{(4)}`, a further
root with both coordinates nonzero spans a line of `D_2^{(4)}`. -/
theorem bTwo_two {f : Fin 2 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hBL : bLines f 2 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ))
    (hxL : ℂ ∙ x ∈ L) (hxB : ℂ ∙ x ∉ bLines f 2) (h0 : ∀ s, inner ℂ (f s) x ≠ 0)
    (h3 : ¬ HasDLines 4 L 3) (hmax : ¬ HasBLines 2 L 3) : ℂ ∙ x ∈ dLines f 4 := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  set α := fun l => inner ℂ (f l) x with hα
  have ha : ∀ l, ‖α l‖ ^ 2 = 1 / 2 ∨ ‖α l‖ ^ 2 = 1 := fun l =>
    norm_sq_pos_cases (h0 l) (bTwo_coord hf hL hBL hx2 hxL hxB l)
  obtain ⟨hfz, hzz⟩ := decomp_orthonormal hf x
  set z := x - ∑ l, inner ℂ (f l) x • f l with hz
  have hxz : x = α 0 • f 0 + α 1 • f 1 + z := by rw [hz, Fin.sum_univ_two]; abel
  rw [Fin.sum_univ_two, hx2] at hzz
  have hpair := bTwo_pair hf hL hBL hx2 hxL hxB (h := 0) (j := 1) (by simp)
  simp only at hpair
  have h01 : (0 : Fin 2) ≠ 1 := by simp
  -- `B_3^{(2)}` from `x = α_j f j + y`, `|y|² = |α_j|²`.
  have hB3 : ∀ j : Fin 2, ∀ y : V, (∀ i, inner ℂ (f i) y = 0) →
      inner ℂ y y = ((‖α j‖ ^ 2 : ℝ) : ℂ) → ℂ ∙ (α j • f j + y) ∈ L → False := fun j y hfy hy hL' =>
    hmax (hasBLines_succ_of_root le_rfl hf hL.2.1 hBL (h0 j) hfy hy hL')
  have hsq2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  -- The reflection of `√2 f j` in `x`.
  have hrefl : ∀ j : Fin 2, ℂ ∙ (f j - starRingEnd ℂ (α j) • x) ∈ L := fun j => by
    have hw : inner ℂ x x = (2 : ℂ) := hx2
    have := span_reflect_mem hL.2.1 hw hxL (span_smul_mem hs0 (hBL (span_mem_bLines f 2 j)))
    rw [inner_smul_right, ← inner_conj_symm, show inner ℂ (f j) x = α j from rfl] at this
    rwa [show ((√2 : ℝ) : ℂ) • f j - (((√2 : ℝ) : ℂ) * starRingEnd ℂ (α j)) • x =
      ((√2 : ℝ) : ℂ) • (f j - starRingEnd ℂ (α j) • x) by module,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0)] at this
  have hzz' : inner ℂ z z = 2 - ((‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 : ℝ) : ℂ) := hzz
  -- `|α j|² = 1`, `|α k|² = ½` gives `B_3^{(2)}`.
  have hone : ∀ j k : Fin 2, x = α j • f j + α k • f k + z →
      ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 = ‖α j‖ ^ 2 + ‖α k‖ ^ 2 → ‖α j‖ ^ 2 = 1 → ‖α k‖ ^ 2 = 1 / 2 →
      False := by
    intro j k hxjk hsum hj hk
    have hαj : α j * starRingEnd ℂ (α j) = 1 := by
      rw [mul_comm, conj_mul_self_of_norm_sq hj]; simp
    have key : (-α j) • (f j - starRingEnd ℂ (α j) • x) = α k • f k + z := by
      rw [hxjk]
      linear_combination (norm := module) hαj • (α j • f j + α k • f k + z)
    have hl := span_smul_mem (neg_ne_zero.mpr (h0 j)) (hrefl j)
    rw [key] at hl
    refine hB3 k z hfz ?_ hl
    rw [hzz', hsum, hj, hk]; push_cast; ring
  rcases ha 0 with ha0 | ha0 <;> rcases ha 1 with ha1 | ha1
  · -- `(½, ½)`: real or imaginary ratio.
    exfalso
    rw [ha0, ha1] at hpair
    have hreal : ∀ sg : ℂ, (sg = 1 ∨ sg = -1) → α 1 = sg * α 0 → False := by
      intro sg hsg hr'
      have hsg2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
      have hcs : starRingEnd ℂ sg = sg := by rcases hsg with rfl | rfl <;> simp
      set c : ℂ := ((√2 : ℝ) : ℂ)⁻¹ with hc
      have hcc : starRingEnd ℂ c * c = 1 / 2 := sqrt_two_inv_sq
      have hc0 : c ≠ 0 := by simp [hc]
      have hsc : ((√2 : ℝ) : ℂ) * c = 1 := by rw [hc, mul_inv_cancel₀ hs0]
      set e : Fin 2 → V := ![c • (f 0 + sg • f 1), c • (f 0 + (-sg) • f 1)] with he
      have he0 : e 0 = c • (f 0 + sg • f 1) := rfl
      have he1 : e 1 = c • (f 0 + (-sg) • f 1) := rfl
      have G : ∀ a b : ℂ, inner ℂ (c • (f 0 + a • f 1)) (c • (f 0 + b • f 1)) =
          (1 / 2) * (1 + starRingEnd ℂ a * b) := by
        intro a b
        rw [inner_smul_left, inner_smul_right, ← mul_assoc, hcc]
        congr 1
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee, h01,
          Ne.symm h01, ite_true, ite_false]; ring
      have heo : Orthonormal ℂ e := by
        rw [orthonormal_iff_ite]
        intro a b
        fin_cases a <;> fin_cases b
        · show inner ℂ (e 0) (e 0) = 1; rw [he0, G, hcs, hsg2]; norm_num
        · show inner ℂ (e 0) (e 1) = 0; rw [he0, he1, G, hcs, mul_neg, hsg2]; norm_num
        · show inner ℂ (e 1) (e 0) = 0; rw [he0, he1, G, map_neg, hcs, neg_mul, hsg2]; norm_num
        · show inner ℂ (e 1) (e 1) = 1; rw [he1, G, map_neg, hcs, neg_mul_neg, hsg2]; norm_num
      have hBe : bLines e 2 ⊆ L := by
        have hD : ∀ t : ℂ, t = 1 ∨ t = -1 → ℂ ∙ (f 0 - t • f 1) ∈ L := fun t ht =>
          hBL (Or.inl ⟨0, 1, h01, t, by rcases ht with rfl | rfl <;> norm_num, rfl⟩)
        have hf0 : ℂ ∙ f 0 ∈ L := hBL (span_mem_bLines f 2 0)
        have hf1 : ℂ ∙ f 1 ∈ L := hBL (span_mem_bLines f 2 1)
        have hm : ∀ v : V, ∀ t : ℂ, t ≠ 0 → ℂ ∙ v ∈ L → ℂ ∙ (t • v) ∈ L := fun v t ht hv =>
          span_smul_mem ht hv
        have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
        have l00 : ℂ ∙ e 0 ∈ L := by
          rw [he0, show f 0 + sg • f 1 = f 0 - (-sg) • f 1 by module]
          exact hm _ _ hc0 (hD _ (by rcases hsg with rfl | rfl <;> simp))
        have l11 : ℂ ∙ e 1 ∈ L := by
          rw [he1, show f 0 + (-sg) • f 1 = f 0 - sg • f 1 by module]
          exact hm _ _ hc0 (hD _ hsg)
        have lm : ℂ ∙ (e 0 - (1 : ℂ) • e 1) ∈ L := by
          rw [show e 0 - (1 : ℂ) • e 1 = (2 * c * sg) • f 1 by rw [he0, he1]; module]
          exact hm _ _ (by simp [hc0, hsg0]) hf1
        have lp : ℂ ∙ (e 0 - (-1 : ℂ) • e 1) ∈ L := by
          rw [show e 0 - (-1 : ℂ) • e 1 = (2 * c) • f 0 by rw [he0, he1]; module]
          exact hm _ _ (by simp [hc0]) hf0
        rintro _ (⟨a, b, hab, η, hη, rfl⟩ | ⟨a, rfl⟩)
        · have hη' : η = 1 ∨ η = -1 := by
            have : (η - 1) * (η + 1) = 0 := by linear_combination hη
            rcases mul_eq_zero.mp this with h | h
            · left; linear_combination h
            · right; linear_combination h
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · rcases hη' with rfl | rfl
            · exact lm
            · exact lp
          · show ℂ ∙ (e 1 - η • e 0) ∈ L
            have hη0 : η ≠ 0 := by rcases hη' with rfl | rfl <;> norm_num
            rw [span_sub_smul_comm hη0]
            rcases hη' with rfl | rfl
            · simpa using lm
            · simpa using lp
          · exact absurd rfl hab
        · fin_cases a
          · exact l00
          · exact l11
      have hez : ∀ i, inner ℂ (e i) z = 0 := fun i => by
        fin_cases i
        · show inner ℂ (e 0) z = 0
          rw [he0, inner_smul_left, inner_add_left, inner_smul_left, hfz, hfz]; ring
        · show inner ℂ (e 1) z = 0
          rw [he1, inner_smul_left, inner_add_left, inner_smul_left, hfz, hfz]; ring
      have hα0' : ((√2 : ℝ) : ℂ) * α 0 ≠ 0 := mul_ne_zero hs0 (h0 0)
      refine hmax (hasBLines_succ_of_root le_rfl heo hL.2.1 hBe (j := 0) hα0' hez ?_ ?_)
      · rw [hzz', ha0, ha1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt (by norm_num), ha0]
        norm_num
      · have heq : (((√2 : ℝ) : ℂ) * α 0) • e 0 + z = x := by
          rw [he0, hxz, hr']
          linear_combination (norm := module) hsc • (α 0 • (f 0 + sg • f 1))
        rw [heq]; exact hxL
    rcases half_pair ha0 ha1 hpair.1 hpair.2 with hr | hr | hr | hr
    · exact hreal 1 (Or.inl rfl) (by linear_combination hr)
    · exact hreal (-1) (Or.inr rfl) (by linear_combination hr)
    · exact h3 (hasDLines_four_three_of_complex_pair hf hL hBL hx2 hxL h01 (Or.inl rfl)
        (h0 0) hr (by rw [ha0, ha1]; norm_num))
    · exact h3 (hasDLines_four_three_of_complex_pair hf hL hBL hx2 hxL h01 (Or.inr rfl)
        (h0 0) hr (by rw [ha0, ha1]; norm_num))
  · exact (hone 1 0 (by rw [hxz]; abel) (by ring) ha1 ha0).elim
  · exact (hone 0 1 hxz rfl ha0 ha1).elim
  · -- `(1, 1)`: `x = α 0 (f 0 + w f 1)` with `w = ±i`.
    rw [ha0, ha1] at hpair
    set w := starRingEnd ℂ (α 0) * α 1 with hw
    have hP : w.re = 0 := by
      rcases hpair with ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> linarith
    have hww : w.re ^ 2 + w.im ^ 2 = 1 := by
      rw [← sq_norm_eq, hw, norm_mul, Complex.norm_conj, mul_pow, ha0, ha1]; norm_num
    have hz0 : z = 0 := inner_self_eq_zero.mp (by rw [hzz', ha0, ha1]; norm_num)
    have hα0 : starRingEnd ℂ (α 0) * α 0 = 1 := by rw [conj_mul_self_of_norm_sq ha0]; simp
    have hα1 : α 1 = w * α 0 := by
      rw [hw]; linear_combination (-(α 1)) * hα0
    have hw4 : (-w) ^ 4 = 1 := by
      have hi : w.im = 1 ∨ w.im = -1 := by
        have : (w.im - 1) * (w.im + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hi with hi | hi
      · rw [show w = Complex.I by apply Complex.ext <;> simp [hP, hi]]
        rw [neg_pow, Complex.I_pow_four]; norm_num
      · rw [show w = -Complex.I by apply Complex.ext <;> simp [hP, hi]]
        rw [neg_neg, Complex.I_pow_four]
    have hx' : x = α 0 • (f 0 - (-w) • f 1) := by
      rw [hxz, hz0, hα1]; module
    rw [hx', Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (h0 0))]
    exact ⟨0, 1, h01, -w, hw4, rfl⟩

/-- The complex numbers with `|β|² = ½` and `Re β = ±¼` are `±λ/2, ±λ̄/2`. -/
theorem eq_lam_of_norm {β : ℂ} (hβ : ‖β‖ ^ 2 = 1 / 2) (hre : β.re = 1 / 4 ∨ β.re = -1 / 4) :
    β = lam / 2 ∨ β = -lam / 2 ∨ β = starRingEnd ℂ lam / 2 ∨ β = -(starRingEnd ℂ lam) / 2 := by
  rw [sq_norm_eq] at hβ
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have him : β.im = √7 / 4 ∨ β.im = -(√7 / 4) := by
    have : (β.im - √7 / 4) * (β.im + √7 / 4) = 0 := by
      rcases hre with h | h <;> rw [h] at hβ <;> nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hre with hr | hr <;> rcases him with hi | hi
  · right; left; apply Complex.ext <;> simp [lam, hr, hi] <;> ring
  · right; right; right; apply Complex.ext <;> simp [lam, hr, hi] <;> ring
  · right; right; left; apply Complex.ext <;> simp [lam, hr, hi] <;> ring
  · left; apply Complex.ext <;> simp [lam, hr, hi] <;> ring

/-- [LT, Theorem 7.36 and Lemma 7.34] For `B_3^{(2)}` maximal in a `4`-system without
`D_3^{(4)}`, a further root with all coordinates nonzero spans a line
`⟨(μ/2)(s f a + t f b) + f c⟩` with `μ = λ` or `μ = λ̄` and signs `s, t`. -/
theorem bTwo_three {f : Fin 3 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hBL : bLines f 2 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ))
    (hxL : ℂ ∙ x ∈ L) (hxB : ℂ ∙ x ∉ bLines f 2) (h0 : ∀ s, inner ℂ (f s) x ≠ 0)
    (h3 : ¬ HasDLines 4 L 3) (hmax : ¬ HasBLines 2 L 4) :
    ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧ ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ s t : ℂ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        ℂ ∙ x = ℂ ∙ ((μ / 2) • (s • f a + t • f b) + f c) := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  set α := fun l => inner ℂ (f l) x with hα
  have ha : ∀ l, ‖α l‖ ^ 2 = 1 / 2 ∨ ‖α l‖ ^ 2 = 1 := fun l =>
    norm_sq_pos_cases (h0 l) (bTwo_coord hf hL hBL hx2 hxL hxB l)
  obtain ⟨hfz, hzz⟩ := decomp_orthonormal hf x
  set z := x - ∑ l, inner ℂ (f l) x • f l with hz
  have hxz : x = α 0 • f 0 + α 1 • f 1 + α 2 • f 2 + z := by rw [hz, Fin.sum_univ_three]; abel
  rw [Fin.sum_univ_three, hx2] at hzz
  have hzr : 0 ≤ (inner ℂ z z).re := inner_self_nonneg (𝕜 := ℂ)
  rw [hzz] at hzr
  simp only [Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re] at hzr
  -- Half-half pairs have a real ratio.
  have hreal : ∀ {h j : Fin 3}, h ≠ j → ‖α h‖ ^ 2 = 1 / 2 → ‖α j‖ ^ 2 = 1 / 2 →
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ α j = s * α h := by
    intro h j hhj hh hj
    have hp := bTwo_pair hf hL hBL hx2 hxL hxB hhj
    simp only at hp
    rw [show ‖inner ℂ (f h) x‖ ^ 2 = 1 / 2 from hh, show ‖inner ℂ (f j) x‖ ^ 2 = 1 / 2 from hj]
      at hp
    rcases half_pair hh hj hp.1 hp.2 with hr | hr | hr | hr
    · exact ⟨1, Or.inl rfl, by linear_combination hr⟩
    · exact ⟨-1, Or.inr rfl, by linear_combination hr⟩
    · exact absurd (hasDLines_four_three_of_complex_pair hf hL hBL hx2 hxL hhj (Or.inl rfl)
        (h0 h) hr (by rw [hh, hj]; norm_num)) h3
    · exact absurd (hasDLines_four_three_of_complex_pair hf hL hBL hx2 hxL hhj (Or.inr rfl)
        (h0 h) hr (by rw [hh, hj]; norm_num)) h3
  -- One coordinate of absolute value `1`: the `J_3` lines.
  have hJ : ∀ c a b : Fin 3, a ≠ b → a ≠ c → b ≠ c → ‖α c‖ ^ 2 = 1 → ‖α a‖ ^ 2 = 1 / 2 →
      ‖α b‖ ^ 2 = 1 / 2 → x = α a • f a + α b • f b + α c • f c + z →
      ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 + ‖α 2‖ ^ 2 = 2 →
      ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧ ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∃ s t : ℂ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
          ℂ ∙ x = ℂ ∙ ((μ / 2) • (s • f a + t • f b) + f c) := by
    intro c a b hab hac hbc hc ha' hb' hxabc hsum
    have hz0 : z = 0 := inner_self_eq_zero.mp (by
      rw [hzz, show ‖inner ℂ (f 0) x‖ ^ 2 + ‖inner ℂ (f 1) x‖ ^ 2 + ‖inner ℂ (f 2) x‖ ^ 2 = 2
        from hsum]; norm_num)
    obtain ⟨sg, hsg, hab'⟩ := hreal hab ha' hb'
    have hp := bTwo_pair hf hL hBL hx2 hxL hxB (Ne.symm hac)
    simp only at hp
    rw [show ‖inner ℂ (f c) x‖ ^ 2 = 1 from hc, show ‖inner ℂ (f a) x‖ ^ 2 = 1 / 2 from ha']
      at hp
    set β := starRingEnd ℂ (α c) * α a with hβ
    have hP : β.re = 1 / 4 ∨ β.re = -1 / 4 := by
      rcases hp with ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;>
        first | (left; linarith) | (right; linarith)
    have hβn : ‖β‖ ^ 2 = 1 / 2 := by
      rw [hβ, norm_mul, Complex.norm_conj, mul_pow, hc, ha']; norm_num
    have hcc : starRingEnd ℂ (α c) * α c = 1 := by rw [conj_mul_self_of_norm_sq hc]; simp
    have hc0 : starRingEnd ℂ (α c) ≠ 0 := by simpa using h0 c
    have hx' : starRingEnd ℂ (α c) • x = β • f a + (sg * β) • f b + f c := by
      rw [hxabc, hz0, hab', hβ]
      linear_combination (norm := module) hcc • f c
    rcases eq_lam_of_norm hβn hP with hb | hb | hb | hb
    · refine ⟨lam, Or.inl rfl, a, b, c, hab, hac, hbc, 1, sg, Or.inl rfl, hsg, ?_⟩
      rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc0), hx', hb]; congr 2; module
    · refine ⟨lam, Or.inl rfl, a, b, c, hab, hac, hbc, -1, -sg, Or.inr rfl,
        by rcases hsg with rfl | rfl <;> norm_num, ?_⟩
      rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc0), hx', hb]; congr 2; module
    · refine ⟨starRingEnd ℂ lam, Or.inr rfl, a, b, c, hab, hac, hbc, 1, sg, Or.inl rfl, hsg, ?_⟩
      rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc0), hx', hb]; congr 2; module
    · refine ⟨starRingEnd ℂ lam, Or.inr rfl, a, b, c, hab, hac, hbc, -1, -sg, Or.inr rfl,
        by rcases hsg with rfl | rfl <;> norm_num, ?_⟩
      rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc0), hx', hb]; congr 2; module
  rcases ha 0 with h0' | h0' <;> rcases ha 1 with h1' | h1' <;> rcases ha 2 with h2' | h2'
  · -- All `½`: `B_4^{(2)}`.
    exfalso
    obtain ⟨s1, hs1, h10⟩ := hreal (h := 0) (j := 1) (by simp) h0' h1'
    obtain ⟨s2, hs2, h20⟩ := hreal (h := 0) (j := 2) (by simp) h0' h2'
    have hs1c : starRingEnd ℂ s1 = s1 := by rcases hs1 with rfl | rfl <;> simp
    have hs11 : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hα0 : starRingEnd ℂ (α 0) * α 0 = 1 / 2 := by
      rw [conj_mul_self_of_norm_sq h0']; push_cast; ring
    have haL : ℂ ∙ (f 0 - (-s1) • f 1) ∈ L :=
      hBL (Or.inl ⟨0, 1, by simp, -s1, by rcases hs1 with rfl | rfl <;> norm_num, rfl⟩)
    have hxa : inner ℂ x (f 0 - (-s1) • f 1) = 2 * starRingEnd ℂ (α 0) := by
      rw [inner_sub_right, inner_smul_right, ← inner_conj_symm x (f 0),
        ← inner_conj_symm x (f 1)]
      show starRingEnd ℂ (α 0) - -s1 * starRingEnd ℂ (α 1) = _
      rw [h10, map_mul, hs1c]; linear_combination (starRingEnd ℂ (α 0)) * hs11
    have hr := span_reflect_mem hL.2.1 hx2 hxL haL
    rw [hxa] at hr
    have hneg := span_smul_mem (neg_ne_zero.mpr one_ne_zero) hr
    rw [show (-1 : ℂ) • (f 0 - (-s1) • f 1 - (2 * starRingEnd ℂ (α 0)) • x) =
        s2 • f 2 + (2 * starRingEnd ℂ (α 0)) • z by
      rw [hxz, h10, h20]
      linear_combination (norm := module) hα0 • ((2 : ℂ) • (f 0 + s1 • f 1 + s2 • f 2))] at hneg
    refine hmax (hasBLines_succ_of_root (by norm_num) hf hL.2.1 hBL
      (show s2 ≠ 0 by rcases hs2 with rfl | rfl <;> norm_num) (fun i => ?_) ?_ hneg)
    · simp [inner_smul_right, hfz]
    · have hs3 : ‖inner ℂ (f 0) x‖ ^ 2 + ‖inner ℂ (f 1) x‖ ^ 2 + ‖inner ℂ (f 2) x‖ ^ 2 =
          3 / 2 := by
        show ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 + ‖α 2‖ ^ 2 = 3 / 2
        rw [h0', h1', h2']; norm_num
      rw [inner_smul_left, inner_smul_right, hzz, hs3, map_mul, map_ofNat, Complex.conj_conj]
      have : ‖s2‖ = 1 := by rcases hs2 with rfl | rfl <;> simp
      rw [this]
      push_cast
      linear_combination 2 * hα0
  · exact hJ 2 0 1 (by simp) (by simp) (by simp) h2' h0' h1' hxz
      (by rw [h0', h1', h2']; norm_num)
  · exact hJ 1 0 2 (by simp) (by simp) (by simp) h1' h0' h2' (by rw [hxz]; abel)
      (by rw [h0', h1', h2']; norm_num)
  · exfalso; linarith
  · exact hJ 0 1 2 (by simp) (by simp) (by simp) h0' h1' h2' (by rw [hxz]; abel)
      (by rw [h0', h1', h2']; norm_num)
  all_goals exfalso; linarith

/-- [LT, Theorem 7.36 and Lemma 7.35] For `B_4^{(2)}` in a `4`-system without `D_3^{(4)}`, a
further root with all coordinates nonzero spans a line `⟨∑ σ i f i⟩` with signs `σ i = ±1`. -/
theorem bTwo_four {f : Fin 4 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hBL : bLines f 2 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ))
    (hxL : ℂ ∙ x ∈ L) (hxB : ℂ ∙ x ∉ bLines f 2) (h0 : ∀ s, inner ℂ (f s) x ≠ 0)
    (h3 : ¬ HasDLines 4 L 3) :
    ∃ σ : Fin 4 → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ℂ ∙ x = ℂ ∙ patternVec f σ := by
  set α := fun l => inner ℂ (f l) x with hα
  have ha : ∀ l, ‖α l‖ ^ 2 = 1 / 2 ∨ ‖α l‖ ^ 2 = 1 := fun l =>
    norm_sq_pos_cases (h0 l) (bTwo_coord hf hL hBL hx2 hxL hxB l)
  obtain ⟨hfz, hzz⟩ := decomp_orthonormal hf x
  set z := x - ∑ l, inner ℂ (f l) x • f l with hz
  have hxx : ‖x‖ ^ 2 = 2 := norm_sq_of_inner_self (r := 2) (by rw [hx2]; simp)
  have hB := hf.sum_inner_products_le (s := Finset.univ) x
  rw [hxx] at hB
  have hhalf : ∀ l, ‖α l‖ ^ 2 = 1 / 2 := by
    intro l
    rcases ha l with h | h
    · exact h
    · exfalso
      have hge : ∀ k, 1 / 2 ≤ ‖α k‖ ^ 2 := fun k => by
        rcases ha k with h' | h' <;> rw [h']; norm_num
      have hle : ∑ k ∈ Finset.univ.erase l, (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.univ.erase l, ‖α k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => hge k
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hle
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hB
      change ‖α l‖ ^ 2 + ∑ k ∈ Finset.univ.erase l, ‖α k‖ ^ 2 ≤ 2 at hB
      have hle' : (3 / 2 : ℝ) ≤ ∑ k ∈ Finset.univ.erase l, ‖α k‖ ^ 2 := by
        convert hle using 1; norm_num
      linarith
  have hreal : ∀ j : Fin 4, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ α j = s * α 0 := by
    intro j
    by_cases hj : j = 0
    · exact ⟨1, Or.inl rfl, by rw [hj, one_mul]⟩
    have hp := bTwo_pair hf hL hBL hx2 hxL hxB (Ne.symm hj)
    simp only at hp
    rw [show ‖inner ℂ (f 0) x‖ ^ 2 = 1 / 2 from hhalf 0,
      show ‖inner ℂ (f j) x‖ ^ 2 = 1 / 2 from hhalf j] at hp
    rcases half_pair (hhalf 0) (hhalf j) hp.1 hp.2 with hr | hr | hr | hr
    · exact ⟨1, Or.inl rfl, by linear_combination hr⟩
    · exact ⟨-1, Or.inr rfl, by linear_combination hr⟩
    · exact absurd (hasDLines_four_three_of_complex_pair hf hL hBL hx2 hxL (Ne.symm hj)
        (Or.inl rfl) (h0 0) hr (by rw [hhalf 0, hhalf j]; norm_num)) h3
    · exact absurd (hasDLines_four_three_of_complex_pair hf hL hBL hx2 hxL (Ne.symm hj)
        (Or.inr rfl) (h0 0) hr (by rw [hhalf 0, hhalf j]; norm_num)) h3
  choose σ hσ hασ using hreal
  have hz0 : z = 0 := inner_self_eq_zero.mp (by
    rw [hzz, hx2, Fin.sum_univ_four]
    simp only [show ∀ l, ‖inner ℂ (f l) x‖ ^ 2 = 1 / 2 from hhalf]; norm_num)
  refine ⟨σ, hσ, ?_⟩
  have hx' : x = α 0 • patternVec f σ := by
    have : x = ∑ l, α l • f l := by rw [← sub_eq_zero, ← hz, hz0]
    rw [this, patternVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hασ l, smul_smul, mul_comm]
  rw [hx', Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (h0 0))]

/-- For `n ≥ 5`, no root of a `4`-system containing `B_n^{(2)}` has all coordinates nonzero. -/
theorem bTwo_large {m : ℕ} (hm : 5 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) (hBL : bLines f 2 ⊆ L) {x : V}
    (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) (hxB : ℂ ∙ x ∉ bLines f 2)
    (h0 : ∀ s, inner ℂ (f s) x ≠ 0) : False := by
  have hxx : ‖x‖ ^ 2 = 2 := norm_sq_of_inner_self (r := 2) (by rw [hx2]; simp)
  have hB := hf.sum_inner_products_le (s := Finset.univ) x
  rw [hxx] at hB
  have hge : ∀ l, 1 / 2 ≤ ‖inner ℂ (f l) x‖ ^ 2 := fun l => by
    rcases norm_sq_pos_cases (h0 l) (bTwo_coord hf hL hBL hx2 hxL hxB l) with h | h <;>
      rw [h]; norm_num
  have : ∑ l : Fin m, (1 / 2 : ℝ) ≤ ∑ l, ‖inner ℂ (f l) x‖ ^ 2 :=
    Finset.sum_le_sum fun l _ => hge l
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end BTwoCases

section BTwoLines

omit [FiniteDimensional ℂ V] in
/-- In an indecomposable line system, if every line not orthogonal to all `f i` lies in the span
of the `f i` and some line is not orthogonal to all `f i`, then no line is orthogonal to all
`f i`. -/
theorem not_forall_isOrtho {ι : Type*} {f : ι → V} {L : Set (Submodule ℂ V)}
    (hind : ¬ IsDecomposable L)
    (hspan : ∀ ℓ ∈ L, (¬ ∀ i, ℓ ⟂ ℂ ∙ f i) → ℓ ≤ span ℂ (Set.range f))
    (hne : ∃ ℓ ∈ L, ¬ ∀ i, ℓ ⟂ ℂ ∙ f i) : ∀ ℓ ∈ L, ¬ ∀ i, ℓ ⟂ ℂ ∙ f i := by
  intro ℓ hℓL hℓ
  obtain ⟨ℓ₀, hℓ₀L, hℓ₀⟩ := hne
  refine hind ⟨{ℓ' ∈ L | ¬ ∀ i, ℓ' ⟂ ℂ ∙ f i}, {ℓ' ∈ L | ∀ i, ℓ' ⟂ ℂ ∙ f i}, ?_, ?_,
    ⟨ℓ₀, hℓ₀L, hℓ₀⟩, ⟨ℓ, hℓL, hℓ⟩, ?_⟩
  · ext ℓ'; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  · rw [Set.disjoint_left]; rintro ℓ' ⟨-, h1⟩ ⟨-, h2⟩; exact h1 h2
  · rintro a ⟨haL, ha⟩ b ⟨-, hb⟩
    refine Submodule.IsOrtho.mono_left (hspan a haL ha) ?_
    rw [Submodule.span_range_eq_iSup]
    exact (Submodule.isOrtho_iSup_left).mpr fun i => (hb i).symm

omit [FiniteDimensional ℂ V] in
theorem inner_ne_zero_of_not_isOrtho {f : V} {x : V} (h : ¬ ℂ ∙ x ⟂ ℂ ∙ f) :
    inner ℂ f x ≠ 0 := by
  intro h0
  apply h
  rw [Submodule.isOrtho_span]
  intro u hu v hv
  rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, ← inner_conj_symm, h0, map_zero]

omit [FiniteDimensional ℂ V] in
theorem hasDLines_restrict {k m : ℕ} (hm : 3 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hD : dLines f k ⊆ L) : HasDLines k L 3 := by
  refine ⟨fun i => f (Fin.castLE hm i), hf.comp _ (Fin.castLE_injective hm), ?_⟩
  rintro _ ⟨a, b, hab, ζ, hζ, rfl⟩
  exact hD ⟨_, _, fun h => hab (Fin.castLE_injective hm h), ζ, hζ, rfl⟩

/-- [LT, Lemma 7.33] A root of a `4`-system with `B_m^{(2)}` maximal and no `D_3^{(4)}`, with a
vanishing and a nonvanishing coordinate, lies on a line of `B_m^{(2)}`, or `m = 2` and it lies on
a line of `D_2^{(4)}`. -/
theorem bTwo_zero_coord {m : ℕ} (hm : 2 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) (hBL : bLines f 2 ⊆ L)
    (h3 : ¬ HasDLines 4 L 3) (hmax : ¬ HasBLines 2 L (m + 1)) {x : V}
    (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) (hxB : ℂ ∙ x ∉ bLines f 2) {s j : Fin m}
    (hs : inner ℂ (f s) x = 0) (hj : inner ℂ (f j) x ≠ 0) : m = 2 ∧ ℂ ∙ x ∈ dLines f 4 := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hsj : s ≠ j := fun h => hj (h ▸ hs)
  have hxD : ℂ ∙ x ∉ dLines f 2 := fun h => hxB (Or.inl h)
  have hSL : dLines f 2 ∪ {ℂ ∙ x} ⊆ L :=
    Set.union_subset ((dLines_subset_bLines f 2).trans hBL) (Set.singleton_subset_iff.mpr hxL)
  -- The star-closure of `D_m^{(2)}` and `x` is indecomposable.
  have hind : ¬ IsDecomposable (starClosure L (dLines f 2 ∪ {ℂ ∙ x})) := by
    refine not_isDecomposable_starClosure hL.2.1 hSL ?_
    by_cases hm3 : 3 ≤ m
    · rw [Set.union_singleton]
      obtain ⟨a, ha, hax⟩ := exists_dLines_two_not_isOrtho hm hj
      exact not_isDecomposable_insert (not_isDecomposable_dLines hf (by simpa using hm3)
        (by norm_num)) hxD ha hax
    · -- `m = 2`: every line of `D_2^{(2)}` meets `x`.
      have hm2 : m = 2 := by omega
      have hin : ∀ ℓ ∈ dLines f 2, ¬ ℓ ⟂ ℂ ∙ x := by
        rintro _ ⟨a, b, hab, η, hη, rfl⟩
        apply not_isOrtho_span
        have hη' : η = 1 ∨ η = -1 := by
          have : (η - 1) * (η + 1) = 0 := by linear_combination hη
          rcases mul_eq_zero.mp this with h | h
          · left; linear_combination h
          · right; linear_combination h
        rw [inner_sub_left, inner_smul_left]
        subst hm2
        have hab' : ∀ u v : Fin 2, u ≠ v → (u = s ∧ v = j) ∨ (u = j ∧ v = s) := by
          intro u v huv; fin_cases u <;> fin_cases v <;> fin_cases s <;> fin_cases j <;>
            simp_all
        rcases hab' a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hs]; rcases hη' with rfl | rfl <;> simp [hj]
        · rw [hs]; simpa using hj
      have hxx : ¬ ℂ ∙ x ⟂ ℂ ∙ x := not_isOrtho_span (by rw [hx2]; norm_num)
      apply not_isDecomposable_of_connected
      rintro ℓ (hℓ | rfl) ℓ' (hℓ' | rfl)
      · exact ⟨ℂ ∙ x, Or.inr rfl, hin ℓ hℓ, fun h => hin ℓ' hℓ' h.symm⟩
      · exact ⟨ℂ ∙ x, Or.inr rfl, hin ℓ hℓ, hxx⟩
      · exact ⟨ℂ ∙ x, Or.inr rfl, hxx, fun h => hin ℓ' hℓ' h.symm⟩
      · exact ⟨ℂ ∙ x, Or.inr rfl, hxx, hxx⟩
  rcases dLines_extension_of_inner_eq_zero hf ⟨s, j, hsj⟩ (k := 2) (m := 4) le_rfl (by norm_num)
    (by norm_num) hL ((dLines_subset_bLines f 2).trans hBL) hx2 hxL hxD hind hs with
    ⟨j', hxj, -⟩ | ⟨j', g, hg, hfg, hxg⟩ | ⟨-, -, h', j', hhj', hxi⟩
  · exact absurd (hxj ▸ span_mem_bLines f 2 j') hxB
  · exfalso
    apply hmax
    simpa using hasBLines_of (orthonormal_extendFamily hf hg hfg)
      (bLines_extendFamily_subset hf ⟨s, j, hsj⟩ hL.2.1 hBL hg hfg (hxg ▸ hxL))
  · by_cases hm3 : 3 ≤ m
    · exfalso
      apply h3
      have hD4 : dLines f 4 ⊆ L := by
        rcases hxi with hxi | hxi
        · exact dLines_four_subset_of_bTwo hf hL.2.1 hBL hhj' (Or.inl rfl) (hxi ▸ hxL)
        · refine dLines_four_subset_of_bTwo hf hL.2.1 hBL hhj' (Or.inr rfl) ?_
          rw [neg_smul, sub_neg_eq_add, ← hxi]; exact hxL
      exact hasDLines_restrict hm3 hf hD4
    · refine ⟨by omega, ?_⟩
      rcases hxi with hxi | hxi
      · rw [hxi]; exact ⟨h', j', hhj', Complex.I, Complex.I_pow_four, rfl⟩
      · rw [hxi]
        exact ⟨h', j', hhj', -Complex.I, by rw [neg_pow, Complex.I_pow_four]; norm_num,
          by rw [neg_smul, sub_neg_eq_add]⟩

end BTwoLines

section BTwoModels

/-- The model of `F_4`: `B_4^{(2)}` and the lines `⟨∑ σ i f i⟩` with signs `σ i = ±1`. -/
def f4Model (f : Fin 4 → V) : Set (Submodule ℂ V) :=
  bLines f 2 ∪ {ℓ | ∃ σ : Fin 4 → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ℓ = ℂ ∙ patternVec f σ}

omit [FiniteDimensional ℂ V] in
theorem bLines_le_span {ι : Type*} {f : ι → V} {k : ℕ} {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ bLines f k) : ℓ ≤ span ℂ (Set.range f) := by
  rcases hℓ with ⟨h, j, -, ζ, -, rfl⟩ | ⟨j, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact sub_mem (subset_span ⟨h, rfl⟩) (smul_mem _ _ (subset_span ⟨j, rfl⟩))
  · rw [Submodule.span_singleton_le_iff_mem]; exact subset_span ⟨j, rfl⟩

omit [FiniteDimensional ℂ V] in
theorem patternVec_le_span {ι : Type*} [Fintype ι] {f : ι → V} (ζ : ι → ℂ) :
    ℂ ∙ patternVec f ζ ≤ span ℂ (Set.range f) := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

omit [FiniteDimensional ℂ V] in
/-- The lines of an indecomposable system containing `B_m^{(2)}`: if those with a nonzero
coordinate lie in `B_m^{(2)}` or satisfy `E`, with `E` inside the span, then all do. -/
theorem lines_of_step {m : ℕ} (hm : 2 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hind : ¬ IsDecomposable L) (hBL : bLines f 2 ⊆ L)
    {E : Submodule ℂ V → Prop} (hE : ∀ ℓ, E ℓ → ℓ ≤ span ℂ (Set.range f))
    (hstep : ∀ ℓ ∈ L, (¬ ∀ i, ℓ ⟂ ℂ ∙ f i) → ℓ ∈ bLines f 2 ∨ E ℓ) :
    ∀ ℓ ∈ L, ℓ ∈ bLines f 2 ∨ E ℓ := by
  have hne : ∃ ℓ ∈ L, ¬ ∀ i, ℓ ⟂ ℂ ∙ f i := by
    refine ⟨ℂ ∙ f ⟨0, by omega⟩, hBL (span_mem_bLines f 2 _), fun h => ?_⟩
    have := h ⟨0, by omega⟩
    rw [Submodule.isOrtho_span] at this
    have := this rfl rfl
    rw [inner_self_eq_norm_sq_to_K, hf.1] at this; simp at this
  have hall := not_forall_isOrtho hind (fun ℓ hℓ hn => by
    rcases hstep ℓ hℓ hn with h | h
    · exact bLines_le_span h
    · exact hE ℓ h) hne
  exact fun ℓ hℓ => hstep ℓ hℓ (hall ℓ hℓ)

/-- With `B_n^{(2)}`, the lines of a pattern differ from each other by sign changes. -/
theorem patternVec_flip_mem' {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}
    (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N) {j : ι}
    (hjN : ℂ ∙ f j ∈ N) {ζ τ : ι → ℂ} (hζN : ℂ ∙ patternVec f ζ ∈ N) (hτj : τ j = -ζ j)
    (hτ : ∀ l, l ≠ j → τ l = ζ l) : ℂ ∙ patternVec f τ ∈ N := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hw : inner ℂ (((√2 : ℝ) : ℂ) • f j) (((√2 : ℝ) : ℂ) • f j) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 j]; simp [h2]
  have hr := span_reflect_mem hN hw (span_smul_mem hs0 hjN) hζN
  have hin : inner ℂ (((√2 : ℝ) : ℂ) • f j) (patternVec f ζ) = ((√2 : ℝ) : ℂ) * ζ j := by
    rw [inner_smul_left, inner_f_patternVec hf, Complex.conj_ofReal]
  rw [hin] at hr
  have heq : patternVec f ζ - (((√2 : ℝ) : ℂ) * ζ j) • (((√2 : ℝ) : ℂ) • f j) =
      patternVec f τ := by
    have : patternVec f τ = patternVec f ζ + (τ j - ζ j) • f j := by
      have hs : patternVec f τ = patternVec f ζ + ∑ i, (τ i - ζ i) • f i := by
        simp only [patternVec, sub_smul, Finset.sum_sub_distrib]; abel
      rw [hs, Fintype.sum_eq_single j fun l hl => by rw [hτ l hl, sub_self, zero_smul]]
    rw [this, hτj, smul_smul, show ((√2 : ℝ) : ℂ) * ζ j * ((√2 : ℝ) : ℂ) = 2 * ζ j by
      rw [mul_comm, ← mul_assoc, h2]]
    module
  rwa [heq] at hr

/-- All sign patterns are generated by `B_n^{(2)}` and one of them. -/
theorem sign_pattern_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}
    (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hBN : bLines f 2 ⊆ N) {σ : ι → ℂ} (hσN : ℂ ∙ patternVec f σ ∈ N)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {τ : ι → ℂ} (hτ : ∀ i, τ i = 1 ∨ τ i = -1) :
    ℂ ∙ patternVec f τ ∈ N := by
  -- Induct on the set of coordinates where `σ` and `τ` differ.
  suffices h : ∀ (S : Finset ι) (ρ : ι → ℂ), (∀ i, ρ i = 1 ∨ ρ i = -1) →
      (∀ i, i ∉ S → ρ i = τ i) → ℂ ∙ patternVec f ρ ∈ N → ℂ ∙ patternVec f τ ∈ N by
    exact h Finset.univ σ hσ (fun i hi => absurd (Finset.mem_univ i) hi) hσN
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ρ _ hρ hρN
    have : ρ = τ := funext fun i => hρ i (Finset.notMem_empty i)
    rwa [← this]
  | insert a S haS ih =>
    intro ρ hρs hρ hρN
    by_cases hra : ρ a = τ a
    · exact ih ρ hρs (fun i hi => by
        by_cases hia : i = a
        · rw [hia]; exact hra
        · exact hρ i (by simp [hia, hi])) hρN
    · set ρ' := Function.update ρ a (-ρ a) with hρ'
      have hρ'N : ℂ ∙ patternVec f ρ' ∈ N :=
        patternVec_flip_mem' hf hN (hBN (span_mem_bLines f 2 a)) hρN (by simp [hρ'])
          (fun l hl => by simp [hρ', hl])
      refine ih ρ' (fun i => ?_) (fun i hi => ?_) hρ'N
      · simp only [hρ', Function.update_apply]
        split_ifs
        · rcases hρs a with h | h <;> rw [h] <;> norm_num
        · exact hρs i
      · by_cases hia : i = a
        · subst hia
          simp only [hρ', Function.update_self]
          have : τ i = -ρ i := by
            rcases hρs i with h | h <;> rcases hτ i with h' | h'
            · exact absurd (h.trans h'.symm) hra
            · rw [h, h']
            · rw [h, h']; norm_num
            · exact absurd (h.trans h'.symm) hra
          rw [this]
        · simp only [hρ', Function.update_of_ne hia]
          exact hρ i (by simp [hia, hi])

/-- The common step of the classification for a maximal `B_m^{(2)}`. -/
theorem bTwo_step {m : ℕ} (hm : 2 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) (hBL : bLines f 2 ⊆ L)
    (h3 : ¬ HasDLines 4 L 3) (hmax : ¬ HasBLines 2 L (m + 1)) {E : Submodule ℂ V → Prop}
    (hNV : ∀ x : V, inner ℂ x x = (2 : ℂ) → ℂ ∙ x ∈ L → ℂ ∙ x ∉ bLines f 2 →
      (∀ s, inner ℂ (f s) x ≠ 0) → E (ℂ ∙ x))
    (hZ : m = 2 → ∀ ℓ ∈ dLines f 4, E ℓ) :
    ∀ ℓ ∈ L, (¬ ∀ i, ℓ ⟂ ℂ ∙ f i) → ℓ ∈ bLines f 2 ∨ E ℓ := by
  intro ℓ hℓL hℓ
  by_cases hℓB : ℓ ∈ bLines f 2
  · exact Or.inl hℓB
  right
  obtain ⟨x, hx2, rfl⟩ := exists_root_of_mem hL.1 hℓL
  push Not at hℓ
  obtain ⟨j, hj⟩ := hℓ
  have hj' := inner_ne_zero_of_not_isOrtho hj
  by_cases h0 : ∃ s, inner ℂ (f s) x = 0
  · obtain ⟨s, hs⟩ := h0
    obtain ⟨hm2, hD⟩ := bTwo_zero_coord hm hf hL hBL h3 hmax hx2 hℓL hℓB hs hj'
    exact hZ hm2 _ hD
  · push Not at h0
    exact hNV x hx2 hℓL hℓB h0

/-- [LT, Theorem 7.36] For `m ≥ 5` maximal with `B_m^{(2)} ⊆ L` and no `D_3^{(4)}`,
`L = B_m^{(2)}`. -/
theorem eq_bLines_of_max_large {m : ℕ} (hm : 5 ≤ m) {f : Fin m → V} (hf : Orthonormal ℂ f)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) (hind : ¬ IsDecomposable L)
    (hBL : bLines f 2 ⊆ L) (h3 : ¬ HasDLines 4 L 3) (hmax : ¬ HasBLines 2 L (m + 1)) :
    L = bLines f 2 := by
  have hl := lines_of_step (by omega) hf hind hBL (E := fun _ => False) (fun _ h => h.elim)
    (bTwo_step (by omega) hf hL hBL h3 hmax
      (fun x hx2 hxL hxB h0 => bTwo_large hm hf hL hBL hx2 hxL hxB h0) (fun h => by omega))
  exact le_antisymm (fun ℓ hℓ => (hl ℓ hℓ).resolve_right id) hBL

/-- [LT, Theorem 7.36, Lemma 7.35] For `B_4^{(2)}` maximal and no `D_3^{(4)}`, `L` is
`B_4^{(2)}` or `F_4`. -/
theorem eq_of_max_bTwo_four {f : Fin 4 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hind : ¬ IsDecomposable L) (hBL : bLines f 2 ⊆ L)
    (h3 : ¬ HasDLines 4 L 3) (hmax : ¬ HasBLines 2 L 5) : L = bLines f 2 ∨ L = f4Model f := by
  have hl := lines_of_step (by norm_num) hf hind hBL
    (E := fun ℓ => ∃ σ : Fin 4 → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ℓ = ℂ ∙ patternVec f σ)
    (fun ℓ ⟨σ, _, h⟩ => h ▸ patternVec_le_span σ)
    (bTwo_step (by norm_num) hf hL hBL h3 hmax
      (fun x hx2 hxL hxB h0 => bTwo_four hf hL hBL hx2 hxL hxB h0 h3) (fun h => by omega))
  by_cases hP : ∃ σ : Fin 4 → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ℂ ∙ patternVec f σ ∈ L
  · right
    obtain ⟨σ, hσ, hσL⟩ := hP
    refine le_antisymm (fun ℓ hℓ => hl ℓ hℓ) ?_
    rintro ℓ (h | ⟨τ, hτ, rfl⟩)
    · exact hBL h
    · exact sign_pattern_mem hf hL.2.1 hBL hσL hσ hτ
  · left
    push Not at hP
    refine le_antisymm (fun ℓ hℓ => ?_) hBL
    rcases hl ℓ hℓ with h | ⟨σ, hσ, rfl⟩
    · exact h
    · exact absurd hℓ (hP σ hσ)

/-- [LT, Lemma 7.32] For `B_2^{(2)}` maximal and no `D_3^{(4)}`, `L` is `B_2^{(2)}` or
`B_2^{(4)}`. -/
theorem eq_of_max_bTwo_two {f : Fin 2 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hind : ¬ IsDecomposable L) (hBL : bLines f 2 ⊆ L)
    (h3 : ¬ HasDLines 4 L 3) (hmax : ¬ HasBLines 2 L 3) : L = bLines f 2 ∨ L = bLines f 4 := by
  have hl := lines_of_step (by norm_num) hf hind hBL (E := fun ℓ => ℓ ∈ dLines f 4)
    (fun ℓ h => bLines_le_span (Or.inl h))
    (bTwo_step (by norm_num) hf hL hBL h3 hmax
      (fun x hx2 hxL hxB h0 => bTwo_two hf hL hBL hx2 hxL hxB h0 h3 hmax) (fun _ ℓ h => h))
  by_cases hP : ∃ ℓ ∈ L, ℓ ∈ dLines f 4 ∧ ℓ ∉ bLines f 2
  · right
    obtain ⟨_, hℓL, ⟨h, j, hhj, ζ, hζ, rfl⟩, hℓB⟩ := hP
    have hζ' : ζ = Complex.I ∨ ζ = -Complex.I := by
      rcases fourth_root_cases hζ with rfl | rfl | rfl | rfl
      · exact absurd (Or.inl ⟨h, j, hhj, 1, one_pow 2, rfl⟩) hℓB
      · exact absurd (Or.inl ⟨h, j, hhj, -1, by norm_num, rfl⟩) hℓB
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hD4 := dLines_four_subset_of_bTwo hf hL.2.1 hBL hhj hζ' hℓL
    refine le_antisymm (fun ℓ hℓ => ?_) ?_
    · rcases hl ℓ hℓ with (h | h) | h
      · rcases h with ⟨a, b, hab, η, hη, rfl⟩
        exact Or.inl ⟨a, b, hab, η, by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hη, one_pow],
          rfl⟩
      · exact Or.inr h
      · exact Or.inl h
    · rintro _ (h | ⟨a, rfl⟩)
      · exact hD4 h
      · exact hBL (span_mem_bLines f 2 a)
  · left
    push Not at hP
    refine le_antisymm (fun ℓ hℓ => ?_) hBL
    rcases hl ℓ hℓ with h | h
    · exact h
    · by_contra hB
      exact hB (hP ℓ hℓ h)

end BTwoModels

section J3

/-- `J_3`-patterns: one entry `1`, the others `±μ/2`. -/
def IsJ3Pattern (μ : ℂ) (ζ : Fin 3 → ℂ) : Prop :=
  ∃ c, ζ c = 1 ∧ ∀ l, l ≠ c → ζ l = μ / 2 ∨ ζ l = -(μ / 2)

/-- The model of `J_3^{(4)}` (`μ = λ`) and its conjugate (`μ = λ̄`). -/
def j3Model (f : Fin 3 → V) (μ : ℂ) : Set (Submodule ℂ V) :=
  bLines f 2 ∪ {ℓ | ∃ ζ, IsJ3Pattern μ ζ ∧ ℓ = ℂ ∙ patternVec f ζ}

/-- Sign changes of the entries of a pattern are generated by `B_n^{(2)}`. -/
theorem flip_pattern_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}
    (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hBN : bLines f 2 ⊆ N) {ζ : ι → ℂ} (hζN : ℂ ∙ patternVec f ζ ∈ N) {τ : ι → ℂ}
    (hτ : ∀ i, τ i = ζ i ∨ τ i = -ζ i) : ℂ ∙ patternVec f τ ∈ N := by
  suffices h : ∀ (S : Finset ι) (ρ : ι → ℂ), (∀ i, ρ i = ζ i ∨ ρ i = -ζ i) →
      (∀ i, i ∉ S → ρ i = τ i) → ℂ ∙ patternVec f ρ ∈ N → ℂ ∙ patternVec f τ ∈ N by
    exact h Finset.univ ζ (fun i => Or.inl rfl) (fun i hi => absurd (Finset.mem_univ i) hi) hζN
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ρ _ hρ hρN
    have : ρ = τ := funext fun i => hρ i (Finset.notMem_empty i)
    rwa [← this]
  | insert a S haS ih =>
    intro ρ hρs hρ hρN
    by_cases hra : ρ a = τ a
    · exact ih ρ hρs (fun i hi => by
        by_cases hia : i = a
        · rw [hia]; exact hra
        · exact hρ i (by simp [hia, hi])) hρN
    · set ρ' := Function.update ρ a (-ρ a) with hρ'
      have hρ'N : ℂ ∙ patternVec f ρ' ∈ N :=
        patternVec_flip_mem' hf hN (hBN (span_mem_bLines f 2 a)) hρN (by simp [hρ'])
          (fun l hl => by simp [hρ', hl])
      refine ih ρ' (fun i => ?_) (fun i hi => ?_) hρ'N
      · simp only [hρ', Function.update_apply]
        split_ifs with hia
        · subst hia; rcases hρs i with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl (neg_neg _)
        · exact hρs i
      · by_cases hia : i = a
        · subst hia
          simp only [hρ', Function.update_self]
          rcases hρs i with h | h <;> rcases hτ i with h' | h'
          · exact absurd (h.trans h'.symm) hra
          · rw [h, h']
          · rw [h, h', neg_neg]
          · exact absurd (h.trans h'.symm) hra
        · simp only [hρ', Function.update_of_ne hia]
          exact hρ i (by simp [hia, hi])

/-- With `B_3^{(2)}`, one `J_3`-pattern line generates all of them. -/
theorem j3_pattern_mem {f : Fin 3 → V} (hf : Orthonormal ℂ f) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (hBN : bLines f 2 ⊆ N) {μ : ℂ} {ζ₀ : Fin 3 → ℂ}
    (h₀ : IsJ3Pattern μ ζ₀) (h₀N : ℂ ∙ patternVec f ζ₀ ∈ N) {ζ : Fin 3 → ℂ}
    (hζ : IsJ3Pattern μ ζ) : ℂ ∙ patternVec f ζ ∈ N := by
  obtain ⟨c₀, hc₀, hl₀⟩ := h₀
  obtain ⟨c, hc, hl⟩ := hζ
  -- Move the entry `1` to `c`.
  obtain ⟨τ, hτN, hτc, hτl⟩ : ∃ τ : Fin 3 → ℂ, ℂ ∙ patternVec f τ ∈ N ∧ τ c = 1 ∧
      ∀ l, l ≠ c → τ l = μ / 2 ∨ τ l = -(μ / 2) := by
    by_cases hcc : c = c₀
    · subst hcc; exact ⟨ζ₀, h₀N, hc₀, hl₀⟩
    · refine ⟨fun l => if l = c₀ then ζ₀ c else if l = c then ζ₀ c₀ else ζ₀ l, ?_, ?_, ?_⟩
      · exact patternVec_reflect_mem hf hN (Ne.symm hcc) (η := 1) (by simp)
          (hBN (Or.inl ⟨c₀, c, Ne.symm hcc, 1, one_pow 2, rfl⟩)) h₀N
          (by simp) (by simp [hcc]) (fun l h1 h2 => by simp [h1, h2])
      · simp [hcc, hc₀]
      · intro l hl
        by_cases hlc₀ : l = c₀
        · subst hlc₀; simp only [ite_true]; exact hl₀ c hcc
        · simp only [hlc₀, hl, ite_false]; exact hl₀ l hlc₀
  refine flip_pattern_mem hf hN hBN hτN (fun i => ?_)
  by_cases hi : i = c
  · subst hi; left; rw [hc, hτc]
  · rcases hl i hi with h | h <;> rcases hτl i hi with h' | h' <;> rw [h, h']
    · left; rfl
    · right; rw [neg_neg]
    · right; rfl
    · left; rfl

/-- `J_3`- and `J̄_3`-pattern lines do not lie in a common `4`-system. -/
theorem j3_compat {f : Fin 3 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hBL : bLines f 2 ⊆ L) {ζ ζ' : Fin 3 → ℂ}
    (hζ : IsJ3Pattern lam ζ) (hζ' : IsJ3Pattern (starRingEnd ℂ lam) ζ')
    (hζL : ℂ ∙ patternVec f ζ ∈ L) (hζ'L : ℂ ∙ patternVec f ζ' ∈ L) : False := by
  set p : Fin 3 → ℂ := ![lam / 2, lam / 2, 1] with hp
  set q : Fin 3 → ℂ := ![starRingEnd ℂ lam / 2, starRingEnd ℂ lam / 2, 1] with hq
  have hpJ : IsJ3Pattern lam p := ⟨2, rfl, fun l hl => by fin_cases l <;> simp_all⟩
  have hqJ : IsJ3Pattern (starRingEnd ℂ lam) q := ⟨2, rfl, fun l hl => by fin_cases l <;> simp_all⟩
  have hpL := j3_pattern_mem hf hL.2.1 hBL hζ hζL hpJ
  have hqL := j3_pattern_mem hf hL.2.1 hBL hζ' hζ'L hqJ
  have hll : starRingEnd ℂ lam * lam = 2 := by rw [conj_lam, mul_comm]; exact lam_mul_conj
  have hinner : ∀ a b : Fin 3 → ℂ, inner ℂ (patternVec f a) (patternVec f b) =
      ∑ l, starRingEnd ℂ (a l) * b l := fun a b => by
    simp only [patternVec]; rw [hf.inner_sum]
  have hpp : inner ℂ (patternVec f p) (patternVec f p) = (2 : ℂ) := by
    rw [hinner, Fin.sum_univ_three]; simp [hp, map_div₀, map_ofNat]
    linear_combination (1 / 2 : ℂ) * hll
  have hqq : inner ℂ (patternVec f q) (patternVec f q) = (2 : ℂ) := by
    rw [hinner, Fin.sum_univ_three]; simp [hq, map_div₀, map_ofNat]
    linear_combination (1 / 2 : ℂ) * hll
  have hpq : inner ℂ (patternVec f p) (patternVec f q) = -(starRingEnd ℂ lam) / 2 := by
    rw [hinner, Fin.sum_univ_three]; simp [hp, hq, map_div₀, map_ofNat]
    have h2 : starRingEnd ℂ lam ^ 2 = -starRingEnd ℂ lam - 2 := by
      have := congrArg (starRingEnd ℂ) lam_sq
      rwa [map_pow, map_sub, map_neg, map_ofNat] at this
    linear_combination (1 / 2 : ℂ) * h2
  have h := norm_inner_sq_of_four hL hpp hqq hpL hqL
  rw [hpq] at h
  have hn : ‖-(starRingEnd ℂ lam) / 2‖ ^ 2 = 1 / 2 := by
    rw [norm_div, norm_neg, Complex.norm_conj, div_pow]
    have : ‖lam‖ ^ 2 = 2 := by
      have := congrArg (fun z => ‖z‖) hll
      simp only [norm_mul, Complex.norm_conj] at this
      rw [sq]; simpa using this
    rw [this]; norm_num
  rw [hn] at h
  norm_num at h

/-- [LT, Theorem 7.36, Lemma 7.34, Corollary 7.37] For `B_3^{(2)}` maximal and no `D_3^{(4)}`,
`L` is `B_3^{(2)}`, `J_3^{(4)}` or its conjugate. -/
theorem eq_of_max_bTwo_three {f : Fin 3 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 4 L) (hind : ¬ IsDecomposable L) (hBL : bLines f 2 ⊆ L)
    (h3 : ¬ HasDLines 4 L 3) (hmax : ¬ HasBLines 2 L 4) :
    L = bLines f 2 ∨ ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧ L = j3Model f μ := by
  have hNV : ∀ x : V, inner ℂ x x = (2 : ℂ) → ℂ ∙ x ∈ L → ℂ ∙ x ∉ bLines f 2 →
      (∀ s, inner ℂ (f s) x ≠ 0) → ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧
        ∃ ζ, IsJ3Pattern μ ζ ∧ ℂ ∙ x = ℂ ∙ patternVec f ζ := by
    intro x hx2 hxL hxB h0
    obtain ⟨μ, hμ, a, b, c, hab, hac, hbc, s, t, hs, ht, hx⟩ :=
      bTwo_three hf hL hBL hx2 hxL hxB h0 h3 hmax
    refine ⟨μ, hμ, fun l => if l = c then 1 else if l = a then s * (μ / 2) else t * (μ / 2),
      ⟨c, by simp, fun l hl => ?_⟩, ?_⟩
    · simp only [hl, ite_false]
      split_ifs
      · rcases hs with rfl | rfl
        · left; ring
        · right; ring
      · rcases ht with rfl | rfl
        · left; ring
        · right; ring
    · rw [hx]
      congr 2
      simp only [patternVec, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> module
  have hl := lines_of_step (by norm_num) hf hind hBL
    (E := fun ℓ => ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧
      ∃ ζ, IsJ3Pattern μ ζ ∧ ℓ = ℂ ∙ patternVec f ζ)
    (fun ℓ ⟨_, _, ζ, _, h⟩ => h ▸ patternVec_le_span ζ)
    (bTwo_step (by norm_num) hf hL hBL h3 hmax
      (fun x hx2 hxL hxB h0 => by
        obtain ⟨μ, hμ, ζ, hζ, h⟩ := hNV x hx2 hxL hxB h0
        exact ⟨μ, hμ, ζ, hζ, h⟩) (fun h => by omega))
  by_cases hP : ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧
      ∃ ζ, IsJ3Pattern μ ζ ∧ ℂ ∙ patternVec f ζ ∈ L
  · right
    obtain ⟨μ, hμ, ζ₀, h₀, h₀L⟩ := hP
    refine ⟨μ, hμ, le_antisymm (fun ℓ hℓ => ?_) ?_⟩
    · rcases hl ℓ hℓ with h | ⟨μ', hμ', ζ, hζ, rfl⟩
      · exact Or.inl h
      · -- `μ' = μ` by the compatibility of the two families.
        have : μ' = μ := by
          rcases hμ with rfl | rfl <;> rcases hμ' with rfl | rfl
          · rfl
          · exact (j3_compat hf hL hBL h₀ hζ h₀L hℓ).elim
          · exact (j3_compat hf hL hBL hζ h₀ hℓ h₀L).elim
          · rfl
        exact Or.inr ⟨ζ, this ▸ hζ, rfl⟩
    · rintro ℓ (h | ⟨ζ, hζ, rfl⟩)
      · exact hBL h
      · exact j3_pattern_mem hf hL.2.1 hBL h₀ h₀L hζ
  · left
    push Not at hP
    refine le_antisymm (fun ℓ hℓ => ?_) hBL
    rcases hl ℓ hℓ with h | ⟨μ, hμ, ζ, hζ, rfl⟩
    · exact h
    · exact absurd hℓ (hP μ hμ ζ hζ)

end J3

section FourAssembly

/-- A `4`-system contains a `4`-star `B_2^{(2)}`. -/
theorem hasBLines_two {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) : HasBLines 2 L 2 := by
  obtain ⟨ℓ, hℓ, m, hm, hord⟩ := hL.2.2.2
  obtain ⟨a₀, ha₀, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 _ hℓ)
  obtain ⟨b₀, hb₀, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 _ hm)
  have h77 := orderOf_lineReflection_mul ha₀ hb₀ (hL.2.2.1 _ hℓ _ hm).1
  have hw := h77.2.2.1.mp hord
  set w := inner ℂ a₀ b₀ with hwdef
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; norm_num at hw
  have hwn : starRingEnd ℂ w * w = 1 / 2 := by
    rw [Complex.conj_mul']
    have : ((‖w‖ : ℝ) : ℂ) ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, hw]; push_cast; ring
  -- `f 0 = a₀`, `f 1 = a₀ - (1 / (2 w̄)) b₀`... normalised so that `b₀ ∝ f 1 - f 0`.
  set t : ℂ := -(2 * starRingEnd ℂ w) with ht
  have htn : starRingEnd ℂ t * t = 2 := by
    rw [ht, map_neg, map_mul, map_ofNat, Complex.conj_conj]; linear_combination 4 * hwn
  have hta : inner ℂ a₀ (t • b₀) = -1 := by
    rw [inner_smul_right, ← hwdef, ht]; linear_combination (-2) * hwn
  have haa : inner ℂ a₀ a₀ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha₀]; simp
  have hbb : inner ℂ (t • b₀) (t • b₀) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hb₀, ← mul_assoc, htn]
    simp
  have hba : inner ℂ (t • b₀) a₀ = -1 := by rw [← inner_conj_symm, hta]; simp
  set f : Fin 2 → V := ![a₀, t • b₀ + a₀] with hf
  have hf0 : f 0 = a₀ := rfl
  have hf1 : f 1 = t • b₀ + a₀ := rfl
  have hfo : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · show inner ℂ (f 0) (f 0) = 1; rw [hf0, haa]
    · show inner ℂ (f 0) (f 1) = 0
      rw [hf0, hf1, inner_add_right, hta, haa]; ring
    · show inner ℂ (f 1) (f 0) = 0
      rw [hf0, hf1, inner_add_left, hba, haa]; ring
    · show inner ℂ (f 1) (f 1) = 1
      rw [hf1, inner_add_left, inner_add_right, inner_add_right, hbb, hta, hba, haa]; ring
  refine ⟨f, hfo, ?_⟩
  have ht0 : t ≠ 0 := fun h => by rw [h] at htn; simp at htn
  have hs2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have ha2 : inner ℂ (((√2 : ℝ) : ℂ) • a₀) (((√2 : ℝ) : ℂ) • a₀) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, haa, Complex.conj_ofReal, mul_one, hs2]
  have haL : ℂ ∙ (((√2 : ℝ) : ℂ) • a₀) ∈ L := by
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0)]; exact hℓ
  have hbL : ℂ ∙ (t • b₀) ∈ L := span_smul_mem ht0 hm
  -- `f 1 - f 0 = t b₀`, and the reflections give `f 0 + f 1` and `f 1`.
  have hsum : ℂ ∙ (f 0 + f 1) ∈ L := by
    have := span_reflect_mem hL.2.1 ha2 haL hbL
    rw [inner_smul_left, hta, Complex.conj_ofReal] at this
    rw [hf0, hf1]
    rwa [show t • b₀ - (((√2 : ℝ) : ℂ) * -1) • (((√2 : ℝ) : ℂ) • a₀) =
      a₀ + (t • b₀ + a₀) by rw [smul_smul, show ((√2 : ℝ) : ℂ) * -1 * ((√2 : ℝ) : ℂ) = -2 by
        linear_combination -hs2]; module] at this
  have hone : ℂ ∙ f 1 ∈ L := by
    have := span_reflect_mem hL.2.1 hbb hbL haL
    rw [inner_smul_right, hba] at this
    rw [show ((√2 : ℝ) : ℂ) • a₀ - (((√2 : ℝ) : ℂ) * -1) • t • b₀ =
      ((√2 : ℝ) : ℂ) • (t • b₀ + a₀) by module,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0)] at this
    rwa [hf1]
  have hdiff : ℂ ∙ (f 1 - f 0) ∈ L := by rw [hf0, hf1, add_sub_cancel_right]; exact hbL
  rintro _ (⟨i, j, hij, η, hη, rfl⟩ | ⟨i, rfl⟩)
  · have hη' : η = 1 ∨ η = -1 := by
      have : (η - 1) * (η + 1) = 0 := by linear_combination hη
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    have hneg : ∀ v : V, ℂ ∙ v ∈ L → ℂ ∙ (-v) ∈ L := fun v h => by
      simpa using span_smul_mem (neg_ne_zero.mpr one_ne_zero) h
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rcases hη' with rfl | rfl
      · show ℂ ∙ (f 0 - (1 : ℂ) • f 1) ∈ L
        rw [one_smul, show f 0 - f 1 = -(f 1 - f 0) by abel]; exact hneg _ hdiff
      · show ℂ ∙ (f 0 - (-1 : ℂ) • f 1) ∈ L
        rw [neg_one_smul, sub_neg_eq_add]; exact hsum
    · rcases hη' with rfl | rfl
      · show ℂ ∙ (f 1 - (1 : ℂ) • f 0) ∈ L
        rw [one_smul]; exact hdiff
      · show ℂ ∙ (f 1 - (-1 : ℂ) • f 0) ∈ L
        rw [neg_one_smul, sub_neg_eq_add, add_comm]; exact hsum
    · exact absurd rfl hij
  · fin_cases i
    · show ℂ ∙ f 0 ∈ L; rw [hf0]; exact hℓ
    · exact hone

/-- [LT, Theorems 7.36, 7.42] An indecomposable `4`-system without `D_3^{(4)}` is `B_m^{(2)}`
(`m ≥ 2`), `B_2^{(4)}`, `J_3^{(4)}` or its conjugate, or `F_4`, given by their models. -/
theorem fourSystem_bTwo {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L)
    (hind : ¬ IsDecomposable L) (h3 : ¬ HasDLines 4 L 3) :
    (∃ m, 2 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = bLines g 2) ∨
    (∃ g : Fin 2 → V, Orthonormal ℂ g ∧ L = bLines g 4) ∨
    (∃ g : Fin 3 → V, Orthonormal ℂ g ∧ ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧
      L = j3Model g μ) ∨
    (∃ g : Fin 4 → V, Orthonormal ℂ g ∧ L = f4Model g) := by
  classical
  have h2 := hasBLines_two hL
  have hm : HasBLines 2 L (Nat.findGreatest (HasBLines 2 L) (finrank ℂ V)) :=
    Nat.findGreatest_spec h2.le_finrank h2
  have hm2 : 2 ≤ Nat.findGreatest (HasBLines 2 L) (finrank ℂ V) :=
    Nat.le_findGreatest h2.le_finrank h2
  have hmax : ¬ HasBLines 2 L (Nat.findGreatest (HasBLines 2 L) (finrank ℂ V) + 1) :=
    fun hB => Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hB.le_finrank hB
  obtain ⟨g, hg, hBL⟩ := hm
  generalize Nat.findGreatest (HasBLines 2 L) (finrank ℂ V) = m at hm2 hmax g hg hBL
  obtain rfl | rfl | rfl | hm5 : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m := by omega
  · rcases eq_of_max_bTwo_two hg hL hind hBL h3 hmax with h | h
    · exact Or.inl ⟨2, le_rfl, g, hg, h⟩
    · exact Or.inr (Or.inl ⟨g, hg, h⟩)
  · rcases eq_of_max_bTwo_three hg hL hind hBL h3 hmax with h | h
    · exact Or.inl ⟨3, by norm_num, g, hg, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨g, hg, h⟩))
  · rcases eq_of_max_bTwo_four hg hL hind hBL h3 hmax with h | h
    · exact Or.inl ⟨4, by norm_num, g, hg, h⟩
    · exact Or.inr (Or.inr (Or.inr ⟨g, hg, h⟩))
  · exact Or.inl ⟨m, by omega, g, hg, eq_bLines_of_max_large hm5 hg hL hind hBL h3 hmax⟩

/-- [LT, Theorem 7.42] The indecomposable `4`-systems: `B_m^{(2)}` (`m ≥ 2`), `B_m^{(4)}`
(`m ≥ 2`), `D_m^{(4)}` (`m ≥ 3`), `J_3^{(4)}` and its conjugate, `F_4`, `N_4`, `O_4`, given by their
models. -/
theorem fourSystem_classification {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L)
    (hind : ¬ IsDecomposable L) :
    (∃ m, 2 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = bLines g 2) ∨
    (∃ m, 2 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = bLines g 4) ∨
    (∃ m, 3 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 4) ∨
    (∃ g : Fin 3 → V, Orthonormal ℂ g ∧ ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧
      L = j3Model g μ) ∨
    (∃ g : Fin 4 → V, Orthonormal ℂ g ∧ L = f4Model g) ∨
    (∃ g : Fin 4 → V, Orthonormal ℂ g ∧ ∃ c : ℂ, c ^ 4 = 1 ∧ L = n4Model g c) ∨
    (∃ g : Fin 4 → V, Orthonormal ℂ g ∧ ∃ ε : ℂ, ε ^ 2 = 1 ∧ L = o4Model g ε) := by
  by_cases h3 : HasDLines 4 L 3
  · rcases fourSystem_dFour hL hind h3 with h | ⟨m, hm, g, hg, h⟩ | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl ⟨m, by omega, g, hg, h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · rcases fourSystem_bTwo hL hind h3 with h | ⟨g, hg, h⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨2, le_rfl, g, hg, h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end FourAssembly

end ComplexReflectionGroup
