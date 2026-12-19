/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.LineGroups
public import Ulthiel.ComplexReflectionGroup.Classification.FirstList

/-!
# The reflections of the groups `W(L)` of rank at least three

Let `L` be a finite star-closed line system which is indecomposable and spans `V`, and suppose
that `W(L)` is primitive. A reflection of `W(L)` has order `2`, and if the product with some
`r_ℓ`, `ℓ ∈ L`, has odd order, its line lies in `L`. Otherwise its line is orthogonal or at `45°`
to every line of `L` (`mem_or_bad`).

If `W(L)` is imprimitive and no two lines of `L` are at `45°`, then `L` lies in the lines
`D_N^{(m)}` of an orthonormal basis (`subset_dLines_of_imprimitive`).

Both cases are excluded for the lattices `E₆, E₇, E₈, K₅, K₆` by a frame lemma for the embedded
system `D_n^{(k)}` and the root `h = ∑ α f i + w` (`IsFrameModel`): `W(L)` is primitive and its
root lines are the lines of `L` (`IsFrameModel.isPrimitive`, `IsFrameModel.rootLines_eq`). The
same holds for the models of `F₄`, `O₄`, `N₄` and `J₃^{(4)}` (for example `isPrimitive_f4Model`,
`rootLines_f4Model`).

This is the existence of the primitive groups `W(L)` for the `3`- and `4`-systems of the
classification of Shephard and Todd; the root lines are used to separate the groups
(`Distinctness`). [LT, §7.6.1, §7.6.2] define these line systems by lists of roots; here they are
given by lattices and frames, and the arguments are our own. `dLines_subset_of_imprimitive` uses
[LT, Theorem 2.14].

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Bad

variable {L : Set (Submodule ℂ V)}

/-- **The root lines of a primitive `W(L)`.** Every root line `m` of `W(L)` lies in `L`, or is
orthogonal or at `45°` to every line of `L`. -/
theorem mem_or_bad (hfin : L.Finite) (hsys : IsLineSystem L) (hstar : IsStarClosed L)
    (hind : ¬ IsDecomposable L) (hspan : sSup L = ⊤) (hV : 3 ≤ finrank ℂ V)
    (hprim : IsPrimitive (linMaps (lineReflectionGroup L : Set (V ≃ₗᵢ[ℂ] V))))
    {m : Submodule ℂ V} (hm : m ∈ rootLines (lineReflectionGroup L)) :
    m ∈ L ∨ ∀ ℓ ∈ L, ∀ a x : V, ‖a‖ = 1 → ‖x‖ = 1 → m = ℂ ∙ a → ℓ = ℂ ∙ x →
      inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ V)
  obtain ⟨hW, -, h2⟩ := lineReflectionGroup_spec hfin hsys hstar hind hspan
  have : Finite (lineReflectionGroup L) := hW.1
  obtain ⟨r, hrW, hr, rfl⟩ := hm
  have hro := h2 r hrW hr
  have hrm : r = lineReflection (LinearMap.range (1 - linMap r)) := eq_lineReflection hr hro
  set m := LinearMap.range (1 - linMap r)
  have hmW : lineReflection m ∈ lineReflectionGroup L := hrm ▸ hrW
  by_cases hodd : ∃ ℓ ∈ L, Odd (orderOf (lineReflection ℓ * lineReflection m))
  · obtain ⟨ℓ, hℓ, ho⟩ := hodd
    exact Or.inl (mem_of_odd_orderOf hfin hstar hsys hr.2 hmW hℓ ho)
  · push Not at hodd
    right
    rintro ℓ hℓ a x ha hx hma rfl
    rw [hma] at hmW hodd
    have hℓW : lineReflection (ℂ ∙ x) ∈ lineReflectionGroup L :=
      Subgroup.subset_closure ⟨_, hℓ, rfl⟩
    have hfo : IsOfFinOrder (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ x)) :=
      (lineReflectionGroup L).subtype.isOfFinOrder
        (isOfFinOrder_of_finite (⟨_, Subgroup.mul_mem _ hmW hℓW⟩ : lineReflectionGroup L))
    have hfa : finrank ℂ (ℂ ∙ a) = 1 := finrank_span_singleton (by rintro rfl; simp at ha)
    have hle := orderOf_mul_le_five_of_orderOf_eq_two hprim hV hmW hℓW
      (isReflection_lineReflection hfa) (isReflection_lineReflection (hsys _ hℓ))
      (h2 _ hmW (isReflection_lineReflection hfa))
      (h2 _ hℓW (isReflection_lineReflection (hsys _ hℓ)))
    -- The order of `r_m r_ℓ` equals that of `r_ℓ r_m`, and it is even.
    have hev : Even (orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ x))) := by
      have hconj : lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ x) =
          (lineReflection (ℂ ∙ x) * lineReflection (ℂ ∙ a))⁻¹ := by
        simp [mul_inv_rev]
      rw [hconj, orderOf_inv]
      exact hodd _ hℓ
    have hpos := hfo.orderOf_pos
    have hspec := orderOf_lineReflection_mul ha hx hfo
    obtain ⟨k, hk⟩ := hev
    rcases (by omega : orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ x)) = 2 ∨
      orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ x)) = 4) with h | h
    · exact Or.inl (hspec.1.mp h)
    · exact Or.inr (hspec.2.2.1.mp h)

/-- The lines of `L` are root lines of `W(L)`. -/
theorem subset_rootLines (hsys : IsLineSystem L) : L ⊆ rootLines (lineReflectionGroup L) :=
  fun ℓ hℓ => ⟨lineReflection ℓ, Subgroup.subset_closure ⟨ℓ, hℓ, rfl⟩,
    isReflection_lineReflection (hsys ℓ hℓ), range_one_sub_lineReflection (hsys ℓ hℓ)⟩

/-- If no unit vector is orthogonal or at `45°` to every line of `L`, and `W(L)` is primitive,
then the root lines of `W(L)` are the lines of `L`. -/
theorem rootLines_eq_of_no_bad (hfin : L.Finite) (hsys : IsLineSystem L) (hstar : IsStarClosed L)
    (hind : ¬ IsDecomposable L) (hspan : sSup L = ⊤) (hV : 3 ≤ finrank ℂ V)
    (hprim : IsPrimitive (linMaps (lineReflectionGroup L : Set (V ≃ₗᵢ[ℂ] V))))
    (hno : ∀ a : V, ‖a‖ = 1 → ¬ ∀ ℓ ∈ L, ∀ x : V, ‖x‖ = 1 → ℓ = ℂ ∙ x →
      inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2) :
    rootLines (lineReflectionGroup L) = L := by
  refine le_antisymm (fun m hm => ?_) (subset_rootLines hsys)
  obtain ⟨r, hrW, hr, rfl⟩ := hm
  obtain ⟨a, ha, hma⟩ := exists_unit_of_finrank_eq_one hr.2
  rcases mem_or_bad hfin hsys hstar hind hspan hV hprim ⟨r, hrW, hr, rfl⟩ with h | h
  · exact h
  · exact absurd (fun ℓ hℓ x hx hℓx => h ℓ hℓ a x ha hx hma hℓx) (hno a ha)

end Bad

section Frames

/-- Two complex numbers with `|β - β'|², |β + β'|² ∈ {0, 1}`: either one vanishes, or both have
`|·|² = 1/4`, or `|β|² + |β'|² = 1`. -/
theorem pair_two {β β' : ℂ} (h1 : ‖β - β'‖ ^ 2 = 0 ∨ ‖β - β'‖ ^ 2 = 1)
    (h2 : ‖β + β'‖ ^ 2 = 0 ∨ ‖β + β'‖ ^ 2 = 1) :
    (β' = 0 → ‖β‖ ^ 2 = 0 ∨ ‖β‖ ^ 2 = 1) ∧
      (β ≠ 0 → β' ≠ 0 → (‖β‖ ^ 2 = 1 / 4 ∧ ‖β'‖ ^ 2 = 1 / 4) ∨ ‖β‖ ^ 2 + ‖β'‖ ^ 2 = 1) := by
  have hpar : ‖β - β'‖ ^ 2 + ‖β + β'‖ ^ 2 = 2 * (‖β‖ ^ 2 + ‖β'‖ ^ 2) := by
    have := parallelogram_law_with_norm ℂ β β'
    linarith
  refine ⟨fun h0 => by subst h0; simpa using h1, fun hb hb' => ?_⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have : ‖β‖ ^ 2 + ‖β'‖ ^ 2 = 0 := by linarith
    exact absurd (by nlinarith [norm_nonneg β, norm_nonneg β', sq_nonneg ‖β'‖] :
      ‖β‖ ^ 2 = 0) (by simpa using hb)
  · have he : β = β' := by
      have := (sq_eq_zero_iff.mp h1); rw [norm_eq_zero, sub_eq_zero] at this; exact this
    subst he
    left; constructor <;> nlinarith
  · have he : β = -β' := by
      have := (sq_eq_zero_iff.mp h2); rw [norm_eq_zero, add_eq_zero_iff_eq_neg] at this
      exact this
    subst he
    left; rw [norm_neg] at hpar ⊢; constructor <;> nlinarith
  · right; linarith

/-- **Frame lemma.** Let `f` be an orthonormal family, `a` a unit vector and `c` a real number
with `|ι| ≥ 3` and `|ι| c > 1`. Suppose that for `β i = (a, f i)` and all `i ≠ j`: if `β j = 0` then
`|β i|² ∈ {0, 1}`, and if both are nonzero then `|β i|² = |β j|² = c` or `|β i|² + |β j|² = 1`.
Then `a` is orthogonal to all `f i`, or `|(a, f i)| = 1` for one `i` and `(a, f j) = 0` for the
others. -/
theorem frame_of_pair {ι : Type*} [Fintype ι] {f : ι → V} (hf : Orthonormal ℂ f) {a : V}
    (ha : ‖a‖ = 1) (h3 : 3 ≤ Fintype.card ι) {c : ℝ} (hc : 1 < Fintype.card ι * c)
    (hpair : ∀ i j, i ≠ j →
      (inner ℂ a (f j) = 0 → ‖inner ℂ a (f i)‖ ^ 2 = 0 ∨ ‖inner ℂ a (f i)‖ ^ 2 = 1) ∧
      (inner ℂ a (f i) ≠ 0 → inner ℂ a (f j) ≠ 0 →
        (‖inner ℂ a (f i)‖ ^ 2 = c ∧ ‖inner ℂ a (f j)‖ ^ 2 = c) ∨
          ‖inner ℂ a (f i)‖ ^ 2 + ‖inner ℂ a (f j)‖ ^ 2 = 1)) :
    (∀ i, inner ℂ a (f i) = 0) ∨
      ∃ i, ‖inner ℂ a (f i)‖ = 1 ∧ ∀ j, j ≠ i → inner ℂ a (f j) = 0 := by
  classical
  set β : ι → ℂ := fun i => inner ℂ a (f i)
  set t : ι → ℝ := fun i => ‖β i‖ ^ 2
  have ht0 : ∀ i, 0 ≤ t i := fun i => sq_nonneg _
  -- Bessel's inequality.
  have hbes : ∑ i, t i ≤ 1 := by
    have := hf.sum_inner_products_le (s := Finset.univ) a
    simp only [t, β]
    calc ∑ i, ‖inner ℂ a (f i)‖ ^ 2 = ∑ i, ‖inner ℂ (f i) a‖ ^ 2 := by
          congr 1; ext i; rw [norm_inner_symm]
      _ ≤ ‖a‖ ^ 2 := this
      _ = 1 := by rw [ha, one_pow]
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, t i ≤ 1 := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => ht0 i).trans hbes
  have hne : ∀ i, t i = 0 → β i = 0 := fun i h => by
    simpa [t] using h
  by_cases h1 : ∃ i, t i = 1
  · obtain ⟨i, hi⟩ := h1
    right
    refine ⟨i, by have := hi; simp only [t] at this; nlinarith [norm_nonneg (β i)], fun j hj => hne j ?_⟩
    have := hsub {i, j}
    rw [Finset.sum_pair (Ne.symm hj), hi] at this
    linarith [ht0 j]
  push Not at h1
  by_cases h0 : ∃ j, β j = 0
  · obtain ⟨j, hj⟩ := h0
    left
    intro i
    by_cases hij : i = j
    · rw [hij]; exact hj
    · rcases (hpair i j hij).1 hj with h | h
      · exact hne i h
      · exact absurd h (h1 i)
  push Not at h0
  exfalso
  have hpos : ∀ i, 0 < t i := fun i => by
    have := h0 i; positivity
  -- No pair has `t i + t j = 1`.
  have hnosum : ∀ i j, i ≠ j → t i + t j ≠ 1 := by
    intro i j hij hs
    obtain ⟨k, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
      by_contra! hall
      have : (Finset.univ : Finset ι) ⊆ {i, j} := fun k _ => by
        by_cases h : k = i
        · simp [h]
        · simp [hall k h]
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := this.trans (Finset.card_le_two (a := i) (b := j))
      omega
    have := hsub {i, j, k}
    rw [Finset.sum_insert (by simp [Ne.symm hk.1, hij]), Finset.sum_pair (Ne.symm hk.2)] at this
    linarith [hpos k]
  -- Hence all `t i = c`, contradicting Bessel's inequality.
  have hcst : ∀ i, t i = c := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, k ≠ i := by
      by_contra! hall
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => (hall x).trans (hall y).symm
      omega
    rcases (hpair i k (Ne.symm hk)).2 (h0 i) (h0 k) with h | h
    · exact h.1
    · exact absurd h (hnosum i k (Ne.symm hk))
  have := hbes
  simp only [hcst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

/-- **Frame lemma for `D_n`.** Let `f` be an orthonormal family with at least five members and
`a` a unit vector such that `|(a, f i ± f j)|² ∈ {0, 1}` for all `i ≠ j`. Then `a` is orthogonal
to all `f i`, or `|(a, f i)| = 1` for one `i` and `(a, f j) = 0` for the others. -/
theorem frame_two {ι : Type*} [Fintype ι] {f : ι → V} (hf : Orthonormal ℂ f) {a : V}
    (ha : ‖a‖ = 1) (h5 : 5 ≤ Fintype.card ι)
    (hbad : ∀ i j, i ≠ j →
      (‖inner ℂ a (f i - f j)‖ ^ 2 = 0 ∨ ‖inner ℂ a (f i - f j)‖ ^ 2 = 1) ∧
      (‖inner ℂ a (f i + f j)‖ ^ 2 = 0 ∨ ‖inner ℂ a (f i + f j)‖ ^ 2 = 1)) :
    (∀ i, inner ℂ a (f i) = 0) ∨
      ∃ i, ‖inner ℂ a (f i)‖ = 1 ∧ ∀ j, j ≠ i → inner ℂ a (f j) = 0 := by
  have h5' : (5 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h5
  refine frame_of_pair hf ha (by omega) (c := 1 / 4) (by linarith) fun i j hij => ?_
  have := hbad i j hij
  rw [inner_sub_right, inner_add_right] at this
  exact pair_two this.1 this.2

/-- `|1 - ζ|² = 3` for the nontrivial cube roots of unity, and `|ω - ω²|² = 3`. -/
theorem normSq_sub_cube_roots :
    ‖(1 : ℂ) - omega‖ ^ 2 = 3 ∧ ‖(1 : ℂ) - omega ^ 2‖ ^ 2 = 3 ∧ ‖omega - omega ^ 2‖ ^ 2 = 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [omega_sq, Complex.sq_norm, Complex.normSq_apply]
    simp [omega]
    ring_nf
    try linarith [h3]

/-- Two complex numbers with `|β - ζ β'|² ∈ {0, 1}` for all cube roots of unity `ζ`: either one
vanishes, or both have `|·|² = 1/3`, or `|β|² + |β'|² = 1`. -/
theorem pair_three {β β' : ℂ}
    (h : ∀ ζ : ℂ, ζ ^ 3 = 1 → ‖β - ζ * β'‖ ^ 2 = 0 ∨ ‖β - ζ * β'‖ ^ 2 = 1) :
    (β' = 0 → ‖β‖ ^ 2 = 0 ∨ ‖β‖ ^ 2 = 1) ∧
      (β ≠ 0 → β' ≠ 0 → (‖β‖ ^ 2 = 1 / 3 ∧ ‖β'‖ ^ 2 = 1 / 3) ∨ ‖β‖ ^ 2 + ‖β'‖ ^ 2 = 1) := by
  refine ⟨fun h0 => by simpa [h0] using h 1 (one_pow 3), fun hb hb' => ?_⟩
  have hω3 : omega ^ 3 = 1 := omega_cube
  have hω6 : (omega ^ 2) ^ 3 = 1 := by rw [← pow_mul, pow_mul', hω3, one_pow]
  obtain ⟨d1, d2, d3⟩ := normSq_sub_cube_roots
  have hsum : ‖β - 1 * β'‖ ^ 2 + ‖β - omega * β'‖ ^ 2 + ‖β - omega ^ 2 * β'‖ ^ 2 =
      3 * (‖β‖ ^ 2 + ‖β'‖ ^ 2) := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [Complex.sq_norm, Complex.normSq_apply, omega_sq]
    simp [omega]
    linear_combination (β'.re ^ 2 + β'.im ^ 2) * h3 / 2
  -- If `β = ζ₀ β'`, the other two values are `3 |β'|²`.
  have hzero : ∀ ζ₀ ζ : ℂ, β = ζ₀ * β' → ‖ζ₀‖ = 1 → ‖ζ₀ - ζ‖ ^ 2 = 3 →
      (‖β - ζ * β'‖ ^ 2 = 0 ∨ ‖β - ζ * β'‖ ^ 2 = 1) →
      (‖β‖ ^ 2 = 1 / 3 ∧ ‖β'‖ ^ 2 = 1 / 3) := by
    intro ζ₀ ζ he hn hd hζ
    have hb'n : 0 < ‖β'‖ := norm_pos_iff.mpr hb'
    have : ‖β - ζ * β'‖ ^ 2 = 3 * ‖β'‖ ^ 2 := by
      rw [he, ← sub_mul, norm_mul, mul_pow, hd]
    rw [this] at hζ
    have hβ : ‖β‖ = ‖β'‖ := by rw [he, norm_mul, hn, one_mul]
    rcases hζ with hζ | hζ
    · nlinarith
    · rw [hβ]; constructor <;> linarith
  have hω1 : ‖omega‖ = 1 := by
    have := congrArg norm hω3; rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hω2 : ‖omega ^ 2‖ = 1 := by rw [norm_pow, hω1, one_pow]
  have heq : ∀ ζ : ℂ, ‖β - ζ * β'‖ ^ 2 = 0 → β = ζ * β' := fun ζ h0 => by
    have := sq_eq_zero_iff.mp h0; rwa [norm_eq_zero, sub_eq_zero] at this
  have hd' : ‖omega - 1‖ ^ 2 = 3 := by rw [← norm_neg, neg_sub]; exact d1
  have hd'' : ‖omega ^ 2 - 1‖ ^ 2 = 3 := by rw [← norm_neg, neg_sub]; exact d2
  rcases h 1 (one_pow 3) with e1 | e1
  · exact Or.inl (hzero 1 omega (by simpa using heq 1 e1) (by simp) d1 (h omega hω3))
  rcases h omega hω3 with e2 | e2
  · exact Or.inl (hzero omega 1 (heq _ e2) hω1 hd' (h 1 (one_pow 3)))
  rcases h (omega ^ 2) hω6 with e3 | e3
  · exact Or.inl (hzero (omega ^ 2) 1 (heq _ e3) hω2 hd'' (h 1 (one_pow 3)))
  right
  linarith

/-- **Frame lemma for `D_n^{(3)}`.** Let `f` be an orthonormal family with at least four members
and `a` a unit vector such that `|(a, f i - ζ f j)|² ∈ {0, 1}` for all `i ≠ j` and all cube roots
of unity `ζ`. Then `a` is orthogonal to all `f i`, or `|(a, f i)| = 1` for one `i` and
`(a, f j) = 0` for the others. -/
theorem frame_three {ι : Type*} [Fintype ι] {f : ι → V} (hf : Orthonormal ℂ f) {a : V}
    (ha : ‖a‖ = 1) (h4 : 4 ≤ Fintype.card ι)
    (hbad : ∀ i j, i ≠ j → ∀ ζ : ℂ, ζ ^ 3 = 1 →
      ‖inner ℂ a (f i - ζ • f j)‖ ^ 2 = 0 ∨ ‖inner ℂ a (f i - ζ • f j)‖ ^ 2 = 1) :
    (∀ i, inner ℂ a (f i) = 0) ∨
      ∃ i, ‖inner ℂ a (f i)‖ = 1 ∧ ∀ j, j ≠ i → inner ℂ a (f j) = 0 := by
  have h4' : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h4
  refine frame_of_pair hf ha (by omega) (c := 1 / 3) (by linarith) fun i j hij => ?_
  refine pair_three fun ζ hζ => ?_
  have := hbad i j hij ζ hζ
  rwa [inner_sub_right, inner_smul_right] at this

end Frames

section Counts

/-- The number of pairs `i < j` in `Fin n`. -/
theorem card_pairs_lt (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n.choose 2 := by
  set A := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  set B := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_)
      (fun q hq => ⟨q.swap, ?_, by simp⟩)
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢; exact hp
    · exact Prod.swap_injective h
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hq ⊢; exact hq
  have hoff : (Finset.univ : Finset (Fin n)).offDiag = A ∪ B := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union, A, B,
      Finset.mem_filter]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt (fun h => (ne_of_lt h).symm)⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    exact lt_asymm hpA.2 hpB.2
  have h2 := Finset.offDiag_card (Finset.univ : Finset (Fin n))
  rw [hoff, Finset.card_union_of_disjoint hdisj, ← hAB, Finset.card_univ, Fintype.card_fin] at h2
  rw [Nat.choose_two_right]
  have : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_one]
  omega

variable {n : ℕ} {f : Fin n → V}

omit [FiniteDimensional ℂ V] in
/-- The line `ℂ (f h - ζ f j)`, `ζ ≠ 0`, determines `h < j` and `ζ`. -/
theorem eq_of_span_sub_eq (hf : Orthonormal ℂ f) {h j h' j' : Fin n} (hhj : h < j)
    (hhj' : h' < j') {ζ ζ' : ℂ} (hζ : ζ ≠ 0)
    (heq : (ℂ ∙ (f h - ζ • f j)) = ℂ ∙ (f h' - ζ' • f j')) : h = h' ∧ j = j' ∧ ζ = ζ' := by
  have hff : ∀ i k, inner ℂ (f i) (f k) = if i = k then (1 : ℂ) else 0 := fun i k =>
    orthonormal_iff_ite.mp hf i k
  have hmem : f h - ζ • f j ∈ ℂ ∙ (f h' - ζ' • f j') := heq ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hco : ∀ i, ((if i = h then (1 : ℂ) else 0) - ζ * (if i = j then 1 else 0)) =
      c * ((if i = h' then 1 else 0) - ζ' * (if i = j' then 1 else 0)) := fun i => by
    have := congrArg (inner ℂ (f i)) hc
    rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right,
      hff, hff, hff, hff] at this
    exact this.symm
  have hmem' : ∀ i, (i = h ∨ i = j) → i = h' ∨ i = j' := by
    intro i hi
    by_contra hne; push Not at hne
    have := hco i
    simp only [hne.1, hne.2, if_false, mul_zero, sub_zero] at this
    rcases hi with rfl | rfl
    · simp [ne_of_lt hhj] at this
    · simp [(ne_of_lt hhj).symm, hζ] at this
  have e1 : h = h' := by
    rcases hmem' h (Or.inl rfl) with e | e
    · exact e
    · rcases hmem' j (Or.inr rfl) with e' | e'
      · exfalso
        have h0 := hhj'
        rw [← e', ← e] at h0
        exact lt_asymm hhj h0
      · exact absurd (e.trans e'.symm) (ne_of_lt hhj)
  subst e1
  have e2 : j = j' := by
    rcases hmem' j (Or.inr rfl) with e | e
    · exact absurd e (ne_of_lt hhj).symm
    · exact e
  subst e2
  have hcc : c = 1 := by simpa [ne_of_lt hhj] using (hco h).symm
  have h2 := hco j
  simp [(ne_of_lt hhj).symm, hcc] at h2
  exact ⟨rfl, rfl, h2⟩

omit [FiniteDimensional ℂ V] in
/-- **The number of lines of `D_n^{(k)}`.** -/
theorem ncard_dLines (hf : Orthonormal ℂ f) {k : ℕ} (hk : 0 < k) :
    (dLines f k).ncard = k * n.choose 2 := by
  classical
  set P := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  set R := Polynomial.nthRootsFinset k (1 : ℂ)
  have hR : ∀ ζ, ζ ∈ R ↔ ζ ^ k = 1 := fun ζ => Polynomial.mem_nthRootsFinset hk 1
  have hRcard : R.card = k :=
    (Complex.isPrimitiveRoot_exp k (by omega)).card_nthRootsFinset
  set φ : (Fin n × Fin n) × ℂ → Submodule ℂ V := fun x => ℂ ∙ (f x.1.1 - x.2 • f x.1.2)
  have himage : dLines f k = φ '' ((P ×ˢ R : Finset _) : Set _) := by
    ext ℓ
    simp only [dLines, Set.mem_setOf_eq, Set.mem_image, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and, hR, φ, Prod.exists]
    constructor
    · rintro ⟨h, j, hhj, ζ, hζ, rfl⟩
      rcases lt_or_gt_of_ne hhj with hlt | hgt
      · exact ⟨h, j, ζ, ⟨hlt, hζ⟩, rfl⟩
      · have hζ0 : ζ ≠ 0 := by rintro rfl; simp [zero_pow (by omega : k ≠ 0)] at hζ
        refine ⟨j, h, ζ⁻¹, ⟨hgt, by rw [inv_pow, hζ, inv_one]⟩, ?_⟩
        rw [show f h - ζ • f j = (-ζ) • (f j - ζ⁻¹ • f h) by
          rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hζ0]
          module]
        exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 (-ζ) (neg_ne_zero.mpr hζ0))
          (f j - ζ⁻¹ • f h)).symm
    · rintro ⟨h, j, ζ, ⟨hlt, hζ⟩, rfl⟩
      exact ⟨h, j, ne_of_lt hlt, ζ, hζ, rfl⟩
  rw [himage, Set.InjOn.ncard_image ?_, Set.ncard_coe_finset, Finset.card_product, hRcard,
    card_pairs_lt, mul_comm]
  rintro ⟨⟨h, j⟩, ζ⟩ hx ⟨⟨h', j'⟩, ζ'⟩ hx' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, P, Finset.mem_filter,
    Finset.mem_univ, true_and, hR] at hx hx'
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp [zero_pow (by omega : k ≠ 0)] at hx
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_span_sub_eq hf hx.1 hx'.1 hζ0 heq
  rfl

omit [FiniteDimensional ℂ V] in
theorem span_ne_span_sub (hf : Orthonormal ℂ f) {i h j : Fin n} (hhj : h ≠ j) {ζ : ℂ}
    (hζ : ζ ≠ 0) : ℂ ∙ f i ≠ ℂ ∙ (f h - ζ • f j) := by
  intro heq
  have hff : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self (f i) :
    f i ∈ ℂ ∙ (f h - ζ • f j))
  have hfi : f i ≠ 0 := hf.ne_zero i
  have h1 := congrArg (inner ℂ (f h)) hc
  have h2 := congrArg (inner ℂ (f j)) hc
  simp only [inner_smul_right, inner_sub_right, hff, if_pos rfl, if_neg hhj, if_neg hhj.symm,
    if_true] at h1 h2
  by_cases hih : i = h
  · subst hih
    rw [if_neg hhj.symm] at h2
    have : c = 0 := by
      have : c * ζ = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_right hζ
    rw [this, zero_smul] at hc; exact hfi hc.symm
  · rw [if_neg (Ne.symm hih)] at h1
    have : c = 0 := by linear_combination h1
    rw [this, zero_smul] at hc; exact hfi hc.symm

omit [FiniteDimensional ℂ V] in
/-- `|B_n^{(k)}| = k (n choose 2) + n`. -/
theorem ncard_bLines (hf : Orthonormal ℂ f) {k : ℕ} (hk : 0 < k) (hn : 2 ≤ n) :
    (bLines f k).ncard = k * n.choose 2 + n := by
  have hD := ncard_dLines hf hk
  have hfinD : (dLines f k).Finite := Set.finite_of_ncard_ne_zero (by
    rw [hD]; exact Nat.mul_ne_zero hk.ne' (Nat.choose_pos hn).ne')
  have hinj : Function.Injective fun i => ℂ ∙ f i := by
    intro i j hij
    by_contra hne
    have hff := orthonormal_iff_ite.mp hf
    have hij' : ℂ ∙ f i = ℂ ∙ f j := hij
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (hij' ▸ mem_span_singleton_self (f i) :
      f i ∈ ℂ ∙ f j)
    have := congrArg (inner ℂ (f j)) hc
    rw [inner_smul_right, hff, hff, if_pos rfl, if_neg (Ne.symm hne)] at this
    have hc0 : c = 0 := by linear_combination this
    rw [hc0, zero_smul] at hc; exact hf.ne_zero i hc.symm
  rw [bLines, Set.ncard_union_eq ?_ hfinD (Set.finite_range _), hD,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.disjoint_left]
  rintro _ ⟨h, j, hhj, ζ, hζ, rfl⟩ ⟨i, hi⟩
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hk.ne'] at hζ
  exact span_ne_span_sub hf hhj hζ0 hi

end Counts

section Monomial

variable {L : Set (Submodule ℂ V)}

/-- If `r_m ∈ W(L)` and the unit vectors of `m` and some `ℓ ∈ L` have `|(a, x)|² = 1/4`, then
`m ∈ L`. -/
theorem mem_of_quarter (hfin : L.Finite) (hsys : IsLineSystem L) (hstar : IsStarClosed L)
    (hind : ¬ IsDecomposable L) (hspan : sSup L = ⊤) [Nontrivial V] {a x : V} (ha : ‖a‖ = 1)
    (hx : ‖x‖ = 1) (hmW : lineReflection (ℂ ∙ a) ∈ lineReflectionGroup L) (hℓ : ℂ ∙ x ∈ L)
    (hq : ‖inner ℂ x a‖ ^ 2 = 1 / 4) : ℂ ∙ a ∈ L := by
  have : Finite (lineReflectionGroup L) := finite_lineReflectionGroup hfin hsys hstar hind hspan
  have hℓW : lineReflection (ℂ ∙ x) ∈ lineReflectionGroup L := Subgroup.subset_closure ⟨_, hℓ, rfl⟩
  have hfo : IsOfFinOrder (lineReflection (ℂ ∙ x) * lineReflection (ℂ ∙ a)) :=
    (lineReflectionGroup L).subtype.isOfFinOrder
      (isOfFinOrder_of_finite (⟨_, Subgroup.mul_mem _ hℓW hmW⟩ : lineReflectionGroup L))
  have h3 := (orderOf_lineReflection_mul hx ha hfo).2.1.mpr hq
  refine mem_of_odd_orderOf hfin hstar hsys (finrank_span_singleton (by rintro rfl; simp at ha))
    hmW hℓ ?_
  rw [h3]; exact ⟨1, rfl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℂ V] in
/-- The unit vector of the line `ℂ (b i - θ b j)`, `|θ| = 1`. -/
theorem norm_sub_smul_div (b : OrthonormalBasis ι ℂ V) {i j : ι} (hij : i ≠ j) {θ : ℂ}
    (hθ : ‖θ‖ = 1) : ‖((√2 : ℝ)⁻¹ : ℂ) • (b i - θ • b j)‖ = 1 := by
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have h2 : ‖b i - θ • b j‖ ^ 2 = 2 := by
    have := @inner_self_eq_norm_sq_to_K ℂ V _ _ _ (b i - θ • b j)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, hbb, hbb, hbb, hbb, if_pos rfl, if_pos rfl,
      if_neg hij, if_neg (Ne.symm hij)] at this
    have hθθ : starRingEnd ℂ θ * θ = 1 := by rw [Complex.conj_mul', hθ]; simp
    have : ((‖b i - θ • b j‖ ^ 2 : ℝ) : ℂ) = 2 := by
      push_cast; linear_combination -this + hθθ
    exact_mod_cast this
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr two_pos), ← Real.sqrt_sq (norm_nonneg (b i - θ • b j)), h2,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne']

omit [FiniteDimensional ℂ V] in
/-- Two lines of `D^{(m)}(b)` sharing exactly one index are at `60°`. -/
theorem quarter_of_share (b : OrthonormalBasis ι ℂ V) {i j k l : ι} {θ φ : ℂ} (hθ : ‖θ‖ = 1)
    (hφ : ‖φ‖ = 1) (hij : i ≠ j) (hkl : k ≠ l)
    (hshare : (i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k)) :
    ‖inner ℂ (((√2 : ℝ)⁻¹ : ℂ) • (b i - θ • b j)) (((√2 : ℝ)⁻¹ : ℂ) • (b k - φ • b l))‖ ^ 2 =
      1 / 4 := by
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hs : ((√2 : ℝ)⁻¹ : ℂ) * ((√2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, hbb, hbb, hbb, hbb]
  simp only [Complex.conj_ofReal, map_inv₀]
  rcases hshare with ⟨rfl, hjl⟩ | ⟨rfl, hik⟩
  · rw [if_pos rfl, if_neg hkl, if_neg (Ne.symm hij), if_neg hjl]
    simp only [mul_zero, sub_zero, mul_one]
    rw [hs, norm_div, norm_one, Complex.norm_two]; norm_num
  · rw [if_neg hik, if_neg hij, if_neg (Ne.symm hkl), if_pos rfl]
    simp only [mul_zero, zero_sub, sub_zero, mul_one, zero_sub, sub_neg_eq_add, zero_add,
      neg_neg]
    rw [← mul_assoc, hs, norm_mul, norm_mul, Complex.norm_conj, hθ, hφ, norm_div, norm_one,
      Complex.norm_two]
    norm_num

/-- **Imprimitive `W(L)`.** If `W(L)` is imprimitive and `dim V ≥ 3`, then in some orthonormal
basis `b` and for some `m > 1`, `L` contains `D^{(m)}(b)` and is contained in `D^{(m)}(b)` together
with the coordinate lines. -/
theorem dLines_subset_of_imprimitive (hfin : L.Finite) (hsys : IsLineSystem L)
    (hstar : IsStarClosed L) (hind : ¬ IsDecomposable L) (hspan : sSup L = ⊤)
    (hV : 3 ≤ finrank ℂ V)
    (himp : IsImprimitive (linMaps (lineReflectionGroup L : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (m : ℕ), 1 < m ∧ dLines b m ⊆ L ∧
      L ⊆ dLines b m ∪ Set.range (fun i => ℂ ∙ b i) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ V)
  obtain ⟨hW, hirr, -⟩ := lineReflectionGroup_spec hfin hsys hstar hind hspan
  obtain ⟨-, b, m, p, hm1, hpm, hG⟩ := exists_eq_monomialGroup hW hirr himp
  have hm0 : 0 < m := by omega
  -- Every line of `L` is a root line of `G(m, p, n)`.
  have hcoord : L ⊆ dLines b m ∪ Set.range (fun i => ℂ ∙ b i) := by
    intro ℓ hℓ
    have hrW : lineReflection ℓ ∈ monomialGroup b m p :=
      hG ▸ Subgroup.subset_closure ⟨ℓ, hℓ, rfl⟩
    have hr := isReflection_lineReflection (hsys ℓ hℓ)
    have hrange := range_one_sub_lineReflection (hsys ℓ hℓ)
    rcases (isReflection_iff_of_mem_monomialGroup b hm0 hrW).mp hr with
      ⟨i, θ, hθ1, -, hri, hrk⟩ | ⟨i, j, θ, hij, hθ, hri, hrj, hrk⟩
    · right
      refine ⟨i, ?_⟩
      rw [← hrange]
      refine (range_eq_span_of_le b (fun k => ?_) ⟨i, ?_⟩).symm
      · by_cases hki : k = i
        · subst hki
          simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, hri]
          exact Submodule.mem_span_singleton.mpr ⟨1 - θ, by module⟩
        · simp [hrk k hki]
      · simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, hri]
        rw [← one_smul ℂ (b i), smul_smul, mul_one, ← sub_smul]
        exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm hθ1)) (b.orthonormal.ne_zero i)
    · left
      have hθ0 : θ ≠ 0 := ne_zero_of_apply_basis_eq b hri
      exact ⟨i, j, hij, θ, hθ, by rw [← hrange, range_one_sub_of_swap b hij hθ0 hri hrj hrk]⟩
  refine ⟨b, m, hm1, ?_, hcoord⟩
  -- The reflections of `D^{(m)}(b)` lie in `W(L)`.
  have hDW : ∀ ℓ ∈ dLines b m, lineReflection ℓ ∈ lineReflectionGroup L := by
    intro ℓ hℓ
    rw [hG]
    have h1 : lineReflection ℓ ∈ monomialGroup b m m := by
      rw [← (dLines_spec b hm0).2.2]; exact Subgroup.subset_closure ⟨ℓ, hℓ, rfl⟩
    obtain ⟨σ, t, ht, hprod, hg⟩ := h1
    refine ⟨σ, t, ht, ?_, hg⟩
    rw [Nat.div_self hm0, pow_one] at hprod
    rw [hprod, one_pow]
  -- Some line of `L` lies in `D^{(m)}(b)`.
  obtain ⟨ℓ₀, hℓ₀L, hℓ₀D⟩ : ∃ ℓ ∈ L, ℓ ∈ dLines b m := by
    by_contra! hno
    have hsub : ∀ ℓ ∈ L, ∃ i, ℓ = ℂ ∙ b i := fun ℓ hℓ => by
      rcases hcoord hℓ with h | ⟨i, hi⟩
      · exact absurd h (hno ℓ hℓ)
      · exact ⟨i, hi.symm⟩
    obtain ⟨ℓ₁, hℓ₁⟩ : L.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, sSup_empty] at hspan
      exact bot_ne_top hspan
    apply hind
    refine ⟨{ℓ₁}, L \ {ℓ₁}, by simp [hℓ₁], by simp, by simp, ?_, ?_⟩
    · by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at h
      have : sSup L ≤ ℓ₁ := sSup_le fun ℓ hℓ => by rw [Set.mem_singleton_iff.mp (h hℓ)]
      rw [hspan] at this
      have := Submodule.finrank_mono this
      rw [finrank_top, hsys ℓ₁ hℓ₁] at this
      omega
    · rintro a ha c ⟨hc, hca⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      obtain ⟨i, hi⟩ := hsub _ hℓ₁
      obtain ⟨j, hj⟩ := hsub c hc
      have hij : i ≠ j := fun e => hca (by rw [Set.mem_singleton_iff, hi, hj, e])
      rw [hi, hj, Submodule.isOrtho_span]
      rintro _ rfl _ rfl
      exact b.orthonormal.2 hij
  obtain ⟨i₀, j₀, hij₀, θ₀, hθ₀, rfl⟩ := hℓ₀D
  -- Chains of lines at `60°`.
  set u : Fin (finrank ℂ V) → Fin (finrank ℂ V) → ℂ → V :=
    fun i j ζ => ((√2 : ℝ)⁻¹ : ℂ) • (b i - ζ • b j)
  have hs0 : ((√2 : ℝ)⁻¹ : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr (two_pos : (0 : ℝ) < 2); exact_mod_cast (inv_pos.mpr this).ne'
  have hu : ∀ i j ζ, ℂ ∙ u i j ζ = ℂ ∙ (b i - ζ • b j) := fun i j ζ =>
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0) _
  have hnorm : ∀ {ζ : ℂ}, ζ ^ m = 1 → ‖ζ‖ = 1 := fun h => norm_eq_one_of_pow hm0 h
  have step : ∀ {i j k l : Fin (finrank ℂ V)} {θ φ : ℂ}, θ ^ m = 1 → φ ^ m = 1 → i ≠ j →
      k ≠ l → ((i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k)) → ℂ ∙ (b i - θ • b j) ∈ L →
      ℂ ∙ (b k - φ • b l) ∈ L := by
    intro i j k l θ φ hθ hφ hij hkl hsh hin
    have h := mem_of_quarter hfin hsys hstar hind hspan (a := u k l φ) (x := u i j θ)
      (norm_sub_smul_div b hkl (hnorm hφ)) (norm_sub_smul_div b hij (hnorm hθ))
      (by rw [hu]; exact hDW _ ⟨k, l, hkl, φ, hφ, rfl⟩) (by rw [hu]; exact hin)
      (quarter_of_share b (hnorm hθ) (hnorm hφ) hij hkl hsh)
    rwa [hu] at h
  have hn3 : ∀ x y : Fin (finrank ℂ V), ∃ z, z ≠ x ∧ z ≠ y := fun x y => by
    by_contra! h
    have : (Finset.univ : Finset (Fin (finrank ℂ V))) ⊆ {x, y} := fun z _ => by
      by_cases hz : z = x
      · simp [hz]
      · simp [h z hz]
    have := (Finset.card_le_card this).trans (Finset.card_le_two (a := x) (b := y))
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  -- All lines through `i₀`.
  have S12 : ∀ l, l ≠ i₀ → ∀ φ : ℂ, φ ^ m = 1 → ℂ ∙ (b i₀ - φ • b l) ∈ L := by
    intro l hl φ hφ
    by_cases hlj : l = j₀
    · subst hlj
      obtain ⟨z, hz1, hz2⟩ := hn3 i₀ l
      have hz : ℂ ∙ (b i₀ - (1 : ℂ) • b z) ∈ L :=
        step hθ₀ (one_pow m) hij₀ (Ne.symm hz1) (Or.inl ⟨rfl, Ne.symm hz2⟩) hℓ₀L
      exact step (one_pow m) hφ (Ne.symm hz1) hij₀ (Or.inl ⟨rfl, hz2⟩) hz
    · exact step hθ₀ hφ hij₀ (Ne.symm hl) (Or.inl ⟨rfl, Ne.symm hlj⟩) hℓ₀L
  rintro _ ⟨h, j, hhj, ζ, hζ, rfl⟩
  by_cases hh : h = i₀
  · subst hh; exact S12 j (Ne.symm hhj) ζ hζ
  by_cases hj : j = i₀
  · subst hj
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp [zero_pow (by omega : m ≠ 0)] at hζ
    have : ℂ ∙ (b h - ζ • b j) = ℂ ∙ (b j - ζ⁻¹ • b h) := by
      rw [show b h - ζ • b j = (-ζ) • (b j - ζ⁻¹ • b h) by
        rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hζ0]; module]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (-ζ) (neg_ne_zero.mpr hζ0)) _
    rw [this]
    exact S12 h hh ζ⁻¹ (by rw [inv_pow, hζ, inv_one])
  · have hj' : ℂ ∙ (b i₀ - (1 : ℂ) • b j) ∈ L := S12 j hj 1 (one_pow m)
    exact step (one_pow m) hζ (Ne.symm hj) hhj (Or.inr ⟨rfl, Ne.symm hh⟩) hj'

end Monomial

section FrameLines

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

omit [FiniteDimensional ℂ V] [Fintype ι] in
/-- The coordinates of `f i - ζ f j`. -/
theorem inner_frame_sub (hf : Orthonormal ℂ f) (p i j : ι) (ζ : ℂ) :
    inner ℂ (f p) (f i - ζ • f j) = (if p = i then 1 else 0) - ζ * (if p = j then 1 else 0) := by
  rw [inner_sub_right, inner_smul_right, orthonormal_iff_ite.mp hf, orthonormal_iff_ite.mp hf]

omit [FiniteDimensional ℂ V] [Fintype ι] in
/-- Lines of `D^{(k)}(f)` whose index pairs share exactly one index are not orthogonal. -/
theorem not_isOrtho_of_share (hf : Orthonormal ℂ f) {i j p q : ι} {ζ φ : ℂ} (hζ : ζ ≠ 0)
    (hφ : φ ≠ 0) (hij : i ≠ j) (hpq : p ≠ q)
    (hsh : (i = p ∧ j ≠ q) ∨ (i = q ∧ j ≠ p) ∨ (j = p ∧ i ≠ q) ∨ (j = q ∧ i ≠ p)) :
    ¬ (ℂ ∙ (f i - ζ • f j)) ⟂ ℂ ∙ (f p - φ • f q) := by
  intro h
  have h0 := (Submodule.isOrtho_span.mp h) rfl rfl
  have hff := orthonormal_iff_ite.mp hf
  rw [inner_sub_left, inner_smul_left, inner_frame_sub hf, inner_frame_sub hf] at h0
  rcases hsh with ⟨rfl, hjq⟩ | ⟨rfl, hjp⟩ | ⟨rfl, hiq⟩ | ⟨rfl, hip⟩
  · simp [hpq, Ne.symm hij, hjq] at h0
  · simp [Ne.symm hpq, Ne.symm hij, hjp, hφ] at h0
  · simp [hiq, hij, hpq, hζ] at h0
  · simp [hip, hij, Ne.symm hpq, hζ, hφ] at h0

/-- A line system containing `D^{(k)}(f)`, `k ≥ 2`, with at least three indices, in which every
line is non-orthogonal to a line of `D^{(k)}(f)` or to a line which is, is indecomposable. -/
theorem not_isDecomposable_of_frame (hf : Orthonormal ℂ f) {k : ℕ} (hk : 0 < k)
    (h3 : 3 ≤ Fintype.card ι) {L : Set (Submodule ℂ V)} (hD : dLines f k ⊆ L)
    (hconn : ∀ ℓ ∈ L, (∃ d ∈ dLines f k, ¬ ℓ ⟂ d) ∨
      ∃ c ∈ L, ¬ ℓ ⟂ c ∧ ∃ d ∈ dLines f k, ¬ c ⟂ d) : ¬ IsDecomposable L := by
  rintro ⟨A, B, hAB, hdisj, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, horth⟩
  have hmemL : ∀ ℓ, ℓ ∈ L ↔ ℓ ∈ A ∨ ℓ ∈ B := fun ℓ => by rw [← hAB]; rfl
  -- Non-orthogonal lines lie in the same part.
  have hsame : ∀ ℓ ∈ L, ∀ ℓ' ∈ L, ¬ ℓ ⟂ ℓ' → (ℓ ∈ A ↔ ℓ' ∈ A) := by
    intro ℓ hℓ ℓ' hℓ' hno
    constructor
    · intro hA
      rcases (hmemL ℓ').mp hℓ' with h | h
      · exact h
      · exact absurd (horth ℓ hA ℓ' h) hno
    · intro hA
      rcases (hmemL ℓ).mp hℓ with h | h
      · exact h
      · exact absurd (horth ℓ' hA ℓ h).symm hno
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    obtain ⟨c, hc⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
      by_contra! h
      have : (Finset.univ : Finset ι) ⊆ {a, b} := fun z _ => by
        by_cases hz : z = a
        · simp [hz]
        · simp [h z hz]
      have := (Finset.card_le_card this).trans (Finset.card_le_two (a := a) (b := b))
      rw [Finset.card_univ] at this; omega
    exact ⟨a, b, c, hab, Ne.symm hc.1, Ne.symm hc.2⟩
  have hroot : ∀ {ζ : ℂ}, ζ ^ k = 1 → ζ ≠ 0 := fun h h0 => by
    rw [h0, zero_pow (by omega)] at h; exact zero_ne_one h
  set d₀ := ℂ ∙ (f a - (1 : ℂ) • f b)
  have hd₀ : d₀ ∈ L := hD ⟨a, b, hab, 1, one_pow k, rfl⟩
  have hDl : ∀ {i j : ι}, i ≠ j → ℂ ∙ (f i - (1 : ℂ) • f j) ∈ L := fun h =>
    hD ⟨_, _, h, 1, one_pow k, rfl⟩
  -- All lines of `D^{(k)}(f)` lie in the part of `d₀`.
  have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have hDsame : ∀ d ∈ dLines f k, (d ∈ A ↔ d₀ ∈ A) := by
    rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
    have hd : ℂ ∙ (f i - ζ • f j) ∈ L := hD ⟨i, j, hij, ζ, hζ, rfl⟩
    have hz := hroot hζ
    have nos := fun {i j p q : ι} {ζ φ : ℂ} (h1 : ζ ≠ 0) (h2 : φ ≠ 0) (h3 : i ≠ j) (h4 : p ≠ q)
      (h5 : (i = p ∧ j ≠ q) ∨ (i = q ∧ j ≠ p) ∨ (j = p ∧ i ≠ q) ∨ (j = q ∧ i ≠ p)) =>
      not_isOrtho_of_share hf h1 h2 h3 h4 h5
    by_cases hia : i = a
    · rw [hia] at hd hij ⊢
      by_cases hjb : j = b
      · rw [hjb] at hd hij ⊢
        have hm := hDl hac
        exact (hsame _ hd _ hm (nos hz h1 hab hac (Or.inl ⟨rfl, hbc⟩))).trans
          (hsame _ hm _ hd₀ (nos h1 h1 hac hab (Or.inl ⟨rfl, Ne.symm hbc⟩)))
      · exact hsame _ hd _ hd₀ (nos hz h1 hij hab (Or.inl ⟨rfl, hjb⟩))
    by_cases hib : i = b
    · rw [hib] at hd hij ⊢
      by_cases hja : j = a
      · rw [hja] at hd hij ⊢
        have hm := hDl hbc
        exact (hsame _ hd _ hm (nos hz h1 (Ne.symm hab) hbc (Or.inl ⟨rfl, hac⟩))).trans
          (hsame _ hm _ hd₀ (nos h1 h1 hbc hab (Or.inr (Or.inl ⟨rfl, Ne.symm hac⟩))))
      · exact hsame _ hd _ hd₀ (nos hz h1 hij hab (Or.inr (Or.inl ⟨rfl, hja⟩)))
    by_cases hja : j = a
    · rw [hja] at hd hij ⊢
      exact hsame _ hd _ hd₀ (nos hz h1 hij hab (Or.inr (Or.inr (Or.inl ⟨rfl, hib⟩))))
    by_cases hjb : j = b
    · rw [hjb] at hd hij ⊢
      exact hsame _ hd _ hd₀ (nos hz h1 hij hab (Or.inr (Or.inr (Or.inr ⟨rfl, hia⟩))))
    have hm := hDl hia
    exact (hsame _ hd _ hm (nos hz h1 hij hia (Or.inl ⟨rfl, hja⟩))).trans
      (hsame _ hm _ hd₀ (nos h1 h1 hia hab (Or.inr (Or.inr (Or.inl ⟨rfl, hib⟩)))))
  -- Every line lies in the part of `d₀`.
  have hall : ∀ ℓ ∈ L, (ℓ ∈ A ↔ d₀ ∈ A) := by
    intro ℓ hℓ
    rcases hconn ℓ hℓ with ⟨d, hd, hno⟩ | ⟨c', hc', hno, d, hd, hno'⟩
    · exact (hsame _ hℓ _ (hD hd) hno).trans (hDsame d hd)
    · exact (hsame _ hℓ _ hc' hno).trans ((hsame _ hc' _ (hD hd) hno').trans (hDsame d hd))
  have ha := (hall a₀ ((hmemL a₀).mpr (Or.inl ha₀))).mp ha₀
  have hb := (hall b₀ ((hmemL b₀).mpr (Or.inr hb₀))).mpr ha
  exact Set.disjoint_left.mp hdisj hb hb₀

/-- The span of the lines of `D^{(k)}(f)`, `k ≥ 2`, contains every `f i`. -/
theorem mem_sSup_dLines (hf : Orthonormal ℂ f) {k : ℕ} (hk : 2 ≤ k) (h2 : 2 ≤ Fintype.card ι)
    (i : ι) : f i ∈ sSup (dLines f k) := by
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    by_cases ha : a = i
    · exact ⟨b, fun h => hab (ha.trans h.symm)⟩
    · exact ⟨a, ha⟩
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have m1 : f j - (1 : ℂ) • f i ∈ sSup (dLines f k) :=
    Submodule.mem_sSup_of_mem (show ℂ ∙ (f j - (1 : ℂ) • f i) ∈ dLines f k from
      ⟨j, i, hj, 1, one_pow k, rfl⟩) (Submodule.mem_span_singleton_self _)
  have m2 : f j - ζ • f i ∈ sSup (dLines f k) :=
    Submodule.mem_sSup_of_mem (show ℂ ∙ (f j - ζ • f i) ∈ dLines f k from
      ⟨j, i, hj, ζ, hζ.pow_eq_one, rfl⟩) (Submodule.mem_span_singleton_self _)
  have : (ζ - 1) • f i ∈ sSup (dLines f k) := by
    have := Submodule.sub_mem _ m1 m2
    rwa [show f j - (1 : ℂ) • f i - (f j - ζ • f i) = (ζ - 1) • f i by module] at this
  have := Submodule.smul_mem _ (ζ - 1)⁻¹ this
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hζ1), one_smul] at this

end FrameLines

section LatticeLines

variable {Λ : Set V}

omit [FiniteDimensional ℂ V] in
theorem exists_smul_root {ℓ : Submodule ℂ V} (h : ℓ ∈ latticeLines Λ) {x : V} (hx : x ∈ ℓ) :
    ∃ r ∈ Λ, inner ℂ r r = (2 : ℂ) ∧ ∃ c : ℂ, x = c • r := by
  obtain ⟨r, ⟨hr, hrr⟩, rfl⟩ := h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨r, hr, hrr, c, rfl⟩

omit [FiniteDimensional ℂ V] in
/-- Over `ℤ`, vectors on three lines of a lattice have a real triple product
`(x₁, x₂)(x₂, x₃)(x₃, x₁)`. -/
theorem triple_real_of_bot (hΛ : IsIntegralLattice ⊥ Λ) {ℓ₁ ℓ₂ ℓ₃ : Submodule ℂ V}
    (h₁ : ℓ₁ ∈ latticeLines Λ) (h₂ : ℓ₂ ∈ latticeLines Λ) (h₃ : ℓ₃ ∈ latticeLines Λ)
    {x₁ x₂ x₃ : V} (hx₁ : x₁ ∈ ℓ₁) (hx₂ : x₂ ∈ ℓ₂) (hx₃ : x₃ ∈ ℓ₃) :
    (inner ℂ x₁ x₂ * inner ℂ x₂ x₃ * inner ℂ x₃ x₁).im = 0 := by
  obtain ⟨r₁, hr₁, -, c₁, rfl⟩ := exists_smul_root h₁ hx₁
  obtain ⟨r₂, hr₂, -, c₂, rfl⟩ := exists_smul_root h₂ hx₂
  obtain ⟨r₃, hr₃, -, c₃, rfl⟩ := exists_smul_root h₃ hx₃
  obtain ⟨n₁, hn₁⟩ := Subring.mem_bot.mp (hΛ.inner_mem _ hr₁ _ hr₂)
  obtain ⟨n₂, hn₂⟩ := Subring.mem_bot.mp (hΛ.inner_mem _ hr₂ _ hr₃)
  obtain ⟨n₃, hn₃⟩ := Subring.mem_bot.mp (hΛ.inner_mem _ hr₃ _ hr₁)
  have e : inner ℂ (c₁ • r₁) (c₂ • r₂) * inner ℂ (c₂ • r₂) (c₃ • r₃) *
      inner ℂ (c₃ • r₃) (c₁ • r₁) =
      ((‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 * ‖c₃‖ ^ 2 * (n₁ * n₂ * n₃) : ℝ) : ℂ) := by
    simp only [inner_smul_left, inner_smul_right, ← hn₁, ← hn₂, ← hn₃]
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul', ← Complex.conj_mul']
    ring
  rw [e, Complex.ofReal_im]

omit [FiniteDimensional ℂ V] in
/-- Unit vectors on two lines of an integral lattice over a ring `O` without elements of
absolute value `√2` are never at `45°`. -/
theorem normSq_inner_ne_half {O : Subring ℂ} (hΛ : IsIntegralLattice O Λ)
    (hO : ∀ z ∈ O, ‖z‖ ^ 2 ≠ 2) {ℓ ℓ' : Submodule ℂ V}
    (h : ℓ ∈ latticeLines Λ) (h' : ℓ' ∈ latticeLines Λ) {x y : V} (hx : x ∈ ℓ) (hy : y ∈ ℓ')
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) : ‖inner ℂ x y‖ ^ 2 ≠ 1 / 2 := by
  obtain ⟨r, hr, hrr, c, rfl⟩ := exists_smul_root h hx
  obtain ⟨s, hs, hss, d, rfl⟩ := exists_smul_root h' hy
  have hnr : ‖r‖ ^ 2 = 2 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) r; rw [hrr] at h; simpa using h.symm
  have hns : ‖s‖ ^ 2 = 2 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) s; rw [hss] at h; simpa using h.symm
  have hc : ‖c‖ ^ 2 = 1 / 2 := by
    rw [norm_smul] at hx1; nlinarith [norm_nonneg c, norm_nonneg r]
  have hd : ‖d‖ ^ 2 = 1 / 2 := by
    rw [norm_smul] at hy1; nlinarith [norm_nonneg d, norm_nonneg s]
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, mul_pow,
    mul_pow, hc, hd]
  intro h2
  exact hO _ (hΛ.inner_mem _ hr _ hs) (by linarith)

theorem normSq_ne_two_of_mem_bot : ∀ z ∈ (⊥ : Subring ℂ), ‖z‖ ^ 2 ≠ 2 := by
  intro z hz h4
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hz
  rw [Complex.norm_intCast, sq_abs] at h4
  have h5 : n ^ 2 = 2 := by exact_mod_cast h4
  have : n ≤ 1 ∧ -1 ≤ n := by constructor <;> nlinarith
  obtain ⟨h6, h7⟩ := this
  interval_cases n <;> norm_num at h5

theorem normSq_ne_two_of_mem_eisenstein : ∀ z ∈ eisenstein, ‖z‖ ^ 2 ≠ 2 := by
  rintro _ ⟨a, b, rfl⟩ h
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖(a : ℂ) + b * omega‖ ^ 2 = a ^ 2 - a * b + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [omega]
    linear_combination (b : ℝ) ^ 2 * h3 / 4
  rw [hn] at h
  have h' : (a ^ 2 - a * b + b ^ 2 : ℤ) = 2 := by exact_mod_cast h
  have : (a + b) ^ 2 % 3 = 2 % 3 := by
    rw [show (a + b) ^ 2 = 2 + 3 * (a * b) by linear_combination h']
    omega
  have hm : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;>
    simp [pow_two, Int.mul_emod, hm] at this

/-- **Imprimitive groups `W(L)`.** If no two lines of `L` are at `45°` and `W(L)` is
imprimitive, then `L` lies in the lines `D_N^{(m)}` of some orthonormal basis. -/
theorem subset_dLines_of_imprimitive {L : Set (Submodule ℂ V)} (hfin : L.Finite)
    (hsys : IsLineSystem L) (hstar : IsStarClosed L) (hind : ¬ IsDecomposable L)
    (hspan : sSup L = ⊤) (hV : 3 ≤ finrank ℂ V)
    (hhalf : ∀ ℓ ∈ L, ∀ ℓ' ∈ L, ∀ x y : V, x ∈ ℓ → y ∈ ℓ' → ‖x‖ = 1 → ‖y‖ = 1 →
      ‖inner ℂ x y‖ ^ 2 ≠ 1 / 2)
    (himp : IsImprimitive (linMaps (lineReflectionGroup L : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (m : ℕ), 0 < m ∧ L ⊆ dLines b m := by
  obtain ⟨b, m, hm1, hD, hL⟩ := dLines_subset_of_imprimitive hfin hsys hstar hind hspan hV himp
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨b, m, by omega, fun ℓ hℓ => ?_⟩
  rcases hL hℓ with h | ⟨i, rfl⟩
  · exact h
  · exfalso
    obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
      by_cases h : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [h, Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, h⟩
    refine hhalf _ hℓ _ (hD ⟨i, j, hij, 1, one_pow m, rfl⟩) _ _
      (mem_span_singleton_self (b i)) (smul_mem _ ((√2 : ℝ)⁻¹ : ℂ) (mem_span_singleton_self _))
      (b.orthonormal.1 i) (norm_sub_smul_div b hij (by simp)) ?_
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hbb, hbb, if_pos rfl, if_neg hij,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < √2)]
    simp [Real.sq_sqrt]

omit [FiniteDimensional ℂ V] in
/-- Vectors of norm `√2` on three lines of an integral lattice over `O` have triple product in
`O`. -/
theorem triple_mem {O : Subring ℂ} (hΛ : IsIntegralLattice O Λ) {ℓ₁ ℓ₂ ℓ₃ : Submodule ℂ V}
    (h₁ : ℓ₁ ∈ latticeLines Λ) (h₂ : ℓ₂ ∈ latticeLines Λ) (h₃ : ℓ₃ ∈ latticeLines Λ)
    {x₁ x₂ x₃ : V} (hx₁ : x₁ ∈ ℓ₁) (hx₂ : x₂ ∈ ℓ₂) (hx₃ : x₃ ∈ ℓ₃) (hn₁ : ‖x₁‖ ^ 2 = 2)
    (hn₂ : ‖x₂‖ ^ 2 = 2) (hn₃ : ‖x₃‖ ^ 2 = 2) :
    inner ℂ x₁ x₂ * inner ℂ x₂ x₃ * inner ℂ x₃ x₁ ∈ O := by
  obtain ⟨r₁, hr₁, hrr₁, c₁, rfl⟩ := exists_smul_root h₁ hx₁
  obtain ⟨r₂, hr₂, hrr₂, c₂, rfl⟩ := exists_smul_root h₂ hx₂
  obtain ⟨r₃, hr₃, hrr₃, c₃, rfl⟩ := exists_smul_root h₃ hx₃
  have hc : ∀ (c : ℂ) (r : V), inner ℂ r r = (2 : ℂ) → ‖c • r‖ ^ 2 = 2 →
      starRingEnd ℂ c * c = 1 := fun c r hr h => by
    have hr2 : ‖r‖ ^ 2 = 2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) r; rw [hr] at this; simpa using this.symm
    rw [norm_smul, mul_pow, hr2] at h
    rw [Complex.conj_mul']
    exact_mod_cast (show ‖c‖ ^ 2 = 1 by linarith)
  have e : inner ℂ (c₁ • r₁) (c₂ • r₂) * inner ℂ (c₂ • r₂) (c₃ • r₃) *
      inner ℂ (c₃ • r₃) (c₁ • r₁) = (starRingEnd ℂ c₁ * c₁) * (starRingEnd ℂ c₂ * c₂) *
        (starRingEnd ℂ c₃ * c₃) * (inner ℂ r₁ r₂ * inner ℂ r₂ r₃ * inner ℂ r₃ r₁) := by
    simp only [inner_smul_left, inner_smul_right]; ring
  rw [e, hc _ _ hrr₁ hn₁, hc _ _ hrr₂ hn₂, hc _ _ hrr₃ hn₃, one_mul, one_mul, one_mul]
  exact O.mul_mem (O.mul_mem (hΛ.inner_mem _ hr₁ _ hr₂) (hΛ.inner_mem _ hr₂ _ hr₃))
    (hΛ.inner_mem _ hr₃ _ hr₁)

end LatticeLines

section RealLines

/-- A set of lines is *real* if all triple products `(x₁, x₂)(x₂, x₃)(x₃, x₁)` of vectors on
its lines are real. -/
def IsRealSet (L : Set (Submodule ℂ V)) : Prop :=
  ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ∀ ℓ₃ ∈ L, ∀ x₁ ∈ ℓ₁, ∀ x₂ ∈ ℓ₂, ∀ x₃ ∈ ℓ₃,
    (inner ℂ x₁ x₂ * inner ℂ x₂ x₃ * inner ℂ x₃ x₁).im = 0

theorem IsRealSet.mono {L L' : Set (Submodule ℂ V)} (h : IsRealSet L') (hLL : L ⊆ L') :
    IsRealSet L := fun _ h₁ _ h₂ _ h₃ => h _ (hLL h₁) _ (hLL h₂) _ (hLL h₃)

/-- The lattice lines over `ℤ` form a real set. -/
theorem isRealSet_latticeLines_bot {Λ : Set V} (hΛ : IsIntegralLattice ⊥ Λ) :
    IsRealSet (latticeLines Λ) := fun _ h₁ _ h₂ _ h₃ _ hx₁ _ hx₂ _ hx₃ =>
  triple_real_of_bot hΛ h₁ h₂ h₃ hx₁ hx₂ hx₃

variable {ι : Type*} [Fintype ι]

/-- The lines spanned by vectors with real coordinates in a family `e`. -/
def realLines (e : ι → V) : Set (Submodule ℂ V) :=
  {ℓ | ∃ c : ι → ℝ, ℓ = ℂ ∙ ∑ i, (c i : ℂ) • e i}

omit [FiniteDimensional ℂ V] in
theorem inner_realVec {e : ι → V} (he : Orthonormal ℂ e) (c d : ι → ℝ) :
    inner ℂ (∑ i, (c i : ℂ) • e i) (∑ i, (d i : ℂ) • e i) = ((∑ i, c i * d i : ℝ) : ℂ) := by
  rw [he.inner_sum]; push_cast; simp

omit [FiniteDimensional ℂ V] in
theorem isRealSet_realLines {e : ι → V} (he : Orthonormal ℂ e) : IsRealSet (realLines e) := by
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ _ ⟨c₃, rfl⟩ x₁ hx₁ x₂ hx₂ x₃ hx₃
  obtain ⟨a₁, rfl⟩ := mem_span_singleton.mp hx₁
  obtain ⟨a₂, rfl⟩ := mem_span_singleton.mp hx₂
  obtain ⟨a₃, rfl⟩ := mem_span_singleton.mp hx₃
  simp only [inner_smul_left, inner_smul_right, inner_realVec he]
  have h : starRingEnd ℂ a₁ * a₂ * (starRingEnd ℂ a₂ * a₃) * (starRingEnd ℂ a₃ * a₁) =
      ((‖a₁‖ ^ 2 * ‖a₂‖ ^ 2 * ‖a₃‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul', ← Complex.conj_mul']; ring
  have : starRingEnd ℂ a₁ * a₂ * ((∑ i, c₁ i * c₂ i : ℝ) : ℂ) *
      (starRingEnd ℂ a₂ * a₃ * ((∑ i, c₂ i * c₃ i : ℝ) : ℂ)) *
      (starRingEnd ℂ a₃ * a₁ * ((∑ i, c₃ i * c₁ i : ℝ) : ℂ)) =
      ((‖a₁‖ ^ 2 * ‖a₂‖ ^ 2 * ‖a₃‖ ^ 2 * ((∑ i, c₁ i * c₂ i) * (∑ i, c₂ i * c₃ i) *
        (∑ i, c₃ i * c₁ i)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← h]; push_cast; ring
  have key := congrArg Complex.im this
  rw [Complex.ofReal_im] at key
  rw [← key]; congr 1; ring

theorem isStarClosed_realLines {e : ι → V} (he : Orthonormal ℂ e) :
    IsStarClosed (realLines e) := by
  rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
  rw [Submodule.map_span, Set.image_singleton, linMap_apply, lineReflection_apply,
    Submodule.starProjection_singleton, inner_realVec he]
  set x := ∑ i, (c i : ℂ) • e i
  set t : ℝ := 2 * ((∑ i, c i * d i) / ‖x‖ ^ 2)
  refine ⟨fun i => d i - t * c i, ?_⟩
  congr 1
  simp only [x, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; simp only [t, x]; push_cast
  set N := ‖∑ i, (c i : ℂ) • e i‖
  set S := ∑ i, (c i : ℂ) * (d i : ℂ)
  change _ - 2 * (S / (N : ℂ) ^ 2 * _) = _
  ring

/-- The star-closure of real lines inside a star-closed set consists of real lines. -/
theorem starClosure_subset_realLines {e : ι → V} (he : Orthonormal ℂ e)
    {M X : Set (Submodule ℂ V)} (hM : IsStarClosed M) (hXM : X ⊆ M) (hX : X ⊆ realLines e) :
    starClosure M X ⊆ realLines e :=
  (starClosure_subset_of Set.inter_subset_left
    (fun ℓ hℓ m hm => ⟨hM ℓ hℓ.1 m hm.1, isStarClosed_realLines he ℓ hℓ.2 m hm.2⟩)
    fun _ h => ⟨hXM h, hX h⟩).trans Set.inter_subset_right

omit [FiniteDimensional ℂ V] in
/-- A real set contains no `D_3^{(m)}` for `m ≥ 3`: the triple `e₀ - e₁, e₀ - ζ e₁, e₀ - e₂` has
product `1 + ζ`. -/
theorem not_dLines_subset_of_isRealSet {L : Set (Submodule ℂ V)} (hL : IsRealSet L)
    {κ : Type*} [DecidableEq κ] {g : κ → V} (hg : Orthonormal ℂ g) {i₀ i₁ i₂ : κ} (h01 : i₀ ≠ i₁)
    (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) {m : ℕ} (hm : 3 ≤ m) : ¬ dLines g m ⊆ L := by
  intro hD
  have hgg : ∀ i j, inner ℂ (g i) (g j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hg i j
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : ζ ^ m = 1 := (Complex.isPrimitiveRoot_exp m (by omega)).pow_eq_one
  have him : ζ.im ≠ 0 := by
    have e : 2 * Real.pi * Complex.I / m = ((2 * Real.pi / m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / m) from rfl, e,
      Complex.exp_ofReal_mul_I_im]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hm0]; nlinarith [Real.pi_pos]
  have h := hL _ (hD ⟨i₀, i₁, h01, 1, one_pow _, rfl⟩) _ (hD ⟨i₀, i₁, h01, ζ, hζ, rfl⟩) _
    (hD ⟨i₀, i₂, h02, 1, one_pow _, rfl⟩)
    _ (mem_span_singleton_self _) _ (mem_span_singleton_self _) _ (mem_span_singleton_self _)
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hgg,
    if_neg h01, if_neg h02, if_neg h12, if_neg h01.symm, if_neg h02.symm, if_neg h12.symm] at h
  apply him
  simpa using h

/-- **Imprimitive real groups.** If `L` is real and `W(L)` is imprimitive, then
`D_N(b) ⊆ L ⊆ B_N(b)` for an orthonormal basis `b`. -/
theorem bLines_of_imprimitive_of_isRealSet {L : Set (Submodule ℂ V)} (hfin : L.Finite)
    (hsys : IsLineSystem L) (hstar : IsStarClosed L) (hind : ¬ IsDecomposable L)
    (hspan : sSup L = ⊤) (hV : 3 ≤ finrank ℂ V) (hreal : IsRealSet L)
    (himp : IsImprimitive (linMaps (lineReflectionGroup L : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V, dLines b 2 ⊆ L ∧
      L ⊆ dLines b 2 ∪ Set.range (fun i => ℂ ∙ b i) := by
  obtain ⟨b, m, hm1, hD, hL⟩ := dLines_subset_of_imprimitive hfin hsys hstar hind hspan hV himp
  have hm2 : m = 2 := by
    by_contra hm
    exact not_dLines_subset_of_isRealSet hreal b.orthonormal (i₀ := ⟨0, by omega⟩)
      (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by omega : 3 ≤ m) hD
  subst hm2
  exact ⟨b, hD, hL⟩

end RealLines

section Helpers

omit [FiniteDimensional ℂ V] in
theorem not_isOrtho_span_of_inner_ne {x y : V} (h : inner ℂ x y ≠ 0) :
    ¬ (ℂ ∙ x) ⟂ ℂ ∙ y := fun ho => h ((Submodule.isOrtho_span.mp ho) rfl rfl)

omit [FiniteDimensional ℂ V] in
/-- A vector with a nonzero coordinate is not orthogonal to some line `ℂ (f i - ζ f j)` of
`D_n^{(k)}`, given two distinct `k`-th roots of unity. -/
theorem exists_not_isOrtho_dLines {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}
    (hf : Orthonormal ℂ f) (h2 : 2 ≤ Fintype.card ι) {k : ℕ} {ζ₁ ζ₂ : ℂ} (h₁ : ζ₁ ^ k = 1)
    (h₂ : ζ₂ ^ k = 1) (hne : ζ₁ ≠ ζ₂) {x : V} {i : ι}
    (hx : inner ℂ (f i) x ≠ 0) : ∃ d ∈ dLines f k, ¬ (ℂ ∙ x) ⟂ d := by
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    by_cases ha : a = i
    · exact ⟨b, fun h => hab (ha.trans h.symm)⟩
    · exact ⟨a, ha⟩
  by_contra! hall
  have e1 := (Submodule.isOrtho_span.mp (hall _ ⟨i, j, hj.symm, ζ₁, h₁, rfl⟩)) rfl rfl
  have e2 := (Submodule.isOrtho_span.mp (hall _ ⟨i, j, hj.symm, ζ₂, h₂, rfl⟩)) rfl rfl
  rw [inner_sub_right, inner_smul_right] at e1 e2
  have hj0 : inner ℂ x (f j) = 0 :=
    (mul_eq_zero.mp (by linear_combination e2 - e1 : (ζ₁ - ζ₂) * inner ℂ x (f j) = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  apply hx
  rw [← inner_conj_symm, show inner ℂ x (f i) = 0 by linear_combination e1 + ζ₁ * hj0, map_zero]

/-- A unit vector `a` with `|(a, f i)| = 1` for an orthonormal family is a multiple of `f i`. -/
theorem eq_smul_of_norm_inner_eq_one {a e : V} (ha : ‖a‖ = 1) (he : ‖e‖ = 1)
    (h : ‖inner ℂ e a‖ = 1) : a = inner ℂ e a • e := by
  have hn : ‖a - inner ℂ e a • e‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, norm_smul, h, he, ha, inner_smul_right]
    have h3 : inner ℂ a e = starRingEnd ℂ (inner ℂ e a) := (inner_conj_symm _ _).symm
    have h2 : inner ℂ e a * starRingEnd ℂ (inner ℂ e a) = 1 := by
      rw [Complex.mul_conj', h]; simp
    rw [h3, h2]; simp; norm_num
  have := sq_eq_zero_iff.mp hn
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this

/-- A unit vector orthogonal or at `45°` to the line of a root `w`, `(w, w) = 2`, has
`(a, w) = 0` or `|(a, w)|² = 1`. -/
theorem bad_root {L : Set (Submodule ℂ V)} {a : V}
    (hbad : ∀ ℓ ∈ L, ∀ x : V, ‖x‖ = 1 → ℓ = ℂ ∙ x → inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2)
    {w : V} (hw : inner ℂ w w = (2 : ℂ)) (hwL : ℂ ∙ w ∈ L) :
    inner ℂ a w = 0 ∨ ‖inner ℂ a w‖ ^ 2 = 1 := by
  have hw2 : ‖w‖ ^ 2 = 2 := norm_sq_of_inner_self_eq_two hw
  have hs : (0 : ℝ) < √2 := by positivity
  have hc : ((√2 : ℝ)⁻¹ : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hs).ne'
  have hnw : ‖w‖ = √2 := by rw [← Real.sqrt_sq (norm_nonneg w), hw2]
  have hx : ‖((√2 : ℝ)⁻¹ : ℂ) • w‖ = 1 := by
    rw [norm_smul, hnw, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      inv_mul_cancel₀ hs.ne']
  rcases hbad _ hwL _ hx (span_singleton_smul_eq (IsUnit.mk0 _ hc) w).symm with h | h
  · rw [inner_smul_right] at h
    exact Or.inl ((mul_eq_zero.mp h).resolve_left hc)
  · right
    rw [inner_smul_right, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, inv_pow, Real.sq_sqrt (by norm_num)] at h
    linarith

omit [FiniteDimensional ℂ V] in
/-- A root `w`, `(w, w) = 2`, on a line of `D_N^{(m)}(g)` has coordinates of absolute value `0`
or `1`. -/
theorem normSq_inner_of_mem_dLines {ι : Type*} {g : ι → V} (hg : Orthonormal ℂ g) {m : ℕ}
    (hm : 0 < m) {w : V} (hw : inner ℂ w w = (2 : ℂ)) (hwl : ℂ ∙ w ∈ dLines g m) (j : ι) :
    ‖inner ℂ (g j) w‖ ^ 2 = 0 ∨ ‖inner ℂ (g j) w‖ ^ 2 = 1 := by
  classical
  obtain ⟨p, q, hpq, θ, hθ, heq⟩ := hwl
  have hθn : ‖θ‖ = 1 := by
    have := congrArg norm hθ; rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp this
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self w : w ∈ ℂ ∙ _)
  have hgg : ∀ i j, inner ℂ (g i) (g j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hg i j
  have hcn : ‖c‖ = 1 := by
    have h2 := inner_self_sub_smul_eq_two hg hpq hθn
    rw [← hc, inner_smul_left, inner_smul_right, h2, ← mul_assoc, Complex.conj_mul'] at hw
    have : ((‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast; linear_combination hw / 2
    have h' : ‖c‖ ^ 2 = 1 := by exact_mod_cast this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h'
  rw [← hc, inner_smul_right, inner_sub_right, inner_smul_right, hgg, hgg]
  by_cases hjp : j = p
  · subst hjp; simp [hpq, hcn]
  · by_cases hjq : j = q
    · subst hjq; simp [hjp, hcn, hθn]
    · simp [hjp, hjq]

end Helpers

section Coordinates

omit [FiniteDimensional ℂ V] in
/-- **Parseval** for an orthonormal family spanning `V`. -/
theorem sum_normSq_inner_eq {n : ℕ} {g : Fin n → V} (hg : Orthonormal ℂ g)
    (hspan : Submodule.span ℂ (Set.range g) = ⊤) [FiniteDimensional ℂ V] (a : V) :
    ∑ i, ‖inner ℂ a (g i)‖ ^ 2 = ‖a‖ ^ 2 := by
  let b := OrthonormalBasis.mk hg (by rw [hspan])
  have hb : ∀ i, b i = g i := fun i => by simp [b]
  have hrep : ∑ i, inner ℂ (g i) a • g i = a := by
    have := b.sum_repr' a; simp only [hb] at this; exact this
  have h1 : inner ℂ a a = ∑ i, starRingEnd ℂ (inner ℂ (g i) a) * inner ℂ (g i) a := by
    calc inner ℂ a a = inner ℂ (∑ i, inner ℂ (g i) a • g i) (∑ i, inner ℂ (g i) a • g i) := by
          rw [hrep]
      _ = _ := hg.inner_sum _ _ _
  have h3 : ((∑ i, ‖inner ℂ (g i) a‖ ^ 2 : ℝ) : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.conj_mul']
    rw [← h1, inner_self_eq_norm_sq_to_K]; rfl
  have h4 : ∑ i, ‖inner ℂ (g i) a‖ ^ 2 = ‖a‖ ^ 2 := by exact_mod_cast h3
  simpa only [norm_inner_symm] using h4

omit [FiniteDimensional ℂ V] in
/-- A nonzero vector in the span of an orthonormal family has a nonzero coordinate. -/
theorem exists_coord_ne_zero {ι : Type*} [Fintype ι] {g : ι → V} (hg : Orthonormal ℂ g) {x : V}
    (hx : x ∈ Submodule.span ℂ (Set.range g)) (hx0 : x ≠ 0) : ∃ i, inner ℂ (g i) x ≠ 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  by_contra! h
  apply hx0
  have hc : ∀ i, c i = 0 := fun i => by rw [← hg.inner_right_fintype c i]; exact h i
  simp [hc]

/-- In a `4`-system, `D_N^{(m)}` can occur only for `m ≤ 4`. -/
theorem le_four_of_dLines_subset {L : Set (Submodule ℂ V)} (hL : IsKSystem 4 L) {ι : Type*}
    [DecidableEq ι] {g : ι → V} (hg : Orthonormal ℂ g) {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) {m : ℕ}
    (hm : 0 < m) (hD : dLines g m ⊆ L) : m ≤ 4 := by
  by_contra! h5
  set θ : ℝ := 2 * Real.pi / m
  set ζ := Complex.exp (θ * Complex.I)
  have hζ : ζ ^ m = 1 := by
    have := (Complex.isPrimitiveRoot_exp m (by omega)).pow_eq_one
    convert this using 2; simp only [ζ, θ]; push_cast; ring_nf
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast h5
  have hθ0 : 0 < θ := by positivity
  have hθ : θ < Real.pi / 2 := by
    simp only [θ]; rw [div_lt_div_iff₀ hm0 (by norm_num)]; nlinarith [Real.pi_pos]
  have hcos0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hcos1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hθ0
  have hgg : ∀ i j, inner ℂ (g i) (g j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hg i j
  have hv := norm_inner_sq_of_four hL (inner_self_sub_smul_eq_two hg h01 (by simp))
    (inner_self_sub_smul_eq_two hg h01 (norm_eq_one_of_pow hm hζ))
    (hD ⟨i₀, i₁, h01, 1, one_pow m, rfl⟩) (hD ⟨i₀, i₁, h01, ζ, hζ, rfl⟩)
  have hval : ‖inner ℂ (g i₀ - (1 : ℂ) • g i₁) (g i₀ - ζ • g i₁)‖ ^ 2 = 2 + 2 * Real.cos θ := by
    have hin : inner ℂ (g i₀ - (1 : ℂ) • g i₁) (g i₀ - ζ • g i₁) = 1 + ζ := by
      simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hgg, h01,
        h01.symm, hg.1 i₀, hg.1 i₁]
    rw [hin, Complex.sq_norm, Complex.normSq_apply]
    have hre : ζ.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
    have him : ζ.im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, hre, him,
      zero_add]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hval] at hv
  rcases hv with h | h | h | h <;> linarith

end Coordinates

section F4

variable {e : Fin 4 → V}

omit [FiniteDimensional ℂ V] in
theorem coord_realVec {ι : Type*} [Fintype ι] {f : ι → V} (hf : Orthonormal ℂ f) (c : ι → ℝ)
    (j : ι) : inner ℂ (f j) (∑ i, (c i : ℂ) • f i) = c j :=
  hf.inner_right_fintype _ j

theorem span_sub_mem_realLines {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → V) (h j : ι)
    (r : ℝ) : ℂ ∙ (f h - (r : ℂ) • f j) ∈ realLines f := by
  refine ⟨fun i => (if i = h then 1 else 0) - r * (if i = j then 1 else 0), ?_⟩
  congr 1
  simp [sub_smul, Finset.sum_sub_distrib, ite_smul, mul_smul]

theorem span_mem_realLines {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → V) (h : ι) :
    ℂ ∙ f h ∈ realLines f :=
  ⟨fun i => if i = h then 1 else 0, by simp [ite_smul]⟩

theorem sq_eq_one_real {ζ : ℂ} (h : ζ ^ 2 = 1) : ∃ r : ℝ, ζ = r := by
  have : (ζ - 1) * (ζ + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨1, by push_cast; linear_combination h⟩
  · exact ⟨-1, by push_cast; linear_combination h⟩

theorem bLines_two_subset_realLines {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → V) :
    bLines f 2 ⊆ realLines f := by
  rintro _ (⟨h, j, -, ζ, hζ, rfl⟩ | ⟨h, rfl⟩)
  · obtain ⟨r, rfl⟩ := sq_eq_one_real hζ
    exact span_sub_mem_realLines f h j r
  · exact span_mem_realLines f h

/-- Two complex numbers with `|x|² = |y|² = 1/2` and `|x ± y|² ∈ {0, 1}` have `|x + y|² = 1`. -/
theorem normSq_add_of_half {x y : ℂ} (hx : ‖x‖ ^ 2 = 1 / 2) (hy : ‖y‖ ^ 2 = 1 / 2)
    (h1 : ‖x - y‖ ^ 2 = 0 ∨ ‖x - y‖ ^ 2 = 1) (h2 : ‖x + y‖ ^ 2 = 0 ∨ ‖x + y‖ ^ 2 = 1) :
    ‖x + y‖ ^ 2 = 1 := by
  have hpar := parallelogram_law_with_norm ℂ x y
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith

theorem f4Model_subset_realLines : f4Model e ⊆ realLines e := by
  rintro ℓ (hℓ | ⟨σ, hσ, rfl⟩)
  · exact bLines_two_subset_realLines e hℓ
  · refine ⟨fun i => (σ i).re, ?_⟩
    congr 2
    simp only [patternVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hσ i with h | h <;> rw [h] <;> simp

variable (he : Orthonormal ℂ e)
include he

theorem f4Seeds_subset_o4 :
    dLines e 2 ∪ Set.range (fun i => ℂ ∙ e i) ∪ {ℂ ∙ ∑ i, e i} ⊆ latticeLines (o4Lattice e) := by
  rintro ℓ ((hℓ | ⟨i, rfl⟩) | rfl)
  · obtain ⟨h, j, hhj, ζ, hζ, rfl⟩ := hℓ
    exact dLines_four_subset_o4 he ⟨h, j, hhj, ζ, by rw [show 4 = 2 * 2 by rfl, pow_mul, hζ,
      one_pow], rfl⟩
  · exact span_mem_o4 he i
  · exact span_sum_mem_o4 he

theorem f4Lines_subset_o4 : f4Lines e ⊆ latticeLines (o4Lattice e) :=
  starClosure_subset_of subset_rfl (isStarClosed_latticeLines (isIntegralLattice_o4Lattice he))
    (f4Seeds_subset_o4 he)

theorem f4Lines_subset_realLines : f4Lines e ⊆ realLines e := by
  refine starClosure_subset_realLines he
    (isStarClosed_latticeLines (isIntegralLattice_o4Lattice he)) (f4Seeds_subset_o4 he) ?_
  rintro ℓ ((hℓ | ⟨i, rfl⟩) | rfl)
  · exact bLines_two_subset_realLines e (Or.inl hℓ)
  · exact span_mem_realLines e i
  · exact ⟨fun _ => 1, by simp⟩

theorem bLines_subset_f4Lines : bLines e 2 ⊆ f4Lines e := by
  rintro ℓ (hℓ | ⟨i, rfl⟩)
  · exact (f4Lines_spec he).2.2.2 (Or.inl (Or.inl hℓ))
  · exact (f4Lines_spec he).2.2.2 (Or.inl (Or.inr ⟨i, rfl⟩))

theorem isKSystem_f4Lines : IsKSystem 4 (f4Lines e) := by
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  have hI0 : (1 + Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hline : ℂ ∙ ((1 + Complex.I) • e 0) = ℂ ∙ e 0 :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hI0) _
  refine (isKSystem_o4Lines he).of_subset (f4Lines_subset_o4 he) (f4Lines_spec he).2.1
    (bLines_subset_f4Lines he (Or.inr ⟨0, rfl⟩))
    (bLines_subset_f4Lines he (Or.inl ⟨0, 1, by decide, 1, one_pow 2, rfl⟩)) ?_
  show orderOf (lineReflection (ℂ ∙ e 0) * _) = 4
  rw [← hline]
  refine (orderOf_lineReflection_mul_of_inner_self_eq_two ?_ ?_).2.1 ?_
  · rw [inner_smul_left, inner_smul_right, hee]
    simp only [ite_true, mul_one, map_add, map_one, Complex.conj_I]
    linear_combination (-1 : ℂ) * Complex.I_sq
  · exact inner_self_sub_smul_eq_two he (by decide) (by simp)
  · rw [inner_smul_left, inner_sub_right, inner_smul_right, hee, hee]
    simp only [ite_true, show (0 : Fin 4) ≠ 1 by decide, ite_false, mul_zero, sub_zero, mul_one,
      one_mul, map_add, map_one, Complex.conj_I]
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num

/-- A nonzero vector with real coordinates has a nonzero coordinate. -/
theorem exists_coord_ne_zero_of_realLines {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ realLines e)
    (h1 : finrank ℂ ℓ = 1) : ∃ x, ℓ = ℂ ∙ x ∧ x ∈ Submodule.span ℂ (Set.range e) ∧
      ∃ i, inner ℂ (e i) x ≠ 0 := by
  obtain ⟨c, rfl⟩ := hℓ
  refine ⟨_, rfl, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  by_contra! h
  have : ∑ i, (c i : ℂ) • e i = 0 := by
    have hc : ∀ i, c i = 0 := fun i => by
      have := h i; rw [coord_realVec he] at this; exact_mod_cast this
    simp [hc]
  rw [this, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot] at h1
  exact zero_ne_one h1

theorem not_isDecomposable_f4Lines : ¬ IsDecomposable (f4Lines e) := by
  refine not_isDecomposable_of_frame he two_pos (by simp)
    (fun ℓ hℓ => bLines_subset_f4Lines he (Or.inl hℓ)) fun ℓ hℓ => Or.inl ?_
  obtain ⟨x, rfl, -, i, hi⟩ := exists_coord_ne_zero_of_realLines he
    (f4Lines_subset_realLines he hℓ) ((f4Lines_spec he).1 _ hℓ)
  exact exists_not_isOrtho_dLines he (by simp) (one_pow 2) (by norm_num : (-1 : ℂ) ^ 2 = 1)
    (by norm_num) hi

/-- **`F₄`.** The model `F₄ = B_4^{(2)} ∪ {½ ∑ ± e i}` is the lattice system `f4Lines`; in
particular it is a finite star-closed `4`-system. -/
theorem f4Model_eq_f4Lines : f4Model e = f4Lines e := by
  have hreal : IsRealSet (f4Lines e) := (isRealSet_realLines he).mono (f4Lines_subset_realLines he)
  have h3 : ¬ HasDLines 4 (f4Lines e) 3 := by
    rintro ⟨g, hg, hD⟩
    exact not_dLines_subset_of_isRealSet hreal hg (i₀ := 0) (i₁ := 1) (i₂ := 2) (by decide)
      (by decide) (by decide) (by norm_num) hD
  have hmax : ¬ HasBLines 2 (f4Lines e) 5 := by
    rintro ⟨g, hg, hB⟩
    have hmem : ∀ i, g i ∈ Submodule.span ℂ (Set.range e) := fun i => by
      have hℓ := hB (Or.inr ⟨i, rfl⟩)
      obtain ⟨x, hx, hxs, -⟩ := exists_coord_ne_zero_of_realLines he
        (f4Lines_subset_realLines he hℓ) ((f4Lines_spec he).1 _ hℓ)
      have : g i ∈ ℂ ∙ x := hx ▸ mem_span_singleton_self (g i)
      obtain ⟨a, ha⟩ := mem_span_singleton.mp this
      rw [← ha]; exact Submodule.smul_mem _ _ hxs
    have h5 := card_le_finrank_of_orthonormal hg hmem
    have h4 := finrank_range_le_card (R := ℂ) e
    simp only [Fintype.card_fin, Set.finrank] at h4
    omega
  rcases eq_of_max_bTwo_four he (isKSystem_f4Lines he) (not_isDecomposable_f4Lines he)
    (bLines_subset_f4Lines he) h3 hmax with h | h
  · exfalso
    have hs : ℂ ∙ ∑ i, e i ∈ bLines e 2 := h ▸ (f4Lines_spec he).2.2.2 (Or.inr rfl)
    have hsum : ∀ k, inner ℂ (e k) (∑ i, e i) = 1 := fun k => by
      simpa using coord_realVec he (fun _ => 1) k
    rcases hs with ⟨p, q, hpq, ζ, -, heq⟩ | ⟨p, heq⟩
    · obtain ⟨k, hkp, hkq⟩ : ∃ k : Fin 4, k ≠ p ∧ k ≠ q := by
        by_contra! hall
        have : (Finset.univ : Finset (Fin 4)) ⊆ {p, q} := fun k _ => by
          by_cases h : k = p
          · simp [h]
          · simp [hall k h]
        have := (Finset.card_le_card this).trans Finset.card_le_two
        simp at this
      obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self (∑ i, e i) :
        ∑ i, e i ∈ ℂ ∙ _)
      have := hsum k
      rw [← hc, inner_smul_right, inner_sub_right, inner_smul_right,
        orthonormal_iff_ite.mp he, orthonormal_iff_ite.mp he, if_neg hkp, if_neg hkq] at this
      simp at this
    · obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ p := ⟨p + 1, by simp⟩
      obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self (∑ i, e i) :
        ∑ i, e i ∈ ℂ ∙ _)
      have := hsum k
      rw [← hc, inner_smul_right, orthonormal_iff_ite.mp he, if_neg hk] at this
      simp at this
  · exact h.symm

/-- The line of `e₀ + ⋯ + e₃` is not in `B_4^{(k)}`. -/
theorem sum_not_mem_bLines {k : ℕ} : ℂ ∙ ∑ i, e i ∉ bLines e k := by
  intro hs
  have hsum : ∀ k, inner ℂ (e k) (∑ i, e i) = 1 := fun k => by
    simpa using coord_realVec he (fun _ => 1) k
  rcases hs with ⟨p, q, hpq, ζ, -, heq⟩ | ⟨p, heq⟩
  · obtain ⟨k, hkp, hkq⟩ : ∃ k : Fin 4, k ≠ p ∧ k ≠ q := by
      by_contra! hall
      have : (Finset.univ : Finset (Fin 4)) ⊆ {p, q} := fun k _ => by
        by_cases h : k = p
        · simp [h]
        · simp [hall k h]
      have := (Finset.card_le_card this).trans Finset.card_le_two
      simp at this
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self (∑ i, e i) :
      ∑ i, e i ∈ ℂ ∙ _)
    have := hsum k
    rw [← hc, inner_smul_right, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp he, orthonormal_iff_ite.mp he, if_neg hkp, if_neg hkq] at this
    simp at this
  · obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ p := ⟨p + 1, by simp⟩
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self (∑ i, e i) :
      ∑ i, e i ∈ ℂ ∙ _)
    have := hsum k
    rw [← hc, inner_smul_right, orthonormal_iff_ite.mp he, if_neg hk] at this
    simp at this

theorem sum_mem_f4Model : ℂ ∙ ∑ i, e i ∈ f4Model e :=
  Or.inr ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [patternVec]⟩

theorem finite_f4Model : (f4Model e).Finite := f4Model_eq_f4Lines he ▸ (f4Lines_spec he).2.2.1

theorem isLineSystem_f4Model : IsLineSystem (f4Model e) :=
  f4Model_eq_f4Lines he ▸ (f4Lines_spec he).1

theorem isStarClosed_f4Model : IsStarClosed (f4Model e) :=
  f4Model_eq_f4Lines he ▸ (f4Lines_spec he).2.1

theorem not_isDecomposable_f4Model : ¬ IsDecomposable (f4Model e) :=
  f4Model_eq_f4Lines he ▸ not_isDecomposable_f4Lines he

theorem isRealSet_f4Model : IsRealSet (f4Model e) :=
  (isRealSet_realLines he).mono f4Model_subset_realLines

variable (hspan : Submodule.span ℂ (Set.range e) = ⊤)
include hspan

theorem finrank_eq_four : finrank ℂ V = 4 := by
  exact finrank_of_frame he hspan

theorem sSup_f4Model : sSup (f4Model e) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_sSup_of_mem (Or.inl (Or.inr ⟨i, rfl⟩)) (mem_span_singleton_self _)

/-- No unit vector is orthogonal or at `45°` to every line of `F₄`. -/
theorem no_bad_f4Model (a : V) (ha : ‖a‖ = 1) : ¬ ∀ ℓ ∈ f4Model e, ∀ x : V,
    ‖x‖ = 1 → ℓ = ℂ ∙ x → inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2 := by
  intro hbad
  set β : Fin 4 → ℂ := fun i => inner ℂ a (e i)
  -- Coordinate lines: `β i = 0` or `|β i|² = 1/2`.
  have hc : ∀ i, ‖β i‖ ^ 2 = 0 ∨ ‖β i‖ ^ 2 = 1 / 2 := fun i => by
    rcases hbad _ (Or.inl (Or.inr ⟨i, rfl⟩)) (e i) (he.1 i) rfl with h | h
    · left; simp [β, h]
    · exact Or.inr h
  -- Parseval.
  have hsum : ∑ i, ‖β i‖ ^ 2 = 1 := by
    let b := OrthonormalBasis.mk he (by rw [hspan])
    have hb : ∀ i, b i = e i := fun i => by simp [b]
    have hrep : ∑ i, inner ℂ (e i) a • e i = a := by
      have := b.sum_repr' a; simp only [hb] at this; exact this
    have h1 : inner ℂ a a = ∑ i, starRingEnd ℂ (inner ℂ (e i) a) * inner ℂ (e i) a := by
      calc inner ℂ a a = inner ℂ (∑ i, inner ℂ (e i) a • e i) (∑ i, inner ℂ (e i) a • e i) := by
            rw [hrep]
        _ = _ := he.inner_sum _ _ _
    have h3 : ((∑ i, ‖inner ℂ (e i) a‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      simp_rw [← Complex.conj_mul']
      rw [← h1, inner_self_eq_norm_sq_to_K, ha]; simp
    have h4 : ∑ i, ‖inner ℂ (e i) a‖ ^ 2 = 1 := by exact_mod_cast h3
    simpa only [β, norm_inner_symm] using h4
  -- Roots `e i ∓ e j`.
  have hpair : ∀ i j, i ≠ j → (‖β i - β j‖ ^ 2 = 0 ∨ ‖β i - β j‖ ^ 2 = 1) ∧
      (‖β i + β j‖ ^ 2 = 0 ∨ ‖β i + β j‖ ^ 2 = 1) := fun i j hij => by
    have hr : ∀ ζ : ℂ, ζ ^ 2 = 1 → ‖β i - ζ * β j‖ ^ 2 = 0 ∨ ‖β i - ζ * β j‖ ^ 2 = 1 := by
      intro ζ hζ
      have := bad_root hbad (inner_self_sub_smul_eq_two he hij (norm_eq_one_of_pow two_pos hζ))
        (Or.inl (Or.inl ⟨i, j, hij, ζ, hζ, rfl⟩))
      rw [inner_sub_right, inner_smul_right] at this
      rcases this with h | h
      · left; simp [β, h]
      · exact Or.inr h
    exact ⟨by simpa using hr 1 (one_pow 2), by simpa using hr (-1) (by norm_num)⟩
  -- The pattern `½ (e₀ + ⋯ + e₃)`.
  have hpat : ‖β 0 + β 1 + β 2 + β 3‖ ^ 2 = 0 ∨ ‖β 0 + β 1 + β 2 + β 3‖ ^ 2 = 2 := by
    have hn : ‖(1 / 2 : ℂ) • ∑ i, e i‖ = 1 := by
      have h4 : inner ℂ (∑ i, e i) (∑ i, e i) = (4 : ℂ) := by
        have := he.inner_sum (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) Finset.univ
        simp only [one_smul, map_one, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin] at this
        rw [this]; norm_num
      have : ‖∑ i, e i‖ = 2 := by
        have h := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i, e i)
        rw [h4] at h
        norm_num at h
        nlinarith [norm_nonneg (∑ i, e i)]
      rw [norm_smul, this]; norm_num
    rcases hbad _ (sum_mem_f4Model he) _ hn
      (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) _).symm with h | h
    · left
      rw [inner_smul_right, inner_sum, Fin.sum_univ_four] at h
      have : β 0 + β 1 + β 2 + β 3 = 0 := by
        have := (mul_eq_zero.mp h).resolve_left (by norm_num); simpa [β] using this
      rw [this]; simp
    · right
      rw [inner_smul_right, inner_sum, Fin.sum_univ_four, norm_mul, mul_pow] at h
      norm_num at h
      simp only [β]; linarith
  have hz : ∀ i, ‖β i‖ ^ 2 = 0 → β i = 0 := fun i h => by simpa using h
  rw [Fin.sum_univ_four] at hsum
  have key : ∀ i j, i ≠ j → ‖β i‖ ^ 2 = 1 / 2 → ‖β j‖ ^ 2 = 1 / 2 →
      ‖β i + β j‖ ^ 2 = 1 := fun i j hij hi hj =>
    normSq_add_of_half hi hj (hpair i j hij).1 (hpair i j hij).2
  rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2 <;>
    rcases hc 3 with h3 | h3 <;> (try linarith) <;>
    first
    | (have := key 0 1 (by decide) h0 h1; rw [hz 2 h2, hz 3 h3] at hpat; simp only [zero_add, add_zero] at hpat;
        rcases hpat with hp | hp <;> linarith)
    | (have := key 0 2 (by decide) h0 h2; rw [hz 1 h1, hz 3 h3] at hpat; simp only [zero_add, add_zero] at hpat;
        rcases hpat with hp | hp <;> linarith)
    | (have := key 0 3 (by decide) h0 h3; rw [hz 1 h1, hz 2 h2] at hpat; simp only [zero_add, add_zero] at hpat;
        rcases hpat with hp | hp <;> linarith)
    | (have := key 1 2 (by decide) h1 h2; rw [hz 0 h0, hz 3 h3] at hpat; simp only [zero_add, add_zero] at hpat;
        rcases hpat with hp | hp <;> linarith)
    | (have := key 1 3 (by decide) h1 h3; rw [hz 0 h0, hz 2 h2] at hpat; simp only [zero_add, add_zero] at hpat;
        rcases hpat with hp | hp <;> linarith)
    | (have := key 2 3 (by decide) h2 h3; rw [hz 0 h0, hz 1 h1] at hpat; simp only [zero_add, add_zero] at hpat;
        rcases hpat with hp | hp <;> linarith)

/-- **`W(F₄)` is primitive.** -/
theorem isPrimitive_f4Model :
    IsPrimitive (linMaps (lineReflectionGroup (f4Model e) : Set (V ≃ₗᵢ[ℂ] V))) := fun himp => by
  have h4 := finrank_eq_four he hspan
  obtain ⟨b, -, hL⟩ := bLines_of_imprimitive_of_isRealSet (finite_f4Model he)
    (isLineSystem_f4Model he) (isStarClosed_f4Model he) (not_isDecomposable_f4Model he)
    (sSup_f4Model he hspan) (by omega) (isRealSet_f4Model he) himp
  have hb := ncard_bLines b.orthonormal two_pos (by omega)
  have he' := ncard_bLines he two_pos (by norm_num)
  have hlt : (bLines e 2).ncard < (f4Model e).ncard :=
    Set.ncard_lt_ncard ⟨Set.subset_union_left, fun h => sum_not_mem_bLines he
      (h (sum_mem_f4Model he))⟩ (finite_f4Model he)
  have hle : (f4Model e).ncard ≤ (bLines b 2).ncard :=
    Set.ncard_le_ncard hL ((Set.finite_of_ncard_ne_zero (by rw [hb]; positivity)))
  rw [hb, h4] at hle
  rw [he'] at hlt
  norm_num [Nat.choose] at hle hlt
  omega

/-- **The root lines of `W(F₄)`.** -/
theorem rootLines_f4Model : rootLines (lineReflectionGroup (f4Model e)) = f4Model e :=
  rootLines_eq_of_no_bad (finite_f4Model he) (isLineSystem_f4Model he) (isStarClosed_f4Model he)
    (not_isDecomposable_f4Model he) (sSup_f4Model he hspan)
    (by rw [finrank_eq_four he hspan]; norm_num) (isPrimitive_f4Model he hspan)
    (no_bad_f4Model he hspan)

end F4

section O4

theorem pow_four_of_gaussian_unit {a b : ℤ} (h : a ^ 2 + b ^ 2 = 1) :
    ((a : ℂ) + b * Complex.I) ^ 4 = 1 := by
  have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;>
    first | (exfalso; norm_num at h; done) | norm_num [pow_succ, Complex.ext_iff]

theorem one_le_odd_sq (A : ℤ) : 1 ≤ (2 * A + 1) ^ 2 := by
  rcases le_or_gt 0 A with h | h <;> nlinarith

theorem pow_four_of_half {A B : ℤ} (h : (2 * A + 1) ^ 2 + (2 * B + 1) ^ 2 = 2) :
    ((((2 * A + 1 : ℤ) : ℂ) / 2 + ((2 * B + 1 : ℤ) : ℂ) / 2 * Complex.I) * (1 - Complex.I)) ^ 4
      = 1 := by
  have h1 := one_le_odd_sq A
  have h2 := one_le_odd_sq B
  have hA : (2 * A + 1) ^ 2 = 1 := by linarith
  have hB : (2 * B + 1) ^ 2 = 1 := by linarith
  have hA' : 2 * A + 1 = 1 ∨ 2 * A + 1 = -1 := by
    have : (2 * A + 1 - 1) * (2 * A + 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hB' : 2 * B + 1 = 1 ∨ 2 * B + 1 = -1 := by
    have : (2 * B + 1 - 1) * (2 * B + 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hA' with hA' | hA' <;> rcases hB' with hB' | hB' <;> rw [hA', hB'] <;>
    norm_num [pow_succ, Complex.ext_iff]

omit [FiniteDimensional ℂ V] in
/-- Two complex numbers with `|x|² = |y|² = 1/2` cannot have `|x - ζ y|² ∈ {0, 1}` for all
fourth roots of unity `ζ`. -/
theorem false_of_four_values {x y : ℂ} (hx : ‖x‖ ^ 2 = 1 / 2) (hy : ‖y‖ ^ 2 = 1 / 2)
    (h : ∀ ζ : ℂ, ζ ^ 4 = 1 → ‖x - ζ * y‖ ^ 2 = 0 ∨ ‖x - ζ * y‖ ^ 2 = 1) : False := by
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have h1 := h 1 (one_pow 4)
  have h2 := h (-1) (by norm_num)
  have h3 := h Complex.I hI4
  have h4 := h (-Complex.I) (by rw [neg_pow, hI4]; norm_num)
  simp only [Complex.sq_norm, Complex.normSq_apply] at hx hy h1 h2 h3 h4
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2 h3 h4
  set a := x.re; set b := x.im; set c := y.re; set d := y.im
  have e1 : (a - c) ^ 2 + (b - d) ^ 2 = 1 ∧ (a + c) ^ 2 + (b + d) ^ 2 = 1 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> constructor <;> nlinarith
  have e2 : (a + d) ^ 2 + (b - c) ^ 2 = 1 ∧ (a - d) ^ 2 + (b + c) ^ 2 = 1 := by
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> constructor <;> nlinarith
  have hac : a * c + b * d = 0 := by nlinarith [e1.1, e1.2]
  have had : a * d - b * c = 0 := by nlinarith [e2.1, e2.2]
  have : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (a * a + b * b) * (c * c + d * d) := by ring
  rw [hac, had] at this
  nlinarith

variable {e : Fin 4 → V} (he : Orthonormal ℂ e)
include he

omit [FiniteDimensional ℂ V] in
/-- **The roots of `O₄`** span lines of `B_4^{(4)}` or pattern lines. -/
theorem o4_root_lines {r : V} (hr : r ∈ latticeRoots (o4Lattice e)) :
    ℂ ∙ r ∈ bLines e 4 ∨ ∃ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℂ ∙ r = ℂ ∙ patternVec e ζ := by
  obtain ⟨⟨_, ⟨x, hx, -, rfl⟩, c, ⟨p, q, rfl⟩, rfl⟩, hrr⟩ := hr
  choose a b hab using hx
  set y : Fin 4 → ℂ := fun i => x i + (p + q * Complex.I) * ((1 + Complex.I) / 2)
  have hr : ∑ i, x i • e i + ((p : ℂ) + q * Complex.I) • ∑ i, ((1 + Complex.I) / 2) • e i =
      ∑ i, y i • e i := by
    simp only [y, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  rw [hr] at hrr ⊢
  have hnorm : ∑ i, ‖y i‖ ^ 2 = 2 := by
    rw [he.inner_sum] at hrr
    have : ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = 2 := by
      push_cast; simp_rw [← Complex.conj_mul']; exact hrr
    exact_mod_cast this
  have hy0 : ∀ i, y i = 0 → y i • e i = 0 := fun i h => by rw [h, zero_smul]
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (p + q)
  · -- Integral coordinates `y i = A i + B i * I`.
    have hy : ∀ i, y i = ((a i + (k - q) : ℤ) : ℂ) + ((b i + k : ℤ) : ℂ) * Complex.I := by
      intro i
      have hp : (p : ℂ) = 2 * k - q := by
        have : (p : ℤ) = 2 * k - q := by linarith
        exact_mod_cast this
      simp only [y, hab i, hp]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    set A : Fin 4 → ℤ := fun i => a i + (k - q)
    set B : Fin 4 → ℤ := fun i => b i + k
    set s : Fin 4 → ℤ := fun i => A i ^ 2 + B i ^ 2
    have hs : ∀ i, ‖y i‖ ^ 2 = (s i : ℝ) := fun i => by
      rw [hy i, Complex.sq_norm, Complex.normSq_apply]; simp [s, A, B]; ring
    have hsum : ∑ i, s i = 2 := by
      have : ((∑ i, s i : ℤ) : ℝ) = 2 := by push_cast; rw [← hnorm]; simp [hs]
      exact_mod_cast this
    have hs0 : ∀ i, 0 ≤ s i := fun i => by positivity
    have hzero : ∀ i, s i = 0 → y i = 0 := fun i h => by
      have : ‖y i‖ ^ 2 = 0 := by rw [hs i, h]; simp
      simpa using this
    by_cases h2 : ∃ i, s i = 2
    · obtain ⟨i, hi⟩ := h2
      left; right
      refine ⟨i, ?_⟩
      have hoth : ∀ j, j ≠ i → y j = 0 := fun j hj => hzero j (by
        have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)
        have h' : ∑ l ∈ Finset.univ.erase i, s l = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hs0 l).mp h' j (by simp [hj]))
      have hsum' : ∑ j, y j • e j = y i • e i :=
        Finset.sum_eq_single i (fun j _ hj => by rw [hoth j hj, zero_smul]) (by simp)
      have hyi : y i ≠ 0 := fun h => by
        have := hs i; rw [h, hi] at this; simp at this
      rw [hsum']
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hyi) _).symm
    · push Not at h2
      have h01 : ∀ i, s i = 0 ∨ s i = 1 := fun i => by
        have hle : s i ≤ 2 := by
          have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)
          have : 0 ≤ ∑ l ∈ Finset.univ.erase i, s l := Finset.sum_nonneg fun l _ => hs0 l
          linarith
        have := hs0 i; have := h2 i; omega
      obtain ⟨P, Q, hPQ, hP, hQ, hoth⟩ := exists_pair_of_sum_eq_two h01 hsum
      left; left
      have hsum' : ∑ j, y j • e j = y P • e P + y Q • e Q := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hPQ.symm, Finset.mem_univ Q⟩),
          Finset.sum_eq_zero fun j hj => by
            simp only [Finset.mem_erase] at hj
            rw [hzero j (hoth j hj.2.1 hj.1), zero_smul], add_zero]
      have hyP : y P ^ 4 = 1 := by rw [hy P]; exact pow_four_of_gaussian_unit hP
      have hyQ : y Q ^ 4 = 1 := by rw [hy Q]; exact pow_four_of_gaussian_unit hQ
      have hP0 : y P ≠ 0 := by rintro h; rw [h] at hyP; norm_num at hyP
      refine ⟨P, Q, hPQ, -(y Q / y P), ?_, ?_⟩
      · rw [neg_pow, div_pow, hyP, hyQ]; norm_num
      · rw [hsum', show y P • e P + y Q • e Q = y P • (e P - (-(y Q / y P)) • e Q) by
          rw [smul_sub, smul_smul]; field_simp; module]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hP0) _
  · -- Half-integral coordinates.
    have hy : ∀ i, y i = ((2 * (a i + k - q) + 1 : ℤ) : ℂ) / 2 +
        ((2 * (b i + k) + 1 : ℤ) : ℂ) / 2 * Complex.I := by
      intro i
      have hp : (p : ℂ) = 2 * k + 1 - q := by
        have : (p : ℤ) = 2 * k + 1 - q := by linarith
        exact_mod_cast this
      simp only [y, hab i, hp]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    set t : Fin 4 → ℤ := fun i => (2 * (a i + k - q) + 1) ^ 2 + (2 * (b i + k) + 1) ^ 2
    have ht : ∀ i, ‖y i‖ ^ 2 = (t i : ℝ) / 4 := fun i => by
      rw [hy i, Complex.sq_norm, Complex.normSq_apply]; simp [t]; ring
    have ht2 : ∀ i, 2 ≤ t i := fun i => by
      have h1 := one_le_odd_sq (a i + k - q)
      have h2 := one_le_odd_sq (b i + k)
      simp only [t]; linarith
    have hsum : t 0 + t 1 + t 2 + t 3 = 8 := by
      have : ((t 0 + t 1 + t 2 + t 3 : ℤ) : ℝ) = 8 := by
        push_cast
        have := hnorm; rw [Fin.sum_univ_four, ht, ht, ht, ht] at this; linarith
      exact_mod_cast this
    have htt : ∀ i, t i = 2 := fun i => by
      have := ht2 0; have := ht2 1; have := ht2 2; have := ht2 3
      fin_cases i <;> simp <;> omega
    right
    refine ⟨fun i => y i * (1 - Complex.I), fun i => by
      show (y i * (1 - Complex.I)) ^ 4 = 1
      rw [hy i]; exact pow_four_of_half (htt i), ?_⟩
    have hvec : ∑ i, y i • e i = ((1 + Complex.I) / 2) • patternVec e fun i => y i * (1 - Complex.I) := by
      simp only [patternVec, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ring_nf; rw [Complex.I_sq]; ring
    rw [hvec]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by
      intro h; have := congrArg Complex.re h; simp at this)) _

omit [FiniteDimensional ℂ V] in
theorem coord_patternVec (ζ : Fin 4 → ℂ) (i : Fin 4) : inner ℂ (e i) (patternVec e ζ) = ζ i :=
  he.inner_right_fintype ζ i

omit [FiniteDimensional ℂ V] in
theorem span_ne_pattern {i : Fin 4} {ζ : Fin 4 → ℂ} (hζ : ∀ j, ζ j ^ 4 = 1) :
    ℂ ∙ e i ≠ ℂ ∙ patternVec e ζ := by
  intro h
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (patternVec e ζ) :
    patternVec e ζ ∈ ℂ ∙ e i)
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ i := ⟨i + 1, by simp⟩
  have := coord_patternVec he ζ j
  rw [← hc, inner_smul_right, orthonormal_iff_ite.mp he, if_neg hj, mul_zero] at this
  have h4 := hζ j; rw [← this] at h4; norm_num at h4

omit [FiniteDimensional ℂ V] in
theorem prod_eq_one_of_span_sum {ζ : Fin 4 → ℂ} (hζ : ∀ j, ζ j ^ 4 = 1)
    (h : ℂ ∙ ∑ i, e i = ℂ ∙ patternVec e ζ) : ∏ i, ζ i = 1 := by
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (patternVec e ζ) :
    patternVec e ζ ∈ ℂ ∙ ∑ i, e i)
  have hcoord : ∀ j, ζ j = c := fun j => by
    have := coord_patternVec he ζ j
    rw [← hc, inner_smul_right, show inner ℂ (e j) (∑ i, e i) = 1 by
      simpa [patternVec] using coord_patternVec he (fun _ => 1) j, mul_one] at this
    exact this.symm
  rw [Fin.prod_univ_four, hcoord, hcoord, hcoord, hcoord, ← hcoord 0]
  have := hζ 0; rw [← this]; ring

theorem bLines_four_subset_o4 : bLines e 4 ⊆ latticeLines (o4Lattice e) := by
  rintro ℓ (hℓ | ⟨i, rfl⟩)
  · exact dLines_four_subset_o4 he hℓ
  · exact span_mem_o4 he i

/-- **`O₄`.** The model `O₄ = B_4^{(4)} ∪ {patterns with (∏ ζ i)² = 1}` is the line system of the
lattice `O₄`. -/
theorem o4Model_eq_latticeLines : o4Model e 1 = latticeLines (o4Lattice e) := by
  have hlines : ∀ ℓ ∈ latticeLines (o4Lattice e), ℓ ∈ bLines e 4 ∨
      ∃ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 4 = 1) ∧ ℓ = ℂ ∙ patternVec e ζ := by
    rintro _ ⟨r, hr, rfl⟩; exact o4_root_lines he hr
  have h0 := span_mem_o4 he 0
  have hs := span_sum_mem_o4 he
  rcases eq_of_lines_dFour_four he (isKSystem_o4Lines he) (dLines_four_subset_o4 he) hlines with
    h | h | ⟨c, -, h⟩ | ⟨ε, -, h⟩
  · rw [h] at h0
    obtain ⟨p, q, hpq, ζ, hζ, heq⟩ := h0
    exact absurd heq (span_ne_span_sub he hpq (by rintro rfl; simp at hζ))
  · rw [h] at hs; exact absurd hs (sum_not_mem_bLines he)
  · rw [h] at h0
    rcases h0 with ⟨p, q, hpq, ζ, hζ, heq⟩ | ⟨ζ, hζ, -, heq⟩
    · exact absurd heq (span_ne_span_sub he hpq (by rintro rfl; simp at hζ))
    · exact absurd heq (span_ne_pattern he hζ)
  · have hε : ε = 1 := by
      have hs' := hs; rw [h] at hs'
      rcases hs' with hb | ⟨ζ, hζ, hp, heq⟩
      · exact absurd hb (sum_not_mem_bLines he)
      · rw [← hp, prod_eq_one_of_span_sum he hζ heq, one_pow]
    rw [h, hε]

theorem not_isDecomposable_o4 : ¬ IsDecomposable (latticeLines (o4Lattice e)) := by
  refine not_isDecomposable_of_frame he (by norm_num : 0 < 4) (by simp) (dLines_four_subset_o4 he)
    fun ℓ hℓ => Or.inl ?_
  obtain ⟨r, ⟨hr, hrr⟩, rfl⟩ := hℓ
  have hr0 : r ≠ 0 := by rintro rfl; simp at hrr
  have hrs : r ∈ Submodule.span ℂ (Set.range e) := by
    obtain ⟨_, ⟨x, -, -, rfl⟩, c, -, rfl⟩ := hr
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  obtain ⟨i, hi⟩ := exists_coord_ne_zero he hrs hr0
  exact exists_not_isOrtho_dLines he (by simp) (one_pow 4) (by norm_num : (-1 : ℂ) ^ 4 = 1)
    (by norm_num) hi

theorem finite_o4 : (latticeLines (o4Lattice e)).Finite :=
  (finite_latticeRoots (isIntegralLattice_o4Lattice he) one_le_of_mem_gaussian).image _

variable (hspan : Submodule.span ℂ (Set.range e) = ⊤)
include hspan

theorem sSup_o4 : sSup (latticeLines (o4Lattice e)) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_sSup_of_mem (span_mem_o4 he i) (mem_span_singleton_self _)

/-- No unit vector is orthogonal or at `45°` to every line of `O₄`. -/
theorem no_bad_o4 (a : V) (ha : ‖a‖ = 1) : ¬ ∀ ℓ ∈ latticeLines (o4Lattice e), ∀ x : V,
    ‖x‖ = 1 → ℓ = ℂ ∙ x → inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2 := by
  intro hbad
  set β : Fin 4 → ℂ := fun i => inner ℂ a (e i)
  have hc : ∀ i, ‖β i‖ ^ 2 = 0 ∨ ‖β i‖ ^ 2 = 1 / 2 := fun i => by
    rcases hbad _ (span_mem_o4 he i) (e i) (he.1 i) rfl with h | h
    · left; simp [β, h]
    · exact Or.inr h
  have hsum : ∑ i, ‖β i‖ ^ 2 = 1 := by
    rw [sum_normSq_inner_eq he hspan, ha, one_pow]
  have hpair : ∀ i j, i ≠ j → ∀ ζ : ℂ, ζ ^ 4 = 1 →
      ‖β i - ζ * β j‖ ^ 2 = 0 ∨ ‖β i - ζ * β j‖ ^ 2 = 1 := by
    intro i j hij ζ hζ
    have := bad_root hbad (inner_self_sub_smul_eq_two he hij (norm_eq_one_of_pow (by norm_num) hζ))
      (dLines_four_subset_o4 he ⟨i, j, hij, ζ, hζ, rfl⟩)
    rw [inner_sub_right, inner_smul_right] at this
    rcases this with h | h
    · left; simp [β, h]
    · exact Or.inr h
  rw [Fin.sum_univ_four] at hsum
  rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2 <;>
    rcases hc 3 with h3 | h3 <;> (try linarith) <;>
    first
    | exact false_of_four_values h0 h1 (hpair 0 1 (by decide))
    | exact false_of_four_values h0 h2 (hpair 0 2 (by decide))
    | exact false_of_four_values h0 h3 (hpair 0 3 (by decide))
    | exact false_of_four_values h1 h2 (hpair 1 2 (by decide))
    | exact false_of_four_values h1 h3 (hpair 1 3 (by decide))
    | exact false_of_four_values h2 h3 (hpair 2 3 (by decide))

theorem finrank_eq_four' : finrank ℂ V = 4 := by
  exact finrank_of_frame he hspan

/-- **`W(O₄)` is primitive.** -/
theorem isPrimitive_o4 :
    IsPrimitive (linMaps (lineReflectionGroup (latticeLines (o4Lattice e)) :
      Set (V ≃ₗᵢ[ℂ] V))) := fun himp => by
  have h4 := finrank_eq_four' he hspan
  obtain ⟨b, m, hm1, hD, hL⟩ := dLines_subset_of_imprimitive (finite_o4 he)
    isLineSystem_latticeLines (isStarClosed_latticeLines (isIntegralLattice_o4Lattice he))
    (not_isDecomposable_o4 he) (sSup_o4 he hspan) (by omega) himp
  have hm4 := le_four_of_dLines_subset (isKSystem_o4Lines he) b.orthonormal
    (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (by omega) hD
  have hb := ncard_bLines b.orthonormal (by omega : 0 < m) (by omega)
  have he' := ncard_bLines he (by norm_num : 0 < 4) (by norm_num)
  have hlt : (bLines e 4).ncard < (latticeLines (o4Lattice e)).ncard :=
    Set.ncard_lt_ncard ⟨bLines_four_subset_o4 he, fun h => sum_not_mem_bLines he
      (h (span_sum_mem_o4 he))⟩ (finite_o4 he)
  have hle : (latticeLines (o4Lattice e)).ncard ≤ (bLines b m).ncard :=
    Set.ncard_le_ncard hL (Set.finite_of_ncard_ne_zero (by rw [hb]; positivity))
  rw [hb, h4] at hle
  rw [he'] at hlt
  norm_num [Nat.choose] at hle hlt
  nlinarith

/-- **The root lines of `W(O₄)`.** -/
theorem rootLines_o4 :
    rootLines (lineReflectionGroup (latticeLines (o4Lattice e))) = latticeLines (o4Lattice e) :=
  rootLines_eq_of_no_bad (finite_o4 he) isLineSystem_latticeLines
    (isStarClosed_latticeLines (isIntegralLattice_o4Lattice he)) (not_isDecomposable_o4 he)
    (sSup_o4 he hspan) (by rw [finrank_eq_four' he hspan]; norm_num) (isPrimitive_o4 he hspan)
    (no_bad_o4 he hspan)

end O4

section Angles

/-- Two vectors at `60°`: `4 |(x, y)|² = |x|² |y|²`. -/
def At60 (x y : V) : Prop := 4 * ‖inner ℂ x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2

omit [FiniteDimensional ℂ V] in
theorem at60_smul_iff {x y : V} (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    At60 (c • x) (d • y) ↔ At60 x y := by
  unfold At60
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, norm_smul,
    norm_smul]
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hcd : 0 < (‖c‖ * ‖d‖) ^ 2 := by positivity
  constructor <;> intro h <;> nlinarith

omit [FiniteDimensional ℂ V] in
theorem at60_of_span_eq {x x' y y' : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxx : ℂ ∙ x = ℂ ∙ x')
    (hyy : ℂ ∙ y = ℂ ∙ y') (h : At60 x y) : At60 x' y' := by
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp (hxx ▸ mem_span_singleton_self x' : x' ∈ ℂ ∙ x)
  obtain ⟨d, rfl⟩ := mem_span_singleton.mp (hyy ▸ mem_span_singleton_self y' : y' ∈ ℂ ∙ y)
  have hc : c ≠ 0 := by
    rintro rfl; rw [zero_smul, Submodule.span_zero_singleton] at hxx
    exact hx ((Submodule.span_singleton_eq_bot).mp hxx)
  have hd : d ≠ 0 := by
    rintro rfl; rw [zero_smul, Submodule.span_zero_singleton] at hyy
    exact hy ((Submodule.span_singleton_eq_bot).mp hyy)
  exact (at60_smul_iff c d hc hd).mpr h

omit [FiniteDimensional ℂ V] in
/-- A coordinate vector is at `60°` to no vector of `B_N^{(m)}`. -/
theorem not_at60_bLines {ι : Type*} [DecidableEq ι] {b : ι → V} (hb : Orthonormal ℂ b) {m : ℕ}
    (hm : 0 < m) (j : ι) {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ bLines b m) {y : V} (hy : y ≠ 0)
    (hℓy : ℓ = ℂ ∙ y) : ¬ At60 (b j) y := by
  have hbb : ∀ i k, inner ℂ (b i) (b k) = if i = k then (1 : ℂ) else 0 := fun i k =>
    orthonormal_iff_ite.mp hb i k
  intro h
  rcases hℓ with ⟨p, q, hpq, ζ, hζ, heq⟩ | ⟨k, heq⟩
  · have hζn := norm_eq_one_of_pow hm hζ
    have hne : b p - ζ • b q ≠ 0 := by
      intro h0; have := inner_self_sub_smul_eq_two hb hpq hζn; rw [h0, inner_zero_left] at this
      norm_num at this
    have h' := at60_of_span_eq (hb.ne_zero j) hy rfl (hℓy.symm.trans heq) h
    unfold At60 at h'
    have hn : ‖b p - ζ • b q‖ ^ 2 = 2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) (b p - ζ • b q)
      rw [inner_self_sub_smul_eq_two hb hpq hζn] at this; norm_num at this; linarith
    rw [hn, hb.1 j, inner_sub_right, inner_smul_right, hbb, hbb] at h'
    by_cases hjp : j = p
    · subst hjp; simp [hpq] at h'
    · by_cases hjq : j = q
      · subst hjq; simp [hjp, hζn] at h'
      · simp [hjp, hjq] at h'
  · have h' := at60_of_span_eq (hb.ne_zero j) hy rfl (hℓy.symm.trans heq.symm) h
    unfold At60 at h'
    rw [hb.1 j, hb.1 k, hbb] at h'
    by_cases hjk : j = k <;> simp [hjk] at h' <;> norm_num at h'

end Angles

section N4

variable {e : Fin 4 → V}

/-- The quartic `∑ y i ⁴ - 12 ∏ y i` in the coordinates `y i = (e i, x)`. It is invariant under
`W(N₄)` but not under `W(O₄)`. -/
noncomputable def quart (e : Fin 4 → V) (x : V) : ℂ :=
  ∑ i, inner ℂ (e i) x ^ 4 - 12 * ∏ i, inner ℂ (e i) x

omit [FiniteDimensional ℂ V] in
theorem quart_smul (c : ℂ) (x : V) : quart e (c • x) = c ^ 4 * quart e x := by
  simp only [quart, inner_smul_right, mul_pow, Fin.sum_univ_four, Fin.prod_univ_four]; ring

theorem quart_perm {y y' k : Fin 4 → ℂ} (σ : Equiv.Perm (Fin 4)) (hk : ∀ i, k i ^ 4 = 1)
    (hprod : ∏ i, k i = 1) (hy : ∀ i, y' i = k i * y (σ i)) :
    ∑ i, y' i ^ 4 - 12 * ∏ i, y' i = ∑ i, y i ^ 4 - 12 * ∏ i, y i := by
  have h1 : ∑ i, y' i ^ 4 = ∑ i, y i ^ 4 := by
    simp only [hy, mul_pow, hk, one_mul]
    exact Equiv.sum_comp σ (fun i => y i ^ 4)
  have h2 : ∏ i, y' i = ∏ i, y i := by
    simp only [hy, Finset.prod_mul_distrib, hprod, one_mul]
    exact Equiv.prod_comp σ y
  rw [h1, h2]


/-- **`N₄` (pair lemma).** Two complex numbers with `|x - ζ y|² ∈ {0, 1}` for all fourth roots of
unity have `|x|² + |y|² = 0`, or `|x|² + |y|² = 1` and one of them vanishes. -/
theorem pair_four {x y : ℂ}
    (h : ∀ ζ : ℂ, ζ ^ 4 = 1 → ‖x - ζ * y‖ ^ 2 = 0 ∨ ‖x - ζ * y‖ ^ 2 = 1) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 ∨ (‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 ∧ (‖x‖ ^ 2 = 0 ∨ ‖y‖ ^ 2 = 0)) := by
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have h1 := h 1 (one_pow 4)
  have h2 := h (-1) (by norm_num)
  have h3 := h Complex.I hI4
  have h4 := h (-Complex.I) (by rw [neg_pow, hI4]; norm_num)
  simp only [Complex.sq_norm, Complex.normSq_apply] at h1 h2 h3 h4 ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2 h3 h4
  set a := x.re; set b := x.im; set c := y.re; set d := y.im
  have key : ∀ P Q u v : ℝ, 0 ≤ P → 0 ≤ Q → u ^ 2 + v ^ 2 = P * Q →
      (P + Q - 2 * u = 0 ∨ P + Q - 2 * u = 1) → (P + Q + 2 * u = 0 ∨ P + Q + 2 * u = 1) →
      (P + Q + 2 * v = 0 ∨ P + Q + 2 * v = 1) → (P + Q - 2 * v = 0 ∨ P + Q - 2 * v = 1) →
      P + Q = 0 ∨ (P + Q = 1 ∧ (P = 0 ∨ Q = 0)) := by
    intro P Q u v hP hQ hid h1 h2 h3 h4
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4
    all_goals first
      | (left; linarith)
      | (exfalso; linarith)
      | (exfalso; nlinarith [sq_nonneg (P - Q)])
      | (right
         have hu : u = 0 := by linarith
         have hv : v = 0 := by linarith
         rw [hu, hv] at hid
         exact ⟨by linarith, by
           rcases mul_eq_zero.mp (by linarith : P * Q = 0) with h | h
           · exact Or.inl h
           · exact Or.inr h⟩)
  have := key (a * a + b * b) (c * c + d * d) (a * c + b * d) (a * d - b * c)
    (by nlinarith [mul_self_nonneg a, mul_self_nonneg b])
    (by nlinarith [mul_self_nonneg c, mul_self_nonneg d]) (by ring)
    (by convert h1 using 2 <;> ring) (by convert h2 using 2 <;> ring)
    (by convert h3 using 2 <;> ring) (by convert h4 using 2 <;> ring)
  convert this using 2 <;> ring_nf

variable (he : Orthonormal ℂ e)
include he

omit [FiniteDimensional ℂ V] in
theorem coord_sub_smul (a b i : Fin 4) (ζ : ℂ) :
    inner ℂ (e i) (e a - ζ • e b) = (if i = a then 1 else 0) - ζ * (if i = b then 1 else 0) := by
  rw [inner_sub_right, inner_smul_right, orthonormal_iff_ite.mp he, orthonormal_iff_ite.mp he]

/-- `P₄` is invariant under the reflection in a line of `D_4^{(4)}`. -/
theorem quart_reflect_dLine {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) (x : V) :
    quart e (lineReflection (ℂ ∙ (e a - ζ • e b)) x) = quart e x := by
  have hζn : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hζ]; simp
  have hζ' : starRingEnd ℂ ζ ^ 4 = 1 := by rw [← map_pow, hζ, map_one]
  rw [lineReflection_apply_of_inner_self_eq_two (inner_self_sub_smul_eq_two he hab
    (norm_eq_one_of_pow (by norm_num) hζ))]
  set y : Fin 4 → ℂ := fun i => inner ℂ (e i) x
  have hc : ∀ i, inner ℂ (e i) (x - inner ℂ (e a - ζ • e b) x • (e a - ζ • e b)) =
      y i - (y a - starRingEnd ℂ ζ * y b) *
        ((if i = a then 1 else 0) - ζ * (if i = b then 1 else 0)) := fun i => by
    rw [inner_sub_right, inner_smul_right, coord_sub_smul he, inner_sub_left, inner_smul_left]
  unfold quart
  simp only [hc]
  refine quart_perm (Equiv.swap a b) (k := fun i => if i = a then starRingEnd ℂ ζ else
    if i = b then ζ else 1) (fun i => by split_ifs <;> simp [hζ, hζ']) ?_ fun i => ?_
  · rw [Fin.prod_univ_four]
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linear_combination hζn
  · by_cases hia : i = a
    · subst hia; simp [hab, Equiv.swap_apply_left, y]
    · by_cases hib : i = b
      · subst hib; simp [hia, Equiv.swap_apply_right, y]
        linear_combination (-(inner ℂ (e i) x)) * hζn
      · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib, y]

/-- `P₄` is invariant under the reflection in a pattern line with `∏ τ i = 1`. -/
theorem quart_reflect_pattern {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) (hprod : ∏ i, τ i = 1)
    (x : V) : quart e (lineReflection (ℂ ∙ patternVec e τ) x) = quart e x := by
  have hτn : ∀ i, starRingEnd ℂ (τ i) * τ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hτ i)]; simp
  have hww : ‖patternVec e τ‖ ^ 2 = 4 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (patternVec e τ)
    rw [inner_patternVec he, Fin.sum_univ_four, hτn, hτn, hτn, hτn] at h
    norm_num at h; linarith
  set y : Fin 4 → ℂ := fun i => inner ℂ (e i) x
  set z : Fin 4 → ℂ := fun i => starRingEnd ℂ (τ i) * y i
  set S := ∑ i, z i
  have hs : inner ℂ (patternVec e τ) x = S := by
    simp only [patternVec, sum_inner, inner_smul_left, S, z, y]
  have hy : ∀ i, y i = τ i * z i := fun i => by
    simp only [z]; linear_combination (-(y i)) * hτn i
  have hy' : ∀ i, inner ℂ (e i) (lineReflection (ℂ ∙ patternVec e τ) x) = τ i * (z i - S / 2) := by
    intro i
    rw [lineReflection_apply, Submodule.starProjection_singleton, hs, hww, inner_sub_right,
      inner_smul_right, inner_smul_right, coord_patternVec he]
    change y i - _ = _
    rw [hy i]; push_cast; ring
  unfold quart
  rw [quart_perm (y := fun i => z i - S / 2) 1 hτ hprod fun i => hy' i,
    quart_perm (y := z) (y' := y) 1 hτ hprod fun i => hy i]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, S]
  ring

omit [FiniteDimensional ℂ V] in
theorem quart_cond_iff {x x' : V} (hx : x ≠ 0) (hx' : x' ≠ 0) (h : ℂ ∙ x = ℂ ∙ x') :
    2 * ‖quart e x‖ = ‖x‖ ^ 4 ↔ 2 * ‖quart e x'‖ = ‖x'‖ ^ 4 := by
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self x : x ∈ ℂ ∙ x')
  have hc : c ≠ 0 := by rintro rfl; simp at hx
  have hc4 : 0 < ‖c‖ ^ 4 := by positivity
  rw [quart_smul, norm_mul, norm_smul, norm_pow, mul_pow]
  constructor <;> intro h <;> nlinarith

omit [FiniteDimensional ℂ V] in
theorem quart_dLine {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    quart e (e a - ζ • e b) = 2 := by
  unfold quart
  simp only [coord_sub_smul he]
  fin_cases a <;> fin_cases b <;> simp at hab <;>
    simp [Fin.sum_univ_four, Fin.prod_univ_four, Even.neg_pow (by decide : Even 4), hζ] <;>
    norm_num

omit [FiniteDimensional ℂ V] in
theorem quart_coord (a : Fin 4) : quart e (e a) = 1 := by
  unfold quart
  simp only [orthonormal_iff_ite.mp he]
  fin_cases a <;> simp [Fin.sum_univ_four, Fin.prod_univ_four]

omit [FiniteDimensional ℂ V] in
theorem quart_pattern (τ : Fin 4 → ℂ) (hτ : ∀ i, τ i ^ 4 = 1) :
    quart e (patternVec e τ) = 4 - 12 * ∏ i, τ i := by
  unfold quart
  simp only [coord_patternVec he, hτ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

omit [FiniteDimensional ℂ V] in
theorem norm_patternVec (τ : Fin 4 → ℂ) (hτ : ∀ i, τ i ^ 4 = 1) : ‖patternVec e τ‖ = 2 := by
  have hτn : ∀ i, starRingEnd ℂ (τ i) * τ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hτ i)]; simp
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (patternVec e τ)
  rw [inner_patternVec he, Fin.sum_univ_four, hτn, hτn, hτn, hτn] at h
  norm_num at h
  nlinarith [norm_nonneg (patternVec e τ)]

omit [FiniteDimensional ℂ V] in
theorem norm_sub_smul_sq {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ‖e a - ζ • e b‖ ^ 2 = 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (e a - ζ • e b)
  rw [inner_self_sub_smul_eq_two he hab (norm_eq_one_of_pow (by norm_num) hζ)] at h
  norm_num at h; linarith

omit [FiniteDimensional ℂ V] in
theorem patternVec_ne_zero (τ : Fin 4 → ℂ) (hτ : ∀ i, τ i ^ 4 = 1) : patternVec e τ ≠ 0 := by
  intro h; have := norm_patternVec he τ hτ; rw [h, norm_zero] at this; norm_num at this

omit [FiniteDimensional ℂ V] in
theorem sub_smul_ne_zero {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    e a - ζ • e b ≠ 0 := by
  intro h; have := norm_sub_smul_sq he hab hζ; rw [h, norm_zero] at this; norm_num at this

/-- The lines of `O₄` on which `2 |P₄| = |x|⁴`. -/
def n4Set (e : Fin 4 → V) : Set (Submodule ℂ V) :=
  {ℓ | ℓ ∈ latticeLines (o4Lattice e) ∧ ∃ x, x ≠ 0 ∧ ℓ = ℂ ∙ x ∧ 2 * ‖quart e x‖ = ‖x‖ ^ 4}

theorem n4Model_eq_n4Set : n4Model e 1 = n4Set e := by
  ext ℓ
  constructor
  · rintro (⟨a, b, hab, ζ, hζ, rfl⟩ | ⟨τ, hτ, hp, rfl⟩)
    · refine ⟨dLines_four_subset_o4 he ⟨a, b, hab, ζ, hζ, rfl⟩, _, sub_smul_ne_zero he hab hζ,
        rfl, ?_⟩
      rw [quart_dLine he hab hζ, show ‖e a - ζ • e b‖ ^ 4 = (‖e a - ζ • e b‖ ^ 2) ^ 2 by ring,
        norm_sub_smul_sq he hab hζ]; norm_num
    · refine ⟨(o4Model_eq_latticeLines he) ▸ Or.inr ⟨τ, hτ, by rw [hp]; norm_num, rfl⟩, _,
        patternVec_ne_zero he τ hτ, rfl, ?_⟩
      rw [quart_pattern he τ hτ, hp, norm_patternVec he τ hτ]; norm_num
  · rintro ⟨hℓ, x, hx0, rfl, hq⟩
    obtain ⟨r, hr, hrx⟩ := hℓ
    rcases o4_root_lines he hr with (hD | ⟨a, ha⟩) | ⟨τ, hτ, hrτ⟩
    · exact Or.inl (hrx ▸ hD)
    · exfalso
      have := (quart_cond_iff he hx0 (he.ne_zero a) (hrx.symm.trans ha.symm)).mp hq
      rw [quart_coord he, he.1 a] at this
      norm_num at this
    · have h := (quart_cond_iff he hx0 (patternVec_ne_zero he τ hτ) (hrx.symm.trans hrτ)).mp hq
      rw [quart_pattern he τ hτ, norm_patternVec he τ hτ] at h
      set p := ∏ i, τ i
      have hp4 : p ^ 4 = 1 := by simp only [p, ← Finset.prod_pow, hτ, Finset.prod_const_one]
      have hpn : ‖p‖ = 1 := norm_eq_one_of_pow (by norm_num) hp4
      have hp1 : p = 1 := by
        have h8 : ‖(4 : ℂ) - 12 * p‖ ^ 2 = 64 := by nlinarith [norm_nonneg ((4 : ℂ) - 12 * p)]
        rw [Complex.sq_norm, Complex.normSq_apply] at h8
        have hpn2 : p.re ^ 2 + p.im ^ 2 = 1 := by
          have := hpn; rw [Complex.norm_eq_sqrt_sq_add_sq] at this
          have := Real.sqrt_eq_one.mp this; linarith
        simp at h8
        have hre : p.re = 1 := by nlinarith
        have him : p.im = 0 := by nlinarith
        exact Complex.ext (by simpa using hre) (by simpa using him)
      exact Or.inr ⟨τ, hτ, hp1, hrx.symm.trans hrτ⟩

theorem isStarClosed_n4Set : IsStarClosed (n4Set e) := by
  intro ℓ hℓ m hm
  obtain ⟨hmL, x, hx0, rfl, hq⟩ := hm
  have hΛ := isStarClosed_latticeLines (isIntegralLattice_o4Lattice he)
  refine ⟨hΛ ℓ hℓ.1 _ hmL, lineReflection ℓ x, by simpa using hx0, ?_, ?_⟩
  · rw [Submodule.map_span, Set.image_singleton, linMap_apply]
  · have hinv : quart e (lineReflection ℓ x) = quart e x := by
      rcases (n4Model_eq_n4Set he ▸ hℓ : ℓ ∈ n4Model e 1) with ⟨a, b, hab, ζ, hζ, rfl⟩ |
        ⟨τ, hτ, hp, rfl⟩
      · exact quart_reflect_dLine he hab hζ x
      · exact quart_reflect_pattern he hτ hp x
    rw [hinv, LinearIsometryEquiv.norm_map]; exact hq

theorem isStarClosed_n4Model : IsStarClosed (n4Model e 1) :=
  n4Model_eq_n4Set he ▸ isStarClosed_n4Set he

theorem n4Model_subset_o4 : n4Model e 1 ⊆ latticeLines (o4Lattice e) :=
  fun ℓ h => ((n4Model_eq_n4Set he ▸ h : ℓ ∈ n4Set e)).1

theorem finite_n4Model : (n4Model e 1).Finite := (finite_o4 he).subset (n4Model_subset_o4 he)

theorem isKSystem_n4Model : IsKSystem 4 (n4Model e 1) := by
  refine (isKSystem_o4Lines he).of_subset (n4Model_subset_o4 he) (isStarClosed_n4Model he)
    (Or.inl ⟨0, 1, by decide, 1, one_pow 4, rfl⟩)
    (Or.inl ⟨0, 1, by decide, Complex.I, by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num, rfl⟩) ?_
  refine (orderOf_lineReflection_mul_of_inner_self_eq_two
    (inner_self_sub_smul_eq_two he (by decide) (by simp))
    (inner_self_sub_smul_eq_two he (by decide) (by simp))).2.1 ?_
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he, orthonormal_iff_ite.mp he,
    orthonormal_iff_ite.mp he, orthonormal_iff_ite.mp he]
  simp [Complex.sq_norm, Complex.normSq_apply]
  norm_num

theorem exists_not_isOrtho_o4 {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ latticeLines (o4Lattice e)) :
    ∃ d ∈ dLines e 4, ¬ ℓ ⟂ d := by
  obtain ⟨r, ⟨hr, hrr⟩, rfl⟩ := hℓ
  have hr0 : r ≠ 0 := by rintro rfl; simp at hrr
  have hrs : r ∈ Submodule.span ℂ (Set.range e) := by
    obtain ⟨_, ⟨x, -, -, rfl⟩, c, -, rfl⟩ := hr
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  obtain ⟨i, hi⟩ := exists_coord_ne_zero he hrs hr0
  exact exists_not_isOrtho_dLines he (by simp) (one_pow 4) (by norm_num : (-1 : ℂ) ^ 4 = 1)
    (by norm_num) hi

theorem dLines_subset_n4Model : dLines e 4 ⊆ n4Model e 1 := Set.subset_union_left

theorem not_isDecomposable_n4Model : ¬ IsDecomposable (n4Model e 1) :=
  not_isDecomposable_of_frame he (by norm_num : 0 < 4) (by simp) (dLines_subset_n4Model he)
    fun ℓ hℓ => Or.inl (exists_not_isOrtho_o4 he (n4Model_subset_o4 he hℓ))

omit [FiniteDimensional ℂ V] in
/-- Every line of `N₄` has a line of `N₄` at `60°`. -/
theorem exists_at60_n4Model {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ n4Model e 1) :
    ∃ x y : V, x ≠ 0 ∧ y ≠ 0 ∧ ℓ = ℂ ∙ x ∧ ℂ ∙ y ∈ n4Model e 1 ∧ At60 x y := by
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  rcases hℓ with ⟨a, b, hab, ζ, hζ, rfl⟩ | ⟨τ, hτ, hp, rfl⟩
  · obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
      by_contra! hall
      have : (Finset.univ : Finset (Fin 4)) ⊆ {a, b} := fun k _ => by
        by_cases h : k = a
        · simp [h]
        · simp [hall k h]
      have := (Finset.card_le_card this).trans Finset.card_le_two
      simp at this
    refine ⟨_, e b - (1 : ℂ) • e c, sub_smul_ne_zero he hab hζ,
      sub_smul_ne_zero he (Ne.symm hcb) (one_pow 4), rfl,
      Or.inl ⟨b, c, Ne.symm hcb, 1, one_pow 4, rfl⟩, ?_⟩
    unfold At60
    rw [norm_sub_smul_sq he hab hζ, norm_sub_smul_sq he (Ne.symm hcb) (one_pow 4)]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hee, hee, hee, hee]
    simp [hab, hca, hcb, Ne.symm hab, Ne.symm hca, Ne.symm hcb, norm_eq_one_of_pow (by norm_num) hζ]
    norm_num
  · have hτn : ∀ i, starRingEnd ℂ (τ i) * τ i = 1 := fun i => by
      rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hτ i)]; simp
    set ζ := Complex.I * starRingEnd ℂ (τ 0) * τ 1
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    have hζ : ζ ^ 4 = 1 := by
      have h0 : starRingEnd ℂ (τ 0) ^ 4 = 1 := by rw [← map_pow, hτ 0, map_one]
      simp only [ζ, mul_pow, hI4, h0, hτ 1, one_mul]
    refine ⟨_, e 0 - ζ • e 1, patternVec_ne_zero he τ hτ, sub_smul_ne_zero he (by decide) hζ, rfl,
      Or.inl ⟨0, 1, by decide, ζ, hζ, rfl⟩, ?_⟩
    unfold At60
    rw [norm_patternVec he τ hτ, norm_sub_smul_sq he (by decide) hζ, inner_sub_right,
      inner_smul_right]
    have h0 : inner ℂ (patternVec e τ) (e 0) = starRingEnd ℂ (τ 0) := by
      rw [← inner_conj_symm, coord_patternVec he]
    have h1 : inner ℂ (patternVec e τ) (e 1) = starRingEnd ℂ (τ 1) := by
      rw [← inner_conj_symm, coord_patternVec he]
    rw [h0, h1]
    have : starRingEnd ℂ (τ 0) - ζ * starRingEnd ℂ (τ 1) = starRingEnd ℂ (τ 0) * (1 - Complex.I) := by
      simp only [ζ]; linear_combination (-(Complex.I * starRingEnd ℂ (τ 0))) * hτn 1
    rw [this, norm_mul, Complex.norm_conj, norm_eq_one_of_pow (by norm_num) (hτ 0), one_mul,
      Complex.sq_norm (1 - Complex.I), Complex.normSq_apply]
    norm_num

variable (hspan : Submodule.span ℂ (Set.range e) = ⊤)
include hspan

theorem sSup_n4Model : sSup (n4Model e 1) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (sSup_le_sSup (dLines_subset_n4Model he))
    (mem_sSup_dLines he (by norm_num : 2 ≤ 4) (by simp) i)

/-- No unit vector is orthogonal or at `45°` to every line of `N₄`. -/
theorem no_bad_n4Model (a : V) (ha : ‖a‖ = 1) : ¬ ∀ ℓ ∈ n4Model e 1, ∀ x : V,
    ‖x‖ = 1 → ℓ = ℂ ∙ x → inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2 := by
  intro hbad
  set β : Fin 4 → ℂ := fun i => inner ℂ a (e i)
  have hsum : ∑ i, ‖β i‖ ^ 2 = 1 := by rw [sum_normSq_inner_eq he hspan, ha, one_pow]
  have hpair : ∀ i j, i ≠ j → ‖β i‖ ^ 2 + ‖β j‖ ^ 2 = 0 ∨
      (‖β i‖ ^ 2 + ‖β j‖ ^ 2 = 1 ∧ (‖β i‖ ^ 2 = 0 ∨ ‖β j‖ ^ 2 = 0)) := by
    intro i j hij
    refine pair_four fun ζ hζ => ?_
    have := bad_root hbad (inner_self_sub_smul_eq_two he hij (norm_eq_one_of_pow (by norm_num) hζ))
      (dLines_subset_n4Model he ⟨i, j, hij, ζ, hζ, rfl⟩)
    rw [inner_sub_right, inner_smul_right] at this
    rcases this with h | h
    · left; simp [β, h]
    · exact Or.inr h
  obtain ⟨i, hi⟩ : ∃ i, ‖β i‖ ^ 2 ≠ 0 := by
    by_contra! h; simp [h] at hsum
  have hj : ∀ j, j ≠ i → β j = 0 := fun j hji => by
    rcases hpair i j (Ne.symm hji) with h | ⟨-, h | h⟩
    · exact absurd (by nlinarith [sq_nonneg ‖β j‖] : ‖β i‖ ^ 2 = 0) hi
    · exact absurd h hi
    · simpa using h
  have hti : ‖β i‖ = 1 := by
    have : ‖β i‖ ^ 2 = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_zero fun j hj' => by
        rw [hj j (Finset.ne_of_mem_erase hj')]; simp, add_zero] at hsum
      exact hsum
    nlinarith [norm_nonneg (β i)]
  have hi' : ‖inner ℂ (e i) a‖ = 1 := by rw [norm_inner_symm]; exact hti
  have hfa := eq_smul_of_norm_inner_eq_one ha (he.1 i) hi'
  have hp : ℂ ∙ patternVec e (fun _ => 1) ∈ n4Model e 1 :=
    Or.inr ⟨fun _ => 1, fun _ => one_pow 4, by simp, rfl⟩
  have hn : ‖(1 / 2 : ℂ) • patternVec e (fun _ => 1)‖ = 1 := by
    rw [norm_smul, norm_patternVec he _ fun _ => one_pow 4]; norm_num
  rcases hbad _ hp _ hn (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) _).symm
    with h | h
  · rw [hfa, inner_smul_left, inner_smul_right, coord_patternVec he] at h
    simp only [mul_one, mul_eq_zero, map_eq_zero] at h
    rcases h with h | h
    · rw [h, norm_zero] at hi'; exact zero_ne_one hi'
    · norm_num at h
  · rw [hfa, inner_smul_left, inner_smul_right, coord_patternVec he, norm_mul, norm_mul,
      Complex.norm_conj, hi'] at h
    norm_num at h

/-- **`W(N₄)` is primitive.** -/
theorem isPrimitive_n4Model :
    IsPrimitive (linMaps (lineReflectionGroup (n4Model e 1) : Set (V ≃ₗᵢ[ℂ] V))) := fun himp => by
  have h4 := finrank_eq_four' he hspan
  obtain ⟨b, m, hm1, hD, hL⟩ := dLines_subset_of_imprimitive (finite_n4Model he)
    (isKSystem_n4Model he).1 (isStarClosed_n4Model he) (not_isDecomposable_n4Model he)
    (sSup_n4Model he hspan) (by omega) himp
  have hm4 := le_four_of_dLines_subset (isKSystem_n4Model he) b.orthonormal
    (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (by omega) hD
  have hD24 : 24 ≤ (n4Model e 1).ncard := by
    have := Set.ncard_le_ncard (dLines_subset_n4Model he) (finite_n4Model he)
    rw [ncard_dLines he (by norm_num)] at this; norm_num [Nat.choose] at this; exact this
  have hs : ℂ ∙ ∑ i, e i ∈ n4Model e 1 := Or.inr ⟨fun _ => 1, fun _ => one_pow 4, by simp,
    by simp [patternVec]⟩
  have hsD : ℂ ∙ ∑ i, e i ∉ dLines e 4 := fun h => sum_not_mem_bLines he (Or.inl h)
  have hlt : (dLines e 4).ncard < (n4Model e 1).ncard :=
    Set.ncard_lt_ncard ⟨dLines_subset_n4Model he, fun h => hsD (h hs)⟩ (finite_n4Model he)
  rw [ncard_dLines he (by norm_num)] at hlt
  norm_num [Nat.choose] at hlt
  by_cases hcoord : ∃ j, ℂ ∙ b j ∈ n4Model e 1
  · obtain ⟨j, hj⟩ := hcoord
    obtain ⟨x, y, hx, hy, hjx, hyN, h60⟩ := exists_at60_n4Model he hj
    exact not_at60_bLines b.orthonormal (by omega : 0 < m) j (hL hyN) hy rfl
      (at60_of_span_eq hx hy hjx.symm rfl h60)
  · push Not at hcoord
    have hsub : n4Model e 1 ⊆ dLines b m := fun ℓ hℓ => by
      rcases hL hℓ with h | ⟨j, rfl⟩
      · exact h
      · exact absurd hℓ (hcoord j)
    have hle := Set.ncard_le_ncard hsub (Set.finite_of_ncard_ne_zero (by
      rw [ncard_dLines b.orthonormal (by omega)]; rw [h4]; norm_num [Nat.choose]; omega))
    rw [ncard_dLines b.orthonormal (by omega), h4] at hle
    norm_num [Nat.choose] at hle
    omega

/-- **The root lines of `W(N₄)`.** -/
theorem rootLines_n4Model : rootLines (lineReflectionGroup (n4Model e 1)) = n4Model e 1 :=
  rootLines_eq_of_no_bad (finite_n4Model he) (isKSystem_n4Model he).1 (isStarClosed_n4Model he)
    (not_isDecomposable_n4Model he) (sSup_n4Model he hspan)
    (by rw [finrank_eq_four' he hspan]; norm_num) (isPrimitive_n4Model he hspan)
    (no_bad_n4Model he hspan)

end N4

section J3

theorem im_lamRing {z : ℂ} (hz : z ∈ lamRing) : ∃ b : ℤ, z.im = -(b * √7 / 2) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨b, by simp [lam]; ring⟩

theorem one_add_omega_not_mem_lamRing : 1 + omega ∉ lamRing := by
  intro h
  obtain ⟨b, hb⟩ := im_lamRing h
  simp [omega] at hb
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have : (7 * b ^ 2 : ℝ) = 3 := by
    have e : √3 = -(b * √7) := by linarith
    have := congrArg (· ^ 2) e
    rw [h3, neg_sq, mul_pow, h7] at this; linarith
  have : (7 * b ^ 2 : ℤ) = 3 := by exact_mod_cast this
  omega

theorem one_add_I_not_mem_lamRing : 1 + Complex.I ∉ lamRing := by
  intro h
  obtain ⟨b, hb⟩ := im_lamRing h
  simp at hb
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have : (7 * b ^ 2 : ℝ) = 4 := by
    have e : (2 : ℝ) = -(b * √7) := by linarith
    have := congrArg (· ^ 2) e
    rw [neg_sq, mul_pow, h7] at this; linarith
  have : (7 * b ^ 2 : ℤ) = 4 := by exact_mod_cast this
  omega

omit [FiniteDimensional ℂ V] in
/-- The lines of a lattice over `ℤ[λ]` contain no `D_3^{(3)}` and no `D_3^{(4)}`. -/
theorem not_dLines_subset_of_lamRing {Λ : Set V} (hΛ : IsIntegralLattice lamRing Λ)
    {κ : Type*} [DecidableEq κ] {g : κ → V} (hg : Orthonormal ℂ g) {i₀ i₁ i₂ : κ}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) {m : ℕ} (hm : m = 3 ∨ m = 4) :
    ¬ dLines g m ⊆ latticeLines Λ := by
  intro hD
  have hgg : ∀ i j, inner ℂ (g i) (g j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hg i j
  obtain ⟨ζ, hζ, hζL⟩ : ∃ ζ : ℂ, ζ ^ m = 1 ∧ 1 + ζ ∉ lamRing := by
    rcases hm with rfl | rfl
    · exact ⟨omega, omega_cube, one_add_omega_not_mem_lamRing⟩
    · exact ⟨Complex.I, by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num,
        one_add_I_not_mem_lamRing⟩
  have hm0 : 0 < m := by omega
  have hn : ∀ {i j : κ}, i ≠ j → ∀ {θ : ℂ}, θ ^ m = 1 → ‖g i - θ • g j‖ ^ 2 = 2 := by
    intro i j hij θ hθ
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (g i - θ • g j)
    rw [inner_self_sub_smul_eq_two hg hij (norm_eq_one_of_pow hm0 hθ)] at this
    norm_num at this; linarith
  have h := triple_mem hΛ (hD ⟨i₀, i₁, h01, 1, one_pow _, rfl⟩) (hD ⟨i₀, i₁, h01, ζ, hζ, rfl⟩)
    (hD ⟨i₀, i₂, h02, 1, one_pow _, rfl⟩) (mem_span_singleton_self _) (mem_span_singleton_self _)
    (mem_span_singleton_self _) (hn h01 (one_pow m)) (hn h01 hζ) (hn h02 (one_pow m))
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hgg,
    if_neg h01, if_neg h02, if_neg h12, if_neg h01.symm, if_neg h02.symm, if_neg h12.symm,
    if_true] at h
  apply hζL
  convert h using 1; simp

variable {μ : ℂ} (hL : IsLamRoot μ) {e : Fin 3 → V} (he : Orthonormal ℂ e)
include hL he

theorem lam_normSq : ‖μ‖ ^ 2 = 2 := by
  have h := hL.mul_conj
  rw [← hL.conj, mul_comm, Complex.conj_mul'] at h
  exact_mod_cast h

theorem j3_scalar_norm : starRingEnd ℂ (μ ^ 2 / 2) * (μ ^ 2 / 2) = 1 := by
  simp only [map_div₀, map_pow, hL.conj, map_ofNat]
  rw [div_mul_div_comm, ← mul_pow, mul_comm (-1 - μ), hL.mul_conj]; norm_num

theorem j3_dLine_mem {i j : Fin 3} (hij : i ≠ j) {ζ : ℂ} (hζ : ζ ^ 2 = 1) :
    ℂ ∙ (e i - ζ • e j) ∈ latticeLines (j3Lattice μ e) := by
  have hc := j3_scalar_norm hL he
  set c := μ ^ 2 / 2
  have hc0 : c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  have he' := orthonormal_const_smul he hc
  obtain ⟨r, rfl⟩ := sq_eq_one_real hζ
  have hr : (r : ℂ) = 1 ∨ (r : ℂ) = -1 := by
    have : ((r : ℂ) - 1) * ((r : ℂ) + 1) = 0 := by linear_combination hζ
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  set x : Fin 3 → ℂ := Pi.single i 1 - (r : ℂ) • Pi.single j 1
  have hxO : ∀ k, x k ∈ lamRing := fun k => by
    simp only [x, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    refine lamRing.sub_mem (by split_ifs <;> simp [lamRing.one_mem, lamRing.zero_mem])
      (lamRing.mul_mem ?_ (by split_ifs <;> simp [lamRing.one_mem, lamRing.zero_mem]))
    rcases hr with h | h <;> rw [h]
    · exact lamRing.one_mem
    · exact lamRing.neg_mem lamRing.one_mem
  have hsum : ∃ d ∈ lamRing, ∑ k, x k = (-1 - μ) * d := by
    have hs : ∑ k, x k = 1 - (r : ℂ) := by
      simp [x, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_pi_single']
    rcases hr with h | h
    · exact ⟨0, lamRing.zero_mem, by rw [hs, h]; ring⟩
    · exact ⟨μ, hL.mem, by rw [hs, h]; linear_combination -hL.mul_conj⟩
  have hvec : c • (e i - (r : ℂ) • e j) = ∑ k, x k • (c • e k) := by
    simp only [x, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, smul_smul, sub_mul, sub_smul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [smul_sub, smul_smul, mul_comm]
  have hmem : c • (e i - (r : ℂ) • e j) ∈ j3Lattice μ e :=
    ⟨_, ⟨x, hxO, hsum, hvec⟩, 0, lamRing.zero_mem, by simp⟩
  refine ⟨c • (e i - (r : ℂ) • e j), ⟨hmem, ?_⟩, ?_⟩
  · rw [inner_smul_left, inner_smul_right, inner_self_sub_smul_eq_two he hij
      (norm_eq_one_of_pow two_pos hζ), ← mul_assoc, hc, one_mul]
  · exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc0) _

theorem j3_coord_mem (i : Fin 3) : ℂ ∙ e i ∈ latticeLines (j3Lattice μ e) := by
  have hc := j3_scalar_norm hL he
  set c := μ ^ 2 / 2
  have hμ0 := hL.ne_zero
  have hroot : ((-1 - μ) * c) • e i = μ • e i := by
    congr 1; simp only [c]; linear_combination (μ / 2) * hL.mul_conj
  have hx : ∀ k, (Pi.single i (-1 - μ) : Fin 3 → ℂ) k ∈ lamRing := fun k => by
    rw [Pi.single_apply]; split_ifs
    · exact lamRing.sub_mem (lamRing.neg_mem lamRing.one_mem |> fun h => by simpa using h) hL.mem
    · exact lamRing.zero_mem
  have hv : μ • e i = ∑ k, (Pi.single i (-1 - μ) : Fin 3 → ℂ) k • (c • e k) := by
    rw [← hroot]; simp [Pi.single_apply, ite_smul, smul_smul]
  have hmem : μ • e i ∈ j3Lattice μ e :=
    ⟨_, ⟨_, hx, ⟨1, lamRing.one_mem, by simp [Finset.sum_pi_single']⟩, hv⟩, 0, lamRing.zero_mem,
      by simp⟩
  refine ⟨μ • e i, ⟨hmem, ?_⟩, ?_⟩
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 i, hL.conj]
    push_cast; linear_combination hL.mul_conj
  · exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hμ0) _

/-- The glue root `½ (μ e₀ + μ e₁ + 2 e₂)`. -/
noncomputable def j3Glue (μ : ℂ) (e : Fin 3 → V) : V := (μ / 2) • e 0 + (μ / 2) • e 1 + e 2

theorem j3_glue_mem : ℂ ∙ j3Glue μ e ∈ latticeLines (j3Lattice μ e) := by
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  refine ⟨j3Glue μ e, ⟨⟨0, ⟨0, fun _ => lamRing.zero_mem, ⟨0, lamRing.zero_mem, by simp⟩,
    by simp⟩, 1, lamRing.one_mem, by simp [j3Glue]⟩, ?_⟩, rfl⟩
  simp only [j3Glue, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee]
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false,
    map_div₀, hL.conj, map_ofNat]
  linear_combination (1 / 2 : ℂ) * hL.mul_conj

omit [FiniteDimensional ℂ V] in
theorem coord_j3Glue :
    inner ℂ (e 0) (j3Glue μ e) = μ / 2 ∧ inner ℂ (e 1) (j3Glue μ e) = μ / 2 ∧
      inner ℂ (e 2) (j3Glue μ e) = 1 := by
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  refine ⟨?_, ?_, ?_⟩ <;> simp [j3Glue, inner_add_right, inner_smul_right, hee, he.1 0, he.1 1,
    he.1 2]

theorem bLines_subset_j3 : bLines e 2 ⊆ latticeLines (j3Lattice μ e) := by
  rintro ℓ (⟨i, j, hij, ζ, hζ, rfl⟩ | ⟨i, rfl⟩)
  · exact j3_dLine_mem hL he hij hζ
  · exact j3_coord_mem hL he i

theorem j3_glue_not_mem_bLines : ℂ ∙ j3Glue μ e ∉ bLines e 2 := by
  obtain ⟨g0, g1, g2⟩ := coord_j3Glue hL he
  have hμ0 := hL.ne_zero
  have hne : ∀ k : Fin 3, inner ℂ (e k) (j3Glue μ e) ≠ 0 := fun k => by
    fin_cases k <;> simp [g0, g1, g2, hμ0]
  rintro (⟨p, q, hpq, ζ, -, heq⟩ | ⟨p, heq⟩)
  · obtain ⟨k, hkp, hkq⟩ : ∃ k : Fin 3, k ≠ p ∧ k ≠ q := by
      fin_cases p <;> fin_cases q <;> simp at hpq <;> first
        | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self _ :
      j3Glue μ e ∈ ℂ ∙ (e p - ζ • e q))
    apply hne k
    rw [← hc, inner_smul_right, inner_sub_right, inner_smul_right, orthonormal_iff_ite.mp he,
      orthonormal_iff_ite.mp he, if_neg hkp, if_neg hkq]; simp
  · obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ p := ⟨p + 1, by simp⟩
    have heq' : ℂ ∙ j3Glue μ e = ℂ ∙ e p := heq.symm
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq' ▸ mem_span_singleton_self _ :
      j3Glue μ e ∈ ℂ ∙ e p)
    apply hne k
    rw [← hc, inner_smul_right, orthonormal_iff_ite.mp he, if_neg hk]; simp

theorem exists_not_isOrtho_j3 {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ latticeLines (j3Lattice μ e)) :
    ∃ d ∈ dLines e 2, ¬ ℓ ⟂ d := by
  obtain ⟨r, ⟨hr, hrr⟩, rfl⟩ := hℓ
  have hr0 : r ≠ 0 := by rintro rfl; simp at hrr
  have hrs : r ∈ Submodule.span ℂ (Set.range e) := by
    obtain ⟨_, ⟨x, -, -, rfl⟩, c, -, rfl⟩ := hr
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))) (Submodule.smul_mem _ _ ?_)
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.subset_span ⟨2, rfl⟩) <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨i, hi⟩ := exists_coord_ne_zero he hrs hr0
  exact exists_not_isOrtho_dLines he (by simp) (one_pow 2) (by norm_num : (-1 : ℂ) ^ 2 = 1)
    (by norm_num) hi

theorem not_isDecomposable_j3 : ¬ IsDecomposable (latticeLines (j3Lattice μ e)) :=
  not_isDecomposable_of_frame he two_pos (by simp)
    (fun ℓ hℓ => bLines_subset_j3 hL he (Or.inl hℓ))
    fun ℓ hℓ => Or.inl (exists_not_isOrtho_j3 hL he hℓ)

/-- **`J₃^{(4)}`.** For `μ = λ, λ̄` the model `j3Model e μ` is the line system of the lattice
`j3Lattice μ e`. -/
theorem j3Model_eq_latticeLines : j3Model e μ = latticeLines (j3Lattice μ e) := by
  have h3 : ¬ HasDLines 4 (latticeLines (j3Lattice μ e)) 3 := by
    rintro ⟨g, hg, hD⟩
    exact not_dLines_subset_of_lamRing (isIntegralLattice_j3Lattice hL he) hg (i₀ := 0)
      (i₁ := 1) (i₂ := 2) (by decide) (by decide) (by decide) (Or.inr rfl) hD
  have hmax : ¬ HasBLines 2 (latticeLines (j3Lattice μ e)) 4 := by
    rintro ⟨g, hg, hB⟩
    have hmem : ∀ i, g i ∈ Submodule.span ℂ (Set.range e) := fun i => by
      obtain ⟨r, ⟨hr, -⟩, hrl⟩ := hB (Or.inr ⟨i, rfl⟩)
      have hrl' : ℂ ∙ g i = ℂ ∙ r := hrl.symm
      have : g i ∈ ℂ ∙ r := hrl' ▸ mem_span_singleton_self (g i)
      obtain ⟨a, ha⟩ := mem_span_singleton.mp this
      rw [← ha]; refine Submodule.smul_mem _ _ ?_
      obtain ⟨_, ⟨x, -, -, rfl⟩, c, -, rfl⟩ := hr
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))) (Submodule.smul_mem _ _ ?_)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.subset_span ⟨2, rfl⟩) <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have h4 := card_le_finrank_of_orthonormal hg hmem
    have h3 := finrank_range_le_card (R := ℂ) e
    simp only [Fintype.card_fin, Set.finrank] at h3
    omega
  have hg := j3_glue_mem hL he
  rcases eq_of_max_bTwo_three he (isKSystem_j3Lines hL he) (not_isDecomposable_j3 hL he)
    (bLines_subset_j3 hL he) h3 hmax with h | ⟨ν, hν, h⟩
  · rw [h] at hg; exact absurd hg (j3_glue_not_mem_bLines hL he)
  · have hνL : IsLamRoot ν := by rcases hν with rfl | rfl; exacts [isLamRoot_lam, isLamRoot_conj_lam]
    suffices hμν : μ = ν by subst hμν; exact h.symm
    have hg' := hg; rw [h] at hg'
    rcases hg' with hb | ⟨ζ, ⟨k, hk1, hkl⟩, heq⟩
    · exact absurd hb (j3_glue_not_mem_bLines hL he)
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self _ :
      j3Glue μ e ∈ ℂ ∙ patternVec e ζ)
    obtain ⟨g0, g1, g2⟩ := coord_j3Glue hL he
    have hcoord : ∀ i, inner ℂ (e i) (j3Glue μ e) = c * ζ i := fun i => by
      rw [← hc, inner_smul_right, patternVec, he.inner_right_fintype]
    have hμn := lam_normSq hL he
    have hνn := lam_normSq hνL he
    fin_cases k
    · -- `ζ 0 = 1`: then `c = μ/2` and `1 = c ζ 2` with `|ζ 2|² = 1/2`.
      have hc0 : c = μ / 2 := by rw [← g0, hcoord]; simp at hk1; rw [hk1, mul_one]
      have h2 := hcoord 2; rw [g2, hc0] at h2
      rcases hkl 2 (by decide) with hz | hz <;> rw [hz] at h2 <;>
      · have := congrArg (fun z => ‖z‖ ^ 2) h2
        simp only [norm_one, one_pow, norm_mul, norm_neg, norm_div, mul_pow, div_pow,
          Complex.norm_ofNat, hμn, hνn] at this
        norm_num at this
    · have hc0 : c = μ / 2 := by rw [← g1, hcoord]; simp at hk1; rw [hk1, mul_one]
      have h2 := hcoord 2; rw [g2, hc0] at h2
      rcases hkl 2 (by decide) with hz | hz <;> rw [hz] at h2 <;>
      · have := congrArg (fun z => ‖z‖ ^ 2) h2
        simp only [norm_one, one_pow, norm_mul, norm_neg, norm_div, mul_pow, div_pow,
          Complex.norm_ofNat, hμn, hνn] at this
        norm_num at this
    · have hc1 : c = 1 := by
        simp at hk1; have := hcoord 2; rw [g2, hk1, mul_one] at this; exact this.symm
      have h0 := hcoord 0; rw [g0, hc1, one_mul] at h0
      rcases hkl 0 (by decide) with hz | hz <;> rw [hz] at h0
      · linear_combination 2 * h0
      · exfalso
        have hmn : μ = -ν := by linear_combination 2 * h0
        have := hL.sq; rw [hmn] at this
        have h' := hνL.sq
        exact hνL.ne_zero (by linear_combination (-(1 : ℂ) / 2) * (this - h'))

theorem finite_j3 : (latticeLines (j3Lattice μ e)).Finite :=
  (finite_latticeRoots (isIntegralLattice_j3Lattice hL he) one_le_of_mem_lamRing).image _

variable (hspan : Submodule.span ℂ (Set.range e) = ⊤)
include hspan

theorem finrank_eq_three : finrank ℂ V = 3 := by
  exact finrank_of_frame he hspan

theorem sSup_j3 : sSup (latticeLines (j3Lattice μ e)) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_sSup_of_mem (j3_coord_mem hL he i) (mem_span_singleton_self _)

/-- No unit vector is orthogonal or at `45°` to every line of `J₃^{(4)}`. -/
theorem no_bad_j3 (a : V) (ha : ‖a‖ = 1) : ¬ ∀ ℓ ∈ latticeLines (j3Lattice μ e), ∀ x : V,
    ‖x‖ = 1 → ℓ = ℂ ∙ x → inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2 := by
  intro hbad
  set β : Fin 3 → ℂ := fun i => inner ℂ a (e i)
  have hc : ∀ i, ‖β i‖ ^ 2 = 0 ∨ ‖β i‖ ^ 2 = 1 / 2 := fun i => by
    rcases hbad _ (j3_coord_mem hL he i) (e i) (he.1 i) rfl with h | h
    · left; simp [β, h]
    · exact Or.inr h
  have hsum : ∑ i, ‖β i‖ ^ 2 = 1 := by rw [sum_normSq_inner_eq he hspan, ha, one_pow]
  have hpair : ∀ i j, i ≠ j → (‖β i - β j‖ ^ 2 = 0 ∨ ‖β i - β j‖ ^ 2 = 1) ∧
      (‖β i + β j‖ ^ 2 = 0 ∨ ‖β i + β j‖ ^ 2 = 1) := fun i j hij => by
    have hr : ∀ ζ : ℂ, ζ ^ 2 = 1 → ‖β i - ζ * β j‖ ^ 2 = 0 ∨ ‖β i - ζ * β j‖ ^ 2 = 1 := by
      intro ζ hζ
      have := bad_root hbad (inner_self_sub_smul_eq_two he hij (norm_eq_one_of_pow two_pos hζ))
        (j3_dLine_mem hL he hij hζ)
      rw [inner_sub_right, inner_smul_right] at this
      rcases this with h | h
      · left; simp [β, h]
      · exact Or.inr h
    exact ⟨by simpa using hr 1 (one_pow 2), by simpa using hr (-1) (by norm_num)⟩
  have hμn := lam_normSq hL he
  -- The pattern line with `1` at `r` and `μ/2` at `p, q`.
  have hpat : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r → β r = 0 →
      ‖β p‖ ^ 2 = 1 / 2 → ‖β q‖ ^ 2 = 1 / 2 → False := by
    intro p q r hpq hpr hqr hr hp hq
    have h1 := normSq_add_of_half hp hq (hpair p q hpq).1 (hpair p q hpq).2
    set ζ : Fin 3 → ℂ := fun i => if i = r then 1 else μ / 2
    have hJ : IsJ3Pattern μ ζ := ⟨r, by simp [ζ], fun l hl => Or.inl (by simp [ζ, hl])⟩
    have hmem : ℂ ∙ patternVec e ζ ∈ latticeLines (j3Lattice μ e) :=
      (j3Model_eq_latticeLines hL he) ▸ Or.inr ⟨ζ, hJ, rfl⟩
    have hζn : ∀ i, starRingEnd ℂ (ζ i) * ζ i = if i = r then 1 else 1 / 2 := fun i => by
      simp only [ζ]; split_ifs
      · simp
      · rw [Complex.conj_mul']
        have : ‖μ / 2‖ ^ 2 = 1 / 2 := by rw [norm_div, div_pow, hμn]; norm_num
        rw [show ((‖μ / 2‖ : ℂ)) ^ 2 = ((‖μ / 2‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, this]; push_cast; ring
    have hww : inner ℂ (patternVec e ζ) (patternVec e ζ) = (2 : ℂ) := by
      rw [patternVec, he.inner_sum, Fin.sum_univ_three, hζn, hζn, hζn]
      fin_cases r <;> simp at hpr hqr ⊢ <;> norm_num
    have hval : inner ℂ a (patternVec e ζ) = μ / 2 * (β p + β q) := by
      simp only [patternVec, inner_sum, inner_smul_right]
      rw [Fin.sum_univ_three]
      change ζ 0 * β 0 + ζ 1 * β 1 + ζ 2 * β 2 = _
      simp only [ζ]
      fin_cases p <;> fin_cases q <;> fin_cases r <;> simp at hpq hpr hqr hr ⊢ <;>
        simp [hr] <;> ring
    rcases bad_root hbad hww hmem with h | h <;> rw [hval] at h
    · rcases mul_eq_zero.mp h with h | h
      · exact hL.ne_zero (by simpa using h)
      · rw [h] at h1; simp at h1
    · rw [norm_mul, mul_pow, h1, norm_div, div_pow, hμn] at h; norm_num at h
  rw [Fin.sum_univ_three] at hsum
  have hz : ∀ i, ‖β i‖ ^ 2 = 0 → β i = 0 := fun i h => by simpa using h
  rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2 <;>
    (try linarith)
  · exact hpat 1 2 0 (by decide) (by decide) (by decide) (hz 0 h0) h1 h2
  · exact hpat 0 2 1 (by decide) (by decide) (by decide) (hz 1 h1) h0 h2
  · exact hpat 0 1 2 (by decide) (by decide) (by decide) (hz 2 h2) h0 h1

/-- **`W(J₃^{(4)})` is primitive.** -/
theorem isPrimitive_j3 :
    IsPrimitive (linMaps (lineReflectionGroup (latticeLines (j3Lattice μ e)) :
      Set (V ≃ₗᵢ[ℂ] V))) := fun himp => by
  have h3 := finrank_eq_three hL he hspan
  have hΛ := isIntegralLattice_j3Lattice hL he
  obtain ⟨b, m, hm1, hD, hL'⟩ := dLines_subset_of_imprimitive (finite_j3 hL he)
    isLineSystem_latticeLines (isStarClosed_latticeLines hΛ) (not_isDecomposable_j3 hL he)
    (sSup_j3 hL he hspan) (by omega) himp
  have hm4 := le_four_of_dLines_subset (isKSystem_j3Lines hL he) b.orthonormal
    (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (by omega) hD
  have hm2 : m = 2 := by
    by_contra hne
    exact not_dLines_subset_of_lamRing hΛ b.orthonormal (i₀ := ⟨0, by omega⟩)
      (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by omega) hD
  subst hm2
  have hb := ncard_bLines b.orthonormal two_pos (by omega)
  have he' := ncard_bLines he two_pos (by norm_num)
  have hlt : (bLines e 2).ncard < (latticeLines (j3Lattice μ e)).ncard :=
    Set.ncard_lt_ncard ⟨bLines_subset_j3 hL he, fun h => j3_glue_not_mem_bLines hL he
      (h (j3_glue_mem hL he))⟩ (finite_j3 hL he)
  have hle : (latticeLines (j3Lattice μ e)).ncard ≤ (bLines b 2).ncard :=
    Set.ncard_le_ncard hL' (Set.finite_of_ncard_ne_zero (by rw [hb]; positivity))
  rw [hb, h3] at hle
  rw [he'] at hlt
  norm_num [Nat.choose] at hle hlt
  omega

/-- **The root lines of `W(J₃^{(4)})`.** -/
theorem rootLines_j3 :
    rootLines (lineReflectionGroup (latticeLines (j3Lattice μ e))) =
      latticeLines (j3Lattice μ e) :=
  rootLines_eq_of_no_bad (finite_j3 hL he) isLineSystem_latticeLines
    (isStarClosed_latticeLines (isIntegralLattice_j3Lattice hL he)) (not_isDecomposable_j3 hL he)
    (sSup_j3 hL he hspan) (by rw [finrank_eq_three hL he hspan]) (isPrimitive_j3 hL he hspan)
    (no_bad_j3 hL he hspan)

end J3

section FrameModel

variable {n k : ℕ} {O : Subring ℂ} {Λ : Set V} {f : Fin n → V} {w : V} {α : ℂ}

/-- The vector `∑ α f i + w`. -/
noncomputable def frameVec (f : Fin n → V) (w : V) (α : ℂ) : V := ∑ i, α • f i + w

/-- A lattice whose roots contain `D_n^{(k)}` for an orthonormal family `f` and the root
`h = ∑ α f i + w`, `w ⊥ f`, together with a frame lemma for `D_n^{(k)}`. The models of `E₆, E₇,
E₈` (`k = 2`, `α = 1/2`) and `K₅, K₆` (`k = 3`, `α = θ⁻¹`) are of this form. -/
structure IsFrameModel (O : Subring ℂ) (Λ : Set V) (f : Fin n → V) (w : V) (k : ℕ) (α : ℂ) :
    Prop where
  orthonormal : Orthonormal ℂ f
  orth : ∀ i, inner ℂ (f i) w = 0
  span : Submodule.span ℂ (Set.range f ∪ {w}) = ⊤
  integral : IsIntegralLattice O Λ
  no_two : ∀ z ∈ O, ‖z‖ ^ 2 ≠ 2
  finite : (latticeLines Λ).Finite
  seeds : dLines f k ∪ {ℂ ∙ frameVec f w α} ⊆ latticeLines Λ
  inner_h : inner ℂ (frameVec f w α) (frameVec f w α) = (2 : ℂ)
  k_pos : 0 < k
  three_le : 3 ≤ n
  alpha_ne : α ≠ 0
  alpha_lt : ‖α‖ ^ 2 < 1
  norm_w : ‖w‖ ^ 2 < 1
  root : ∃ ζ : ℂ, ζ ^ k = 1 ∧ ζ ≠ 1
  frame : ∀ a : V, ‖a‖ = 1 → (∀ i j, i ≠ j → ∀ ζ : ℂ, ζ ^ k = 1 →
      ‖inner ℂ a (f i - ζ • f j)‖ ^ 2 = 0 ∨ ‖inner ℂ a (f i - ζ • f j)‖ ^ 2 = 1) →
    (∀ i, inner ℂ a (f i) = 0) ∨ ∃ i, ‖inner ℂ a (f i)‖ = 1 ∧ ∀ j, j ≠ i → inner ℂ a (f j) = 0

namespace IsFrameModel

variable (hM : IsFrameModel O Λ f w k α)
include hM

theorem inner_f_h (i : Fin n) : inner ℂ (f i) (frameVec f w α) = α := by
  rw [frameVec, inner_add_right, inner_sum, hM.orth i, add_zero]
  simp only [inner_smul_right, orthonormal_iff_ite.mp hM.orthonormal]
  simp

theorem two_le_card : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; linarith [hM.three_le]

theorem inner_root (i j : Fin n) (hij : i ≠ j) {ζ : ℂ} (hζ : ζ ^ k = 1) :
    inner ℂ (f i - ζ • f j) (f i - ζ • f j) = (2 : ℂ) :=
  inner_self_sub_smul_eq_two hM.orthonormal hij (norm_eq_one_of_pow hM.k_pos hζ)

theorem sSup_eq_top : sSup (latticeLines Λ) = ⊤ := by
  rw [eq_top_iff, ← hM.span, Submodule.span_le]
  have hf : ∀ i, f i ∈ sSup (latticeLines Λ) := fun i => by
    obtain ⟨ζ, hζ, hζ1⟩ := hM.root
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card
        (by linarith [hM.two_le_card] : 1 < Fintype.card (Fin n))
      by_cases ha : a = i
      · exact ⟨b, fun h => hab (ha.trans h.symm)⟩
      · exact ⟨a, ha⟩
    have h1 : f i - (1 : ℂ) • f j ∈ sSup (latticeLines Λ) := Submodule.mem_sSup_of_mem
      (hM.seeds (Or.inl ⟨i, j, hj.symm, 1, one_pow k, rfl⟩)) (mem_span_singleton_self _)
    have h2 : f i - ζ • f j ∈ sSup (latticeLines Λ) := Submodule.mem_sSup_of_mem
      (hM.seeds (Or.inl ⟨i, j, hj.symm, ζ, hζ, rfl⟩)) (mem_span_singleton_self _)
    have hfj : (1 - ζ) • f j ∈ sSup (latticeLines Λ) := by
      have := Submodule.sub_mem _ h2 h1
      convert this using 1; rw [sub_smul, one_smul]; abel
    have hfj' : f j ∈ sSup (latticeLines Λ) := by
      have := Submodule.smul_mem _ (1 - ζ)⁻¹ hfj
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hζ1)), one_smul] at this
    have := Submodule.add_mem _ h1 (Submodule.smul_mem _ (1 : ℂ) hfj')
    rwa [sub_add_cancel] at this
  rintro x (⟨i, rfl⟩ | hx)
  · exact hf i
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    have hh : frameVec f x α ∈ sSup (latticeLines Λ) :=
      Submodule.mem_sSup_of_mem (hM.seeds (Or.inr rfl)) (Submodule.mem_span_singleton_self _)
    have hs : ∑ i, α • f i ∈ sSup (latticeLines Λ) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
    have := Submodule.sub_mem _ hh hs
    rwa [frameVec, add_sub_cancel_left] at this

theorem eq_zero_of_inner {r : V} (hf : ∀ i, inner ℂ r (f i) = 0) (hv : inner ℂ r w = 0) :
    r = 0 := by
  have : r ∈ (Submodule.span ℂ (Set.range f ∪ {w}))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction (p := fun u _ => inner ℂ r u = 0) ?_ ?_ ?_ ?_ hu
    · rintro y (⟨i, rfl⟩ | hy)
      · exact hf i
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact hv
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
  rw [hM.span, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at this
  exact this

theorem not_isDecomposable : ¬ IsDecomposable (latticeLines Λ) := by
  obtain ⟨ζ, hζ, hζ1⟩ := hM.root
  have hcard : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hM.three_le
  refine not_isDecomposable_of_frame hM.orthonormal hM.k_pos hcard
    (fun ℓ hℓ => hM.seeds (Or.inl hℓ)) fun ℓ hℓ => ?_
  obtain ⟨r, ⟨hr, hrr⟩, rfl⟩ := hℓ
  have hr0 : r ≠ 0 := by rintro rfl; simp at hrr
  by_cases hc : ∃ i, inner ℂ (f i) r ≠ 0
  · obtain ⟨i, hi⟩ := hc
    exact Or.inl (exists_not_isOrtho_dLines hM.orthonormal hM.two_le_card (one_pow k) hζ
      (Ne.symm hζ1) hi)
  push Not at hc
  right
  have h01 : (⟨0, by linarith [hM.three_le]⟩ : Fin n) ≠ ⟨1, by linarith [hM.three_le]⟩ := by
    simp [Fin.ext_iff]
  refine ⟨ℂ ∙ frameVec f w α, hM.seeds (Or.inr rfl), ?_, _, ⟨_, _, h01, ζ, hζ, rfl⟩,
    not_isOrtho_span_of_inner_ne ?_⟩
  · apply not_isOrtho_span_of_inner_ne
    intro h0
    apply hr0
    have hc' : ∀ i, inner ℂ r (f i) = 0 := fun i => by rw [← inner_conj_symm, hc i, map_zero]
    rw [frameVec, inner_add_right, inner_sum] at h0
    simp only [inner_smul_right, hc', mul_zero, Finset.sum_const_zero, zero_add] at h0
    exact hM.eq_zero_of_inner hc' h0
  · rw [inner_sub_right, inner_smul_right, ← inner_conj_symm _ (f _), ← inner_conj_symm _ (f _),
      hM.inner_f_h, hM.inner_f_h]
    intro h
    have : starRingEnd ℂ α * (1 - ζ) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact hM.alpha_ne (by simpa using h)
    · exact hζ1 (by linear_combination -h)

theorem card_le_finrank : n ≤ finrank ℂ V := by
  simpa using hM.orthonormal.linearIndependent.fintype_card_le_finrank

theorem bad_coords {a : V}
    (hbad : ∀ ℓ ∈ latticeLines Λ, ∀ x : V, ‖x‖ = 1 → ℓ = ℂ ∙ x →
      inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2) :
    ∀ i j, i ≠ j → ∀ ζ : ℂ, ζ ^ k = 1 →
      ‖inner ℂ a (f i - ζ • f j)‖ ^ 2 = 0 ∨ ‖inner ℂ a (f i - ζ • f j)‖ ^ 2 = 1 := by
  intro i j hij ζ hζ
  rcases bad_root hbad (hM.inner_root i j hij hζ) (hM.seeds (Or.inl ⟨i, j, hij, ζ, hζ, rfl⟩))
    with h | h
  · left; rw [h]; simp
  · exact Or.inr h

/-- No unit vector is orthogonal or at `45°` to every line of the model. -/
theorem no_bad (a : V) (ha : ‖a‖ = 1) : ¬ ∀ ℓ ∈ latticeLines Λ, ∀ x : V,
    ‖x‖ = 1 → ℓ = ℂ ∙ x → inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2 := by
  intro hbad
  have hh := bad_root hbad hM.inner_h (hM.seeds (Or.inr rfl))
  rcases hM.frame a ha (hM.bad_coords hbad) with h0 | ⟨i, hi, -⟩
  · -- `a` is orthogonal to all `f i`, hence `(a, h) = (a, w)` is small.
    have hav : inner ℂ a (frameVec f w α) = inner ℂ a w := by
      rw [frameVec, inner_add_right, inner_sum]
      simp [inner_smul_right, h0]
    have hsmall : ‖inner ℂ a w‖ ^ 2 < 1 := by
      have hcs : ‖inner ℂ a w‖ ≤ ‖w‖ := by
        simpa [ha] using norm_inner_le_norm (𝕜 := ℂ) a w
      nlinarith [norm_nonneg (inner ℂ a w), norm_nonneg w, hM.norm_w]
    rw [hav] at hh
    rcases hh with hh | hh
    · rw [hM.eq_zero_of_inner h0 hh, norm_zero] at ha
      exact zero_ne_one ha
    · linarith
  · -- `a` is a multiple of `f i`, and `|(a, h)|² = |α|²`.
    have hi' : ‖inner ℂ (f i) a‖ = 1 := by rw [norm_inner_symm]; exact hi
    have hfa := eq_smul_of_norm_inner_eq_one ha (hM.orthonormal.1 i) hi'
    have hah : inner ℂ a (frameVec f w α) = starRingEnd ℂ (inner ℂ (f i) a) * α := by
      conv_lhs => rw [hfa]
      rw [inner_smul_left, hM.inner_f_h]
    rcases hh with hh | hh
    · rw [hah, mul_eq_zero, map_eq_zero] at hh
      rcases hh with hh | hh
      · rw [hh, norm_zero] at hi'; exact zero_ne_one hi'
      · exact hM.alpha_ne hh
    · rw [hah, norm_mul, Complex.norm_conj, hi', one_mul] at hh
      linarith [hM.alpha_lt]

/-- The model does not lie in the lines `D_N^{(m)}` of an orthonormal family. -/
theorem not_subset_dLines {ι : Type*} {g : ι → V} (hg : Orthonormal ℂ g) {m : ℕ} (hm : 0 < m) :
    ¬ latticeLines Λ ⊆ dLines g m := by
  classical
  intro hsub
  -- Each `g j` has a nonzero coordinate at most at one `f i`.
  have hP : ∀ j, ∃ i₀, ∀ i, i ≠ i₀ → inner ℂ (g j) (f i) = 0 := by
    intro j
    rcases hM.frame (g j) (hg.1 j) fun i i' hii ζ hζ =>
        normSq_inner_of_mem_dLines hg hm (hM.inner_root i i' hii hζ)
          (hsub (hM.seeds (Or.inl ⟨i, i', hii, ζ, hζ, rfl⟩))) j with h0 | ⟨i₀, -, h⟩
    · exact ⟨⟨0, by linarith [hM.three_le]⟩, fun i _ => h0 i⟩
    · exact ⟨i₀, h⟩
  -- The line of `h` is spanned by `c (g p - θ g q)`.
  obtain ⟨p, q, -, θ, -, heq⟩ := hsub (hM.seeds (Or.inr rfl))
  obtain ⟨c, hc⟩ := mem_span_singleton.mp
    (heq ▸ mem_span_singleton_self (frameVec f w α) : frameVec f w α ∈ ℂ ∙ _)
  obtain ⟨ip, hip⟩ := hP p
  obtain ⟨iq, hiq⟩ := hP q
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {ip, iq}) (t := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_le_two).trans_lt (by linarith [hM.three_le]))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  have h1 := hM.inner_f_h i
  rw [← hc, inner_smul_right, inner_sub_right, inner_smul_right, ← inner_conj_symm (f i) (g p),
    hip i hi.1, ← inner_conj_symm (f i) (g q), hiq i hi.2] at h1
  exact hM.alpha_ne (by simpa using h1.symm)

theorem isPrimitive :
    IsPrimitive (linMaps (lineReflectionGroup (latticeLines Λ) : Set (V ≃ₗᵢ[ℂ] V))) :=
  fun himp => by
    obtain ⟨b, m, hm, hb⟩ := subset_dLines_of_imprimitive hM.finite isLineSystem_latticeLines
      (isStarClosed_latticeLines hM.integral) hM.not_isDecomposable hM.sSup_eq_top
      (by linarith [hM.card_le_finrank, hM.three_le])
      (fun _ h _ h' _ _ hx hy => normSq_inner_ne_half hM.integral hM.no_two h h' hx hy) himp
    exact hM.not_subset_dLines b.orthonormal hm hb

/-- **The root lines of `W(L)`** for the lines `L` of the model. -/
theorem rootLines_eq : rootLines (lineReflectionGroup (latticeLines Λ)) = latticeLines Λ :=
  rootLines_eq_of_no_bad hM.finite isLineSystem_latticeLines (isStarClosed_latticeLines hM.integral)
    hM.not_isDecomposable hM.sSup_eq_top (by linarith [hM.card_le_finrank, hM.three_le])
    hM.isPrimitive hM.no_bad

end IsFrameModel

end FrameModel

section Models

/-- **`E₆, E₇, E₈`.** The lattice `D_n + ℤ (½ ∑ f i + v)`, `n = 5, 6, 8`, with
`(v, v) = (8 - n)/4`, is a frame model. -/
theorem isFrameModel_dPlusLattice {n : ℕ} {f : Fin n → V} {v : V} (hf : Orthonormal ℂ f)
    (hfv : ∀ i, inner ℂ (f i) v = 0) (hv : inner ℂ v v = ((8 - n : ℝ) / 4 : ℝ)) (h5 : 5 ≤ n)
    (h8 : n ≤ 8) (hspan : Submodule.span ℂ (Set.range f ∪ {v}) = ⊤) :
    IsFrameModel ⊥ (dPlusLattice f v) f v 2 (1 / 2) := by
  have hh : inner ℂ (dPlusVector f v) (dPlusVector f v) = (2 : ℂ) := by
    rw [inner_dPlusVector_self hf hfv, hv, Fintype.card_fin]; push_cast; ring
  have hΛ := isIntegralLattice_dPlusLattice hf hfv hh
  have hn : (5 : ℝ) ≤ n := by exact_mod_cast h5
  refine ⟨hf, hfv, hspan, hΛ, normSq_ne_two_of_mem_bot,
    (finite_latticeRoots hΛ one_le_of_mem_bot).image _,
    seeds_subset_latticeLines_dPlusLattice hf hfv (by rw [Fintype.card_fin]; exact hv), hh,
    two_pos, by omega, by norm_num, by norm_num, ?_, ⟨-1, by norm_num, by norm_num⟩, ?_⟩
  · have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [hv] at h1
    have : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((8 - n : ℝ) / 4 : ℝ) := by push_cast at h1 ⊢; exact h1.symm
    rw [Complex.ofReal_injective this]; linarith
  · intro a ha hbad
    refine frame_two hf ha (by rw [Fintype.card_fin]; exact h5) fun i j hij => ⟨?_, ?_⟩
    · simpa using hbad i j hij 1 (one_pow 2)
    · simpa using hbad i j hij (-1) (by norm_num)

/-- **`K₅, K₆`.** The lattice `D_n^{(3)} + ℤ[ω] (θ⁻¹ ∑ f i + w)`, `n = 4, 6`, with
`(w, w) = (6 - n)/3`, is a frame model. -/
theorem isFrameModel_dOmegaLattice {n : ℕ} {f : Fin n → V} {w : V} (hf : Orthonormal ℂ f)
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hw : inner ℂ w w = ((6 - n : ℝ) / 3 : ℝ)) (h4 : 4 ≤ n)
    (h6 : n ≤ 6) (hspan : Submodule.span ℂ (Set.range f ∪ {w}) = ⊤) :
    IsFrameModel eisenstein (dOmegaLattice f w) f w 3 theta⁻¹ := by
  have hw' : inner ℂ w w = ((6 - Fintype.card (Fin n) : ℝ) / 3 : ℝ) := by
    rw [Fintype.card_fin]; exact hw
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw hw'
  have hvec : frameVec f w theta⁻¹ = dOmegaCoset f w (fun _ => 1) := by
    simp [frameVec, dOmegaCoset]
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast h4
  have hθ : ‖theta⁻¹‖ ^ 2 = 1 / 3 := by
    have := theta_inv_mul_conj
    rw [Complex.conj_mul'] at this
    have h' : ((‖theta⁻¹‖ ^ 2 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; exact this
    exact Complex.ofReal_injective h'
  have hω3 : omega ^ 3 = 1 := omega_cube
  refine ⟨hf, hfw, hspan, hΛ, normSq_ne_two_of_mem_eisenstein,
    (finite_latticeRoots hΛ one_le_of_mem_eisenstein).image _, hvec ▸ ?_, ?_, by norm_num,
    by omega, inv_ne_zero theta_ne_zero, by rw [hθ]; norm_num, ?_, ⟨omega, hω3, ?_⟩, ?_⟩
  · exact seeds_subset_latticeLines_dOmegaLattice hf hfw hw'
  · rw [hvec, inner_dOmegaCoset_dOmegaCoset hf hfw, hw]
    simp only [map_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  · have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
    rw [hw] at h1
    have : ((‖w‖ ^ 2 : ℝ) : ℂ) = ((6 - n : ℝ) / 3 : ℝ) := by push_cast at h1 ⊢; exact h1.symm
    rw [Complex.ofReal_injective this]; linarith
  · intro h; rw [h] at hω3; simp [omega, Complex.ext_iff] at h
  · intro a ha hbad
    exact frame_three hf ha (by rw [Fintype.card_fin]; exact h4) hbad

end Models

end ComplexReflectionGroup
