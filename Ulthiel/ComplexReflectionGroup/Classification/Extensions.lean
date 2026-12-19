/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Lattice
public import Ulthiel.ComplexReflectionGroup.Classification.LowDimension

/-!
# Extensions of line systems

This file contains the tools for the classification of the indecomposable `k`-systems by
simple extensions [LT, §7.8–7.12]: the possible angles between the lines of a `k`-system with
`k ≤ 5`, the coordinates of a root with respect to an orthonormal family, and the first steps of
the extensions of `D_n^{(k)}` [LT, Lemma 7.20, Theorems 7.21, 7.22]. They are used in the
classifications of the `3`-, `4`- and `5`-systems (`ThreeSystems`, `RealThreeSystems`,
`FourSystems`, `FiveSystems`).

Roots are normalized to `(a, a) = 2`, as in [LT]. In [LT] the form is linear in the first
argument; in Lean it is linear in the second, so `(u, v)` of [LT] is `inner ℂ v u`.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Angles

/-- [LT, Lemma 7.7] In an `m`-system with `m ≤ 5`, two roots `u`, `v` of norm `√2` spanning
distinct lines have `|(u, v)|² = 0`, or `1` with `3 ≤ m`, or `2` with `4 ≤ m`, or `(3 ± √5)/2`
with `m = 5`. -/
theorem norm_inner_sq_of_isKSystem {L : Set (Submodule ℂ V)} {m : ℕ} (hm : m ≤ 5)
    (hL : IsKSystem m L) {u v : V} (hu : inner ℂ u u = (2 : ℂ)) (hv : inner ℂ v v = (2 : ℂ))
    (huL : ℂ ∙ u ∈ L) (hvL : ℂ ∙ v ∈ L) (hne : (ℂ ∙ u) ≠ ℂ ∙ v) :
    ‖inner ℂ u v‖ ^ 2 = 0 ∨ (‖inner ℂ u v‖ ^ 2 = 1 ∧ 3 ≤ m) ∨
      (‖inner ℂ u v‖ ^ 2 = 2 ∧ 4 ≤ m) ∨
      ((‖inner ℂ u v‖ ^ 2 = (3 + √5) / 2 ∨ ‖inner ℂ u v‖ ^ 2 = (3 - √5) / 2) ∧ 5 ≤ m) := by
  obtain ⟨hnorm, hspan, hinner⟩ := scale_inv_sqrt_two (V := V)
  set c : ℂ := ((√2 : ℝ) : ℂ)⁻¹
  obtain ⟨hfin, hle⟩ := hL.2.2.1 _ huL _ hvL
  rw [← hspan u, ← hspan v] at hfin hle
  have h77 := orderOf_lineReflection_mul (hnorm u hu) (hnorm v hv) hfin
  rw [hinner] at h77
  have hpos := hfin.orderOf_pos
  set o := orderOf (lineReflection (ℂ ∙ c • u) * lineReflection (ℂ ∙ c • v))
  have hu0 : c • u ≠ 0 := fun h => by
    have := hnorm u hu; rw [h, norm_zero] at this; exact zero_ne_one this
  have hv0 : c • v ≠ 0 := fun h => by
    have := hnorm v hv; rw [h, norm_zero] at this; exact zero_ne_one this
  have ho5 : o ≤ 5 := hle.trans hm
  interval_cases h : o
  · -- `r_u r_v = 1` forces `ℓ = ℓ'`.
    exfalso
    apply hne
    rw [← hspan u, ← hspan v]
    refine eq_of_lineReflection_eq (finrank_span_singleton hu0) (finrank_span_singleton hv0) ?_
    have h1 := orderOf_eq_one_iff.mp h
    have := eq_inv_of_mul_eq_one_left h1
    rwa [lineReflection_inv] at this
  · left
    have h0 := h77.1.mp rfl
    have := hinner u v
    rw [h0, norm_zero] at this
    linarith [sq_nonneg (0 : ℝ)]
  · right; left; exact ⟨by have := h77.2.1.mp rfl; linarith, hle⟩
  · right; right; left; exact ⟨by have := h77.2.2.1.mp rfl; linarith, hle⟩
  · right; right; right
    refine ⟨?_, hle⟩
    rcases h77.2.2.2.mp rfl with h' | h'
    · left; linarith
    · right; linarith

end Angles

section Orthogonal

/-- Adjoining a line orthogonal to all lines of a star-closed line system gives a star-closed
line system. -/
theorem isStarClosed_insert_of_isOrtho {A : Set (Submodule ℂ V)} (hA : IsStarClosed A)
    {ℓ : Submodule ℂ V} (hℓ : ∀ a ∈ A, a ⟂ ℓ) : IsStarClosed (insert ℓ A) := by
  have hself : ℓ.map (linMap (lineReflection ℓ)) = ℓ := by
    refine le_antisymm ?_ fun x hx => ⟨-x, ℓ.neg_mem hx, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [linMap_apply, lineReflection_apply_of_mem hx]; exact ℓ.neg_mem hx
    · rw [linMap_apply, lineReflection_apply_of_mem (ℓ.neg_mem hx), neg_neg]
  rintro p (rfl | hp) q (rfl | hq)
  · exact Or.inl hself
  · exact Or.inr (by rw [map_lineReflection_of_isOrtho (hℓ q hq).symm]; exact hq)
  · exact Or.inl (by rw [map_lineReflection_of_isOrtho (hℓ p hp)])
  · exact Or.inr (hA p hp q hq)

/-- If a line `ℓ` is orthogonal to all lines of a nonempty star-closed system `A ∌ ℓ`, then the
star-closure of `A` and `ℓ` inside any star-closed `M` containing them is decomposable. -/
theorem isDecomposable_starClosure_of_isOrtho {A M : Set (Submodule ℂ V)} (hA : IsStarClosed A)
    (hAne : A.Nonempty) {ℓ : Submodule ℂ V} (hℓA : ℓ ∉ A) (hℓ : ∀ a ∈ A, a ⟂ ℓ)
    (hAM : A ⊆ M) (hℓM : ℓ ∈ M) : IsDecomposable (starClosure M (A ∪ {ℓ})) := by
  have heq : starClosure M (A ∪ {ℓ}) = insert ℓ A := by
    refine le_antisymm (starClosure_subset_of ?_ ?_ ?_) ?_
    · rintro _ (rfl | h); exacts [hℓM, hAM h]
    · exact isStarClosed_insert_of_isOrtho hA hℓ
    · rintro _ (h | rfl); exacts [Or.inr h, Or.inl rfl]
    · rintro _ (rfl | h)
      · exact subset_starClosure (Or.inr rfl)
      · exact subset_starClosure (Or.inl h)
  rw [heq]
  refine ⟨A, {ℓ}, by rw [Set.union_singleton], ?_, hAne, Set.singleton_nonempty ℓ, ?_⟩
  · exact Set.disjoint_singleton_right.mpr hℓA
  · rintro a ha _ rfl; exact hℓ a ha

end Orthogonal

section RootSums

/-- The possible values of `|(u, v)|²` for roots `u`, `v` of norm `√2` of a `k`-system with
`k ≤ 5`: `0`, `1`, `2`, `(3 ± √5)/2` for distinct lines and `4` for equal lines. -/
def IsAngleValue (t : ℝ) : Prop :=
  t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 ∨ t = (3 + √5) / 2 ∨ t = (3 - √5) / 2

omit [FiniteDimensional ℂ V] in
/-- If `v` spans the same line as `u` and both have norm `√2`, then `|(u, v)|² = 4`. -/
theorem norm_inner_sq_eq_four_of_span_eq {u v : V} (hu : inner ℂ u u = (2 : ℂ))
    (hv : inner ℂ v v = (2 : ℂ)) (h : (ℂ ∙ u) = ℂ ∙ v) : ‖inner ℂ u v‖ ^ 2 = 4 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self v)
  rw [inner_smul_left, inner_smul_right, hu] at hv
  rw [inner_smul_right, hu, norm_mul, mul_pow]
  have hr : ‖r‖ ^ 2 = 1 := by
    have : ((‖r‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast; rw [← Complex.conj_mul']; linear_combination hv / 2
    exact_mod_cast this
  rw [hr]; norm_num

theorem isAngleValue_of_isKSystem {L : Set (Submodule ℂ V)} {m : ℕ} (hm : m ≤ 5)
    (hL : IsKSystem m L) {u v : V} (hu : inner ℂ u u = (2 : ℂ)) (hv : inner ℂ v v = (2 : ℂ))
    (huL : ℂ ∙ u ∈ L) (hvL : ℂ ∙ v ∈ L) : IsAngleValue (‖inner ℂ u v‖ ^ 2) := by
  by_cases hne : (ℂ ∙ u) = ℂ ∙ v
  · exact Or.inr (Or.inr (Or.inr (Or.inl (norm_inner_sq_eq_four_of_span_eq hu hv hne))))
  rcases norm_inner_sq_of_isKSystem hm hL hu hv huL hvL hne with h | ⟨h, -⟩ | ⟨h, -⟩ |
    ⟨h | h, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Every angle value is `(p + q √5)/2` with `q = 0`, `p ∈ {0, 2, 4, 8}`, or `p = 3`,
`q = ±1`. -/
theorem IsAngleValue.exists_int {t : ℝ} (ht : IsAngleValue t) :
    ∃ p q : ℤ, t = (p + q * √5) / 2 ∧
      ((q = 0 ∧ (p = 0 ∨ p = 2 ∨ p = 4 ∨ p = 8)) ∨ (p = 3 ∧ (q = 1 ∨ q = -1))) := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, by simp, by omega⟩
  · exact ⟨2, 0, by simp, by omega⟩
  · exact ⟨4, 0, by norm_num, by omega⟩
  · exact ⟨8, 0, by norm_num, by omega⟩
  · exact ⟨3, 1, by norm_num, by omega⟩
  · exact ⟨3, -1, by push_cast; ring, by omega⟩

/-- Comparing coefficients of `1` and `√5`. -/
theorem eq_of_add_mul_sqrt_five {p q P Q : ℤ} (h : (p : ℝ) + q * √5 = P + Q * √5) :
    p = P ∧ q = Q := by
  have h5 : Irrational √5 := by simpa using Nat.prime_five.irrational_sqrt
  have hq : q = Q := by
    by_contra hne
    have hne' : ((q - Q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    apply h5
    refine ⟨(P - p) / (q - Q), ?_⟩
    push_cast at hne' ⊢
    field_simp
    linear_combination -h
  subst hq
  refine ⟨?_, rfl⟩
  have : (p : ℝ) = P := by linarith
  exact_mod_cast this

/-- For a primitive `k`-th root of unity `ζ`, `∑_{i < k} |1 + ζ̄^i c|² = k (1 + |c|²)`. -/
theorem sum_norm_one_add_conj_pow_mul_sq {ζ : ℂ} {k : ℕ} (hζ : IsPrimitiveRoot ζ k) (hk : 1 < k)
    (c : ℂ) :
    ∑ i ∈ Finset.range k, ‖1 + starRingEnd ℂ (ζ ^ i) * c‖ ^ 2 = k * (1 + ‖c‖ ^ 2) := by
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow (by omega : 0 < k) hζ.pow_eq_one
  have hw : ∀ i, starRingEnd ℂ (ζ ^ i) * ζ ^ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_pow, hζ1]; simp
  have hsum : ∑ i ∈ Finset.range k, ζ ^ i = 0 := hζ.geom_sum_eq_zero hk
  have hsum' : ∑ i ∈ Finset.range k, starRingEnd ℂ (ζ ^ i) = 0 := by
    rw [← map_sum, hsum, map_zero]
  have key : ∀ i, ((‖1 + starRingEnd ℂ (ζ ^ i) * c‖ : ℂ)) ^ 2 =
      1 + starRingEnd ℂ (ζ ^ i) * c + ζ ^ i * starRingEnd ℂ c + starRingEnd ℂ c * c := by
    intro i
    rw [← Complex.conj_mul']
    simp only [map_add, map_one, map_mul, Complex.conj_conj]
    linear_combination (starRingEnd ℂ c * c) * hw i
  have : ((∑ i ∈ Finset.range k, ‖1 + starRingEnd ℂ (ζ ^ i) * c‖ ^ 2 : ℝ) : ℂ) =
      ((k * (1 + ‖c‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_congr rfl fun i _ => key i]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum, hsum', nsmul_eq_mul]
    rw [← Complex.conj_mul']
    ring
  exact_mod_cast this

/-- Angle values summed over `i < k`, with total `(P + Q √5)/2`, have integral coefficients
`p i`, `q i` of `1` and `√5` (up to the factor `1/2`) adding up to `P` and `Q`. -/
theorem exists_coeffs_of_sum {k : ℕ} {t : ℕ → ℝ} (ht : ∀ i < k, IsAngleValue (t i)) {P Q : ℤ}
    (hsum : ∑ i ∈ Finset.range k, t i = (P + Q * √5) / 2) :
    ∃ p q : ℕ → ℤ, (∀ i < k, t i = (p i + q i * √5) / 2 ∧
      ((q i = 0 ∧ (p i = 0 ∨ p i = 2 ∨ p i = 4 ∨ p i = 8)) ∨ (p i = 3 ∧ (q i = 1 ∨ q i = -1)))) ∧
      ∑ i ∈ Finset.range k, p i = P ∧ ∑ i ∈ Finset.range k, q i = Q := by
  have : ∀ i, ∃ p q : ℤ, i < k → (t i = (p + q * √5) / 2 ∧
      ((q = 0 ∧ (p = 0 ∨ p = 2 ∨ p = 4 ∨ p = 8)) ∨ (p = 3 ∧ (q = 1 ∨ q = -1)))) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨p, q, h⟩ := (ht i hi).exists_int
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose p q hpq using this
  refine ⟨p, q, fun i hi => hpq i hi, ?_⟩
  have h : ((∑ i ∈ Finset.range k, p i : ℤ) : ℝ) + ((∑ i ∈ Finset.range k, q i : ℤ) : ℝ) * √5 =
      P + Q * √5 := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have : ∑ i ∈ Finset.range k, ((p i : ℝ) + q i * √5) = 2 * ∑ i ∈ Finset.range k, t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        rw [(hpq i (Finset.mem_range.mp hi)).1]; ring
    rw [this, hsum]; ring
  exact eq_of_add_mul_sqrt_five h

end RootSums

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

omit [FiniteDimensional ℂ V] in
/-- The coordinates `α i = (x, f i)` of `x` with respect to an orthonormal family and the
remainder `w`, orthogonal to the family, satisfy `|x|² = ∑ |α i|² + |w|²`. -/
theorem norm_sq_eq_sum_add (hf : Orthonormal ℂ f) (x : V) :
    (∀ i, inner ℂ (f i) (x - ∑ j, inner ℂ (f j) x • f j) = 0) ∧
      ‖x‖ ^ 2 = ∑ i, ‖inner ℂ (f i) x‖ ^ 2 + ‖x - ∑ j, inner ℂ (f j) x • f j‖ ^ 2 := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  set S := ∑ j, inner ℂ (f j) x • f j
  have horth : ∀ i, inner ℂ (f i) (x - S) = 0 := fun i => by
    simp only [S, inner_sub_right, inner_sum, inner_smul_right, hee, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  refine ⟨horth, ?_⟩
  have hSw : inner ℂ S (x - S) = 0 := by
    simp only [S, sum_inner, inner_smul_left, horth, mul_zero, Finset.sum_const_zero]
  have hSS : ‖S‖ ^ 2 = ∑ i, ‖inner ℂ (f i) x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) S]
    simp only [S]
    rw [hf.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    rfl
  have hx : x = S + (x - S) := by abel
  conv_lhs => rw [hx]
  rw [← hSS, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hSw]

end Coordinates

section DExtensions

/-! ### Simple extensions of `D_n^{(k)}` [LT, Lemma 7.20]

Let `f` be an orthonormal family, `L` an `m`-system with `m ≤ 5` containing `D_n^{(k)}(f)`, and
`x` a root of `L` outside `D_n^{(k)}(f)`. Write `α i = (x, f i)` for the coordinates of `x`. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

omit [FiniteDimensional ℂ V] [Fintype ι] in
theorem inner_sub_smul_left (hf : Orthonormal ℂ f) {h j : ι} (hhj : h ≠ j) (η : ℂ) (x : V) :
    inner ℂ (f h - η • f j) x = inner ℂ (f h) x - starRingEnd ℂ η * inner ℂ (f j) x := by
  rw [inner_sub_left, inner_smul_left]

omit [FiniteDimensional ℂ V] [Fintype ι] in
theorem inner_self_sub_smul (hf : Orthonormal ℂ f) {h j : ι} (hhj : h ≠ j) {η : ℂ}
    (hη : starRingEnd ℂ η * η = 1) : inner ℂ (f h - η • f j) (f h - η • f j) = (2 : ℂ) := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee, hhj,
    hhj.symm, ite_true, ite_false]
  linear_combination hη

omit [FiniteDimensional ℂ V] [Fintype ι] in
theorem mem_dLines_of_pow {h j : ι} (hhj : h ≠ j) {k : ℕ} {η : ℂ} (hη : η ^ k = 1) :
    (ℂ ∙ (f h - η • f j)) ∈ dLines f k := ⟨h, j, hhj, η, hη, rfl⟩

theorem conj_pow_mul_pow {ζ : ℂ} {k : ℕ} (hk : 0 < k) (hζ : ζ ^ k = 1) (i : ℕ) :
    starRingEnd ℂ (ζ ^ i) * ζ ^ i = 1 := by
  rw [Complex.conj_mul', norm_pow, norm_eq_one_of_pow hk hζ]; simp

/-- The lower bound `∑_{i<k} q i ≥ q 0 - (k - 1)` for `q i ≥ -1`. -/
theorem sum_range_ge_of_ge {k : ℕ} (hk : 0 < k) {q : ℕ → ℤ} (hq : ∀ i < k, -1 ≤ q i) :
    q 0 - (k - 1 : ℤ) ≤ ∑ i ∈ Finset.range k, q i := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have : ∑ i ∈ Finset.range k, (-1 : ℤ) ≤ ∑ i ∈ Finset.range k, q (i + 1) :=
    Finset.sum_le_sum fun i hi => hq (i + 1) (by simp at hi; omega)
  simp only [Finset.sum_const, Finset.card_range, smul_neg, nsmul_eq_mul, mul_one] at this
  push_cast
  linarith

/-- [LT, proof of Lemma 7.20] If `α s = 0` and `α j ≠ 0`, then `|α j|² ∈ {1, 2}`. -/
theorem norm_inner_sq_of_dLines_subset (hf : Orthonormal ℂ f) {k m : ℕ} (hk : 2 ≤ k)
    (hm : m ≤ 5) {L : Set (Submodule ℂ V)} (hL : IsKSystem m L) (hDL : dLines f k ⊆ L) {x : V}
    (hx : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) (hxD : (ℂ ∙ x) ∉ dLines f k) {s j : ι}
    (hs : inner ℂ (f s) x = 0) (hj : inner ℂ (f j) x ≠ 0) :
    ‖inner ℂ (f j) x‖ ^ 2 = 1 ∨ ‖inner ℂ (f j) x‖ ^ 2 = 2 := by
  have hsj : s ≠ j := by rintro rfl; exact hj hs
  set α := inner ℂ (f j) x with hαdef
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h51 : 1 < √5 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- `|α|² ≤ |x|² = 2`.
  have hle : ‖α‖ ^ 2 ≤ 2 := by
    have := (norm_sq_eq_sum_add hf x).2
    rw [norm_sq_of_inner_self_eq_two hx] at this
    have h1 : ‖α‖ ^ 2 ≤ ∑ i, ‖inner ℂ (f i) x‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖inner ℂ (f i) x‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
    nlinarith [sq_nonneg ‖x - ∑ j, inner ℂ (f j) x • f j‖]
  -- The root `a = f s - f j` has `(a, x) = -α`.
  set a := f s - (1 : ℂ) • f j
  have ha : inner ℂ a a = (2 : ℂ) := inner_self_sub_smul hf hsj (by simp)
  have haL : ℂ ∙ a ∈ L := hDL (mem_dLines_of_pow hsj (one_pow k))
  have hax : inner ℂ a x = -α := by
    rw [inner_sub_smul_left hf hsj, hs, ← hαdef]; simp
  have hne : (ℂ ∙ a) ≠ ℂ ∙ x := fun h => hxD (h ▸ mem_dLines_of_pow hsj (one_pow k))
  have hval := norm_inner_sq_of_isKSystem hm hL ha hx haL hxL hne
  rw [hax, norm_neg] at hval
  rcases hval with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩
  · exact absurd (by simpa using h) hj
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; rw [h] at hle; linarith
  exfalso
  -- `|α|² = (3 - √5)/2` is impossible: sum over the roots `f s - ζ^i f j`.
  have hk0 : 0 < k := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hζk : ∀ i, (ζ ^ i) ^ k = 1 := fun i => by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  -- `y = r_x a` is a root of `L`.
  set y := a - inner ℂ x a • x
  have hyL : ℂ ∙ y ∈ L := span_reflect_mem hL.2.1 hx hxL haL
  have hy : inner ℂ y y = (2 : ℂ) := by
    have : y = lineReflection (ℂ ∙ x) a := (lineReflection_apply_of_inner_self_eq_two hx a).symm
    rw [this, LinearIsometryEquiv.inner_map_map, ha]
  have hxa : inner ℂ x a = -starRingEnd ℂ α := by rw [← inner_conj_symm, hax, map_neg]
  have hxs : inner ℂ x (f s) = 0 := by rw [← inner_conj_symm, hs, map_zero]
  have hxj : inner ℂ x (f j) = starRingEnd ℂ α := by rw [← inner_conj_symm]
  have hcomp : ∀ i, inner ℂ (f s - ζ ^ i • f j) y =
      1 + starRingEnd ℂ (ζ ^ i) * ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
      orthonormal_iff_ite.mp hf i j
    simp only [y, a, inner_sub_right, inner_smul_right, inner_sub_smul_left hf hsj, hs,
      hee, hsj, hsj.symm, ite_true, ite_false, one_smul, ← hαdef, hxs, hxj]
    push_cast
    rw [← Complex.conj_mul']; ring
  have hvals : ∀ i < k, IsAngleValue (‖inner ℂ (f s - ζ ^ i • f j) y‖ ^ 2) := fun i _ =>
    isAngleValue_of_isKSystem hm hL (inner_self_sub_smul hf hsj (conj_pow_mul_pow hk0
      hζ.pow_eq_one i)) hy (hDL (mem_dLines_of_pow hsj (hζk i))) hyL
  have hsum := sum_norm_one_add_conj_pow_mul_sq hζ (by omega) ((1 - ‖α‖ ^ 2 : ℝ) : ℂ)
  simp only [← hcomp] at hsum
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, h] at hsum
  have hsum' : ∑ i ∈ Finset.range k, ‖inner ℂ (f s - ζ ^ i • f j) y‖ ^ 2 =
      ((5 * k : ℤ) + (-k : ℤ) * √5) / 2 := by
    rw [hsum]; push_cast; nlinarith
  obtain ⟨p, q, hpq, -, hQ⟩ := exists_coeffs_of_sum hvals hsum'
  -- The term `i = 0` is `(3 + √5)/2`, so `q 0 = 1`.
  have h0 : q 0 = 1 := by
    have ht := (hpq 0 hk0).1
    rw [hcomp, pow_zero, map_one, one_mul, h, show (1 : ℂ) + ((1 - (3 - √5) / 2 : ℝ) : ℂ) =
      ((1 + (1 - (3 - √5) / 2) : ℝ) : ℂ) by push_cast; ring] at ht
    have : ((3 : ℤ) : ℝ) + (1 : ℤ) * √5 = p 0 + q 0 * √5 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at ht
      push_cast
      nlinarith
    exact (eq_of_add_mul_sqrt_five this).2.symm
  have hge := sum_range_ge_of_ge hk0 (q := q) fun i hi => by
    rcases (hpq i hi).2 with ⟨hq, -⟩ | ⟨-, hq | hq⟩ <;> omega
  omega

/-- The upper bound `∑_{i<k} p i ≤ p 0 + c (k - 1)` for `p i ≤ c`. -/
theorem sum_range_le_of_le {k : ℕ} (hk : 0 < k) {p : ℕ → ℤ} {c : ℤ} (hp : ∀ i < k, p i ≤ c) :
    ∑ i ∈ Finset.range k, p i ≤ p 0 + c * (k - 1 : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have : ∑ i ∈ Finset.range k, p (i + 1) ≤ ∑ i ∈ Finset.range k, c :=
    Finset.sum_le_sum fun i hi => hp (i + 1) (by simp at hi; omega)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  push_cast
  linarith

/-- For `|w| = 1`, `|1 - w|² = 4` forces `w = -1`, and `|1 - w|² = 2` forces `Re w = 0`. -/
theorem eq_neg_one_of_norm_one_sub_sq {w : ℂ} (hw : ‖w‖ = 1) :
    (‖1 - w‖ ^ 2 = 4 → w = -1) ∧ (‖1 - w‖ ^ 2 = 2 → w.re = 0) := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    nlinarith
  have hn : ‖1 - w‖ ^ 2 = 2 - 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  refine ⟨fun h => ?_, fun h => by linarith⟩
  have hre : w.re = -1 := by linarith
  have him : w.im = 0 := by nlinarith
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-- [LT, proof of Lemma 7.20] If `α s = 0` and `|α j|² = 2`, then `x` spans the line of `f j`
and `k ∈ {2, 4}`. -/
theorem eq_span_of_norm_inner_sq_eq_two (hf : Orthonormal ℂ f) {k m : ℕ} (hk : 2 ≤ k)
    (hkm : k ≤ m) (hm : m ≤ 5) {L : Set (Submodule ℂ V)} (hL : IsKSystem m L)
    (hDL : dLines f k ⊆ L) {x : V} (hx : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) {s j : ι}
    (hs : inner ℂ (f s) x = 0) (hj : ‖inner ℂ (f j) x‖ ^ 2 = 2) :
    (ℂ ∙ x) = ℂ ∙ f j ∧ (k = 2 ∨ k = 4) := by
  have hsj : s ≠ j := by rintro rfl; rw [hs] at hj; simp at hj
  set α := inner ℂ (f j) x with hαdef
  have hα0 : α ≠ 0 := by rintro h; rw [h] at hj; simp at hj
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  -- All other coordinates and the remainder vanish, so `x = α f j`.
  obtain ⟨-, hnorm⟩ := norm_sq_eq_sum_add hf x
  rw [norm_sq_of_inner_self_eq_two hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj]
    at hnorm
  have hrest : ∑ i ∈ Finset.univ.erase j, ‖inner ℂ (f i) x‖ ^ 2 = 0 ∧
      ‖x - ∑ i, inner ℂ (f i) x • f i‖ ^ 2 = 0 := by
    have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase j, ‖inner ℂ (f i) x‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ ‖x - ∑ i, inner ℂ (f i) x • f i‖ ^ 2 := by positivity
    constructor <;> linarith
  have hzero : ∀ i, i ≠ j → inner ℂ (f i) x = 0 := fun i hi => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp hrest.1 i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    simpa using this
  have hxeq : x = α • f j := by
    have hw : x - ∑ i, inner ℂ (f i) x • f i = 0 := by
      have := hrest.2; rw [sq_eq_zero_iff, norm_eq_zero] at this; exact this
    rw [Fintype.sum_eq_single j fun i hi => by rw [hzero i hi, zero_smul]] at hw
    exact sub_eq_zero.mp hw
  refine ⟨by rw [hxeq]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hα0) _, ?_⟩
  -- `r_x (f s - f j) = f s + f j`, and the sum over the roots `f s - ζ^i f j` excludes odd `k`.
  by_contra hk24
  have hodd : ¬ 2 ∣ k := by
    rintro ⟨r, rfl⟩
    have : r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl <;> simp at hk24
  have hk0 : 0 < k := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hζk : ∀ i, (ζ ^ i) ^ k = 1 := fun i => by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hαα : starRingEnd ℂ α * α = 2 := by
    rw [Complex.conj_mul']; exact_mod_cast hj
  set u := f s + f j
  have huL : ℂ ∙ u ∈ L := by
    have := span_reflect_mem hL.2.1 hx hxL (hDL (mem_dLines_of_pow hsj (one_pow k)))
    rwa [show f s - (1 : ℂ) • f j - inner ℂ x (f s - (1 : ℂ) • f j) • x = u by
      rw [hxeq]
      simp only [u, inner_smul_left, inner_sub_right, inner_smul_right, hee, hsj, hsj.symm,
        ite_true, ite_false]
      linear_combination (norm := module) hαα • f j] at this
  have hu : inner ℂ u u = (2 : ℂ) := by
    simp only [u, inner_add_left, inner_add_right, hee, hsj, hsj.symm, ite_true, ite_false]
    norm_num
  have hcomp : ∀ i, inner ℂ (f s - ζ ^ i • f j) u = 1 + starRingEnd ℂ (ζ ^ i) * (-1) := by
    intro i
    simp only [u, inner_sub_left, inner_smul_left, inner_add_right, hee, hsj, hsj.symm,
      ite_true, ite_false]
    ring
  have hvals : ∀ i < k, IsAngleValue (‖inner ℂ (f s - ζ ^ i • f j) u‖ ^ 2) := fun i _ =>
    isAngleValue_of_isKSystem hm hL (inner_self_sub_smul hf hsj (conj_pow_mul_pow hk0
      hζ.pow_eq_one i)) hu (hDL (mem_dLines_of_pow hsj (hζk i))) huL
  have hsum := sum_norm_one_add_conj_pow_mul_sq hζ (by omega) (-1)
  simp only [← hcomp, norm_neg, norm_one] at hsum
  have hsum' : ∑ i ∈ Finset.range k, ‖inner ℂ (f s - ζ ^ i • f j) u‖ ^ 2 =
      ((4 * k : ℤ) + (0 : ℤ) * √5) / 2 := by
    rw [hsum]; push_cast; ring
  obtain ⟨p, q, hpq, hP, -⟩ := exists_coeffs_of_sum hvals hsum'
  -- No value is `4`, since `-1` is not a `k`-th root of unity.
  have hp4 : ∀ i < k, p i ≤ 4 := by
    intro i hi
    rcases (hpq i hi).2 with ⟨hq, hp | hp | hp | hp⟩ | ⟨hp, -⟩ <;> try omega
    exfalso
    have ht := (hpq i hi).1
    rw [hp, hq, hcomp] at ht
    have h4 : ‖1 - starRingEnd ℂ (ζ ^ i)‖ ^ 2 = 4 := by
      rw [show (1 : ℂ) - starRingEnd ℂ (ζ ^ i) = 1 + starRingEnd ℂ (ζ ^ i) * (-1) by ring, ht]
      norm_num
    have hw : ‖starRingEnd ℂ (ζ ^ i)‖ = 1 := by
      rw [RCLike.norm_conj, norm_pow, norm_eq_one_of_pow hk0 hζ.pow_eq_one, one_pow]
    have := (eq_neg_one_of_norm_one_sub_sq hw).1 h4
    have hzi : ζ ^ i = -1 := by
      have := congrArg (starRingEnd ℂ) this
      rwa [Complex.conj_conj, map_neg, map_one] at this
    have := hζk i
    rw [hzi, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))] at this
    norm_num at this
  have hp0 : p 0 = 0 := by
    have ht := (hpq 0 hk0).1
    rw [hcomp, pow_zero, map_one] at ht
    have : ((0 : ℤ) : ℝ) + (0 : ℤ) * √5 = p 0 + q 0 * √5 := by
      norm_num at ht; push_cast; linarith
    exact (eq_of_add_mul_sqrt_five this).1.symm
  have := sum_range_le_of_le hk0 hp4
  omega

/-- [LT, proof of Lemma 7.20] If `x = a₁ f h + a₂ f j` with `|a₁| = |a₂| = 1`, `h ≠ j`, then
`k = 2`, `4 ≤ m` and `x` spans the line of `f h - i f j` or of `f h + i f j`. The sum of
`|(f h - ζ^i f j, x)|²` over the `k`-th roots of unity forces all these values to be `2`. -/
theorem eq_span_of_two_coords (hf : Orthonormal ℂ f) {k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ 5)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem m L) (hDL : dLines f k ⊆ L) {x : V}
    (hxL : ℂ ∙ x ∈ L) (hxD : (ℂ ∙ x) ∉ dLines f k) {h j : ι} (hhj : h ≠ j) {a₁ a₂ : ℂ}
    (ha₁ : ‖a₁‖ = 1) (ha₂ : ‖a₂‖ = 1) (hxeq : x = a₁ • f h + a₂ • f j) :
    k = 2 ∧ 4 ≤ m ∧ ((ℂ ∙ x) = ℂ ∙ (f h - Complex.I • f j) ∨
      (ℂ ∙ x) = ℂ ∙ (f h + Complex.I • f j)) := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have ha₁0 : a₁ ≠ 0 := by rintro rfl; simp at ha₁
  set β := a₂ / a₁
  have hβ : ‖β‖ = 1 := by rw [norm_div, ha₁, ha₂, div_one]
  have hββ : starRingEnd ℂ β * β = 1 := by
    rw [Complex.conj_mul', hβ]; simp
  set x' := f h + β • f j
  have hxx' : (ℂ ∙ x) = ℂ ∙ x' := by
    rw [hxeq, show a₁ • f h + a₂ • f j = a₁ • x' by
      simp only [x', β, smul_add, smul_smul]; rw [mul_div_cancel₀ _ ha₁0]]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ha₁0) _
  have hx'L : ℂ ∙ x' ∈ L := hxx' ▸ hxL
  have hx' : inner ℂ x' x' = (2 : ℂ) := by
    rw [show x' = f h - (-β) • f j by simp [x']]
    exact inner_self_sub_smul hf hhj (by simpa using hββ)
  have hk0 : 0 < k := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hζk : ∀ i, (ζ ^ i) ^ k = 1 := fun i => by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hcomp : ∀ i, inner ℂ (f h - ζ ^ i • f j) x' = 1 + starRingEnd ℂ (ζ ^ i) * (-β) := by
    intro i
    simp only [x', inner_sub_left, inner_smul_left, inner_add_right, inner_smul_right, hee, hhj,
      hhj.symm, ite_true, ite_false]
    ring
  have hvals : ∀ i < k, IsAngleValue (‖inner ℂ (f h - ζ ^ i • f j) x'‖ ^ 2) := fun i _ =>
    isAngleValue_of_isKSystem hm hL (inner_self_sub_smul hf hhj (conj_pow_mul_pow hk0
      hζ.pow_eq_one i)) hx' (hDL (mem_dLines_of_pow hhj (hζk i))) hx'L
  have hsum := sum_norm_one_add_conj_pow_mul_sq hζ (by omega) (-β)
  simp only [← hcomp, norm_neg, hβ] at hsum
  have hsum' : ∑ i ∈ Finset.range k, ‖inner ℂ (f h - ζ ^ i • f j) x'‖ ^ 2 =
      ((4 * k : ℤ) + (0 : ℤ) * √5) / 2 := by
    rw [hsum]; push_cast; ring
  obtain ⟨p, q, hpq, hP, -⟩ := exists_coeffs_of_sum hvals hsum'
  have hwnorm : ∀ i, ‖starRingEnd ℂ (ζ ^ i) * β‖ = 1 := fun i => by
    rw [norm_mul, RCLike.norm_conj, norm_pow, norm_eq_one_of_pow hk0 hζ.pow_eq_one, one_pow,
      hβ, one_mul]
  -- No value is `4`: otherwise `x'` would be a root of `D_n^{(k)}`.
  have hp4 : ∀ i < k, p i ≤ 4 := by
    intro i hi
    rcases (hpq i hi).2 with ⟨hq, hp | hp | hp | hp⟩ | ⟨hp, -⟩ <;> try omega
    exfalso
    have ht := (hpq i hi).1
    rw [hp, hq, hcomp] at ht
    have h4 : ‖1 - starRingEnd ℂ (ζ ^ i) * β‖ ^ 2 = 4 := by
      rw [show (1 : ℂ) - starRingEnd ℂ (ζ ^ i) * β = 1 + starRingEnd ℂ (ζ ^ i) * (-β) by ring,
        ht]
      norm_num
    have hw := (eq_neg_one_of_norm_one_sub_sq (hwnorm i)).1 h4
    have hβeq : β = -ζ ^ i := by
      have := congrArg (fun z => ζ ^ i * z) hw
      rw [← mul_assoc, mul_comm (ζ ^ i), conj_pow_mul_pow hk0 hζ.pow_eq_one, one_mul] at this
      rw [this]; ring
    apply hxD
    rw [hxx', show x' = f h - ζ ^ i • f j by simp [x', hβeq, sub_eq_add_neg]]
    exact mem_dLines_of_pow hhj (hζk i)
  -- Hence all values are `2`.
  have hall : ∀ i < k, p i = 4 := by
    have := (Finset.sum_eq_sum_iff_of_le (s := Finset.range k) (f := p) (g := fun _ => (4 : ℤ))
      fun i hi => hp4 i (Finset.mem_range.mp hi)).mp (by simp [hP]; ring)
    exact fun i hi => this i (Finset.mem_range.mpr hi)
  have hre : ∀ i < k, (starRingEnd ℂ (ζ ^ i) * β).re = 0 := by
    intro i hi
    have hq : q i = 0 := by
      rcases (hpq i hi).2 with ⟨hq, -⟩ | ⟨hp, -⟩
      · exact hq
      · have := hall i hi; omega
    have ht := (hpq i hi).1
    rw [hall i hi, hq, hcomp] at ht
    refine (eq_neg_one_of_norm_one_sub_sq (hwnorm i)).2 ?_
    rw [show (1 : ℂ) - starRingEnd ℂ (ζ ^ i) * β = 1 + starRingEnd ℂ (ζ ^ i) * (-β) by ring, ht]
    norm_num
  -- `Re β = 0`, so `β = ± i`; and `Re (ζ̄ β) = 0` forces `ζ = -1`, so `k = 2`.
  have hβre : β.re = 0 := by simpa using hre 0 hk0
  have hβim : β.im = 1 ∨ β.im = -1 := by
    have := congrArg (· ^ 2) hβ
    simp only [Complex.sq_norm, Complex.normSq_apply, hβre, one_pow] at this
    have : (β.im - 1) * (β.im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hζim : ζ.im = 0 := by
    have := hre 1 (by omega)
    simp only [pow_one, Complex.mul_re, Complex.conj_re, Complex.conj_im, hβre] at this
    rcases hβim with h | h <;> rw [h] at this <;> linarith
  have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow hk0 hζ.pow_eq_one
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hζm1 : ζ = -1 := by
    have h2 : ζ.re ^ 2 = 1 := by
      have := congrArg (· ^ 2) hζn
      simp only [Complex.sq_norm, Complex.normSq_apply, hζim, one_pow] at this
      nlinarith
    have : ζ.re = 1 ∨ ζ.re = -1 := by
      have : (ζ.re - 1) * (ζ.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases this with h | h
    · exact absurd (Complex.ext (by simpa using h) (by simpa using hζim)) hζ1
    · exact Complex.ext (by simpa using h) (by simpa using hζim)
  have hk2 : k = 2 := by
    rw [hζ.eq_orderOf, hζm1, orderOf_neg_one, ringChar.eq ℂ 0]; decide
  refine ⟨hk2, ?_, ?_⟩
  · -- The value `2` occurs for distinct lines, so `4 ≤ m`.
    have ht := (hpq 0 hk0).1
    have hq0 : q 0 = 0 := by
      rcases (hpq 0 hk0).2 with ⟨hq, -⟩ | ⟨hp, -⟩
      · exact hq
      · have := hall 0 hk0; omega
    rw [hall 0 hk0, hq0] at ht
    norm_num at ht
    have hb0 : inner ℂ (f h - (1 : ℂ) • f j) (f h - (1 : ℂ) • f j) = (2 : ℂ) :=
      inner_self_sub_smul hf hhj (by simp)
    have hne : (ℂ ∙ (f h - (1 : ℂ) • f j)) ≠ ℂ ∙ x' := by
      intro he
      have := norm_inner_sq_eq_four_of_span_eq hb0 hx' he
      rw [one_smul, ht] at this
      norm_num at this
    have h51 : 1 < √5 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rcases norm_inner_sq_of_isKSystem hm hL hb0 hx' (hDL (mem_dLines_of_pow hhj (one_pow k)))
      hx'L hne with h' | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h' | h', -⟩
    · rw [one_smul, ht] at h'; norm_num at h'
    · rw [one_smul, ht] at h'; norm_num at h'
    · exact h'
    · rw [one_smul, ht] at h'; exfalso; linarith
    · rw [one_smul, ht] at h'; exfalso; linarith
  · rw [hxx']
    rcases hβim with h | h
    · right; congr 1; simp only [x']
      rw [show β = Complex.I from Complex.ext (by simp [hβre]) (by simp [h])]
    · left; congr 1; simp only [x']
      rw [show β = -Complex.I from Complex.ext (by simp [hβre]) (by simp [h]), neg_smul,
        sub_eq_add_neg]

/-- [LT, Lemma 7.20] Let `f` be an orthonormal family with at least two elements, `L` an
`m`-system, `2 ≤ k ≤ m ≤ 5`, containing `D_n^{(k)}(f)`, and `x` a root of `L` outside
`D_n^{(k)}(f)` such that the star-closure of `D_n^{(k)}(f)` and `x` is indecomposable. If some
coordinate `(x, f s)` vanishes, then up to scalars
* `x = f j` for some `j`, and `k ∈ {2, 4}` (the extension `D_n^{(k)} ⊂ B_n^{(k)}`), or
* `x = f j - g` for some `j` and a unit vector `g` orthogonal to `f` (`D_n^{(k)} ⊂ D_{n+1}^{(k)}`),
  or
* `k = 2`, `4 ≤ m` and `x = f h ∓ i f j` (`D_n^{(2)} ⊂ D_n^{(4)}`). -/
theorem dLines_extension_of_inner_eq_zero (hf : Orthonormal ℂ f) (hn : ∃ h j : ι, h ≠ j)
    {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hm : m ≤ 5) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem m L) (hDL : dLines f k ⊆ L) {x : V} (hx : inner ℂ x x = (2 : ℂ))
    (hxL : ℂ ∙ x ∈ L) (hxD : (ℂ ∙ x) ∉ dLines f k)
    (hind : ¬ IsDecomposable (starClosure L (dLines f k ∪ {ℂ ∙ x}))) {s : ι}
    (hs : inner ℂ (f s) x = 0) :
    (∃ j, (ℂ ∙ x) = ℂ ∙ f j ∧ (k = 2 ∨ k = 4)) ∨
    (∃ j, ∃ g : V, ‖g‖ = 1 ∧ (∀ i, inner ℂ (f i) g = 0) ∧ (ℂ ∙ x) = ℂ ∙ (f j - g)) ∨
    (k = 2 ∧ 4 ≤ m ∧ ∃ h j, h ≠ j ∧ ((ℂ ∙ x) = ℂ ∙ (f h - Complex.I • f j) ∨
      (ℂ ∙ x) = ℂ ∙ (f h + Complex.I • f j))) := by
  -- Some coordinate is nonzero, since otherwise `x` is orthogonal to `D_n^{(k)}(f)`.
  obtain ⟨j, hj⟩ : ∃ j, inner ℂ (f j) x ≠ 0 := by
    by_contra! h0
    obtain ⟨h₀, j₀, hhj₀⟩ := hn
    refine hind (isDecomposable_starClosure_of_isOrtho (isStarClosed_dLines hf (by omega))
      ⟨_, mem_dLines_of_pow hhj₀ (one_pow k)⟩ hxD ?_ hDL hxL)
    rintro _ ⟨h, j, hhj, η, -, rfl⟩
    rw [Submodule.isOrtho_span]
    rintro u rfl v rfl
    rw [inner_sub_smul_left hf hhj, h0, h0]; simp
  rcases norm_inner_sq_of_dLines_subset hf hk hm hL hDL hx hxL hxD hs hj with hj1 | hj2
  swap
  · exact Or.inl ⟨j, eq_span_of_norm_inner_sq_eq_two hf hk hkm hm hL hDL hx hxL hs hj2⟩
  right
  obtain ⟨horth, hnorm⟩ := norm_sq_eq_sum_add hf x
  set w := x - ∑ i, inner ℂ (f i) x • f i with hwdef
  rw [norm_sq_of_inner_self_eq_two hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj1]
    at hnorm
  have hnn : ∀ t ⊆ Finset.univ, 0 ≤ ∑ i ∈ t, ‖inner ℂ (f i) x‖ ^ 2 := fun t _ =>
    Finset.sum_nonneg fun i _ => by positivity
  by_cases hh : ∃ h, h ≠ j ∧ inner ℂ (f h) x ≠ 0
  · -- Two nonzero coordinates.
    obtain ⟨h, hhj, hh0⟩ := hh
    have hhmem : h ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hhj, Finset.mem_univ h⟩
    rw [← Finset.add_sum_erase _ _ hhmem] at hnorm
    have hh1 : ‖inner ℂ (f h) x‖ ^ 2 = 1 := by
      rcases norm_inner_sq_of_dLines_subset hf hk hm hL hDL hx hxL hxD hs hh0 with h1 | h2
      · exact h1
      · exfalso
        have := hnn ((Finset.univ.erase j).erase h) (by simp)
        nlinarith [sq_nonneg ‖w‖]
    rw [hh1] at hnorm
    have hrest : ∑ i ∈ (Finset.univ.erase j).erase h, ‖inner ℂ (f i) x‖ ^ 2 = 0 ∧
        ‖w‖ ^ 2 = 0 := by
      have := hnn ((Finset.univ.erase j).erase h) (by simp)
      constructor <;> nlinarith [sq_nonneg ‖w‖]
    have hzero : ∀ i, i ≠ j → i ≠ h → inner ℂ (f i) x = 0 := fun i hij hih => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp hrest.1 i
        (by simp [hij, hih])
      simpa using this
    have hxeq : x = inner ℂ (f j) x • f j + inner ℂ (f h) x • f h := by
      have hw : w = 0 := by
        have := hrest.2; rw [sq_eq_zero_iff, norm_eq_zero] at this; exact this
      rw [hwdef, Fintype.sum_eq_add j h hhj.symm fun i ⟨hij, hih⟩ => by
        rw [hzero i hij hih, zero_smul]] at hw
      exact sub_eq_zero.mp hw
    have hn1 : ∀ i, ‖inner ℂ (f i) x‖ ^ 2 = 1 → ‖inner ℂ (f i) x‖ = 1 := fun i h1 => by
      have := norm_nonneg (inner ℂ (f i) x)
      nlinarith
    obtain ⟨hk2, hm4, hx'⟩ := eq_span_of_two_coords hf hk hm hL hDL hxL hxD hhj.symm
      (hn1 j hj1) (hn1 h hh1) hxeq
    exact Or.inr ⟨hk2, hm4, j, h, hhj.symm, hx'⟩
  · -- One nonzero coordinate and a remainder of norm `1`.
    push_neg at hh
    have hsum0 : ∑ i ∈ Finset.univ.erase j, ‖inner ℂ (f i) x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hh i (Finset.ne_of_mem_erase hi)]; simp
    rw [hsum0] at hnorm
    have hw1 : ‖w‖ = 1 := by
      have := norm_nonneg w
      nlinarith
    have hxeq : x = inner ℂ (f j) x • f j + w := by
      rw [hwdef, Fintype.sum_eq_single j fun i hi => by rw [hh i hi, zero_smul]]; abel
    set α := inner ℂ (f j) x
    refine Or.inl ⟨j, -α⁻¹ • w, ?_, fun i => ?_, ?_⟩
    · rw [norm_smul, norm_neg, norm_inv, hw1, mul_one]
      have := norm_nonneg α
      have : ‖α‖ = 1 := by nlinarith
      rw [this, inv_one]
    · rw [inner_smul_right, horth, mul_zero]
    · rw [hxeq, show α • f j + w = α • (f j - -α⁻¹ • w) by
        rw [smul_sub, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hj, one_smul,
          sub_neg_eq_add]]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hj) _

end DExtensions

section Identification

/-- The intersection of two star-closed line systems is star-closed. -/
theorem IsStarClosed.inter {L X : Set (Submodule ℂ V)} (hL : IsStarClosed L)
    (hX : IsStarClosed X) : IsStarClosed (L ∩ X) :=
  fun ℓ hℓ m hm => ⟨hL ℓ hℓ.1 m hm.1, hX ℓ hℓ.2 m hm.2⟩

/-- Identification of a star-closure: if `L` is the star-closure of `S` in `L`, and `X` is a
star-closed line system containing `S` and generated by `S`, then `L = X`. -/
theorem eq_of_eq_starClosure {L X S : Set (Submodule ℂ V)} (hL : L = starClosure L S)
    (hLs : IsStarClosed L) (hX : IsStarClosed X) (hSX : S ⊆ X)
    (hgen : X ⊆ starClosure X S) : L = X := by
  have hSL : S ⊆ L := hL ▸ subset_starClosure
  have hLX := hLs.inter hX
  refine le_antisymm ?_ ?_
  · rw [hL]
    exact (starClosure_subset_of Set.inter_subset_left hLX (Set.subset_inter hSL hSX)).trans
      Set.inter_subset_right
  · exact hgen.trans ((starClosure_subset_of Set.inter_subset_right hLX
      (Set.subset_inter hSL hSX)).trans Set.inter_subset_left)

end Identification

section DExtension

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

/-- The family `f` extended by a vector `g`, indexed by `Option ι`. -/
def extendFamily (f : ι → V) (g : V) : Option ι → V := fun o => o.elim g f

omit [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι] in
theorem orthonormal_extendFamily (hf : Orthonormal ℂ f) {g : V} (hg : ‖g‖ = 1)
    (hfg : ∀ i, inner ℂ (f i) g = 0) : Orthonormal ℂ (extendFamily f g) := by
  classical
  rw [orthonormal_iff_ite] at hf ⊢
  rintro (_ | i) (_ | j)
  · simp only [extendFamily, Option.elim, ite_true]
    rw [inner_self_eq_norm_sq_to_K, hg]; simp
  · simp only [extendFamily, Option.elim, reduceCtorEq, ite_false]
    rw [← inner_conj_symm, hfg, map_zero]
  · simp only [extendFamily, Option.elim, reduceCtorEq, ite_false, hfg]
  · simp only [extendFamily, Option.elim, Option.some.injEq, hf]

/-- [LT, proof of Lemma 7.20] The star-closure of `D_n^{(k)}(f)` and `f j - g`, for a unit vector
`g` orthogonal to `f`, is `D_{n+1}^{(k)}(f, g)`. -/
theorem eq_dLines_extendFamily (hf : Orthonormal ℂ f) (hn : ∃ h j : ι, h ≠ j) {k : ℕ}
    (hk : 0 < k) {g : V} (hg : ‖g‖ = 1) (hfg : ∀ i, inner ℂ (f i) g = 0) {L : Set (Submodule ℂ V)}
    (hLs : IsStarClosed L) {j : ι}
    (hL : L = starClosure L (dLines f k ∪ {ℂ ∙ (f j - g)})) :
    L = dLines (extendFamily f g) k := by
  have hF := orthonormal_extendFamily hf hg hfg
  refine eq_of_eq_starClosure hL hLs (isStarClosed_dLines hF hk) ?_ ?_
  · rintro _ (⟨a, b, hab, η, hη, rfl⟩ | rfl)
    · exact ⟨some a, some b, by simpa using hab, η, hη, rfl⟩
    · exact ⟨some j, none, by simp, 1, one_pow k, by simp [extendFamily]⟩
  -- Generation: from `f a - g`, the reflection in `f a - η f l` gives `f l - η⁻¹ g`.
  set N := starClosure (dLines (extendFamily f g) k) (dLines f k ∪ {ℂ ∙ (f j - g)})
  have hNs : IsStarClosed N := isStarClosed_starClosure
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hDN : ∀ {a l : ι}, a ≠ l → ∀ {η : ℂ}, η ^ k = 1 → ℂ ∙ (f a - η • f l) ∈ N :=
    fun hal _ hη => subset_starClosure (Or.inl ⟨_, _, hal, _, hη, rfl⟩)
  have hstep : ∀ {a l : ι}, a ≠ l → ∀ {η : ℂ}, η ^ k = 1 → ∀ {c : ℂ}, c ^ k = 1 →
      ℂ ∙ (f a - c • g) ∈ N → ℂ ∙ (f l - (η⁻¹ * c) • g) ∈ N := by
    intro a l hal η hη c hc ha
    have hηn : starRingEnd ℂ η * η = 1 := by
      rw [Complex.conj_mul', norm_eq_one_of_pow hk hη]; simp
    have hη0 : η ≠ 0 := by rintro rfl; simp at hηn
    have hr : inner ℂ (f a - η • f l) (f a - η • f l) = (2 : ℂ) :=
      inner_self_sub_smul hf hal hηn
    have := span_reflect_mem hNs hr (hDN hal hη) ha
    have hinner : inner ℂ (f a - η • f l) (f a - c • g) = 1 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee, hal,
        hal.symm, ite_true, ite_false, hfg]
      ring
    rw [hinner, one_smul, show f a - c • g - (f a - η • f l) = η • (f l - (η⁻¹ * c) • g) by
      rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hη0, one_mul]; abel] at this
    rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hη0)] at this
  have hj : ℂ ∙ (f j - (1 : ℂ) • g) ∈ N := by
    rw [one_smul]; exact subset_starClosure (Or.inr rfl)
  -- Every line `f a - ζ g` is in `N`.
  have hall : ∀ a : ι, ∀ ζ : ℂ, ζ ^ k = 1 → ℂ ∙ (f a - ζ • g) ∈ N := by
    intro a ζ hζ
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp [hk.ne'] at hζ
    have hinv : ζ⁻¹ ^ k = 1 := by rw [inv_pow, hζ, inv_one]
    by_cases haj : a = j
    · subst haj
      obtain ⟨h₁, j₁, hh₁⟩ := hn
      obtain ⟨l, hl⟩ : ∃ l, l ≠ a := by
        by_cases h : h₁ = a
        · exact ⟨j₁, fun h' => hh₁ (h.trans h'.symm)⟩
        · exact ⟨h₁, h⟩
      have h1 := hstep (Ne.symm hl) (one_pow k) (one_pow k) hj
      have h2 := hstep hl hinv (by rw [inv_one, mul_one]; exact one_pow k) h1
      simpa using h2
    · have := hstep (Ne.symm haj) hinv (one_pow k) hj
      simpa using this
  rintro _ ⟨a | a, b | b, hab, η, hη, rfl⟩
  · exact absurd rfl hab
  · -- `g - η f b`, the line of `f b - η⁻¹ g`.
    have hη0 : η ≠ 0 := by rintro rfl; simp [hk.ne'] at hη
    simp only [extendFamily, Option.elim]
    rw [span_sub_smul_comm hη0]
    exact hall b η⁻¹ (by rw [inv_pow, hη, inv_one])
  · simp only [extendFamily, Option.elim]; exact hall a η hη
  · simp only [extendFamily, Option.elim]; exact hDN (by simpa using hab) hη

/-- [LT, Theorems 7.21 and 7.22, first step] Let `L` be an indecomposable `3`-system, the
star-closure of `D_n^{(k)}(f)` (`k ∈ {2, 3}`) and a root `x`. If some coordinate `(x, f s)`
vanishes, then `L = D_{n+1}^{(k)}(f, g)` for a unit vector `g` orthogonal to `f`. -/
theorem eq_dLines_of_inner_eq_zero (hf : Orthonormal ℂ f) (hn : ∃ h j : ι, h ≠ j) {k : ℕ}
    (hk : k = 2 ∨ k = 3) {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) (hDL : dLines f k ⊆ L)
    {x : V} (hx : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) (hxD : (ℂ ∙ x) ∉ dLines f k)
    (hLeq : L = starClosure L (dLines f k ∪ {ℂ ∙ x})) (hind : ¬ IsDecomposable L) {s : ι}
    (hs : inner ℂ (f s) x = 0) :
    ∃ g : V, ‖g‖ = 1 ∧ (∀ i, inner ℂ (f i) g = 0) ∧ L = dLines (extendFamily f g) k := by
  have hk2 : 2 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  rcases dLines_extension_of_inner_eq_zero hf hn hk2 hk3 (by norm_num) hL hDL hx hxL hxD
    (hLeq ▸ hind) hs with ⟨j, hxj, -⟩ | ⟨j, g, hg, hfg, hxg⟩ | ⟨-, h4, -⟩
  · -- `x` spans the line of `f j`: then `L` contains lines at `45°`, impossible in a `3`-system.
    exfalso
    obtain ⟨l, hl⟩ : ∃ l, l ≠ j := by
      obtain ⟨h₁, j₁, hh₁⟩ := hn
      by_cases h : h₁ = j
      · exact ⟨j₁, fun h' => hh₁ (h.trans h'.symm)⟩
      · exact ⟨h₁, h⟩
    have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
      orthonormal_iff_ite.mp hf i j
    set y : V := ((√2 : ℝ) : ℂ) • f j
    have hs2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
    have hy : inner ℂ y y = (2 : ℂ) := by
      simp only [y, inner_smul_left, inner_smul_right, hee, ite_true, Complex.conj_ofReal]
      rw [mul_one, hs2]
    have hyL : ℂ ∙ y ∈ L := by
      rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simp)), ← hxj]; exact hxL
    have ha : inner ℂ (f l - (1 : ℂ) • f j) (f l - (1 : ℂ) • f j) = (2 : ℂ) :=
      inner_self_sub_smul hf hl (by simp)
    have haL := hDL (mem_dLines_of_pow hl (one_pow k))
    have hval : ‖inner ℂ (f l - (1 : ℂ) • f j) y‖ ^ 2 = 2 := by
      simp only [y, inner_sub_left, inner_smul_left, inner_smul_right, hee, hl, ite_true,
        ite_false, map_one, one_mul, zero_sub]
      rw [norm_mul, norm_neg, norm_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
    have hne : (ℂ ∙ (f l - (1 : ℂ) • f j)) ≠ ℂ ∙ y := fun he => by
      have := norm_inner_sq_eq_four_of_span_eq ha hy he
      rw [hval] at this; norm_num at this
    have h51 : 1 < √5 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rcases norm_inner_sq_of_isKSystem (by norm_num) hL ha hy haL hyL hne with h | ⟨h, -⟩ |
      ⟨-, h⟩ | ⟨h | h, -⟩
    · rw [hval] at h; norm_num at h
    · rw [hval] at h; norm_num at h
    · omega
    · rw [hval] at h; linarith
    · rw [hval] at h; linarith
  · exact ⟨g, hg, hfg, eq_dLines_extendFamily hf hn (by omega) hg hfg hL.2.1 (by rwa [← hxg])⟩
  · omega

/-- Two complex numbers `w`, `w'` of the same absolute value, both "orthogonal" to `z ≠ 0` in
the sense `Re (z w̄) = 0`, agree up to sign. -/
theorem eq_or_eq_neg_of_re_mul_conj {z w w' : ℂ} (hz : z ≠ 0)
    (hw : (z * starRingEnd ℂ w).re = 0) (hw' : (z * starRingEnd ℂ w').re = 0)
    (hn : ‖w‖ = ‖w'‖) : w' = w ∨ w' = -w := by
  have hre : ∀ v : ℂ, (z * starRingEnd ℂ v).re = 0 → (v / z).re = 0 := by
    intro v hv
    have hz2 : (0 : ℝ) < Complex.normSq z := Complex.normSq_pos.mpr hz
    rw [Complex.div_re]
    have : v.re * z.re + v.im * z.im = 0 := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hv; linarith
    rw [← add_div, this, zero_div]
  have hu := hre w hw
  have hu' := hre w' hw'
  have hnu : ‖w / z‖ = ‖w' / z‖ := by rw [norm_div, norm_div, hn]
  set u := w / z
  set u' := w' / z
  have him : u'.im = u.im ∨ u'.im = -u.im := by
    have h1 := congrArg (· ^ 2) hnu
    simp only [Complex.sq_norm, Complex.normSq_apply, hu, hu', zero_mul, zero_add] at h1
    have : (u'.im - u.im) * (u'.im + u.im) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hw_eq : w = u * z := by simp [u, div_mul_cancel₀ _ hz]
  have hw'_eq : w' = u' * z := by simp [u', div_mul_cancel₀ _ hz]
  rcases him with h | h
  · left; rw [hw'_eq, hw_eq]; congr 1; exact Complex.ext (by rw [hu, hu']) h
  · right; rw [hw'_eq, hw_eq, ← neg_mul]; congr 1
    exact Complex.ext (by simp [hu, hu']) (by simp [h])

omit [Fintype ι] in
/-- [LT, proof of Theorem 7.21] In a `3`-system containing `D_n^{(2)}(f)`, the coordinates
`α h = (x, f h)` of a root `x ∉ D_n^{(2)}(f)` satisfy `|α h ∓ α j|² ∈ {0, 1}` for `h ≠ j`. -/
theorem norm_sub_add_sq_of_dTwo (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 3 L) (hDL : dLines f 2 ⊆ L) {x : V} (hx : inner ℂ x x = (2 : ℂ))
    (hxL : ℂ ∙ x ∈ L) (hxD : (ℂ ∙ x) ∉ dLines f 2) {h j : ι} (hhj : h ≠ j) :
    (‖inner ℂ (f h) x - inner ℂ (f j) x‖ ^ 2 = 0 ∨
      ‖inner ℂ (f h) x - inner ℂ (f j) x‖ ^ 2 = 1) ∧
    (‖inner ℂ (f h) x + inner ℂ (f j) x‖ ^ 2 = 0 ∨
      ‖inner ℂ (f h) x + inner ℂ (f j) x‖ ^ 2 = 1) := by
  have key : ∀ η : ℂ, η ^ 2 = 1 → (‖inner ℂ (f h - η • f j) x‖ ^ 2 = 0 ∨
      ‖inner ℂ (f h - η • f j) x‖ ^ 2 = 1) := by
    intro η hη
    have hηn : starRingEnd ℂ η * η = 1 := by
      rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hη]; simp
    have hr := inner_self_sub_smul hf hhj hηn
    have hne : (ℂ ∙ (f h - η • f j)) ≠ ℂ ∙ x := fun he => hxD (he ▸ mem_dLines_of_pow hhj hη)
    rcases norm_inner_sq_of_isKSystem (by norm_num) hL hr hx (hDL (mem_dLines_of_pow hhj hη))
      hxL hne with h0 | ⟨h1, -⟩ | ⟨-, h4⟩ | ⟨-, h5⟩
    · exact Or.inl h0
    · exact Or.inr h1
    · omega
    · omega
  have h1 := key 1 (one_pow 2)
  have h2 := key (-1) (by norm_num)
  rw [inner_sub_smul_left hf hhj] at h1 h2
  simp only [map_one, one_mul, map_neg, neg_mul, sub_neg_eq_add] at h1 h2
  exact ⟨h1, h2⟩

/-- Norms of sums and differences in terms of `Re (z w̄)`. -/
theorem norm_sub_add_sq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * starRingEnd ℂ w).re ∧
      ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * starRingEnd ℂ w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  constructor <;> ring

/-- [LT, proof of Theorem 7.21] In an indecomposable `3`-system containing `D_n^{(2)}(f)`,
`n ≥ 3`, let `x` be a root outside `D_n^{(2)}(f)` all of whose coordinates `α h = (x, f h)`
are nonzero. Then there is `a` with `|a|² = 1/4` such that `α h = ± a` for all `h`, except
possibly one `h₀` with `α h₀ = ± i √3 a`. -/
theorem coords_of_dTwo (hf : Orthonormal ℂ f) (h3 : ∃ h j l : ι, h ≠ j ∧ h ≠ l ∧ j ≠ l)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) (hDL : dLines f 2 ⊆ L) {x : V}
    (hx : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) (hxD : (ℂ ∙ x) ∉ dLines f 2)
    (h0 : ∀ h, inner ℂ (f h) x ≠ 0) :
    ∃ a : ℂ, ‖a‖ ^ 2 = 1 / 4 ∧ ((∀ h, inner ℂ (f h) x = a ∨ inner ℂ (f h) x = -a) ∨
      ∃ h₀, (∀ h, h ≠ h₀ → inner ℂ (f h) x = a ∨ inner ℂ (f h) x = -a) ∧
        (inner ℂ (f h₀) x = (Complex.I * √3) * a ∨ inner ℂ (f h₀) x = -((Complex.I * √3) * a))) := by
  set α := fun h => inner ℂ (f h) x
  -- The three pair facts.
  have PF := fun {h j : ι} (hhj : h ≠ j) => norm_sub_add_sq_of_dTwo hf hL hDL hx hxL hxD hhj
  have P12 : ∀ {h j : ι}, h ≠ j → (α j = α h ∨ α j = -α h) → ‖α h‖ ^ 2 = 1 / 4 := by
    intro h j hhj he
    obtain ⟨h1, h2⟩ := PF hhj
    have hne : ‖α h‖ ≠ 0 := norm_ne_zero_iff.mpr (h0 h)
    rcases he with he | he
    · simp only [α] at he h2
      rw [he, ← two_mul, norm_mul, mul_pow] at h2
      rcases h2 with h2 | h2
      · exfalso; simp at h2; exact hne (by simpa using h2)
      · norm_num at h2; linarith
    · simp only [α] at he h1
      rw [he, sub_neg_eq_add, ← two_mul, norm_mul, mul_pow] at h1
      rcases h1 with h1 | h1
      · exfalso; simp at h1; exact hne (by simpa using h1)
      · norm_num at h1; linarith
  have P3 : ∀ {h j : ι}, h ≠ j → α j ≠ α h → α j ≠ -α h →
      ‖α h‖ ^ 2 + ‖α j‖ ^ 2 = 1 ∧ (α h * starRingEnd ℂ (α j)).re = 0 := by
    intro h j hhj he1 he2
    obtain ⟨h1, h2⟩ := PF hhj
    obtain ⟨n1, n2⟩ := norm_sub_add_sq (α h) (α j)
    have hs : ‖α h - α j‖ ^ 2 ≠ 0 := by
      simpa [sub_eq_zero] using fun h' => he1 h'.symm
    have ha : ‖α h + α j‖ ^ 2 ≠ 0 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero]
      intro h'; exact he2 (by linear_combination h')
    rcases h1 with h1 | h1
    · exact absurd h1 hs
    rcases h2 with h2 | h2
    · exact absurd h2 ha
    simp only [α] at n1 n2 h1 h2 ⊢
    constructor <;> linarith
  -- Choose `h₁`, and distinguish whether `|α h₁|² = 1/4`.
  obtain ⟨h₁, j₁, l₁, hj, hl, hjl⟩ := h3
  by_cases hq : ‖α h₁‖ ^ 2 = 1 / 4
  · -- At most one index is not `± α h₁`.
    by_cases hall : ∀ h, α h = α h₁ ∨ α h = -α h₁
    · exact ⟨α h₁, hq, Or.inl hall⟩
    push_neg at hall
    obtain ⟨h₀, hh₀1, hh₀2⟩ := hall
    have hh₀ : h₀ ≠ h₁ := by rintro rfl; exact hh₀1 rfl
    obtain ⟨hn0, hr0⟩ := P3 hh₀.symm hh₀1 hh₀2
    refine ⟨α h₁, hq, Or.inr ⟨h₀, fun h hh => ?_, ?_⟩⟩
    · by_contra hcon
      push_neg at hcon
      have hh1 : h ≠ h₁ := by rintro rfl; exact hcon.1 rfl
      obtain ⟨hn, hr⟩ := P3 hh1.symm hcon.1 hcon.2
      -- `α h` and `α h₀` are both orthogonal to `α h₁` and of the same absolute value.
      have hnorm : ‖α h₀‖ = ‖α h‖ := by
        have : ‖α h₀‖ ^ 2 = ‖α h‖ ^ 2 := by linarith
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
      rcases eq_or_eq_neg_of_re_mul_conj (h0 h₁) hr0 hr hnorm with he | he
      · have := P12 (Ne.symm hh) (Or.inl he); linarith
      · have := P12 (Ne.symm hh) (Or.inr he); linarith
    · -- `α h₀ = ± i √3 α h₁`.
      have hn3 : ‖α h₀‖ ^ 2 = 3 * ‖α h₁‖ ^ 2 := by linarith
      set u := α h₀ / α h₁
      have hu : u.re = 0 := by
        rw [Complex.div_re]
        have : (α h₀).re * (α h₁).re + (α h₀).im * (α h₁).im = 0 := by
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hr0; linarith
        rw [← add_div, this, zero_div]
      have hun : ‖u‖ ^ 2 = 3 := by
        rw [norm_div, div_pow, hn3, mul_div_assoc,
          div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 h₁))), mul_one]
      have him : u.im = √3 ∨ u.im = -√3 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, hu, zero_mul, zero_add] at hun
        have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have : (u.im - √3) * (u.im + √3) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      have heq : α h₀ = u * α h₁ := (div_mul_cancel₀ _ (h0 h₁)).symm
      change α h₀ = _ ∨ α h₀ = _
      rcases him with h | h
      · left; rw [heq]; congr 1; exact Complex.ext (by simp [hu]) (by simp [h])
      · right; rw [heq, ← neg_mul]; congr 1; exact Complex.ext (by simp [hu]) (by simp [h])
  · -- `|α h₁|² ≠ 1/4`: every other index is orthogonal to `h₁`, and `h₁` is the exception.
    have hother : ∀ h, h ≠ h₁ → ‖α h₁‖ ^ 2 + ‖α h‖ ^ 2 = 1 ∧
        (α h₁ * starRingEnd ℂ (α h)).re = 0 := by
      intro h hh
      refine P3 hh.symm (fun he => hq (P12 hh.symm (Or.inl he))) fun he =>
        hq (P12 hh.symm (Or.inr he))
    have hj1 := hother j₁ (Ne.symm hj)
    have hl1 := hother l₁ (Ne.symm hl)
    have hnorm : ‖α j₁‖ = ‖α l₁‖ := by
      have : ‖α j₁‖ ^ 2 = ‖α l₁‖ ^ 2 := by linarith
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
    have hqj : ‖α j₁‖ ^ 2 = 1 / 4 := by
      rcases eq_or_eq_neg_of_re_mul_conj (h0 h₁) hj1.2 hl1.2 hnorm with he | he
      · exact P12 hjl (Or.inl he)
      · exact P12 hjl (Or.inr he)
    refine ⟨α j₁, hqj, Or.inr ⟨h₁, fun h hh => ?_, ?_⟩⟩
    · have hh1 := hother h hh
      have hnorm' : ‖α j₁‖ = ‖α h‖ := by
        have : ‖α j₁‖ ^ 2 = ‖α h‖ ^ 2 := by linarith
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
      exact eq_or_eq_neg_of_re_mul_conj (h0 h₁) hj1.2 hh1.2 hnorm'
    · have hn3 : ‖α h₁‖ ^ 2 = 3 * ‖α j₁‖ ^ 2 := by linarith
      set u := α h₁ / α j₁
      have hu : u.re = 0 := by
        rw [Complex.div_re]
        have : (α h₁).re * (α j₁).re + (α h₁).im * (α j₁).im = 0 := by
          have := hj1.2
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at this; linarith
        rw [← add_div, this, zero_div]
      have hun : ‖u‖ ^ 2 = 3 := by
        rw [norm_div, div_pow, hn3, mul_div_assoc,
          div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 j₁))), mul_one]
      have him : u.im = √3 ∨ u.im = -√3 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, hu, zero_mul, zero_add] at hun
        have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have : (u.im - √3) * (u.im + √3) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      have heq : α h₁ = u * α j₁ := (div_mul_cancel₀ _ (h0 j₁)).symm
      change α h₁ = _ ∨ α h₁ = _
      rcases him with h | h
      · left; rw [heq]; congr 1; exact Complex.ext (by simp [hu]) (by simp [h])
      · right; rw [heq, ← neg_mul]; congr 1; exact Complex.ext (by simp [hu]) (by simp [h])

end DExtension

end ComplexReflectionGroup
