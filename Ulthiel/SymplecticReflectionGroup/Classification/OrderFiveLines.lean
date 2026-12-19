/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.OrderThreeLines

/-!
# No symplectic reflections of order five in primitive groups

Let `G` be a finite group of unitary maps commuting with `J` which acts primitively on `V` as a
complex space, with `dim_ℂ V > 2`. We show that `G` contains no symplectic reflection of order `5`
(`false_of_isQRoot_pow_five`) and conclude, with `false_of_isQRoot_re_eq_zero`, that for
`dim_ℂ V > 4` every symplectic reflection in `G` has order `2` or `3`
(`orderOf_isSymplecticReflection_le_three`). In the proof of [Coh80, Proposition 4.1] (case
`n ≥ 3`) this is taken from [Huffman 1975, Theorem 1]; the direct proof here is our own.

Used for `SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two` and, for `dim_ℂ V = 4`,
for `SymplecticReflectionGroup.exists_isQRoot_of_dim_four`.

Replacing the reflection by its square if necessary, its eigenvalue `ζ` has
`Re ζ = (√5 - 1)/4`. By the path argument `OrderThree.exists_pair_inner_ne`, there are roots
`x, y` of reflections with eigenvalue `ζ` with `⟪x, y⟫ ≠ 0` and `⟪J x, y⟫ ≠ 0`. Their angle
`c = |⟪x, y⟫|² + |⟪J x, y⟫|²` is not `0`. If `c ≠ 1`, the pair is complex by
`OrderFive.pair_weak`, a contradiction. If `c = 1`, both roots lie on one quaternionic line, and
`OrderThree.tracePoly_line` makes the trace `τ = ((5 + √5) y - 1 - √5)/2` of the product a root
of `tracePoly`, `y = |⟪J x, y⟫|²`. This leaves `y ∈ {0, 1}` and three further values, which the
conjugation `y ↦ (5 + √5)/2 · y (1 - y)` maps to non-roots (`OrderFive.line_mem`).

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Huffman 1975] W. C. Huffman, *Linear groups containing an element with an eigenspace of
  codimension two*, J. Algebra 34 (1975), 260–287.
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderFive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- The trace of the product of two reflections on one line, for `Re ζ = (√5 - 1)/4`. -/
theorem trace_line {ζ : ℂ} (hζ : ζ.re = (s - 1) / 4) (y : ℝ) :
    2 * ((2 * ζ.re ^ 2 - 1) * (1 - y) + y) = ((5 + s) * y - 1 - s) / 2 := by
  rw [hζ]; linear_combination ((1 - y) / 4) * s_sq

/-- If `w = (5 + √5) y` gives a root `(w - 1 - √5)/2` of `tracePoly`, then `w` is `5 + √5`, `0`,
`√5 - 1`, `1 + √5` or `2√5`. -/
theorem line_vals {w : ℝ} (hw : 0 ≤ w) (h : ComplexReflectionGroup.tracePoly ((w - 1 - s) / 2) = 0) :
    w = 5 + s ∨ w = 0 ∨ w = s - 1 ∨ w = 1 + s ∨ w = 2 * s := by
  have hs := s_sq
  have hs2 := two_lt_s
  have hs3 := s_lt
  simp only [ComplexReflectionGroup.tracePoly] at h
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · left; linarith
        · exfalso; linarith
      · right; right; left; linarith
    · right; right; right; left; linarith
  · have : (w - 0) * (w - 2 * s) = 0 := by linear_combination 4 * h - hs
    rcases mul_eq_zero.mp this with h | h
    · right; left; linarith
    · right; right; right; right; linarith

/-- `tracePoly` does not vanish at `√5 - 2`, `(1 + √5)/2` and `2√5 - 3`. -/
theorem tracePoly_ne {t : ℝ} (ht : t = s - 2 ∨ t = (1 + s) / 2 ∨ t = 2 * s - 3) :
    ComplexReflectionGroup.tracePoly t ≠ 0 := by
  have hs := s_sq
  have hs2 := two_lt_s
  have hs3 := s_lt
  simp only [ComplexReflectionGroup.tracePoly]
  rcases ht with rfl | rfl | rfl
  · have e : (s - 2) ^ 2 + (s - 2) - 1 = 6 - 3 * s := by linear_combination hs
    rw [e]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;> nlinarith
  · have e : ((1 + s) / 2) ^ 2 + (1 + s) / 2 - 1 = 1 + s := by linear_combination (1 / 4 : ℝ) * hs
    rw [e]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;> nlinarith
  · have e : (2 * s - 3) ^ 2 + (2 * s - 3) - 1 = 25 - 10 * s := by linear_combination 4 * hs
    rw [e]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;> nlinarith

/-- **Order five on one line.** Two reflections with eigenvalue `ζ`, `Re ζ = (√5 - 1)/4`, whose
roots `a, b` lie on one quaternionic line, in a finite group acting primitively on `V` with
`dim_ℂ V > 2`, have `|⟪J a, b⟫|² ∈ {0, 1}`.

By `OrderThree.tracePoly_line`, `w = (5 + √5) y` for `y = |⟪J a, b⟫|²` is one of the values of
`line_vals`. Conjugation by `p` keeps the line and maps `y` to `(5 + √5)/2 · y (1 - y)`, so `w`
goes to `w (5 + √5 - w)/2`; for the three values other than `0` and `5 + √5` this gives a trace
which is not a root of `tracePoly` (`tracePoly_ne`). -/
theorem line_mem [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = (s - 1) / 4)
    (hc : qangle J a b = 1) : ‖⟪J a, b⟫_ℂ‖ ^ 2 = 0 ∨ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 1 := by
  have hs := s_sq
  have hs2 := two_lt_s
  have hs3 := s_lt
  have ha := hpa.1
  have hpJ := hGJ p hp
  have hqJ := hGJ q hq
  have him : ζ.im ^ 2 = (5 + s) / 8 := by
    have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have := Complex.sq_norm ζ; rw [hpa.2.1, Complex.normSq_apply] at this; nlinarith
    rw [hζ] at h1
    linear_combination h1 + (-(1 : ℝ) / 16) * hs
  have hite : ∀ n, (if n = 0 then ζ else ζ) = ζ := fun n => by split_ifs <;> rfl
  have hR1 : IsQRoot J (conjSeq p q 1) (conjRoot p q a b 1) ζ := by
    have := isQRoot_conjSeq hpa hqb hpJ hqJ 1; rwa [hite] at this
  set y := ‖⟪J a, b⟫_ℂ‖ ^ 2 with hy
  set x := ‖⟪a, b⟫_ℂ‖ ^ 2 with hx
  have hxy : x + y = 1 := hc
  set y1 := ‖⟪J a, conjRoot p q a b 1⟫_ℂ‖ ^ 2
  set x1 := ‖⟪a, conjRoot p q a b 1⟫_ℂ‖ ^ 2
  have hX1 : x1 = (1 + (ζ.re - 1) * (x + y)) ^ 2 + ζ.im ^ 2 * (x - y) ^ 2 := by
    have h := (coordSeq hpa hqb hpJ hqJ 0).1; rw [hite] at h; exact h
  have hY1 : y1 = 4 * ζ.im ^ 2 * x * y := by
    have h := (coordSeq hpa hqb hpJ hqJ 0).2; rw [hite] at h; exact h
  have hc1 : qangle J a (conjRoot p q a b 1) = 1 := by
    change x1 + y1 = 1
    rw [hX1, hY1, hxy, hζ, him]
    have hx' : x = 1 - y := by linarith
    rw [hx']
    linear_combination ((1 : ℝ) / 16 * (1 - y) ^ 2 + 1 / 8 * (1 - y) * y + 1 / 16 * y ^ 2) * hs
  have hy0 : 0 ≤ y := by positivity
  have h0 := OrderThree.tracePoly_line hG hV hp hq hpJ hqJ hpa hqb hc
  have h1 := OrderThree.tracePoly_line hG hV hp (conjSeq_mem hp hq 1) hpJ
    (conjSeq_comm hpJ hqJ 1) hpa hR1 hc1
  rw [trace_line hζ] at h0 h1
  have hw1 : (5 + s) * y1 = (5 + s) * y * (5 + s - (5 + s) * y) / 2 := by
    rw [hY1, him, show x = 1 - y by linarith]; ring
  rcases line_vals (by positivity) h0 with h | h | h | h | h
  · right
    have : (5 + s) * (y - 1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith
  · left
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  all_goals exfalso
  · rw [h] at hw1
    exact tracePoly_ne (Or.inl (by linear_combination hw1 / 2)) h1
  · rw [h] at hw1
    exact tracePoly_ne (Or.inr (Or.inl (by linear_combination hw1 / 2))) h1
  · rw [h] at hw1
    exact tracePoly_ne (Or.inr (Or.inr (by linear_combination hw1 / 2 - hs / 2))) h1

/-- The case `Re ζ = (√5 - 1)/4` of `false_of_isQRoot_pow_five`. -/
theorem false_of_re_eq [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a : V} {ζ : ℂ}
    (hpa : IsQRoot J p a ζ) (hζ : ζ.re = (s - 1) / 4) : False := by
  have hζ1 : ζ ≠ 1 := fun h => by
    rw [h, Complex.one_re] at hζ; linarith [s_lt]
  obtain ⟨x, ⟨q, hq, hqx⟩, y, ⟨q', hq', hqy⟩, hxy, hJxy⟩ :=
    OrderThree.exists_pair_inner_ne hG hGJ hp hpa hζ1
  have h1 : ‖⟪x, y⟫_ℂ‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖⟪J x, y⟫_ℂ‖ ^ 2 ≠ 0 := by positivity
  have hq0 : qangle J x y = ‖⟪x, y⟫_ℂ‖ ^ 2 + ‖⟪J x, y⟫_ℂ‖ ^ 2 := rfl
  by_cases hc1 : qangle J x y = 1
  · rcases line_mem hG hV hGJ hq hq' hqx hqy hζ hc1 with h | h
    · exact h2 h
    · exact h1 (by linarith)
  · have hc0 : qangle J x y ≠ 0 := by
      rw [hq0]; positivity
    exact mul_ne_zero h1 h2 (pair_weak hGJ hq hq' hqx hqy hζ hc0 hc1)

end OrderFive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

open OrderFive in
/-- **No reflections of order five** (in the proof of [Coh80, Proposition 4.1]). Let `G` be a
finite group of unitary maps commuting with `J` which acts primitively on `V` as a complex space,
with `dim_ℂ V > 2`. Then `G` contains no symplectic reflection of order `5`.

Replacing the reflection by its square if necessary, its eigenvalue `ζ` has
`Re ζ = (√5 - 1)/4`, and `OrderFive.false_of_re_eq` applies. -/
theorem false_of_isQRoot_pow_five [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    [Finite G] (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a : V} {ζ : ℂ}
    (hpa : IsQRoot J p a ζ) (hζ5 : ζ ^ 5 = 1) (hζ1 : ζ ≠ 1) : False := by
  have hs := s_sq
  have hn : ζ * conj ζ = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hpa.2.1]; simp
  have hP : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ5
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ1)
  have hw : (ζ + conj ζ) ^ 2 + (ζ + conj ζ) - 1 = 0 := by
    linear_combination (conj ζ) ^ 2 * hP -
      (ζ ^ 2 * (1 + ζ * conj ζ) + ζ * (1 + ζ * conj ζ) + conj ζ - (1 - ζ * conj ζ)) * hn
  rw [Complex.add_conj] at hw
  have hw' : (4 * ζ.re + 1) ^ 2 = s ^ 2 := by
    have := congrArg Complex.re hw
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.zero_re, sq,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      at this
    rw [hs]; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw' with h | h
  · exact false_of_re_eq hG hV hGJ hp hpa (by linarith)
  · -- use the square
    have hpp : IsQRoot J (p * p) a (ζ * ζ) := by
      rw [show (⇑(p * p) : V → V) = p ∘ p from LinearIsometryEquiv.coe_mul p p]
      exact hpa.comp hpa
    refine false_of_re_eq hG hV hGJ (G.mul_mem hp hp) hpp ?_
    have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have := Complex.sq_norm ζ; rw [hpa.2.1, Complex.normSq_apply] at this; nlinarith
    rw [Complex.mul_re]
    have hre : ζ.re = -(1 + s) / 4 := by linarith
    nlinarith [hre, h1]

/-- **Orders of symplectic reflections** (in the proof of [Coh80, Proposition 4.1], from
[Huffman 1975, Theorem 1]). Let `G` be a finite
group of unitary maps commuting with `J` which acts primitively on `V` as a complex space, with
`dim_ℂ V > 4`. Then every symplectic reflection in `G` has order `2` or `3`. -/
theorem orderOf_isSymplecticReflection_le_three [FiniteDimensional ℂ V]
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 4 < finrank ℂ V) (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {r : V ≃ₗᵢ[ℂ] V}
    (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r)) : 2 ≤ orderOf r ∧ orderOf r ≤ 3 := by
  obtain ⟨h2, h5⟩ := orderOf_isSymplecticReflection_le_five hG (by omega) hrG (hGJ r hrG) hr
  refine ⟨h2, ?_⟩
  obtain ⟨a, ha, ζ, hζ1, hζn, hra, hrJa, hfix⟩ :=
    exists_root_of_isSymplecticReflection (hGJ r hrG) hr
  have hq : IsQRoot J r a ζ := isQRoot_of_root ha hζn hra hrJa hfix
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  have hpow : ∀ k, ζ ^ k = 1 ↔ r ^ k = 1 := fun k => by
    constructor
    · intro h; have := hq.pow k; rw [h] at this; exact this.eq_one
    · intro h
      have e := (hq.pow k).apply_root
      rw [h] at e
      have : (ζ ^ k - 1) • a = 0 := by rw [sub_smul, ← e, one_smul]; simp
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right ha0)
  have hm : ζ ^ orderOf r = 1 := (hpow _).mpr (pow_orderOf_eq_one r)
  by_contra! h3
  interval_cases hk : orderOf r
  · -- order four
    have hζ2 : ζ ^ 2 ≠ 1 := fun h => by
      have := orderOf_dvd_of_pow_eq_one ((hpow 2).mp h)
      rw [hk] at this; norm_num at this
    have hsq : ζ ^ 2 = -1 := by
      have : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hm
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ2))
    have hre : ζ.re = 0 := by
      have h1 := congrArg Complex.re hsq
      have h2 := congrArg Complex.im hsq
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re,
        Complex.neg_im, Complex.one_im] at h1 h2
      nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im]
    exact false_of_isQRoot_re_eq_zero hG hV hGJ hrG hq hre
  · exact false_of_isQRoot_pow_five hG (by omega) hGJ hrG hq hm hζ1

end SymplecticReflectionGroup
