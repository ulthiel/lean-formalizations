/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.LineSystem
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Line systems from integral lattices

Let `O ⊆ ℂ` be a subring. An *integral lattice* over `O` is a subset `Λ ⊆ V` closed under
addition and under multiplication by `O`, such that `(u, v) ∈ O` for all `u, v ∈ Λ`. Its *roots*
are the vectors `v ∈ Λ` with `(v, v) = 2`. The reflection in a root `v` maps `u ∈ Λ` to
`u - (v, u) v ∈ Λ` and preserves norms. Hence the lines spanned by the roots form a star-closed
line system. If every positive real element of `O` is at least `1`, as for `ℤ`, `ℤ[i]`, `ℤ[λ]` and
`ℤ[ω]`, then distinct roots have distance at least `1`, and there are only finitely many roots.

This is how we construct the exceptional line systems of [LT, Chapter 7] without enumerating
their roots; compare the root systems over rings of definition in [LT, §8.8]. The lattices are
used in the classification of the `k`-systems and for the existence of the groups `W(L)` of the
exceptional line systems (`HigherRank`).

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An *integral lattice* over the subring `O ⊆ ℂ`: a subset of `V` closed under addition and
multiplication by elements of `O`, on which the inner product takes values in `O`. -/
structure IsIntegralLattice (O : Subring ℂ) (Λ : Set V) : Prop where
  add_mem : ∀ u ∈ Λ, ∀ v ∈ Λ, u + v ∈ Λ
  smul_mem : ∀ c ∈ O, ∀ v ∈ Λ, c • v ∈ Λ
  inner_mem : ∀ u ∈ Λ, ∀ v ∈ Λ, inner ℂ u v ∈ O

/-- The roots of a lattice: its vectors `v` with `(v, v) = 2`. -/
def latticeRoots (Λ : Set V) : Set V := {v | v ∈ Λ ∧ inner ℂ v v = (2 : ℂ)}

/-- The line system of a lattice: the lines spanned by its roots. -/
def latticeLines (Λ : Set V) : Set (Submodule ℂ V) := (fun v => ℂ ∙ v) '' latticeRoots Λ

variable {O : Subring ℂ} {Λ : Set V}

theorem IsIntegralLattice.sub_mem (hΛ : IsIntegralLattice O Λ) {u v : V} (hu : u ∈ Λ)
    (hv : v ∈ Λ) : u - v ∈ Λ := by
  rw [sub_eq_add_neg, show -v = (-1 : ℂ) • v by simp]
  exact hΛ.add_mem _ hu _ (hΛ.smul_mem _ (O.neg_mem O.one_mem) _ hv)

theorem isLineSystem_latticeLines : IsLineSystem (latticeLines Λ) := by
  rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  exact finrank_span_singleton hv0

variable [FiniteDimensional ℂ V]

/-- The lines spanned by the roots of an integral lattice form a star-closed line system. -/
theorem isStarClosed_latticeLines (hΛ : IsIntegralLattice O Λ) :
    IsStarClosed (latticeLines Λ) := by
  rintro _ ⟨v, ⟨hvΛ, hvv⟩, rfl⟩ _ ⟨u, ⟨huΛ, huu⟩, rfl⟩
  have hmap : (ℂ ∙ u).map (linMap (lineReflection (ℂ ∙ v))) =
      ℂ ∙ (lineReflection (ℂ ∙ v) u) := by
    rw [Submodule.map_span, Set.image_singleton, linMap_apply]
  rw [hmap]
  refine ⟨lineReflection (ℂ ∙ v) u, ⟨?_, ?_⟩, rfl⟩
  · rw [lineReflection_apply_of_inner_self_eq_two hvv]
    exact hΛ.sub_mem huΛ (hΛ.smul_mem _ (hΛ.inner_mem _ hvΛ _ huΛ) _ hvΛ)
  · rw [LinearIsometryEquiv.inner_map_map, huu]

/-- If every positive real element of `O` is at least `1`, an integral lattice over `O` has
only finitely many vectors of a given norm: distinct lattice vectors have distance at least `1`,
and these vectors lie in a compact ball. -/
theorem finite_of_inner_self_eq (hΛ : IsIntegralLattice O Λ)
    (hO : ∀ z ∈ O, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r) (c : ℝ) :
    {v | v ∈ Λ ∧ inner ℂ v v = (c : ℂ)}.Finite := by
  -- Distinct lattice vectors have distance at least `1`.
  have hsep : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → 1 ≤ ‖u - v‖ := by
    intro u huΛ v hvΛ huv
    have hmem := hΛ.inner_mem _ (hΛ.sub_mem huΛ hvΛ) _ (hΛ.sub_mem huΛ hvΛ)
    rw [inner_self_eq_norm_sq_to_K] at hmem
    have hpos : 0 < ‖u - v‖ ^ 2 := by
      have : u - v ≠ 0 := sub_ne_zero.mpr huv
      positivity
    have h1 := hO _ hmem (‖u - v‖ ^ 2) (by push_cast; rfl) hpos
    nlinarith [norm_nonneg (u - v)]
  -- The vectors lie in a closed ball.
  have hball : {v | v ∈ Λ ∧ inner ℂ v v = (c : ℂ)} ⊆ Metric.closedBall 0 (|c| + 1) := by
    rintro v ⟨-, hvv⟩
    have : ‖v‖ ^ 2 = c := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) v; rw [hvv] at h; simpa using h.symm
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg v, abs_nonneg c, le_abs_self c]
  obtain ⟨t, -, htfin, htcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : V) (|c| + 1)) (by norm_num : (0 : ℝ) < 1 / 2)
  have hcenter : ∀ v ∈ {v | v ∈ Λ ∧ inner ℂ v v = (c : ℂ)}, ∃ x ∈ t,
      v ∈ Metric.ball x (1 / 2) := fun v hv => by
    have := htcover (hball hv)
    simpa using this
  choose! g hgt hgv using hcenter
  refine Set.Finite.of_finite_image (f := g) (htfin.subset ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩; exact hgt v hv
  · intro u hu v hv huv
    by_contra hne
    have h1 := hsep u hu.1 v hv.1 hne
    have hu' := hgv u hu
    have hv' := hgv v hv
    rw [Metric.mem_ball] at hu' hv'
    rw [huv] at hu'
    have : ‖u - v‖ < 1 := by
      calc ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
        _ ≤ dist u (g v) + dist v (g v) := dist_triangle_right u v (g v)
        _ < 1 / 2 + 1 / 2 := add_lt_add hu' hv'
        _ = 1 := by norm_num
    linarith

/-- An integral lattice over a ring whose positive real elements are at least `1` has finitely
many roots. -/
theorem finite_latticeRoots (hΛ : IsIntegralLattice O Λ)
    (hO : ∀ z ∈ O, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r) : (latticeRoots Λ).Finite := by
  have := finite_of_inner_self_eq hΛ hO 2
  simpa [latticeRoots] using this

section KSystems

omit [FiniteDimensional ℂ V] in
/-- Scaling by `1/√2` turns vectors of norm `√2` into unit vectors spanning the same lines. -/
theorem scale_inv_sqrt_two :
    (∀ v : V, inner ℂ v v = (2 : ℂ) → ‖((√2 : ℝ) : ℂ)⁻¹ • v‖ = 1) ∧
    (∀ v : V, (ℂ ∙ ((√2 : ℝ) : ℂ)⁻¹ • v) = ℂ ∙ v) ∧
    (∀ a b : V, ‖inner ℂ (((√2 : ℝ) : ℂ)⁻¹ • a) (((√2 : ℝ) : ℂ)⁻¹ • b)‖ ^ 2 =
      ‖inner ℂ a b‖ ^ 2 / 4) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  refine ⟨fun v hv => ?_, fun v => ?_, fun a b => ?_⟩
  · have hv' : ‖v‖ ^ 2 = 2 := by
      have := congrArg Complex.re hv
      rw [inner_self_eq_norm_sq_to_K] at this
      simpa [← Complex.ofReal_pow] using this
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      show ‖v‖ = √2 by rw [← Real.sqrt_sq (norm_nonneg v), hv']]
    field_simp
  · exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simpa using hs0)) v
  · rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
    simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    field_simp
    rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, hs]; ring

/-- For vectors `a`, `b` of norm `√2`, the power of `r_a r_b` that is `1` is determined by
`|(a, b)|²` ([LT, Lemma 7.7], for roots of norm `√2`). -/
theorem lineReflection_mul_pow_of_inner_self_eq_two {a b : V} (ha : inner ℂ a a = (2 : ℂ))
    (hb : inner ℂ b b = (2 : ℂ)) :
    (‖inner ℂ a b‖ ^ 2 = 0 → (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 2 = 1) ∧
    (‖inner ℂ a b‖ ^ 2 = 1 → (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 3 = 1) ∧
    (‖inner ℂ a b‖ ^ 2 = 2 → (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 4 = 1) ∧
    (‖inner ℂ a b‖ ^ 2 = (3 + √5) / 2 ∨ ‖inner ℂ a b‖ ^ 2 = (3 - √5) / 2 →
      (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ 5 = 1) := by
  obtain ⟨hnorm, hspan, hinner⟩ := scale_inv_sqrt_two (V := V)
  have key := lineReflection_mul_pow_eq_one (hnorm a ha) (hnorm b hb)
  rw [hspan, hspan, hinner] at key
  refine ⟨fun h => key.1 (by simp [h]), fun h => key.2.1 (by rw [h]),
    fun h => key.2.2.1 (by rw [h]; norm_num), fun h => key.2.2.2 ?_⟩
  rcases h with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

/-- For vectors `a`, `b` of norm `√2`, the order of `r_a r_b` is `3`, `4` or `5` if `|(a, b)|²`
is `1`, `2` or `(3 ± √5)/2` ([LT, Lemma 7.7]). -/
theorem orderOf_lineReflection_mul_of_inner_self_eq_two {a b : V}
    (ha : inner ℂ a a = (2 : ℂ)) (hb : inner ℂ b b = (2 : ℂ)) :
    (‖inner ℂ a b‖ ^ 2 = 1 → orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 3) ∧
    (‖inner ℂ a b‖ ^ 2 = 2 → orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 4) ∧
    (‖inner ℂ a b‖ ^ 2 = (3 + √5) / 2 ∨ ‖inner ℂ a b‖ ^ 2 = (3 - √5) / 2 →
      orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 5) := by
  obtain ⟨hnorm, hspan, hinner⟩ := scale_inv_sqrt_two (V := V)
  have hpow := lineReflection_mul_pow_of_inner_self_eq_two ha hb
  have h77 := fun hfin => orderOf_lineReflection_mul (hnorm a ha) (hnorm b hb) hfin
  simp only [hspan, hinner] at h77
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact ((h77 (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hpow.2.1 h⟩)).2.1).mpr
      (by rw [h])
  · exact ((h77 (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, hpow.2.2.1 h⟩)).2.2.1).mpr
      (by rw [h]; norm_num)
  · refine ((h77 (isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, hpow.2.2.2 h⟩)).2.2.2).mpr ?_
    rcases h with h | h
    · left; rw [h]; ring
    · right; rw [h]; ring

omit [FiniteDimensional ℂ V] in
/-- Cauchy–Schwarz for vectors of norm `√r`: `|(a, b)|² ≤ r²`, with equality only if `a` and `b`
span the same line. -/
theorem norm_inner_sq_le_sq {r : ℝ} (hr : 0 < r) {a b : V} (ha : inner ℂ a a = (r : ℂ))
    (hb : inner ℂ b b = (r : ℂ)) :
    ‖inner ℂ a b‖ ^ 2 ≤ r ^ 2 ∧ (‖inner ℂ a b‖ ^ 2 = r ^ 2 → (ℂ ∙ a) = ℂ ∙ b) := by
  have hn : ∀ v : V, inner ℂ v v = (r : ℂ) → ‖v‖ ^ 2 = r := fun v hv => by
    have := congrArg Complex.re hv
    rw [inner_self_eq_norm_sq_to_K] at this
    simpa [← Complex.ofReal_pow] using this
  have ha' := hn a ha
  have hb' := hn b hb
  have hab : ‖a‖ * ‖b‖ = r := by
    rw [← Real.sqrt_sq (norm_nonneg a), ← Real.sqrt_sq (norm_nonneg b), ha', hb',
      ← Real.sqrt_mul hr.le, ← sq, Real.sqrt_sq hr.le]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) a b
  refine ⟨by nlinarith [norm_nonneg (inner ℂ a b)], fun h => ?_⟩
  have h2 : ‖inner ℂ a b‖ = ‖a‖ * ‖b‖ := by
    rw [hab]; nlinarith [norm_nonneg (inner ℂ a b)]
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hr.ne' (by exact_mod_cast ha.symm)
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hr.ne' (by exact_mod_cast hb.symm)
  obtain ⟨s, hs, rfl⟩ := (norm_inner_eq_norm_iff ha0 hb0).mp h2
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs) a).symm

omit [FiniteDimensional ℂ V] in
/-- Cauchy–Schwarz for vectors of norm `√2`: `|(a, b)|² ≤ 4`, with equality only if `a` and `b`
span the same line. -/
theorem norm_inner_sq_le_four {a b : V} (ha : inner ℂ a a = (2 : ℂ)) (hb : inner ℂ b b = (2 : ℂ)) :
    ‖inner ℂ a b‖ ^ 2 ≤ 4 ∧ (‖inner ℂ a b‖ ^ 2 = 4 → (ℂ ∙ a) = ℂ ∙ b) := by
  have := norm_inner_sq_le_sq (r := 2) (by norm_num) (a := a) (b := b) (by simpa using ha)
    (by simpa using hb)
  norm_num at this; exact this

/-- The line system of an integral lattice is a `k`-system as soon as, for all roots `a`, `b`,
some power `(r_a r_b)^m` with `0 < m ≤ k` is `1`, and `r_a r_b` has order `k` for some pair. -/
theorem isKSystem_latticeLines {O : Subring ℂ} {Λ : Set V} (hΛ : IsIntegralLattice O Λ) (k : ℕ)
    (hpow : ∀ a ∈ latticeRoots Λ, ∀ b ∈ latticeRoots Λ, ∃ m, 0 < m ∧ m ≤ k ∧
      (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ m = 1)
    (hex : ∃ a ∈ latticeRoots Λ, ∃ b ∈ latticeRoots Λ,
      orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = k) :
    IsKSystem k (latticeLines Λ) := by
  refine ⟨isLineSystem_latticeLines, isStarClosed_latticeLines hΛ, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨m, hm, hmk, hpm⟩ := hpow a ha b hb
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpm⟩, (orderOf_le_of_pow_eq_one hm hpm).trans hmk⟩
  · obtain ⟨a, ha, b, hb, h⟩ := hex
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩

/-- For roots `a`, `b` of an integral lattice, the possible values `0`, `1`, `4` of `|(a, b)|²`
give a power `(r_a r_b)^m = 1` with `0 < m ≤ 3`. -/
theorem exists_pow_eq_one_of_three {a b : V} (ha : inner ℂ a a = (2 : ℂ))
    (hb : inner ℂ b b = (2 : ℂ))
    (h : ‖inner ℂ a b‖ ^ 2 = 0 ∨ ‖inner ℂ a b‖ ^ 2 = 1 ∨ ‖inner ℂ a b‖ ^ 2 = 4) :
    ∃ m, 0 < m ∧ m ≤ 3 ∧ (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ m = 1 := by
  have key := lineReflection_mul_pow_of_inner_self_eq_two ha hb
  rcases h with h | h | h
  · exact ⟨2, by norm_num, by norm_num, key.1 h⟩
  · exact ⟨3, by norm_num, le_rfl, key.2.1 h⟩
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    rw [(norm_inner_sq_le_four ha hb).2 h, pow_one]
    exact mul_eq_one_iff_eq_inv.mpr (lineReflection_inv _).symm

/-- Over `ℤ`, the line system of an integral lattice is a `3`-system as soon as two roots have
inner product `±1`: the inner product of two roots is an integer of absolute value at most `2`. -/
theorem isKSystem_three_of_bot {Λ : Set V} (hΛ : IsIntegralLattice ⊥ Λ)
    (hex : ∃ a ∈ latticeRoots Λ, ∃ b ∈ latticeRoots Λ, ‖inner ℂ a b‖ ^ 2 = 1) :
    IsKSystem 3 (latticeLines Λ) := by
  refine isKSystem_latticeLines hΛ 3 ?_ ?_
  · rintro a ⟨haΛ, ha⟩ b ⟨hbΛ, hb⟩
    refine exists_pow_eq_one_of_three ha hb ?_
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp (hΛ.inner_mem _ haΛ _ hbΛ)
    have hle := (norm_inner_sq_le_four ha hb).1
    rw [← hn, Complex.norm_intCast] at hle ⊢
    have hle' : n ^ 2 ≤ 4 := by
      have : ((n : ℝ)) ^ 2 ≤ 4 := by simpa [sq_abs] using hle
      exact_mod_cast this
    have : -2 ≤ n ∧ n ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨h1, h2⟩ := this
    simp only [sq_abs]
    interval_cases n <;> norm_num
  · obtain ⟨a, ha, b, hb, h⟩ := hex
    exact ⟨a, ha, b, hb, (orderOf_lineReflection_mul_of_inner_self_eq_two ha.2 hb.2).1 h⟩

/-- For roots `a`, `b` of an integral lattice, the values `0`, `1`, `2`, `4` of `|(a, b)|²`
give a power `(r_a r_b)^m = 1` with `0 < m ≤ 4`. -/
theorem exists_pow_eq_one_of_four {a b : V} (ha : inner ℂ a a = (2 : ℂ))
    (hb : inner ℂ b b = (2 : ℂ))
    (h : ‖inner ℂ a b‖ ^ 2 = 0 ∨ ‖inner ℂ a b‖ ^ 2 = 1 ∨ ‖inner ℂ a b‖ ^ 2 = 2 ∨
      ‖inner ℂ a b‖ ^ 2 = 4) :
    ∃ m, 0 < m ∧ m ≤ 4 ∧ (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) ^ m = 1 := by
  have key := lineReflection_mul_pow_of_inner_self_eq_two ha hb
  rcases h with h | h | h | h
  · exact ⟨2, by norm_num, by norm_num, key.1 h⟩
  · exact ⟨3, by norm_num, by norm_num, key.2.1 h⟩
  · exact ⟨4, by norm_num, le_rfl, key.2.2.1 h⟩
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    rw [(norm_inner_sq_le_four ha hb).2 h, pow_one]
    exact mul_eq_one_iff_eq_inv.mpr (lineReflection_inv _).symm

end KSystems

section Constructions

/-- Positive real integers are at least `1`. -/
theorem one_le_of_mem_bot : ∀ z ∈ (⊥ : Subring ℂ), ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r := by
  rintro z hz r hrz hr
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hz
  have hrn : r = n := by exact_mod_cast hrz
  rw [hrn] at hr ⊢
  have : (0 : ℤ) < n := by exact_mod_cast hr
  exact_mod_cast this

theorem int_mem_bot (n : ℤ) : (n : ℂ) ∈ (⊥ : Subring ℂ) := Subring.mem_bot.mpr ⟨n, rfl⟩

theorem conj_mem_bot : ∀ z ∈ (⊥ : Subring ℂ), starRingEnd ℂ z ∈ (⊥ : Subring ℂ) := by
  rintro z hz
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hz
  rw [map_intCast]; exact int_mem_bot n

variable {ι : Type*} [Fintype ι]

/-- The lattice `D_n` over `O` with respect to `π ∈ O`: the combinations `∑ x i • e i` with
`x i ∈ O` and `∑ x i ∈ π O`. For `O = ℤ` and `π = 2` this is the lattice `D_n`; for
`O = ℤ[ω]` and `π = θ` it is the lattice of the line system `D_n^{(3)}`. -/
def dLattice (O : Subring ℂ) (π : ℂ) (e : ι → V) : Set V :=
  {v | ∃ x : ι → ℂ, (∀ i, x i ∈ O) ∧ (∃ c ∈ O, ∑ i, x i = π * c) ∧ v = ∑ i, x i • e i}

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_dLattice {O : Subring ℂ} (hconj : ∀ z ∈ O, starRingEnd ℂ z ∈ O)
    (π : ℂ) {e : ι → V} (he : Orthonormal ℂ e) : IsIntegralLattice O (dLattice O π e) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, ⟨c, hc, hxc⟩, rfl⟩ _ ⟨y, hy, ⟨d, hd, hyd⟩, rfl⟩
    refine ⟨x + y, fun i => O.add_mem (hx i) (hy i), ⟨c + d, O.add_mem hc hd, ?_⟩, ?_⟩
    · simp [Finset.sum_add_distrib, hxc, hyd, mul_add]
    · simp [add_smul, Finset.sum_add_distrib]
  · rintro a ha _ ⟨x, hx, ⟨c, hc, hxc⟩, rfl⟩
    refine ⟨a • x, fun i => O.mul_mem ha (hx i), ⟨a * c, O.mul_mem ha hc, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hxc]; ring
    · simp [Finset.smul_sum, smul_smul]
  · rintro _ ⟨x, hx, -, rfl⟩ _ ⟨y, hy, -, rfl⟩
    rw [he.inner_sum]
    exact Subring.sum_mem _ fun i _ => O.mul_mem (hconj _ (hx i)) (hy i)

/-- Gluing: the set `M + O h` of the vectors `m + c • h` with `m ∈ M` and `c ∈ O`. -/
def glue (O : Subring ℂ) (M : Set V) (h : V) : Set V := {v | ∃ m ∈ M, ∃ c ∈ O, v = m + c • h}

omit [FiniteDimensional ℂ V] in
/-- If `O` is closed under complex conjugation, `M` is an integral lattice over `O`, and
`(h, M)` and `(h, h)` lie in `O`, then `M + O h` is an integral lattice over `O`. -/
theorem isIntegralLattice_glue {O : Subring ℂ} (hconj : ∀ z ∈ O, starRingEnd ℂ z ∈ O)
    {M : Set V} (hM : IsIntegralLattice O M) {h : V} (hhM : ∀ m ∈ M, inner ℂ h m ∈ O)
    (hhh : inner ℂ h h ∈ O) : IsIntegralLattice O (glue O M h) := by
  have hmh : ∀ m ∈ M, inner ℂ m h ∈ O := fun m hm => by
    rw [← inner_conj_symm]; exact hconj _ (hhM m hm)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨m, hm, c, hc, rfl⟩ _ ⟨m', hm', c', hc', rfl⟩
    exact ⟨m + m', hM.add_mem _ hm _ hm', c + c', O.add_mem hc hc', by rw [add_smul]; abel⟩
  · rintro d hd _ ⟨m, hm, c, hc, rfl⟩
    exact ⟨d • m, hM.smul_mem _ hd _ hm, d * c, O.mul_mem hd hc, by rw [smul_add, smul_smul]⟩
  · rintro _ ⟨m, hm, c, hc, rfl⟩ _ ⟨m', hm', c', hc', rfl⟩
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    repeat
      first
        | exact hM.inner_mem _ hm _ hm' | exact hmh m hm | exact hhM m' hm' | exact hhh
        | exact hc' | exact hconj _ hc | apply O.add_mem | apply O.mul_mem

/-- The lattice `E_8` with respect to an orthonormal family `e₀, …, e₇`: the lattice `D_8`
glued with `z = ½ (e₀ + ⋯ + e₇)` ([LT, §7.6.1]). -/
noncomputable def e8Lattice (e : Fin 8 → V) : Set V :=
  glue ⊥ (dLattice ⊥ 2 e) (∑ i, (1 / 2 : ℂ) • e i)

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_e8Lattice {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsIntegralLattice ⊥ (e8Lattice e) := by
  refine isIntegralLattice_glue conj_mem_bot (isIntegralLattice_dLattice conj_mem_bot 2 he) ?_ ?_
  · rintro _ ⟨x, -, ⟨c, hc, hxc⟩, rfl⟩
    rw [he.inner_sum, ← Finset.mul_sum, hxc]
    convert hc using 1
    simp only [map_div₀, map_one, map_ofNat]; ring
  · rw [he.inner_sum]
    simp only [map_div₀, map_one, map_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    convert int_mem_bot 2 using 1
    norm_num

/-- The ring `ℤ[α] = {a + b α : a, b ∈ ℤ}` for a root `α` of `X² - p X - q`. -/
def quadraticInt (α : ℂ) (p q : ℤ) (hα : α ^ 2 = p * α + q) : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * α}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c + b * d * q, a * d + b * c + b * d * p, by
      push_cast; linear_combination (b * d : ℂ) * hα⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

section QuadraticInt

variable {α : ℂ} {p q : ℤ} {hα : α ^ 2 = p * α + q}

theorem int_mem_quadraticInt (n : ℤ) : (n : ℂ) ∈ quadraticInt α p q hα := ⟨n, 0, by simp⟩

theorem self_mem_quadraticInt : α ∈ quadraticInt α p q hα := ⟨0, 1, by simp⟩

/-- If `ᾱ = p - α`, then `ℤ[α]` is closed under complex conjugation. -/
theorem conj_mem_quadraticInt (hc : starRingEnd ℂ α = p - α) :
    ∀ z ∈ quadraticInt α p q hα, starRingEnd ℂ z ∈ quadraticInt α p q hα := by
  rintro _ ⟨a, b, rfl⟩
  exact ⟨a + b * p, -b, by simp only [map_add, map_mul, map_intCast, hc]; push_cast; ring⟩

/-- If `α` is not real, then positive real elements of `ℤ[α]` are at least `1`. -/
theorem one_le_of_mem_quadraticInt (him : α.im ≠ 0) :
    ∀ z ∈ quadraticInt α p q hα, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r := by
  rintro _ ⟨a, b, rfl⟩ r hr hpos
  have him' := congrArg Complex.im hr
  have hre := congrArg Complex.re hr
  simp at him' hre
  rcases him' with rfl | h
  · simp at hre
    rw [hre] at hpos ⊢
    have : (0 : ℤ) < a := by exact_mod_cast hpos
    exact_mod_cast this
  · exact absurd h him

end QuadraticInt

/-- The primitive cube root of unity `ω = ½ (-1 + i √3)`. -/
noncomputable def omega : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem omega_sq : omega ^ 2 = -1 - omega := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega, sq] <;> nlinarith

theorem conj_omega : starRingEnd ℂ omega = -1 - omega := by
  apply Complex.ext <;> simp [omega]
  ring

/-- The ring `ℤ[ω]` of Eisenstein integers. -/
noncomputable def eisenstein : Subring ℂ :=
  quadraticInt omega (-1) (-1) (by rw [omega_sq]; push_cast; ring)

theorem int_mem_eisenstein (n : ℤ) : (n : ℂ) ∈ eisenstein := int_mem_quadraticInt n

theorem conj_mem_eisenstein : ∀ z ∈ eisenstein, starRingEnd ℂ z ∈ eisenstein :=
  conj_mem_quadraticInt (by rw [conj_omega]; push_cast; ring)

/-- Positive real Eisenstein integers are at least `1`. -/
theorem one_le_of_mem_eisenstein :
    ∀ z ∈ eisenstein, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r :=
  one_le_of_mem_quadraticInt (by simp [omega])

/-- `θ = ω - ω² = 1 + 2ω = i √3`. -/
noncomputable def theta : ℂ := 1 + 2 * omega

theorem conj_theta : starRingEnd ℂ theta = -theta := by
  simp only [theta, map_add, map_one, map_mul, map_ofNat, conj_omega]; ring

theorem theta_mul_theta : theta * theta = -3 := by
  have h := omega_sq
  simp only [theta]; linear_combination 4 * h

theorem theta_ne_zero : theta ≠ 0 := by
  intro h; have := theta_mul_theta; rw [h] at this; norm_num at this

/-- [LT, §7.6.1] The lattice `K_6` over `ℤ[ω]` with respect to an orthonormal family
`e₀, …, e₅`: the lattice of `D_6^{(3)}` glued with `θ⁻¹ (e₀ + ⋯ + e₅)`. -/
noncomputable def k6Lattice (e : Fin 6 → V) : Set V :=
  glue eisenstein (dLattice eisenstein theta e) (∑ i, theta⁻¹ • e i)

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_k6Lattice {e : Fin 6 → V} (he : Orthonormal ℂ e) :
    IsIntegralLattice eisenstein (k6Lattice e) := by
  refine isIntegralLattice_glue conj_mem_eisenstein
    (isIntegralLattice_dLattice conj_mem_eisenstein theta he) ?_ ?_
  · rintro _ ⟨x, -, ⟨c, hc, hxc⟩, rfl⟩
    rw [he.inner_sum, ← Finset.mul_sum, hxc, map_inv₀, conj_theta]
    convert eisenstein.neg_mem hc using 1
    field_simp [theta_ne_zero]
  · rw [he.inner_sum]
    simp only [map_inv₀, conj_theta, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    convert int_mem_eisenstein 2 using 1
    rw [inv_neg, neg_mul, ← mul_inv, theta_mul_theta]
    norm_num

/-- The ring `ℤ[i]` of Gaussian integers. -/
noncomputable def gaussian : Subring ℂ := quadraticInt Complex.I 0 (-1) (by simp)

theorem int_mem_gaussian (n : ℤ) : (n : ℂ) ∈ gaussian := int_mem_quadraticInt n

theorem conj_mem_gaussian : ∀ z ∈ gaussian, starRingEnd ℂ z ∈ gaussian :=
  conj_mem_quadraticInt (by simp)

/-- Positive real Gaussian integers are at least `1`. -/
theorem one_le_of_mem_gaussian : ∀ z ∈ gaussian, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r :=
  one_le_of_mem_quadraticInt (by simp)

/-- [LT, §7.6.2] The lattice `O_4` over `ℤ[i]` with respect to an orthonormal family
`e₀, …, e₃`: the lattice of `B_4^{(4)}` (`π = 1 + i`) glued with `½ (1 + i) (e₀ + ⋯ + e₃)`. -/
noncomputable def o4Lattice (e : Fin 4 → V) : Set V :=
  glue gaussian (dLattice gaussian (1 + Complex.I) e) (∑ i, ((1 + Complex.I) / 2) • e i)

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_o4Lattice {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    IsIntegralLattice gaussian (o4Lattice e) := by
  have hconj : starRingEnd ℂ ((1 + Complex.I) / 2) = (1 - Complex.I) / 2 := by
    simp [map_div₀, Complex.conj_I, sub_eq_add_neg, map_ofNat]
  refine isIntegralLattice_glue conj_mem_gaussian
    (isIntegralLattice_dLattice conj_mem_gaussian _ he) ?_ ?_
  · rintro _ ⟨x, -, ⟨c, hc, hxc⟩, rfl⟩
    rw [he.inner_sum, ← Finset.mul_sum, hxc, hconj]
    convert hc using 1
    linear_combination (-c / 2) * Complex.I_sq
  · rw [he.inner_sum]
    simp only [hconj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    convert int_mem_gaussian 2 using 1
    push_cast
    linear_combination (-1 : ℂ) * Complex.I_sq

/-- `λ = -½ (1 + i √7)`, a root of `X² + X + 2` [LT, §7.6.2]. -/
noncomputable def lam : ℂ := ⟨-1 / 2, -√7 / 2⟩

theorem lam_sq : lam ^ 2 = -lam - 2 := by
  have h7 : √7 * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [lam, sq] <;> nlinarith

theorem conj_lam : starRingEnd ℂ lam = -1 - lam := by
  apply Complex.ext <;> simp [lam]
  ring

theorem lam_mul_conj : lam * (-1 - lam) = 2 := by linear_combination (-1 : ℂ) * lam_sq

/-- The ring `ℤ[λ]`. -/
noncomputable def lamRing : Subring ℂ :=
  quadraticInt lam (-1) (-2) (by rw [lam_sq]; push_cast; ring)

theorem int_mem_lamRing (n : ℤ) : (n : ℂ) ∈ lamRing := int_mem_quadraticInt n

theorem lam_mem_lamRing : lam ∈ lamRing := self_mem_quadraticInt

theorem conj_mem_lamRing : ∀ z ∈ lamRing, starRingEnd ℂ z ∈ lamRing :=
  conj_mem_quadraticInt (by rw [conj_lam]; push_cast; ring)

/-- Positive real elements of `ℤ[λ]` are at least `1`. -/
theorem one_le_of_mem_lamRing : ∀ z ∈ lamRing, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r :=
  one_le_of_mem_quadraticInt (by simp [lam])

/-- `μ = λ` or `μ = λ̄`: a root of `X² + X + 2` in `ℤ[λ]` with `μ̄ = -1 - μ`. -/
structure IsLamRoot (μ : ℂ) : Prop where
  sq : μ ^ 2 = -μ - 2
  conj : starRingEnd ℂ μ = -1 - μ
  mem : μ ∈ lamRing

theorem isLamRoot_lam : IsLamRoot lam := ⟨lam_sq, conj_lam, lam_mem_lamRing⟩

theorem isLamRoot_conj_lam : IsLamRoot (starRingEnd ℂ lam) := by
  refine ⟨?_, ?_, conj_mem_lamRing _ lam_mem_lamRing⟩
  · rw [conj_lam]; linear_combination lam_sq
  · rw [Complex.conj_conj, conj_lam]; ring

theorem IsLamRoot.mul_conj {μ : ℂ} (h : IsLamRoot μ) : μ * (-1 - μ) = 2 := by
  linear_combination (-1 : ℂ) * h.sq

theorem IsLamRoot.ne_zero {μ : ℂ} (h : IsLamRoot μ) : μ ≠ 0 := by
  intro h0; have := h.mul_conj; rw [h0] at this; norm_num at this

theorem IsLamRoot.conj_ne_zero {μ : ℂ} (h : IsLamRoot μ) : -1 - μ ≠ 0 := by
  intro h0; have := h.mul_conj; rw [h0] at this; norm_num at this

omit [FiniteDimensional ℂ V] in
/-- Multiplying an orthonormal family by a scalar of absolute value `1` keeps it orthonormal. -/
theorem orthonormal_const_smul {ι : Type*} {e : ι → V} (he : Orthonormal ℂ e) {c : ℂ}
    (hc : starRingEnd ℂ c * c = 1) : Orthonormal ℂ fun i => c • e i := by
  classical
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  rw [inner_smul_left, inner_smul_right, he i j, ← mul_assoc, hc, one_mul]

/-- [LT, §7.6.2] The lattice `J_3^{(4)}` over `ℤ[λ]` with respect to an orthonormal family
`e₀, e₁, e₂`: the lattice of `D_3` with respect to the orthonormal family `(μ² / 2) e_h` and
`π = μ̄`, glued with the root `½ (μ e₀ + μ e₁ + 2 e₂)`, for `μ = λ` (and its conjugate for
`μ = λ̄`). -/
noncomputable def j3Lattice (μ : ℂ) (e : Fin 3 → V) : Set V :=
  glue lamRing (dLattice lamRing (-1 - μ) fun i => (μ ^ 2 / 2) • e i)
    ((μ / 2) • e 0 + (μ / 2) • e 1 + e 2)

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_j3Lattice {μ : ℂ} (hL : IsLamRoot μ) {e : Fin 3 → V}
    (he : Orthonormal ℂ e) : IsIntegralLattice lamRing (j3Lattice μ e) := by
  have hμ := hL.conj_ne_zero
  have hl := hL.ne_zero
  have hlm := hL.mul_conj
  -- `λ² / 2 = λ / λ̄` has absolute value `1`.
  have hc : starRingEnd ℂ (μ ^ 2 / 2) * (μ ^ 2 / 2) = 1 := by
    simp only [map_div₀, map_pow, hL.conj, map_ofNat]
    rw [div_mul_div_comm, ← mul_pow, mul_comm (-1 - μ), hlm]; norm_num
  have he' := orthonormal_const_smul he hc
  -- The glue vector in the coordinates of `e'`.
  have hh : (μ / 2) • e 0 + (μ / 2) • e 1 + e 2 =
      ∑ i, ![(-1 - μ) / 2, (-1 - μ) / 2, (-1 - μ) / μ] i • (μ ^ 2 / 2) • e i := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, smul_smul]
    congr 2
    · congr 1; field_simp; linear_combination hL.sq
    · congr 1; field_simp; linear_combination hL.sq
    · rw [show (-1 - μ) / μ * (μ ^ 2 / 2) = 1 by field_simp; linear_combination hlm, one_smul]
  refine isIntegralLattice_glue conj_mem_lamRing
    (isIntegralLattice_dLattice conj_mem_lamRing _ he') ?_ ?_
  · rintro _ ⟨x, hx, ⟨c, hc, hxc⟩, rfl⟩
    rw [hh, he'.inner_sum, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_div₀, map_sub, map_neg, map_one, hL.conj, map_ofNat]
    rw [Fin.sum_univ_three] at hxc
    -- The inner product is `c - (λ + 1) x₂`.
    convert lamRing.sub_mem hc (lamRing.mul_mem (lamRing.add_mem hL.mem lamRing.one_mem)
      (hx 2)) using 1
    field_simp
    linear_combination (-μ - μ ^ 2) * hxc + ((μ + 1) * c - x 2) * hL.sq
  · rw [hh, he'.inner_sum, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_div₀, map_sub, map_neg, map_one, hL.conj, map_ofNat]
    convert int_mem_lamRing 2 using 1
    field_simp
    linear_combination (-2 * μ) * hL.sq

/-- The sublattice of the vectors of `Λ` orthogonal to every vector of `S`. -/
def orthLattice (Λ S : Set V) : Set V := {v | v ∈ Λ ∧ ∀ s ∈ S, inner ℂ s v = 0}

omit [FiniteDimensional ℂ V] in
theorem IsIntegralLattice.orthLattice {O : Subring ℂ} {Λ : Set V} (hΛ : IsIntegralLattice O Λ)
    (S : Set V) : IsIntegralLattice O (orthLattice Λ S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩
    exact ⟨hΛ.add_mem _ hu _ hv, fun s hs => by rw [inner_add_right, hu' s hs, hv' s hs, add_zero]⟩
  · rintro c hc v ⟨hv, hv'⟩
    exact ⟨hΛ.smul_mem _ hc _ hv, fun s hs => by rw [inner_smul_right, hv' s hs, mul_zero]⟩
  · rintro u ⟨hu, -⟩ v ⟨hv, -⟩
    exact hΛ.inner_mem _ hu _ hv

omit [FiniteDimensional ℂ V] in
/-- The line system of `orthLattice Λ S` consists of the lines of `Λ` orthogonal to `S`. -/
theorem latticeLines_orthLattice (Λ S : Set V) :
    latticeLines (orthLattice Λ S) = {ℓ | ℓ ∈ latticeLines Λ ∧ ∀ s ∈ S, ℓ ≤ (ℂ ∙ s)ᗮ} := by
  ext ℓ
  constructor
  · rintro ⟨v, ⟨⟨hv, hvS⟩, hvv⟩, rfl⟩
    refine ⟨⟨v, ⟨hv, hvv⟩, rfl⟩, fun s hs => ?_⟩
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hvS s hs
  · rintro ⟨⟨v, ⟨hv, hvv⟩, rfl⟩, hS⟩
    refine ⟨v, ⟨⟨hv, fun s hs => ?_⟩, hvv⟩, rfl⟩
    have := hS s hs
    rw [Submodule.span_singleton_le_iff_mem,
      Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact this

/-- [LT, §7.6.1] The lattice `E_7`: the vectors of `E_8` orthogonal to the root
`z = ½ (e₀ + ⋯ + e₇)`. -/
noncomputable def e7Lattice (e : Fin 8 → V) : Set V :=
  orthLattice (e8Lattice e) {∑ i, (1 / 2 : ℂ) • e i}

/-- [LT, §7.6.1] The lattice `E_6`: the vectors of `E_8` orthogonal to the star with roots
`e₀ - e₁`, `e₁ - e₂` and `e₀ - e₂`. -/
noncomputable def e6Lattice (e : Fin 8 → V) : Set V :=
  orthLattice (e8Lattice e) {e 0 - e 1, e 1 - e 2}

/-- [LT, §7.6.1] The line system `E_8` of the roots of the lattice `E_8` is star-closed and
finite. -/
theorem e8Lines_spec {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (e8Lattice e)) ∧ IsStarClosed (latticeLines (e8Lattice e)) ∧
      (latticeRoots (e8Lattice e)).Finite :=
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines (isIntegralLattice_e8Lattice he),
    finite_latticeRoots (isIntegralLattice_e8Lattice he) one_le_of_mem_bot⟩

/-- [LT, §7.6.1] The line system `E_7`, the lines of `E_8` orthogonal to `z`, is star-closed and
finite. -/
theorem e7Lines_spec {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (e7Lattice e)) ∧ IsStarClosed (latticeLines (e7Lattice e)) ∧
      (latticeRoots (e7Lattice e)).Finite :=
  have h := (isIntegralLattice_e8Lattice he).orthLattice {∑ i, (1 / 2 : ℂ) • e i}
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines h, finite_latticeRoots h one_le_of_mem_bot⟩

/-- [LT, §7.6.1] The line system `E_6`, the lines of `E_8` orthogonal to a star, is star-closed
and finite. -/
theorem e6Lines_spec {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (e6Lattice e)) ∧ IsStarClosed (latticeLines (e6Lattice e)) ∧
      (latticeRoots (e6Lattice e)).Finite :=
  have h := (isIntegralLattice_e8Lattice he).orthLattice {e 0 - e 1, e 1 - e 2}
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines h, finite_latticeRoots h one_le_of_mem_bot⟩

/-- [LT, §7.6.1] The lattice `K_5`: the vectors of `K_6` orthogonal to the root
`θ⁻¹ (e₀ + ⋯ + e₅)`. -/
noncomputable def k5Lattice (e : Fin 6 → V) : Set V :=
  orthLattice (k6Lattice e) {∑ i, theta⁻¹ • e i}

/-- [LT, §7.6.1] The line system `K_6` of the roots of the lattice `K_6` is star-closed and
finite. -/
theorem k6Lines_spec {e : Fin 6 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (k6Lattice e)) ∧ IsStarClosed (latticeLines (k6Lattice e)) ∧
      (latticeRoots (k6Lattice e)).Finite :=
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines (isIntegralLattice_k6Lattice he),
    finite_latticeRoots (isIntegralLattice_k6Lattice he) one_le_of_mem_eisenstein⟩

/-- [LT, §7.6.1] The line system `K_5`, the lines of `K_6` orthogonal to `θ⁻¹ (e₀ + ⋯ + e₅)`,
is star-closed and finite. -/
theorem k5Lines_spec {e : Fin 6 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (k5Lattice e)) ∧ IsStarClosed (latticeLines (k5Lattice e)) ∧
      (latticeRoots (k5Lattice e)).Finite :=
  have h := (isIntegralLattice_k6Lattice he).orthLattice {∑ i, theta⁻¹ • e i}
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines h,
    finite_latticeRoots h one_le_of_mem_eisenstein⟩

/-- [LT, §7.6.2] The line system `O_4` of the roots of the lattice `O_4` is star-closed and
finite. -/
theorem o4Lines_spec {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (o4Lattice e)) ∧ IsStarClosed (latticeLines (o4Lattice e)) ∧
      (latticeRoots (o4Lattice e)).Finite :=
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines (isIntegralLattice_o4Lattice he),
    finite_latticeRoots (isIntegralLattice_o4Lattice he) one_le_of_mem_gaussian⟩

/-- [LT, §7.6.2] The line system `J_3^{(4)}` of the roots of the lattice `J_3^{(4)}` is
star-closed and finite. -/
theorem j3Lines_spec {μ : ℂ} (hL : IsLamRoot μ) {e : Fin 3 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (j3Lattice μ e)) ∧ IsStarClosed (latticeLines (j3Lattice μ e)) ∧
      (latticeRoots (j3Lattice μ e)).Finite :=
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines (isIntegralLattice_j3Lattice hL he),
    finite_latticeRoots (isIntegralLattice_j3Lattice hL he) one_le_of_mem_lamRing⟩

/-- The star-closure of a set `X` of lines of an integral lattice with finitely many roots is a
finite star-closed line system containing `X`. -/
theorem starClosure_latticeLines_spec {O : Subring ℂ} {Λ : Set V} (hΛ : IsIntegralLattice O Λ)
    (hO : ∀ z ∈ O, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r) {X : Set (Submodule ℂ V)}
    (hX : X ⊆ latticeLines Λ) :
    IsLineSystem (starClosure (latticeLines Λ) X) ∧ IsStarClosed (starClosure (latticeLines Λ) X) ∧
      (starClosure (latticeLines Λ) X).Finite ∧ X ⊆ starClosure (latticeLines Λ) X := by
  have hsub := starClosure_subset_of subset_rfl (isStarClosed_latticeLines hΛ) hX
  exact ⟨fun ℓ hℓ => isLineSystem_latticeLines ℓ (hsub hℓ), isStarClosed_starClosure,
    ((finite_latticeRoots hΛ hO).image _).subset hsub, subset_starClosure⟩

theorem eq_of_pow_four_eq_one {ζ : ℂ} (h : ζ ^ 4 = 1) :
    ζ = 1 ∨ ζ = -1 ∨ ζ = Complex.I ∨ ζ = -Complex.I := by
  have : (ζ - 1) * (ζ + 1) * (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
    linear_combination h + (1 - ζ ^ 2) * Complex.I_sq
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at this
  tauto

omit [FiniteDimensional ℂ V] in
/-- The lines of `D_4^{(4)}` are lines of `O_4`. -/
theorem dLines_four_subset_o4 {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    dLines e 4 ⊆ latticeLines (o4Lattice e) := by
  rintro _ ⟨h, j, hhj, ζ, hζ, rfl⟩
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  -- `ζ` is a Gaussian integer of absolute value `1`, and `1 - ζ ∈ (1 + i) ℤ[i]`.
  have hζO : ζ ∈ gaussian ∧ starRingEnd ℂ ζ * ζ = 1 ∧
      ∃ c ∈ gaussian, 1 + -ζ = (1 + Complex.I) * c := by
    have hI : Complex.I ∈ gaussian := self_mem_quadraticInt
    rcases eq_of_pow_four_eq_one hζ with rfl | rfl | rfl | rfl
    · exact ⟨gaussian.one_mem, by simp, 0, gaussian.zero_mem, by ring⟩
    · exact ⟨gaussian.neg_mem gaussian.one_mem, by simp,
        1 - Complex.I, gaussian.sub_mem gaussian.one_mem hI,
        by linear_combination Complex.I_sq⟩
    · exact ⟨hI, by simp [Complex.conj_I], -Complex.I, gaussian.neg_mem hI,
        by linear_combination Complex.I_sq⟩
    · exact ⟨gaussian.neg_mem hI, by simp [Complex.conj_I], 1, gaussian.one_mem, by ring⟩
  obtain ⟨hζO, hζn, c, hc, hcζ⟩ := hζO
  refine ⟨e h - ζ • e j, ⟨⟨e h - ζ • e j, ⟨Pi.single h 1 + Pi.single j (-ζ), fun i => ?_,
    ⟨c, hc, ?_⟩, ?_⟩, 0, gaussian.zero_mem, by simp⟩, ?_⟩, rfl⟩
  · refine gaussian.add_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs
    exacts [gaussian.one_mem, gaussian.zero_mem, gaussian.neg_mem hζO, gaussian.zero_mem]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    exact hcζ
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_smul, neg_smul,
      sub_eq_add_neg]
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee,
      hhj, hhj.symm, ↓reduceIte]
    linear_combination hζn

omit [FiniteDimensional ℂ V] in
/-- The line spanned by `e₀ + ⋯ + e₃` is a line of `O_4`. -/
theorem span_sum_mem_o4 {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    (ℂ ∙ ∑ i, e i) ∈ latticeLines (o4Lattice e) := by
  have hne : (1 + Complex.I) / 2 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  refine ⟨∑ i, ((1 + Complex.I) / 2) • e i, ⟨⟨0, ⟨0, fun _ => gaussian.zero_mem,
    ⟨0, gaussian.zero_mem, by simp⟩, by simp⟩, 1, gaussian.one_mem, by simp⟩, ?_⟩, ?_⟩
  · rw [he.inner_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_div₀,
      map_add, map_one, Complex.conj_I, map_ofNat]
    linear_combination (-1 : ℂ) * Complex.I_sq
  · simp only [← Finset.smul_sum]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hne) _

omit [FiniteDimensional ℂ V] in
/-- The coordinate lines are lines of `O_4`. -/
theorem span_mem_o4 {e : Fin 4 → V} (he : Orthonormal ℂ e) (i : Fin 4) :
    (ℂ ∙ e i) ∈ latticeLines (o4Lattice e) := by
  have hne : 1 + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  refine ⟨(1 + Complex.I) • e i, ⟨⟨(1 + Complex.I) • e i, ⟨Pi.single i (1 + Complex.I),
    fun k => ?_, ⟨1, gaussian.one_mem, ?_⟩, ?_⟩, 0, gaussian.zero_mem, by simp⟩, ?_⟩, ?_⟩
  · simp only [Pi.single_apply]
    split_ifs
    · exact gaussian.add_mem gaussian.one_mem self_mem_quadraticInt
    · exact gaussian.zero_mem
  · simp [Finset.sum_pi_single']
  · simp [Pi.single_apply, ite_smul]
  · have hii : inner ℂ (e i) (e i) = 1 := by rw [orthonormal_iff_ite.mp he i i]; simp
    rw [inner_smul_left, inner_smul_right, hii]
    simp only [mul_one, map_add, map_one, Complex.conj_I]
    linear_combination (-1 : ℂ) * Complex.I_sq
  · exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hne) _

/-- [LT, §7.6.2] The line system `F_4`: the star-closure in `O_4` of the lines of `B_4^{(2)}`
(the lines of `D_4^{(2)}` and the coordinate lines) and the line spanned by `e₀ + ⋯ + e₃`. -/
noncomputable def f4Lines (e : Fin 4 → V) : Set (Submodule ℂ V) :=
  starClosure (latticeLines (o4Lattice e))
    (dLines e 2 ∪ Set.range (fun i => ℂ ∙ e i) ∪ {ℂ ∙ ∑ i, e i})

/-- [LT, §7.6.2] The line system `N_4`: the star-closure in `O_4` of the lines of `D_4^{(4)}`
and the line spanned by `e₀ + ⋯ + e₃`. -/
noncomputable def n4Lines (e : Fin 4 → V) : Set (Submodule ℂ V) :=
  starClosure (latticeLines (o4Lattice e)) (dLines e 4 ∪ {ℂ ∙ ∑ i, e i})

/-- [LT, §7.6.2] `F_4` is a finite star-closed line system containing `B_4^{(2)}` and the line
spanned by `e₀ + ⋯ + e₃`. -/
theorem f4Lines_spec {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (f4Lines e) ∧ IsStarClosed (f4Lines e) ∧ (f4Lines e).Finite ∧
      dLines e 2 ∪ Set.range (fun i => ℂ ∙ e i) ∪ {ℂ ∙ ∑ i, e i} ⊆ f4Lines e := by
  refine starClosure_latticeLines_spec (isIntegralLattice_o4Lattice he) one_le_of_mem_gaussian ?_
  rintro ℓ ((hℓ | ⟨i, rfl⟩) | rfl)
  · obtain ⟨h, j, hhj, ζ, hζ, rfl⟩ := hℓ
    exact dLines_four_subset_o4 he ⟨h, j, hhj, ζ, by rw [show 4 = 2 * 2 by rfl, pow_mul, hζ,
      one_pow], rfl⟩
  · exact span_mem_o4 he i
  · exact span_sum_mem_o4 he

/-- [LT, §7.6.2] `N_4` is a finite star-closed line system containing `D_4^{(4)}` and the line
spanned by `e₀ + ⋯ + e₃`. -/
theorem n4Lines_spec {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (n4Lines e) ∧ IsStarClosed (n4Lines e) ∧ (n4Lines e).Finite ∧
      dLines e 4 ∪ {ℂ ∙ ∑ i, e i} ⊆ n4Lines e := by
  refine starClosure_latticeLines_spec (isIntegralLattice_o4Lattice he) one_le_of_mem_gaussian ?_
  rintro ℓ (hℓ | rfl)
  · exact dLines_four_subset_o4 he hℓ
  · exact span_sum_mem_o4 he

/-- The golden ratio `τ = ½ (1 + √5)`. -/
noncomputable def tau : ℂ := ((1 + √5) / 2 : ℝ)

theorem tau_sq : tau ^ 2 = tau + 1 := by
  have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  simp only [tau]
  push_cast
  linear_combination (1 / 4 : ℂ) * h5

theorem conj_tau : starRingEnd ℂ tau = tau := Complex.conj_ofReal _

/-- `1, τ` are linearly independent over `ℤ`, since `√5` is irrational. -/
theorem eq_of_add_mul_tau {A B C D : ℤ} (h : (A : ℂ) + B * tau = C + D * tau) : A = C ∧ B = D := by
  have h5 : Irrational √5 := by simpa using Nat.prime_five.irrational_sqrt
  have hr : (A : ℝ) + B * ((1 + √5) / 2) = C + D * ((1 + √5) / 2) := by
    have := congrArg Complex.re h
    simpa [tau] using this
  have hBD : B = D := by
    by_contra hne
    have hne' : ((B - D : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    apply h5
    refine ⟨2 * (C - A) / (B - D) - 1, ?_⟩
    push_cast at hne' ⊢
    field_simp
    linear_combination (-2) * hr
  subst hBD
  refine ⟨?_, rfl⟩
  have : (A : ℝ) = C := by linarith
  exact_mod_cast this

/-- The ring `ℤ[τ]`. -/
noncomputable def tauRing : Subring ℂ := quadraticInt tau 1 1 (by rw [tau_sq]; push_cast; ring)

theorem tau_mem_tauRing : tau ∈ tauRing := self_mem_quadraticInt

theorem int_mem_tauRing (n : ℤ) : (n : ℂ) ∈ tauRing := int_mem_quadraticInt n

theorem conj_mem_tauRing : ∀ z ∈ tauRing, starRingEnd ℂ z ∈ tauRing := by
  rintro _ ⟨a, b, rfl⟩
  exact ⟨a, b, by simp [conj_tau]⟩

omit [FiniteDimensional ℂ V] in
/-- `ℤ[τ]` is dense in `ℝ`, so `finite_latticeRoots` does not apply. Instead: a set of vectors of
norm `2` whose coordinates with respect to an orthonormal family lie in `½ ℤ[τ]` is finite.
Writing `2 c_i = a_i + b_i τ`, the equation `∑ (a_i + b_i τ)² = 8` gives `∑ (a_i² + b_i²) = 8`
by comparing coefficients, so `|a_i|, |b_i| ≤ 2`. -/
theorem finite_of_coord_mem_tauRing {ι : Type*} [Fintype ι] {e : ι → V} (he : Orthonormal ℂ e)
    {R : Set V}
    (hR : ∀ v ∈ R, inner ℂ v v = 2 ∧ ∃ c : ι → ℂ, (∀ i, 2 * c i ∈ tauRing) ∧ v = ∑ i, c i • e i) :
    R.Finite := by
  classical
  let f : (ι → ℤ × ℤ) → V := fun ab => ∑ i, ((((ab i).1 : ℂ) + (ab i).2 * tau) / 2) • e i
  let box : Set (ℤ × ℤ) := Set.Icc (-2) 2 ×ˢ Set.Icc (-2) 2
  have hbox : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine ((Set.Finite.pi (t := fun _ : ι => box) fun _ => hbox).image f).subset ?_
  intro v hv
  obtain ⟨hvv, c, hc, rfl⟩ := hR v hv
  choose a b hab using hc
  have hci : ∀ i, c i = ((a i : ℂ) + b i * tau) / 2 := fun i => by linear_combination (hab i) / 2
  refine ⟨fun i => (a i, b i), ?_, by simp only [f, hci]⟩
  rw [he.inner_sum] at hvv
  have key : ∀ i, starRingEnd ℂ (c i) * c i =
      (((a i : ℂ) ^ 2 + (b i : ℂ) ^ 2) + (2 * a i * b i + (b i : ℂ) ^ 2) * tau) / 4 := fun i => by
    rw [hci]
    simp only [map_div₀, map_add, map_mul, map_intCast, conj_tau, map_ofNat]
    linear_combination ((b i : ℂ) ^ 2 / 4) * tau_sq
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hvv
  have hexp : (((∑ i, (a i ^ 2 + b i ^ 2) : ℤ) : ℂ) + ((∑ i, (2 * a i * b i + b i ^ 2) : ℤ) : ℂ) *
      tau) = ((8 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * tau := by
    push_cast
    linear_combination 4 * hvv
  obtain ⟨hA, -⟩ := eq_of_add_mul_tau hexp
  intro i _
  have hi : a i ^ 2 + b i ^ 2 ≤ 8 := by
    rw [← hA]
    exact Finset.single_le_sum (f := fun j => a j ^ 2 + b j ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  simp only [box, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (a i), sq_nonneg (b i)]

/-- [LT, §7.6.3] The lattice `H_4` over `ℤ[τ]` with respect to an orthonormal family
`e₀, …, e₃`: the lattice of `D_4` over `ℤ[τ]` (`π = 2`) glued with `½ (-1, 1, √5, -1)`, where
`√5 = 2τ - 1`. -/
noncomputable def h4Lattice (e : Fin 4 → V) : Set V :=
  glue tauRing (dLattice tauRing 2 e) (∑ i, ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i • e i)

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_h4Lattice {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    IsIntegralLattice tauRing (h4Lattice e) := by
  refine isIntegralLattice_glue conj_mem_tauRing
    (isIntegralLattice_dLattice conj_mem_tauRing _ he) ?_ ?_
  · rintro _ ⟨x, hx, ⟨c, hc, hxc⟩, rfl⟩
    rw [he.inner_sum, Fin.sum_univ_four]
    rw [Fin.sum_univ_four] at hxc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_sub, conj_tau,
      map_ofNat]
    -- The inner product is `c - x₀ - x₃ + (τ - 1) x₂`.
    convert tauRing.add_mem (tauRing.sub_mem (tauRing.sub_mem hc (hx 0)) (hx 3))
      (tauRing.mul_mem (tauRing.sub_mem tau_mem_tauRing tauRing.one_mem) (hx 2)) using 1
    linear_combination (1 / 2 : ℂ) * hxc
  · rw [he.inner_sum, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_sub, conj_tau,
      map_ofNat]
    convert int_mem_tauRing 2 using 1
    push_cast
    linear_combination tau_sq

omit [FiniteDimensional ℂ V] in
theorem finite_latticeRoots_h4Lattice {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    (latticeRoots (h4Lattice e)).Finite := by
  refine finite_of_coord_mem_tauRing he ?_
  rintro _ ⟨⟨_, ⟨x, hx, -, rfl⟩, c, hc, rfl⟩, hvv⟩
  refine ⟨hvv, fun i => x i + c * ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i, fun i => ?_, ?_⟩
  · rw [mul_add, ← mul_assoc, mul_comm 2 c, mul_assoc]
    refine tauRing.add_mem (tauRing.mul_mem (int_mem_tauRing 2) (hx i)) (tauRing.mul_mem hc ?_)
    fin_cases i
    · convert tauRing.neg_mem tauRing.one_mem using 1; norm_num
    · convert tauRing.one_mem using 1; norm_num
    · convert tauRing.sub_mem (tauRing.mul_mem (int_mem_tauRing 2) tau_mem_tauRing)
        tauRing.one_mem using 1
      simp; ring
    · convert tauRing.neg_mem tauRing.one_mem using 1; norm_num
  · simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

/-- [LT, §7.6.3] The line system `H_4` of the roots of the lattice `H_4` is star-closed and
finite. -/
theorem h4Lines_spec {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (h4Lattice e)) ∧ IsStarClosed (latticeLines (h4Lattice e)) ∧
      (latticeRoots (h4Lattice e)).Finite :=
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines (isIntegralLattice_h4Lattice he),
    finite_latticeRoots_h4Lattice he⟩

/-- [LT, §7.6.3] The lattice `H_3`: the vectors of `H_4` orthogonal to the root `e₀ + e₁`. -/
noncomputable def h3Lattice (e : Fin 4 → V) : Set V := orthLattice (h4Lattice e) {e 0 + e 1}

/-- [LT, §7.6.3] The line system `H_3`, the lines of `H_4` orthogonal to `e₀ + e₁`, is
star-closed and finite. -/
theorem h3Lines_spec {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (h3Lattice e)) ∧ IsStarClosed (latticeLines (h3Lattice e)) ∧
      (latticeRoots (h3Lattice e)).Finite :=
  ⟨isLineSystem_latticeLines,
    isStarClosed_latticeLines ((isIntegralLattice_h4Lattice he).orthLattice _),
    (finite_latticeRoots_h4Lattice he).subset fun _ hv => ⟨hv.1.1, hv.2⟩⟩

omit [FiniteDimensional ℂ V] in
/-- For an orthonormal family and `i ≠ j`, the vector `e i - e j` lies in every lattice
`dLattice O π e`. -/
theorem sub_mem_dLattice {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Subring ℂ} (π : ℂ)
    (e : ι → V) (i j : ι) : e i - e j ∈ dLattice O π e := by
  refine ⟨Pi.single i 1 + Pi.single j (-1), fun k => ?_, ⟨0, O.zero_mem, ?_⟩, ?_⟩
  · refine O.add_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs
    exacts [O.one_mem, O.zero_mem, O.neg_mem O.one_mem, O.zero_mem]
  · simp [Finset.sum_add_distrib, Finset.sum_pi_single']
  · simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, sub_eq_add_neg]

omit [FiniteDimensional ℂ V] in
theorem inner_sub_sub_of_orthonormal {ι : Type*} [DecidableEq ι] {e : ι → V} (he : Orthonormal ℂ e) (i j k l : ι) :
    inner ℂ (e i - e j) (e k - e l) = (if i = k then 1 else 0) - (if i = l then 1 else 0) -
      (if j = k then 1 else 0) + (if j = l then 1 else 0) := by
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hee, hee, hee, hee]
  ring

/-- [LT, §7.6.1] `E_8` is a `3`-system. -/
theorem isKSystem_e8Lines {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsKSystem 3 (latticeLines (e8Lattice e)) := by
  refine isKSystem_three_of_bot (isIntegralLattice_e8Lattice he) ?_
  have hmem : ∀ i j : Fin 8, e i - e j ∈ e8Lattice e := fun i j =>
    ⟨_, sub_mem_dLattice 2 e i j, 0, Subring.zero_mem _, by simp⟩
  refine ⟨e 0 - e 1, ⟨hmem 0 1, ?_⟩, e 1 - e 2, ⟨hmem 1 2, ?_⟩, ?_⟩ <;>
    rw [inner_sub_sub_of_orthonormal he] <;> norm_num

/-- [LT, §7.6.1] `E_7` is a `3`-system. -/
theorem isKSystem_e7Lines {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsKSystem 3 (latticeLines (e7Lattice e)) := by
  refine isKSystem_three_of_bot ((isIntegralLattice_e8Lattice he).orthLattice _) ?_
  have hmem : ∀ i j : Fin 8, e i - e j ∈ e7Lattice e := fun i j => by
    refine ⟨⟨_, sub_mem_dLattice 2 e i j, 0, Subring.zero_mem _, by simp⟩, ?_⟩
    rintro _ rfl
    have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
      orthonormal_iff_ite.mp he i j
    rw [sum_inner]
    simp [inner_smul_left, inner_sub_right, hee, Finset.sum_sub_distrib]
  refine ⟨e 0 - e 1, ⟨hmem 0 1, ?_⟩, e 1 - e 2, ⟨hmem 1 2, ?_⟩, ?_⟩ <;>
    rw [inner_sub_sub_of_orthonormal he] <;> norm_num

/-- [LT, §7.6.1] `E_6` is a `3`-system. -/
theorem isKSystem_e6Lines {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsKSystem 3 (latticeLines (e6Lattice e)) := by
  refine isKSystem_three_of_bot ((isIntegralLattice_e8Lattice he).orthLattice _) ?_
  have hmem : ∀ i j : Fin 8, 2 < i → 2 < j → e i - e j ∈ e6Lattice e := fun i j hi hj => by
    refine ⟨⟨_, sub_mem_dLattice 2 e i j, 0, Subring.zero_mem _, by simp⟩, ?_⟩
    have h0i : (0 : Fin 8) ≠ i := fun h => by subst h; exact absurd hi (by decide)
    have h1i : (1 : Fin 8) ≠ i := fun h => by subst h; exact absurd hi (by decide)
    have h2i : (2 : Fin 8) ≠ i := fun h => by subst h; exact absurd hi (by decide)
    have h0j : (0 : Fin 8) ≠ j := fun h => by subst h; exact absurd hj (by decide)
    have h1j : (1 : Fin 8) ≠ j := fun h => by subst h; exact absurd hj (by decide)
    have h2j : (2 : Fin 8) ≠ j := fun h => by subst h; exact absurd hj (by decide)
    rintro _ (rfl | rfl) <;> rw [inner_sub_sub_of_orthonormal he] <;>
      simp [h0i, h1i, h2i, h0j, h1j, h2j]
  refine ⟨e 3 - e 4, ⟨hmem 3 4 (by decide) (by decide), ?_⟩, e 4 - e 5,
    ⟨hmem 4 5 (by decide) (by decide), ?_⟩, ?_⟩ <;>
    rw [inner_sub_sub_of_orthonormal he] <;> norm_num

/-- The squared absolute value of `a + b α ∈ ℤ[α]` is the integer `a² + p a b - q b²`. -/
theorem norm_sq_quadraticInt {α : ℂ} {p q : ℤ} (hα : α ^ 2 = p * α + q)
    (hc : starRingEnd ℂ α = p - α) (a b : ℤ) :
    ‖(a : ℂ) + b * α‖ ^ 2 = ((a ^ 2 + p * a * b - q * b ^ 2 : ℤ) : ℝ) := by
  have h : ((‖(a : ℂ) + b * α‖ ^ 2 : ℝ) : ℂ) = ((a ^ 2 + p * a * b - q * b ^ 2 : ℤ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul']
    simp only [map_add, map_mul, map_intCast, hc]
    linear_combination (-(b : ℂ) ^ 2) * hα
  exact_mod_cast h

/-- Over `ℤ[α]` with `α` not real, the line system of an integral lattice is a `4`-system if
`3` is not a value of the norm form and two roots have `|(a, b)|² = 2`. -/
theorem isKSystem_four_of_quadraticInt {α : ℂ} {p q : ℤ} {hα : α ^ 2 = p * α + q}
    (hc : starRingEnd ℂ α = p - α) {Λ : Set V}
    (hΛ : IsIntegralLattice (quadraticInt α p q hα) Λ)
    (h3 : ∀ a b : ℤ, a ^ 2 + p * a * b - q * b ^ 2 ≠ 3)
    (hex : ∃ a ∈ latticeRoots Λ, ∃ b ∈ latticeRoots Λ, ‖inner ℂ a b‖ ^ 2 = 2) :
    IsKSystem 4 (latticeLines Λ) := by
  refine isKSystem_latticeLines hΛ 4 ?_ ?_
  · rintro a ⟨haΛ, ha⟩ b ⟨hbΛ, hb⟩
    refine exists_pow_eq_one_of_four ha hb ?_
    obtain ⟨x, y, hxy⟩ := hΛ.inner_mem _ haΛ _ hbΛ
    have hle := (norm_inner_sq_le_four ha hb).1
    rw [hxy, norm_sq_quadraticInt hα hc] at hle ⊢
    set n := x ^ 2 + p * x * y - q * y ^ 2
    have hn0 : (0 : ℝ) ≤ n := by
      rw [← norm_sq_quadraticInt hα hc]; positivity
    have h0 : 0 ≤ n := by exact_mod_cast hn0
    have h4 : n ≤ 4 := by exact_mod_cast hle
    have hn3 : n ≠ 3 := h3 x y
    interval_cases n <;> first | exact absurd rfl hn3 | norm_num
  · obtain ⟨a, ha, b, hb, h⟩ := hex
    exact ⟨a, ha, b, hb, (orderOf_lineReflection_mul_of_inner_self_eq_two ha.2 hb.2).2.1 h⟩

/-- [LT, §7.6.2] `O_4` is a `4`-system. -/
theorem isKSystem_o4Lines {e : Fin 4 → V} (he : Orthonormal ℂ e) :
    IsKSystem 4 (latticeLines (o4Lattice e)) := by
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  refine isKSystem_four_of_quadraticInt (by simp) (isIntegralLattice_o4Lattice he) ?_ ?_
  · intro a b h0
    have h : a ^ 2 + b ^ 2 = 3 := by linear_combination h0
    have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    interval_cases a <;> interval_cases b <;> omega
  · -- The roots `e₀ - e₁` and `(1 + i) e₀`.
    have hI : (1 + Complex.I) ∈ gaussian := gaussian.add_mem gaussian.one_mem self_mem_quadraticInt
    refine ⟨e 0 - e 1, ⟨⟨_, sub_mem_dLattice _ e 0 1, 0, gaussian.zero_mem, by simp⟩, ?_⟩,
      (1 + Complex.I) • e 0, ⟨⟨(1 + Complex.I) • e 0, ⟨Pi.single 0 (1 + Complex.I), fun k => ?_,
        ⟨1, gaussian.one_mem, by simp [Finset.sum_pi_single']⟩, by
          simp [Pi.single_apply, ite_smul]⟩, 0, gaussian.zero_mem, by simp⟩, ?_⟩, ?_⟩
    · rw [inner_sub_sub_of_orthonormal he]; norm_num
    · rw [Pi.single_apply]; split_ifs
      exacts [hI, gaussian.zero_mem]
    · rw [inner_smul_left, inner_smul_right, hee]
      simp only [ite_true, mul_one, map_add, map_one, Complex.conj_I]
      linear_combination (-1 : ℂ) * Complex.I_sq
    · rw [inner_smul_right, inner_sub_left, hee, hee]
      simp only [ite_true, show (1 : Fin 4) ≠ 0 by decide, ite_false, sub_zero, mul_one]
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num

/-- [LT, §7.6.2] `J_3^{(4)}` is a `4`-system. -/
theorem isKSystem_j3Lines {μ : ℂ} (hL : IsLamRoot μ) {e : Fin 3 → V} (he : Orthonormal ℂ e) :
    IsKSystem 4 (latticeLines (j3Lattice μ e)) := by
  have hee : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp he i j
  have hlm := hL.mul_conj
  refine isKSystem_four_of_quadraticInt (by rw [conj_lam]; push_cast; ring)
    (isIntegralLattice_j3Lattice hL he) ?_ ?_
  · intro a b h0
    -- `4 (a² - a b + 2 b²) = (2a - b)² + 7 b²`, and `12` is not of this form.
    have h : (2 * a - b) ^ 2 + 7 * b ^ 2 = 12 := by linear_combination 4 * h0
    have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have ha : -2 ≤ a ∧ a ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨ha1, ha2⟩ := ha
    interval_cases a <;> interval_cases b <;> omega
  · -- The roots `(λ² / 2) (e₀ - e₂)` and `½ (λ e₀ + λ e₁ + 2 e₂)`.
    set c : ℂ := μ ^ 2 / 2
    set h : V := (μ / 2) • e 0 + (μ / 2) • e 1 + e 2
    have hc : starRingEnd ℂ c * c = 1 := by
      simp only [c, map_div₀, map_pow, hL.conj, map_ofNat]
      rw [div_mul_div_comm, ← mul_pow, mul_comm (-1 - μ), hlm]; norm_num
    have hr : c • e 0 - c • e 2 ∈ j3Lattice μ e :=
      ⟨_, sub_mem_dLattice (-1 - μ) (fun i => c • e i) 0 2, 0, lamRing.zero_mem, by simp⟩
    have hh : h ∈ j3Lattice μ e :=
      ⟨0, ⟨0, fun _ => lamRing.zero_mem, ⟨0, lamRing.zero_mem, by simp⟩, by simp⟩, 1,
        lamRing.one_mem, by simp [h]⟩
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    refine ⟨c • e 0 - c • e 2, ⟨hr, ?_⟩, h, ⟨hh, ?_⟩, ?_⟩
    · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee,
        h01, h02, h01.symm, h02.symm, ite_true, ite_false]
      linear_combination 2 * hc
    · simp only [h, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee,
        h01, h02, h12, h01.symm, h02.symm, h12.symm, ite_true, ite_false, map_div₀, hL.conj,
        map_ofNat]
      linear_combination (1 / 2 : ℂ) * hlm
    · have hval : inner ℂ (c • e 0 - c • e 2) h = starRingEnd ℂ c * (μ / 2 - 1) := by
        simp only [h, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right, hee,
          h01, h02, h12, h01.symm, h02.symm, h12.symm, ite_true, ite_false]
        ring
      rw [hval, norm_mul, RCLike.norm_conj, mul_pow]
      have hc1 : ‖c‖ ^ 2 = 1 := by
        have : ((‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; rw [← Complex.conj_mul', hc]
        exact_mod_cast this
      have hl : ‖μ / 2 - 1‖ ^ 2 = 2 := by
        have : ((‖μ / 2 - 1‖ ^ 2 : ℝ) : ℂ) = 2 := by
          push_cast
          rw [← Complex.conj_mul']
          simp only [map_sub, map_div₀, hL.conj, map_ofNat, map_one]
          linear_combination (1 / 4 : ℂ) * hlm
        exact_mod_cast this
      rw [hc1, hl, one_mul]

end Constructions

end ComplexReflectionGroup
