/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersK

/-!
# The order of the groups of type `N₄`

The line system `N₄` is that of [LT, §7.6.2]. Lehrer and Taylor compute the order of its group
from the action on special frames [LT, Corollary 8.47 (ii)]; our computation via the order formula
is our own.

Let `e₀, …, e₃` be orthonormal. The lines of `N₄` are the `24` lines of the vectors `eₐ - ζ e_b`
with `ζ⁴ = 1` and the `16` lines of the vectors `∑ τᵢ eᵢ` with `τᵢ⁴ = 1` and `∏ τᵢ = 1`
(`ComplexReflectionGroup.ncard_n4`); the models with `∏ τᵢ = c` for another fourth root of
unity `c` arise from this one by replacing `e₀` by `c e₀`. We take `v = ½ (1 + i) ∑ eᵢ`. Two
roots `eₐ - ζ e_b`, `eₐ - ζ' e_c` with `b ≠ c` have inner product `1`, and every pattern line has
inner product of absolute value `1` with a suitable root `e₀ - ζ e₁`; hence `W(N₄)` is transitive
on its lines (`ComplexReflectionGroup.orbit_n4`). The scalars `c` with `c v` in the orbit of `v`
lie in `ℤ[i]`, since `v` lies in the lattice `O₄`, and they are the four units `±1, ±i`. The
lines orthogonal to `v` are the lines of `eₐ - e_b` and the lines of the vectors `∑ ±eᵢ` with two
signs `-`; they form the real system `B₃` on `½ (e₀ + e₁ - e₂ - e₃)`, `½ (e₀ - e₁ + e₂ - e₃)`,
`½ (e₀ - e₁ - e₂ + e₃)`. Hence `|W(N₄)| = 40 · 4 · 48 = 7680`
(`ComplexReflectionGroup.card_of_isPrimGroup_n4`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Units4

/-- The fourth roots of unity. -/
def unit4 : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem unit4_pow (k : Fin 4) : unit4 k ^ 4 = 1 := by
  fin_cases k
  · simp [unit4]
  · show Complex.I ^ 4 = 1; exact I_pow_four
  · norm_num [unit4]
  · show (-Complex.I) ^ 4 = 1; rw [neg_pow, I_pow_four]; norm_num

theorem unit4_injective : Function.Injective unit4 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [unit4, Complex.ext_iff] at h)

theorem exists_unit4 {z : ℂ} (hz : z ^ 4 = 1) : ∃ k, unit4 k = z := by
  rcases eq_of_pow_four_eq_one hz with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]

/-- The normalized patterns `(1, ζ₁, ζ₂, ζ̄₁ ζ̄₂)`. -/
noncomputable def n4Pattern (k : Fin 4 × Fin 4) : Fin 4 → ℂ :=
  ![1, unit4 k.1, unit4 k.2, starRingEnd ℂ (unit4 k.1 * unit4 k.2)]

theorem n4Pattern_pow (k : Fin 4 × Fin 4) (i : Fin 4) : n4Pattern k i ^ 4 = 1 := by
  fin_cases i <;> simp [n4Pattern, unit4_pow, ← map_pow, mul_pow]

theorem prod_n4Pattern (k : Fin 4 × Fin 4) : ∏ i, n4Pattern k i = 1 := by
  rw [Fin.prod_univ_four]
  simp only [n4Pattern, Matrix.cons_val]
  rw [one_mul, mul_comm]
  exact conj_mul_of_pow_four (by rw [mul_pow, unit4_pow, unit4_pow, one_mul])

/-- The units of `ℤ[i]` are `±1, ±i`. -/
theorem mem_units_of_mem_gaussian {c : ℂ} (hc : c ∈ gaussian) (hn : ‖c‖ = 1) :
    c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  obtain ⟨a, b, rfl⟩ := hc
  have h2 : ((a : ℂ) + b * Complex.I) * starRingEnd ℂ ((a : ℂ) + b * Complex.I) = 1 := by
    rw [Complex.mul_conj', hn]; simp
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have := congrArg Complex.re h2
    simp at this
    exact_mod_cast (by linarith : (a : ℝ) ^ 2 + b ^ 2 = 1)
  have := eq_of_pow_four_eq_one (pow_four_of_gaussian_unit hab)
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this

theorem ncard_units_gaussian : ({1, -1, Complex.I, -Complex.I} : Set ℂ).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
  all_goals simp [Complex.ext_iff]
  all_goals norm_num

end Units4

section N4

variable {e : Fin 4 → V} (he : Orthonormal ℂ e)

/-- The vector `½ (1 + i) (e₀ + ⋯ + e₃)` of `O₄`. -/
noncomputable def n4Vec (e : Fin 4 → V) : V := ∑ i, ((1 + Complex.I) / 2) • e i

theorem alpha_mul_one_sub_I : (1 + Complex.I) / 2 * (1 - Complex.I) = 1 := by
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

theorem conj_alpha_mul_alpha :
    starRingEnd ℂ ((1 + Complex.I) / 2) * ((1 + Complex.I) / 2) = 1 / 2 := by
  simp only [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
  linear_combination (-1 / 4 : ℂ) * Complex.I_sq

include he

omit [FiniteDimensional ℂ V] in
theorem inner_e_n4Vec (j : Fin 4) : inner ℂ (e j) (n4Vec e) = (1 + Complex.I) / 2 :=
  inner_f_patternVec he j fun _ => (1 + Complex.I) / 2

omit [FiniteDimensional ℂ V] in
theorem inner_patternVec_n4Vec (τ : Fin 4 → ℂ) :
    inner ℂ (patternVec e τ) (n4Vec e) = (1 + Complex.I) / 2 * ∑ i, starRingEnd ℂ (τ i) := by
  rw [show n4Vec e = patternVec e fun _ => (1 + Complex.I) / 2 from rfl, patternVec, patternVec,
    he.inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [FiniteDimensional ℂ V] in
theorem inner_patternVec_self {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) :
    inner ℂ (patternVec e τ) (patternVec e τ) = 4 := by
  rw [patternVec, he.inner_sum]
  simp [conj_mul_of_pow_four (hτ _)]

omit [FiniteDimensional ℂ V] in
theorem inner_n4Vec_self : inner ℂ (n4Vec e) (n4Vec e) = (2 : ℂ) := by
  rw [show n4Vec e = ((1 + Complex.I) / 2) • patternVec e fun _ => 1 by
      simp [n4Vec, patternVec, Finset.smul_sum],
    inner_smul_left, inner_smul_right, inner_patternVec_self he fun _ => one_pow 4, ← mul_assoc,
    conj_alpha_mul_alpha]
  norm_num

omit [FiniteDimensional ℂ V] in
theorem n4Vec_ne_zero : n4Vec e ≠ 0 := by
  intro h; have := inner_n4Vec_self he; rw [h, inner_zero_left] at this; norm_num at this

omit [FiniteDimensional ℂ V] in
theorem inner_sub_smul_n4Vec (a b : Fin 4) (ζ : ℂ) :
    inner ℂ (e a - ζ • e b) (n4Vec e) =
      (1 + Complex.I) / 2 - starRingEnd ℂ ζ * ((1 + Complex.I) / 2) := by
  rw [inner_sub_left, inner_smul_left, inner_e_n4Vec he, inner_e_n4Vec he]

omit [FiniteDimensional ℂ V] he in
theorem dLine_mem_n4Model {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ℂ ∙ (e a - ζ • e b) ∈ n4Model e 1 :=
  Or.inl ⟨a, b, hab, ζ, hζ, rfl⟩

omit [FiniteDimensional ℂ V] he in
theorem pattern_mem_n4Model {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) (hp : ∏ i, τ i = 1) :
    ℂ ∙ patternVec e τ ∈ n4Model e 1 :=
  Or.inr ⟨τ, hτ, hp, rfl⟩

omit [FiniteDimensional ℂ V] he in
theorem n4Vec_mem_n4Model : ℂ ∙ n4Vec e ∈ n4Model e 1 := by
  rw [span_eq_of_eq_smul (k := (1 + Complex.I) / 2) (v := patternVec e fun _ => 1)
    (by intro h; have := congrArg Complex.re h; simp at this)
    (by simp [n4Vec, patternVec, Finset.smul_sum])]
  exact pattern_mem_n4Model (fun _ => one_pow 4) (by simp)

omit [FiniteDimensional ℂ V] in
theorem inner_sub_smul_self {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    inner ℂ (e a - ζ • e b) (e a - ζ • e b) = (2 : ℂ) :=
  inner_self_sub_smul he hab (conj_mul_of_pow_four hζ)

/-- A step between two lines of `D₄^{(4)}` with a common index. -/
theorem reach_step_n4 {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {ζ ζ' : ℂ}
    (hζ : ζ ^ 4 = 1) (hζ' : ζ' ^ 4 = 1)
    (h : ∃ g ∈ lineReflectionGroup (n4Model e 1),
      (ℂ ∙ n4Vec e).map (linMap g) = ℂ ∙ (e a - ζ • e b)) :
    ∃ g ∈ lineReflectionGroup (n4Model e 1),
      (ℂ ∙ n4Vec e).map (linMap g) = ℂ ∙ (e a - ζ' • e c) := by
  have ho := orthonormal_iff_ite.mp he
  refine exists_map_eq_of_inner (n4Vec_ne_zero he) (dLine_mem_n4Model hac hζ')
    (dLine_mem_n4Model hab hζ) (inner_sub_smul_self he hac hζ') (inner_sub_smul_self he hab hζ)
    ?_ h
  have : inner ℂ (e a - ζ • e b) (e a - ζ' • e c) = 1 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, ho, ho, ho, ho]
    simp [hac, hab.symm, hbc]
  rw [this]; simp

omit [FiniteDimensional ℂ V] he in
theorem span_swap {a b : Fin 4} {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ℂ ∙ (e b - starRingEnd ℂ ζ • e a) = ℂ ∙ (e a - ζ • e b) := by
  have h0 : -starRingEnd ℂ ζ ≠ 0 := by
    rw [neg_ne_zero, map_ne_zero]; rintro rfl; norm_num at hζ
  refine span_eq_of_eq_smul h0 ?_
  rw [smul_sub, smul_smul, neg_mul, conj_mul_of_pow_four hζ]
  module

/-- **`W(N₄)` reaches every line of `D₄^{(4)}`** from the line of `½ (1 + i) ∑ eᵢ`. -/
theorem reach_dLines_n4 {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ∃ g ∈ lineReflectionGroup (n4Model e 1),
      (ℂ ∙ n4Vec e).map (linMap g) = ℂ ∙ (e a - ζ • e b) := by
  have hI : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, I_pow_four]; norm_num
  have h0 : ∃ g ∈ lineReflectionGroup (n4Model e 1),
      (ℂ ∙ n4Vec e).map (linMap g) = ℂ ∙ (e 0 - (-Complex.I) • e 1) := by
    refine exists_map_eq_of_inner (n4Vec_ne_zero he) (dLine_mem_n4Model (by decide) hI)
      n4Vec_mem_n4Model (inner_sub_smul_self he (by decide) hI) (inner_n4Vec_self he) ?_
      ⟨1, one_mem _, by rw [map_span_eq]; rfl⟩
    have : inner ℂ (n4Vec e) (e 0 - (-Complex.I) • e 1) = 1 := by
      rw [← inner_conj_symm, inner_sub_smul_n4Vec he, map_neg, Complex.conj_I, neg_neg,
        show (1 + Complex.I) / 2 - Complex.I * ((1 + Complex.I) / 2) =
          (1 + Complex.I) / 2 * (1 - Complex.I) by ring, alpha_mul_one_sub_I, map_one]
    rw [this]; simp
  -- Every line `e₀ - ζ e_c`.
  have h1 : ∀ c : Fin 4, c ≠ 0 → ∀ ζ : ℂ, ζ ^ 4 = 1 → ∃ g ∈ lineReflectionGroup (n4Model e 1),
      (ℂ ∙ n4Vec e).map (linMap g) = ℂ ∙ (e 0 - ζ • e c) := by
    intro c hc ζ hζ
    by_cases hc1 : c = 1
    · subst hc1
      exact reach_step_n4 he (b := 2) (by decide) (by decide) (by decide) (one_pow 4) hζ
        (reach_step_n4 he (by decide) (by decide) (by decide) hI (one_pow 4) h0)
    · exact reach_step_n4 he (by decide) (Ne.symm hc) (Ne.symm hc1) hI hζ h0
  rcases eq_or_ne a 0 with rfl | ha
  · exact h1 b (Ne.symm hab) ζ hζ
  rcases eq_or_ne b 0 with rfl | hb
  · have := h1 a ha (starRingEnd ℂ ζ) (by rw [← map_pow, hζ, map_one])
    rwa [← span_swap (by rw [← map_pow, hζ, map_one]), Complex.conj_conj] at this
  · rw [← span_swap hζ]
    have := h1 b hb 1 (one_pow 4)
    rw [← span_swap (one_pow 4), map_one] at this
    exact reach_step_n4 he hb (Ne.symm hab) (Ne.symm ha) (one_pow 4) (by rw [← map_pow, hζ, map_one]) this

/-- **`W(N₄)` reaches every pattern line.** -/
theorem reach_pattern_n4 {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) (hp : ∏ i, τ i = 1) :
    ∃ g ∈ lineReflectionGroup (n4Model e 1), (ℂ ∙ n4Vec e).map (linMap g) = ℂ ∙ patternVec e τ := by
  set α : ℂ := (1 + Complex.I) / 2
  have hα0 : α ≠ 0 := by intro h; have := congrArg Complex.re h; simp [α] at this
  set ζ : ℂ := -Complex.I * starRingEnd ℂ (τ 0) * τ 1
  have hI : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, I_pow_four]; norm_num
  have hζ : ζ ^ 4 = 1 := by
    rw [mul_pow, mul_pow, hI, ← map_pow, hτ, hτ, map_one, one_mul, one_mul]
  have hu : inner ℂ (α • patternVec e τ) (α • patternVec e τ) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_patternVec_self he hτ, ← mul_assoc,
      conj_alpha_mul_alpha]
    norm_num
  rw [← span_smul_of_ne_zero hα0 (patternVec e τ)]
  refine exists_map_eq_of_inner (n4Vec_ne_zero he)
    (by rw [span_smul_of_ne_zero hα0]; exact pattern_mem_n4Model hτ hp)
    (dLine_mem_n4Model (show (0 : Fin 4) ≠ 1 by decide) hζ) hu
    (inner_sub_smul_self he (a := 0) (b := 1) (by decide) hζ) ?_ (reach_dLines_n4 he (by decide) hζ)
  have h1 := conj_mul_of_pow_four (hτ 1)
  have h0 := conj_mul_of_pow_four (hτ 0)
  have : inner ℂ (e 0 - ζ • e 1) (α • patternVec e τ) = τ 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_f_patternVec he,
      inner_f_patternVec he]
    simp only [ζ, α, map_mul, map_neg, Complex.conj_I, Complex.conj_conj]
    linear_combination (-(1 + Complex.I) / 2 * Complex.I * τ 0) * h1 -
      (τ 0 / 2) * Complex.I_sq
  rw [this, mul_comm]; exact h0

/-- **`W(N₄)` is transitive on its lines.** -/
theorem orbit_n4 : {m | ∃ g ∈ lineReflectionGroup (n4Model e 1),
    (ℂ ∙ n4Vec e).map (linMap g) = m} = n4Model e 1 := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup (finite_n4Model he) (isStarClosed_n4Model he) hg _
      n4Vec_mem_n4Model
  rintro ℓ (⟨a, b, hab, ζ, hζ, rfl⟩ | ⟨τ, hτ, hp, rfl⟩)
  · exact reach_dLines_n4 he hab hζ
  · exact reach_pattern_n4 he hτ hp

/-! ### The number of lines -/

omit [FiniteDimensional ℂ V] he in
/-- Every pattern line with product `1` is the line of a normalized pattern. -/
theorem exists_n4Pattern {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) (hp : ∏ i, τ i = 1) :
    ∃ k, ℂ ∙ patternVec e τ = ℂ ∙ patternVec e (n4Pattern k) := by
  set σ : Fin 4 → ℂ := fun i => starRingEnd ℂ (τ 0) * τ i
  have hσ : ∀ i, σ i ^ 4 = 1 := fun i => by
    simp only [σ]; rw [mul_pow, ← map_pow, hτ, hτ, map_one, one_mul]
  obtain ⟨k₁, hk₁⟩ := exists_unit4 (hσ 1)
  obtain ⟨k₂, hk₂⟩ := exists_unit4 (hσ 2)
  have h0 := conj_mul_of_pow_four (hτ 0)
  have hσp : σ 0 * σ 1 * σ 2 * σ 3 = 1 := by
    have : ∏ i, σ i = starRingEnd ℂ (τ 0) ^ 4 * ∏ i, τ i := by
      simp only [σ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Fin.prod_univ_four, ← map_pow, hτ, map_one, one_mul, hp] at this
    exact this
  have hσ0 : σ 0 = 1 := h0
  have hσ3 : σ 3 = starRingEnd ℂ (σ 1 * σ 2) := by
    have h12 := conj_mul_of_pow_four (show (σ 1 * σ 2) ^ 4 = 1 by rw [mul_pow, hσ, hσ, one_mul])
    rw [hσ0, one_mul] at hσp
    linear_combination (starRingEnd ℂ (σ 1 * σ 2)) * hσp - σ 3 * h12
  have hτ0 : τ 0 ≠ 0 := by
    intro h; have := hτ 0; rw [h] at this; norm_num at this
  refine ⟨(k₁, k₂), span_eq_of_eq_smul hτ0 ?_⟩
  have hσk : n4Pattern (k₁, k₂) = σ := by
    funext i
    fin_cases i
    · exact hσ0.symm
    · exact hk₁
    · exact hk₂
    · show starRingEnd ℂ (unit4 k₁ * unit4 k₂) = σ 3
      rw [hk₁, hk₂, hσ3]
  rw [hσk]
  simp only [patternVec, σ, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by congr 1; linear_combination (-τ i) * h0

omit [FiniteDimensional ℂ V] in
/-- **`N₄` has `40` lines** [LT, Table D.2]. -/
theorem ncard_n4 : (n4Model e 1).ncard = 40 := by
  have ho := orthonormal_iff_ite.mp he
  have hP : patternLines e (· = 1) = Set.range fun k => ℂ ∙ patternVec e (n4Pattern k) := by
    apply le_antisymm
    · rintro _ ⟨τ, hτ, hp, rfl⟩
      obtain ⟨k, hk⟩ := exists_n4Pattern (e := e) hτ hp
      exact ⟨k, hk.symm⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨n4Pattern k, n4Pattern_pow k, prod_n4Pattern k, rfl⟩
  have hinj : Function.Injective fun k => ℂ ∙ patternVec e (n4Pattern k) := by
    intro k k' h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ patternVec e (n4Pattern k) = ℂ ∙ patternVec e (n4Pattern k') from h) ▸
        Submodule.mem_span_singleton_self (patternVec e (n4Pattern k)))
    have h0 := congrArg (inner ℂ (e 0)) ht
    rw [inner_smul_right, inner_f_patternVec he, inner_f_patternVec he] at h0
    simp only [n4Pattern, Matrix.cons_val_zero, mul_one] at h0
    rw [h0, one_smul] at ht
    have h1 := congrArg (inner ℂ (e 1)) ht
    have h2 := congrArg (inner ℂ (e 2)) ht
    rw [inner_f_patternVec he, inner_f_patternVec he] at h1 h2
    exact Prod.ext (unit4_injective h1.symm) (unit4_injective h2.symm)
  have hdisj : Disjoint (dLines e 4) (patternLines e (· = 1)) := by
    rw [Set.disjoint_left]
    rintro ℓ ⟨a, b, -, η, -, rfl⟩ ⟨τ, hτ, -, hℓ⟩
    obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
      have : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b := by decide
      exact this a b
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hℓ.symm ▸ Submodule.mem_span_singleton_self (patternVec e τ))
    have := congrArg (inner ℂ (e c)) ht
    rw [inner_smul_right, inner_sub_right, inner_smul_right, ho, ho, inner_f_patternVec he] at this
    simp only [hca, hcb, ↓reduceIte, mul_zero, sub_zero] at this
    have hτc := hτ c
    rw [← this] at hτc
    norm_num at hτc
  rw [n4Model, Set.ncard_union_eq hdisj
    (Set.finite_of_ncard_ne_zero (by rw [ncard_dLines he (by norm_num)]; decide))
    (by rw [hP]; exact Set.finite_range _), ncard_dLines he (by norm_num), hP,
    Set.ncard_range_of_injective hinj]
  simp [Nat.card_eq_fintype_card]
  decide

/-! ### The scalars -/

omit [FiniteDimensional ℂ V] he in
theorem n4Vec_mem_o4Lattice : n4Vec e ∈ o4Lattice e :=
  ⟨0, ⟨0, fun _ => gaussian.zero_mem, ⟨0, gaussian.zero_mem, by simp⟩, by simp⟩, 1,
    gaussian.one_mem, by simp [n4Vec]⟩

/-- The scalars `c` with `c v` in the orbit of `v = ½ (1 + i) ∑ eᵢ` are `±1, ±i`. -/
theorem scalars_n4 : {c : ℂ | ∃ g ∈ lineReflectionGroup (n4Model e 1), g (n4Vec e) = c • n4Vec e} =
    {1, -1, Complex.I, -Complex.I} := by
  have ho := orthonormal_iff_ite.mp he
  have hΛ := isIntegralLattice_o4Lattice he
  set v := n4Vec e
  have hv2 := inner_n4Vec_self he
  have hv0 := n4Vec_ne_zero he
  ext c
  constructor
  · rintro ⟨g, hg, hgc⟩
    set h : V := ∑ k, (![1, Complex.I, 0, 0] k : ℂ) • e k
    have hh : h ∈ o4Lattice e := by
      refine ⟨h, ⟨_, fun k => ?_, ⟨1, gaussian.one_mem, ?_⟩, rfl⟩, 0, gaussian.zero_mem, by simp⟩
      · fin_cases k <;> simp
        exact self_mem_quadraticInt
      · simp [Fin.sum_univ_succ]
    have hhv : inner ℂ h v = 1 := by
      simp [h, v, Fin.sum_univ_four, inner_add_left, inner_smul_left, inner_e_n4Vec he]
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    have hg' : g ∈ lineReflectionGroup (latticeLines (o4Lattice e)) :=
      Subgroup.closure_mono (Set.image_mono (n4Model_subset_o4 he)) hg
    have hcO := mem_of_apply_eq_smul hΛ n4Vec_mem_o4Lattice hh hhv hg' hgc
    have hnorm : ‖c‖ = 1 := by
      have := congrArg norm hgc
      rw [LinearIsometryEquiv.norm_map, norm_smul] at this
      exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hv0)).mp this.symm
    exact mem_units_of_mem_gaussian hcO hnorm
  · have hI : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, I_pow_four]; norm_num
    set u := e 0 - (-Complex.I) • e 1
    set x := e 0 - Complex.I • e 2
    have hu2 := inner_sub_smul_self he (a := 0) (b := 1) (by decide) hI
    have hx2 := inner_sub_smul_self he (a := 0) (b := 2) (by decide) I_pow_four
    have huv : inner ℂ u v = 1 := by
      rw [inner_sub_smul_n4Vec he, map_neg, Complex.conj_I, neg_neg,
        show (1 + Complex.I) / 2 - Complex.I * ((1 + Complex.I) / 2) =
          (1 + Complex.I) / 2 * (1 - Complex.I) by ring, alpha_mul_one_sub_I]
    have hxu : inner ℂ x u = 1 := by
      simp only [x, u, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ho]
      simp
    have hvx : inner ℂ v x = -Complex.I := by
      rw [← inner_conj_symm, inner_sub_smul_n4Vec he, Complex.conj_I]
      simp only [map_sub, map_mul, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat,
        map_neg]
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
    obtain ⟨g1, hg1, e1⟩ := exists_apply_eq_neg_inner_smul n4Vec_mem_n4Model
      (dLine_mem_n4Model (show (0 : Fin 4) ≠ 1 by decide) hI) hv2 hu2 (by rw [huv]; simp)
    obtain ⟨g2, hg2, e2⟩ := exists_apply_eq_neg_inner_smul
      (dLine_mem_n4Model (show (0 : Fin 4) ≠ 1 by decide) hI)
      (dLine_mem_n4Model (show (0 : Fin 4) ≠ 2 by decide) I_pow_four) hu2 hx2 (by rw [hxu]; simp)
    obtain ⟨g3, hg3, e3⟩ := exists_apply_eq_neg_inner_smul
      (dLine_mem_n4Model (show (0 : Fin 4) ≠ 2 by decide) I_pow_four) n4Vec_mem_n4Model hx2 hv2
      (by rw [hvx]; simp)
    set G := g3 * g2 * g1
    have hG : G ∈ lineReflectionGroup (n4Model e 1) := mul_mem (mul_mem hg3 hg2) hg1
    have eG : G v = Complex.I • v := by
      rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, e1, map_smul, e2, map_smul, map_smul, e3, huv, hxu, hvx, smul_smul,
        smul_smul]
      congr 1; ring
    set R := lineReflection (ℂ ∙ v)
    have hR : R ∈ lineReflectionGroup (n4Model e 1) :=
      Subgroup.subset_closure ⟨_, n4Vec_mem_n4Model, rfl⟩
    have eR : R v = (-1 : ℂ) • v := by
      rw [lineReflection_apply_of_mem (Submodule.mem_span_singleton_self _), neg_one_smul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, one_mem _, by simp⟩
    · exact ⟨R, hR, eR⟩
    · exact ⟨G, hG, eG⟩
    · refine ⟨R * G, mul_mem hR hG, ?_⟩
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eG, map_smul, eR, smul_smul]
      congr 1; ring

theorem ncard_scalars_n4 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (n4Model e 1), g (n4Vec e) = c • n4Vec e}.ncard = 4 := by
  rw [scalars_n4 he, ncard_units_gaussian]

/-! ### The lines orthogonal to `v` -/

/-- The orthonormal vectors `½ (e₀ + e₁ - e₂ - e₃)`, `½ (e₀ - e₁ + e₂ - e₃)`,
`½ (e₀ - e₁ - e₂ + e₃)`. -/
noncomputable def n4Frame (e : Fin 4 → V) : Fin 3 → V :=
  ![(1 / 2 : ℂ) • (e 0 + e 1 - e 2 - e 3), (1 / 2 : ℂ) • (e 0 - e 1 + e 2 - e 3),
    (1 / 2 : ℂ) • (e 0 - e 1 - e 2 + e 3)]

omit [FiniteDimensional ℂ V] in
theorem orthonormal_n4Frame : Orthonormal ℂ (n4Frame e) := by
  have ho := orthonormal_iff_ite.mp he
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-inner_self_eq_norm_sq_to_K, n4Frame, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, ho, map_ofNat] <;> norm_num

omit [FiniteDimensional ℂ V] in
/-- The lines of `N₄` orthogonal to `v = ½ (1 + i) ∑ eᵢ` form `B₃` on `n4Frame e`. -/
theorem orthLines_n4 : orthLines (n4Model e 1) (n4Vec e) = bLines (n4Frame e) 2 := by
  set α : ℂ := (1 + Complex.I) / 2
  have hα0 : α ≠ 0 := by intro h; have := congrArg Complex.re h; simp [α] at this
  have hD : ∀ a b : Fin 4, a ≠ b → ℂ ∙ (e a - (1 : ℂ) • e b) ∈ orthLines (n4Model e 1) (n4Vec e) :=
    fun a b hab => ⟨dLine_mem_n4Model hab (one_pow 4), by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_smul_n4Vec he]; simp⟩
  have hPat : ∀ τ : Fin 4 → ℂ, (∀ i, τ i ^ 4 = 1) → ∏ i, τ i = 1 → ∑ i, τ i = 0 →
      ℂ ∙ patternVec e τ ∈ orthLines (n4Model e 1) (n4Vec e) := fun τ hτ hp hs =>
    ⟨pattern_mem_n4Model hτ hp, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_patternVec_n4Vec he,
        ← map_sum, hs, map_zero, mul_zero]⟩
  have hL : ∀ p q : Fin 3, p ≠ q → ∀ η : ℂ, η ^ 2 = 1 → ∀ x : V,
      x = n4Frame e p - η • n4Frame e q ∨ x = -(n4Frame e p - η • n4Frame e q) →
      ℂ ∙ x ∈ bLines (n4Frame e) 2 := by
    rintro p q hpq η hη x (rfl | rfl)
    · exact Or.inl ⟨p, q, hpq, η, hη, rfl⟩
    · rw [span_eq_of_eq_smul (k := -1) (by norm_num) (by rw [neg_one_smul])]
      exact Or.inl ⟨p, q, hpq, η, hη, rfl⟩
  apply le_antisymm
  · rintro ℓ ⟨hℓ, hv⟩
    rcases hℓ with ⟨a, b, hab, ζ, hζ, rfl⟩ | ⟨τ, hτ, hp, rfl⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_smul_n4Vec he] at hv
      have hc : starRingEnd ℂ ζ = 1 :=
        mul_right_cancel₀ hα0 (by linear_combination -hv : starRingEnd ℂ ζ * α = 1 * α)
      have : ζ = 1 := by simpa using congrArg (starRingEnd ℂ) hc
      subst this
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hL 1 2 (by decide) (-1) (by norm_num) _ (Or.inl (by simp [n4Frame]; module))
      · exact hL 0 2 (by decide) (-1) (by norm_num) _ (Or.inl (by simp [n4Frame]; module))
      · exact hL 0 1 (by decide) (-1) (by norm_num) _ (Or.inl (by simp [n4Frame]; module))
      · exact hL 1 2 (by decide) (-1) (by norm_num) _ (Or.inr (by simp [n4Frame]; module))
      · exact absurd rfl hab
      · exact hL 0 1 (by decide) (1) (by norm_num) _ (Or.inl (by simp [n4Frame]; module))
      · exact hL 0 2 (by decide) (1) (by norm_num) _ (Or.inl (by simp [n4Frame]; module))
      · exact hL 0 2 (by decide) (-1) (by norm_num) _ (Or.inr (by simp [n4Frame]; module))
      · exact hL 0 1 (by decide) (1) (by norm_num) _ (Or.inr (by simp [n4Frame]; module))
      · exact absurd rfl hab
      · exact hL 1 2 (by decide) (1) (by norm_num) _ (Or.inl (by simp [n4Frame]; module))
      · exact hL 0 1 (by decide) (-1) (by norm_num) _ (Or.inr (by simp [n4Frame]; module))
      · exact hL 0 2 (by decide) (1) (by norm_num) _ (Or.inr (by simp [n4Frame]; module))
      · exact hL 1 2 (by decide) (1) (by norm_num) _ (Or.inr (by simp [n4Frame]; module))
      · exact absurd rfl hab
    · obtain ⟨k, hk⟩ := exists_n4Pattern (e := e) hτ hp
      rw [hk] at hv ⊢
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_patternVec_n4Vec he] at hv
      have hs := (mul_eq_zero.mp hv).resolve_left hα0
      obtain ⟨k₁, k₂⟩ := k
      fin_cases k₁ <;> fin_cases k₂ <;>
        norm_num [n4Pattern, unit4, Fin.sum_univ_four, Complex.ext_iff] at hs <;>
        first
        | exact Or.inr ⟨0, span_eq_of_eq_smul (k := 1 / 2) (by norm_num)
            (by simp [n4Frame, n4Pattern, unit4, patternVec, Fin.sum_univ_four]; module)⟩
        | exact Or.inr ⟨1, span_eq_of_eq_smul (k := 1 / 2) (by norm_num)
            (by simp [n4Frame, n4Pattern, unit4, patternVec, Fin.sum_univ_four]; module)⟩
        | exact Or.inr ⟨2, span_eq_of_eq_smul (k := 1 / 2) (by norm_num)
            (by simp [n4Frame, n4Pattern, unit4, patternVec, Fin.sum_univ_four]; module)⟩
  · rintro ℓ (⟨p, q, hpq, η, hη, rfl⟩ | ⟨i, rfl⟩)
    · rcases eq_one_or_neg_one_of_sq hη with rfl | rfl <;> fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · have h : n4Frame e 0 - (1 : ℂ) • n4Frame e 1 = e 1 - (1 : ℂ) • e 2 := by simp [n4Frame]; module
        exact h ▸ hD 1 2 (by decide)
      · have h : n4Frame e 0 - (1 : ℂ) • n4Frame e 2 = e 1 - (1 : ℂ) • e 3 := by simp [n4Frame]; module
        exact h ▸ hD 1 3 (by decide)
      · have h : n4Frame e 1 - (1 : ℂ) • n4Frame e 0 = e 2 - (1 : ℂ) • e 1 := by simp [n4Frame]; module
        exact h ▸ hD 2 1 (by decide)
      · exact absurd rfl hpq
      · have h : n4Frame e 1 - (1 : ℂ) • n4Frame e 2 = e 2 - (1 : ℂ) • e 3 := by simp [n4Frame]; module
        exact h ▸ hD 2 3 (by decide)
      · have h : n4Frame e 2 - (1 : ℂ) • n4Frame e 0 = e 3 - (1 : ℂ) • e 1 := by simp [n4Frame]; module
        exact h ▸ hD 3 1 (by decide)
      · have h : n4Frame e 2 - (1 : ℂ) • n4Frame e 1 = e 3 - (1 : ℂ) • e 2 := by simp [n4Frame]; module
        exact h ▸ hD 3 2 (by decide)
      · exact absurd rfl hpq
      · exact absurd rfl hpq
      · have h : n4Frame e 0 - (-1 : ℂ) • n4Frame e 1 = e 0 - (1 : ℂ) • e 3 := by simp [n4Frame]; module
        exact h ▸ hD 0 3 (by decide)
      · have h : n4Frame e 0 - (-1 : ℂ) • n4Frame e 2 = e 0 - (1 : ℂ) • e 2 := by simp [n4Frame]; module
        exact h ▸ hD 0 2 (by decide)
      · have h : n4Frame e 1 - (-1 : ℂ) • n4Frame e 0 = e 0 - (1 : ℂ) • e 3 := by simp [n4Frame]; module
        exact h ▸ hD 0 3 (by decide)
      · exact absurd rfl hpq
      · have h : n4Frame e 1 - (-1 : ℂ) • n4Frame e 2 = e 0 - (1 : ℂ) • e 1 := by simp [n4Frame]; module
        exact h ▸ hD 0 1 (by decide)
      · have h : n4Frame e 2 - (-1 : ℂ) • n4Frame e 0 = e 0 - (1 : ℂ) • e 2 := by simp [n4Frame]; module
        exact h ▸ hD 0 2 (by decide)
      · have h : n4Frame e 2 - (-1 : ℂ) • n4Frame e 1 = e 0 - (1 : ℂ) • e 1 := by simp [n4Frame]; module
        exact h ▸ hD 0 1 (by decide)
      · exact absurd rfl hpq
    · fin_cases i
      · have h : n4Frame e 0 = (1 / 2 : ℂ) • patternVec e ![1, 1, -1, -1] := by
          simp [n4Frame, patternVec, Fin.sum_univ_four]; module
        show ℂ ∙ n4Frame e 0 ∈ _
        rw [span_eq_of_eq_smul (by norm_num) h]
        exact hPat _ (fun j => by fin_cases j <;> norm_num) (by simp [Fin.prod_univ_four])
          (by simp [Fin.sum_univ_four])
      · have h : n4Frame e 1 = (1 / 2 : ℂ) • patternVec e ![1, -1, 1, -1] := by
          simp [n4Frame, patternVec, Fin.sum_univ_four]; module
        show ℂ ∙ n4Frame e 1 ∈ _
        rw [span_eq_of_eq_smul (by norm_num) h]
        exact hPat _ (fun j => by fin_cases j <;> norm_num) (by simp [Fin.prod_univ_four])
          (by simp [Fin.sum_univ_four])
      · have h : n4Frame e 2 = (1 / 2 : ℂ) • patternVec e ![1, -1, -1, 1] := by
          simp [n4Frame, patternVec, Fin.sum_univ_four]; module
        show ℂ ∙ n4Frame e 2 ∈ _
        rw [span_eq_of_eq_smul (by norm_num) h]
        exact hPat _ (fun j => by fin_cases j <;> norm_num) (by simp [Fin.prod_univ_four])
          (by simp [Fin.sum_univ_four])

/-- **The order of `W(N₄)`** is `7680` [LT, Corollary 8.47 (ii)]. -/
theorem card_n4 (hspan : Submodule.span ℂ (Set.range e) = ⊤) :
    Nat.card (lineReflectionGroup (n4Model e 1)) = 7680 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [finrank_eq_four he hspan]; norm_num)
  have hL := (isKSystem_n4Model he).1
  have := finite_lineReflectionGroup (finite_n4Model he) hL (isStarClosed_n4Model he)
    (not_isDecomposable_n4Model he) (sSup_n4Model he hspan)
  rw [card_lineReflectionGroup hL (rootLines_n4Model he hspan) (n4Vec e),
    ncard_orbit_eq_mul (n4Vec_ne_zero he), orbit_n4 he, ncard_n4 he, ncard_scalars_n4 he,
    orthLines_n4 he, card_bGroup (orthonormal_n4Frame he)]
  rfl

omit he in
/-- **The groups of type `N₄`** have order `7680` [LT, Corollary 8.47 (ii)]. -/
theorem card_of_isPrimGroup_n4 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .N4) :
    Nat.card G = 7680 := by
  obtain ⟨g, hg, hspan, c, hc, rfl⟩ := hG
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hd : ∀ i : Fin 4, starRingEnd ℂ (if i = 0 then c else 1) * (if i = 0 then c else 1) = 1 :=
    fun i => by
      split_ifs
      · exact conj_mul_of_pow_four hc
      · simp
  rw [← n4Model_normalize hc]
  refine card_n4 (orthonormal_smul_units hg hd) ?_
  rw [span_smul_eq fun i => by split_ifs <;> simp [hc0]]
  exact hspan

end N4

end ComplexReflectionGroup
