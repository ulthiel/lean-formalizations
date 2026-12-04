module

public import Ulthiel.ComplexReflectionGroup.Consequences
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

section LineSystems

/-- A *line system*: a set of one-dimensional subspaces [LT, Definition 7.1]. -/
def IsLineSystem (L : Set (Submodule ℂ V)) : Prop := ∀ ℓ ∈ L, finrank ℂ ℓ = 1

/-- A line system `L` is *star-closed* if `r_ℓ m ∈ L` for all `ℓ, m ∈ L`
[LT, Definition 7.4]. -/
def IsStarClosed (L : Set (Submodule ℂ V)) : Prop :=
  ∀ ℓ ∈ L, ∀ m ∈ L, m.map (linMap (lineReflection ℓ)) ∈ L

/-- A *`k`-system* is a star-closed line system in which every product `r_ℓ r_m` has order at
most `k`, with equality for some pair [LT, Definition 7.6]. -/
def IsKSystem (k : ℕ) (L : Set (Submodule ℂ V)) : Prop :=
  IsLineSystem L ∧ IsStarClosed L ∧
    (∀ ℓ ∈ L, ∀ m ∈ L, orderOf (lineReflection ℓ * lineReflection m) ≤ k) ∧
    ∃ ℓ ∈ L, ∃ m ∈ L, orderOf (lineReflection ℓ * lineReflection m) = k

/-- The group `W(L)` generated by the reflections `r_ℓ`, `ℓ ∈ L` [LT, §7.3]. -/
noncomputable def lineReflectionGroup (L : Set (Submodule ℂ V)) : Subgroup (V ≃ₗᵢ[ℂ] V) :=
  Subgroup.closure (lineReflection '' L)

/-- The lines spanned by the roots of the reflections of `G`: for a reflection `r`, the line
spanned by its roots is the image of `1 - r` [LT, §7.1]. -/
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
theorem isKSystem_rootLines_iff (h2 : ∀ r ∈ G, IsReflection (linMap r) → orderOf r = 2)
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
      exact hle ℓ hℓ m hm
    · obtain ⟨r, hrG, hr, hrℓ⟩ := key ℓ hℓ
      obtain ⟨s, hsG, hs, hsm⟩ := key m hm
      exact ⟨r, hrG, hr, s, hsG, hs, by rw [← hrℓ, ← hsm, heq]⟩
  · rintro ⟨hle, r, hrG, hr, s, hsG, hs, heq⟩
    refine ⟨isLineSystem_rootLines, isStarClosed_rootLines h2, fun ℓ hℓ m hm => ?_, ?_⟩
    · obtain ⟨r, hrG, hr, hrℓ⟩ := key ℓ hℓ
      obtain ⟨s, hsG, hs, hsm⟩ := key m hm
      rw [hrℓ, hsm]
      exact hle r hrG hr s hsG hs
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

end ComplexReflectionGroup
