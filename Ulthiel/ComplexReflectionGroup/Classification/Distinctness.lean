module

public import Ulthiel.ComplexReflectionGroup.Classification.J3Existence

/-!
# The primitive groups of rank at least three are pairwise non-conjugate

The types of the primitive reflection groups of rank at least `3` (`PrimType`) are separated by
invariants under conjugation: the dimension, whether the group contains reflections of order `3`
or `2`, and invariants of its root lines `L`, which agree with the lines of the model:

* the maximal order `k` of a product `r_ℓ r_m` (`IsKSystem k L`);
* realness (`IsRealSet L`);
* three lines pairwise at `45°` (`Has45Triple L`), which `O₄` has and `N₄` has not;
* four or five pairwise orthogonal lines (`HasOrthSet`), which `E₆`, `E₇`, `E₈` have, while
  in `A_{N-1}` at most `N/2` lines are pairwise orthogonal.

The models `N₄(f, c)` and `O₄(f, ε)` are normalized to `c = 1` and `ε = 1` by rescaling one
vector of the frame.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section FortyFive

/-- Two vectors at `45°`: `2 |(x, y)|² = ‖x‖² ‖y‖²`. -/
def Is45 (x y : V) : Prop := 2 * ‖inner ℂ x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2

/-- `L` contains three lines pairwise at `45°`. -/
def Has45Triple (L : Set (Submodule ℂ V)) : Prop :=
  ∃ x y z : V, ℂ ∙ x ∈ L ∧ ℂ ∙ y ∈ L ∧ ℂ ∙ z ∈ L ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    Is45 x y ∧ Is45 x z ∧ Is45 y z

theorem is45_smul {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (x y : V) :
    Is45 (c • x) (d • y) ↔ Is45 x y := by
  simp only [Is45, inner_smul_left, inner_smul_right, norm_mul, norm_smul, Complex.norm_conj,
    mul_pow]
  have hc' : 0 < ‖c‖ ^ 2 := by positivity
  have hd' : 0 < ‖d‖ ^ 2 := by positivity
  constructor
  · intro h
    have : ‖c‖ ^ 2 * ‖d‖ ^ 2 * (2 * ‖inner ℂ x y‖ ^ 2) =
        ‖c‖ ^ 2 * ‖d‖ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by linear_combination h
    exact mul_left_cancel₀ (by positivity) this
  · intro h; linear_combination ‖c‖ ^ 2 * ‖d‖ ^ 2 * h

theorem is45_symm {x y : V} (h : Is45 x y) : Is45 y x := by
  rw [Is45, ← inner_conj_symm, Complex.norm_conj, h, mul_comm]

theorem has45Triple_mapLines [FiniteDimensional ℂ V] (U : V ≃ₗᵢ[ℂ] V) {L : Set (Submodule ℂ V)}
    (h : Has45Triple L) :
    Has45Triple (mapLines U L) := by
  obtain ⟨x, y, z, hx, hy, hz, hx0, hy0, hz0, hxy, hxz, hyz⟩ := h
  have hU : ∀ a b : V, Is45 a b → Is45 (U a) (U b) := fun a b h => by
    rwa [Is45, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
  refine ⟨U x, U y, U z, ⟨_, hx, map_span_singleton U x⟩, ⟨_, hy, map_span_singleton U y⟩,
    ⟨_, hz, map_span_singleton U z⟩, ?_, ?_, ?_, hU _ _ hxy, hU _ _ hxz, hU _ _ hyz⟩ <;>
    simpa

theorem I_pow_four' : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num

/-- The fourth roots of unity. -/
theorem eq_of_pow_four {u : ℂ} (hu : u ^ 4 = 1) :
    u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I := by
  have h : (u - 1) * (u + 1) * (u - Complex.I) * (u + Complex.I) = 0 := by
    linear_combination hu + (1 - u ^ 2) * Complex.I_sq
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h)))

theorem conj_mul_of_pow_four {u : ℂ} (hu : u ^ 4 = 1) : starRingEnd ℂ u * u = 1 := by
  rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hu]; simp

/-- Four fourth roots of unity with product `1` do not have `|∑ u|² = 8`: scaling by `ū₃` makes
`u₃ = 1`, and then `u₂ = ū₀ ū₁`. -/
theorem normSq_sum_ne_eight {u : Fin 4 → ℂ} (hu : ∀ i, u i ^ 4 = 1) (hp : ∏ i, u i = 1) :
    ‖∑ i, u i‖ ^ 2 ≠ 8 := by
  set w := starRingEnd ℂ (u 3)
  have hw : w * u 3 = 1 := conj_mul_of_pow_four (hu 3)
  have hw4 : w ^ 4 = 1 := by rw [← map_pow, hu 3, map_one]
  have hnw : ‖w‖ = 1 := norm_eq_one_of_pow (by norm_num) hw4
  have hsum : ‖∑ i, u i‖ = ‖∑ i, w * u i‖ := by
    rw [← Finset.mul_sum, norm_mul, hnw, one_mul]
  rw [hsum, Fin.sum_univ_four]
  rw [Fin.prod_univ_four] at hp
  have h0 := hu 0
  have h1 := hu 1
  have hv0 : (w * u 0) ^ 4 = 1 := by rw [mul_pow, hw4, h0, one_mul]
  have hv1 : (w * u 1) ^ 4 = 1 := by rw [mul_pow, hw4, h1, one_mul]
  -- `w u₂ = conj (w u₀ · w u₁)`.
  have h2 : w * u 2 = starRingEnd ℂ (w * u 0 * (w * u 1)) := by
    have hc0 := conj_mul_of_pow_four hv0
    have hc1 := conj_mul_of_pow_four hv1
    have : (w * u 0) * (w * u 1) * (w * u 2) * (w * u 3) = 1 := by
      linear_combination w ^ 4 * hp + hw4
    rw [hw, mul_one] at this
    rw [map_mul]
    linear_combination (starRingEnd ℂ (w * u 0) * starRingEnd ℂ (w * u 1)) * this -
      (w * u 2 * starRingEnd ℂ (w * u 1) * (w * u 1)) * hc0 - (w * u 2) * hc1
  rw [h2, hw]
  generalize w * u 0 = a at hv0
  generalize w * u 1 = b at hv1
  rcases eq_of_pow_four hv0 with rfl | rfl | rfl | rfl <;>
    rcases eq_of_pow_four hv1 with rfl | rfl | rfl | rfl <;>
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.conj_I]

end FortyFive

section N4

variable {f : Fin 4 → V}

/-- The canonical vectors of the lines of `N₄`: `f a - ζ f b` with `a < b`, and the pattern
vectors. -/
def IsN4Vec (f : Fin 4 → V) (c : ℂ) (w : V) : Prop :=
  (∃ a b : Fin 4, ∃ ζ : ℂ, a < b ∧ ζ ^ 4 = 1 ∧ w = f a - ζ • f b) ∨
    ∃ η : Fin 4 → ℂ, (∀ i, η i ^ 4 = 1) ∧ ∏ i, η i = c ∧ w = patternVec f η

theorem exists_isN4Vec {c : ℂ} {x : V} (hx : ℂ ∙ x ∈ n4Model f c) (hx0 : x ≠ 0) :
    ∃ (w : V) (k : ℂ), IsN4Vec f c w ∧ k ≠ 0 ∧ x = k • w := by
  have key : ∃ w, IsN4Vec f c w ∧ ℂ ∙ x = ℂ ∙ w := by
    rcases hx with ⟨h, j, hhj, ζ, hζ, hl⟩ | ⟨η, hη, hp, hl⟩
    · rcases lt_or_gt_of_ne hhj with hlt | hgt
      · exact ⟨_, Or.inl ⟨h, j, ζ, hlt, hζ, rfl⟩, hl⟩
      · refine ⟨_, Or.inl ⟨j, h, ζ ^ 3, hgt, by rw [← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul,
          hζ, one_pow], rfl⟩, ?_⟩
        have hζ0 : -ζ ≠ 0 := neg_ne_zero.mpr (fun h0 => by rw [h0] at hζ; norm_num at hζ)
        rw [hl, ← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hζ0) (f j - ζ ^ 3 • f h),
          smul_sub, smul_smul, show -ζ * ζ ^ 3 = -1 by linear_combination -hζ]
        congr 2
        module
    · exact ⟨_, Or.inr ⟨η, hη, hp, rfl⟩, hl⟩
  obtain ⟨w, hw, hl⟩ := key
  obtain ⟨k, rfl⟩ := exists_smul_of_span_eq hl
  exact ⟨w, k, hw, fun h => hx0 (by rw [h, zero_smul]), rfl⟩

variable (hf : Orthonormal ℂ f)
include hf

omit hf in
theorem normSq_of_inner {x : V} {r : ℝ} (h : inner ℂ x x = (r : ℂ)) : ‖x‖ ^ 2 = r := by
  have := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at this
  simpa [← Complex.ofReal_pow] using this

theorem normSq_dvec {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ‖f a - ζ • f b‖ ^ 2 = 2 :=
  normSq_of_inner (inner_dvec_self hf hab (norm_eq_one_of_pow (by norm_num) hζ))

theorem normSq_patternVec {η : Fin 4 → ℂ} (hη : ∀ i, η i ^ 4 = 1) : ‖patternVec f η‖ ^ 2 = 4 := by
  refine normSq_of_inner (r := 4) ?_
  rw [patternVec, hf.inner_sum, Finset.sum_congr rfl fun i _ => conj_mul_of_pow_four (hη i)]
  simp

theorem inner_dvec_patternVec (a b : Fin 4) (ζ : ℂ) (η : Fin 4 → ℂ) :
    inner ℂ (f a - ζ • f b) (patternVec f η) = η a - starRingEnd ℂ ζ * η b := by
  rw [inner_sub_left, inner_smul_left, patternVec, hf.inner_right_fintype, hf.inner_right_fintype]

omit hf in
/-- Unit vectors `p`, `q` with `|p - q|² = 4` are opposite. -/
theorem eq_neg_of_normSq_sub {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : ‖p - q‖ ^ 2 = 4) :
    q = -p := by
  have := parallelogram_law_with_norm ℝ p q
  rw [hp, hq, h] at this
  have h0 : ‖p + q‖ = 0 := by nlinarith [norm_nonneg (p + q)]
  rw [norm_eq_zero] at h0
  linear_combination h0

theorem pair45_DD {a b a' b' : Fin 4} (hab : a < b) (hab' : a' < b') {ζ ζ' : ℂ} (hζ : ζ ^ 4 = 1)
    (hζ' : ζ' ^ 4 = 1) (h : Is45 (f a - ζ • f b) (f a' - ζ' • f b')) :
    a = a' ∧ b = b' ∧ (starRingEnd ℂ ζ * ζ' = Complex.I ∨ starRingEnd ℂ ζ * ζ' = -Complex.I) := by
  rw [Is45, normSq_dvec hf hab.ne hζ, normSq_dvec hf hab'.ne hζ', inner_dvec hf] at h
  have h2 : ‖(if a = a' then (1 : ℂ) else 0) - ζ' * (if a = b' then 1 else 0) -
      starRingEnd ℂ ζ * (if b = a' then 1 else 0) +
      starRingEnd ℂ ζ * ζ' * (if b = b' then 1 else 0)‖ ^ 2 = 2 := by linarith
  have n1 : ‖ζ‖ = 1 := norm_eq_one_of_pow (by norm_num) hζ
  have n2 : ‖ζ'‖ = 1 := norm_eq_one_of_pow (by norm_num) hζ'
  by_cases e1 : a = a'
  · by_cases e2 : b = b'
    · subst e1 e2
      rw [ite_eq_left rfl, ite_eq_right hab.ne, ite_eq_right hab.ne', ite_eq_left rfl,
        mul_one] at h2
      refine ⟨rfl, rfl, ?_⟩
      have hξ : (starRingEnd ℂ ζ * ζ') ^ 4 = 1 := by
        rw [mul_pow, ← map_pow, hζ, hζ', map_one, one_mul]
      rcases eq_of_pow_four hξ with h' | h' | h' | h'
      · rw [h'] at h2; norm_num at h2
      · rw [h'] at h2; norm_num at h2
      · exact Or.inl h'
      · exact Or.inr h'
    · exfalso
      have : a ≠ b' := fun h => by subst e1; omega
      have : b ≠ a' := fun h => by subst e1; omega
      simp_all
  · exfalso
    by_cases e3 : a = b' <;> by_cases e4 : b = a' <;> by_cases e2 : b = b' <;> simp_all; omega

theorem pair45_DP {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) {η : Fin 4 → ℂ}
    (hη : ∀ i, η i ^ 4 = 1) (h : Is45 (f a - ζ • f b) (patternVec f η)) :
    starRingEnd ℂ ζ * η b = -η a := by
  rw [Is45, normSq_dvec hf hab hζ, normSq_patternVec hf hη, inner_dvec_patternVec hf] at h
  refine eq_neg_of_normSq_sub (norm_eq_one_of_pow (by norm_num) (hη a)) ?_ (by linarith)
  rw [norm_mul, Complex.norm_conj, norm_eq_one_of_pow (by norm_num) hζ,
    norm_eq_one_of_pow (by norm_num) (hη b), one_mul]

theorem not_pair45_PP {c : ℂ} (hc : c ^ 4 = 1) {η η' : Fin 4 → ℂ} (hη : ∀ i, η i ^ 4 = 1)
    (hη' : ∀ i, η' i ^ 4 = 1) (hp : ∏ i, η i = c) (hp' : ∏ i, η' i = c) :
    ¬ Is45 (patternVec f η) (patternVec f η') := by
  intro h
  rw [Is45, normSq_patternVec hf hη, normSq_patternVec hf hη', patternVec, patternVec,
    hf.inner_sum] at h
  refine normSq_sum_ne_eight (u := fun i => starRingEnd ℂ (η i) * η' i)
    (fun i => by rw [mul_pow, ← map_pow, hη i, hη' i, map_one, one_mul]) ?_ (by linarith)
  rw [Finset.prod_mul_distrib, ← map_prod, hp, hp']
  exact conj_mul_of_pow_four hc

omit hf in
theorem conj_ratio {ζ₁ ζ₂ ζ₃ : ℂ} (hc : starRingEnd ℂ ζ₁ * ζ₁ = 1)
    (h12 : starRingEnd ℂ ζ₁ * ζ₂ = Complex.I ∨
    starRingEnd ℂ ζ₁ * ζ₂ = -Complex.I) (h13 : starRingEnd ℂ ζ₁ * ζ₃ = Complex.I ∨
    starRingEnd ℂ ζ₁ * ζ₃ = -Complex.I) (h23 : starRingEnd ℂ ζ₂ * ζ₃ = Complex.I ∨
    starRingEnd ℂ ζ₂ * ζ₃ = -Complex.I) : False := by
  have key : starRingEnd ℂ ζ₂ * ζ₃ = starRingEnd ℂ (starRingEnd ℂ ζ₁ * ζ₂) *
      (starRingEnd ℂ ζ₁ * ζ₃) := by
    simp only [map_mul, Complex.conj_conj]
    linear_combination (-(starRingEnd ℂ ζ₂ * ζ₃)) * hc
  rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13 <;> rw [h12, h13] at key <;>
    rcases h23 with h23 | h23 <;> rw [h23] at key <;>
    simp [Complex.ext_iff, Complex.conj_I] at key

/-- `N₄` contains no three lines pairwise at `45°`. -/
theorem not_has45Triple_n4Model {c : ℂ} (hc : c ^ 4 = 1) : ¬ Has45Triple (n4Model f c) := by
  rintro ⟨x, y, z, hx, hy, hz, hx0, hy0, hz0, hxy, hxz, hyz⟩
  obtain ⟨u, k, hu, hk, rfl⟩ := exists_isN4Vec hx hx0
  obtain ⟨v, l, hv, hl, rfl⟩ := exists_isN4Vec hy hy0
  obtain ⟨w, m, hw, hm, rfl⟩ := exists_isN4Vec hz hz0
  rw [is45_smul hk hl] at hxy
  rw [is45_smul hk hm] at hxz
  rw [is45_smul hl hm] at hyz
  rcases hu with ⟨a, b, ζ, hab, hζ, rfl⟩ | ⟨η, hη, hp, rfl⟩ <;>
    rcases hv with ⟨a', b', ζ', hab', hζ', rfl⟩ | ⟨η', hη', hp', rfl⟩ <;>
    rcases hw with ⟨a'', b'', ζ'', hab'', hζ'', rfl⟩ | ⟨η'', hη'', hp'', rfl⟩
  · -- three `D`-lines
    obtain ⟨rfl, rfl, r1⟩ := pair45_DD hf hab hab' hζ hζ' hxy
    obtain ⟨rfl, rfl, r2⟩ := pair45_DD hf hab hab'' hζ hζ'' hxz
    obtain ⟨-, -, r3⟩ := pair45_DD hf hab hab'' hζ' hζ'' hyz
    exact conj_ratio (conj_mul_of_pow_four hζ) r1 r2 r3
  · -- `D`, `D`, pattern
    obtain ⟨rfl, rfl, r1⟩ := pair45_DD hf hab hab' hζ hζ' hxy
    have e1 := pair45_DP hf hab.ne hζ hη'' hxz
    have e2 := pair45_DP hf hab.ne hζ' hη'' hyz
    have hb : η'' b ≠ 0 := fun h => by have := hη'' b; rw [h] at this; norm_num at this
    have : starRingEnd ℂ ζ = starRingEnd ℂ ζ' := mul_right_cancel₀ hb (e1.trans e2.symm)
    rw [this, conj_mul_of_pow_four hζ'] at r1
    rcases r1 with r1 | r1 <;> simp [Complex.ext_iff] at r1
  · -- `D`, pattern, `D`
    obtain ⟨rfl, rfl, r1⟩ := pair45_DD hf hab hab'' hζ hζ'' hxz
    have e1 := pair45_DP hf hab.ne hζ hη' hxy
    have e2 := pair45_DP hf hab.ne hζ'' hη' (is45_symm hyz)
    have hb : η' b ≠ 0 := fun h => by have := hη' b; rw [h] at this; norm_num at this
    have : starRingEnd ℂ ζ = starRingEnd ℂ ζ'' := mul_right_cancel₀ hb (e1.trans e2.symm)
    rw [this, conj_mul_of_pow_four hζ''] at r1
    rcases r1 with r1 | r1 <;> simp [Complex.ext_iff] at r1
  · exact not_pair45_PP hf hc hη' hη'' hp' hp'' hyz
  · -- pattern, `D`, `D`
    obtain ⟨rfl, rfl, r1⟩ := pair45_DD hf hab' hab'' hζ' hζ'' hyz
    have e1 := pair45_DP hf hab'.ne hζ' hη (is45_symm hxy)
    have e2 := pair45_DP hf hab'.ne hζ'' hη (is45_symm hxz)
    have hb : η b' ≠ 0 := fun h => by have := hη b'; rw [h] at this; norm_num at this
    have : starRingEnd ℂ ζ' = starRingEnd ℂ ζ'' := mul_right_cancel₀ hb (e1.trans e2.symm)
    rw [this, conj_mul_of_pow_four hζ''] at r1
    rcases r1 with r1 | r1 <;> simp [Complex.ext_iff] at r1
  · exact not_pair45_PP hf hc hη hη'' hp hp'' hxz
  · exact not_pair45_PP hf hc hη hη' hp hp' hxy
  · exact not_pair45_PP hf hc hη hη' hp hp' hxy

/-- `O₄` contains the three lines `ℂ f₀`, `ℂ (f₀ - f₁)`, `ℂ (f₀ - i f₁)`, pairwise at `45°`. -/
theorem has45Triple_o4Model (ε : ℂ) : Has45Triple (o4Model f ε) := by
  have h01 : (0 : Fin 4) ≠ 1 := by simp
  have hI : Complex.I ^ 4 = 1 := I_pow_four'
  have h1 : (1 : ℂ) ^ 4 = 1 := one_pow 4
  refine ⟨f 0, f 0 - (1 : ℂ) • f 1, f 0 - Complex.I • f 1, Or.inl (Or.inr ⟨0, rfl⟩),
    Or.inl (Or.inl ⟨0, 1, h01, 1, h1, rfl⟩), Or.inl (Or.inl ⟨0, 1, h01, Complex.I, hI, rfl⟩),
    hf.ne_zero 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := normSq_dvec hf h01 h1; rw [h, norm_zero] at this; norm_num at this
  · intro h; have := normSq_dvec hf h01 hI; rw [h, norm_zero] at this; norm_num at this
  · rw [Is45, normSq_dvec hf h01 h1, hf.1 0, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp hf, orthonormal_iff_ite.mp hf, ite_eq_left rfl, ite_eq_right h01]
    norm_num
  · rw [Is45, normSq_dvec hf h01 hI, hf.1 0, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp hf, orthonormal_iff_ite.mp hf, ite_eq_left rfl, ite_eq_right h01]
    norm_num
  · rw [Is45, normSq_dvec hf h01 h1, normSq_dvec hf h01 hI, inner_dvec hf, ite_eq_left rfl,
      ite_eq_right h01, ite_eq_right h01.symm, ite_eq_left rfl]
    norm_num [Complex.sq_norm, Complex.normSq_apply]

end N4


section Orth

/-- `L` contains `m` pairwise orthogonal lines. -/
def HasOrthSet (m : ℕ) (L : Set (Submodule ℂ V)) : Prop :=
  ∃ x : Fin m → V, (∀ i, ℂ ∙ x i ∈ L) ∧ (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0

theorem hasOrthSet_mapLines [FiniteDimensional ℂ V] (U : V ≃ₗᵢ[ℂ] V) {m : ℕ}
    {L : Set (Submodule ℂ V)} (h : HasOrthSet m L) : HasOrthSet m (mapLines U L) := by
  obtain ⟨x, hx, hx0, horth⟩ := h
  refine ⟨fun i => U (x i), fun i => ⟨_, hx i, map_span_singleton U (x i)⟩, fun i => ?_,
    fun i j hij => by rw [LinearIsometryEquiv.inner_map_map, horth i j hij]⟩
  simpa using hx0 i

/-- In `A_{N-1}`, the lines of a simplex of `N` vectors, pairwise orthogonal lines come from
disjoint pairs of vertices, so there are at most `N / 2` of them. -/
theorem le_of_hasOrthSet_dLines_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → V}
    (hb : IsSimplex b) {m : ℕ} (h : HasOrthSet m (dLines b 1)) : 2 * m ≤ Fintype.card ι := by
  obtain ⟨x, hx, hx0, horth⟩ := h
  choose p q hpq ζ hζ hl using hx
  have hζ1 : ∀ i, ζ i = 1 := fun i => by simpa using hζ i
  -- `x i` is a multiple of `b (p i) - b (q i)`.
  have hc : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ x i = c • (b (p i) - b (q i)) := fun i => by
    obtain ⟨c, hc⟩ := exists_smul_of_span_eq ((hl i).trans (by rw [hζ1, one_smul]))
    exact ⟨c, fun h0 => hx0 i (by rw [hc, h0, zero_smul]), hc⟩
  choose c hc0 hcx using hc
  -- Orthogonal lines have disjoint pairs.
  have hdisj : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j ∧ q i ≠ q j := by
    intro i j hij
    have h0 := horth i j hij
    rw [hcx, hcx, inner_smul_left, inner_smul_right, hb.inner_sub_sub] at h0
    have hne := mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (hc0 i)) (hc0 j)
    rw [← mul_assoc] at h0
    have h0' := (mul_eq_zero.mp h0).resolve_left hne
    have hpi := hpq i
    have hpj := hpq j
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
      by_cases e1 : p i = p j <;> by_cases e2 : p i = q j <;> by_cases e3 : q i = p j <;>
        by_cases e4 : q i = q j <;> simp_all <;> norm_num at h0
  let g : Fin m × Fin 2 → ι := fun t => if t.2 = 0 then p t.1 else q t.1
  have hg : Function.Injective g := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    simp only [g] at h
    by_cases hij : i = j
    · subst hij
      fin_cases s <;> fin_cases t <;> simp_all
      exact absurd h.symm (hpq i)
    · have := hdisj i j hij
      fin_cases s <;> fin_cases t <;> simp_all
  have := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_prod, mul_comm] using this

theorem add_mem_dLattice_two {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Subring ℂ}
    (e : ι → V) (i j : ι) : e i + e j ∈ dLattice O 2 e := by
  refine ⟨Pi.single i 1 + Pi.single j 1, fun k => ?_, ⟨1, O.one_mem, ?_⟩, ?_⟩
  · refine O.add_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs
    exacts [O.one_mem, O.zero_mem, O.one_mem, O.zero_mem]
  · simp [Finset.sum_add_distrib, Finset.sum_pi_single']; norm_num
  · simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]

/-- The roots `f a ± f b` of `D_n + ℤ (½ ∑ f + v)`. -/
theorem span_pm_mem_dPlus {n : ℕ} {f : Fin n → V} (hf : Orthonormal ℂ f) (v : V) {a b : Fin n}
    (hab : a ≠ b) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ℂ ∙ (f a + s • f b) ∈ latticeLines (dPlusLattice f v) := by
  refine ⟨_, ⟨mem_glue_left ?_, ?_⟩, rfl⟩
  · rcases hs with rfl | rfl
    · simpa using add_mem_dLattice_two (O := ⊥) f a b
    · simpa [sub_eq_add_neg] using sub_mem_dLattice (O := ⊥) 2 f a b
  · have hee := orthonormal_iff_ite.mp hf
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee,
      ite_eq_right hab, ite_eq_right (Ne.symm hab)]
    rcases hs with rfl | rfl <;> norm_num

/-- `E₆`: the lattice with `f : Fin 5 → V` has `4` pairwise orthogonal roots
`f₀ ± f₁`, `f₂ ± f₃`. -/
theorem hasOrthSet_four_dPlus {n : ℕ} (hn : 4 ≤ n) {f : Fin n → V} (hf : Orthonormal ℂ f)
    (v : V) : HasOrthSet 4 (latticeLines (dPlusLattice f v)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have hee := orthonormal_iff_ite.mp hf
  have d : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun a b h e => h (congrArg _ e)
  refine ⟨![f i0 + (1 : ℂ) • f i1, f i0 + (-1 : ℂ) • f i1, f i2 + (1 : ℂ) • f i3,
    f i2 + (-1 : ℂ) • f i3], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i0, i1])) 1 (Or.inl rfl)
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i0, i1])) (-1) (Or.inr rfl)
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i2, i3])) 1 (Or.inl rfl)
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i2, i3])) (-1) (Or.inr rfl)
  · intro h
    have := congrArg (inner ℂ (f (![i0, i0, i2, i2] i))) h
    fin_cases i <;>
      simp [inner_add_right, hee, hf.1, i0, i1, i2, i3, Fin.ext_iff] at this
  · fin_cases i <;> fin_cases j <;>
      simp [inner_add_left, inner_add_right, hee, hf.1, i0, i1,
        i2, i3, Fin.ext_iff] at hij ⊢

/-- `E₇`, `E₈`: with `6 ≤ n` the lattice has `5` pairwise orthogonal roots. -/
theorem hasOrthSet_five_dPlus {n : ℕ} (hn : 6 ≤ n) {f : Fin n → V} (hf : Orthonormal ℂ f)
    (v : V) : HasOrthSet 5 (latticeLines (dPlusLattice f v)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let i4 : Fin n := ⟨4, by omega⟩
  let i5 : Fin n := ⟨5, by omega⟩
  have hee := orthonormal_iff_ite.mp hf
  have d : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun a b h e => h (congrArg _ e)
  refine ⟨![f i0 + (1 : ℂ) • f i1, f i0 + (-1 : ℂ) • f i1, f i2 + (1 : ℂ) • f i3,
    f i2 + (-1 : ℂ) • f i3, f i4 + (1 : ℂ) • f i5], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i0, i1])) 1 (Or.inl rfl)
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i0, i1])) (-1) (Or.inr rfl)
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i2, i3])) 1 (Or.inl rfl)
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i2, i3])) (-1) (Or.inr rfl)
    · exact span_pm_mem_dPlus hf v (d _ _ (by simp [i4, i5])) 1 (Or.inl rfl)
  · intro h
    have := congrArg (inner ℂ (f (![i0, i0, i2, i2, i4] i))) h
    fin_cases i <;>
      simp [inner_add_right, hee, hf.1, i0, i1, i2, i3, i4, i5, Fin.ext_iff] at this
  · fin_cases i <;> fin_cases j <;>
      simp [inner_add_left, inner_add_right, hee, hf.1, i0, i1,
        i2, i3, i4, i5, Fin.ext_iff] at hij ⊢

end Orth

section Invariants

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem conj_toMonoidHom_apply (U r : V ≃ₗᵢ[ℂ] V) :
    (MulAut.conj U).toMonoidHom r = U * r * U⁻¹ := rfl

theorem lineReflection_map (U : V ≃ₗᵢ[ℂ] V) (ℓ : Submodule ℂ V) :
    lineReflection (ℓ.map (linMap U)) = U * lineReflection ℓ * U⁻¹ :=
  LinearIsometryEquiv.ext fun x => by
    rw [lineReflection_map_apply]; rfl

theorem isKSystem_mapLines (U : V ≃ₗᵢ[ℂ] V) {k : ℕ} {L : Set (Submodule ℂ V)}
    (h : IsKSystem k L) : IsKSystem k (mapLines U L) := by
  obtain ⟨hsys, hstar, hord, ℓ₀, hℓ₀, m₀, hm₀, hk⟩ := h
  have hconj : ∀ ℓ m : Submodule ℂ V, lineReflection (ℓ.map (linMap U)) *
      lineReflection (m.map (linMap U)) = MulAut.conj U (lineReflection ℓ * lineReflection m) :=
    fun ℓ m => by rw [lineReflection_map, lineReflection_map, MulAut.conj_apply]; group
  refine ⟨?_, isStarClosed_mapLines U hstar, ?_, _, ⟨ℓ₀, hℓ₀, rfl⟩, _, ⟨m₀, hm₀, rfl⟩, ?_⟩
  · rintro _ ⟨ℓ, hℓ, rfl⟩
    rw [← hsys ℓ hℓ]
    exact (LinearEquiv.finrank_map_eq _ _)
  · rintro _ ⟨ℓ, hℓ, rfl⟩ _ ⟨m, hm, rfl⟩
    rw [hconj, MulEquiv.orderOf_eq]
    exact ⟨(MulAut.conj U).toMonoidHom.isOfFinOrder (hord ℓ hℓ m hm).1, (hord ℓ hℓ m hm).2⟩
  · rw [hconj, MulEquiv.orderOf_eq]; exact hk

omit [FiniteDimensional ℂ V] in
theorem isRealSet_mapLines (U : V ≃ₗᵢ[ℂ] V) {L : Set (Submodule ℂ V)} (h : IsRealSet L) :
    IsRealSet (mapLines U L) := by
  rintro _ ⟨ℓ₁, h₁, rfl⟩ _ ⟨ℓ₂, h₂, rfl⟩ _ ⟨ℓ₃, h₃, rfl⟩ x₁ hx₁ x₂ hx₂ x₃ hx₃
  obtain ⟨y₁, hy₁, rfl⟩ := hx₁
  obtain ⟨y₂, hy₂, rfl⟩ := hx₂
  obtain ⟨y₃, hy₃, rfl⟩ := hx₃
  simp only [linMap_apply, LinearIsometryEquiv.inner_map_map]
  exact h _ h₁ _ h₂ _ h₃ _ hy₁ _ hy₂ _ hy₃

theorem eq_of_isKSystem {k k' : ℕ} {L : Set (Submodule ℂ V)} (h : IsKSystem k L)
    (h' : IsKSystem k' L) : k = k' := by
  obtain ⟨-, -, hord, ℓ, hℓ, m, hm, hk⟩ := h
  obtain ⟨-, -, hord', ℓ', hℓ', m', hm', hk'⟩ := h'
  have := (hord' ℓ hℓ m hm).2
  have := (hord ℓ' hℓ' m' hm').2
  omega

omit [FiniteDimensional ℂ V] in
/-- The root lines of a conjugate group. -/
theorem rootLines_map_conj (U : V ≃ₗᵢ[ℂ] V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    rootLines (G.map (MulAut.conj U).toMonoidHom) = mapLines U (rootLines G) := by
  ext ℓ; constructor
  · rintro ⟨_, ⟨r, hrG, rfl⟩, hr, rfl⟩
    have hr' : IsReflection (linMap r) := by
      have := isReflection_conj U⁻¹ hr
      rw [conj_toMonoidHom_apply] at this
      simpa [mul_assoc] using this
    refine ⟨_, ⟨r, hrG, hr', rfl⟩, ?_⟩
    rw [conj_toMonoidHom_apply, range_one_sub_conj]
  · rintro ⟨_, ⟨r, hrG, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hrG, rfl⟩, isReflection_conj U hr, by
      rw [conj_toMonoidHom_apply, range_one_sub_conj]⟩

/-- Whether a group contains a reflection of order `n`. -/
def HasReflOfOrder (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (n : ℕ) : Prop :=
  ∃ r ∈ G, IsReflection (linMap r) ∧ orderOf r = n

omit [FiniteDimensional ℂ V] in
theorem hasReflOfOrder_map_conj (U : V ≃ₗᵢ[ℂ] V) {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {n : ℕ}
    (h : HasReflOfOrder G n) : HasReflOfOrder (G.map (MulAut.conj U).toMonoidHom) n := by
  obtain ⟨r, hrG, hr, hn⟩ := h
  refine ⟨_, ⟨r, hrG, rfl⟩, ?_, ?_⟩
  · rw [conj_toMonoidHom_apply]; exact isReflection_conj U hr
  · rw [show (MulAut.conj U).toMonoidHom r = MulAut.conj U r from rfl, MulEquiv.orderOf_eq, hn]

omit [FiniteDimensional ℂ V] in
theorem map_conj_symm (U : V ≃ₗᵢ[ℂ] V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    (G.map (MulAut.conj U).toMonoidHom).map (MulAut.conj U⁻¹).toMonoidHom = G := by
  rw [Subgroup.map_map]
  convert Subgroup.map_id G
  ext g x; simp [MulAut.conj_apply]

/-- No reflection of order `3` lies in a group generated by reflections in lines: determinants are
`±1`, and a reflection of order `3` has a primitive cube root of unity as determinant. -/
theorem not_hasReflOfOrder_three {L : Set (Submodule ℂ V)} (hsys : IsLineSystem L) :
    ¬ HasReflOfOrder (lineReflectionGroup L) 3 := by
  rintro ⟨r, hrG, hr, h3⟩
  let χ : (V ≃ₗᵢ[ℂ] V) →* ℂ := (powMonoidHom 2).comp (LinearMap.det.comp linMapHom)
  have hle : lineReflectionGroup L ≤ χ.ker := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    change (LinearMap.det (linMap (lineReflection ℓ))) ^ 2 = 1
    rw [det_lineReflection (hsys ℓ hℓ)]; norm_num
  have hχ : LinearMap.det (linMap r) ^ 2 = 1 := hle hrG
  obtain ⟨a, ha, ζ, -, hra, hfix⟩ := exists_root r hr
  have hmem : r ∈ reflSet a ζ := fun x => by
    have := pow_apply_of_root r ha hra hfix 1 x; simpa using this
  have hζ := isPrimitiveRoot_of_root r ha hra hfix
  have hdet := det_of_mem_reflSet' ha hmem
  rw [h3] at hζ
  rw [hdet] at hχ
  have := hζ.dvd_of_pow_eq_one 2 hχ
  norm_num at this

theorem hasReflOfOrder_two {L : Set (Submodule ℂ V)} (hsys : IsLineSystem L) {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ L) : HasReflOfOrder (lineReflectionGroup L) 2 := by
  refine ⟨_, Subgroup.subset_closure ⟨ℓ, hℓ, rfl⟩, isReflection_lineReflection (hsys ℓ hℓ),
    orderOf_eq_prime (lineReflection_mul_self ℓ ▸ (pow_two _)) fun h => ?_⟩
  have := (isReflection_lineReflection (hsys ℓ hℓ)).2
  rw [h] at this
  have h0 : (1 : End ℂ V) - linMap (1 : V ≃ₗᵢ[ℂ] V) = 0 := sub_eq_zero.mpr rfl
  rw [h0, LinearMap.range_zero, finrank_bot] at this
  exact zero_ne_one this

end Invariants

section Models

variable [FiniteDimensional ℂ V]

/-! ### Facts about the individual models -/

omit [FiniteDimensional ℂ V] in
/-- A set of lines spanned by vectors with pairwise real inner products is real. -/
theorem isRealSet_of_reps {L : Set (Submodule ℂ V)} {R : Set V}
    (hR : ∀ u ∈ R, ∀ v ∈ R, (inner ℂ u v).im = 0) (hL : ∀ ℓ ∈ L, ∃ u ∈ R, ℓ = ℂ ∙ u) :
    IsRealSet L := by
  intro ℓ₁ h₁ ℓ₂ h₂ ℓ₃ h₃ x₁ hx₁ x₂ hx₂ x₃ hx₃
  obtain ⟨u₁, hu₁, rfl⟩ := hL _ h₁
  obtain ⟨u₂, hu₂, rfl⟩ := hL _ h₂
  obtain ⟨u₃, hu₃, rfl⟩ := hL _ h₃
  obtain ⟨a₁, rfl⟩ := mem_span_singleton.mp hx₁
  obtain ⟨a₂, rfl⟩ := mem_span_singleton.mp hx₂
  obtain ⟨a₃, rfl⟩ := mem_span_singleton.mp hx₃
  have re : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => by
    conv_lhs => rw [← Complex.re_add_im z, hz]
    simp
  obtain ⟨x, hx⟩ : ∃ x : ℝ, inner ℂ u₁ u₂ = x := ⟨_, re _ (hR _ hu₁ _ hu₂)⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, inner ℂ u₂ u₃ = y := ⟨_, re _ (hR _ hu₂ _ hu₃)⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, inner ℂ u₃ u₁ = z := ⟨_, re _ (hR _ hu₃ _ hu₁)⟩
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, hx, hy, hz]
  have h : starRingEnd ℂ a₁ * a₁ = ((‖a₁‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact Complex.conj_mul' a₁
  have h2 : starRingEnd ℂ a₂ * a₂ = ((‖a₂‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact Complex.conj_mul' a₂
  have h3 : starRingEnd ℂ a₃ * a₃ = ((‖a₃‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact Complex.conj_mul' a₃
  rw [show starRingEnd ℂ a₁ * (a₂ * (x : ℂ)) * (starRingEnd ℂ a₂ * (a₃ * (y : ℂ))) *
      (starRingEnd ℂ a₃ * (a₁ * (z : ℂ))) = (starRingEnd ℂ a₁ * a₁) * (starRingEnd ℂ a₂ * a₂) *
      (starRingEnd ℂ a₃ * a₃) * ((x * y * z : ℝ) : ℂ) by push_cast; ring, h, h2, h3]
  simp only [← Complex.ofReal_mul, Complex.ofReal_im]

section Simplex

variable {n : ℕ} {b : Fin (n + 1) → V} (hb : IsSimplex b)
include hb

omit [FiniteDimensional ℂ V] in
theorem isRealSet_aLines : IsRealSet (dLines b 1) := by
  refine isRealSet_of_reps (R := {u | ∃ i j, u = b i - b j}) ?_ ?_
  · rintro _ ⟨i, j, rfl⟩ _ ⟨k, l, rfl⟩
    rw [hb.inner_sub_sub]; split_ifs <;> simp
  · rintro _ ⟨i, j, -, ζ, hζ, rfl⟩
    rw [pow_one] at hζ; subst hζ
    exact ⟨_, ⟨i, j, rfl⟩, by rw [one_smul]⟩

omit [FiniteDimensional ℂ V] in
theorem finrank_of_simplex (hspan : Submodule.span ℂ (Set.range b) = ⊤) : finrank ℂ V = n := by
  have hli := hb.linearIndependent_castSucc
  have hle : Submodule.span ℂ (Set.range b) ≤
      Submodule.span ℂ (Set.range fun i : Fin n => b i.castSucc) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    induction k using Fin.lastCases with
    | last =>
      have h0 := hb.sum_eq_zero
      rw [Fin.sum_univ_castSucc] at h0
      rw [eq_neg_of_add_eq_zero_right h0]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)
    | cast i => exact Submodule.subset_span ⟨i, rfl⟩
  rw [hspan] at hle
  rw [← finrank_top ℂ V, ← eq_top_iff.mpr hle, finrank_span_eq_card hli, Fintype.card_fin]

theorem isKSystem_aLines (hn : 2 ≤ n) : IsKSystem 3 (dLines b 1) := by
  have hnorm : ∀ i j, i ≠ j → inner ℂ (b i - (1 : ℂ) • b j) (b i - (1 : ℂ) • b j) = (2 : ℂ) :=
    fun i j hij => by rw [one_smul]; exact hb.inner_self_sub hij
  refine ⟨?_, hb.isStarClosed_dLines, ?_, ?_⟩
  · rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
    rw [pow_one] at hζ; subst hζ
    refine finrank_span_singleton fun h => ?_
    have := hnorm i j hij; rw [h, inner_zero_left] at this; norm_num at this
  · rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩ _ ⟨k, l, hkl, ζ', hζ', rfl⟩
    rw [pow_one] at hζ hζ'; subst hζ hζ'
    obtain ⟨m, hm, hm3, hpow⟩ := exists_pow_eq_one_of_three (hnorm i j hij) (hnorm k l hkl) (by
      rw [one_smul, one_smul, hb.inner_sub_sub]
      by_cases h1 : i = k <;> by_cases h2 : i = l <;> by_cases h3 : j = k <;>
        by_cases h4 : j = l <;> simp_all <;> norm_num)
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩,
      (orderOf_le_of_pow_eq_one hm hpow).trans hm3⟩
  · let i0 : Fin (n + 1) := ⟨0, by omega⟩
    let i1 : Fin (n + 1) := ⟨1, by omega⟩
    let i2 : Fin (n + 1) := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
    have h12 : i1 ≠ i2 := fun h => by simp [i1, i2, Fin.ext_iff] at h
    have h02 : i0 ≠ i2 := fun h => by simp [i0, i2, Fin.ext_iff] at h
    refine ⟨_, ⟨i0, i1, h01, 1, one_pow 1, rfl⟩, _, ⟨i1, i2, h12, 1, one_pow 1, rfl⟩,
      (orderOf_lineReflection_mul_of_inner_self_eq_two (hnorm i0 i1 h01) (hnorm i1 i2 h12)).1 ?_⟩
    rw [one_smul, one_smul, hb.inner_sub_sub, ite_eq_right h01, ite_eq_right h02, ite_eq_left rfl,
      ite_eq_right h12]
    norm_num

end Simplex

omit [FiniteDimensional ℂ V] in
/-- Three roots `g₀ - g₁`, `g₁ - ζ g₂`, `g₂ - g₀` with `Im ζ ≠ 0` make a set of lines non-real. -/
theorem not_isRealSet_of_dvecs {ι : Type*} [DecidableEq ι] {g : ι → V} (hg : Orthonormal ℂ g)
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {ζ : ℂ} (hζ : ζ.im ≠ 0)
    {L : Set (Submodule ℂ V)} (h1 : ℂ ∙ (g i - (1 : ℂ) • g j) ∈ L)
    (h2 : ℂ ∙ (g j - ζ • g k) ∈ L) (h3 : ℂ ∙ (g k - (1 : ℂ) • g i) ∈ L) : ¬ IsRealSet L := by
  intro hR
  have := hR _ h1 _ h2 _ h3 _ (mem_span_singleton_self _) _ (mem_span_singleton_self _) _
    (mem_span_singleton_self _)
  rw [inner_dvec hg, inner_dvec hg, inner_dvec hg] at this
  simp only [ite_eq_right hij, ite_eq_right hjk, ite_eq_right hik, ite_eq_right hij.symm,
    ite_eq_right hjk.symm, ite_eq_right hik.symm] at this
  simp [Complex.conj_im] at this
  exact hζ this

section Normalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι] in
theorem dLines_smul_subset {f : ι → V} {d : ι → ℂ} {m : ℕ} (hm : 0 < m) (hd : ∀ i, d i ^ m = 1) :
    dLines (fun i => d i • f i) m ⊆ dLines f m := by
  rintro _ ⟨h, j, hhj, ζ, hζ, rfl⟩
  have hd0 : d h ≠ 0 := fun h0 => by
    have := hd h; rw [h0, zero_pow hm.ne'] at this; norm_num at this
  have hc : starRingEnd ℂ (d h) * d h = 1 := by
    rw [Complex.conj_mul', norm_eq_one_of_pow hm (hd h)]; simp
  refine ⟨h, j, hhj, starRingEnd ℂ (d h) * ζ * d j, ?_, ?_⟩
  · rw [mul_pow, mul_pow, ← map_pow, hd h, hd j, hζ, map_one]; ring
  · rw [show d h • f h - ζ • (d j • f j) =
        d h • (f h - (starRingEnd ℂ (d h) * ζ * d j) • f j) by
      rw [smul_sub, smul_smul, smul_smul]
      congr 2; linear_combination (-(ζ * d j)) * hc]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hd0) _

omit [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι] in
theorem dLines_smul {f : ι → V} {d : ι → ℂ} {m : ℕ} (hm : 0 < m) (hd : ∀ i, d i ^ m = 1) :
    dLines (fun i => d i • f i) m = dLines f m := by
  refine subset_antisymm (dLines_smul_subset hm hd) ?_
  have hc : ∀ i, starRingEnd ℂ (d i) * d i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow hm (hd i)]; simp
  have := dLines_smul_subset (f := fun i => d i • f i) (d := fun i => starRingEnd ℂ (d i)) hm
    (fun i => by rw [← map_pow, hd i, map_one])
  simpa [smul_smul, hc] using this

omit [FiniteDimensional ℂ V] in
theorem bLines_smul {f : Fin 4 → V} {d : Fin 4 → ℂ} (hd : ∀ i, d i ^ 4 = 1) :
    bLines (fun i => d i • f i) 4 = bLines f 4 := by
  rw [bLines, bLines, dLines_smul (by norm_num) hd]
  congr 1
  ext ℓ; constructor
  · rintro ⟨i, rfl⟩
    have hd0 : d i ≠ 0 := fun h0 => by have := hd i; rw [h0] at this; norm_num at this
    exact ⟨i, (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hd0) _).symm⟩
  · rintro ⟨i, rfl⟩
    have hd0 : d i ≠ 0 := fun h0 => by have := hd i; rw [h0] at this; norm_num at this
    exact ⟨i, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hd0) _⟩

omit [FiniteDimensional ℂ V] in
theorem patternLines_smul {f : Fin 4 → V} {d : Fin 4 → ℂ} (hd : ∀ i, d i ^ 4 = 1) (P : ℂ → Prop) :
    patternLines (fun i => d i • f i) P =
      patternLines f (fun p => P (p * ∏ i, starRingEnd ℂ (d i))) := by
  have hc : ∀ i, starRingEnd ℂ (d i) * d i = 1 := fun i => conj_mul_of_pow_four (hd i)
  ext ℓ; constructor
  · rintro ⟨η, hη, hP, rfl⟩
    refine ⟨fun i => η i * d i, fun i => by rw [mul_pow, hη, hd, one_mul], ?_, ?_⟩
    · convert hP using 1
      rw [Finset.prod_mul_distrib, mul_assoc, ← Finset.prod_mul_distrib]
      simp [mul_comm (d _), hc]
    · simp [patternVec, smul_smul]
  · rintro ⟨ζ, hζ, hP, rfl⟩
    refine ⟨fun i => ζ i * starRingEnd ℂ (d i), fun i => by
      rw [mul_pow, hζ, ← map_pow, hd, map_one, one_mul], ?_, ?_⟩
    · rw [Finset.prod_mul_distrib]; exact hP
    · simp only [patternVec, smul_smul, mul_assoc, hc, mul_one]

omit [FiniteDimensional ℂ V] in
theorem orthonormal_smul_units {ι : Type*} {f : ι → V} (hf : Orthonormal ℂ f) {d : ι → ℂ}
    (hd : ∀ i, starRingEnd ℂ (d i) * d i = 1) : Orthonormal ℂ (fun i => d i • f i) := by
  classical
  rw [orthonormal_iff_ite] at hf ⊢
  intro i j
  rw [inner_smul_left, inner_smul_right, hf]
  split_ifs with h
  · subst h; rw [mul_one, hd]
  · simp

omit [FiniteDimensional ℂ V] in
theorem span_smul_eq {ι : Type*} {f : ι → V} {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    Submodule.span ℂ (Set.range fun i => d i • f i) = Submodule.span ℂ (Set.range f) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have := Submodule.smul_mem (Submodule.span ℂ (Set.range fun i => d i • f i)) (d i)⁻¹
      (Submodule.subset_span ⟨i, rfl⟩)
    rwa [smul_smul, inv_mul_cancel₀ (hd i), one_smul] at this

omit [FiniteDimensional ℂ V] in
/-- `N₄(f, c) = N₄(f', 1)` for `f' = (c f₀, f₁, f₂, f₃)`. -/
theorem n4Model_normalize {f : Fin 4 → V} {c : ℂ} (hc : c ^ 4 = 1) :
    n4Model (fun i => (if i = 0 then c else 1) • f i) 1 = n4Model f c := by
  have hd : ∀ i : Fin 4, (if i = 0 then c else 1) ^ 4 = 1 := fun i => by split_ifs <;> simp [hc]
  rw [n4Model, n4Model, dLines_smul (by norm_num) hd, patternLines_smul hd]
  congr 2
  funext p
  rw [Fin.prod_univ_four]
  simp only [ite_true, show (1 : Fin 4) ≠ 0 by simp, show (2 : Fin 4) ≠ 0 by simp,
    show (3 : Fin 4) ≠ 0 by simp, ite_false, map_one, mul_one]
  have hcc := conj_mul_of_pow_four hc
  apply propext; constructor
  · intro h; linear_combination c * h - p * hcc
  · rintro rfl; rw [mul_comm]; exact hcc

omit [FiniteDimensional ℂ V] in
/-- `O₄(f, -1) = O₄(f', 1)` for `f' = (i f₀, f₁, f₂, f₃)`. -/
theorem o4Model_normalize {f : Fin 4 → V} :
    o4Model (fun i => (if i = 0 then Complex.I else 1) • f i) 1 = o4Model f (-1) := by
  have hI : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hd : ∀ i : Fin 4, (if i = 0 then Complex.I else 1) ^ 4 = 1 := fun i => by
    split_ifs <;> simp [hI]
  rw [o4Model, o4Model, bLines_smul hd, patternLines_smul hd]
  congr 2
  funext p
  rw [Fin.prod_univ_four]
  simp only [ite_true, show (1 : Fin 4) ≠ 0 by simp,
    show (2 : Fin 4) ≠ 0 by simp, show (3 : Fin 4) ≠ 0 by simp, ite_false, map_one, mul_one,
    Complex.conj_I]
  apply propext; constructor
  · intro h; linear_combination -h + (p ^ 2) * Complex.I_sq
  · intro h; linear_combination -h + (p ^ 2) * Complex.I_sq

omit [FiniteDimensional ℂ V] in
/-- The frame `f` together with a nonzero vector `w ⊥ f` spanning `V`: `dim V = n + 1`. -/
theorem finrank_frame_add {n : ℕ} {f : Fin n → V} (hf : Orthonormal ℂ f) {w : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hw : w ≠ 0)
    (hspan : Submodule.span ℂ (Set.range f ∪ {w}) = ⊤) : finrank ℂ V = n + 1 := by
  let g : Fin (n + 1) → V := Fin.cons w f
  have hg0 : ∀ i, g i ≠ 0 := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hw
    · exact hf.ne_zero j
  have hgo : Pairwise fun i j => inner ℂ (g i) (g j) = 0 := by
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hij
    · simp only [g, Fin.cons_zero, Fin.cons_succ]; rw [← inner_conj_symm, hfw, map_zero]
    · simp only [g, Fin.cons_zero, Fin.cons_succ]; exact hfw i'
    · simp only [g, Fin.cons_succ]
      exact hf.2 fun h => hij (by rw [h])
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hg0 hgo
  have hr : Set.range g = Set.range f ∪ {w} := by
    rw [Fin.range_cons, Set.union_singleton]
  rw [← finrank_top ℂ V, ← hspan, ← hr, finrank_span_eq_card hli, Fintype.card_fin]

omit [FiniteDimensional ℂ V] in
theorem finrank_frame_zero {n : ℕ} {f : Fin n → V} (hf : Orthonormal ℂ f)
    (hspan : Submodule.span ℂ (Set.range f ∪ {0}) = ⊤) : finrank ℂ V = n := by
  rw [Set.union_singleton, Submodule.span_insert_zero] at hspan
  rw [← finrank_top ℂ V, ← hspan, finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]

/-- `H₃` is a `5`-system. -/
theorem isKSystem_h3Lines {e0 e1 u : V} (h3 : finrank ℂ V = 3) (hst : IsStarFrame e0 e1)
    (hu : IsStarDir e0 e1 u) : IsKSystem 5 (h3Lines e0 e1 u) := by
  have hb := h3_basis_orthonormal hst hu
  have hspan := hb.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, h3])
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [h3]; norm_num)
  have hspec := lineReflectionGroup_spec (finite_h3Lines hst hu) (isLineSystem_h3Lines hst hu)
    (isStarClosed_h3Lines hst hu h3) (not_isDecomposable_h3Lines hst hu) (sSup_h3Lines hst hu hspan)
  have : Finite (lineReflectionGroup (h3Lines e0 e1 u)) := hspec.1.1
  obtain ⟨k, -, hk5, hK, -, -, -⟩ := isKSystem_rootLines_of_primitive hspec.1
    (isPrimitive_h3Lines hst hu h3 hspan) (by rw [h3])
    (fun r hr hrr => by rw [hspec.2.2 r hr hrr]; norm_num)
  rw [rootLines_h3Lines hst hu h3 hspan] at hK
  -- The star lines `e₀ - e₁` and `e₀ - ζ e₁` give order `5`.
  have h5n : zeta5 ^ 5 = 1 := zeta5_pow_five
  have hnz : ‖zeta5‖ = 1 := norm_eq_one_of_pow (by norm_num) h5n
  have hn1 : inner ℂ (e0 - zeta5 ^ 0 • e1) (e0 - zeta5 ^ 0 • e1) = (2 : ℂ) := by
    rw [pow_zero, one_smul, inner_sub_left, inner_sub_right, inner_sub_right, hst.e00, hst.e01,
      hst.e10, hst.e11]; norm_num
  have hc : zeta5 * starRingEnd ℂ zeta5 = 1 := by rw [Complex.mul_conj', hnz]; simp
  have hn2 : inner ℂ (e0 - zeta5 ^ 1 • e1) (e0 - zeta5 ^ 1 • e1) = (2 : ℂ) := by
    simp only [pow_one, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hst.e00,
      hst.e11, hst.e01, hst.e10]
    linear_combination hc
  have m1 : ℂ ∙ (e0 - zeta5 ^ 0 • e1) ∈ h3Lines e0 e1 u :=
    Or.inl (Or.inl (mem_dLines_star_iff.mpr ⟨0, rfl⟩))
  have m2 : ℂ ∙ (e0 - zeta5 ^ 1 • e1) ∈ h3Lines e0 e1 u :=
    Or.inl (Or.inl (mem_dLines_star_iff.mpr ⟨1, rfl⟩))
  have hord := (orderOf_lineReflection_mul_of_inner_self_eq_two hn1 hn2).2.2 (Or.inl (by
    simp only [pow_zero, one_smul, pow_one, inner_sub_left, inner_sub_right, inner_smul_right,
      hst.e00, hst.e11, hst.e01, hst.e10]
    rw [show (1 : ℂ) - 0 - zeta5 * (0 - 1) = 1 + zeta5 by ring, normSq_one_add_zeta5]))
  have hle := (hK.2.2.1 _ m1 _ m2).2
  rw [hord] at hle
  obtain rfl : k = 5 := by omega
  exact hK

/-- `J₃^{(5)}` is not real: `(π e₀, h₁')(h₁', h₃')(h₃', π e₀) = 1 + τ ω`. -/
theorem not_isRealSet_j3Lines {e0 e1 u : V} (h3 : finrank ℂ V = 3) (hst : IsStarFrame e0 e1)
    (hu : IsStarDir e0 e1 u) : ¬ IsRealSet (j3Lines e0 e1 u) := by
  obtain ⟨e, he, -, hL⟩ := exists_j5Lattice_eq h3 hst hu
  rw [hL]
  intro hR
  have := hR _ ⟨_, ⟨by simpa using smul_e_mem (e := e) tauEis.one_mem 0, inner_pe_self he 0⟩, rfl⟩
    _ ⟨_, ⟨glueA_mem, inner_glueA_self he⟩, rfl⟩ _ ⟨_, ⟨glueB_mem, inner_glueB_self he⟩, rfl⟩
    _ (Submodule.mem_span_singleton_self _) _ (Submodule.mem_span_singleton_self _)
    _ (Submodule.mem_span_singleton_self _)
  rw [← inner_conj_symm, inner_glueA_pe he, conj_h1c, inner_glueA_glueB he,
    inner_glueB_pe he] at this
  rw [show h1c 0 * omega * starRingEnd ℂ (h3c 0) = 1 + tau * omega by
    simp only [h1c, h3c, Matrix.cons_val_zero, map_add, conj_tau, conj_omega]
    linear_combination -omega_sq] at this
  rw [show tau = (((1 + √5) / 2 : ℝ) : ℂ) from rfl] at this
  simp [omega, Complex.mul_im] at this
  have : 0 < √3 := by positivity
  have : 0 < √5 := by positivity
  nlinarith

end Normalization

end Models

/-- A frame in which `N₄(g, c)` is `N₄(f', 1)`. -/
theorem exists_n4_frame [FiniteDimensional ℂ V] {g : Fin 4 → V} (hg : Orthonormal ℂ g)
    (hspan : Submodule.span ℂ (Set.range g) = ⊤) {c : ℂ} (hc : c ^ 4 = 1) :
    ∃ f' : Fin 4 → V, Orthonormal ℂ f' ∧ Submodule.span ℂ (Set.range f') = ⊤ ∧
      n4Model g c = n4Model f' 1 := by
  set d : Fin 4 → ℂ := fun i => if i = 0 then c else 1
  have hd1 : ∀ i, starRingEnd ℂ (d i) * d i = 1 := fun i => by
    simp only [d]; split_ifs
    · exact conj_mul_of_pow_four hc
    · simp
  have hd0 : ∀ i, d i ≠ 0 := fun i h => by have := hd1 i; rw [h, mul_zero] at this; simp at this
  exact ⟨_, orthonormal_smul_units hg hd1, by rw [span_smul_eq hd0, hspan],
    (n4Model_normalize hc).symm⟩

/-- A frame in which `O₄(g, ε)` is the line system of the lattice `O₄`. -/
theorem exists_o4_frame [FiniteDimensional ℂ V] {g : Fin 4 → V} (hg : Orthonormal ℂ g)
    (hspan : Submodule.span ℂ (Set.range g) = ⊤) {ε : ℂ} (hε : ε ^ 2 = 1) :
    ∃ f' : Fin 4 → V, Orthonormal ℂ f' ∧ Submodule.span ℂ (Set.range f') = ⊤ ∧
      o4Model g ε = latticeLines (o4Lattice f') := by
  have hε' : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
  rcases mul_eq_zero.mp hε' with h | h
  · rw [sub_eq_zero.mp h]; exact ⟨g, hg, hspan, o4Model_eq_latticeLines hg⟩
  · set d : Fin 4 → ℂ := fun i => if i = 0 then Complex.I else 1
    have hd1 : ∀ i, starRingEnd ℂ (d i) * d i = 1 := fun i => by
      simp only [d]; split_ifs
      · rw [Complex.conj_I]; simp
      · simp
    have hd0 : ∀ i, d i ≠ 0 := fun i h => by
      have := hd1 i; rw [h, mul_zero] at this; simp at this
    refine ⟨_, orthonormal_smul_units hg hd1, by rw [span_smul_eq hd0, hspan], ?_⟩
    rw [eq_neg_of_add_eq_zero_left h, ← o4Model_normalize]
    exact o4Model_eq_latticeLines (orthonormal_smul_units hg hd1)

section Final

variable [FiniteDimensional ℂ V]

/-! ### The primitive groups of rank at least three are pairwise non-conjugate -/

/-- The types of the primitive reflection groups of rank at least `3`: `W(A_n)`, the groups of
the exceptional `3`-, `4`- and `5`-systems, and `W(L₃)`, `W(M₃)`, `W(L₄)`. -/
inductive PrimType
  | A | E6 | E7 | E8 | K5 | K6 | J34 | F4 | N4 | O4 | H3 | J35 | H4 | L3 | M3 | L4
  deriving DecidableEq

/-- `G` is the group of type `t` with respect to some frame, in the models of the
classification theorem; the frames span `V`. -/
def IsPrimGroup (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : PrimType → Prop
  | .A => ∃ n, 2 ≤ n ∧ ∃ b : Fin (n + 1) → V, IsSimplex b ∧
      Submodule.span ℂ (Set.range b) = ⊤ ∧ G = lineReflectionGroup (dLines b 1)
  | .E6 => ∃ f : Fin 5 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (3 / 4 : ℂ) ∧ Submodule.span ℂ (Set.range f ∪ {w}) = ⊤ ∧
      G = lineReflectionGroup (latticeLines (dPlusLattice f w))
  | .E7 => ∃ f : Fin 6 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (1 / 2 : ℂ) ∧ Submodule.span ℂ (Set.range f ∪ {w}) = ⊤ ∧
      G = lineReflectionGroup (latticeLines (dPlusLattice f w))
  | .E8 => ∃ f : Fin 8 → V, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧
      G = lineReflectionGroup (latticeLines (dPlusLattice f 0))
  | .K5 => ∃ f : Fin 4 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (2 / 3 : ℂ) ∧ Submodule.span ℂ (Set.range f ∪ {w}) = ⊤ ∧
      G = lineReflectionGroup (latticeLines (dOmegaLattice f w))
  | .K6 => ∃ f : Fin 6 → V, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧
      G = lineReflectionGroup (latticeLines (dOmegaLattice f 0))
  | .J34 => ∃ g : Fin 3 → V, Orthonormal ℂ g ∧ Submodule.span ℂ (Set.range g) = ⊤ ∧
      ∃ μ : ℂ, (μ = lam ∨ μ = starRingEnd ℂ lam) ∧ G = lineReflectionGroup (j3Model g μ)
  | .F4 => ∃ g : Fin 4 → V, Orthonormal ℂ g ∧ Submodule.span ℂ (Set.range g) = ⊤ ∧
      G = lineReflectionGroup (f4Model g)
  | .N4 => ∃ g : Fin 4 → V, Orthonormal ℂ g ∧ Submodule.span ℂ (Set.range g) = ⊤ ∧
      ∃ c : ℂ, c ^ 4 = 1 ∧ G = lineReflectionGroup (n4Model g c)
  | .O4 => ∃ g : Fin 4 → V, Orthonormal ℂ g ∧ Submodule.span ℂ (Set.range g) = ⊤ ∧
      ∃ ε : ℂ, ε ^ 2 = 1 ∧ G = lineReflectionGroup (o4Model g ε)
  | .H3 => finrank ℂ V = 3 ∧ ∃ e0 e1 u : V, IsStarFrame e0 e1 ∧ IsStarDir e0 e1 u ∧
      G = lineReflectionGroup (h3Lines e0 e1 u)
  | .J35 => finrank ℂ V = 3 ∧ ∃ e0 e1 u : V, IsStarFrame e0 e1 ∧ IsStarDir e0 e1 u ∧
      G = lineReflectionGroup (j3Lines e0 e1 u)
  | .H4 => finrank ℂ V = 4 ∧ ∃ e0 e1 p0 p2 : V, IsStarFrame e0 e1 ∧ IsStarDir e0 e1 p0 ∧
      IsStarDir e0 e1 p2 ∧ inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ) ∧
      G = lineReflectionGroup (h4Lines e0 e1 p0 p2)
  | .L3 => ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧
      G = reflGroup (l3Lines f) ∅
  | .M3 => ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧
      G = reflGroup (l3Lines f) (dLines f 3)
  | .L4 => ∃ f : Fin 4 → V, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧
      G = reflGroup (l4Lines f) ∅

/-- A list of invariants, with `none` for those not used. -/
structure Sig where
  dim : Option ℕ
  o3 : Bool
  o2 : Bool
  k : Option ℕ
  real : Option Bool
  h45 : Option Bool
  orth4 : Option Bool
  orth5 : Option Bool

/-- The invariants of the groups of each type in dimension `d`: dimension, reflections of order
`3` and `2`, the maximal order `k` of `r_ℓ r_m`, realness, three lines at `45°`, and four or five
pairwise orthogonal lines. -/
def sig (d : ℕ) : PrimType → Sig
  | .A => ⟨none, false, true, some 3, some true, none, if d ≤ 6 then some false else none,
      if d ≤ 8 then some false else none⟩
  | .E6 => ⟨some 6, false, true, none, some true, none, some true, none⟩
  | .E7 => ⟨some 7, false, true, none, some true, none, none, some true⟩
  | .E8 => ⟨some 8, false, true, none, some true, none, none, some true⟩
  | .K5 => ⟨some 5, false, true, none, some false, none, none, none⟩
  | .K6 => ⟨some 6, false, true, none, some false, none, none, none⟩
  | .J34 => ⟨some 3, false, true, some 4, none, none, none, none⟩
  | .F4 => ⟨some 4, false, true, some 4, some true, none, none, none⟩
  | .N4 => ⟨some 4, false, true, none, some false, some false, none, none⟩
  | .O4 => ⟨some 4, false, true, none, some false, some true, none, none⟩
  | .H3 => ⟨some 3, false, true, some 5, some true, none, none, none⟩
  | .J35 => ⟨some 3, false, true, some 5, some false, none, none, none⟩
  | .H4 => ⟨some 4, false, true, some 5, some true, none, none, none⟩
  | .L3 => ⟨some 3, true, false, none, none, none, none, none⟩
  | .M3 => ⟨some 3, true, true, none, none, none, none, none⟩
  | .L4 => ⟨some 4, true, false, none, none, none, none, none⟩

/-- `G` has the invariants `s`. -/
structure Realizes (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (s : Sig) : Prop where
  dim : ∀ n, s.dim = some n → finrank ℂ V = n
  o3 : HasReflOfOrder G 3 ↔ s.o3 = true
  o2 : HasReflOfOrder G 2 ↔ s.o2 = true
  k : ∀ k, s.k = some k → IsKSystem k (rootLines G)
  real : ∀ b, s.real = some b → (IsRealSet (rootLines G) ↔ b = true)
  h45 : ∀ b, s.h45 = some b → (Has45Triple (rootLines G) ↔ b = true)
  orth4 : ∀ b, s.orth4 = some b → (HasOrthSet 4 (rootLines G) ↔ b = true)
  orth5 : ∀ b, s.orth5 = some b → (HasOrthSet 5 (rootLines G) ↔ b = true)

theorem realizes_map_conj (U : V ≃ₗᵢ[ℂ] V) {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {s : Sig}
    (h : Realizes G s) : Realizes (G.map (MulAut.conj U).toMonoidHom) s := by
  have back : ∀ {n}, HasReflOfOrder (G.map (MulAut.conj U).toMonoidHom) n → HasReflOfOrder G n :=
    fun hn => by
      have := hasReflOfOrder_map_conj U⁻¹ hn
      rwa [map_conj_symm] at this
  have hsymm : ∀ L : Set (Submodule ℂ V), mapLines U.symm (mapLines U L) = L := mapLines_symm U
  have hR := rootLines_map_conj U G
  refine ⟨h.dim, ⟨fun hn => h.o3.mp (back hn), fun hb => hasReflOfOrder_map_conj U (h.o3.mpr hb)⟩,
    ⟨fun hn => h.o2.mp (back hn), fun hb => hasReflOfOrder_map_conj U (h.o2.mpr hb)⟩,
    fun k hk => hR ▸ isKSystem_mapLines U (h.k k hk), fun b hb => ?_, fun b hb => ?_,
    fun b hb => ?_, fun b hb => ?_⟩
  · rw [hR, ← h.real b hb]
    exact ⟨fun hR => hsymm (rootLines G) ▸ isRealSet_mapLines U.symm hR, isRealSet_mapLines U⟩
  · rw [hR, ← h.h45 b hb]
    exact ⟨fun hR => hsymm (rootLines G) ▸ has45Triple_mapLines U.symm hR, has45Triple_mapLines U⟩
  · rw [hR, ← h.orth4 b hb]
    exact ⟨fun hR => hsymm (rootLines G) ▸ hasOrthSet_mapLines U.symm hR, hasOrthSet_mapLines U⟩
  · rw [hR, ← h.orth5 b hb]
    exact ⟨fun hR => hsymm (rootLines G) ▸ hasOrthSet_mapLines U.symm hR, hasOrthSet_mapLines U⟩

/-- Two lists of invariants of one group in dimension `d` agree where both are known. -/
def Compat (d : ℕ) (s s' : Sig) : Prop :=
  (∀ n, s.dim = some n → n = d) ∧ (∀ n, s'.dim = some n → n = d) ∧ s.o3 = s'.o3 ∧
    s.o2 = s'.o2 ∧ (∀ k k', s.k = some k → s'.k = some k' → k = k') ∧
    (∀ b b', s.real = some b → s'.real = some b' → b = b') ∧
    (∀ b b', s.h45 = some b → s'.h45 = some b' → b = b') ∧
    (∀ b b', s.orth4 = some b → s'.orth4 = some b' → b = b') ∧
    (∀ b b', s.orth5 = some b → s'.orth5 = some b' → b = b')

theorem compat_of_realizes {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {s s' : Sig} (h : Realizes G s)
    (h' : Realizes G s') : Compat (finrank ℂ V) s s' := by
  have bool : ∀ {P : Prop} {b b' : Bool}, (P ↔ b = true) → (P ↔ b' = true) → b = b' :=
    fun h1 h2 => Bool.eq_iff_iff.mpr (h1.symm.trans h2)
  refine ⟨fun n hn => (h.dim n hn).symm, fun n hn => (h'.dim n hn).symm, bool h.o3 h'.o3,
    bool h.o2 h'.o2, fun k k' hk hk' => eq_of_isKSystem (h.k k hk) (h'.k k' hk'),
    fun b b' hb hb' => bool (h.real b hb) (h'.real b' hb'),
    fun b b' hb hb' => bool (h.h45 b hb) (h'.h45 b' hb'),
    fun b b' hb hb' => bool (h.orth4 b hb) (h'.orth4 b' hb'),
    fun b b' hb hb' => bool (h.orth5 b hb) (h'.orth5 b' hb')⟩

/-- The invariants separate the types. -/
theorem not_compat (d : ℕ) {t t' : PrimType} (hne : t ≠ t') : ¬ Compat d (sig d t) (sig d t') := by
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  cases t <;> cases t' <;>
    first
    | exact hne rfl
    | exact Bool.noConfusion h3
    | exact Bool.noConfusion h4
    | (have e1 := h1 _ rfl; have e2 := h2 _ rfl; omega)
    | (have := h5 _ _ rfl rfl; omega)
    | exact Bool.noConfusion (h6 _ _ rfl rfl)
    | exact Bool.noConfusion (h7 _ _ rfl rfl)
    | (obtain rfl := h2 _ rfl; exact Bool.noConfusion (h8 false true (by simp [sig]) rfl))
    | (obtain rfl := h1 _ rfl; exact Bool.noConfusion (h8 true false rfl (by simp [sig])))
    | (obtain rfl := h2 _ rfl; exact Bool.noConfusion (h9 false true (by simp [sig]) rfl))
    | (obtain rfl := h1 _ rfl; exact Bool.noConfusion (h9 true false rfl (by simp [sig])))

theorem realizes_lineGroup {L : Set (Submodule ℂ V)} (hsys : IsLineSystem L) {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ L) (hroot : rootLines (lineReflectionGroup L) = L) {s : Sig} (ho3 : s.o3 = false)
    (ho2 : s.o2 = true) (hdim : ∀ n, s.dim = some n → finrank ℂ V = n)
    (hk : ∀ k, s.k = some k → IsKSystem k L)
    (hreal : ∀ b, s.real = some b → (IsRealSet L ↔ b = true))
    (h45 : ∀ b, s.h45 = some b → (Has45Triple L ↔ b = true))
    (h4 : ∀ b, s.orth4 = some b → (HasOrthSet 4 L ↔ b = true))
    (h5 : ∀ b, s.orth5 = some b → (HasOrthSet 5 L ↔ b = true)) :
    Realizes (lineReflectionGroup L) s := by
  refine ⟨hdim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho3]; simp [not_hasReflOfOrder_three hsys]
  · rw [ho2]; simpa using hasReflOfOrder_two hsys hℓ
  all_goals rwa [hroot]

theorem realizes_reflGroup {T D : Set (Submodule ℂ V)} {s : Sig}
    (ho3 : HasReflOfOrder (reflGroup T D) 3) (ho3s : s.o3 = true)
    (ho2 : HasReflOfOrder (reflGroup T D) 2 ↔ s.o2 = true)
    (hdim : ∀ n, s.dim = some n → finrank ℂ V = n) (hk : s.k = none) (hreal : s.real = none)
    (h45 : s.h45 = none) (h4 : s.orth4 = none) (h5 : s.orth5 = none) :
    Realizes (reflGroup T D) s :=
  ⟨hdim, by rw [ho3s]; simpa using ho3, ho2, by simp [hk], by simp [hreal], by simp [h45],
    by simp [h4], by simp [h5]⟩

omit [FiniteDimensional ℂ V] in
theorem finrank_of_frame {n : ℕ} {f : Fin n → V} (hf : Orthonormal ℂ f)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) : finrank ℂ V = n := by
  rw [← finrank_top ℂ V, ← hspan, finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]

theorem omega_im_ne : omega.im ≠ 0 := by simp [omega]

theorem I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num

/-- The order-three reflection in the line `ℂ f₀` of `L₃` or `L₄`. -/
theorem hasReflOfOrder_three_reflGroup {T D : Set (Submodule ℂ V)} {f : V}
    (hf : inner ℂ f f = (1 : ℂ)) (hT : ℂ ∙ f ∈ T) : HasReflOfOrder (reflGroup T D) 3 := by
  obtain ⟨r, hr, hr3, hra, -⟩ := exists_tref_reflection (inner_theta_smul hf)
  refine ⟨r, Subgroup.subset_closure (Or.inl ⟨hr, hr3, ?_⟩), hr, hr3⟩
  rw [hra, span_theta_smul]; exact hT

omit [FiniteDimensional ℂ V] in
theorem inner_self_of_orthonormal {ι : Type*} {f : ι → V} (hf : Orthonormal ℂ f) (i : ι) :
    inner ℂ (f i) (f i) = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, hf.1 i]; simp

/-- Each type realizes its invariants. -/
theorem realizes_of_isPrimGroup {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {t : PrimType}
    (hG : IsPrimGroup G t) : Realizes G (sig (finrank ℂ V) t) := by
  cases t
  · -- `A_n`
    obtain ⟨n, hn, b, hb, hspan, rfl⟩ := hG
    have hK := isKSystem_aLines hb hn
    obtain ⟨ℓ, hℓ, -⟩ := hK.2.2.2
    have hd := finrank_of_simplex hb hspan
    refine realizes_lineGroup hK.1 hℓ (rootLines_aGroup hb hspan) rfl rfl (fun _ h => by cases h)
      (fun k h => by cases h; exact hK) (fun _ h => by cases h; exact ⟨fun _ => rfl, fun _ =>
        isRealSet_aLines hb⟩) (fun _ h => by cases h) (fun _ h => ?_) (fun _ h => ?_)
    · simp only [sig] at h
      split_ifs at h with h6
      cases h
      refine iff_of_false (fun hO => ?_) (by simp)
      have := le_of_hasOrthSet_dLines_simplex hb hO
      rw [Fintype.card_fin] at this; omega
    · simp only [sig] at h
      split_ifs at h with h8
      cases h
      refine iff_of_false (fun hO => ?_) (by simp)
      have := le_of_hasOrthSet_dLines_simplex hb hO
      rw [Fintype.card_fin] at this; omega
  · -- `E₆`
    obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    have hM := isFrameModel_dPlusLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
      (by norm_num) hspan
    have hw0 : w ≠ 0 := by rintro rfl; rw [inner_zero_left] at hw; norm_num at hw
    refine realizes_lineGroup isLineSystem_latticeLines (hM.seeds (Or.inr rfl)) hM.rootLines_eq
      rfl rfl (fun n h => by cases h; exact finrank_frame_add hf hfw hw0 hspan)
      (fun _ h => by cases h)
      (fun b h => by cases h; exact iff_of_true (isRealSet_latticeLines_bot hM.integral) rfl)
      (fun _ h => by cases h)
      (fun b h => by cases h; exact iff_of_true (hasOrthSet_four_dPlus (by norm_num) hf w) rfl)
      (fun _ h => by cases h)
  · -- `E₇`
    obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    have hM := isFrameModel_dPlusLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
      (by norm_num) hspan
    have hw0 : w ≠ 0 := by rintro rfl; rw [inner_zero_left] at hw; norm_num at hw
    refine realizes_lineGroup isLineSystem_latticeLines (hM.seeds (Or.inr rfl)) hM.rootLines_eq
      rfl rfl (fun n h => by cases h; exact finrank_frame_add hf hfw hw0 hspan)
      (fun _ h => by cases h)
      (fun b h => by cases h; exact iff_of_true (isRealSet_latticeLines_bot hM.integral) rfl)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun b h => by cases h; exact iff_of_true (hasOrthSet_five_dPlus (by norm_num) hf w) rfl)
  · -- `E₈`
    obtain ⟨f, hf, hspan, rfl⟩ := hG
    have hspan' : Submodule.span ℂ (Set.range f ∪ {0}) = ⊤ := by
      rw [Set.union_singleton, Submodule.span_insert_zero, hspan]
    have hM := isFrameModel_dPlusLattice hf (fun _ => inner_zero_right _) (by simp) (by norm_num)
      (by norm_num) hspan'
    refine realizes_lineGroup isLineSystem_latticeLines (hM.seeds (Or.inr rfl)) hM.rootLines_eq
      rfl rfl (fun n h => by cases h; exact finrank_of_frame hf hspan)
      (fun _ h => by cases h)
      (fun b h => by cases h; exact iff_of_true (isRealSet_latticeLines_bot hM.integral) rfl)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun b h => by cases h; exact iff_of_true (hasOrthSet_five_dPlus (by norm_num) hf 0) rfl)
  · -- `K₅`
    obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    have hM := isFrameModel_dOmegaLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
      (by norm_num) hspan
    have hw0 : w ≠ 0 := by rintro rfl; rw [inner_zero_left] at hw; norm_num at hw
    refine realizes_lineGroup isLineSystem_latticeLines (hM.seeds (Or.inr rfl)) hM.rootLines_eq
      rfl rfl (fun n h => by cases h; exact finrank_frame_add hf hfw hw0 hspan)
      (fun _ h => by cases h) (fun b h => ?_) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h)
    cases h
    refine iff_of_false (not_isRealSet_of_dvecs hf (i := 0) (j := 1) (k := 2) (by simp) (by simp)
      (by simp) omega_im_ne (hM.seeds (Or.inl ⟨0, 1, by simp, 1, one_pow 3, rfl⟩))
      (hM.seeds (Or.inl ⟨1, 2, by simp, omega, omega_cube, rfl⟩))
      (hM.seeds (Or.inl ⟨2, 0, by simp, 1, one_pow 3, rfl⟩))) (by simp)
  · -- `K₆`
    obtain ⟨f, hf, hspan, rfl⟩ := hG
    have hspan' : Submodule.span ℂ (Set.range f ∪ {0}) = ⊤ := by
      rw [Set.union_singleton, Submodule.span_insert_zero, hspan]
    have hM := isFrameModel_dOmegaLattice hf (fun _ => inner_zero_right _) (by simp) (by norm_num)
      (by norm_num) hspan'
    refine realizes_lineGroup isLineSystem_latticeLines (hM.seeds (Or.inr rfl)) hM.rootLines_eq
      rfl rfl (fun n h => by cases h; exact finrank_of_frame hf hspan)
      (fun _ h => by cases h) (fun b h => ?_) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h)
    cases h
    refine iff_of_false (not_isRealSet_of_dvecs hf (i := 0) (j := 1) (k := 2) (by simp) (by simp)
      (by simp) omega_im_ne (hM.seeds (Or.inl ⟨0, 1, by simp, 1, one_pow 3, rfl⟩))
      (hM.seeds (Or.inl ⟨1, 2, by simp, omega, omega_cube, rfl⟩))
      (hM.seeds (Or.inl ⟨2, 0, by simp, 1, one_pow 3, rfl⟩))) (by simp)
  · -- `J₃^{(4)}`
    obtain ⟨g, hg, hspan, μ, hμ, rfl⟩ := hG
    have hL : IsLamRoot μ := by rcases hμ with rfl | rfl; exacts [isLamRoot_lam, isLamRoot_conj_lam]
    rw [j3Model_eq_latticeLines hL hg]
    have hK := isKSystem_j3Lines hL hg
    obtain ⟨ℓ, hℓ, -⟩ := hK.2.2.2
    exact realizes_lineGroup hK.1 hℓ (rootLines_j3 hL hg hspan) rfl rfl
      (fun n h => by cases h; exact finrank_of_frame hg hspan) (fun k h => by cases h; exact hK)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h)
  · -- `F₄`
    obtain ⟨g, hg, hspan, rfl⟩ := hG
    have hK : IsKSystem 4 (f4Model g) := (f4Model_eq_f4Lines hg).symm ▸ isKSystem_f4Lines hg
    obtain ⟨ℓ, hℓ, -⟩ := hK.2.2.2
    exact realizes_lineGroup hK.1 hℓ (rootLines_f4Model hg hspan) rfl rfl
      (fun n h => by cases h; exact finrank_of_frame hg hspan) (fun k h => by cases h; exact hK)
      (fun b h => by cases h; exact iff_of_true (isRealSet_f4Model hg) rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  · -- `N₄`
    obtain ⟨g, hg, hspan, c, hc, rfl⟩ := hG
    obtain ⟨f', hf', hspan', hmodel⟩ := exists_n4_frame hg hspan hc
    have hD : ∀ {a b : Fin 4} {ζ : ℂ}, a ≠ b → ζ ^ 4 = 1 → ℂ ∙ (g a - ζ • g b) ∈ n4Model g c :=
      fun hab hζ => Or.inl ⟨_, _, hab, _, hζ, rfl⟩
    refine realizes_lineGroup (hmodel ▸ (isKSystem_n4Model hf').1)
      (hD (a := 0) (b := 1) (by simp) (one_pow 4))
      (hmodel ▸ rootLines_n4Model hf' hspan') rfl rfl
      (fun n h => by cases h; exact finrank_of_frame hg hspan) (fun _ h => by cases h)
      (fun b h => ?_) (fun b h => ?_) (fun _ h => by cases h) (fun _ h => by cases h)
    · cases h
      refine iff_of_false (not_isRealSet_of_dvecs hg (i := 0) (j := 1) (k := 2) (by simp) (by simp)
        (by simp) (show Complex.I.im ≠ 0 by simp) (hD (by simp) (one_pow 4))
        (hD (by simp) I_pow_four)
        (hD (by simp) (one_pow 4))) (by simp)
    · cases h
      exact iff_of_false (not_has45Triple_n4Model hg hc) (by simp)
  · -- `O₄`
    obtain ⟨g, hg, hspan, ε, hε, rfl⟩ := hG
    obtain ⟨f', hf', hspan', hmodel⟩ := exists_o4_frame hg hspan hε
    have hD : ∀ {a b : Fin 4} {ζ : ℂ}, a ≠ b → ζ ^ 4 = 1 → ℂ ∙ (g a - ζ • g b) ∈ o4Model g ε :=
      fun hab hζ => Or.inl (Or.inl ⟨_, _, hab, _, hζ, rfl⟩)
    refine realizes_lineGroup (hmodel ▸ isLineSystem_latticeLines)
      (hD (a := 0) (b := 1) (by simp) (one_pow 4))
      (hmodel ▸ rootLines_o4 hf' hspan') rfl rfl
      (fun n h => by cases h; exact finrank_of_frame hg hspan) (fun _ h => by cases h)
      (fun b h => ?_) (fun b h => ?_) (fun _ h => by cases h) (fun _ h => by cases h)
    · cases h
      refine iff_of_false (not_isRealSet_of_dvecs hg (i := 0) (j := 1) (k := 2) (by simp) (by simp)
        (by simp) (show Complex.I.im ≠ 0 by simp) (hD (by simp) (one_pow 4))
        (hD (by simp) I_pow_four)
        (hD (by simp) (one_pow 4))) (by simp)
    · cases h
      exact iff_of_true (has45Triple_o4Model hg ε) rfl
  · -- `H₃`
    obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    have hb := h3_basis_orthonormal hst hu
    have hspan := hb.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, h3])
    have hK := isKSystem_h3Lines h3 hst hu
    obtain ⟨ℓ, hℓ, -⟩ := hK.2.2.2
    exact realizes_lineGroup hK.1 hℓ (rootLines_h3Lines hst hu h3 hspan) rfl rfl
      (fun n h => by cases h; exact h3) (fun k h => by cases h; exact hK)
      (fun b h => by cases h; exact iff_of_true (isRealSet_h3Lines hst hu h3) rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  · -- `J₃^{(5)}`
    obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    obtain ⟨-, hK, -, -, -, hroot⟩ := spec_j3Lines h3 hst hu
    obtain ⟨ℓ, hℓ, -⟩ := hK.2.2.2
    exact realizes_lineGroup hK.1 hℓ hroot rfl rfl
      (fun n h => by cases h; exact h3) (fun k h => by cases h; exact hK)
      (fun b h => by cases h; exact iff_of_false (not_isRealSet_j3Lines h3 hst hu) (by simp))
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  · -- `H₄`
    obtain ⟨h4, e0, e1, p0, p2, hst, h0, h2, hκ, rfl⟩ := hG
    obtain ⟨-, -, -, -, -, -, hroot⟩ := spec_h4Lines h4 hst h0 h2 hκ
    obtain ⟨hK, hR⟩ := isKSystem_h4Lines h4 hst h0 h2 hκ
    obtain ⟨ℓ, hℓ, -⟩ := hK.2.2.2
    exact realizes_lineGroup hK.1 hℓ hroot rfl rfl
      (fun n h => by cases h; exact h4) (fun k h => by cases h; exact hK)
      (fun b h => by cases h; exact iff_of_true hR rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  · -- `L₃`
    obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact realizes_reflGroup (hasReflOfOrder_three_reflGroup (inner_self_of_orthonormal hf 0)
      (Or.inl ⟨0, rfl⟩)) rfl
      ⟨fun ⟨r, hr, hrr, h2⟩ => absurd h2 (orderOf_ne_two_of_mem_reflGroup hr hrr), by simp [sig]⟩
      (fun n h => by cases h; exact finrank_of_frame hf hspan) rfl rfl rfl rfl rfl
  · -- `M₃`
    obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact realizes_reflGroup (hasReflOfOrder_three_reflGroup (inner_self_of_orthonormal hf 0)
      (Or.inl ⟨0, rfl⟩)) rfl (iff_of_true (exists_orderOf_two_mem_m3 hf) rfl)
      (fun n h => by cases h; exact finrank_of_frame hf hspan) rfl rfl rfl rfl rfl
  · -- `L₄`
    obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact realizes_reflGroup (hasReflOfOrder_three_reflGroup (inner_self_of_orthonormal hf 0)
      (Or.inl (Or.inl (Or.inl (Or.inl ⟨0, rfl⟩))))) rfl
      ⟨fun ⟨r, hr, hrr, h2⟩ => absurd h2 (orderOf_ne_two_of_mem_reflGroup hr hrr), by simp [sig]⟩
      (fun n h => by cases h; exact finrank_of_frame hf hspan) rfl rfl rfl rfl rfl

/-- **The primitive reflection groups of rank at least three are pairwise non-conjugate.** If `G`
is of type `t`, `G'` of type `t'`, and `G'` is conjugate to `G` in the unitary group, then
`t = t'`: the invariants of `sig` separate the types. -/
theorem primType_eq_of_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {t t' : PrimType}
    (hG : IsPrimGroup G t) (hG' : IsPrimGroup G' t') (U : V ≃ₗᵢ[ℂ] V)
    (h : G.map (MulAut.conj U).toMonoidHom = G') : t = t' := by
  by_contra hne
  have r := realizes_map_conj U (realizes_of_isPrimGroup hG)
  rw [h] at r
  exact not_compat _ hne (compat_of_realizes r (realizes_of_isPrimGroup hG'))

end Final

section Imprimitive

variable [FiniteDimensional ℂ V]

/-! ### Primitive groups are not conjugate to the groups `G(m, p, n)` -/

omit [FiniteDimensional ℂ V] in
/-- Conjugating `G(m, p, n)` by `u` gives `G(m, p, n)` with respect to the basis `u b`. -/
theorem map_conj_monomialGroup {ι : Type*} [Fintype ι] (u : V ≃ₗᵢ[ℂ] V)
    (b : OrthonormalBasis ι ℂ V) (m p : ℕ) :
    (monomialGroup b m p).map (MulAut.conj u).toMonoidHom = monomialGroup (b.map u) m p := by
  ext g; rw [Subgroup.mem_map]; constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨σ, θ, hθ, hp, hb⟩ := mem_monomialGroup.mp hh
    refine mem_monomialGroup.mpr ⟨σ, θ, hθ, hp, fun i => ?_⟩
    rw [conj_toMonoidHom_apply, OrthonormalBasis.map_apply, OrthonormalBasis.map_apply]
    simp [hb]
  · intro hg
    obtain ⟨σ, θ, hθ, hp, hb⟩ := mem_monomialGroup.mp hg
    refine ⟨u⁻¹ * g * u, mem_monomialGroup.mpr ⟨σ, θ, hθ, hp, fun i => ?_⟩, ?_⟩
    · have := hb i
      rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply] at this
      simp [this]
    · rw [conj_toMonoidHom_apply]; group

omit [FiniteDimensional ℂ V] in
/-- A primitive group is not conjugate to a group `G(m, p, n)`, `n ≥ 2`: these permute the lines
of the basis vectors. -/
theorem map_conj_ne_monomialGroup {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (u : V ≃ₗᵢ[ℂ] V) {ι : Type*} [Fintype ι]
    (hι : 1 < Fintype.card ι) (b : OrthonormalBasis ι ℂ V) (m p : ℕ) :
    G.map (MulAut.conj u).toMonoidHom ≠ monomialGroup b m p := by
  intro h
  have hG' : G = monomialGroup (b.map u⁻¹) m p := by
    rw [← map_conj_monomialGroup, ← h, map_conj_symm]
  apply hG
  rw [hG']
  exact isImprimitive_iff.mpr ⟨_, isSystemOfImprimitivity_monomialGroup _ m p hι⟩

section ALines

variable {n : ℕ} {b : Fin (n + 1) → V} (hb : IsSimplex b)
include hb

omit [FiniteDimensional ℂ V] hb in
theorem finite_aLines : (dLines b 1).Finite := by
  refine ((Set.finite_univ (α := Fin (n + 1) × Fin (n + 1))).image
    (fun q => ℂ ∙ (b q.1 - (1 : ℂ) • b q.2))).subset ?_
  rintro _ ⟨i, j, -, ζ, hζ, rfl⟩
  rw [pow_one] at hζ; subst hζ
  exact ⟨(i, j), Set.mem_univ _, rfl⟩

omit [FiniteDimensional ℂ V] in
theorem sSup_aLines (hspan : Submodule.span ℂ (Set.range b) = ⊤) : sSup (dLines b 1) = ⊤ := by
  refine eq_top_iff.mpr (hspan ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  -- `(n + 1) b i = ∑ j (b i - b j)`, as `∑ b j = 0`.
  have hsum : ((n + 1 : ℕ) : ℂ) • b i = ∑ j, (b i - (1 : ℂ) • b j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    simp [hb.sum_eq_zero]
  have hmem : ((n + 1 : ℕ) : ℂ) • b i ∈ sSup (dLines b 1) := by
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · exact le_sSup (show ℂ ∙ (b i - (1 : ℂ) • b j) ∈ dLines b 1 from
        ⟨i, j, hij, 1, one_pow 1, rfl⟩)
        (Submodule.mem_span_singleton_self _)
  have := Submodule.smul_mem _ (((n + 1 : ℕ) : ℂ)⁻¹) hmem
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul] at this

omit [FiniteDimensional ℂ V] in
/-- `A_n` is indecomposable: every line meets `ℂ (b 0 - b 1)` or a line `ℂ (b 0 - b i)`
non-orthogonally, and these meet `ℂ (b 0 - b 1)`. -/
theorem not_isDecomposable_aLines (hn : 1 ≤ n) : ¬ IsDecomposable (dLines b 1) := by
  let i0 : Fin (n + 1) := 0
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
  have mem : ∀ k l, k ≠ l → ℂ ∙ (b k - (1 : ℂ) • b l) ∈ dLines b 1 :=
    fun k l hkl => ⟨k, l, hkl, 1, one_pow 1, rfl⟩
  have orth : ∀ i j k l : Fin (n + 1), (ℂ ∙ (b i - (1 : ℂ) • b j)) ⟂ (ℂ ∙ (b k - (1 : ℂ) • b l)) ↔
      ((if k = i then (1 : ℂ) else 0) - (if k = j then 1 else 0) - (if l = i then 1 else 0) +
        (if l = j then 1 else 0)) = 0 := fun i j k l => by
    rw [isOrtho_iff_inner, one_smul, one_smul, hb.inner_sub_sub]
  rintro ⟨A, B, hAB, hdisj, ⟨a, ha⟩, ⟨c, hc⟩, horth⟩
  have hmem : ∀ ℓ, ℓ ∈ dLines b 1 ↔ ℓ ∈ A ∨ ℓ ∈ B := fun ℓ => by rw [← hAB]; rfl
  have same : ∀ ℓ ℓ', ℓ ∈ dLines b 1 → ℓ' ∈ dLines b 1 → ¬ ℓ ⟂ ℓ' → (ℓ ∈ A ↔ ℓ' ∈ A) := by
    intro ℓ ℓ' hℓ hℓ' hno
    constructor
    · intro hA
      rcases (hmem ℓ').mp hℓ' with h | h
      · exact h
      · exact absurd (horth ℓ hA ℓ' h) hno
    · intro hA
      rcases (hmem ℓ).mp hℓ with h | h
      · exact h
      · exact absurd (horth ℓ' hA ℓ h).symm hno
  have key : ∀ ℓ ∈ dLines b 1, (ℓ ∈ A ↔ ℂ ∙ (b i0 - (1 : ℂ) • b i1) ∈ A) := by
    rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
    rw [pow_one] at hζ; subst hζ
    by_cases hi : i = i0 ∨ i = i1
    · refine same _ _ (mem i j hij) (mem i0 i1 h01) ?_
      rw [orth]
      rcases hi with rfl | rfl
      · by_cases hj : j = i1
        · subst hj; simp [h01, h01.symm]
        · simp [hij, Ne.symm hj, h01.symm]
      · by_cases hj : j = i0
        · subst hj; simp [h01, h01.symm]; norm_num
        · simp [hij, Ne.symm hj, h01]
    · push Not at hi
      have hm := mem i0 i (Ne.symm hi.1)
      rw [same _ _ (mem i j hij) hm (by
        rw [orth]; by_cases hj : j = i0
        · subst hj; simp [hi.1, Ne.symm hi.1] ; norm_num
        · simp [Ne.symm hi.1, Ne.symm hj, hij])]
      refine same _ _ hm (mem i0 i1 h01) ?_
      rw [orth]; simp [Ne.symm hi.1, Ne.symm hi.2, h01.symm]
  have hcA : c ∈ A := (key c ((hmem c).mpr (Or.inr hc))).mpr
    ((key a ((hmem a).mpr (Or.inl ha))).mp ha)
  exact Set.disjoint_left.mp hdisj hcA hc

end ALines

omit [FiniteDimensional ℂ V] in
/-- `D_N^{(2)}` contains `2 ⌊N/2⌋` pairwise orthogonal lines `g_{2i} ± g_{2i+1}`. -/
theorem hasOrthSet_dLines_two {N : ℕ} {g : Fin N → V} (hg : Orthonormal ℂ g) :
    HasOrthSet (N / 2 * 2) (dLines g 2) := by
  let a : Fin (N / 2) → Fin N := fun k => ⟨2 * k, by omega⟩
  let c : Fin (N / 2) → Fin N := fun k => ⟨2 * k + 1, by omega⟩
  let s : Fin 2 → ℂ := ![1, -1]
  let y : Fin (N / 2) × Fin 2 → V := fun q => g (a q.1) - s q.2 • g (c q.1)
  have hac : ∀ k, a k ≠ c k := fun k h => by simp [a, c, Fin.ext_iff] at h
  have hs : ∀ t, s t ^ 2 = 1 := fun t => by fin_cases t <;> simp [s]
  have hs1 : ∀ t, ‖s t‖ = 1 := fun t => norm_eq_one_of_pow (by norm_num) (hs t)
  have hn : ∀ x z : Fin (N / 2), x ≠ z → a x ≠ a z ∧ a x ≠ c z ∧ c x ≠ a z ∧ c x ≠ c z := by
    intro x z hxz
    have hv : x.val ≠ z.val := fun h => hxz (Fin.ext h)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp [a, c, Fin.ext_iff] at h
    all_goals omega
  have hy : ∀ q q', q ≠ q' → inner ℂ (y q) (y q') = 0 := by
    rintro ⟨k1, k2⟩ ⟨l1, l2⟩ hq
    simp only [y]
    rw [inner_dvec hg]
    by_cases e : k1 = l1
    · subst e
      have h2 : k2 ≠ l2 := fun h => hq (by rw [h])
      rw [ite_eq_left rfl, ite_eq_right (hac k1), ite_eq_right (hac k1).symm, ite_eq_left rfl]
      fin_cases k2 <;> fin_cases l2 <;> simp_all [s]
    · obtain ⟨n1, n2, n3, n4⟩ := hn k1 l1 e
      simp [n1, n2, n3, n4]
  refine ⟨y ∘ finProdFinEquiv.symm, fun k => ⟨_, _, hac _, _, hs _, rfl⟩, fun k h => ?_,
    fun k l hkl => hy _ _ fun h => hkl (finProdFinEquiv.symm.injective h)⟩
  have := inner_dvec_self hg (hac (finProdFinEquiv.symm k).1) (hs1 (finProdFinEquiv.symm k).2)
  simp only [Function.comp_apply, y] at h
  rw [h, inner_zero_left] at this; norm_num at this

/-- `W(A_n)` is primitive for `n ≥ 4`: otherwise `A_n` would contain `D_n^{(2)}`, which has
`2 ⌊n/2⌋ > (n + 1)/2` pairwise orthogonal lines. -/
theorem isPrimitive_aLines {n : ℕ} {b : Fin (n + 1) → V} (hb : IsSimplex b) (hn : 4 ≤ n)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) :
    IsPrimitive (linMaps (lineReflectionGroup (dLines b 1) : Set (V ≃ₗᵢ[ℂ] V))) := fun himp => by
  have hd := finrank_of_simplex hb hspan
  have hK := isKSystem_aLines hb (by omega)
  obtain ⟨b', hD, -⟩ := bLines_of_imprimitive_of_isRealSet (finite_aLines (b := b)) hK.1 hK.2.1
    (not_isDecomposable_aLines hb (by omega)) (sSup_aLines hb hspan) (by omega)
    (isRealSet_aLines hb) himp
  obtain ⟨x, hx, hx0, horth⟩ := hasOrthSet_dLines_two b'.orthonormal
  have := le_of_hasOrthSet_dLines_simplex hb ⟨x, fun k => hD (hx k), hx0, horth⟩
  rw [Fintype.card_fin, hd] at this
  omega

/-- The primitive groups of the list are primitive (`W(A_n)` for `n ≥ 4`). -/
theorem isPrimitive_of_isPrimGroup {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {t : PrimType}
    (hG : IsPrimGroup G t) (hA : t = .A → 4 ≤ finrank ℂ V) :
    IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  cases t
  · obtain ⟨n, -, b, hb, hspan, rfl⟩ := hG
    exact isPrimitive_aLines hb (finrank_of_simplex hb hspan ▸ hA rfl) hspan
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact (isFrameModel_dPlusLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
      (by norm_num) hspan).isPrimitive
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact (isFrameModel_dPlusLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
      (by norm_num) hspan).isPrimitive
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact (isFrameModel_dPlusLattice hf (fun _ => inner_zero_right _) (by simp) (by norm_num)
      (by norm_num) (by rw [Set.union_singleton, Submodule.span_insert_zero, hspan])).isPrimitive
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact (isFrameModel_dOmegaLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
      (by norm_num) hspan).isPrimitive
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact (isFrameModel_dOmegaLattice hf (fun _ => inner_zero_right _) (by simp) (by norm_num)
      (by norm_num) (by rw [Set.union_singleton, Submodule.span_insert_zero, hspan])).isPrimitive
  · obtain ⟨g, hg, hspan, μ, hμ, rfl⟩ := hG
    have hL : IsLamRoot μ := by rcases hμ with rfl | rfl; exacts [isLamRoot_lam, isLamRoot_conj_lam]
    rw [j3Model_eq_latticeLines hL hg]
    exact isPrimitive_j3 hL hg hspan
  · obtain ⟨g, hg, hspan, rfl⟩ := hG
    exact isPrimitive_f4Model hg hspan
  · obtain ⟨g, hg, hspan, c, hc, rfl⟩ := hG
    obtain ⟨f', hf', hspan', hmodel⟩ := exists_n4_frame hg hspan hc
    rw [hmodel]; exact isPrimitive_n4Model hf' hspan'
  · obtain ⟨g, hg, hspan, ε, hε, rfl⟩ := hG
    obtain ⟨f', hf', hspan', hmodel⟩ := exists_o4_frame hg hspan hε
    rw [hmodel]; exact isPrimitive_o4 hf' hspan'
  · obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    exact isPrimitive_h3Lines hst hu h3
      ((h3_basis_orthonormal hst hu).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, h3]))
  · obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    exact (spec_j3Lines h3 hst hu).2.2.2.2.1
  · obtain ⟨h4, e0, e1, p0, p2, hst, h0, h2, hκ, rfl⟩ := hG
    exact (spec_h4Lines h4 hst h0 h2 hκ).2.2.2.2.2.1
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact (spec_l3 hf hspan).2.2
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact (spec_m3 hf hspan).2.2
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact (spec_l4 hf hspan).2.2

/-- **The primitive groups of rank at least three are not conjugate to the groups `G(m, p, n)`**
(`W(A_n)` for `n ≥ 4`; `W(A₂) ≅ G(3, 3, 2)` and `W(A₃) ≅ G(2, 2, 3)`). -/
theorem map_conj_ne_monomialGroup_of_isPrimGroup {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {t : PrimType}
    (hG : IsPrimGroup G t) (hA : t = .A → 4 ≤ finrank ℂ V) (u : V ≃ₗᵢ[ℂ] V) {ι : Type*}
    [Fintype ι] (hι : 1 < Fintype.card ι) (b : OrthonormalBasis ι ℂ V) (m p : ℕ) :
    G.map (MulAut.conj u).toMonoidHom ≠ monomialGroup b m p :=
  map_conj_ne_monomialGroup (isPrimitive_of_isPrimGroup hG hA) u hι b m p

end Imprimitive

end ComplexReflectionGroup
