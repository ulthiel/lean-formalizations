module

public import Ulthiel.ComplexReflectionGroup.J3Existence

/-!
# Distinguishing the primitive groups of rank at least three

Invariants of line systems under unitary maps which separate the exceptional line systems of the
same dimension that the maximal order of a product of two reflections and realness do not
separate. `O₄` contains three lines pairwise at `45°`, `N₄` does not.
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

theorem has45Triple_mapLines [FiniteDimensional ℂ V] (U : V ≃ₗᵢ[ℂ] V) {L : Set (Submodule ℂ V)} (h : Has45Triple L) :
    Has45Triple (mapLines U L) := by
  obtain ⟨x, y, z, hx, hy, hz, hx0, hy0, hz0, hxy, hxz, hyz⟩ := h
  have hU : ∀ a b : V, Is45 a b → Is45 (U a) (U b) := fun a b h => by
    rwa [Is45, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
  refine ⟨U x, U y, U z, ⟨_, hx, map_span_singleton U x⟩, ⟨_, hy, map_span_singleton U y⟩,
    ⟨_, hz, map_span_singleton U z⟩, ?_, ?_, ?_, hU _ _ hxy, hU _ _ hxz, hU _ _ hyz⟩ <;>
    simpa

/-- The fourth roots of unity. -/
theorem eq_of_pow_four {u : ℂ} (hu : u ^ 4 = 1) : u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I := by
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
      rw [ite_eq_left rfl, ite_eq_right hab.ne, ite_eq_right hab.ne', ite_eq_left rfl, mul_one] at h2
      refine ⟨rfl, rfl, ?_⟩
      have hξ : (starRingEnd ℂ ζ * ζ') ^ 4 = 1 := by rw [mul_pow, ← map_pow, hζ, hζ', map_one, one_mul]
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
theorem conj_ratio {ζ₁ ζ₂ ζ₃ : ℂ} (h1 : ζ₁ ^ 4 = 1) (h12 : starRingEnd ℂ ζ₁ * ζ₂ = Complex.I ∨
    starRingEnd ℂ ζ₁ * ζ₂ = -Complex.I) (h13 : starRingEnd ℂ ζ₁ * ζ₃ = Complex.I ∨
    starRingEnd ℂ ζ₁ * ζ₃ = -Complex.I) (h23 : starRingEnd ℂ ζ₂ * ζ₃ = Complex.I ∨
    starRingEnd ℂ ζ₂ * ζ₃ = -Complex.I) : False := by
  have hc := conj_mul_of_pow_four h1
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
    exact conj_ratio hζ r1 r2 r3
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
  have hI : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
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

end ComplexReflectionGroup
