module

public import Ulthiel.ComplexReflectionGroup.Classification.LineSystem

/-!
# Line systems of small dimension

We determine the `2`- and `3`-systems of dimension at most three [LT, Theorem 7.18]: a single
line; two orthogonal lines or a star; three orthogonal lines, a line orthogonal to a star,
`D_3^{(2)}` or `D_3^{(3)}`.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Two lines are *at `60°`*: unit vectors `a`, `b` spanning them satisfy `|(a, b)|² = 1/4`. -/
def IsAtSixty (ℓ m : Submodule ℂ V) : Prop :=
  ∃ a b : V, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ℓ = ℂ ∙ a ∧ m = ℂ ∙ b ∧ ‖inner ℂ a b‖ ^ 2 = 1 / 4

omit [FiniteDimensional ℂ V] in
/-- For lines at `60°`, `|(w, v)|² = ‖w‖² ‖v‖² / 4` for all `w ∈ ℓ`, `v ∈ m`. -/
theorem norm_inner_sq_of_isAtSixty {ℓ m : Submodule ℂ V} (h : IsAtSixty ℓ m) {w v : V}
    (hw : w ∈ ℓ) (hv : v ∈ m) : ‖inner ℂ w v‖ ^ 2 = ‖w‖ ^ 2 * ‖v‖ ^ 2 / 4 := by
  obtain ⟨a, b, ha, hb, rfl, rfl, hab⟩ := h
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, norm_smul,
    norm_smul, ha, hb]
  nlinarith [hab]

/-- In a `k`-system with `k ≤ 3`, two lines are equal, orthogonal or at `60°`
([LT, Lemma 7.7]). -/
theorem trichotomy_of_isKSystem {L : Set (Submodule ℂ V)} {k : ℕ} (hk : k ≤ 3)
    (hL : IsKSystem k L) {ℓ m : Submodule ℂ V} (hℓ : ℓ ∈ L) (hm : m ∈ L) :
    ℓ = m ∨ ℓ ⟂ m ∨ IsAtSixty ℓ m := by
  obtain ⟨a, ha, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 ℓ hℓ)
  obtain ⟨b, hb, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 m hm)
  obtain ⟨hfin, hle⟩ := hL.2.2.1 _ hℓ _ hm
  have h77 := orderOf_lineReflection_mul ha hb hfin
  have hpos := hfin.orderOf_pos
  by_cases h1 : orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 1
  · left
    rw [orderOf_eq_one_iff, mul_eq_one_iff_eq_inv, lineReflection_inv] at h1
    exact eq_of_lineReflection_eq (hL.1 _ hℓ) (hL.1 _ hm) h1
  by_cases h2 : orderOf (lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b)) = 2
  · right; left
    have hab := h77.1.mp h2
    exact (Submodule.isOrtho_span).mpr fun u hu v hv => by
      rw [Set.mem_singleton_iff] at hu hv; rw [hu, hv]; exact hab
  · right; right
    exact ⟨a, b, ha, hb, rfl, rfl, h77.2.1.mp (by omega)⟩

omit [FiniteDimensional ℂ V] in
/-- Lines at `60°` have roots `a`, `b` with `(a, a) = (b, b) = 2` and `(a, b) = -1`. -/
theorem exists_roots_of_isAtSixty {ℓ m : Submodule ℂ V} (h : IsAtSixty ℓ m) :
    ∃ a b : V, inner ℂ a a = (2 : ℂ) ∧ inner ℂ b b = (2 : ℂ) ∧ inner ℂ a b = (-1 : ℂ) ∧
      ℓ = ℂ ∙ a ∧ m = ℂ ∙ b := by
  obtain ⟨a₀, b₀, ha, hb, rfl, rfl, hab⟩ := h
  set z := inner ℂ a₀ b₀
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hab; norm_num at hab
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hcs : (starRingEnd ℂ) (Real.sqrt 2 : ℂ) = Real.sqrt 2 := Complex.conj_ofReal _
  have haa : inner ℂ a₀ a₀ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hbb : inner ℂ b₀ b₀ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hb]; simp
  have hzz : (starRingEnd ℂ) z * z = 1 / 4 := by
    rw [RCLike.conj_mul]
    have : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 / 4 := by rw [hab]; norm_num
    exact_mod_cast this
  set c : ℂ := -1 / (2 * z)
  have hcz : c * z = -1 / 2 := by simp only [c]; field_simp
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    have hcz' : (starRingEnd ℂ) z ≠ 0 := by simpa using hz0
    simp only [c, map_div₀, map_neg, map_one, map_mul, map_ofNat]
    field_simp
    linear_combination (-4) * hzz
  refine ⟨(Real.sqrt 2 : ℂ) • a₀, (c * Real.sqrt 2) • b₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_smul_left, inner_smul_right, haa, hcs, mul_one, ← pow_two, hs]
  · rw [inner_smul_left, inner_smul_right, hbb, map_mul, hcs, mul_one]
    linear_combination (Real.sqrt 2 : ℂ) ^ 2 * hcc + hs
  · rw [inner_smul_left, inner_smul_right, hcs]
    linear_combination (Real.sqrt 2 : ℂ) ^ 2 * hcz - (1 / 2 : ℂ) * hs
  · exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0) a₀).symm
  · refine (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mul_ne_zero ?_ hs0)) b₀).symm
    simp only [c]
    exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hz0)

omit [FiniteDimensional ℂ V] in
/-- An orthonormal family inside a finite-dimensional subspace `S` has at most `dim S`
members. -/
theorem card_le_finrank_of_orthonormal {n : ℕ} {f : Fin n → V} (hf : Orthonormal ℂ f)
    {S : Submodule ℂ V} [FiniteDimensional ℂ S] (hS : ∀ i, f i ∈ S) : n ≤ finrank ℂ S := by
  let g : Fin n → S := fun i => ⟨f i, hS i⟩
  have hg : LinearIndependent ℂ g :=
    LinearIndependent.of_comp S.subtype (by simpa [Function.comp_def, g] using hf.linearIndependent)
  simpa using hg.fintype_card_le_finrank

omit [FiniteDimensional ℂ V] in
/-- If `a = f₀ - f₁`, `b = f₁ - f₂` and `v = -f₁ + γ f₂` with `γ ≠ 1`, then the `f i` lie in the
span of `a`, `b`, `v`. -/
theorem mem_span_of_frame {f : Fin 3 → V} {a b v : V} {γ : ℂ} (hγ : γ - 1 ≠ 0)
    (ha : a = f 0 - f 1) (hb : b = f 1 - f 2) (hv : v = -f 1 + γ • f 2) (i : Fin 3) :
    f i ∈ span ℂ {a, b, v} := by
  have hA : a ∈ span ℂ {a, b, v} := subset_span (by simp)
  have hB : b ∈ span ℂ {a, b, v} := subset_span (by simp)
  have hV : v ∈ span ℂ {a, b, v} := subset_span (by simp)
  have h1 : f 1 = (γ - 1)⁻¹ • (v + γ • b) := by
    rw [hv, hb, show -f 1 + γ • f 2 + γ • (f 1 - f 2) = (γ - 1) • f 1 by module, smul_smul,
      inv_mul_cancel₀ hγ, one_smul]
  have hf1 : f 1 ∈ span ℂ {a, b, v} := by
    rw [h1]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hV (Submodule.smul_mem _ _ hB))
  fin_cases i
  · have : f 0 = a + f 1 := by rw [ha]; abel
    simpa [this] using Submodule.add_mem _ hA hf1
  · exact hf1
  · have : f 2 = f 1 - b := by rw [hb]; abel
    simpa [this] using Submodule.sub_mem _ hf1 hB

/-- [LT, Lemma 7.16] Let `(a, a) = (b, b) = (v, v) = 2`, `(a, b) = -1` and `(a, v) = 1`, and
suppose that `⟨v⟩` is at `60°` or `90°` to `⟨b⟩` and to `⟨a + b⟩`, that is, `(b, v)` and
`(a + b, v) = 1 + (b, v)` have absolute value `0` or `1`. Then there are an orthonormal family
`f₀, f₁, f₂` in the span of `a`, `b`, `v` and `k ∈ {2, 3}` such that every star-closed line
system containing `⟨a⟩`, `⟨b⟩` and `⟨v⟩` contains `D_3^{(k)}`. -/
theorem exists_dLines_subset_of_star {a b v : V} (haa : inner ℂ a a = (2 : ℂ))
    (hbb : inner ℂ b b = (2 : ℂ)) (hvv : inner ℂ v v = (2 : ℂ)) (hab : inner ℂ a b = (-1 : ℂ))
    (hav : inner ℂ a v = (1 : ℂ)) (hbv : inner ℂ b v = 0 ∨ ‖inner ℂ b v‖ = 1)
    (hcv : 1 + inner ℂ b v = 0 ∨ ‖1 + inner ℂ b v‖ = 1) :
    ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ (∀ i, f i ∈ span ℂ {a, b, v}) ∧
      ∃ k, (k = 2 ∨ k = 3) ∧ ∀ N : Set (Submodule ℂ V), IsStarClosed N → ℂ ∙ a ∈ N →
        ℂ ∙ b ∈ N → ℂ ∙ v ∈ N → dLines f k ⊆ N := by
  -- Case (i) for a root `b'` with `(b', v) = 0`.
  have casei : ∀ b' : V, inner ℂ b' b' = (2 : ℂ) → inner ℂ a b' = (-1 : ℂ) →
      inner ℂ b' v = 0 → b' ∈ span ℂ {a, b, v} →
      (∀ N : Set (Submodule ℂ V), IsStarClosed N → ℂ ∙ a ∈ N → ℂ ∙ b ∈ N → ℂ ∙ b' ∈ N) →
      ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ (∀ i, f i ∈ span ℂ {a, b, v}) ∧
        ∃ k, (k = 2 ∨ k = 3) ∧ ∀ N : Set (Submodule ℂ V), IsStarClosed N → ℂ ∙ a ∈ N →
          ℂ ∙ b ∈ N → ℂ ∙ v ∈ N → dLines f k ⊆ N := by
    intro b' hb'b' hab' hb'v hb'span hb'N
    obtain ⟨f, hf, ha', hb', hv'⟩ :=
      exists_orthonormal_of_star haa hb'b' hvv hab' hav (Or.inl hb'v)
    rw [hb'v, sub_zero] at hv'
    have hspan : span ℂ {a, b', v} ≤ span ℂ {a, b, v} := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact subset_span (by simp)
      · exact hb'span
      · exact subset_span (by simp)
    refine ⟨f, hf, fun i => hspan (mem_span_of_frame (γ := -1) (by norm_num) ha' hb' hv' i),
      2, Or.inl rfl, fun N hN haN hbN hvN => dLines_two_subset hf hN (ha' ▸ haN)
        (hb' ▸ hb'N N hN haN hbN) (hv' ▸ hvN)⟩
  rcases hbv with h0 | h1
  · exact casei b hbb hab h0 (subset_span (by simp)) fun N _ _ hbN => hbN
  rcases hcv with h0' | h1'
  · -- Relabel: `b' = -a - b` spans the third line of the star and is orthogonal to `v`.
    have hba : inner ℂ b a = (-1 : ℂ) := by rw [← inner_conj_symm, hab]; simp
    refine casei (-a - b) ?_ ?_ ?_ ?_ fun N hN haN hbN => ?_
    · simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, haa, hbb,
        hab, hba]; norm_num
    · simp only [inner_sub_right, inner_neg_right, haa, hab]; norm_num
    · simp only [inner_sub_left, inner_neg_left, hav]; linear_combination -h0'
    · exact Submodule.sub_mem _ (Submodule.neg_mem _ (subset_span (by simp)))
        (subset_span (by simp))
    · have := span_reflect_mem hN haa haN hbN
      rw [hab] at this
      have h2 := span_smul_mem (c := -1) (by norm_num) this
      rwa [show (-1 : ℂ) • (b - (-1 : ℂ) • a) = -a - b by module] at h2
  · -- Case (ii): `(b, v)` is a primitive cube root of unity.
    have hβ := sq_add_add_one_eq_zero_of_norm h1 h1'
    obtain ⟨f, hf, ha', hb', hv'⟩ :=
      exists_orthonormal_of_star haa hbb hvv hab hav (Or.inr hβ)
    have hγ : (-1 - inner ℂ b v) - 1 ≠ 0 := by
      intro h
      have : inner ℂ b v = -2 := by linear_combination -h
      rw [this] at hβ; norm_num at hβ
    exact ⟨f, hf, mem_span_of_frame hγ ha' hb' hv', 3, Or.inr rfl,
      fun N hN haN hbN hvN => dLines_three_subset hf hβ hN (ha' ▸ haN) (hb' ▸ hbN) (hv' ▸ hvN)⟩

omit [FiniteDimensional ℂ V] in
theorem norm_sq_of_inner_self_eq_two {x : V} (h : inner ℂ x x = (2 : ℂ)) : ‖x‖ ^ 2 = 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]; simp

/-- Let `L` be a `k`-system, `k ≤ 3`, containing the star of roots `a`, `b` with
`(a, a) = (b, b) = 2`, `(a, b) = -1`, and let `ℓ' ∈ L` be a line outside the star at `60°` to one
of its lines. Then `L` contains `D_3^{(k')}`, `k' ∈ {2, 3}`, for an orthonormal family in
`⟨a, b⟩ + ℓ'` ([LT, Lemma 7.16]). -/
theorem exists_dLines_subset_of_isAtSixty {L : Set (Submodule ℂ V)} {k : ℕ} (hk : k ≤ 3)
    (hL : IsKSystem k L) {a b : V} (haa : inner ℂ a a = (2 : ℂ)) (hbb : inner ℂ b b = (2 : ℂ))
    (hab : inner ℂ a b = (-1 : ℂ)) (haL : ℂ ∙ a ∈ L) (hbL : ℂ ∙ b ∈ L) {ℓ' : Submodule ℂ V}
    (hℓ' : ℓ' ∈ L) (hna : ℓ' ≠ ℂ ∙ a) (hnb : ℓ' ≠ ℂ ∙ b) (hnc : ℓ' ≠ ℂ ∙ (a + b))
    (h60 : IsAtSixty (ℂ ∙ a) ℓ' ∨ IsAtSixty (ℂ ∙ b) ℓ' ∨ IsAtSixty (ℂ ∙ (a + b)) ℓ') :
    ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ (∀ i, f i ∈ span ℂ {a, b} ⊔ ℓ') ∧
      ∃ k', (k' = 2 ∨ k' = 3) ∧ dLines f k' ⊆ L := by
  have hba : inner ℂ b a = (-1 : ℂ) := by rw [← inner_conj_symm, hab]; simp
  have hcL : ℂ ∙ (a + b) ∈ L := by
    have := span_reflect_mem hL.2.1 haa haL hbL
    rwa [hab, show b - (-1 : ℂ) • a = a + b by module] at this
  -- The statement for a choice of roots `x`, `y` of the star with `ℓ'` at `60°` to `⟨x⟩`.
  have key : ∀ x y : V, inner ℂ x x = (2 : ℂ) → inner ℂ y y = (2 : ℂ) →
      inner ℂ x y = (-1 : ℂ) → ℂ ∙ x ∈ L → ℂ ∙ y ∈ L → ℂ ∙ (x + y) ∈ L →
      x ∈ span ℂ {a, b} → y ∈ span ℂ {a, b} → ℓ' ≠ ℂ ∙ y → ℓ' ≠ ℂ ∙ (x + y) →
      IsAtSixty (ℂ ∙ x) ℓ' →
      ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ (∀ i, f i ∈ span ℂ {a, b} ⊔ ℓ') ∧
        ∃ k', (k' = 2 ∨ k' = 3) ∧ dLines f k' ⊆ L := by
    intro x y hxx hyy hxy hxL hyL hxyL hxs hys hny hnxy h60x
    obtain ⟨v₀, hv₀, hℓ'v₀⟩ := exists_norm_eq_one_eq_span (hL.1 ℓ' hℓ')
    have hv₀ℓ' : v₀ ∈ ℓ' := hℓ'v₀ ▸ Submodule.mem_span_singleton_self _
    set z := inner ℂ x v₀
    have hz : ‖z‖ ^ 2 = 1 / 2 := by
      rw [norm_inner_sq_of_isAtSixty h60x (Submodule.mem_span_singleton_self x) hv₀ℓ',
        norm_sq_of_inner_self_eq_two hxx, hv₀]; norm_num
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    have hzz : (starRingEnd ℂ) z * z = 1 / 2 := by
      rw [RCLike.conj_mul]
      have : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 / 2 := by rw [hz]; norm_num
      exact_mod_cast this
    have hv₀v₀ : inner ℂ v₀ v₀ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv₀]; simp
    set v := z⁻¹ • v₀
    have hvv : inner ℂ v v = (2 : ℂ) := by
      rw [inner_smul_left, inner_smul_right, hv₀v₀, map_inv₀]
      have hcz : (starRingEnd ℂ) z ≠ 0 := by simpa using hz0
      field_simp
      linear_combination -2 * hzz
    have hxv : inner ℂ x v = (1 : ℂ) := by rw [inner_smul_right, inv_mul_cancel₀ hz0]
    have hℓ'v : ℓ' = ℂ ∙ v := by
      rw [hℓ'v₀]; exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hz0)) v₀).symm
    have hvℓ' : v ∈ ℓ' := hℓ'v ▸ Submodule.mem_span_singleton_self _
    have hvn : ‖v‖ ^ 2 = 2 := norm_sq_of_inner_self_eq_two hvv
    -- `(y, v)` and `(x + y, v) = 1 + (y, v)` have absolute value `0` or `1`.
    have hang : ∀ w : V, inner ℂ w w = (2 : ℂ) → ℂ ∙ w ∈ L → ℓ' ≠ ℂ ∙ w →
        inner ℂ w v = 0 ∨ ‖inner ℂ w v‖ = 1 := by
      intro w hww hwL hnw
      rcases trichotomy_of_isKSystem hk hL hwL hℓ' with h | h | h
      · exact absurd h.symm hnw
      · exact Or.inl (h.inner_eq (Submodule.mem_span_singleton_self w) hvℓ')
      · right
        have := norm_inner_sq_of_isAtSixty h (Submodule.mem_span_singleton_self w) hvℓ'
        rw [norm_sq_of_inner_self_eq_two hww, hvn] at this
        have h1 : ‖inner ℂ w v‖ ^ 2 = 1 ^ 2 := by rw [this]; norm_num
        exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
    have hxyxy : inner ℂ (x + y) (x + y) = (2 : ℂ) := by
      have hyx : inner ℂ y x = (-1 : ℂ) := by rw [← inner_conj_symm, hxy]; simp
      rw [inner_add_left, inner_add_right, inner_add_right, hxx, hyy, hxy, hyx]; norm_num
    have hcv := hang (x + y) hxyxy hxyL hnxy
    rw [inner_add_left, hxv] at hcv
    obtain ⟨f, hf, hfs, k', hk', hsub⟩ :=
      exists_dLines_subset_of_star hxx hyy hvv hxy hxv (hang y hyy hyL hny) hcv
    refine ⟨f, hf, fun i => ?_, k', hk', hsub L hL.2.1 hxL hyL (hℓ'v ▸ hℓ')⟩
    refine (Submodule.span_le.mpr ?_) (hfs i)
    rintro w (rfl | rfl | rfl)
    · exact Submodule.mem_sup_left hxs
    · exact Submodule.mem_sup_left hys
    · exact Submodule.mem_sup_right hvℓ'
  have has : a ∈ span ℂ {a, b} := subset_span (by simp)
  have hbs : b ∈ span ℂ {a, b} := subset_span (by simp)
  rcases h60 with h | h | h
  · exact key a b haa hbb hab haL hbL hcL has hbs hnb hnc h
  · exact key b a hbb haa hba hbL haL (by rwa [add_comm]) hbs has hna
      (by rwa [add_comm]) h
  · have hna' : ℓ' ≠ ℂ ∙ (-a) := by
      rwa [show ℂ ∙ (-a) = ℂ ∙ a from by
        rw [show -a = (-1 : ℂ) • a by simp]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) a]
    refine key (a + b) (-a) ?_ ?_ ?_ hcL ?_ (by rwa [show a + b + -a = b by abel])
      (Submodule.add_mem _ has hbs) (Submodule.neg_mem _ has) hna'
      (by rwa [show a + b + -a = b by abel]) h
    · rw [inner_add_left, inner_add_right, inner_add_right, haa, hbb, hab, hba]; norm_num
    · rw [inner_neg_left, inner_neg_right, neg_neg, haa]
    · rw [inner_add_left, inner_neg_right, inner_neg_right, haa, hba]; norm_num
    · rwa [show ℂ ∙ (-a) = ℂ ∙ a from by
        rw [show -a = (-1 : ℂ) • a by simp]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) a]

section Classification

omit [FiniteDimensional ℂ V] in
theorem finrank_span_singleton_le (x : V) : finrank ℂ (ℂ ∙ x) ≤ 1 := by
  have := finrank_span_le_card (R := ℂ) ({x} : Set V)
  simpa using this

/-- The roots of a star span a plane. -/
theorem finrank_span_pair_eq_two {a b : V} (haa : inner ℂ a a = (2 : ℂ))
    (hbb : inner ℂ b b = (2 : ℂ)) (hab : inner ℂ a b = (-1 : ℂ)) :
    finrank ℂ (span ℂ {a, b}) = 2 := by
  have hspan : span ℂ {a, b} = (ℂ ∙ a) ⊔ (ℂ ∙ b) := by
    rw [show ({a, b} : Set V) = insert a {b} from rfl, Submodule.span_insert]
  have hle : finrank ℂ (span ℂ {a, b}) ≤ 2 := by
    rw [hspan]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (by linarith [finrank_span_singleton_le (V := V) a, finrank_span_singleton_le (V := V) b])
  have ha0 : a ≠ 0 := by rintro rfl; simp at haa
  by_contra hne
  have h1 : finrank ℂ (span ℂ {a, b}) ≤ 1 := by omega
  have haS : ℂ ∙ a ≤ span ℂ {a, b} := by rw [hspan]; exact le_sup_left
  have hEq : ℂ ∙ a = span ℂ {a, b} := Submodule.eq_of_le_of_finrank_le haS
    (by rw [finrank_span_singleton ha0]; exact h1)
  have hb : b ∈ ℂ ∙ a := hEq ▸ subset_span (by simp)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [inner_smul_right, haa] at hab
  rw [inner_smul_left, inner_smul_right, haa] at hbb
  have ht : t = -1 / 2 := by linear_combination hab / 2
  rw [ht] at hbb
  simp only [map_div₀, map_neg, map_one, map_ofNat] at hbb
  norm_num at hbb

omit [FiniteDimensional ℂ V] in
/-- Pairwise orthogonal lines in a finite-dimensional subspace `S` are at most `dim S` many. -/
theorem card_le_of_pairwise_isOrtho {n : ℕ} (ls : Fin n → Submodule ℂ V)
    (hl : ∀ i, finrank ℂ (ls i) = 1) {S : Submodule ℂ V} [FiniteDimensional ℂ S]
    (hS : ∀ i, ls i ≤ S) (h : Pairwise fun i j => ls i ⟂ ls j) : n ≤ finrank ℂ S := by
  classical
  have : ∀ i, FiniteDimensional ℂ (ls i) := fun i =>
    Module.finite_of_finrank_eq_succ (hl i)
  choose e he hel using fun i => exists_norm_eq_one_eq_span (hl i)
  have hmem : ∀ i, e i ∈ ls i := fun i => hel i ▸ Submodule.mem_span_singleton_self _
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with hij
    · subst hij; rw [inner_self_eq_norm_sq_to_K, he]; simp
    · exact (h hij).inner_eq (hmem i) (hmem j)
  exact card_le_finrank_of_orthonormal hon fun i => hS i (hmem i)

/-- [LT, Theorem 7.18 (i)] A line system of dimension one consists of a single line. -/
theorem eq_singleton_of_finrank_eq_one {L : Set (Submodule ℂ V)} (hL : IsLineSystem L)
    (h1 : finrank ℂ (sSup L : Submodule ℂ V) = 1) : ∃ ℓ, L = {ℓ} := by
  refine ⟨sSup L, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun ℓ hℓ => ?_⟩⟩
  · obtain ⟨ℓ, hℓ⟩ : L.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, sSup_empty, finrank_bot] at h1
      exact zero_ne_one h1
    have := Submodule.eq_of_le_of_finrank_le (le_sSup hℓ) (by rw [hL ℓ hℓ, h1])
    rwa [← this]
  · exact Submodule.eq_of_le_of_finrank_le (le_sSup hℓ) (by rw [hL ℓ hℓ, h1])

/-- [LT, Theorem 7.18 (ii)] A `k`-system, `k ≤ 3`, of dimension two consists of two orthogonal
lines or is a star. -/
theorem eq_of_finrank_eq_two {L : Set (Submodule ℂ V)} {k : ℕ} (hk : k ≤ 3)
    (hL : IsKSystem k L) (h2 : finrank ℂ (sSup L : Submodule ℂ V) = 2) :
    (∃ ℓ m, ℓ ⟂ m ∧ L = {ℓ, m}) ∨
      ∃ a b : V, inner ℂ a a = (2 : ℂ) ∧ inner ℂ b b = (2 : ℂ) ∧ inner ℂ a b = (-1 : ℂ) ∧
        L = {ℂ ∙ a, ℂ ∙ b, ℂ ∙ (a + b)} := by
  set S := sSup L
  have hS : ∀ ℓ ∈ L, ℓ ≤ S := fun ℓ hℓ => le_sSup hℓ
  by_cases h60 : ∃ ℓ ∈ L, ∃ m ∈ L, IsAtSixty ℓ m
  · obtain ⟨ℓ, hℓ, m, hm, hℓm⟩ := h60
    obtain ⟨a, b, haa, hbb, hab, rfl, rfl⟩ := exists_roots_of_isAtSixty hℓm
    have hcL : ℂ ∙ (a + b) ∈ L := by
      have := span_reflect_mem hL.2.1 haa hℓ hm
      rwa [hab, show b - (-1 : ℂ) • a = a + b by module] at this
    right
    refine ⟨a, b, haa, hbb, hab, Set.Subset.antisymm (fun ℓ' hℓ' => ?_) ?_⟩
    · by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      obtain ⟨hna, hnb, hnc⟩ := hnot
      have hP : span ℂ {a, b} ≤ S := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl)
        · exact hS _ hℓ (Submodule.mem_span_singleton_self _)
        · exact hS _ hm (Submodule.mem_span_singleton_self _)
      have hPS : span ℂ {a, b} = S :=
        Submodule.eq_of_le_of_finrank_le hP (by rw [h2, finrank_span_pair_eq_two haa hbb hab])
      -- `ℓ'` is at `60°` to a line of the star.
      have h60' : IsAtSixty (ℂ ∙ a) ℓ' ∨ IsAtSixty (ℂ ∙ b) ℓ' ∨ IsAtSixty (ℂ ∙ (a + b)) ℓ' := by
        rcases trichotomy_of_isKSystem hk hL hℓ hℓ' with h | h | h
        · exact absurd h.symm hna
        · rcases trichotomy_of_isKSystem hk hL hm hℓ' with h' | h' | h'
          · exact absurd h'.symm hnb
          · exfalso
            have hortho : ℓ' ⟂ span ℂ {a, b} := by
              rw [show ({a, b} : Set V) = insert a {b} from rfl, Submodule.span_insert,
                Submodule.isOrtho_sup_right]
              exact ⟨h.symm, h'.symm⟩
            have hle : ℓ' ≤ span ℂ {a, b} := hPS ▸ hS ℓ' hℓ'
            have hbot : ℓ' = ⊥ := by
              rw [eq_bot_iff]
              intro x hx
              exact (Submodule.mem_bot ℂ).mpr
                (inner_self_eq_zero.mp (hortho.inner_eq hx (hle hx)))
            have := hL.1 ℓ' hℓ'
            rw [hbot, finrank_bot] at this
            exact zero_ne_one this
          · exact Or.inr (Or.inl h')
        · exact Or.inl h
      obtain ⟨f, hf, hfS, -⟩ :=
        exists_dLines_subset_of_isAtSixty hk hL haa hbb hab hℓ hm hℓ' hna hnb hnc h60'
      have := card_le_finrank_of_orthonormal hf (S := S) fun i =>
        (sup_le hP (hS ℓ' hℓ')) (hfS i)
      omega
    · rintro _ (rfl | rfl | rfl)
      · exact hℓ
      · exact hm
      · exact hcL
  · push Not at h60
    left
    have horth : ∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m → ℓ ⟂ m := fun ℓ hℓ m hm hne =>
      ((trichotomy_of_isKSystem hk hL hℓ hm).resolve_left hne).resolve_right (h60 ℓ hℓ m hm)
    obtain ⟨ℓ₁, hℓ₁⟩ : L.Nonempty := by
      by_contra h
      have hS0 : S = ⊥ := by simp only [S, Set.not_nonempty_iff_eq_empty.mp h, sSup_empty]
      rw [hS0, finrank_bot] at h2
      exact absurd h2 (by norm_num)
    obtain ⟨ℓ₂, hℓ₂, h12⟩ : ∃ ℓ₂ ∈ L, ℓ₂ ≠ ℓ₁ := by
      by_contra! h
      have hle : S ≤ ℓ₁ := sSup_le fun ℓ hℓ => (h ℓ hℓ).le
      have := Submodule.finrank_mono hle
      rw [hL.1 ℓ₁ hℓ₁, h2] at this
      omega
    refine ⟨ℓ₁, ℓ₂, horth _ hℓ₁ _ hℓ₂ h12.symm, Set.Subset.antisymm (fun ℓ₃ hℓ₃ => ?_) ?_⟩
    · by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have := card_le_of_pairwise_isOrtho ![ℓ₁, ℓ₂, ℓ₃]
        (fun i => by fin_cases i; exacts [hL.1 _ hℓ₁, hL.1 _ hℓ₂, hL.1 _ hℓ₃])
        (S := S) (fun i => by fin_cases i; exacts [hS _ hℓ₁, hS _ hℓ₂, hS _ hℓ₃]) (by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
          all_goals first
            | exact horth _ hℓ₁ _ hℓ₂ h12.symm
            | exact horth _ hℓ₂ _ hℓ₁ h12
            | exact horth _ hℓ₁ _ hℓ₃ (Ne.symm hnot.1)
            | exact horth _ hℓ₃ _ hℓ₁ hnot.1
            | exact horth _ hℓ₂ _ hℓ₃ (Ne.symm hnot.2)
            | exact horth _ hℓ₃ _ hℓ₂ hnot.2)
      omega
    · rintro _ (rfl | rfl)
      · exact hℓ₁
      · exact hℓ₂

omit [FiniteDimensional ℂ V] in
/-- Pairwise orthogonal distinct lines of `L`, indexed injectively, are at most `dim S` many. -/
theorem card_le_of_injective {L : Set (Submodule ℂ V)} (hL : IsLineSystem L)
    (horth : ∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m → ℓ ⟂ m) {n : ℕ} (ls : Fin n → Submodule ℂ V)
    (hls : ∀ i, ls i ∈ L) (hinj : Function.Injective ls) {S : Submodule ℂ V}
    [FiniteDimensional ℂ S] (hS : ∀ i, ls i ≤ S) : n ≤ finrank ℂ S :=
  card_le_of_pairwise_isOrtho ls (fun i => hL _ (hls i)) hS fun i j hij =>
    horth _ (hls i) _ (hls j) (hinj.ne hij)

omit [FiniteDimensional ℂ V] in
theorem inner_self_sub_smul_eq_two {ι : Type*} {e : ι → V} (he : Orthonormal ℂ e) {h j : ι}
    (hhj : h ≠ j) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    inner ℂ (e h - ζ • e j) (e h - ζ • e j) = (2 : ℂ) := by
  classical
  have hee : ∀ i k, inner ℂ (e i) (e k) = if i = k then (1 : ℂ) else 0 := fun i k =>
    orthonormal_iff_ite.mp he i k
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee, hhj,
    hhj.symm, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub]
  rw [mul_neg, sub_neg_eq_add, RCLike.mul_conj, hζ]; norm_num

/-- [LT, Theorem 7.18 (iii)] A `k`-system, `k ≤ 3`, of dimension three consists of three
pairwise orthogonal lines, or of a line orthogonal to a star and the star, or is `D_3^{(2)}`
or `D_3^{(3)}` with respect to an orthonormal basis of its span. (`A_3` is `D_3^{(2)}`.) -/
theorem eq_of_finrank_eq_three {L : Set (Submodule ℂ V)} {k : ℕ} (hk : k ≤ 3)
    (hL : IsKSystem k L) (h3 : finrank ℂ (sSup L : Submodule ℂ V) = 3) :
    (∃ ℓ₁ ℓ₂ ℓ₃, ℓ₁ ⟂ ℓ₂ ∧ ℓ₁ ⟂ ℓ₃ ∧ ℓ₂ ⟂ ℓ₃ ∧ L = {ℓ₁, ℓ₂, ℓ₃}) ∨
    (∃ ℓ, ∃ a b : V, inner ℂ a a = (2 : ℂ) ∧ inner ℂ b b = (2 : ℂ) ∧ inner ℂ a b = (-1 : ℂ) ∧
      ℓ ⟂ ℂ ∙ a ∧ ℓ ⟂ ℂ ∙ b ∧ L = {ℓ, ℂ ∙ a, ℂ ∙ b, ℂ ∙ (a + b)}) ∨
    (∃ f : Fin 3 → V, Orthonormal ℂ f ∧ L = dLines f 2) ∨
    (∃ f : Fin 3 → V, Orthonormal ℂ f ∧ L = dLines f 3) := by
  set S := sSup L
  have hS : ∀ ℓ ∈ L, ℓ ≤ S := fun ℓ hℓ => le_sSup hℓ
  by_cases h60 : ∃ ℓ ∈ L, ∃ m ∈ L, IsAtSixty ℓ m
  · obtain ⟨ℓ, hℓ, m, hm, hℓm⟩ := h60
    obtain ⟨a, b, haa, hbb, hab, rfl, rfl⟩ := exists_roots_of_isAtSixty hℓm
    have hcL : ℂ ∙ (a + b) ∈ L := by
      have := span_reflect_mem hL.2.1 haa hℓ hm
      rwa [hab, show b - (-1 : ℂ) • a = a + b by module] at this
    have hPeq : span ℂ {a, b} = (ℂ ∙ a) ⊔ (ℂ ∙ b) := by
      rw [show ({a, b} : Set V) = insert a {b} from rfl, Submodule.span_insert]
    have hP : span ℂ {a, b} ≤ S := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact hS _ hℓ (Submodule.mem_span_singleton_self _)
      · exact hS _ hm (Submodule.mem_span_singleton_self _)
    set P := span ℂ {a, b}
    by_cases hext : ∃ ℓ' ∈ L, ℓ' ≠ ℂ ∙ a ∧ ℓ' ≠ ℂ ∙ b ∧ ℓ' ≠ ℂ ∙ (a + b) ∧
        (IsAtSixty (ℂ ∙ a) ℓ' ∨ IsAtSixty (ℂ ∙ b) ℓ' ∨ IsAtSixty (ℂ ∙ (a + b)) ℓ')
    · obtain ⟨ℓ', hℓ', hna, hnb, hnc, h60'⟩ := hext
      obtain ⟨f, hf, hfS, k', hk', hsub⟩ :=
        exists_dLines_subset_of_isAtSixty hk hL haa hbb hab hℓ hm hℓ' hna hnb hnc h60'
      have hfS' : ∀ i, f i ∈ S := fun i => (sup_le hP (hS ℓ' hℓ')) (hfS i)
      have hspan : span ℂ (Set.range f) = S := by
        refine Submodule.eq_of_le_of_finrank_le ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hfS' i
        · rw [h3, finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
      -- Every line of `L` lies in `D_3^{(k')}`.
      have heq : L = dLines f k' := by
        refine Set.Subset.antisymm (fun ℓ'' hℓ'' => ?_) hsub
        by_contra hnot
        obtain ⟨v, hv, hℓ''v⟩ := exists_norm_eq_one_eq_span (hL.1 ℓ'' hℓ'')
        have hvℓ'' : v ∈ ℓ'' := hℓ''v ▸ Submodule.mem_span_singleton_self _
        have hvS : v ∈ span ℂ (Set.range f) := hspan ▸ hS ℓ'' hℓ'' hvℓ''
        have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
        have hk'0 : 0 < k' := by rcases hk' with rfl | rfl <;> norm_num
        have hang : ∀ h j, h ≠ j → ∀ ζ : ℂ, ζ ^ k' = 1 →
            ‖inner ℂ (f h - ζ • f j) v‖ ^ 2 = 0 ∨
              ‖inner ℂ (f h - ζ • f j) v‖ ^ 2 = ‖v‖ ^ 2 / 2 := by
          intro h j hhj ζ hζ
          have hwL : ℂ ∙ (f h - ζ • f j) ∈ L := hsub ⟨h, j, hhj, ζ, hζ, rfl⟩
          rcases trichotomy_of_isKSystem hk hL hwL hℓ'' with h' | h' | h'
          · exact absurd (h' ▸ (⟨h, j, hhj, ζ, hζ, rfl⟩ : ℂ ∙ (f h - ζ • f j) ∈ dLines f k')) hnot
          · left
            rw [h'.inner_eq (Submodule.mem_span_singleton_self _) hvℓ'', norm_zero]; norm_num
          · right
            rw [norm_inner_sq_of_isAtSixty h' (Submodule.mem_span_singleton_self _) hvℓ'',
              norm_sq_of_inner_self_eq_two (inner_self_sub_smul_eq_two hf hhj
                (norm_eq_one_of_pow hk'0 hζ))]
            ring
        rcases hk' with rfl | rfl
        · exact false_of_dLines_two hf hvS hv0 hang
        · exact false_of_dLines_three hf hvS hv0 hang
      right; right
      rcases hk' with rfl | rfl
      · exact Or.inl ⟨f, hf, heq⟩
      · exact Or.inr ⟨f, hf, heq⟩
    · -- Every line outside the star is orthogonal to it, and there is exactly one such line.
      push Not at hext
      right; left
      have hout : ∀ ℓ' ∈ L, ℓ' ≠ ℂ ∙ a → ℓ' ≠ ℂ ∙ b → ℓ' ≠ ℂ ∙ (a + b) → ℓ' ≤ Pᗮ ⊓ S := by
        intro ℓ' hℓ' hna hnb hnc
        obtain ⟨h1, h2, -⟩ := hext ℓ' hℓ' hna hnb hnc
        have ha := ((trichotomy_of_isKSystem hk hL hℓ hℓ').resolve_left
          (Ne.symm hna)).resolve_right h1
        have hb := ((trichotomy_of_isKSystem hk hL hm hℓ').resolve_left
          (Ne.symm hnb)).resolve_right h2
        have hortho : ℓ' ⟂ P := by rw [hPeq, Submodule.isOrtho_sup_right]; exact ⟨ha.symm, hb.symm⟩
        exact le_inf hortho.le (hS ℓ' hℓ')
      have hfin : finrank ℂ (Pᗮ ⊓ S : Submodule ℂ V) = 1 := by
        have := Submodule.finrank_add_inf_finrank_orthogonal hP
        rw [finrank_span_pair_eq_two haa hbb hab, h3] at this
        omega
      obtain ⟨ℓ₀, hℓ₀, hna, hnb, hnc⟩ : ∃ ℓ₀ ∈ L, ℓ₀ ≠ ℂ ∙ a ∧ ℓ₀ ≠ ℂ ∙ b ∧ ℓ₀ ≠ ℂ ∙ (a + b) := by
        by_contra! h
        have hle : S ≤ P := sSup_le fun ℓ' hℓ' => by
          by_cases h1 : ℓ' = ℂ ∙ a
          · rw [h1, hPeq]; exact le_sup_left
          by_cases h2 : ℓ' = ℂ ∙ b
          · rw [h2, hPeq]; exact le_sup_right
          rw [h ℓ' hℓ' h1 h2, Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.add_mem _ (subset_span (by simp)) (subset_span (by simp))
        have := Submodule.finrank_mono hle
        rw [h3, finrank_span_pair_eq_two haa hbb hab] at this
        omega
      have huniq : ∀ ℓ' ∈ L, ℓ' ≠ ℂ ∙ a → ℓ' ≠ ℂ ∙ b → ℓ' ≠ ℂ ∙ (a + b) → ℓ' = ℓ₀ := by
        intro ℓ' hℓ' h1 h2 h3'
        have e1 := Submodule.eq_of_le_of_finrank_le (hout ℓ' hℓ' h1 h2 h3')
          (by rw [hfin, hL.1 ℓ' hℓ'])
        have e2 := Submodule.eq_of_le_of_finrank_le (hout ℓ₀ hℓ₀ hna hnb hnc)
          (by rw [hfin, hL.1 ℓ₀ hℓ₀])
        rw [e1, e2]
      have hortho := hout ℓ₀ hℓ₀ hna hnb hnc
      refine ⟨ℓ₀, a, b, haa, hbb, hab, ?_, ?_, Set.Subset.antisymm (fun ℓ' hℓ' => ?_) ?_⟩
      · exact (Submodule.isOrtho_iff_le.mpr (hortho.trans inf_le_left)).mono_right
          (by rw [hPeq]; exact le_sup_left)
      · exact (Submodule.isOrtho_iff_le.mpr (hortho.trans inf_le_left)).mono_right
          (by rw [hPeq]; exact le_sup_right)
      · by_cases h1 : ℓ' = ℂ ∙ a
        · exact Or.inr (Or.inl h1)
        by_cases h2 : ℓ' = ℂ ∙ b
        · exact Or.inr (Or.inr (Or.inl h2))
        by_cases h3' : ℓ' = ℂ ∙ (a + b)
        · exact Or.inr (Or.inr (Or.inr h3'))
        exact Or.inl (huniq ℓ' hℓ' h1 h2 h3')
      · rintro _ (rfl | rfl | rfl | rfl)
        · exact hℓ₀
        · exact hℓ
        · exact hm
        · exact hcL
  · -- No two lines at `60°`: three pairwise orthogonal lines.
    push Not at h60
    left
    have horth : ∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m → ℓ ⟂ m := fun ℓ hℓ m hm hne =>
      ((trichotomy_of_isKSystem hk hL hℓ hm).resolve_left hne).resolve_right (h60 ℓ hℓ m hm)
    have hsmall : ∀ ℓ₁ ℓ₂ : Submodule ℂ V, ℓ₁ ∈ L → ℓ₂ ∈ L →
        ∃ ℓ₃ ∈ L, ℓ₃ ≠ ℓ₁ ∧ ℓ₃ ≠ ℓ₂ := by
      intro ℓ₁ ℓ₂ h1 h2
      by_contra! h
      have hle : S ≤ ℓ₁ ⊔ ℓ₂ := sSup_le fun ℓ hℓ => by
        by_cases h' : ℓ = ℓ₁
        · rw [h']; exact le_sup_left
        · rw [h ℓ hℓ h']; exact le_sup_right
      have := (Submodule.finrank_mono hle).trans
        (Submodule.finrank_add_le_finrank_add_finrank ℓ₁ ℓ₂)
      rw [h3, hL.1 ℓ₁ h1, hL.1 ℓ₂ h2] at this
      omega
    obtain ⟨ℓ₁, hℓ₁⟩ : L.Nonempty := by
      by_contra h
      have hS0 : S = ⊥ := by simp only [S, Set.not_nonempty_iff_eq_empty.mp h, sSup_empty]
      rw [hS0, finrank_bot] at h3
      exact absurd h3 (by norm_num)
    obtain ⟨ℓ₂, hℓ₂, h21, -⟩ := hsmall ℓ₁ ℓ₁ hℓ₁ hℓ₁
    obtain ⟨ℓ₃, hℓ₃, h31, h32⟩ := hsmall ℓ₁ ℓ₂ hℓ₁ hℓ₂
    refine ⟨ℓ₁, ℓ₂, ℓ₃, horth _ hℓ₁ _ hℓ₂ h21.symm, horth _ hℓ₁ _ hℓ₃ h31.symm,
      horth _ hℓ₂ _ hℓ₃ h32.symm, Set.Subset.antisymm (fun ℓ₄ hℓ₄ => ?_) ?_⟩
    · by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      obtain ⟨h41, h42, h43⟩ := hnot
      have hinj : Function.Injective ![ℓ₁, ℓ₂, ℓ₃, ℓ₄] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp_all
      have := card_le_of_injective hL.1 horth ![ℓ₁, ℓ₂, ℓ₃, ℓ₄]
        (fun i => by fin_cases i; exacts [hℓ₁, hℓ₂, hℓ₃, hℓ₄]) hinj (S := S)
        (fun i => by fin_cases i; exacts [hS _ hℓ₁, hS _ hℓ₂, hS _ hℓ₃, hS _ hℓ₄])
      omega
    · rintro _ (rfl | rfl | rfl)
      · exact hℓ₁
      · exact hℓ₂
      · exact hℓ₃

end Classification

section GoethalsSeidel

/-! ### The Goethals–Seidel decomposition

Let `a`, `b` be roots with `(a, a) = (b, b) = 2` and `(a, b) = -1`, and `c = -a - b`. In the
notation of [LT, (7.14)], `Γ_a` consists of the roots `x` with `(a, x) = 0` and `(b, x) ≠ 0`,
scaled so that `(b, x) = 1`. (In [LT] the form is linear in the first argument; in Lean it is
linear in the second, so `(u, v)` of [LT] is `inner ℂ v u`.) -/

/-- [LT, Lemma 7.15] For `x ∈ Γ_a`, `r_c x = x + c` lies in `Γ_b` and `r_b x = x - b` lies in
`Γ_c`, with the normalizations of [LT]. -/
theorem goethalsSeidel_rc_rb {a b x : V} (haa : inner ℂ a a = (2 : ℂ))
    (hbb : inner ℂ b b = (2 : ℂ)) (hab : inner ℂ b a = (-1 : ℂ)) (hxa : inner ℂ x a = 0)
    (hxb : inner ℂ x b = 1) :
    lineReflection (ℂ ∙ (-a - b)) x = x + (-a - b) ∧ inner ℂ (x + (-a - b)) b = 0 ∧
      inner ℂ (x + (-a - b)) (-a - b) = 1 ∧
      lineReflection (ℂ ∙ b) x = x - b ∧ inner ℂ (x - b) (-a - b) = 0 ∧
      inner ℂ (x - b) a = 1 := by
  have hba' : inner ℂ a b = (-1 : ℂ) := by rw [← inner_conj_symm, hab]; simp
  have hax : inner ℂ a x = 0 := by rw [← inner_conj_symm, hxa]; simp
  have hbx : inner ℂ b x = 1 := by rw [← inner_conj_symm, hxb]; simp
  have hcc : inner ℂ (-a - b) (-a - b) = (2 : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, haa, hbb, hab,
      hba']; norm_num
  have hcx : inner ℂ (-a - b) x = -1 := by
    simp only [inner_sub_left, inner_neg_left, hax, hbx]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lineReflection_apply_of_inner_self_eq_two hcc, hcx]; module
  · simp only [inner_add_left, inner_sub_left, inner_neg_left, hxb, hbb, hba']; norm_num
  · simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
      hxa, hxb, haa, hab, hbb, hba']; norm_num
  · rw [lineReflection_apply_of_inner_self_eq_two hbb, hbx, one_smul]
  · simp only [inner_sub_left, inner_sub_right, inner_neg_right, hxa, hxb, hab, hbb]; norm_num
  · simp only [inner_sub_left, hxa, hab]; norm_num

/-- [LT, Lemma 7.19] Let `L` be a `k`-system, `k ≤ 3`, containing the lines of `a`, `b` and of
two distinct roots `x`, `y ∈ Γ_a`. Then `μ = (x, y)` is `0`, `1` or a root of `μ² - μ + 1`,
that is, `-ω` or `-ω²`. -/
theorem inner_mem_of_goethalsSeidel {L : Set (Submodule ℂ V)} {k : ℕ} (hk : k ≤ 3)
    (hL : IsKSystem k L) {a b x y : V} (haa : inner ℂ a a = (2 : ℂ))
    (hbb : inner ℂ b b = (2 : ℂ)) (hab : inner ℂ b a = (-1 : ℂ))
    (hxx : inner ℂ x x = (2 : ℂ)) (hyy : inner ℂ y y = (2 : ℂ))
    (hxa : inner ℂ x a = 0) (hxb : inner ℂ x b = 1) (hya : inner ℂ y a = 0)
    (hyb : inner ℂ y b = 1) (haL : ℂ ∙ a ∈ L) (hbL : ℂ ∙ b ∈ L) (hxL : ℂ ∙ x ∈ L)
    (hyL : ℂ ∙ y ∈ L) (hxy : ℂ ∙ x ≠ ℂ ∙ y) :
    inner ℂ y x = 0 ∨ inner ℂ y x = 1 ∨ (inner ℂ y x) ^ 2 - inner ℂ y x + 1 = 0 := by
  set μ := inner ℂ y x with hμ
  have hba' : inner ℂ a b = (-1 : ℂ) := by rw [← inner_conj_symm, hab]; simp
  -- Two distinct lines of `L` spanned by roots have `|(u, v)| ∈ {0, 1}`.
  have hang : ∀ u v : V, inner ℂ u u = (2 : ℂ) → inner ℂ v v = (2 : ℂ) → ℂ ∙ u ∈ L →
      ℂ ∙ v ∈ L → ℂ ∙ u ≠ ℂ ∙ v → inner ℂ u v = 0 ∨ ‖inner ℂ u v‖ = 1 := by
    intro u v huu hvv huL hvL hne
    rcases trichotomy_of_isKSystem hk hL huL hvL with h | h | h
    · exact absurd h hne
    · exact Or.inl (h.inner_eq (Submodule.mem_span_singleton_self u)
        (Submodule.mem_span_singleton_self v))
    · right
      have := norm_inner_sq_of_isAtSixty h (Submodule.mem_span_singleton_self u)
        (Submodule.mem_span_singleton_self v)
      rw [norm_sq_of_inner_self_eq_two huu, norm_sq_of_inner_self_eq_two hvv] at this
      have h1 : ‖inner ℂ u v‖ ^ 2 = 1 ^ 2 := by rw [this]; norm_num
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  have h1 := hang y x hyy hxx hyL hxL (Ne.symm hxy)
  -- The root `c + x` spans the third line of the star of `c = -a - b` and `x`.
  set w := (-a - b) + x
  have hcL : ℂ ∙ (-a - b) ∈ L := by
    have := span_reflect_mem hL.2.1 haa haL hbL
    rw [hba', show b - (-1 : ℂ) • a = a + b by module] at this
    rw [show -a - b = (-1 : ℂ) • (a + b) by module]
    exact span_smul_mem (by norm_num) this
  have hcc : inner ℂ (-a - b) (-a - b) = (2 : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, haa, hbb, hab,
      hba']; norm_num
  have hcx : inner ℂ (-a - b) x = -1 := by
    have hax : inner ℂ a x = 0 := by rw [← inner_conj_symm, hxa]; simp
    have hbx : inner ℂ b x = 1 := by rw [← inner_conj_symm, hxb]; simp
    simp only [inner_sub_left, inner_neg_left, hax, hbx]; norm_num
  have hwL : ℂ ∙ w ∈ L := by
    have := span_reflect_mem hL.2.1 hcc hcL hxL
    rwa [hcx, show x - (-1 : ℂ) • (-a - b) = w by simp only [w]; module] at this
  have hww : inner ℂ w w = (2 : ℂ) := by
    have hxc : inner ℂ x (-a - b) = -1 := by rw [← inner_conj_symm, hcx]; simp
    simp only [w, inner_add_left, inner_add_right, hcc, hcx, hxc, hxx]; norm_num
  have hyw : inner ℂ y w = μ - 1 := by
    simp only [w, inner_add_right, inner_sub_right, inner_neg_right, hya, hyb]; ring
  have hwy : ℂ ∙ y ≠ ℂ ∙ w := by
    intro h
    have : w ∈ ℂ ∙ y := h ▸ Submodule.mem_span_singleton_self w
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp this
    have e := congrArg (fun z => inner ℂ z a) ht
    simp only [inner_smul_left, hya, mul_zero, w, inner_add_left, inner_sub_left,
      inner_neg_left, haa, hab, hxa] at e
    norm_num at e
  have h2 := hang y w hyy hww hyL hwL hwy
  rw [hyw] at h2
  rcases h1 with h | h
  · exact Or.inl h
  rcases h2 with h' | h'
  · exact Or.inr (Or.inl (sub_eq_zero.mp h'))
  · right; right
    have := sq_add_add_one_eq_zero_of_norm (θ := -μ) (by rwa [norm_neg])
      (by rw [show 1 + -μ = -(μ - 1) by ring, norm_neg]; exact h')
    linear_combination this

/-- A root of `μ² - μ + 1` (that is, `-ω` or `-ω²`) satisfies `μ̄ = 1 - μ`. -/
theorem conj_eq_one_sub_of_sq_sub_add_one {μ : ℂ} (h : μ ^ 2 - μ + 1 = 0) :
    starRingEnd ℂ μ = 1 - μ := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  have hs : μ.re = 1 / 2 := by
    have : μ.im * (2 * μ.re - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · rw [h0] at hre; nlinarith [sq_nonneg (μ.re - 1 / 2)]
    · linarith
  apply Complex.ext <;> simp [hs] <;> norm_num

set_option linter.unusedSimpArgs false in
/-- [LT, Lemma 7.19 (i)–(iii)] The roots produced from two distinct roots `x`, `y ∈ Γ_a` with
`μ = (x, y)`:
(i) if `μ = 0`, then `z = a + 2b - x - y` (that is, `b - c - x - y`) is a root in `Γ_a`
orthogonal to `x` and `y`;
(ii) if `μ = 1`, then `x - y` is a root orthogonal to `a` and `b`;
(iii) if `μ² - μ + 1 = 0`, then `μ x + μ̄ y` is a root in `Γ_a`, and `a + b - μ x - y` is a root
with `(a, ·) = 1` and `(b, ·) = -μ̄`, hence in `Λ`. -/
theorem goethalsSeidel_roots {L : Set (Submodule ℂ V)} (hL : IsStarClosed L) {a b x y : V}
    (haa : inner ℂ a a = (2 : ℂ)) (hbb : inner ℂ b b = (2 : ℂ)) (hab : inner ℂ b a = (-1 : ℂ))
    (hxx : inner ℂ x x = (2 : ℂ)) (hyy : inner ℂ y y = (2 : ℂ))
    (hxa : inner ℂ x a = 0) (hxb : inner ℂ x b = 1) (hya : inner ℂ y a = 0)
    (hyb : inner ℂ y b = 1) (haL : ℂ ∙ a ∈ L) (hbL : ℂ ∙ b ∈ L) (hxL : ℂ ∙ x ∈ L)
    (hyL : ℂ ∙ y ∈ L) :
    (inner ℂ y x = 0 → ℂ ∙ (a + (2 : ℂ) • b - x - y) ∈ L ∧
      inner ℂ (a + (2 : ℂ) • b - x - y) a = 0 ∧ inner ℂ (a + (2 : ℂ) • b - x - y) b = 1 ∧
      inner ℂ (a + (2 : ℂ) • b - x - y) x = 0 ∧ inner ℂ (a + (2 : ℂ) • b - x - y) y = 0) ∧
    (inner ℂ y x = 1 → ℂ ∙ (x - y) ∈ L ∧ inner ℂ (x - y) a = 0 ∧ inner ℂ (x - y) b = 0) ∧
    (inner ℂ y x ^ 2 - inner ℂ y x + 1 = 0 →
      ℂ ∙ (inner ℂ y x • x + starRingEnd ℂ (inner ℂ y x) • y) ∈ L ∧
      inner ℂ (inner ℂ y x • x + starRingEnd ℂ (inner ℂ y x) • y) a = 0 ∧
      inner ℂ (inner ℂ y x • x + starRingEnd ℂ (inner ℂ y x) • y) b = 1 ∧
      ℂ ∙ (a + b - inner ℂ y x • x - y) ∈ L ∧ inner ℂ (a + b - inner ℂ y x • x - y) a = 1 ∧
      inner ℂ (a + b - inner ℂ y x • x - y) b = -starRingEnd ℂ (inner ℂ y x)) := by
  set μ := inner ℂ y x with hμ
  have conj' : ∀ u v : V, ∀ z : ℂ, inner ℂ u v = z → inner ℂ v u = starRingEnd ℂ z :=
    fun u v z h => by rw [← inner_conj_symm, h]
  have hba := conj' _ _ _ hab
  have hax := conj' _ _ _ hxa
  have hbx := conj' _ _ _ hxb
  have hay := conj' _ _ _ hya
  have hby := conj' _ _ _ hyb
  have hxy := conj' _ _ _ hμ.symm
  simp only [map_neg, map_one, map_zero] at hba hax hbx hay hby
  -- `c = -a - b` and its line.
  have hcL : ℂ ∙ (-a - b) ∈ L := by
    have := span_reflect_mem hL haa haL hbL
    rw [hba, show b - (-1 : ℂ) • a = a + b by module] at this
    rw [show -a - b = (-1 : ℂ) • (a + b) by module]
    exact span_smul_mem (by norm_num) this
  have hcc : inner ℂ (-a - b) (-a - b) = (2 : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, haa, hbb, hab,
      hba]; norm_num
  -- `x + c`, `y + c` and `y - b` are roots.
  have hxcL : ℂ ∙ (x - a - b) ∈ L := by
    have := span_reflect_mem hL hcc hcL hxL
    have hcx : inner ℂ (-a - b) x = -1 := by
      simp only [inner_sub_left, inner_neg_left, hax, hbx]; norm_num
    rwa [hcx, show x - (-1 : ℂ) • (-a - b) = x - a - b by module] at this
  have hycL : ℂ ∙ (y - a - b) ∈ L := by
    have := span_reflect_mem hL hcc hcL hyL
    have hcy : inner ℂ (-a - b) y = -1 := by
      simp only [inner_sub_left, inner_neg_left, hay, hby]; norm_num
    rwa [hcy, show y - (-1 : ℂ) • (-a - b) = y - a - b by module] at this
  have hybL : ℂ ∙ (y - b) ∈ L := by
    have := span_reflect_mem hL hbb hbL hyL
    rwa [hby, one_smul] at this
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · rw [h0] at hxy
    simp only [map_zero] at hxy
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have huu : inner ℂ (x - a - b) (x - a - b) = (2 : ℂ) := by
        simp only [inner_sub_left, inner_sub_right, hxx, hax, hbx, hxa, hxb, haa, hab, hba, hbb]
        norm_num
      have := span_reflect_mem hL huu hxcL hybL
      have huv : inner ℂ (x - a - b) (y - b) = -1 := by
        simp only [inner_sub_left, inner_sub_right, hxy, hxb, hay, hab, hba, hby, hbb, haa]
        norm_num
      rw [huv, show y - b - (-1 : ℂ) • (x - a - b) = (-1 : ℂ) • (a + (2 : ℂ) • b - x - y) by
        module] at this
      rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))] at this
    all_goals simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left, map_ofNat,
      map_one, haa, hab, hba, hbb, hxa, hax, hxb, hbx, hya, hay, hyb, hby, hxx, hyy, hxy, ← hμ, h0]
    all_goals norm_num
  · rw [h1] at hxy
    simp only [map_one] at hxy
    refine ⟨?_, ?_, ?_⟩
    · have := span_reflect_mem hL hyy hyL hxL
      rwa [← hμ, h1, one_smul] at this
    · simp only [inner_sub_left, hxa, hya]; norm_num
    · simp only [inner_sub_left, hxb, hyb]; norm_num
  · have hc := conj_eq_one_sub_of_sq_sub_add_one h2
    have hμμ : starRingEnd ℂ μ * μ = 1 := by rw [hc]; linear_combination -h2
    have hμ0 : μ ≠ 0 := by rintro h; rw [h] at h2; norm_num at h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := span_reflect_mem hL hyy hyL hxL
      rw [← hμ] at this
      have := span_smul_mem hμ0 this
      rwa [show μ • (x - μ • y) = μ • x + starRingEnd ℂ μ • y by
        rw [hc]; linear_combination (norm := module) h2 • (-y)] at this
    · simp only [inner_add_left, inner_smul_left, hxa, hya]; norm_num
    · simp only [inner_add_left, inner_smul_left, hxb, hyb, hc, map_sub, map_one,
        Complex.conj_conj]; ring
    · have hww : inner ℂ (y - a - b) (y - a - b) = (2 : ℂ) := by
        simp only [inner_sub_left, inner_sub_right, hyy, hay, hby, hya, hyb, haa, hab, hba, hbb]
        norm_num
      have := span_reflect_mem hL hww hycL hxL
      have hwx : inner ℂ (y - a - b) x = -starRingEnd ℂ μ := by
        simp only [inner_sub_left, ← hμ, hax, hbx, hc]; ring
      rw [hwx] at this
      have := span_smul_mem (neg_ne_zero.mpr hμ0) this
      rwa [show -μ • (x - -starRingEnd ℂ μ • (y - a - b)) = a + b - μ • x - y by
        linear_combination (norm := module) hμμ • (a + b - y)] at this
    · simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left, map_ofNat, map_one,
        haa, hab, hba, hbb, hxa, hax, hxb, hbx, hya, hay, hyb, hby, hxx, hyy]
      norm_num
    · simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left, map_ofNat, map_one,
        haa, hab, hba, hbb, hxa, hax, hxb, hbx, hya, hay, hyb, hby, hxx, hyy]
      ring

end GoethalsSeidel

end ComplexReflectionGroup
