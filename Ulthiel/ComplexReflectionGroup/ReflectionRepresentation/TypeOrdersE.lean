/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrders

/-!
# The orders of the groups of type `E`

## The groups of type `E₆`

Let `f₀, …, f₄` be orthonormal and `w ⊥ fᵢ` with `(w, w) = 3/4`. The lines of `E₆` are the `20`
lines of `D₅` and the `16` lines of the vectors `c_S = ½ ∑ ±fᵢ + w` with an even number of signs
`-` (`ComplexReflectionGroup.ncard_e6`). Two such vectors `c_S, c_T` have inner product `1` if `S`
and `T` differ in two elements, and the vector `fₕ ± fⱼ` has inner product `±1` with suitable
`c_S`; hence `W(E₆)` is transitive on its lines (`ComplexReflectionGroup.orbit_e6`). The vectors
have real inner products, so the only scalars `c` with `c g` in the orbit of `g = c_∅` are `±1`.
The lines orthogonal to `g` are the lines of `bᵢ - bⱼ` for the simplex
`bₖ = fₖ - ¼ ∑ fᵢ + ⅙ w`, `b₅ = ¼ ∑ fᵢ - ⅚ w`, so they form `A₅`. Hence
`|W(E₆)| = 36 · 2 · 720 = 51840` (`ComplexReflectionGroup.card_of_isPrimGroup_e6`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section E6

/-- The simplex `bₖ = fₖ - ¼ ∑ fᵢ + ⅙ w`, `b₅ = ¼ ∑ fᵢ - ⅚ w` orthogonal to `½ ∑ fᵢ + w`. -/
noncomputable def e6Simplex (f : Fin 5 → V) (w : V) : Option (Fin 5) → V
  | none => (1 / 4 : ℂ) • ∑ i, f i - (5 / 6 : ℂ) • w
  | some k => f k - (1 / 4 : ℂ) • ∑ i, f i + (1 / 6 : ℂ) • w

variable {f : Fin 5 → V} {w : V} (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
  (hw : inner ℂ w w = (3 / 4 : ℂ))
include hf hfw hw

omit [FiniteDimensional ℂ V] hf hfw in
theorem e6_hv : inner ℂ w w = ((8 - Fintype.card (Fin 5) : ℝ) / 4 : ℝ) := by
  rw [hw, Fintype.card_fin]; push_cast; norm_num

omit [FiniteDimensional ℂ V] hf in
theorem inner_w_dPlusCoset_e6 (S : Finset (Fin 5)) :
    inner ℂ w (dPlusCoset f w S) = 3 / 4 := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  simp only [dPlusCoset, inner_add_right, inner_sum, inner_smul_right, hwf, mul_zero,
    Finset.sum_const_zero, zero_add, hw]

omit [FiniteDimensional ℂ V] in
theorem inner_dPlusCoset_self_e6 (S : Finset (Fin 5)) :
    inner ℂ (dPlusCoset f w S) (dPlusCoset f w S) = (2 : ℂ) := by
  rw [inner_dPlusCoset_dPlusCoset hf hfw, hw]
  have : ∀ i, ((if i ∈ S then -1 else 1) * (if i ∈ S then -1 else 1) : ℂ) = 1 := fun i => by
    split_ifs <;> norm_num
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

omit [FiniteDimensional ℂ V] in
theorem inner_dPlusVector_self_e6 :
    inner ℂ (dPlusVector f w) (dPlusVector f w) = (2 : ℂ) := by
  rw [← dPlusCoset_empty]; exact inner_dPlusCoset_self_e6 hf hfw hw ∅

theorem latticeLines_e6 : latticeLines (dPlusLattice f w) =
    dLines f 2 ∪ {ℓ | ∃ S : Finset (Fin 5), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f w S} := by
  have hΛ := isIntegralLattice_dPlusLattice hf hfw (inner_dPlusVector_self_e6 hf hfw hw)
  have hseeds := seeds_subset_latticeLines_dPlusLattice hf hfw (e6_hv hw)
  apply le_antisymm
  · rintro _ ⟨r, hr, rfl⟩
    rcases dPlus_root_lines hf hfw (e6_hv hw) (by simp) hr with h | ⟨S, hS, h⟩ | ⟨h6, -⟩ | ⟨h7, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨S, hS, h⟩
    · simp at h6
    · simp at h7
  · rintro _ (h | ⟨S, hS, rfl⟩)
    · exact hseeds (Or.inl h)
    · exact dPlusCoset_mem hf hfw (isStarClosed_latticeLines hΛ) (fun ℓ hℓ => hseeds (Or.inl hℓ))
        (hseeds (Or.inr rfl)) S hS

/-- **`E₆` has `36` lines.** -/
theorem ncard_e6 : (latticeLines (dPlusLattice f w)).ncard = 36 := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  rw [latticeLines_e6 hf hfw hw]
  have hP : {ℓ | ∃ S : Finset (Fin 5), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f w S} =
      (fun S => ℂ ∙ dPlusCoset f w S) '' ↑(Finset.univ.filter fun S : Finset (Fin 5) =>
        Even S.card) := by
    ext ℓ; simp [eq_comm]
  have hinj : Function.Injective fun S : Finset (Fin 5) => ℂ ∙ dPlusCoset f w S := by
    intro S T h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ dPlusCoset f w S = ℂ ∙ dPlusCoset f w T from h) ▸
        Submodule.mem_span_singleton_self (dPlusCoset f w S))
    have h1 := congrArg (inner ℂ w) ht
    rw [inner_smul_right, inner_w_dPlusCoset_e6 hfw hw, inner_w_dPlusCoset_e6 hfw hw] at h1
    have ht1 : t = 1 := by linear_combination (4 / 3 : ℂ) * h1
    rw [ht1, one_smul] at ht
    ext a
    have h2 := congrArg (inner ℂ (f a)) ht
    rw [inner_f_dPlusCoset hf hfw, inner_f_dPlusCoset hf hfw] at h2
    by_cases ha : a ∈ S <;> by_cases hb : a ∈ T <;> simp [ha, hb] at h2 ⊢ <;> norm_num at h2
  have hdisj : Disjoint (dLines f 2)
      {ℓ | ∃ S : Finset (Fin 5), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f w S} := by
    rw [Set.disjoint_left]
    rintro ℓ ⟨h, j, -, ζ, -, rfl⟩ ⟨S, -, hS⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hS ▸ Submodule.mem_span_singleton_self (dPlusCoset f w S))
    have := congrArg (inner ℂ w) ht
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hwf h, hwf j,
      inner_w_dPlusCoset_e6 hfw hw] at this
    norm_num at this
  rw [Set.ncard_union_eq hdisj
    (Set.finite_of_ncard_ne_zero (by rw [ncard_dLines hf two_pos]; decide))
    (by rw [hP]; exact (Finset.finite_toSet _).image _), ncard_dLines hf two_pos, hP,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  decide

/-- From the line of `c_T`, `W(E₆)` reaches the line of `c_S` if `S` and `T` differ in exactly
two elements. -/
theorem reach_coset_e6 {S T : Finset (Fin 5)} (hS : Even S.card) (hT : Even T.card) {a b : Fin 5}
    (hab : a ≠ b) (hST : ∀ i, (i ∈ S ↔ i ∈ T) ↔ (i ≠ a ∧ i ≠ b))
    (h : ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
      (ℂ ∙ dPlusVector f w).map (linMap g) = ℂ ∙ dPlusCoset f w T) :
    ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
      (ℂ ∙ dPlusVector f w).map (linMap g) = ℂ ∙ dPlusCoset f w S := by
  have hne : dPlusVector f w ≠ 0 := by
    intro h0; have := inner_dPlusVector_self_e6 hf hfw hw; rw [h0, inner_zero_left] at this
    norm_num at this
  have hprod : ∀ i, ((if i ∈ T then -1 else 1) * (if i ∈ S then -1 else 1) : ℂ) =
      if i = a ∨ i = b then -1 else 1 := by
    intro i
    have key : (i ∈ S ↔ i ∈ T) ↔ ¬(i = a ∨ i = b) := by rw [hST i, not_or]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> by_cases hiab : i = a ∨ i = b <;>
      simp only [hiS, hiT, hiab, iff_true, iff_false, not_true,
        not_false_eq_true, ↓reduceIte] at key ⊢ <;> norm_num
  have hsum : ∑ i : Fin 5, (if i = a ∨ i = b then (-1 : ℂ) else 1) = 1 := by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_five]
  refine exists_map_eq_of_inner hne ?_ ?_ (inner_dPlusCoset_self_e6 hf hfw hw S)
    (inner_dPlusCoset_self_e6 hf hfw hw T) ?_ h
  · rw [latticeLines_e6 hf hfw hw]; exact Or.inr ⟨S, hS, rfl⟩
  · rw [latticeLines_e6 hf hfw hw]; exact Or.inr ⟨T, hT, rfl⟩
  · rw [inner_dPlusCoset_dPlusCoset hf hfw, hw]
    simp only [hprod, hsum]
    norm_num

theorem reach_all_cosets_e6
    (h0 : ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
      (ℂ ∙ dPlusVector f w).map (linMap g) = ℂ ∙ dPlusCoset f w ∅) :
    ∀ S : Finset (Fin 5), Even S.card →
      ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
        (ℂ ∙ dPlusVector f w).map (linMap g) = ℂ ∙ dPlusCoset f w S := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  intro hS
  by_cases hS0 : S = ∅
  · subst hS0; exact h0
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
  have hcard1 : (S.erase a).card = n - 1 := by rw [Finset.card_erase_of_mem ha, hn]
  have hpos : 0 < n := by rw [← hn]; exact Finset.card_pos.mpr ⟨a, ha⟩
  obtain ⟨m, hm⟩ := hS
  obtain ⟨b, hb⟩ : (S.erase a).Nonempty := Finset.card_pos.mp (by omega)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  set T := (S.erase a).erase b
  have hTcard : T.card = n - 2 := by rw [Finset.card_erase_of_mem hb, hcard1]; omega
  have hT : Even T.card := ⟨m - 1, by omega⟩
  refine reach_coset_e6 hf hfw hw ⟨m, by omega⟩ hT (Ne.symm hba) (fun i => ?_)
    (ih _ (by omega) T hTcard (hTcard ▸ hT))
  have hbS := (Finset.mem_erase.mp hb).2
  simp only [T, Finset.mem_erase]
  by_cases hia : i = a <;> by_cases hib : i = b <;> simp_all

/-- **`W(E₆)` is transitive on its lines.** -/
theorem orbit_e6 : {m | ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
    (ℂ ∙ dPlusVector f w).map (linMap g) = m} = latticeLines (dPlusLattice f w) := by
  have hΛ := isIntegralLattice_dPlusLattice hf hfw (inner_dPlusVector_self_e6 hf hfw hw)
  have hseeds := seeds_subset_latticeLines_dPlusLattice hf hfw (e6_hv hw)
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup ((finite_latticeRoots hΛ one_le_of_mem_bot).image _)
      (isStarClosed_latticeLines hΛ) hg _ (hseeds (Or.inr rfl))
  have h0 : ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
      (ℂ ∙ dPlusVector f w).map (linMap g) = ℂ ∙ dPlusCoset f w ∅ :=
    ⟨1, one_mem _, by rw [dPlusCoset_empty, map_span_eq]; rfl⟩
  have hC := reach_all_cosets_e6 hf hfw hw h0
  have hne : dPlusVector f w ≠ 0 := by
    intro h0; have := inner_dPlusVector_self_e6 hf hfw hw; rw [h0, inner_zero_left] at this
    norm_num at this
  intro ℓ hℓ
  rw [latticeLines_e6 hf hfw hw] at hℓ
  rcases hℓ with ⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨S, hS, rfl⟩
  · have hthird : ∀ h j : Fin 5, ∃ k, k ≠ h ∧ k ≠ j := by decide
    obtain ⟨k, hkh, hkj⟩ := hthird h j
    have hmem : ∀ T : Finset (Fin 5), Even T.card →
        ℂ ∙ dPlusCoset f w T ∈ latticeLines (dPlusLattice f w) := fun T hT => by
      rw [latticeLines_e6 hf hfw hw]; exact Or.inr ⟨T, hT, rfl⟩
    have hd : ℂ ∙ (f h - ζ • f j) ∈ latticeLines (dPlusLattice f w) := by
      rw [latticeLines_e6 hf hfw hw]; exact Or.inl ⟨h, j, hhj, ζ, hζ, rfl⟩
    have hb : ∀ T : Finset (Fin 5), inner ℂ (dPlusCoset f w T) (f h - ζ • f j) =
        starRingEnd ℂ ((if h ∈ T then -1 else 1) / 2) -
          ζ * starRingEnd ℂ ((if j ∈ T then -1 else 1) / 2) := fun T => by
      rw [inner_sub_right, inner_smul_right, ← inner_conj_symm (dPlusCoset f w T) (f h),
        ← inner_conj_symm (dPlusCoset f w T) (f j), inner_f_dPlusCoset hf hfw,
        inner_f_dPlusCoset hf hfw]
    rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl
    · have hT : Even ({h, k} : Finset (Fin 5)).card := by
        rw [Finset.card_pair (Ne.symm hkh)]; exact even_two
      refine exists_map_eq_of_inner hne hd (hmem _ hT)
        (inner_self_sub_smul_eq_two hf hhj (by simp)) (inner_dPlusCoset_self_e6 hf hfw hw _) ?_
        (hC _ hT)
      rw [hb]
      simp [Ne.symm hhj, hkj.symm, map_ofNat]
      norm_num
    · refine exists_map_eq_of_inner hne hd (hmem ∅ (by simp))
        (inner_self_sub_smul_eq_two hf hhj (by simp)) (inner_dPlusCoset_self_e6 hf hfw hw _) ?_ h0
      rw [hb]
      simp [map_ofNat]
      norm_num
  · exact hC S hS

/-- The scalars `c` with `c g` in the orbit of `g = ½ ∑ fᵢ + w` are `±1`. -/
theorem ncard_scalars_e6 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
      g (dPlusVector f w) = c • dPlusVector f w}.ncard = 2 := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  have hne : dPlusVector f w ≠ 0 := by
    intro h0; have := inner_dPlusVector_self_e6 hf hfw hw; rw [h0, inner_zero_left] at this
    norm_num at this
  have hseeds := seeds_subset_latticeLines_dPlusLattice hf hfw (e6_hv hw)
  refine ncard_scalars_orbit_real
    (S := Set.range fun p : (Fin 5 → ℝ) × ℝ => ∑ i, (p.1 i : ℂ) • f i + (p.2 : ℂ) • w)
    ?_ ?_ ⟨(fun _ => 1 / 2, 1), ?_⟩ hne (hseeds (Or.inr rfl))
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [inner_add_left, inner_add_right, inner_add_right, hf.inner_sum, inner_sum, sum_inner]
    simp only [inner_smul_left, inner_smul_right, hfw, hwf, hw, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, Complex.conj_ofReal]
    simp
  · intro ℓ hℓ
    rw [latticeLines_e6 hf hfw hw] at hℓ
    rcases hℓ with ⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨S, -, rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = ζ := by
        rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp⟩
      refine ⟨_, ⟨(fun i => (if i = h then 1 else 0) - r * (if i = j then 1 else 0), 0), rfl⟩, ?_⟩
      congr 1
      simp [sub_smul, Finset.sum_sub_distrib, ite_smul]
    · refine ⟨_, ⟨(fun i => if i ∈ S then -1 / 2 else 1 / 2, 1), rfl⟩, ?_⟩
      refine congrArg (fun x => ℂ ∙ x) ?_
      rw [dPlusCoset]
      dsimp only
      rw [Complex.ofReal_one, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
  · simp [dPlusVector]

omit [FiniteDimensional ℂ V] hw in
theorem inner_sum_f_e6 :
    inner ℂ (∑ i, f i) (∑ i, f i) = 5 ∧ (∀ k, inner ℂ (f k) (∑ i, f i) = 1) ∧
      (∀ k, inner ℂ (∑ i, f i) (f k) = 1) ∧ inner ℂ w (∑ i, f i) = 0 ∧
        inner ℂ (∑ i, f i) w = 0 := by
  have ho := orthonormal_iff_ite.mp hf
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  refine ⟨?_, fun k => ?_, fun k => ?_, ?_, ?_⟩
  · rw [sum_inner]; simp [inner_sum, ho]
  · simp [inner_sum, ho]
  · simp [sum_inner, ho]
  · simp [inner_sum, hwf]
  · simp [sum_inner, hfw]

omit [FiniteDimensional ℂ V] in
theorem isSimplex_e6Simplex : IsSimplex (e6Simplex f w) := by
  have ho := orthonormal_iff_ite.mp hf
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  obtain ⟨hσσ, hfσ, hσf, hwσ, hσw⟩ := inner_sum_f_e6 hf hfw
  intro i j
  rcases i with _ | k <;> rcases j with _ | l <;>
    simp only [e6Simplex, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, hσσ, hfσ, hσf, hwσ, hσw, hfw, hwf, hw, ho,
      Fintype.card_option, Fintype.card_fin, map_div₀, map_one, map_ofNat, reduceCtorEq,
      ↓reduceIte, Option.some.injEq]
  all_goals first
    | (norm_num; done)
    | (by_cases hkl : k = l <;> (simp [hkl]; norm_num))

omit [FiniteDimensional ℂ V] in
theorem inner_e6Simplex_dPlusVector (i : Option (Fin 5)) :
    inner ℂ (e6Simplex f w i) (dPlusVector f w) = 0 := by
  have ho := orthonormal_iff_ite.mp hf
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  obtain ⟨hσσ, hfσ, hσf, hwσ, hσw⟩ := inner_sum_f_e6 hf hfw
  rw [dPlusVector, ← Finset.smul_sum]
  rcases i with _ | k <;>
    simp only [e6Simplex, inner_add_left, inner_add_right, inner_sub_left,
      inner_smul_left, inner_smul_right, hσσ, hfσ, hwσ, hσw, hfw, hw, map_div₀, map_one,
      map_ofNat] <;> norm_num

omit [FiniteDimensional ℂ V] hf hfw hw in
theorem dPlusCoset_compl (k : Fin 5) :
    dPlusCoset f w ({k}ᶜ) = f k - (1 / 2 : ℂ) • ∑ i, f i + w := by
  have hcoef : ∀ i, (((if i ∈ ({k}ᶜ : Finset (Fin 5)) then -1 else 1) / 2 : ℂ)) • f i =
      (-1 / 2 : ℂ) • f i + (if i = k then f i else 0) := by
    intro i
    by_cases hik : i = k
    · subst hik; simp; module
    · simp [hik]
  rw [dPlusCoset, Finset.sum_congr rfl fun i _ => hcoef i, Finset.sum_add_distrib,
    ← Finset.smul_sum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  module

omit [FiniteDimensional ℂ V] hf hfw hw in
theorem e6Simplex_sub (k : Fin 5) :
    e6Simplex f w (some k) - (1 : ℂ) • e6Simplex f w none = dPlusCoset f w ({k}ᶜ) := by
  rw [dPlusCoset_compl, e6Simplex, e6Simplex]
  module

/-- The lines of `E₆` orthogonal to `g = ½ ∑ fᵢ + w` form `A₅`. -/
theorem orthLines_e6 :
    orthLines (latticeLines (dPlusLattice f w)) (dPlusVector f w) = dLines (e6Simplex f w) 1 := by
  have hcompl : ∀ k : Fin 5, Even ({k}ᶜ : Finset (Fin 5)).card := fun k => by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; exact ⟨2, rfl⟩
  apply le_antisymm
  · rintro ℓ ⟨hℓ, hv⟩
    rw [latticeLines_e6 hf hfw hw] at hℓ
    rcases hℓ with ⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨S, hS, rfl⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
      rw [← dPlusCoset_empty, inner_sub_left, inner_smul_left, inner_f_dPlusCoset hf hfw,
        inner_f_dPlusCoset hf hfw] at hv
      rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl
      · refine ⟨some h, some j, fun h' => hhj (Option.some_injective _ h'), 1, one_pow 1, ?_⟩
        refine congrArg (fun x => ℂ ∙ x) ?_
        simp only [e6Simplex]
        module
      · norm_num at hv
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
      rw [← dPlusCoset_empty, inner_dPlusCoset_dPlusCoset hf hfw, hw] at hv
      have h1 : ∀ i, ((if i ∈ S then -1 else 1) * (if i ∈ (∅ : Finset (Fin 5)) then -1 else 1) : ℂ) =
          1 - 2 * (if i ∈ S then 1 else 0) := fun i => by simp only [Finset.notMem_empty, ↓reduceIte, mul_one]; split_ifs <;> norm_num
      simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at hv
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter,
        Finset.univ_inter] at hv
      rw [nsmul_eq_mul] at hv
      have hcard : (S.card : ℂ) = 4 := by linear_combination -2 * hv
      have hcard' : S.card = 4 := by exact_mod_cast hcard
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (show Sᶜ.card = 1 by
        rw [Finset.card_compl, hcard', Fintype.card_fin])
      have hSk : S = {k}ᶜ := by rw [← hk, compl_compl]
      subst hSk
      exact ⟨some k, none, by simp, 1, one_pow 1, by rw [e6Simplex_sub]⟩
  · rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
    rw [pow_one] at hζ
    subst hζ
    refine ⟨?_, ?_⟩
    · rw [latticeLines_e6 hf hfw hw]
      rcases i with _ | h <;> rcases j with _ | j
      · exact absurd rfl hij
      · right
        refine ⟨{j}ᶜ, hcompl j, ?_⟩
        rw [← e6Simplex_sub, ← span_smul_of_ne_zero (show (-1 : ℂ) ≠ 0 by norm_num)
          (e6Simplex f w (some j) - _)]
        refine congrArg (fun x => ℂ ∙ x) ?_
        module
      · exact Or.inr ⟨{h}ᶜ, hcompl h, by rw [e6Simplex_sub]⟩
      · left
        refine ⟨h, j, fun h' => hij (by rw [h']), 1, one_pow 2, ?_⟩
        refine congrArg (fun x => ℂ ∙ x) ?_
        simp only [e6Simplex]
        module
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_smul_left,
        inner_e6Simplex_dPlusVector hf hfw hw, inner_e6Simplex_dPlusVector hf hfw hw]
      simp

/-- **The order of `W(E₆)`** is `51840`. -/
theorem card_e6 (hspan : Submodule.span ℂ (Set.range f ∪ {w}) = ⊤) :
    Nat.card (lineReflectionGroup (latticeLines (dPlusLattice f w))) = 51840 := by
  have hM := isFrameModel_dPlusLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
    (by norm_num) hspan
  have : Nontrivial V := ⟨⟨f 0, 0, hf.ne_zero 0⟩⟩
  have hne : dPlusVector f w ≠ 0 := by
    intro h0; have := inner_dPlusVector_self_e6 hf hfw hw; rw [h0, inner_zero_left] at this
    norm_num at this
  have := finite_lineReflectionGroup hM.finite isLineSystem_latticeLines
    (isStarClosed_latticeLines hM.integral) hM.not_isDecomposable hM.sSup_eq_top
  rw [card_lineReflectionGroup isLineSystem_latticeLines hM.rootLines_eq (dPlusVector f w),
    ncard_orbit_eq_mul hne, orbit_e6 hf hfw hw, ncard_e6 hf hfw hw, ncard_scalars_e6 hf hfw hw,
    orthLines_e6 hf hfw hw, card_aGroup (isSimplex_e6Simplex hf hfw hw)]
  rfl

omit hf hfw hw in
/-- **The groups of type `E₆`** have order `51840`. -/
theorem card_of_isPrimGroup_e6 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .E6) :
    Nat.card G = 51840 := by
  obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
  exact card_e6 hf hfw hw hspan

end E6

end ComplexReflectionGroup
