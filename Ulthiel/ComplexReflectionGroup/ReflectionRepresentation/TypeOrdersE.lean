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

The line systems `E₆`, `E₇`, `E₈` are those of [LT, §7.6.1]. Lehrer and Taylor compute the orders
of their groups by reduction modulo `2` [LT, Theorem 8.54]; our computation via the order formula
is our own.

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

## The groups of type `E₇`

Let `f₀, …, f₅` be orthonormal and `w ⊥ fᵢ` with `(w, w) = ½`. The lines of `E₇` are the `30`
lines of `D₆`, the `32` lines of the vectors `c_S = ½ ∑ ±fᵢ + w` with an even number of signs `-`,
and the line of `w` (`ComplexReflectionGroup.ncard_e7`). We take `v = 2w`, which has inner product
`1` with every `c_S`; as for `E₆`, `W(E₇)` is transitive on its lines and the scalars are `±1`.
The lines orthogonal to `w` form `D₆`. Hence `|W(E₇)| = 63 · 2 · 23040 = 2903040`
(`ComplexReflectionGroup.card_of_isPrimGroup_e7`).

## The groups of type `E₈`

Let `f₀, …, f₇` be orthonormal. The lines of `E₈` are the `56` lines of `D₈` and the `64` lines of
the vectors `c_S = ½ ∑ ±fᵢ` with an even number of signs `-`; the vectors `c_S` and `c_{Sᶜ}` span
the same line (`ComplexReflectionGroup.ncard_e8`). We take `v = f₀ - f₁`. The lines orthogonal to
`v` are the lines of `E₇` on `f₂, …, f₇` and `½ (f₀ + f₁)` (`ComplexReflectionGroup.orthLines_e8`).
These vectors span a proper subspace `K`; by restriction to `K`
(`ComplexReflectionGroup.card_restrictLines`), the group they generate has the order of `W(E₇)`.
Hence `|W(E₈)| = 120 · 2 · 2903040 = 696729600`
(`ComplexReflectionGroup.card_of_isPrimGroup_e8`).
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

/-- **`E₆` has `36` lines** [LT, Table D.2]. -/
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

/-- **The order of `W(E₆)`** is `51840` [LT, Theorem 8.54 (iii)]. -/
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
/-- **The groups of type `E₆`** have order `51840` [LT, Theorem 8.54 (iii)]. -/
theorem card_of_isPrimGroup_e6 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .E6) :
    Nat.card G = 51840 := by
  obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
  exact card_e6 hf hfw hw hspan

end E6

section E7

variable {f : Fin 6 → V} {w : V} (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
  (hw : inner ℂ w w = (1 / 2 : ℂ))
include hf hfw hw

omit [FiniteDimensional ℂ V] hf hfw in
theorem e7_hv : inner ℂ w w = ((8 - Fintype.card (Fin 6) : ℝ) / 4 : ℝ) := by
  rw [hw, Fintype.card_fin]; push_cast; norm_num

omit [FiniteDimensional ℂ V] hf in
theorem inner_w_dPlusCoset_e7 (S : Finset (Fin 6)) :
    inner ℂ w (dPlusCoset f w S) = 1 / 2 := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  simp only [dPlusCoset, inner_add_right, inner_sum, inner_smul_right, hwf, mul_zero,
    Finset.sum_const_zero, zero_add, hw]

omit [FiniteDimensional ℂ V] in
theorem inner_dPlusCoset_self_e7 (S : Finset (Fin 6)) :
    inner ℂ (dPlusCoset f w S) (dPlusCoset f w S) = (2 : ℂ) := by
  rw [inner_dPlusCoset_dPlusCoset hf hfw, hw]
  have : ∀ i, ((if i ∈ S then -1 else 1) * (if i ∈ S then -1 else 1) : ℂ) = 1 := fun i => by
    split_ifs <;> norm_num
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

omit [FiniteDimensional ℂ V] hf hfw in
theorem inner_two_smul_e7 : inner ℂ ((2 : ℂ) • w) ((2 : ℂ) • w) = (2 : ℂ) := by
  rw [inner_smul_left, inner_smul_right, hw]; simp [map_ofNat]

theorem latticeLines_e7 : latticeLines (dPlusLattice f w) =
    dLines f 2 ∪ {ℓ | ∃ S : Finset (Fin 6), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f w S} ∪
      {ℂ ∙ w} := by
  have hh : inner ℂ (dPlusVector f w) (dPlusVector f w) = (2 : ℂ) := by
    rw [← dPlusCoset_empty]; exact inner_dPlusCoset_self_e7 hf hfw hw ∅
  have hΛ := isIntegralLattice_dPlusLattice hf hfw hh
  have hseeds := seeds_subset_latticeLines_dPlusLattice hf hfw (e7_hv hw)
  apply le_antisymm
  · rintro _ ⟨r, hr, rfl⟩
    rcases dPlus_root_lines hf hfw (e7_hv hw) (by simp) hr with
      h | ⟨S, hS, h⟩ | ⟨-, h⟩ | ⟨h7, -⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨S, hS, h⟩)
    · exact Or.inr h
    · simp at h7
  · rintro _ ((h | ⟨S, hS, rfl⟩) | rfl)
    · exact hseeds (Or.inl h)
    · exact dPlusCoset_mem hf hfw (isStarClosed_latticeLines hΛ) (fun ℓ hℓ => hseeds (Or.inl hℓ))
        (hseeds (Or.inr rfl)) S hS
    · refine ⟨(2 : ℂ) • w, ⟨⟨-∑ i, f i, ⟨fun _ => -1, fun _ => Subring.neg_mem _ (Subring.one_mem _),
        ⟨-3, Subring.neg_mem _ (Subring.mem_bot.mpr ⟨3, by norm_num⟩), by simp; norm_num⟩,
        by simp [Finset.sum_neg_distrib]⟩, 2, Subring.mem_bot.mpr ⟨2, by norm_num⟩, ?_⟩,
        inner_two_smul_e7 hw⟩, span_smul_of_ne_zero two_ne_zero w⟩
      rw [dPlusVector, smul_add, Finset.smul_sum]
      simp only [smul_smul]
      norm_num

/-- **`E₇` has `63` lines** [LT, Table D.2]. -/
theorem ncard_e7 : (latticeLines (dPlusLattice f w)).ncard = 63 := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  rw [latticeLines_e7 hf hfw hw]
  have hP : {ℓ | ∃ S : Finset (Fin 6), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f w S} =
      (fun S => ℂ ∙ dPlusCoset f w S) '' ↑(Finset.univ.filter fun S : Finset (Fin 6) =>
        Even S.card) := by
    ext ℓ; simp [eq_comm]
  have hinj : Function.Injective fun S : Finset (Fin 6) => ℂ ∙ dPlusCoset f w S := by
    intro S T h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ dPlusCoset f w S = ℂ ∙ dPlusCoset f w T from h) ▸
        Submodule.mem_span_singleton_self (dPlusCoset f w S))
    have h1 := congrArg (inner ℂ w) ht
    rw [inner_smul_right, inner_w_dPlusCoset_e7 hfw hw, inner_w_dPlusCoset_e7 hfw hw] at h1
    have ht1 : t = 1 := by linear_combination 2 * h1
    rw [ht1, one_smul] at ht
    ext a
    have h2 := congrArg (inner ℂ (f a)) ht
    rw [inner_f_dPlusCoset hf hfw, inner_f_dPlusCoset hf hfw] at h2
    by_cases ha : a ∈ S <;> by_cases hb : a ∈ T <;> simp [ha, hb] at h2 ⊢ <;> norm_num at h2
  have hdisj : Disjoint (dLines f 2)
      {ℓ | ∃ S : Finset (Fin 6), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f w S} := by
    rw [Set.disjoint_left]
    rintro ℓ ⟨h, j, -, ζ, -, rfl⟩ ⟨S, -, hS⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hS ▸ Submodule.mem_span_singleton_self (dPlusCoset f w S))
    have := congrArg (inner ℂ w) ht
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hwf h, hwf j,
      inner_w_dPlusCoset_e7 hfw hw] at this
    norm_num at this
  have hfinD : (dLines f 2).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_dLines hf two_pos]; decide)
  have hfinP : {ℓ | ∃ S : Finset (Fin 6), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f w S}.Finite := by
    rw [hP]; exact (Finset.finite_toSet _).image _
  have hw0 : ℂ ∙ w ∉ dLines f 2 ∪
      {ℓ | ∃ S : Finset (Fin 6), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f w S} := by
    rintro (⟨h, j, -, ζ, -, hx⟩ | ⟨S, -, hS⟩)
    · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (hx ▸ Submodule.mem_span_singleton_self w)
      have := congrArg (inner ℂ w) ht
      rw [inner_smul_right, inner_sub_right, inner_smul_right, hwf h, hwf j, hw] at this
      norm_num at this
    · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (hS ▸ Submodule.mem_span_singleton_self (dPlusCoset f w S))
      have := congrArg (inner ℂ (f 0)) ht
      rw [inner_smul_right, hfw, inner_f_dPlusCoset hf hfw] at this
      split_ifs at this <;> norm_num at this
  rw [Set.union_singleton, Set.ncard_insert_of_notMem hw0 (hfinD.union hfinP),
    Set.ncard_union_eq hdisj hfinD hfinP, ncard_dLines hf two_pos, hP,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  decide

/-- **`W(E₇)` is transitive on its lines.** -/
theorem orbit_e7 : {m | ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
    (ℂ ∙ w).map (linMap g) = m} = latticeLines (dPlusLattice f w) := by
  have hh : inner ℂ (dPlusVector f w) (dPlusVector f w) = (2 : ℂ) := by
    rw [← dPlusCoset_empty]; exact inner_dPlusCoset_self_e7 hf hfw hw ∅
  have hΛ := isIntegralLattice_dPlusLattice hf hfw hh
  have hwL : ℂ ∙ w ∈ latticeLines (dPlusLattice f w) := by
    rw [latticeLines_e7 hf hfw hw]; exact Or.inr rfl
  have hmem : ∀ T : Finset (Fin 6), Even T.card →
      ℂ ∙ dPlusCoset f w T ∈ latticeLines (dPlusLattice f w) := fun T hT => by
    rw [latticeLines_e7 hf hfw hw]; exact Or.inl (Or.inr ⟨T, hT, rfl⟩)
  have hw0 : w ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hw; norm_num at hw
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup ((finite_latticeRoots hΛ one_le_of_mem_bot).image _)
      (isStarClosed_latticeLines hΛ) hg _ hwL
  have h0 : ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
      (ℂ ∙ w).map (linMap g) = ℂ ∙ ((2 : ℂ) • w) :=
    ⟨1, one_mem _, by rw [span_smul_of_ne_zero two_ne_zero, map_span_eq]; rfl⟩
  have hC : ∀ T : Finset (Fin 6), Even T.card →
      ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)),
        (ℂ ∙ w).map (linMap g) = ℂ ∙ dPlusCoset f w T := by
    intro T hT
    refine exists_map_eq_of_inner hw0 (hmem T hT)
      (by rw [span_smul_of_ne_zero two_ne_zero]; exact hwL)
      (inner_dPlusCoset_self_e7 hf hfw hw T) (inner_two_smul_e7 hw) ?_ h0
    rw [inner_smul_left, inner_w_dPlusCoset_e7 hfw hw]
    simp [map_ofNat]
  intro ℓ hℓ
  rw [latticeLines_e7 hf hfw hw] at hℓ
  rcases hℓ with (⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨S, hS, rfl⟩) | rfl
  · have hthird : ∀ h j : Fin 6, ∃ k, k ≠ h ∧ k ≠ j := by decide
    obtain ⟨k, hkh, hkj⟩ := hthird h j
    have hd : ℂ ∙ (f h - ζ • f j) ∈ latticeLines (dPlusLattice f w) := by
      rw [latticeLines_e7 hf hfw hw]; exact Or.inl (Or.inl ⟨h, j, hhj, ζ, hζ, rfl⟩)
    have hb : ∀ T : Finset (Fin 6), inner ℂ (dPlusCoset f w T) (f h - ζ • f j) =
        starRingEnd ℂ ((if h ∈ T then -1 else 1) / 2) -
          ζ * starRingEnd ℂ ((if j ∈ T then -1 else 1) / 2) := fun T => by
      rw [inner_sub_right, inner_smul_right, ← inner_conj_symm (dPlusCoset f w T) (f h),
        ← inner_conj_symm (dPlusCoset f w T) (f j), inner_f_dPlusCoset hf hfw,
        inner_f_dPlusCoset hf hfw]
    rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl
    · have hT : Even ({h, k} : Finset (Fin 6)).card := by
        rw [Finset.card_pair (Ne.symm hkh)]; exact even_two
      refine exists_map_eq_of_inner hw0 hd (hmem _ hT)
        (inner_self_sub_smul_eq_two hf hhj (by simp)) (inner_dPlusCoset_self_e7 hf hfw hw _) ?_
        (hC _ hT)
      rw [hb]
      simp [Ne.symm hhj, hkj.symm, map_ofNat]
      norm_num
    · refine exists_map_eq_of_inner hw0 hd (hmem ∅ (by simp))
        (inner_self_sub_smul_eq_two hf hhj (by simp)) (inner_dPlusCoset_self_e7 hf hfw hw _) ?_
        (hC ∅ (by simp))
      rw [hb]
      simp [map_ofNat]
      norm_num
  · exact hC S hS
  · exact ⟨1, one_mem _, by rw [map_span_eq]; rfl⟩

/-- The scalars `c` with `c w` in the orbit of `w` are `±1`. -/
theorem ncard_scalars_e7 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f w)), g w = c • w}.ncard =
      2 := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  have hw0 : w ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hw; norm_num at hw
  refine ncard_scalars_orbit_real
    (S := Set.range fun p : (Fin 6 → ℝ) × ℝ => ∑ i, (p.1 i : ℂ) • f i + (p.2 : ℂ) • w)
    ?_ ?_ ⟨(fun _ => 0, 1), by simp⟩ hw0 (by rw [latticeLines_e7 hf hfw hw]; exact Or.inr rfl)
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [inner_add_left, inner_add_right, inner_add_right, hf.inner_sum, inner_sum, sum_inner]
    simp only [inner_smul_left, inner_smul_right, hfw, hwf, hw, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, Complex.conj_ofReal]
    simp
  · intro ℓ hℓ
    rw [latticeLines_e7 hf hfw hw] at hℓ
    rcases hℓ with (⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨S, -, rfl⟩) | rfl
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
    · exact ⟨w, ⟨(fun _ => 0, 1), by simp⟩, rfl⟩

/-- The lines of `E₇` orthogonal to `w` form `D₆`. -/
theorem orthLines_e7 : orthLines (latticeLines (dPlusLattice f w)) w = dLines f 2 := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  apply le_antisymm
  · rintro ℓ ⟨hℓ, hv⟩
    rw [latticeLines_e7 hf hfw hw] at hℓ
    rcases hℓ with (h | ⟨S, -, rfl⟩) | rfl
    · exact h
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_conj_symm,
        inner_w_dPlusCoset_e7 hfw hw] at hv
      norm_num at hv
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hw] at hv
      norm_num at hv
  · intro ℓ hℓ
    refine ⟨by rw [latticeLines_e7 hf hfw hw]; exact Or.inl (Or.inl hℓ), ?_⟩
    obtain ⟨h, j, -, ζ, -, rfl⟩ := hℓ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_smul_left,
      hfw, hfw]
    simp

/-- **The order of `W(E₇)`** is `2903040` [LT, Theorem 8.54 (ii)]. The theorem and its proof
print `2 902 040`, a misprint for `2¹⁰ · 3⁴ · 5 · 7 = 2903040`, the value in [LT, Table D.2]. -/
theorem card_e7 (hspan : Submodule.span ℂ (Set.range f ∪ {w}) = ⊤) :
    Nat.card (lineReflectionGroup (latticeLines (dPlusLattice f w))) = 2903040 := by
  have hM := isFrameModel_dPlusLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
    (by norm_num) hspan
  have : Nontrivial V := ⟨⟨f 0, 0, hf.ne_zero 0⟩⟩
  have hw0 : w ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hw; norm_num at hw
  have := finite_lineReflectionGroup hM.finite isLineSystem_latticeLines
    (isStarClosed_latticeLines hM.integral) hM.not_isDecomposable hM.sSup_eq_top
  rw [card_lineReflectionGroup isLineSystem_latticeLines hM.rootLines_eq w,
    ncard_orbit_eq_mul hw0, orbit_e7 hf hfw hw, ncard_e7 hf hfw hw, ncard_scalars_e7 hf hfw hw,
    orthLines_e7 hf hfw hw, card_dGroup hf]
  rfl

omit hf hfw hw in
/-- **The groups of type `E₇`** have order `2903040` [LT, Theorem 8.54 (ii)]. The theorem and its
proof print `2 902 040`, a misprint for `2¹⁰ · 3⁴ · 5 · 7 = 2903040`, the value in
[LT, Table D.2]. -/
theorem card_of_isPrimGroup_e7 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .E7) :
    Nat.card G = 2903040 := by
  obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
  exact card_e7 hf hfw hw hspan

end E7

section Transfer

omit [FiniteDimensional ℂ V] in
/-- The model `D_n + ℤ(½ ∑ fᵢ + w)` within the span `K` of the `fᵢ` and `w`. -/
theorem restrictLines_dPlus {n : ℕ} (F : Fin n → V) (W : V) :
    restrictLines (span ℂ (Set.range F ∪ {W})) (latticeLines (dPlusLattice F W)) =
      latticeLines (dPlusLattice (fun i => (⟨F i, (le_span_union F W).1 i⟩ :
        span ℂ (Set.range F ∪ {W}))) ⟨W, (le_span_union F W).2⟩) := by
  set K := span ℂ (Set.range F ∪ {W})
  set F' : Fin n → K := fun i => ⟨F i, (le_span_union F W).1 i⟩
  set W' : K := ⟨W, (le_span_union F W).2⟩
  have hcoe : ∀ (x : Fin n → ℂ) (c : ℂ),
      ((∑ i, x i • F' i + c • dPlusVector F' W' : K) : V) = ∑ i, x i • F i + c • dPlusVector F W := by
    intro x c
    simp [dPlusVector, F', W']
  have hmem : ∀ x : K, (x : V) ∈ dPlusLattice F W ↔ x ∈ dPlusLattice F' W' := by
    intro x
    constructor
    · rintro ⟨_, ⟨y, hy, hs, rfl⟩, c, hc, hx⟩
      exact ⟨_, ⟨y, hy, hs, rfl⟩, c, hc, Subtype.ext (by rw [hx, hcoe])⟩
    · rintro ⟨_, ⟨y, hy, hs, rfl⟩, c, hc, rfl⟩
      exact ⟨_, ⟨y, hy, hs, rfl⟩, c, hc, hcoe y c⟩
  have hcomap : ∀ x : K, (ℂ ∙ (x : V)).comap K.subtype = ℂ ∙ x := by
    intro x
    rw [← Submodule.comap_map_eq_of_injective K.injective_subtype (ℂ ∙ x), Submodule.map_span,
      Set.image_singleton]
    rfl
  ext ℓ'
  constructor
  · rintro ⟨_, ⟨r, ⟨hrΛ, hrr⟩, rfl⟩, rfl⟩
    have hrK : r ∈ K := (dPlusLines_le F W _ ⟨r, ⟨hrΛ, hrr⟩, rfl⟩)
      (Submodule.mem_span_singleton_self r)
    refine ⟨⟨r, hrK⟩, ⟨(hmem ⟨r, hrK⟩).mp hrΛ, ?_⟩, (hcomap ⟨r, hrK⟩).symm⟩
    rw [Submodule.coe_inner]; exact hrr
  · rintro ⟨r', ⟨hrΛ, hrr⟩, rfl⟩
    refine ⟨ℂ ∙ (r' : V), ⟨r', ⟨(hmem r').mpr hrΛ, ?_⟩, rfl⟩, hcomap r'⟩
    rw [← Submodule.coe_inner]; exact hrr

end Transfer

section E8

variable {f : Fin 8 → V} (hf : Orthonormal ℂ f)
include hf

omit [FiniteDimensional ℂ V] hf in
theorem e8_hv : inner ℂ (0 : V) 0 = ((8 - Fintype.card (Fin 8) : ℝ) / 4 : ℝ) := by simp

omit [FiniteDimensional ℂ V] hf in
theorem e8_hf0 : ∀ i, inner ℂ (f i) (0 : V) = 0 := fun _ => inner_zero_right _

omit [FiniteDimensional ℂ V] in
theorem inner_dPlusCoset_self_e8 (S : Finset (Fin 8)) :
    inner ℂ (dPlusCoset f 0 S) (dPlusCoset f 0 S) = (2 : ℂ) := by
  rw [inner_dPlusCoset_dPlusCoset hf e8_hf0, inner_zero_left]
  have : ∀ i, ((if i ∈ S then -1 else 1) * (if i ∈ S then -1 else 1) : ℂ) = 1 := fun i => by
    split_ifs <;> norm_num
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

omit [FiniteDimensional ℂ V] hf in
theorem dPlusCoset_compl_e8 (S : Finset (Fin 8)) :
    dPlusCoset f 0 Sᶜ = -dPlusCoset f 0 S := by
  simp only [dPlusCoset, add_zero, ← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi] <;> norm_num

theorem latticeLines_e8 : latticeLines (dPlusLattice f 0) =
    dLines f 2 ∪ {ℓ | ∃ S : Finset (Fin 8), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f 0 S} := by
  have hh : inner ℂ (dPlusVector f 0) (dPlusVector f 0) = (2 : ℂ) := by
    rw [← dPlusCoset_empty]; exact inner_dPlusCoset_self_e8 hf ∅
  have hΛ := isIntegralLattice_dPlusLattice hf e8_hf0 hh
  have hseeds := seeds_subset_latticeLines_dPlusLattice hf e8_hf0 e8_hv
  apply le_antisymm
  · rintro _ ⟨r, hr, rfl⟩
    rcases dPlus_root_lines hf e8_hf0 e8_hv (by simp) hr with h | ⟨S, hS, h⟩ | ⟨h6, -⟩ | ⟨h7, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨S, hS, h⟩
    · simp at h6
    · simp at h7
  · rintro _ (h | ⟨S, hS, rfl⟩)
    · exact hseeds (Or.inl h)
    · exact dPlusCoset_mem hf e8_hf0 (isStarClosed_latticeLines hΛ)
        (fun ℓ hℓ => hseeds (Or.inl hℓ)) (hseeds (Or.inr rfl)) S hS

omit [FiniteDimensional ℂ V] hf in
theorem fin8_cases (h : Fin 8) : h = 0 ∨ h = 1 ∨ ∃ h' : Fin 6, h = h'.succ.succ := by
  rcases Fin.eq_zero_or_eq_succ h with rfl | ⟨h1, rfl⟩
  · exact Or.inl rfl
  rcases Fin.eq_zero_or_eq_succ h1 with rfl | ⟨h2, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨h2, rfl⟩)

omit [FiniteDimensional ℂ V] hf in
theorem succ_succ_ne_one_e8 (h : Fin 6) : h.succ.succ ≠ (1 : Fin 8) := by
  rw [Ne, Fin.ext_iff]; simp

/-- The embedding `i ↦ i + 2` of `Fin 6` into `Fin 8`. -/
def e8Emb : Fin 6 ↪ Fin 8 :=
  ⟨fun i => i.succ.succ, fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)⟩

omit [FiniteDimensional ℂ V] hf in
@[simp] theorem e8Emb_apply (i : Fin 6) : e8Emb i = i.succ.succ := rfl

omit [FiniteDimensional ℂ V] hf in
theorem zero_notMem_map_e8Emb (T : Finset (Fin 6)) : (0 : Fin 8) ∉ T.map e8Emb := by
  simp [Fin.succ_ne_zero]

omit [FiniteDimensional ℂ V] hf in
theorem one_notMem_map_e8Emb (T : Finset (Fin 6)) : (1 : Fin 8) ∉ T.map e8Emb := by
  simp only [Finset.mem_map, e8Emb_apply, not_exists, not_and]
  exact fun i _ => succ_succ_ne_one_e8 i

omit [FiniteDimensional ℂ V] hf in
theorem succ_succ_mem_map_e8Emb (T : Finset (Fin 6)) (i : Fin 6) :
    i.succ.succ ∈ T.map e8Emb ↔ i ∈ T :=
  Finset.mem_map' e8Emb

/-- **`E₈` has `120` lines** [LT, Table D.2]. -/
theorem ncard_e8 : (latticeLines (dPlusLattice f 0)).ncard = 120 := by
  classical
  have ho := orthonormal_iff_ite.mp hf
  rw [latticeLines_e8 hf]
  set P0 := Finset.univ.filter fun S : Finset (Fin 8) => Even S.card ∧ (0 : Fin 8) ∉ S
  have hP : {ℓ | ∃ S : Finset (Fin 8), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f 0 S} =
      (fun S => ℂ ∙ dPlusCoset f 0 S) '' ↑P0 := by
    ext ℓ
    constructor
    · rintro ⟨S, hS, rfl⟩
      by_cases h0 : (0 : Fin 8) ∈ S
      · refine ⟨Sᶜ, by simp [P0, h0, Finset.card_compl]; exact (show Even 8 by decide).tsub hS, ?_⟩
        · simp only
          rw [dPlusCoset_compl_e8, ← neg_one_smul ℂ, span_smul_of_ne_zero (by norm_num)]
      · exact ⟨S, by simp [P0, hS, h0], rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S, (Finset.mem_filter.mp hS).2.1, rfl⟩
  have hinj : Set.InjOn (fun S : Finset (Fin 8) => ℂ ∙ dPlusCoset f 0 S) ↑P0 := by
    intro S hS T hT h
    have hS0 := (Finset.mem_filter.mp hS).2.2
    have hT0 := (Finset.mem_filter.mp hT).2.2
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ dPlusCoset f 0 S = ℂ ∙ dPlusCoset f 0 T from h) ▸
        Submodule.mem_span_singleton_self (dPlusCoset f 0 S))
    have h1 := congrArg (inner ℂ (f 0)) ht
    rw [inner_smul_right, inner_f_dPlusCoset hf e8_hf0, inner_f_dPlusCoset hf e8_hf0] at h1
    simp only [hS0, hT0, ↓reduceIte] at h1
    have ht1 : t = 1 := by linear_combination 2 * h1
    rw [ht1, one_smul] at ht
    ext a
    have h2 := congrArg (inner ℂ (f a)) ht
    rw [inner_f_dPlusCoset hf e8_hf0, inner_f_dPlusCoset hf e8_hf0] at h2
    by_cases ha : a ∈ S <;> by_cases hb : a ∈ T <;> simp [ha, hb] at h2 ⊢ <;> norm_num at h2
  have hdisj : Disjoint (dLines f 2)
      {ℓ | ∃ S : Finset (Fin 8), Even S.card ∧ ℓ = ℂ ∙ dPlusCoset f 0 S} := by
    rw [Set.disjoint_left]
    rintro ℓ ⟨h, j, -, ζ, -, rfl⟩ ⟨S, -, hS⟩
    have hthird : ∀ h j : Fin 8, ∃ k, k ≠ h ∧ k ≠ j := by decide
    obtain ⟨k, hkh, hkj⟩ := hthird h j
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hS ▸ Submodule.mem_span_singleton_self (dPlusCoset f 0 S))
    have := congrArg (inner ℂ (f k)) ht
    rw [inner_smul_right, inner_sub_right, inner_smul_right, ho, ho,
      inner_f_dPlusCoset hf e8_hf0] at this
    simp only [hkh, hkj, ↓reduceIte] at this
    split_ifs at this <;> norm_num at this
  rw [Set.ncard_union_eq hdisj
    (Set.finite_of_ncard_ne_zero (by rw [ncard_dLines hf two_pos]; decide))
    (by rw [hP]; exact (Finset.finite_toSet _).image _), ncard_dLines hf two_pos, hP,
    hinj.ncard_image, Set.ncard_coe_finset]
  decide

theorem reach_coset_e8 {S T : Finset (Fin 8)} (hS : Even S.card) (hT : Even T.card) {a b : Fin 8}
    (hab : a ≠ b) (hST : ∀ i, (i ∈ S ↔ i ∈ T) ↔ (i ≠ a ∧ i ≠ b)) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (h : ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f 0)),
      (ℂ ∙ v₀).map (linMap g) = ℂ ∙ dPlusCoset f 0 T) :
    ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f 0)),
      (ℂ ∙ v₀).map (linMap g) = ℂ ∙ dPlusCoset f 0 S := by
  have hprod : ∀ i, ((if i ∈ T then -1 else 1) * (if i ∈ S then -1 else 1) : ℂ) =
      if i = a ∨ i = b then -1 else 1 := by
    intro i
    have key : (i ∈ S ↔ i ∈ T) ↔ ¬(i = a ∨ i = b) := by rw [hST i, not_or]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> by_cases hiab : i = a ∨ i = b <;>
      simp only [hiS, hiT, hiab, iff_true, iff_false, not_true,
        not_false_eq_true, ↓reduceIte] at key ⊢ <;> norm_num
  have hsum : ∑ i : Fin 8, (if i = a ∨ i = b then (-1 : ℂ) else 1) = 4 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have h1 : (Finset.univ.filter fun i : Fin 8 => i = a ∨ i = b) = {a, b} := by ext; simp
    have h2 : (Finset.univ.filter fun i : Fin 8 => ¬(i = a ∨ i = b)) = ({a, b} : Finset (Fin 8))ᶜ := by
      ext; simp
    rw [h1, h2, Finset.card_compl, Finset.card_pair hab, Fintype.card_fin]
    norm_num
  refine exists_map_eq_of_inner hv₀ ?_ ?_ (inner_dPlusCoset_self_e8 hf S)
    (inner_dPlusCoset_self_e8 hf T) ?_ h
  · rw [latticeLines_e8 hf]; exact Or.inr ⟨S, hS, rfl⟩
  · rw [latticeLines_e8 hf]; exact Or.inr ⟨T, hT, rfl⟩
  · rw [inner_dPlusCoset_dPlusCoset hf e8_hf0, inner_zero_left]
    simp only [hprod, hsum]
    norm_num

theorem reach_all_cosets_e8 {v₀ : V} (hv₀ : v₀ ≠ 0)
    (h0 : ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f 0)),
      (ℂ ∙ v₀).map (linMap g) = ℂ ∙ dPlusCoset f 0 ∅) :
    ∀ S : Finset (Fin 8), Even S.card →
      ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f 0)),
        (ℂ ∙ v₀).map (linMap g) = ℂ ∙ dPlusCoset f 0 S := by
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
  refine reach_coset_e8 hf ⟨m, by omega⟩ hT (Ne.symm hba) (fun i => ?_) hv₀
    (ih _ (by omega) T hTcard (hTcard ▸ hT))
  have hbS := (Finset.mem_erase.mp hb).2
  simp only [T, Finset.mem_erase]
  by_cases hia : i = a <;> by_cases hib : i = b <;> simp_all

/-- **`W(E₈)` is transitive on its lines.** -/
theorem orbit_e8 : {m | ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f 0)),
    (ℂ ∙ (f 0 - f 1)).map (linMap g) = m} = latticeLines (dPlusLattice f 0) := by
  have ho := orthonormal_iff_ite.mp hf
  have hh : inner ℂ (dPlusVector f 0) (dPlusVector f 0) = (2 : ℂ) := by
    rw [← dPlusCoset_empty]; exact inner_dPlusCoset_self_e8 hf ∅
  have hΛ := isIntegralLattice_dPlusLattice hf e8_hf0 hh
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have hvL : ℂ ∙ (f 0 - f 1) ∈ latticeLines (dPlusLattice f 0) := by
    rw [latticeLines_e8 hf]; exact Or.inl ⟨0, 1, h01, 1, one_pow 2, by rw [one_smul]⟩
  have hv2 : inner ℂ (f 0 - f 1) (f 0 - f 1) = (2 : ℂ) := by
    have := inner_self_sub_smul_eq_two hf h01 (ζ := 1) (by simp); rwa [one_smul] at this
  have hne : f 0 - f 1 ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hv2; norm_num at hv2
  have hmem : ∀ T : Finset (Fin 8), Even T.card →
      ℂ ∙ dPlusCoset f 0 T ∈ latticeLines (dPlusLattice f 0) := fun T hT => by
    rw [latticeLines_e8 hf]; exact Or.inr ⟨T, hT, rfl⟩
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup ((finite_latticeRoots hΛ one_le_of_mem_bot).image _)
      (isStarClosed_latticeLines hΛ) hg _ hvL
  have hbase : ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f 0)),
      (ℂ ∙ (f 0 - f 1)).map (linMap g) = ℂ ∙ (f 0 - f 1) :=
    ⟨1, one_mem _, by rw [map_span_eq]; rfl⟩
  have h02 : Even ({0, 2} : Finset (Fin 8)).card := by decide
  have hS0 : ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f 0)),
      (ℂ ∙ (f 0 - f 1)).map (linMap g) = ℂ ∙ dPlusCoset f 0 {0, 2} := by
    refine exists_map_eq_of_inner hne (hmem _ h02) hvL (inner_dPlusCoset_self_e8 hf _) hv2 ?_ hbase
    rw [inner_sub_left, inner_f_dPlusCoset hf e8_hf0, inner_f_dPlusCoset hf e8_hf0]
    simp only [show (0 : Fin 8) ∈ ({0, 2} : Finset (Fin 8)) by decide,
      show (1 : Fin 8) ∉ ({0, 2} : Finset (Fin 8)) by decide, ↓reduceIte]
    norm_num
  have h0 := reach_coset_e8 hf (S := ∅) (by simp) h02 (a := 0) (b := 2) (by decide)
    (fun i => by by_cases h0 : i = 0 <;> by_cases h2 : i = 2 <;> simp [h0, h2]) hne hS0
  have hC := reach_all_cosets_e8 hf hne h0
  intro ℓ hℓ
  rw [latticeLines_e8 hf] at hℓ
  rcases hℓ with ⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨S, hS, rfl⟩
  · have hthird : ∀ h j : Fin 8, ∃ k, k ≠ h ∧ k ≠ j := by decide
    obtain ⟨k, hkh, hkj⟩ := hthird h j
    have hd : ℂ ∙ (f h - ζ • f j) ∈ latticeLines (dPlusLattice f 0) := by
      rw [latticeLines_e8 hf]; exact Or.inl ⟨h, j, hhj, ζ, hζ, rfl⟩
    have hb : ∀ T : Finset (Fin 8), inner ℂ (dPlusCoset f 0 T) (f h - ζ • f j) =
        starRingEnd ℂ ((if h ∈ T then -1 else 1) / 2) -
          ζ * starRingEnd ℂ ((if j ∈ T then -1 else 1) / 2) := fun T => by
      rw [inner_sub_right, inner_smul_right, ← inner_conj_symm (dPlusCoset f 0 T) (f h),
        ← inner_conj_symm (dPlusCoset f 0 T) (f j), inner_f_dPlusCoset hf e8_hf0,
        inner_f_dPlusCoset hf e8_hf0]
    rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl
    · have hT : Even ({h, k} : Finset (Fin 8)).card := by
        rw [Finset.card_pair (Ne.symm hkh)]; exact even_two
      refine exists_map_eq_of_inner hne hd (hmem _ hT)
        (inner_self_sub_smul_eq_two hf hhj (by simp)) (inner_dPlusCoset_self_e8 hf _) ?_
        (hC _ hT)
      rw [hb]
      simp [Ne.symm hhj, hkj.symm, map_ofNat]
      norm_num
    · refine exists_map_eq_of_inner hne hd (hmem ∅ (by simp))
        (inner_self_sub_smul_eq_two hf hhj (by simp)) (inner_dPlusCoset_self_e8 hf _) ?_ h0
      rw [hb]
      simp [map_ofNat]
      norm_num
  · exact hC S hS

/-- The scalars `c` with `c (f₀ - f₁)` in the orbit of `f₀ - f₁` are `±1`. -/
theorem ncard_scalars_e8 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (dPlusLattice f 0)),
      g (f 0 - f 1) = c • (f 0 - f 1)}.ncard = 2 := by
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have hv2 : inner ℂ (f 0 - f 1) (f 0 - f 1) = (2 : ℂ) := by
    have := inner_self_sub_smul_eq_two hf h01 (ζ := 1) (by simp); rwa [one_smul] at this
  have hne : f 0 - f 1 ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hv2; norm_num at hv2
  refine ncard_scalars_orbit_real (S := Set.range fun r : Fin 8 → ℝ => ∑ i, (r i : ℂ) • f i)
    ?_ ?_ ⟨fun i => (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0), ?_⟩ hne
    (by rw [latticeLines_e8 hf]; exact Or.inl ⟨0, 1, h01, 1, one_pow 2, by rw [one_smul]⟩)
  · rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩
    rw [hf.inner_sum, Complex.im_sum]
    simp
  · intro ℓ hℓ
    rw [latticeLines_e8 hf] at hℓ
    rcases hℓ with ⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨S, -, rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = ζ := by
        rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp⟩
      refine ⟨_, ⟨fun i => (if i = h then 1 else 0) - r * (if i = j then 1 else 0), rfl⟩, ?_⟩
      congr 1
      simp [sub_smul, Finset.sum_sub_distrib, ite_smul]
    · refine ⟨_, ⟨fun i => if i ∈ S then -1 / 2 else 1 / 2, rfl⟩, ?_⟩
      refine congrArg (fun x => ℂ ∙ x) ?_
      rw [dPlusCoset, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi]
  · simp [sub_smul, Finset.sum_sub_distrib, ite_smul]

omit [FiniteDimensional ℂ V] hf in
/-- An `E₇` coset vector on `f₂, …, f₇` and `½ (f₀ + f₁)` is an `E₈` coset vector. -/
theorem dPlusCoset_e7_eq_e8 (T : Finset (Fin 6)) :
    dPlusCoset (fun i : Fin 6 => f i.succ.succ) ((1 / 2 : ℂ) • (f 0 + f 1)) T =
      dPlusCoset f 0 (T.map e8Emb) := by
  simp only [dPlusCoset, add_zero]
  rw [Fin.sum_univ_succ (n := 7), Fin.sum_univ_succ (n := 6)]
  simp only [zero_notMem_map_e8Emb, Fin.succ_zero_eq_one, one_notMem_map_e8Emb, ↓reduceIte,
    succ_succ_mem_map_e8Emb]
  module

/-- The lines of `E₈` orthogonal to `f₀ - f₁` form `E₇` on `f₂, …, f₇` and `½ (f₀ + f₁)`. -/
theorem orthLines_e8 :
    orthLines (latticeLines (dPlusLattice f 0)) (f 0 - f 1) =
      latticeLines (dPlusLattice (fun i : Fin 6 => f i.succ.succ) ((1 / 2 : ℂ) • (f 0 + f 1))) := by
  classical
  have ho := orthonormal_iff_ite.mp hf
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have hF : Orthonormal ℂ (fun i : Fin 6 => f i.succ.succ) :=
    hf.comp _ fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)
  have hFW : ∀ i : Fin 6, inner ℂ (f i.succ.succ) ((1 / 2 : ℂ) • (f 0 + f 1)) = 0 := fun i => by
    simp [inner_smul_right, inner_add_right, ho, Fin.succ_ne_zero, succ_succ_ne_one_e8]
  have hW : inner ℂ ((1 / 2 : ℂ) • (f 0 + f 1)) ((1 / 2 : ℂ) • (f 0 + f 1)) = (1 / 2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      ho, ho, ho, ho]
    simp [h01, Ne.symm h01, map_ofNat]
    norm_num
  set emb := e8Emb
  have hcoset : ∀ S : Finset (Fin 8), Even S.card → (0 : Fin 8) ∉ S → (1 : Fin 8) ∉ S →
      ∃ T : Finset (Fin 6), Even T.card ∧ ℂ ∙ dPlusCoset f 0 S =
        ℂ ∙ dPlusCoset (fun i : Fin 6 => f i.succ.succ) ((1 / 2 : ℂ) • (f 0 + f 1)) T := by
    intro S hS h0 h1
    set T := Finset.univ.filter fun i : Fin 6 => i.succ.succ ∈ S
    have hST : S = T.map emb := by
      ext x
      rcases fin8_cases x with rfl | rfl | ⟨x', rfl⟩
      · simp only [h0, false_iff]; exact zero_notMem_map_e8Emb T
      · simp only [h1, false_iff]; exact one_notMem_map_e8Emb T
      · rw [succ_succ_mem_map_e8Emb]
        simp [T]
    refine ⟨T, ?_, ?_⟩
    · rw [hST, Finset.card_map] at hS; exact hS
    · rw [dPlusCoset_e7_eq_e8, hST]
  have hinner : ∀ x : V, f 0 - f 1 ∈ (ℂ ∙ x)ᗮ ↔ inner ℂ x (f 0 - f 1) = 0 := fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right
  rw [latticeLines_e7 hF hFW hW]
  apply le_antisymm
  · rintro ℓ ⟨hℓ, hv⟩
    rw [latticeLines_e8 hf] at hℓ
    rcases hℓ with ⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨S, hS, rfl⟩
    · rw [hinner, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_left, ho, ho, ho, ho] at hv
      have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
      rcases fin8_cases h with rfl | rfl | ⟨h', rfl⟩ <;>
        rcases fin8_cases j with rfl | rfl | ⟨j', rfl⟩
      · exact absurd rfl hhj
      · right
        rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl
        · simp [h01] at hv
        · show ℂ ∙ (f 0 - (-1 : ℂ) • f 1) = ℂ ∙ ((1 / 2 : ℂ) • (f 0 + f 1))
          rw [span_smul_of_ne_zero (show (1 / 2 : ℂ) ≠ 0 by norm_num)]
          refine congrArg (fun x => ℂ ∙ x) ?_
          module
      · simp [Fin.succ_ne_zero, succ_succ_ne_one_e8, h01] at hv
      · right
        rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl
        · simp [h01, Ne.symm h01] at hv; norm_num at hv
        · show ℂ ∙ (f 1 - (-1 : ℂ) • f 0) = ℂ ∙ ((1 / 2 : ℂ) • (f 0 + f 1))
          rw [span_smul_of_ne_zero (show (1 / 2 : ℂ) ≠ 0 by norm_num)]
          refine congrArg (fun x => ℂ ∙ x) ?_
          module
      · exact absurd rfl hhj
      · simp [Fin.succ_ne_zero, succ_succ_ne_one_e8, Ne.symm h01] at hv
      · simp [Fin.succ_ne_zero, succ_succ_ne_one_e8, h01, hζ0] at hv
      · simp [Fin.succ_ne_zero, succ_succ_ne_one_e8, hζ0] at hv
      · exact Or.inl (Or.inl ⟨h', j', fun h => hhj (by rw [h]), ζ, hζ, rfl⟩)
    · rw [hinner, inner_sub_right, ← inner_conj_symm, ← inner_conj_symm (dPlusCoset f 0 S),
        inner_f_dPlusCoset hf e8_hf0, inner_f_dPlusCoset hf e8_hf0] at hv
      have h01S : ((0 : Fin 8) ∈ S ↔ (1 : Fin 8) ∈ S) := by
        by_cases a : (0 : Fin 8) ∈ S <;> by_cases b : (1 : Fin 8) ∈ S <;> simp [a, b, map_ofNat] at hv ⊢ <;>
          norm_num at hv
      by_cases h0 : (0 : Fin 8) ∈ S
      · have hc : Even Sᶜ.card := by
          rw [Finset.card_compl, Fintype.card_fin]; exact (show Even 8 by decide).tsub hS
        obtain ⟨T, hT, hTS⟩ := hcoset Sᶜ hc (by simp [h0]) (by simp [h01S.mp h0])
        refine Or.inl (Or.inr ⟨T, hT, ?_⟩)
        rw [← hTS, dPlusCoset_compl_e8, ← neg_one_smul ℂ, span_smul_of_ne_zero (by norm_num)]
      · obtain ⟨T, hT, hTS⟩ := hcoset S hS h0 (fun h => h0 (h01S.mpr h))
        exact Or.inl (Or.inr ⟨T, hT, hTS⟩)
  · rintro ℓ ((⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨T, hT, rfl⟩) | rfl)
    · refine ⟨by rw [latticeLines_e8 hf]; exact Or.inl ⟨h.succ.succ, j.succ.succ,
        fun h' => hhj (Fin.succ_injective _ (Fin.succ_injective _ h')), ζ, hζ, rfl⟩, ?_⟩
      rw [hinner]
      simp [inner_sub_left, inner_sub_right, inner_smul_left, ho, Fin.succ_ne_zero,
        succ_succ_ne_one_e8]
    · rw [dPlusCoset_e7_eq_e8]
      refine ⟨by rw [latticeLines_e8 hf]; exact Or.inr ⟨_, by rw [Finset.card_map]; exact hT, rfl⟩,
        ?_⟩
      rw [hinner, inner_sub_right, ← inner_conj_symm, ← inner_conj_symm (dPlusCoset f 0 _),
        inner_f_dPlusCoset hf e8_hf0, inner_f_dPlusCoset hf e8_hf0]
      simp only [zero_notMem_map_e8Emb T, one_notMem_map_e8Emb T, ↓reduceIte, sub_self]
    · refine ⟨?_, ?_⟩
      · rw [latticeLines_e8 hf, ← span_smul_of_ne_zero (show (2 : ℂ) ≠ 0 by norm_num), smul_smul]
        refine Or.inl ⟨0, 1, h01, -1, by norm_num, ?_⟩
        norm_num
      · rw [hinner]
        simp [inner_smul_left, inner_add_left, inner_sub_right, ho, h01, Ne.symm h01, hf.1]

/-- The group generated by the reflections in the lines of `E₇` on `f₂, …, f₇` and
`½ (f₀ + f₁)` has order `2903040`, although these vectors do not span `V`. -/
theorem card_e7_e8 : Nat.card (lineReflectionGroup (latticeLines
    (dPlusLattice (fun i : Fin 6 => f i.succ.succ) ((1 / 2 : ℂ) • (f 0 + f 1))))) = 2903040 := by
  have ho := orthonormal_iff_ite.mp hf
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  set F : Fin 6 → V := fun i => f i.succ.succ
  set W : V := (1 / 2 : ℂ) • (f 0 + f 1)
  set K := span ℂ (Set.range F ∪ {W})
  set F' : Fin 6 → K := fun i => ⟨F i, (le_span_union F W).1 i⟩
  set W' : K := ⟨W, (le_span_union F W).2⟩
  have hF' : Orthonormal ℂ F' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner]
    simp only [F', F, ho, (Fin.succ_injective _).eq_iff]
  have hFW' : ∀ i, inner ℂ (F' i) W' = 0 := fun i => by
    rw [Submodule.coe_inner]
    simp [F', W', F, W, inner_smul_right, inner_add_right, ho, Fin.succ_ne_zero,
      succ_succ_ne_one_e8]
  have hW' : inner ℂ W' W' = (1 / 2 : ℂ) := by
    rw [Submodule.coe_inner]
    simp only [W', W]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      ho, ho, ho, ho]
    simp [h01, Ne.symm h01, map_ofNat]
    norm_num
  have hspan : span ℂ (Set.range F' ∪ {W'}) = ⊤ := by
    have : Set.range F' ∪ {W'} = ((↑) : K → V) ⁻¹' (Set.range F ∪ {W}) := by
      ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro (⟨i, rfl⟩ | rfl)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨i, hi⟩ | hx)
        · exact Or.inl ⟨i, Subtype.ext hi⟩
        · exact Or.inr (Subtype.ext hx)
    rw [this]
    exact Submodule.span_span_coe_preimage
  rw [← card_restrictLines (dPlusLines_le F W), restrictLines_dPlus]
  exact card_e7 hF' hFW' hW' hspan

/-- **The order of `W(E₈)`** is `696729600` [LT, Theorem 8.54 (i)]. -/
theorem card_e8 (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    Nat.card (lineReflectionGroup (latticeLines (dPlusLattice f 0))) = 696729600 := by
  have hspan' : Submodule.span ℂ (Set.range f ∪ {0}) = ⊤ := by
    rw [Set.union_singleton, Submodule.span_insert_zero, hspan]
  have hM := isFrameModel_dPlusLattice hf e8_hf0 e8_hv (by norm_num) (by norm_num) hspan'
  have : Nontrivial V := ⟨⟨f 0, 0, hf.ne_zero 0⟩⟩
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have hne : f 0 - f 1 ≠ 0 := sub_ne_zero.mpr (hf.linearIndependent.injective.ne h01)
  have := finite_lineReflectionGroup hM.finite isLineSystem_latticeLines
    (isStarClosed_latticeLines hM.integral) hM.not_isDecomposable hM.sSup_eq_top
  rw [card_lineReflectionGroup isLineSystem_latticeLines hM.rootLines_eq (f 0 - f 1),
    ncard_orbit_eq_mul hne, orbit_e8 hf, ncard_e8 hf, ncard_scalars_e8 hf, orthLines_e8 hf,
    card_e7_e8 hf]

omit hf in
/-- **The groups of type `E₈`** have order `696729600` [LT, Theorem 8.54 (i)]. -/
theorem card_of_isPrimGroup_e8 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .E8) :
    Nat.card G = 696729600 := by
  obtain ⟨f, hf, hspan, rfl⟩ := hG
  exact card_e8 hf hspan

end E8

end ComplexReflectionGroup
