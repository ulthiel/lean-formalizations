/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.DOmegaLattice

/-!
# The indecomposable `3`-systems

The classification of the indecomposable `3`-systems [LT, Theorem 7.31] is a step of the
classification of the primitive groups of rank at least `3` whose reflections have order `2`. We
build an indecomposable `3`-system `L` from a maximal subsystem `D_m^{(k)}` by one simple
extension and use [LT, Theorems 7.21, 7.22] for that step. [LT] instead follow a chain of simple
extensions from a star; starting from a maximal subsystem is our own.

This file treats the systems containing `D_3^{(3)}`: they are `D_m^{(3)}`, `K_5` and `K_6`
(`threeSystem_complex`). The systems without `D_3^{(3)}` and the complete list
(`threeSystem_classification`) are in `RealThreeSystems`.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Chains

/-- The steps of a chain of simple extensions are inclusions. -/
theorem subset_of_reflTransGen {L M : Set (Submodule ℂ V)}
    (h : Relation.ReflTransGen (fun L₁ L₂ => IsSimpleExtension L₁ L₂ ∧ ¬ IsDecomposable L₂) L M) :
    L ⊆ M := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hstep ih => exact ih.trans hstep.1.1

/-- [LT, Theorem 7.13] If `M ⊊ L` are indecomposable star-closed line systems, `M` nonempty and
`L` finite, then some indecomposable simple extension of `M` lies in `L`. -/
theorem exists_simpleExtension {M L : Set (Submodule ℂ V)} (hMs : IsStarClosed M)
    (hLs : IsStarClosed L) (hML : M ⊆ L) (hM : ¬ IsDecomposable M) (hL : ¬ IsDecomposable L)
    (hne : M.Nonempty) (hfin : L.Finite) (hneq : M ≠ L) :
    ∃ M₁, M ⊆ M₁ ∧ M₁ ⊆ L ∧ IsStarClosed M₁ ∧ ¬ IsDecomposable M₁ ∧
      ∃ ℓ ∈ M₁, ℓ ∉ M ∧ M₁ = starClosure M₁ (M ∪ {ℓ}) := by
  have hchain := reflTransGen_isSimpleExtension hMs hLs hML hM hL hne hfin
  rcases hchain.cases_head with h | ⟨M₁, ⟨hsimple, hM₁⟩, hrest⟩
  · exact absurd h hneq
  obtain ⟨hMM₁, hne₁, -, hM₁s, ℓ, hℓ, hcl⟩ := hsimple
  refine ⟨M₁, hMM₁, subset_of_reflTransGen hrest, hM₁s, hM₁, ℓ, hℓ, fun hℓM => hne₁ ?_, ?_⟩
  · -- If `ℓ ∈ M`, the star-closure of `M` and `ℓ` in `M₁` is `M`.
    have : starClosure M₁ (insert ℓ M) ⊆ M :=
      starClosure_subset_of hMM₁ hMs (Set.insert_subset hℓM subset_rfl)
    exact le_antisymm hMM₁ (hcl ▸ this)
  · rw [Set.union_singleton]; exact hcl.symm

/-- A star-closed subsystem of an `m`-system containing a pair of order `m` is an `m`-system. -/
theorem IsKSystem.of_subset {m : ℕ} {L M : Set (Submodule ℂ V)} (hL : IsKSystem m L)
    (hML : M ⊆ L) (hMs : IsStarClosed M) {ℓ ℓ' : Submodule ℂ V} (hℓ : ℓ ∈ M) (hℓ' : ℓ' ∈ M)
    (hord : orderOf (lineReflection ℓ * lineReflection ℓ') = m) : IsKSystem m M :=
  ⟨fun ℓ h => hL.1 ℓ (hML h), hMs, fun ℓ h ℓ' h' => hL.2.2.1 ℓ (hML h) ℓ' (hML h'),
    ℓ, hℓ, ℓ', hℓ', hord⟩

/-- Every line of a line system is spanned by a vector of norm `√2`. -/
theorem exists_root_of_mem {L : Set (Submodule ℂ V)} (hL : IsLineSystem L) {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ L) : ∃ x : V, inner ℂ x x = (2 : ℂ) ∧ ℓ = ℂ ∙ x := by
  obtain ⟨e, he, rfl⟩ := exists_norm_eq_one_eq_span (hL ℓ hℓ)
  refine ⟨((√2 : ℝ) : ℂ) • e, ?_, ?_⟩
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he, Complex.conj_ofReal]
    have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
    norm_num; exact h2
  · exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simp)) e).symm

end Chains

section Indecomposable

omit [FiniteDimensional ℂ V] in
/-- A line system in which any two lines are joined by a line not orthogonal to either is
indecomposable. -/
theorem not_isDecomposable_of_connected {X : Set (Submodule ℂ V)}
    (h : ∀ ℓ ∈ X, ∀ ℓ' ∈ X, ∃ m ∈ X, ¬ ℓ ⟂ m ∧ ¬ m ⟂ ℓ') : ¬ IsDecomposable X := by
  rintro ⟨A, B, hAB, -, ⟨a, ha⟩, ⟨b, hb⟩, horth⟩
  have haX : a ∈ X := hAB ▸ Or.inl ha
  have hbX : b ∈ X := hAB ▸ Or.inr hb
  obtain ⟨m, hm, ham, hmb⟩ := h a haX b hbX
  rcases (hAB ▸ hm : m ∈ A ∪ B) with hmA | hmB
  · exact hmb (horth m hmA b hb)
  · exact ham (horth a ha m hmB)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

omit [FiniteDimensional ℂ V] [Fintype ι] in
theorem inner_sub_smul_sub_smul (hf : Orthonormal ℂ f) (a b c d : ι) (ζ η : ℂ) :
    inner ℂ (f a - ζ • f b) (f c - η • f d) = (if a = c then 1 else 0) - η * (if a = d then 1 else 0)
      - starRingEnd ℂ ζ * (if b = c then 1 else 0) +
        starRingEnd ℂ ζ * η * (if b = d then 1 else 0) := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee]
  ring

omit [FiniteDimensional ℂ V] [Fintype ι] in
theorem not_isOrtho_span {u v : V} (h : inner ℂ u v ≠ 0) : ¬ (ℂ ∙ u) ⟂ (ℂ ∙ v) := by
  rw [Submodule.isOrtho_span]
  intro h'; exact h (h' rfl rfl)

omit [FiniteDimensional ℂ V] in
/-- `D_n^{(k)}` is indecomposable for `n ≥ 3`. -/
theorem not_isDecomposable_dLines (hf : Orthonormal ℂ f) (h3 : 3 ≤ Fintype.card ι) {k : ℕ}
    (hk : 0 < k) : ¬ IsDecomposable (dLines f k) := by
  have hunit : ∀ {ζ : ℂ}, ζ ^ k = 1 → ζ ≠ 0 := fun hζ h => by
    rw [h, zero_pow hk.ne'] at hζ; exact zero_ne_one hζ
  -- A third index outside a given pair.
  have hthird : ∀ a b : ι, ∃ c, c ≠ a ∧ c ≠ b := by
    intro a b
    by_contra! h
    have : Finset.univ ⊆ ({a, b} : Finset ι) := fun c _ => by
      by_cases hca : c = a
      · simp [hca]
      · simp [h c hca]
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    have := this.trans (Finset.card_le_two (a := a) (b := b))
    omega
  apply not_isDecomposable_of_connected
  rintro _ ⟨a, b, hab, ζ, hζ, rfl⟩ _ ⟨a', b', hab', ζ', hζ', rfl⟩
  have hζ0 := hunit hζ
  have hζ'0 := hunit hζ'
  have hcζ : starRingEnd ℂ ζ ≠ 0 := by simpa using hζ0
  have I := inner_sub_smul_sub_smul hf
  by_cases hdis : a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b'
  · -- Disjoint index pairs: join through `f a - f a'`.
    obtain ⟨h1, h2, h3', h4⟩ := hdis
    refine ⟨_, ⟨a, a', h1, 1, one_pow k, rfl⟩, not_isOrtho_span ?_, not_isOrtho_span ?_⟩ <;>
      · rw [I]; split_ifs <;> simp_all
  by_cases hsame : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')
  · -- The same index pair: join through `f a - f c` with a third index `c`.
    obtain ⟨c, hca, hcb⟩ := hthird a b
    refine ⟨_, ⟨a, c, Ne.symm hca, 1, one_pow k, rfl⟩, not_isOrtho_span ?_,
      not_isOrtho_span ?_⟩
    · rw [I]; split_ifs <;> simp_all
    · rw [I]
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> simp_all
  · -- Exactly one common index: the two lines themselves are not orthogonal.
    refine ⟨_, ⟨a', b', hab', ζ', hζ', rfl⟩, not_isOrtho_span ?_, not_isOrtho_span ?_⟩
    · rw [I]
      push Not at hdis hsame
      split_ifs <;> simp_all
    · have hn1 : starRingEnd ℂ ζ' * ζ' = 1 := by
        rw [Complex.conj_mul', norm_eq_one_of_pow hk hζ']; simp
      rw [inner_self_sub_smul hf hab' hn1]; norm_num

end Indecomposable

section Tools

/-- In a `3`-system, two roots have inner product of squared absolute value `0`, `1` or `4`. -/
theorem norm_inner_sq_of_three {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) {u v : V}
    (hu : inner ℂ u u = (2 : ℂ)) (hv : inner ℂ v v = (2 : ℂ)) (huL : ℂ ∙ u ∈ L)
    (hvL : ℂ ∙ v ∈ L) : ‖inner ℂ u v‖ ^ 2 = 0 ∨ ‖inner ℂ u v‖ ^ 2 = 1 ∨
      ‖inner ℂ u v‖ ^ 2 = 4 := by
  by_cases hne : (ℂ ∙ u) = ℂ ∙ v
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hne ▸ Submodule.mem_span_singleton_self v)
    rw [inner_smul_left, inner_smul_right, hu] at hv
    rw [inner_smul_right, hu]
    right; right
    have ht : ‖t‖ ^ 2 = 1 := by
      have h1 : starRingEnd ℂ t * t = 1 := by
        linear_combination hv / 2
      have := congrArg norm h1
      rwa [norm_mul, Complex.norm_conj, norm_one, ← sq] at this
    rw [norm_mul, mul_pow, ht]; norm_num
  · rcases norm_inner_sq_of_isKSystem (by norm_num) hL hu hv huL hvL hne with h | ⟨h, -⟩ |
      ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals omega

omit [FiniteDimensional ℂ V] in
theorem inner_dOmegaCoset_dOmegaCoset' {ι : Type*} [Fintype ι] {f : ι → V} {w w' : V}
    (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0) (hfw' : ∀ i, inner ℂ (f i) w' = 0)
    (ζ ζ' : ι → ℂ) :
    inner ℂ (dOmegaCoset f w ζ) (dOmegaCoset f w' ζ') =
      (1 / 3 : ℂ) * ∑ i, starRingEnd ℂ (ζ i) * ζ' i + inner ℂ w w' := by
  rw [dOmegaCoset, dOmegaCoset]
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, hf.inner_sum, inner_sum, sum_inner]
  simp only [inner_smul_left, inner_smul_right, hfw', hwf, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, map_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show starRingEnd ℂ theta⁻¹ * starRingEnd ℂ (ζ i) * (theta⁻¹ * ζ' i) =
    (starRingEnd ℂ theta⁻¹ * theta⁻¹) * (starRingEnd ℂ (ζ i) * ζ' i) by ring,
    theta_inv_mul_conj]

/-- The star-closure in `L` of `S` is its own star-closure of `S`. -/
theorem starClosure_starClosure {L S : Set (Submodule ℂ V)} (hL : IsStarClosed L) (hSL : S ⊆ L) :
    starClosure L S = starClosure (starClosure L S) S := by
  have hNL : starClosure L S ⊆ L := starClosure_subset_of le_rfl hL hSL
  have hNN : starClosure (starClosure L S) S ⊆ starClosure L S :=
    starClosure_subset_of le_rfl isStarClosed_starClosure subset_starClosure
  exact le_antisymm (starClosure_subset_of (hNN.trans hNL) isStarClosed_starClosure
    subset_starClosure) hNN

end Tools

section Frames

variable {κ : Type*}

/-- If an orthonormal family `h` and a unit vector `u ⟂ h` have all lines `h a + ζ u` in a
star-closed `N`, then `D^{(3)}(h, -u) ⊆ N`. -/
theorem dLines_extendFamily_subset {h : κ → V} (hh : Orthonormal ℂ h) {u : V} (hu : ‖u‖ = 1)
    (hhu : ∀ a, inner ℂ (h a) u = 0) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hmem : ∀ a, ∀ ζ : ℂ, ζ ^ 3 = 1 → ℂ ∙ (h a + ζ • u) ∈ N) :
    dLines (extendFamily h (-u)) 3 ⊆ N := by
  have hζ0 : ∀ {ζ : ℂ}, ζ ^ 3 = 1 → ζ ≠ 0 := fun hζ h0 => by rw [h0] at hζ; norm_num at hζ
  have hinv : ∀ {ζ : ℂ}, ζ ^ 3 = 1 → ζ⁻¹ ^ 3 = 1 := fun hζ => by rw [inv_pow, hζ, inv_one]
  have huu : inner ℂ u u = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have huh : ∀ a, inner ℂ u (h a) = 0 := fun a => by rw [← inner_conj_symm, hhu, map_zero]
  rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
  rcases i with _ | a <;> rcases j with _ | b
  · exact absurd rfl hij
  · have := span_smul_mem (neg_ne_zero.mpr (hζ0 hζ)) (hmem b ζ⁻¹ (hinv hζ))
    have heq : (-ζ) • (h b + ζ⁻¹ • u) = extendFamily h (-u) none - ζ • extendFamily h (-u) (some b) := by
      simp only [extendFamily, Option.elim]
      rw [smul_add, smul_smul, neg_mul, mul_inv_cancel₀ (hζ0 hζ)]; module
    rwa [heq] at this
  · have heq : h a + ζ • u = extendFamily h (-u) (some a) - ζ • extendFamily h (-u) none := by
      simp [extendFamily]
    rw [← heq]; exact hmem a ζ hζ
  · have hab : a ≠ b := fun h' => hij (by rw [h'])
    have hy : inner ℂ (h a + (1 : ℂ) • u) (h a + (1 : ℂ) • u) = (2 : ℂ) := by
      rw [one_smul, inner_add_left, inner_add_right, inner_add_right, huu, hhu, huh,
        inner_self_eq_norm_sq_to_K, hh.1 a]
      norm_num
    have hx := span_smul_mem (hζ0 hζ) (hmem b ζ⁻¹ (hinv hζ))
    have := span_reflect_mem hN hy (hmem a 1 (one_pow 3)) hx
    have hin : inner ℂ (h a + (1 : ℂ) • u) (ζ • (h b + ζ⁻¹ • u)) = 1 := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ (hζ0 hζ), one_smul, inner_add_left,
        inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, huu, hhu, huh,
        hh.2 hab]
      ring
    rw [hin, one_smul] at this
    have := span_smul_mem (neg_ne_zero.mpr one_ne_zero) this
    have heq : (-1 : ℂ) • (ζ • (h b + ζ⁻¹ • u) - (h a + (1 : ℂ) • u)) =
        extendFamily h (-u) (some a) - ζ • extendFamily h (-u) (some b) := by
      simp only [extendFamily, Option.elim]
      rw [smul_add, smul_smul, mul_inv_cancel₀ (hζ0 hζ)]; module
    rwa [heq] at this

/-- `L` contains `D_m^{(k)}` for some orthonormal family indexed by `Fin m`. -/
def HasDLines (k : ℕ) (L : Set (Submodule ℂ V)) (m : ℕ) : Prop :=
  ∃ g : Fin m → V, Orthonormal ℂ g ∧ dLines g k ⊆ L

omit [FiniteDimensional ℂ V] in
theorem hasDLines_of [Fintype κ] {k : ℕ} {L : Set (Submodule ℂ V)} {g : κ → V}
    (hg : Orthonormal ℂ g) (hD : dLines g k ⊆ L) : HasDLines k L (Fintype.card κ) := by
  let e := Fintype.equivFin κ
  refine ⟨g ∘ e.symm, hg.comp _ e.symm.injective, ?_⟩
  rintro _ ⟨a, b, hab, ζ, hζ, rfl⟩
  exact hD ⟨e.symm a, e.symm b, e.symm.injective.ne hab, ζ, hζ, rfl⟩

theorem HasDLines.le_finrank {k : ℕ} {L : Set (Submodule ℂ V)} {m : ℕ} (h : HasDLines k L m) :
    m ≤ finrank ℂ V := by
  obtain ⟨g, hg, -⟩ := h
  simpa using hg.linearIndependent.fintype_card_le_finrank

end Frames

section Patterns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A pattern of cube roots of unity with product `1` and a prescribed entry. -/
theorem exists_pattern {a b : ι} (hab : a ≠ b) {s : ℂ} (hs : s ^ 3 = 1) :
    ∃ σ : ι → ℂ, (∀ i, σ i ^ 3 = 1) ∧ σ a = s ∧ ∏ i, σ i = 1 := by
  have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs; norm_num at hs
  refine ⟨Function.update (Function.update (fun _ => 1) a s) b s⁻¹, fun i => ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs
    · rw [inv_pow, hs, inv_one]
    · exact hs
    · exact one_pow 3
  · rw [Function.update_of_ne hab, Function.update_self]
  · rw [Finset.prod_update_of_mem (Finset.mem_univ b),
      Finset.prod_update_of_mem (by simp [hab] : a ∈ Finset.univ \ {b})]
    simp [hs0]

theorem prod_update_mul {σ : ι → ℂ} (a : ι) (z : ℂ) (hσ : ∏ i, σ i = 1) :
    ∏ i, Function.update σ a (z * σ a) i = z := by
  have hσa : σ a ≠ 0 := fun h0 => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), h0, zero_mul] at hσ
    exact zero_ne_one hσ
  rw [Finset.prod_update_of_mem (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase, mul_assoc,
    Finset.mul_prod_erase _ _ (Finset.mem_univ a), hσ, mul_one]

end Patterns

section SmallCases

theorem conj_omega_eq_sq : starRingEnd ℂ omega = omega ^ 2 := by
  rw [conj_omega, omega_sq]

/-- [LT, Theorem 7.31, case `n = 3`] The star-closure of `D_3^{(3)}` and `θ⁻¹ ∑ f i + w` with
`‖w‖ = 1` contains `D_4^{(3)}`. -/
theorem hasDLines_four_of_dOmega_three {f : Fin 3 → V} (hf : Orthonormal ℂ f) {w : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card (Fin 3) : ℝ) / 3 : ℝ)) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (hDN : dLines f 3 ⊆ N)
    (hhN : ℂ ∙ dOmegaCoset f w (fun _ => 1) ∈ N) : HasDLines 3 N 4 := by
  have hω3 := omega_cube
  have hω2 := omega_sq
  set χ : Fin 3 → Fin 3 → ℂ := fun a i => omega ^ (a.val * i.val) with hχ
  set h : Fin 3 → V := fun a => dOmegaCoset f 0 (χ a) with hh
  have hf0 : ∀ i, inner ℂ (f i) (0 : V) = 0 := fun i => inner_zero_right _
  have hho : Orthonormal ℂ h := by
    rw [orthonormal_iff_ite]
    intro a b
    simp only [hh, inner_dOmegaCoset_dOmegaCoset' hf hf0 hf0, inner_zero_right, add_zero,
      Fin.sum_univ_three, hχ, map_pow, conj_omega_eq_sq]
    have hp : ∀ n : ℕ, omega ^ n = omega ^ (n % 3) := fun n => pow_eq_pow_mod n hω3
    fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;>
      (try simp only [hp 3, hp 4, hp 5, hp 6, hp 8, hp 10, hp 12]) <;> norm_num <;>
      linear_combination hω2
  have hw1 : ‖w‖ = 1 := by
    have h2 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [show ((‖w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w w by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, hw]; norm_num
    have := Complex.ofReal_injective h2
    nlinarith [norm_nonneg w]
  have hhw : ∀ a, inner ℂ (h a) w = 0 := fun a => by
    simp [hh, dOmegaCoset, sum_inner, inner_smul_left, hfw]
  have hmem : ∀ a, ∀ ζ : ℂ, ζ ^ 3 = 1 → ℂ ∙ (h a + ζ • w) ∈ N := by
    intro a ζ hζ
    have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0] at hζ; norm_num at hζ
    have hσ : ∀ i, (ζ⁻¹ * χ a i) ^ 3 = 1 := fun i => by
      rw [mul_pow, inv_pow, hζ, inv_one, one_mul, hχ, ← pow_mul, mul_comm, pow_mul, hω3, one_pow]
    have hprod : ∏ i, ζ⁻¹ * χ a i = 1 := by
      rw [Fin.prod_univ_three]
      simp only [hχ, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one]
      rw [show ζ⁻¹ * (ζ⁻¹ * omega ^ (a.val)) * (ζ⁻¹ * omega ^ (a.val * 2)) =
        (ζ ^ 3)⁻¹ * (omega ^ 3) ^ a.val by ring, hζ, hω3]; simp
    have := span_smul_mem hζ0 (dOmegaCoset_mem hf hfw hN hDN hhN _ hσ hprod)
    convert this using 2
    simp only [hh, dOmegaCoset, add_zero, smul_add, Finset.smul_sum, smul_smul]
    refine congrArg (fun v => ({v} : Set V)) (congrArg (· + ζ • w)
      (Finset.sum_congr rfl fun i _ => ?_))
    congr 1; field_simp
  have hD := dLines_extendFamily_subset hho hw1 hhw hN hmem
  have hF := orthonormal_extendFamily hho (by rwa [norm_neg]) (fun a => by
    rw [inner_neg_right, hhw, neg_zero])
  simpa using hasDLines_of hF hD

/-- [LT, Theorem 7.31, case `n = 5`] The lines of `dOmegaLattice` for `n = 5` contain
`D_6^{(3)}`. -/
theorem hasDLines_six_of_dOmega_five {f : Fin 5 → V} (hf : Orthonormal ℂ f) {w : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card (Fin 5) : ℝ) / 3 : ℝ)) :
    HasDLines 3 (latticeLines (dOmegaLattice f w)) 6 := by
  have hω2 := omega_sq
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw hw
  have hw' : inner ℂ w w = (1 / 3 : ℂ) := by rw [hw]; norm_num
  set u : V := -(theta • w) with hu
  have hθθ : starRingEnd ℂ theta * theta = 3 := by
    rw [conj_theta, neg_mul, theta_mul_theta]; norm_num
  have huu : inner ℂ u u = (1 : ℂ) := by
    rw [hu, inner_neg_left, inner_neg_right, neg_neg, inner_smul_left, inner_smul_right, hw',
      ← mul_assoc, hθθ]; norm_num
  have hu1 : ‖u‖ = 1 := by
    have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [show ((‖u‖ ^ 2 : ℝ) : ℂ) = inner ℂ u u by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, huu]; norm_num
    have := Complex.ofReal_injective h2
    nlinarith [norm_nonneg u]
  have hfu : ∀ a, inner ℂ (f a) u = 0 := fun a => by
    rw [hu, inner_neg_right, inner_smul_right, hfw, mul_zero, neg_zero]
  have hmem : ∀ a, ∀ ζ : ℂ, ζ ^ 3 = 1 →
      ℂ ∙ (f a + ζ • u) ∈ latticeLines (dOmegaLattice f w) := by
    intro a ζ hζ
    have hζO : ζ ∈ eisenstein := by
      rcases cube_root_cases hζ with rfl | rfl | rfl
      · exact eisenstein.one_mem
      · exact omega_mem_eisenstein
      · rw [sq]; exact eisenstein.mul_mem omega_mem_eisenstein omega_mem_eisenstein
    have hζn : starRingEnd ℂ ζ * ζ = 1 := by
      rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hζ]; simp
    have hc : ∃ c ∈ eisenstein, 1 + 5 * ζ = theta * c := by
      rcases cube_root_cases hζ with rfl | rfl | rfl
      · exact ⟨-2 * theta, eisenstein.mul_mem (by simp) theta_mem_eisenstein,
          by linear_combination 2 * theta_mul_theta⟩
      · refine ⟨3 + omega, eisenstein.add_mem (by simp)
          omega_mem_eisenstein, ?_⟩
        simp only [theta]; linear_combination (-2) * hω2
      · refine ⟨-2 + omega, eisenstein.add_mem (by simp)
          omega_mem_eisenstein, ?_⟩
        simp only [theta]; linear_combination 3 * hω2
    obtain ⟨c, hcO, hcζ⟩ := hc
    refine ⟨f a + ζ • u, ⟨⟨∑ i, ((if i = a then (1 : ℂ) else 0) + ζ) • f i,
      ⟨fun i => (if i = a then (1 : ℂ) else 0) + ζ,
      fun i => ?_, ⟨c, hcO, ?_⟩, rfl⟩, -ζ * theta, ?_, ?_⟩, ?_⟩, rfl⟩
    · refine eisenstein.add_mem ?_ hζO
      split_ifs
      exacts [eisenstein.one_mem, eisenstein.zero_mem]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linear_combination hcζ
    · exact eisenstein.mul_mem (eisenstein.neg_mem hζO) theta_mem_eisenstein
    · simp only [dOmegaCoset, mul_one, hu, add_smul, Finset.sum_add_distrib, smul_add,
        Finset.smul_sum, smul_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_neg]
      rw [Finset.sum_congr rfl fun i _ => show (-ζ * theta * theta⁻¹) • f i = (-ζ) • f i by
        rw [mul_assoc, mul_inv_cancel₀ theta_ne_zero, mul_one]]
      simp only [neg_smul, Finset.sum_neg_distrib, neg_mul, mul_smul]
      abel
    · rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_left,
        inner_smul_left, inner_smul_right, hfu, ← inner_conj_symm u, hfu, huu,
        inner_self_eq_norm_sq_to_K, hf.1 a]
      simp only [map_zero, mul_zero, add_zero, zero_add, mul_one]
      rw [hζn]; norm_num
  have hD := dLines_extendFamily_subset hf hu1 hfu (isStarClosed_latticeLines hΛ) hmem
  have hF := orthonormal_extendFamily hf (by rwa [norm_neg]) (fun a => by
    rw [inner_neg_right, hfu, neg_zero])
  simpa using hasDLines_of hF hD

end SmallCases

section Comparison

omit [FiniteDimensional ℂ V] in
theorem inner_self_dOmegaCoset {ι : Type*} [Fintype ι] {f : ι → V} {w : V} (hf : Orthonormal ℂ f)
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hw : (Fintype.card ι : ℂ) / 3 + inner ℂ w w = 2)
    {σ : ι → ℂ} (hσ : ∀ i, σ i ^ 3 = 1) : inner ℂ (dOmegaCoset f w σ) (dOmegaCoset f w σ) = 2 := by
  have hn : ∀ i, starRingEnd ℂ (σ i) * σ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hσ i)]; simp
  rw [inner_dOmegaCoset_dOmegaCoset' hf hfw hfw]
  simp only [hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linear_combination hw

omit [FiniteDimensional ℂ V] in
theorem norm_sq_of_inner_self {v : V} {r : ℝ} (h : inner ℂ v v = (r : ℂ)) : ‖v‖ ^ 2 = r := by
  have : ((‖v‖ ^ 2 : ℝ) : ℂ) = (r : ℂ) := by
    rw [show ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, h]
  exact_mod_cast this

theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem theta_inv_eq : theta⁻¹ = -(1 + 2 * omega) / 3 := by
  have := theta_mul_theta
  rw [eq_div_iff (by norm_num : (3 : ℂ) ≠ 0), inv_mul_eq_iff_eq_mul₀ theta_ne_zero]
  simp only [theta] at this ⊢
  linear_combination this

/-- [LT, Theorem 7.31, case `n = 4`] Two copies of the roots `θ⁻¹ ∑ σ i f i + w` and
`θ⁻¹ ∑ σ i f i + w₂` in a `3`-system either coincide or produce a further vector `u` with all
lines `f a + ζ u` in the system. -/
theorem dOmega_four_compare {f : Fin 4 → V} (hf : Orthonormal ℂ f) {w w₂ : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hfw₂ : ∀ i, inner ℂ (f i) w₂ = 0)
    (hw : inner ℂ w w = (2 / 3 : ℂ)) (hw₂ : inner ℂ w₂ w₂ = (2 / 3 : ℂ))
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L)
    (h1 : ∀ σ : Fin 4 → ℂ, (∀ i, σ i ^ 3 = 1) → ∏ i, σ i = 1 → ℂ ∙ dOmegaCoset f w σ ∈ L)
    (h2 : ∀ σ : Fin 4 → ℂ, (∀ i, σ i ^ 3 = 1) → ∏ i, σ i = 1 → ℂ ∙ dOmegaCoset f w₂ σ ∈ L) :
    w₂ = w ∨ ∃ u : V, ‖u‖ = 1 ∧ (∀ a, inner ℂ (f a) u = 0) ∧
      ∀ a, ∀ ζ : ℂ, ζ ^ 3 = 1 → ℂ ∙ (f a + ζ • u) ∈ L := by
  have hω2 := omega_sq
  have hω3 := omega_cube
  have hn4 : ((Fintype.card (Fin 4) : ℕ) : ℂ) / 3 + inner ℂ w w = 2 := by
    rw [hw]; norm_num
  have hn4' : ((Fintype.card (Fin 4) : ℕ) : ℂ) / 3 + inner ℂ w₂ w₂ = 2 := by
    rw [hw₂]; norm_num
  set c := inner ℂ w w₂ with hc
  -- The two test patterns.
  set π₁ : Fin 4 → ℂ := ![1, 1, omega, omega ^ 2]
  set π₂ : Fin 4 → ℂ := ![omega, omega, omega ^ 2, omega ^ 2]
  have hω6 : (omega ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hω3, one_pow]
  have hπ₁ : ∀ i, π₁ i ^ 3 = 1 := fun i => by
    fin_cases i <;> simp [π₁, hω3, hω6]
  have hπ₂ : ∀ i, π₂ i ^ 3 = 1 := fun i => by
    fin_cases i <;> simp [π₂, hω3, hω6]
  have hp₁ : ∏ i, π₁ i = 1 := by
    simp [π₁, Fin.prod_univ_four]; linear_combination hω3
  have hp₂ : ∏ i, π₂ i = 1 := by
    simp [π₂, Fin.prod_univ_four]; linear_combination (omega ^ 3 + 1) * hω3
  have h1one : ∀ i : Fin 4, ((fun _ => (1 : ℂ)) i) ^ 3 = 1 := fun _ => one_pow 3
  have hr0 := h1 _ h1one (by simp)
  have hr1 := h2 _ hπ₁ hp₁
  have hr2 := h2 _ hπ₂ hp₂
  have hn0 := inner_self_dOmegaCoset hf hfw hn4 h1one
  have hn1 := inner_self_dOmegaCoset hf hfw₂ hn4' hπ₁
  have hn2 := inner_self_dOmegaCoset hf hfw₂ hn4' hπ₂
  have hi1 : inner ℂ (dOmegaCoset f w fun _ => 1) (dOmegaCoset f w₂ π₁) = 1 / 3 + c := by
    rw [inner_dOmegaCoset_dOmegaCoset' hf hfw hfw₂]
    simp [π₁, Fin.sum_univ_four]; linear_combination (1 / 3 : ℂ) * hω2
  have hi2 : inner ℂ (dOmegaCoset f w fun _ => 1) (dOmegaCoset f w₂ π₂) = -2 / 3 + c := by
    rw [inner_dOmegaCoset_dOmegaCoset' hf hfw hfw₂]
    simp [π₂, Fin.sum_univ_four]; linear_combination (2 / 3 : ℂ) * hω2
  have hA := norm_inner_sq_of_three hL hn0 hn1 hr0 hr1
  have hB := norm_inner_sq_of_three hL hn0 hn2 hr0 hr2
  rw [hi1, sq_norm_eq] at hA
  rw [hi2, sq_norm_eq] at hB
  -- Cauchy–Schwarz.
  have hC : c.re ^ 2 + c.im ^ 2 ≤ 4 / 9 := by
    rw [← sq_norm_eq]
    have h1' := norm_sq_of_inner_self (r := 2 / 3) (by rw [hw]; push_cast; ring)
    have h2' := norm_sq_of_inner_self (r := 2 / 3) (by rw [hw₂]; push_cast; ring)
    have := norm_inner_le_norm (𝕜 := ℂ) w w₂
    calc ‖c‖ ^ 2 ≤ (‖w‖ * ‖w₂‖) ^ 2 := by gcongr
      _ = 4 / 9 := by rw [mul_pow, h1', h2']; norm_num
  simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat] at hA hB
  have hcases : c = -1 / 3 ∨ c = 2 / 3 := by
    set p := c.re
    set q := c.im
    rcases hA with hA | hA | hA
    · left
      have hq : q = 0 := by nlinarith [sq_nonneg q, sq_nonneg (1 / 3 + p)]
      have hp : p = -1 / 3 := by nlinarith [sq_nonneg q, sq_nonneg (1 / 3 + p)]
      apply Complex.ext <;> simp [hp, hq, p, q]
    all_goals rcases hB with hB | hB | hB
    all_goals
      right
      have hq : q = 0 := by nlinarith [sq_nonneg q, sq_nonneg (-2 / 3 + p)]
      have hp : p = 2 / 3 := by nlinarith [sq_nonneg q, sq_nonneg (-2 / 3 + p)]
      apply Complex.ext <;> simp [hp, hq, p, q]
  rcases hcases with hc1 | hc2
  · right
    have hcw : inner ℂ w w₂ = -1 / 3 := hc.symm.trans hc1
    have hcw' : inner ℂ w₂ w = -1 / 3 := by
      rw [← inner_conj_symm, hcw]; simp only [map_div₀, map_neg, map_one, map_ofNat]
    have hp := fun n => pow_eq_pow_mod n hω3
    set u : V := omega ^ 2 • w - w₂ with hu
    have huu : inner ℂ u u = 1 := by
      rw [hu, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, hw, hw₂, hcw, hcw', map_pow, conj_omega_eq_sq]
      ring_nf
      simp only [hp 4, hp 6, Nat.reduceMod, pow_one, pow_zero]
      linear_combination (1 / 3 : ℂ) * hω2
    have hu1 : ‖u‖ = 1 := by
      have := norm_sq_of_inner_self (r := 1) (by rw [huu]; simp)
      nlinarith [norm_nonneg u]
    have hfu : ∀ a, inner ℂ (f a) u = 0 := fun a => by
      rw [hu, inner_sub_right, inner_smul_right, hfw, hfw₂]; ring
    refine ⟨u, hu1, hfu, fun a ζ hζ => ?_⟩
    obtain ⟨b, hab⟩ : ∃ b : Fin 4, a ≠ b := by
      by_cases h0 : a = 0
      · exact ⟨1, by rw [h0]; exact zero_ne_one⟩
      · exact ⟨0, h0⟩
    set s := omega ^ 2 * ζ ^ 2 with hs
    have hs3 : s ^ 3 = 1 := by
      rw [hs, mul_pow, ← pow_mul, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, pow_mul, hω3,
        hζ]; norm_num
    obtain ⟨σ, hσ, hσa, hσp⟩ := exists_pattern hab hs3
    set σ' := Function.update σ a (omega * σ a) with hσ'
    set π : Fin 4 → ℂ := fun i => omega ^ 2 * σ' i with hπ
    have hσ'3 : ∀ i, σ' i ^ 3 = 1 := fun i => by
      simp only [hσ', Function.update_apply]
      split_ifs
      · rw [mul_pow, hω3, hσ, one_mul]
      · exact hσ i
    have hπ3 : ∀ i, π i ^ 3 = 1 := fun i => by
      rw [hπ, mul_pow, hω6, hσ'3, one_mul]
    have hπp : ∏ i, π i = 1 := by
      rw [hπ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hσ', prod_update_mul a omega hσp, ← pow_mul, ← pow_succ, hp]
      norm_num
    have hhL := h1 σ hσ hσp
    have hhn := inner_self_dOmegaCoset hf hfw hn4 hσ
    have hω0 : omega ≠ 0 := fun h0 => by rw [h0] at hω3; norm_num at hω3
    have hh'L := span_smul_mem hω0 (h2 π hπ3 hπp)
    have hq := fun n => pow_eq_pow_mod n hζ
    set μ : ℂ := -omega ^ 2 * s with hμ
    have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs3; norm_num at hs3
    have hμ0 : μ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hω0)) hs0
    -- The vector identity `h' = h + μ (f a + ζ u)`.
    have hterm : ∀ i, (omega * (theta⁻¹ * π i)) • f i = (theta⁻¹ * σ i) • f i +
        (if i = a then theta⁻¹ * ((omega - 1) * s) else 0) • f i := by
      intro i
      rw [← add_smul]
      congr 1
      by_cases hi : i = a
      · subst hi
        simp only [hπ, hσ', Function.update_self, ite_true, hσa]
        ring_nf; simp only [hp 4, Nat.reduceMod, pow_one]
      · simp only [hπ, hσ', Function.update_of_ne hi, ite_false, hi, add_zero]
        ring_nf; simp only [hω3, one_mul]
    have e1 : omega • dOmegaCoset f w₂ π = ∑ i, (theta⁻¹ * σ i) • f i +
        (theta⁻¹ * ((omega - 1) * s)) • f a + omega • w₂ := by
      simp only [dOmegaCoset, smul_add, Finset.smul_sum, smul_smul]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
      simp [ite_smul, Finset.sum_ite_eq']
    have I1 : theta⁻¹ * ((omega - 1) * s) = μ := by
      rw [hμ, hs, theta_inv_eq]; linear_combination (ζ ^ 2 * omega ^ 2 / 3) * hω2
    have I2 : (1 : ℂ) + μ * ζ * omega ^ 2 = 0 := by
      rw [hμ, hs]; linear_combination (-omega ^ 6) * hζ + (-(omega ^ 3 + 1)) * hω3
    have I3 : omega = -(μ * ζ) := by
      rw [hμ, hs]; linear_combination (-omega) * hω3 + (-omega ^ 4) * hζ
    have key : omega • dOmegaCoset f w₂ π = dOmegaCoset f w σ + μ • (f a + ζ • u) := by
      rw [e1, dOmegaCoset, hu]
      linear_combination (norm := module) I1 • f a - I2 • w + I3 • w₂
    -- The inner product of the two roots is `1`.
    have hconjζ : starRingEnd ℂ ζ = ζ ^ 2 := by
      have h1' : starRingEnd ℂ ζ * ζ = 1 := by
        rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hζ]; simp
      linear_combination ζ ^ 2 * h1' - starRingEnd ℂ ζ * hζ
    have hhf : inner ℂ (dOmegaCoset f w σ) (f a) = starRingEnd ℂ (theta⁻¹ * s) := by
      simp only [dOmegaCoset, inner_add_left, sum_inner, inner_smul_left,
        orthonormal_iff_ite.mp hf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hσa]
      rw [← inner_conj_symm, hfw, map_zero, add_zero]
    have hhu : inner ℂ (dOmegaCoset f w σ) u = omega ^ 2 * (2 / 3) + 1 / 3 := by
      rw [dOmegaCoset, inner_add_left, sum_inner]
      simp only [inner_smul_left, hfu, mul_zero, Finset.sum_const_zero, zero_add]
      rw [hu, inner_sub_right, inner_smul_right, hw, hcw]
      ring
    have hin : inner ℂ (dOmegaCoset f w σ) (omega • dOmegaCoset f w₂ π) = 1 := by
      rw [key, inner_add_right, hhn, inner_smul_right, inner_add_right, inner_smul_right, hhf,
        hhu, map_mul, conj_theta_inv, hs, map_mul, map_pow, map_pow, conj_omega_eq_sq, hconjζ,
        hμ, hs, theta_inv_eq]
      ring_nf
      simp only [hp 4, hp 6, hp 8, hp 9, hq 3, hq 6, Nat.reduceMod, pow_zero, pow_one, mul_one,
        one_mul]
      ring_nf
      linear_combination (-1 / 3 : ℂ) * hω2
    have hrefl := span_reflect_mem hL.2.1 hhn hhL hh'L
    rw [hin, one_smul, key, add_sub_cancel_left] at hrefl
    have := span_smul_mem (inv_ne_zero hμ0) hrefl
    rwa [inv_smul_smul₀ hμ0] at this
  · left
    have h0 : inner ℂ (w₂ - w) (w₂ - w) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hw, hw₂, ← inner_conj_symm w₂ w,
        show inner ℂ w w₂ = 2 / 3 from hc.symm.trans hc2]
      simp only [map_div₀, map_ofNat]; norm_num
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- [LT, Theorem 7.31, case `n = 6`] If a `3`-system contains `θ⁻¹ ∑ f i` and all
`θ⁻¹ ∑ τ i f i` with `∏ τ i = λ`, then `λ = 1`. -/
theorem dOmega_six_compare {f : Fin 6 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 3 L) {l : ℂ} (hl : l ^ 3 = 1)
    (h1 : ℂ ∙ dOmegaCoset f 0 (fun _ => 1) ∈ L)
    (h2 : ∀ τ : Fin 6 → ℂ, (∀ i, τ i ^ 3 = 1) → ∏ i, τ i = l → ℂ ∙ dOmegaCoset f 0 τ ∈ L) :
    l = 1 := by
  have hf0 : ∀ i, inner ℂ (f i) (0 : V) = 0 := fun i => inner_zero_right _
  have hn6 : ((Fintype.card (Fin 6) : ℕ) : ℂ) / 3 + inner ℂ (0 : V) 0 = 2 := by
    rw [inner_zero_right]; norm_num
  set τ : Fin 6 → ℂ := fun i => if i = 0 then l else 1 with hτ
  have hτ3 : ∀ i, τ i ^ 3 = 1 := fun i => by
    simp only [hτ]; split_ifs
    · exact hl
    · exact one_pow 3
  have hτp : ∏ i, τ i = l := by simp [hτ]
  have hr := h2 τ hτ3 hτp
  have hn0 := inner_self_dOmegaCoset hf hf0 hn6 (fun _ => one_pow 3)
  have hnτ := inner_self_dOmegaCoset hf hf0 hn6 hτ3
  have hi : inner ℂ (dOmegaCoset f 0 fun _ => 1) (dOmegaCoset f 0 τ) = (l + 5) / 3 := by
    rw [inner_dOmegaCoset_dOmegaCoset' hf hf0 hf0, inner_zero_right]
    simp [hτ, Fin.sum_univ_succ]; ring
  have hA := norm_inner_sq_of_three hL hn0 hnτ h1 hr
  rw [hi, sq_norm_eq] at hA
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases cube_root_cases hl with rfl | rfl | rfl
  · rfl
  · exfalso
    have hre : ((omega + 5) / 3).re = 3 / 2 := by
      simp [omega, Complex.div_ofNat_re]; norm_num
    have him : ((omega + 5) / 3).im = √3 / 6 := by
      simp [omega, Complex.div_ofNat_im]; ring
    rw [hre, him] at hA
    rcases hA with hA | hA | hA <;> nlinarith
  · exfalso
    have hre : ((omega ^ 2 + 5) / 3).re = 3 / 2 := by
      rw [omega_sq]; simp [omega, Complex.div_ofNat_re]; norm_num
    have him : ((omega ^ 2 + 5) / 3).im = -(√3 / 6) := by
      rw [omega_sq]; simp [omega, Complex.div_ofNat_im]; ring
    rw [hre, him] at hA
    rcases hA with hA | hA | hA <;> nlinarith

end Comparison

section Assembly

omit [FiniteDimensional ℂ V] in
theorem dOmegaCoset_smul_family {ι : Type*} [Fintype ι] (f : ι → V) (w : V) (ρ σ : ι → ℂ) :
    dOmegaCoset (fun i => ρ i • f i) w σ = dOmegaCoset f w (fun i => σ i * ρ i) := by
  simp only [dOmegaCoset, smul_smul, mul_assoc]

omit [FiniteDimensional ℂ V] in
theorem dOmegaCoset_smul {ι : Type*} [Fintype ι] (f : ι → V) (w : V) (l : ℂ) (σ : ι → ℂ) :
    dOmegaCoset f (l • w) (fun i => l * σ i) = l • dOmegaCoset f w σ := by
  simp only [dOmegaCoset, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

/-- The roots `θ⁻¹ ∑ σ i f i + w` with `∏ σ i = 1` are lines of `dOmegaLattice`. -/
theorem dOmegaCoset_mem_latticeLines {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V} {w : V}
    (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ)) {σ : ι → ℂ} (hσ : ∀ i, σ i ^ 3 = 1)
    (hprod : ∏ i, σ i = 1) : ℂ ∙ dOmegaCoset f w σ ∈ latticeLines (dOmegaLattice f w) := by
  have hs := seeds_subset_latticeLines_dOmegaLattice hf hfw hw
  exact dOmegaCoset_mem hf hfw (isStarClosed_latticeLines (isIntegralLattice_dOmegaLattice hf hfw hw))
    (fun ℓ h => hs (Or.inl h)) (hs (Or.inr rfl)) σ hσ hprod

/-- A star-closed subsystem of a `3`-system containing `D_m^{(3)}`, `m ≥ 3`, is a `3`-system. -/
theorem isKSystem_three_of_dLines_subset {m : ℕ} (hm : 3 ≤ m) {g : Fin m → V}
    (hg : Orthonormal ℂ g) {L N : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) (hNL : N ⊆ L)
    (hNs : IsStarClosed N) (hDN : dLines g 3 ⊆ N) : IsKSystem 3 N := by
  have i0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have i1 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have i2 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h1n : starRingEnd ℂ (1 : ℂ) * 1 = 1 := by simp
  refine IsKSystem.of_subset hL hNL hNs (hDN ⟨_, _, i0, 1, one_pow 3, rfl⟩)
    (hDN ⟨_, _, i1, 1, one_pow 3, rfl⟩) ?_
  refine (orderOf_lineReflection_mul_of_inner_self_eq_two (inner_self_sub_smul hg i0 h1n)
    (inner_self_sub_smul hg i1 h1n)).1 ?_
  rw [inner_sub_smul_sub_smul hg]
  simp [i0, i1, i2]

omit [FiniteDimensional ℂ V] in
/-- A line `⟨x⟩` with `(f i, x) ≠ 0` for some `i` is not orthogonal to all of `D_m^{(3)}`. -/
theorem exists_dLines_not_isOrtho {m : ℕ} (hm : 2 ≤ m) {g : Fin m → V} {x : V} {i : Fin m} (hi : inner ℂ (g i) x ≠ 0) :
    ∃ a ∈ dLines g 3, ¬ a ⟂ ℂ ∙ x := by
  obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  by_contra! h
  have h1 := h _ ⟨i, j, hij, 1, one_pow 3, rfl⟩
  have h2 := h _ ⟨i, j, hij, omega, omega_cube, rfl⟩
  rw [Submodule.isOrtho_span] at h1 h2
  have e1 := h1 rfl rfl
  have e2 := h2 rfl rfl
  rw [inner_sub_left, inner_smul_left] at e1 e2
  simp only [map_one, one_mul] at e1
  have hj : inner ℂ (g j) x = 0 := by
    have : (1 - starRingEnd ℂ omega) * inner ℂ (g j) x = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.mp this with h' | h'
    · exfalso
      rw [conj_omega] at h'
      have := congrArg Complex.re h'
      simp [omega] at this; norm_num at this
    · exact h'
  exact hi (by linear_combination e1 + hj)

/-- [LT, proof of Theorem 7.31] If the lines of `dOmegaLattice` (`n = 4, 6`) form a proper
subsystem of an indecomposable `3`-system `L`, then `L` has a further line `⟨x⟩` with
`(f i, x) ≠ 0` for some `i`. -/
theorem exists_root_not_isOrtho {n : ℕ} (hn : n = 4 ∨ n = 6) {f : Fin n → V}
    (hf : Orthonormal ℂ f) {w : V} (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card (Fin n) : ℝ) / 3 : ℝ)) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 3 L) (hind : ¬ IsDecomposable L)
    (hML : latticeLines (dOmegaLattice f w) ⊆ L) (hne : latticeLines (dOmegaLattice f w) ≠ L) :
    ∃ x : V, inner ℂ x x = (2 : ℂ) ∧ ℂ ∙ x ∈ L ∧ ℂ ∙ x ∉ latticeLines (dOmegaLattice f w) ∧
      ∃ i, inner ℂ (f i) x ≠ 0 := by
  set M := latticeLines (dOmegaLattice f w) with hM
  have hMs : IsStarClosed M := isStarClosed_latticeLines (isIntegralLattice_dOmegaLattice hf hfw hw)
  have hr₀M := seeds_subset_latticeLines_dOmegaLattice hf hfw hw (Or.inr rfl)
  have hn' : ((Fintype.card (Fin n) : ℕ) : ℂ) / 3 + inner ℂ w w = 2 := by
    rw [hw]; push_cast; ring
  have hr₀ := inner_self_dOmegaCoset hf hfw hn' (σ := fun _ => 1) (fun _ => one_pow 3)
  -- A line outside `M` not orthogonal to `M`.
  obtain ⟨ℓ, hℓL, hℓM, a, haM, haℓ⟩ : ∃ ℓ ∈ L, ℓ ∉ M ∧ ∃ a ∈ M, ¬ a ⟂ ℓ := by
    by_contra! h
    obtain ⟨ℓ, hℓL, hℓM⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hML hne)
    exact hind ⟨M, L \ M, Set.union_sdiff_cancel hML, Set.disjoint_sdiff_right, ⟨_, hr₀M⟩,
      ⟨ℓ, hℓL, hℓM⟩, fun a ha b hb => h b hb.1 hb.2 a ha⟩
  obtain ⟨x, hx2, rfl⟩ := exists_root_of_mem hL.1 hℓL
  by_cases hx : ∃ i, inner ℂ (f i) x ≠ 0
  · exact ⟨x, hx2, hℓL, hℓM, hx⟩
  push Not at hx
  obtain ⟨r, ⟨hrΛ, hr2⟩, rfl⟩ := haM
  have hrx : inner ℂ r x ≠ 0 := fun h => haℓ (Submodule.isOrtho_span.mpr fun u hu v hv => by
    rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]; exact h)
  set c := inner ℂ r x with hc
  have hxr : inner ℂ x r = starRingEnd ℂ c := by rw [hc, inner_conj_symm]
  refine ⟨x - c • r, ?_, span_reflect_mem hL.2.1 hr2 (hML ⟨r, ⟨hrΛ, hr2⟩, rfl⟩) hℓL, ?_, ?_⟩
  · rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hx2, hr2, hxr, ← hc]
    ring
  · intro h
    have := span_reflect_mem hMs hr2 ⟨r, ⟨hrΛ, hr2⟩, rfl⟩ h
    rw [inner_sub_right, inner_smul_right, hr2, ← hc,
      show x - c • r - (c - c * 2) • r = x by module] at this
    exact hℓM this
  · -- Some coordinate of `r` in the `f i` is nonzero.
    by_contra! hall
    obtain ⟨y, c', hc', -, -, -, hry⟩ := dOmega_coords hrΛ
    have hfr : ∀ i, inner ℂ (f i) r = theta⁻¹ * y i := fun i => by
      rw [hry, inner_add_right, inner_sum, inner_smul_right, hfw, mul_zero, add_zero]
      simp only [inner_smul_right, orthonormal_iff_ite.mp hf, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hy : ∀ i, theta⁻¹ * y i = 0 := fun i => by
      have := hall i
      rw [inner_sub_right, inner_smul_right, hx i, hfr i, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hrx
    have hrw : r = c' • w := by rw [hry]; simp [hy]
    have hA := norm_inner_sq_of_three hL hr₀ hr2 (hML hr₀M) (hML ⟨r, ⟨hrΛ, hr2⟩, rfl⟩)
    have hr₀r : inner ℂ (dOmegaCoset f w fun _ => 1) r = c' * inner ℂ w w := by
      rw [hrw, inner_smul_right, dOmegaCoset, inner_add_left, sum_inner]
      simp [inner_smul_left, hfw]
    rw [hrw, inner_smul_left, inner_smul_right, hw] at hr2
    rw [hr₀r, hw] at hA
    have hcc : ‖c'‖ ^ 2 * ((6 - n : ℝ) / 3) = 2 := by
      have := congrArg Complex.re hr2
      rw [← mul_assoc, Complex.conj_mul'] at this
      simpa [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re] using this
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hA
    simp only [Fintype.card_fin] at hA
    rcases hn with rfl | rfl
    · norm_num at hcc hA
      rcases hA with hA | hA | hA
      · rw [hA, norm_zero] at hcc; norm_num at hcc
      all_goals nlinarith
    · norm_num at hcc

/-- [LT, proof of Theorem 7.31] If `m = 4` or `m = 6` is maximal with `D_m^{(3)} ⊆ L` and the
lines of `dOmegaLattice` lie in `L`, then `L` is this line system. -/
theorem eq_latticeLines_dOmegaLattice_of_max {n : ℕ} (hn : n = 4 ∨ n = 6) {f : Fin n → V}
    (hf : Orthonormal ℂ f) {w : V} (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card (Fin n) : ℝ) / 3 : ℝ)) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 3 L) (hind : ¬ IsDecomposable L)
    (hML : latticeLines (dOmegaLattice f w) ⊆ L) (hmax : ∀ k, n < k → ¬ HasDLines 3 L k) :
    L = latticeLines (dOmegaLattice f w) := by
  have hn3 : 3 ≤ n := by omega
  have hcard : 3 ≤ Fintype.card (Fin n) := by simpa using hn3
  by_contra hne
  set M := latticeLines (dOmegaLattice f w) with hM
  have hMs : IsStarClosed M := isStarClosed_latticeLines (isIntegralLattice_dOmegaLattice hf hfw hw)
  obtain ⟨x, hx2, hxL, hxM, i, hi⟩ := exists_root_not_isOrtho hn hf hfw hw hL hind hML (Ne.symm hne)
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf hfw hw
  have hDM : dLines f 3 ⊆ M := fun ℓ h => hseeds (Or.inl h)
  have hxD : ℂ ∙ x ∉ dLines f 3 := fun h => hxM (hDM h)
  have hSL : dLines f 3 ∪ {ℂ ∙ x} ⊆ L :=
    Set.union_subset (hDM.trans hML) (Set.singleton_subset_iff.mpr hxL)
  set N := starClosure L (dLines f 3 ∪ {ℂ ∙ x}) with hN
  have hNL : N ⊆ L := starClosure_subset_of le_rfl hL.2.1 hSL
  have hNs : IsStarClosed N := isStarClosed_starClosure
  have hDN : dLines f 3 ⊆ N := fun ℓ h => subset_starClosure (Or.inl h)
  have hxN : ℂ ∙ x ∈ N := subset_starClosure (Or.inr rfl)
  have hXind : ¬ IsDecomposable (dLines f 3 ∪ {ℂ ∙ x}) := by
    rw [Set.union_singleton]
    obtain ⟨a, ha, hax⟩ := exists_dLines_not_isOrtho (by omega) hi
    exact not_isDecomposable_insert (not_isDecomposable_dLines hf hcard (by norm_num)) hxD ha hax
  have hNind := not_isDecomposable_starClosure hL.2.1 hSL hXind
  have hN3 := isKSystem_three_of_dLines_subset hn3 hf hL hNL hNs hDN
  have hNeq := starClosure_starClosure hL.2.1 hSL
  have hn2 : ∃ h j : Fin n, h ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  rcases dThree_extension hf hn2 hN3 hNind hDN hx2 hxN hxD hNeq with
    ⟨g', hg'1, hfg', hNeq'⟩ | ⟨-, ρ, hρ, w'', hw''f, hw''w, hNlat⟩
  · refine hmax (n + 1) (by omega) ?_
    simpa using hasDLines_of (orthonormal_extendFamily hf hg'1 hfg') (hNeq' ▸ hNL)
  -- `N` is a second copy of the lattice; we show `N ⊆ M`, contradicting `⟨x⟩ ∉ M`.
  apply hxM
  have hρ0 : ∀ i, ρ i ≠ 0 := fun i h0 => by have := hρ i; rw [h0] at this; norm_num at this
  have hρn : ∀ i, starRingEnd ℂ (ρ i) * ρ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hρ i)]; simp
  set l := ∏ i, ρ i with hl
  have hl3 : l ^ 3 = 1 := by rw [hl, ← Finset.prod_pow]; simp [hρ]
  have hl0 : l ≠ 0 := fun h0 => by rw [h0] at hl3; norm_num at hl3
  have hln : starRingEnd ℂ l * l = 1 := by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hl3]; simp
  have hf'' : Orthonormal ℂ fun i => ρ i • f i := orthonormal_smul_family hf hρn
  have hfw'' : ∀ i, inner ℂ (f i) w'' = 0 := fun i => by
    have := hw''f i
    rw [inner_smul_left] at this
    exact (mul_eq_zero.mp this).resolve_left (by simpa using hρ0 i)
  have hw''card : inner ℂ w'' w'' = ((6 - Fintype.card (Fin n) : ℝ) / 3 : ℝ) := hw''w
  have h1 : ∀ σ : Fin n → ℂ, (∀ i, σ i ^ 3 = 1) → ∏ i, σ i = 1 →
      ℂ ∙ dOmegaCoset f w σ ∈ L := fun σ hσ hp =>
    hML (dOmegaCoset_mem_latticeLines hf hfw hw hσ hp)
  have h2 : ∀ τ : Fin n → ℂ, (∀ i, τ i ^ 3 = 1) → ∏ i, τ i = l →
      ℂ ∙ dOmegaCoset f w'' τ ∈ L := by
    intro τ hτ hτp
    have hσ : ∀ i, (τ i * starRingEnd ℂ (ρ i)) ^ 3 = 1 := fun i => by
      rw [mul_pow, ← map_pow, hρ, hτ, map_one, one_mul]
    have hσp : ∏ i, τ i * starRingEnd ℂ (ρ i) = 1 := by
      rw [Finset.prod_mul_distrib, ← map_prod, hτp, ← hl, mul_comm, hln]
    have := dOmegaCoset_mem_latticeLines hf'' hw''f hw''w hσ hσp
    rw [← hNlat, dOmegaCoset_smul_family] at this
    have heq : (fun i => τ i * starRingEnd ℂ (ρ i) * ρ i) = τ :=
      funext fun i => by rw [mul_assoc, hρn, mul_one]
    rw [heq] at this
    exact hNL this
  have hcos : ∀ i, (1 : ℂ) * ρ i = ρ i := fun i => one_mul _
  rw [hNlat] at hxN
  suffices hcoset : ℂ ∙ dOmegaCoset f w'' ρ ∈ M by
    refine latticeLines_dOmegaLattice_subset hf'' hw''f hw''w (by rcases hn with rfl | rfl <;> simp)
      (by simp; omega) hMs (by rw [dLines_smul_eq (by norm_num) hρ]; exact hDM) ?_ hxN
    rw [dOmegaCoset_smul_family]; simpa using hcoset
  rcases hn with rfl | rfl
  · -- `n = 4`.
    set w₂ := starRingEnd ℂ l • w'' with hw₂
    have hfw₂ : ∀ i, inner ℂ (f i) w₂ = 0 := fun i => by
      rw [hw₂, inner_smul_right, hfw'', mul_zero]
    have hw' : inner ℂ w w = (2 / 3 : ℂ) := by rw [hw]; norm_num
    have hw₂' : inner ℂ w₂ w₂ = (2 / 3 : ℂ) := by
      rw [hw₂, inner_smul_left, inner_smul_right, hw''w, Complex.conj_conj, ← mul_assoc,
        mul_comm l, hln]; norm_num
    have h2' : ∀ π : Fin 4 → ℂ, (∀ i, π i ^ 3 = 1) → ∏ i, π i = 1 →
        ℂ ∙ dOmegaCoset f w₂ π ∈ L := by
      intro π hπ hπp
      have hlπ : ∀ i, (l * π i) ^ 3 = 1 := fun i => by rw [mul_pow, hl3, hπ, one_mul]
      have hlπp : ∏ i, l * π i = l := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hπp,
          mul_one, show l ^ 4 = l ^ 3 * l by ring, hl3, one_mul]
      have := span_smul_mem (by simpa using hl0 : starRingEnd ℂ l ≠ 0) (h2 _ hlπ hlπp)
      rw [← dOmegaCoset_smul] at this
      have heq : (fun i => starRingEnd ℂ l * (l * π i)) = π :=
        funext fun i => by rw [← mul_assoc, hln, one_mul]
      rwa [heq] at this
    rcases dOmega_four_compare hf hfw hfw₂ hw' hw₂' hL h1 h2' with hww | ⟨u, hu1, hfu, hmem⟩
    · have hw'' : w'' = l • w := by
        rw [← hww, hw₂, smul_smul, mul_comm, hln, one_smul]
      have hσ : ∀ i, (starRingEnd ℂ l * ρ i) ^ 3 = 1 := fun i => by
        rw [mul_pow, ← map_pow, hl3, map_one, hρ, one_mul]
      have hσp : ∏ i, starRingEnd ℂ l * ρ i = 1 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hl,
          show starRingEnd ℂ l ^ 4 * l = starRingEnd ℂ l ^ 3 * (starRingEnd ℂ l * l) by ring,
          ← map_pow, hl3, map_one, hln, one_mul]
      have := span_smul_mem hl0 (dOmegaCoset_mem_latticeLines hf hfw hw hσ hσp)
      rw [← dOmegaCoset_smul, ← hw''] at this
      have heq : (fun i => l * (starRingEnd ℂ l * ρ i)) = ρ :=
        funext fun i => by rw [← mul_assoc, mul_comm l, hln, one_mul]
      rwa [heq] at this
    · exfalso
      refine hmax 5 (by norm_num) ?_
      have hF := orthonormal_extendFamily hf (by rwa [norm_neg]) (fun a => by
        rw [inner_neg_right, hfu, neg_zero])
      simpa using hasDLines_of hF (dLines_extendFamily_subset hf hu1 hfu hL.2.1 hmem)
  · -- `n = 6`: here `w = w'' = 0`.
    have hw0 : w = 0 := inner_self_eq_zero.mp (by rw [hw]; norm_num)
    have hw''0 : w'' = 0 := inner_self_eq_zero.mp (by rw [hw''w]; norm_num)
    subst hw0 hw''0
    have := dOmega_six_compare hf hL hl3 (h1 _ (fun _ => one_pow 3) (by simp)) h2
    exact dOmegaCoset_mem_latticeLines hf hfw hw hρ (hl ▸ this)

omit [FiniteDimensional ℂ V] in
theorem HasDLines.mono {k : ℕ} {L L' : Set (Submodule ℂ V)} {m : ℕ} (h : HasDLines k L m)
    (hLL' : L ⊆ L') : HasDLines k L' m := by
  obtain ⟨g, hg, hD⟩ := h
  exact ⟨g, hg, hD.trans hLL'⟩

/-- [LT, Theorem 7.31] The classification of the indecomposable `3`-systems containing
`D_3^{(3)}`, for a maximal `D_m^{(3)}` in `L`. -/
theorem threeSystem_complex_of_max {m : ℕ} (hm3 : 3 ≤ m) {g : Fin m → V} (hg : Orthonormal ℂ g)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) (hind : ¬ IsDecomposable L) (hfin : L.Finite)
    (hDL : dLines g 3 ⊆ L) (hmax : ∀ k, m < k → ¬ HasDLines 3 L k) :
    (∃ m, 3 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 3) ∨
    (∃ f : Fin 4 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (2 / 3 : ℂ) ∧ L = latticeLines (dOmegaLattice f w)) ∨
    (∃ f : Fin 6 → V, Orthonormal ℂ f ∧ L = latticeLines (dOmegaLattice f 0)) := by
  have hcard : 3 ≤ Fintype.card (Fin m) := by simpa using hm3
  have hDs := isStarClosed_dLines hg (by norm_num : 0 < 3)
  have hDind := not_isDecomposable_dLines hg hcard (by norm_num : 0 < 3)
  have hi01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hDne : (dLines g 3).Nonempty := ⟨_, ⟨_, _, hi01, 1, one_pow 3, rfl⟩⟩
  by_cases hLD : dLines g 3 = L
  · exact Or.inl ⟨m, hm3, g, hg, hLD.symm⟩
  obtain ⟨M₁, hDM, hM₁L, hM₁s, hM₁ind, ℓ, hℓM, hℓD, hM₁eq⟩ :=
    exists_simpleExtension hDs hL.2.1 hDL hDind hind hDne hfin hLD
  have hM₁3 := isKSystem_three_of_dLines_subset hm3 hg hL hM₁L hM₁s hDM
  obtain ⟨x, hx2, rfl⟩ := exists_root_of_mem hL.1 (hM₁L hℓM)
  rcases dThree_extension hg ⟨_, _, hi01⟩ hM₁3 hM₁ind hDM hx2 hℓM hℓD hM₁eq with
    ⟨g', hg'1, hgg', hM₁eq'⟩ | ⟨hc6, ζ, hζ, w, hw, hww, hM₁lat⟩
  · exfalso
    refine hmax (m + 1) (by omega) ?_
    simpa using hasDLines_of (orthonormal_extendFamily hg hg'1 hgg') (hM₁eq' ▸ hM₁L)
  have hζn : ∀ i, starRingEnd ℂ (ζ i) * ζ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hζ i)]; simp
  have hf' : Orthonormal ℂ fun i => ζ i • g i := orthonormal_smul_family hg hζn
  have hDL' : dLines (fun i => ζ i • g i) 3 ⊆ L := by
    rw [dLines_smul_eq (by norm_num) hζ]; exact hDL
  have hM₁L' := hM₁lat ▸ hM₁L
  simp only [Fintype.card_fin] at hc6
  obtain rfl | rfl | rfl | rfl : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  · exfalso
    exact hmax 4 (by norm_num) (hasDLines_four_of_dOmega_three hf' hw hww hL.2.1 hDL'
      (hM₁L' (seeds_subset_latticeLines_dOmegaLattice hf' hw hww (Or.inr rfl))))
  · exact Or.inr (Or.inl ⟨_, hf', w, hw, by rw [hww]; norm_num,
      eq_latticeLines_dOmegaLattice_of_max (Or.inl rfl) hf' hw hww hL hind hM₁L' hmax⟩)
  · exfalso
    exact hmax 6 (by norm_num) ((hasDLines_six_of_dOmega_five hf' hw hww).mono hM₁L')
  · have hw0 : w = 0 := inner_self_eq_zero.mp (by rw [hww]; norm_num)
    subst hw0
    exact Or.inr (Or.inr ⟨_, hf',
      eq_latticeLines_dOmegaLattice_of_max (Or.inr rfl) hf' hw hww hL hind hM₁L' hmax⟩)

/-- [LT, Theorem 7.31] An indecomposable finite `3`-system containing `D_3^{(3)}` is
`D_m^{(3)}` for some `m ≥ 3`, or the line system of one of the lattices `K_5` (`n = 4`) and `K_6`
(`n = 6`) of `dOmegaLattice`. -/
theorem threeSystem_complex {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L)
    (hind : ¬ IsDecomposable L) (hfin : L.Finite) (h3 : HasDLines 3 L 3) :
    (∃ m, 3 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 3) ∨
    (∃ f : Fin 4 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (2 / 3 : ℂ) ∧ L = latticeLines (dOmegaLattice f w)) ∨
    (∃ f : Fin 6 → V, Orthonormal ℂ f ∧ L = latticeLines (dOmegaLattice f 0)) := by
  classical
  have hm : HasDLines 3 L (Nat.findGreatest (HasDLines 3 L) (finrank ℂ V)) :=
    Nat.findGreatest_spec h3.le_finrank h3
  have hm3 : 3 ≤ Nat.findGreatest (HasDLines 3 L) (finrank ℂ V) :=
    Nat.le_findGreatest h3.le_finrank h3
  have hmax : ∀ k, Nat.findGreatest (HasDLines 3 L) (finrank ℂ V) < k → ¬ HasDLines 3 L k :=
    fun k hk hD => Nat.findGreatest_is_greatest hk hD.le_finrank hD
  obtain ⟨g, hg, hDL⟩ := hm
  exact threeSystem_complex_of_max hm3 hg hL hind hfin hDL hmax

end Assembly


end ComplexReflectionGroup
