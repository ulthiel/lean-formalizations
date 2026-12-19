/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.Basic
public import Ulthiel.LinearAlgebra.Primitive
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Primitive groups of unitary transformations

Let `G` be a group of unitary transformations of a finite-dimensional complex inner product space
`V`. We prove two consequences of primitivity.

* If `G` acts primitively, then an element commuting with `G` acts as a scalar
  (`UnitaryGroup.apply_eq_smul_of_commute`). The reason is that `G` permutes the eigenspaces
  of such an element, and a nontrivial proper invariant subspace `E` gives the system of
  imprimitivity `{E, Eᗮ}`.
* Let `U` be a subspace such that the orthogonal projection onto `U` commutes with the orthogonal
  projections onto all `gU`, `g ∈ G`. If `G` acts primitively, then `U = 0` or `U = V`
  (`UnitaryGroup.eq_bot_or_eq_top_of_commute`). Indeed, the projections onto the `gU` then
  commute pairwise, `V` is the orthogonal direct sum of their joint eigenspaces, and `G` permutes
  the nonzero joint eigenspaces. If `U ≠ 0, V` there are at least two of them.

The second statement is used in the proof of Blichfeldt's theorem
(`UnitaryGroup.blichfeldt`). Finally, if `G` acts primitively and `dim V ≥ 2`, then
for every unit vector `v` there is `g ∈ G` with `0 < |(v, gv)| < 1`
(`UnitaryGroup.exists_inner_ne_zero_norm_lt_one`).

The first statement is standard. The second is our own; it fills a gap in the proof of
[LT, Theorem 8.1] (see `UnitaryGroup.blichfeldt`). The last is a step in the proof of
[LT, Theorem 8.4] and is used for that theorem
(`ComplexReflectionGroup.orderOf_isReflection_le_three`).

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule
open scoped Function

namespace UnitaryGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The orthogonal projection onto `gU` is `g P_U g⁻¹`. -/
theorem starProjection_map_linMap (U : Submodule ℂ V) (g : V ≃ₗᵢ[ℂ] V) (x : V) :
    (U.map (linMap g)).starProjection x = g (U.starProjection (g⁻¹ x)) :=
  starProjection_map_apply g U x

/-- A linear map preserving `K` and `Kᗮ` commutes with the orthogonal projection onto `K`. -/
theorem commute_starProjection {A : End ℂ V} {K : Submodule ℂ V} (h₁ : ∀ x ∈ K, A x ∈ K)
    (h₂ : ∀ x ∈ Kᗮ, A x ∈ Kᗮ) : Commute A (K.starProjection : End ℂ V) := by
  ext x
  change A (K.starProjection x) = K.starProjection (A x)
  have hx := sub_starProjection_mem_orthogonal (K := K) x
  have e : A x = A (K.starProjection x) + A (x - K.starProjection x) := by
    rw [← map_add, add_sub_cancel]
  rw [e, map_add, starProjection_eq_self_iff.mpr (h₁ _ (starProjection_apply_mem K x)),
    (starProjection_apply_eq_zero_iff K).mpr (h₂ _ hx), add_zero]

omit [FiniteDimensional ℂ V] in
/-- A symmetric map preserving `K` preserves `Kᗮ`. -/
theorem mapsTo_orthogonal_of_isSymmetric {A : End ℂ V} (hA : A.IsSymmetric) {K : Submodule ℂ V}
    (h : ∀ x ∈ K, A x ∈ K) : ∀ x ∈ Kᗮ, A x ∈ Kᗮ := by
  intro x hx y hy
  rw [← hA, hx _ (h y hy)]

omit [FiniteDimensional ℂ V] in
/-- An isometry mapping `K` onto `K` preserves `Kᗮ`. -/
theorem mapsTo_orthogonal_of_map_eq (g : V ≃ₗᵢ[ℂ] V) {K : Submodule ℂ V}
    (h : K.map (linMap g) = K) : ∀ x ∈ Kᗮ, g x ∈ Kᗮ := by
  intro x hx y hy
  rw [← h] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  simpa using hx z hz

/-- A group of unitary transformations with a nontrivial proper invariant subspace is
imprimitive. -/
theorem isImprimitive_of_map_eq {G : Set (V ≃ₗᵢ[ℂ] V)} (E : Submodule ℂ V) (hbot : E ≠ ⊥)
    (htop : E ≠ ⊤) (hE : ∀ g ∈ G, E.map (linMap g) = E) : IsImprimitive (linMaps G) := by
  have hbot' : Eᗮ ≠ ⊥ := fun h => htop (orthogonal_eq_bot_iff.mp h)
  have hne : E ≠ Eᗮ := by
    intro h
    apply hbot
    have := E.inf_orthogonal_eq_bot
    rwa [← h, inf_idem] at this
  refine ⟨{E, Eᗮ}, ⟨E, by simp, Eᗮ, by simp, hne⟩, ?_, (sSupIndep_pair hne).mpr
    E.orthogonal_disjoint, by rw [sSup_pair, sup_orthogonal_of_hasOrthogonalProjection], ?_⟩
  · rintro (h | h)
    · exact hbot h.symm
    · exact hbot' h.symm
  · rintro _ ⟨g, hg, rfl⟩ W (rfl | rfl)
    · simp [hE g hg]
    · right
      refine Submodule.eq_of_le_of_finrank_eq ?_
        (LinearEquiv.finrank_map_eq g.toLinearEquiv Eᗮ)
      rintro _ ⟨v, hv, rfl⟩
      exact mapsTo_orthogonal_of_map_eq g (hE g hg) v hv

/-- An element commuting with a primitive group of unitary transformations acts as a scalar. -/
theorem apply_eq_smul_of_commute {G : Set (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimitive (linMaps G))
    {s : V ≃ₗᵢ[ℂ] V} (hs : ∀ g ∈ G, Commute g s) {c : ℂ} (hc : (linMap s).HasEigenvalue c)
    (v : V) : s v = c • v := by
  set E := (linMap s).eigenspace c
  suffices hE : E = ⊤ from mem_eigenspace_iff.mp (hE ▸ mem_top : v ∈ E)
  by_contra htop
  refine hG (isImprimitive_of_map_eq E (hasEigenvalue_iff.mp hc) htop fun g hg => ?_)
  refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g.toLinearEquiv E)
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, mem_eigenspace_iff] at hw
  rw [mem_eigenspace_iff]
  have := congrArg (fun f : V ≃ₗᵢ[ℂ] V => f w) (hs g hg).eq
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at this
  simp only [linMap_apply] at hw ⊢
  rw [← this, hw, map_smul]

/-- Let `G` be a primitive group of unitary transformations and let `U` be a subspace whose
orthogonal projection commutes with the orthogonal projections onto all `gU`, `g ∈ G`. Then `U`
is `0` or `V`. -/
theorem eq_bot_or_eq_top_of_commute {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (U : Submodule ℂ V)
    (hU : ∀ g ∈ G, Commute (U.starProjection : End ℂ V)
      ((U.map (linMap g)).starProjection : End ℂ V)) :
    U = ⊥ ∨ U = ⊤ := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨hbot, htop⟩ := hne
  apply hG
  let T : G → End ℂ V := fun g => ((U.map (linMap (g : V ≃ₗᵢ[ℂ] V))).starProjection : End ℂ V)
  have hTapp : ∀ (g : G) (x : V), T g x = (g : V ≃ₗᵢ[ℂ] V) (U.starProjection
      ((g : V ≃ₗᵢ[ℂ] V)⁻¹ x)) := fun g x => starProjection_map_linMap U g x
  have hT : ∀ (k g : G) (x : V),
      T g ((k : V ≃ₗᵢ[ℂ] V) x) = (k : V ≃ₗᵢ[ℂ] V) (T (k⁻¹ * g) x) := by
    intro k g x
    simp [hTapp, LinearIsometryEquiv.coe_inv, mul_inv_rev]
  have hT1 : ∀ x, T 1 x = U.starProjection x := by simp [hTapp]
  have hTsymm : ∀ g, (T g).IsSymmetric := fun g => starProjection_isSymmetric _
  have hTcomm : Pairwise (Commute on T) := by
    intro g h _
    ext x
    change T g (T h x) = T h (T g x)
    have hc : U.starProjection (T (g⁻¹ * h) ((g : V ≃ₗᵢ[ℂ] V)⁻¹ x)) =
        T (g⁻¹ * h) (U.starProjection ((g : V ≃ₗᵢ[ℂ] V)⁻¹ x)) :=
      congrArg (fun f : End ℂ V => f ((g : V ≃ₗᵢ[ℂ] V)⁻¹ x)) (hU _ (g⁻¹ * h).2).eq
    rw [hTapp, hTapp] at hc
    rw [hTapp g, hTapp h, hTapp g, hTapp h]
    have := congrArg (g : V ≃ₗᵢ[ℂ] V) hc
    simpa [LinearIsometryEquiv.coe_inv] using this
  let E : (G → ℂ) → Submodule ℂ V := fun χ => ⨅ g, eigenspace (T g) (χ g)
  have hint : DirectSum.IsInternal E :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hTsymm hTcomm
  have hmemE : ∀ χ v, v ∈ E χ ↔ ∀ g, T g v = χ g • v := by
    intro χ v
    simp [E, Submodule.mem_iInf]
  -- Eigenvalues of the projection `T 1` on nonzero joint eigenspaces are `0` or `1`.
  have h01 : ∀ χ, E χ ≠ ⊥ → χ 1 = 0 ∨ χ 1 = 1 := by
    intro χ hχ
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
    have h1 := (hmemE χ v).mp hv 1
    have h2 : T 1 (T 1 v) = T 1 v := by
      rw [hT1, hT1, starProjection_eq_self_iff.mpr (starProjection_apply_mem U v)]
    rw [h1, map_smul, h1, smul_smul] at h2
    have : χ 1 * χ 1 = χ 1 := smul_left_injective ℂ hv0 h2
    have : χ 1 * (χ 1 - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  -- A joint eigenspace on which `T 1` is not `0`, and one on which it is not `1`.
  have hsup : ⨆ χ, E χ = ⊤ := hint.submodule_iSup_eq_top
  obtain ⟨χ₁, hχ₁, hχ₁1⟩ : ∃ χ, E χ ≠ ⊥ ∧ χ 1 = 1 := by
    by_contra! H
    apply hbot
    rw [← orthogonal_eq_top_iff, eq_top_iff, ← hsup]
    refine iSup_le fun χ v hv => ?_
    by_cases hχ : E χ = ⊥
    · rw [hχ, mem_bot] at hv
      simp [hv]
    have h0 : χ 1 = 0 := (h01 χ hχ).resolve_right (H χ hχ)
    have hPv : U.starProjection v = 0 := by rw [← hT1, (hmemE χ v).mp hv 1, h0, zero_smul]
    simpa [hPv] using sub_starProjection_mem_orthogonal (K := U) v
  obtain ⟨χ₀, hχ₀, hχ₀0⟩ : ∃ χ, E χ ≠ ⊥ ∧ χ 1 = 0 := by
    by_contra! H
    apply htop
    rw [eq_top_iff, ← hsup]
    refine iSup_le fun χ v hv => ?_
    by_cases hχ : E χ = ⊥
    · rw [hχ, mem_bot] at hv
      simp [hv]
    have h1 : χ 1 = 1 := (h01 χ hχ).resolve_left (H χ hχ)
    have hPv : U.starProjection v = v := by rw [← hT1, (hmemE χ v).mp hv 1, h1, one_smul]
    exact starProjection_eq_self_iff.mp hPv
  refine ⟨Set.range E \ {⊥}, ⟨E χ₁, ⟨⟨χ₁, rfl⟩, hχ₁⟩, E χ₀, ⟨⟨χ₀, rfl⟩, hχ₀⟩, ?_⟩,
    by simp, hint.submodule_iSupIndep.sSupIndep_range.mono Set.sdiff_subset, ?_, ?_⟩
  · intro heq
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ₁
    have e₁ := (hmemE χ₁ v).mp hv 1
    have e₀ := (hmemE χ₀ v).mp (heq ▸ hv) 1
    rw [e₁, hχ₁1, hχ₀0, one_smul, zero_smul] at e₀
    exact hv0 e₀
  · rw [sSup_sdiff_singleton_bot, sSup_range, hsup]
  · rintro _ ⟨k, hk, rfl⟩ W ⟨⟨χ, rfl⟩, hW⟩
    let k' : G := ⟨k, hk⟩
    let χ' : G → ℂ := fun g => χ (k'⁻¹ * g)
    have heq : (E χ).map (linMap k) = E χ' := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, hmemE] at hv
        rw [hmemE]
        intro g
        have := hT k' g v
        simp only [linMap_apply] at this ⊢
        rw [this, hv, map_smul]
      · intro hw
        rw [hmemE] at hw
        refine ⟨k.symm w, ?_, by simp⟩
        rw [SetLike.mem_coe, hmemE]
        intro g
        have := hT k'⁻¹ g w
        rw [inv_inv, hw, map_smul] at this
        simp only [χ', inv_mul_cancel_left] at this
        simpa [k', LinearIsometryEquiv.coe_inv] using this
    refine ⟨⟨χ', heq.symm⟩, ?_⟩
    rw [Set.mem_singleton_iff]
    intro h0
    apply hW
    rw [Set.mem_singleton_iff]
    refine Submodule.map_injective_of_injective (f := linMap k) k.injective ?_
    rw [h0, Submodule.map_bot]

/-- If `G` is primitive and `dim V ≥ 2`, then for every unit vector `v` there is `g ∈ G` with
`0 < |(v, gv)| < 1`: otherwise the lines `ℂ gv` would be equal or orthogonal, and the
orthogonal projections onto them would commute. -/
theorem exists_inner_ne_zero_norm_lt_one {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 ≤ finrank ℂ V) {v : V}
    (hv : ‖v‖ = 1) : ∃ g ∈ G, inner ℂ v (g v) ≠ 0 ∧ ‖inner ℂ v (g v)‖ < 1 := by
  by_contra! hcon
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  set U := ℂ ∙ v
  suffices hU : ∀ g ∈ G, Commute (U.starProjection : End ℂ V)
      ((U.map (linMap g)).starProjection : End ℂ V) by
    rcases eq_bot_or_eq_top_of_commute hG U hU with h | h
    · exact hv0 ((Submodule.span_singleton_eq_bot).mp h)
    · have := finrank_span_singleton (K := ℂ) hv0
      rw [show span ℂ {v} = U from rfl, h, finrank_top] at this
      omega
  intro g hg
  have hmap : U.map (linMap g) = ℂ ∙ g v := by
    rw [Submodule.map_span, Set.image_singleton, linMap_apply]
  suffices ∀ U' : Submodule ℂ V, U' = ℂ ∙ g v →
      Commute (U.starProjection : End ℂ V) (U'.starProjection : End ℂ V) from this _ hmap
  rintro _ rfl
  have hgv0 : g v ≠ 0 := by simpa using hv0
  by_cases h0 : inner ℂ v (g v) = 0
  · -- The lines `ℂ v` and `ℂ gv` are orthogonal.
    refine commute_starProjection (fun x hx => ?_) (fun x hx => ?_)
    · change U.starProjection x ∈ ℂ ∙ g v
      rw [(starProjection_apply_eq_zero_iff U).mpr]
      · exact zero_mem _
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, h0, mul_zero]
    · refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
      change inner ℂ (g v) (U.starProjection x) = 0
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (U.starProjection_apply_mem x)
      rw [← hc, inner_smul_right, ← inner_conj_symm, h0, map_zero, mul_zero]
  · -- The lines `ℂ v` and `ℂ gv` are equal.
    have hle := norm_inner_le_norm (𝕜 := ℂ) v (g v)
    rw [hv, LinearIsometryEquiv.norm_map, hv, mul_one] at hle
    have heq : ‖inner ℂ v (g v)‖ = ‖v‖ * ‖g v‖ := by
      rw [hv, LinearIsometryEquiv.norm_map, hv, mul_one]
      exact le_antisymm hle (hcon g hg h0)
    obtain ⟨r, hr, hr'⟩ := (norm_inner_eq_norm_iff hv0 hgv0).mp heq
    rw [hr', Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr)]

end UnitaryGroup
