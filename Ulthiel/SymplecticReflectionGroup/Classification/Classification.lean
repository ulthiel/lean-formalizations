/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.RankOne
public import Ulthiel.SymplecticReflectionGroup.Classification.RankTwoTheorem
public import Ulthiel.SymplecticReflectionGroup.Classification.ComplexImprimitiveGroups

/-!
# The classification of the symplectically irreducible groups up to the primitive case

This file assembles the steps of Cohen's classification of the finite quaternionic reflection
groups [Coh80] which are formalized: a symplectically irreducible symplectic reflection group is
complex, of rank one, imprimitive (monomial of rank at least three, or of rank two), a group
`E(H)`, or primitive as a complex group. The last case, [Coh80, §4], is not treated here.

The list here is Cohen's with the corrections found by Yamagishi [Yam18], Waldron
[Wal25, Wal26b], Taylor [Tay26] and in this formalization.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Yam18] R. Yamagishi, *On smoothness of minimal models of quotient singularities by finite
  subgroups of SL_n(C)*, Glasgow Math. J. 60 (2018), 603–634.
* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
* [Tay26] D. E. Taylor, *Systems of imprimitivity for rank two quaternionic reflection groups*,
  J. London Math. Soc. 114 (2026), e70751; arXiv:2510.22134.
* [Wal26b] S. Waldron, *The quaternionic reflection groups with imprimitive complexifications
  and the finite subgroups of GL(C²)*, arXiv:2611.08691.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace Quaternion

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [Nontrivial V] {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- **Classification up to the primitive case** ([Coh80, Example 1.1, Theorems 2.6, 2.9 and 3.6,
Lemma 3.3], corrected). A symplectically irreducible symplectic reflection group `G` is one of the
following:
1. complex (it comes from an irreducible unitary reflection group, `extendGroup_restrictGroup`);
2. of rank one, `dim_ℂ V = 2`, and then cyclic, dicyclic, tetrahedral, octahedral or icosahedral
   (`rankOne_classification`);
3. imprimitive with a system of at least three `J`-stable members, and then a monomial group
   `G_n(K, H)`;
4. imprimitive of rank two, and then conjugate to a group `G(K, H, α)` of the corrected list;
5. primitive over the quaternions, imprimitive over `ℂ`, and then `E(H)` for one of the groups
   `H` of Cohen's list other than the three excluded ones;
6. primitive over `ℂ`. -/
theorem classification (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) ∨
    finrank ℂ V = 2 ∨
    (∃ 𝒲 : Set (Submodule ℂ V), ∃ _ : Fintype 𝒲,
      IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲 ∧ (∀ U ∈ 𝒲, J.IsStable U) ∧
      3 ≤ Fintype.card 𝒲 ∧ ∃ (e : 𝒲 → V) (K H : Subgroup ℍˣ), J.IsFrame e ∧
        (∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)}) ∧
        Finite K ∧ H ≤ K ∧ ⁅K, K⁆ ≤ H ∧ G = monomialGroup J e K H) ∨
    (∃ e₁ e₂ : V, J.IsFrame ![e₁, e₂] ∧ ∃ (B : Subgroup (ℍˣ × ℍˣ)) (hB : ∀ p ∈ B, p.swap ∈ B),
      IsCohenRankTwo B ∧ ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧
        ∀ g, w * g * w⁻¹ ∈ pairGroup J e₁ e₂ B hB ↔ g ∈ G) ∨
    (finrank ℂ V = 4 ∧ ∃ W : Submodule ℂ V, ∃ hW : IsLagrangian J W,
      ∃ f₁ f₂ : W, ‖f₁‖ = 1 ∧ ‖f₂‖ = 1 ∧ ⟪f₁, f₂⟫_ℂ = 0 ∧
      ∃ u₁ u₂ : V, u₁ ∈ W ∧ u₂ ∈ W ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫_ℂ = 0 ∧
      ∃ s, IsCohenSwap J s u₁ u₂ ∧ ∃ t n : ℕ, ∃ tw : Bool,
        IsCohenParam t n tw ∧ ¬ IsCohenExcluded n tw ∧
        G = cohenE hW (cohenH f₁ f₂ t n tw) s) ∨
    IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  classical
  by_cases hc : IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))
  · exact Or.inl hc
  right
  by_cases h2 : finrank ℂ V = 2
  · exact Or.inl h2
  right
  by_cases hJ : ∃ 𝒲, IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲 ∧
      ∀ U ∈ 𝒲, J.IsStable U
  · obtain ⟨𝒲, h𝒲, h𝒲J⟩ := hJ
    have : Finite 𝒲 := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
    have := Fintype.ofFinite 𝒲
    have h1 : 2 ≤ Fintype.card 𝒲 := by
      obtain ⟨A, hA, B, hB, hAB⟩ := h𝒲.nontrivial
      exact Fintype.one_lt_card_iff.mpr ⟨⟨A, hA⟩, ⟨B, hB⟩, fun h => hAB (congrArg Subtype.val h)⟩
    rcases Nat.lt_or_ge 2 (Fintype.card 𝒲) with h3 | h3
    · exact Or.inl ⟨𝒲, inferInstance, h𝒲, h𝒲J, h3, eq_monomialGroup hG hirr h𝒲 h𝒲J h3⟩
    · rcases cohen_rankTwo hG hirr h𝒲 h𝒲J (by omega) with hc' | h
      · exact absurd hc' hc
      · exact Or.inr (Or.inl h)
  push Not at hJ
  have hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ U ∈ 𝒲', J.IsStable U := fun 𝒲' h𝒲' h => by
    obtain ⟨U, hU, hUJ⟩ := hJ 𝒲' h𝒲'
    exact hUJ (h U hU)
  right; right
  by_cases himp : IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))
  · left
    have hirr' := (isIrreducible_iff ?_ hirr).mpr hc
    · have hV : 2 < finrank ℂ V := by
        have h0 : finrank ℂ V ≠ 0 := Module.finrank_pos.ne'
        obtain ⟨k, hk⟩ := even_finrank_of_isStable (J := J) (U := ⊤) fun x _ => mem_top
        rw [finrank_top] at hk
        omega
      exact (classification_complexImprimitive hG hirr' himp hV).mp hprim
    · rintro _ ⟨g, hg, rfl⟩ x
      exact hG.2.1 g hg x
  · exact Or.inr himp

end SymplecticReflectionGroup
