/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyFinal

/-!
# The groups of Cohen's list are irreducible symplectic reflection groups

Every group of one of the types of `CohenType` is a symplectically irreducible symplectic
reflection group. The facts are proved in the files of the single families; this file collects
them. It gives part 1 of the classification (`SymplecticReflectionGroup.cohen_compact`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem isSymplecticallyIrreducible_of_isIrreducible {S : Set (End ℂ V)}
    (h : IsIrreducible S) : IsSymplecticallyIrreducible J S :=
  fun E _ hE => h E hE

/-- A primitive group of unitary transformations acts irreducibly. -/
theorem isIrreducible_of_isPrimitive' [FiniteDimensional ℂ V] {G : Set (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps G)) : IsIrreducible (linMaps G) := by
  intro E hE
  by_contra hne
  push Not at hne
  refine hG (isImprimitive_of_pair E hne.1 hne.2 fun g hg => Or.inl ?_)
  exact Submodule.eq_of_le_of_finrank_eq (hE _ ⟨g, hg, rfl⟩)
    (LinearEquiv.finrank_map_eq g.toLinearEquiv E)

variable [FiniteDimensional ℂ V]

/-- **Soundness of Cohen's list.** A group of a type of the list is a symplectically irreducible
symplectic reflection group. -/
theorem IsCohenOf.sound {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {τ : CohenType} (hτ : τ.Valid)
    (h : IsCohenOf J G τ) :
    IsSymplecticReflectionGroup J G ∧
      IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  cases τ with
  | complex c => exact ⟨h.1, h.2.1⟩
  | rankOne K =>
    obtain ⟨hV, u, hu, rfl⟩ := h
    have := hτ.1
    have := finite_quatGroup (J := J) (u := u) hV hu K
    exact isSymplecticReflectionGroup_of_finrank_eq_two hV fun g hg => hg.1
  | monomial n K H =>
    obtain ⟨hn, hK, hHK, hKH, hnc⟩ := hτ
    obtain ⟨e, he, rfl⟩ := h
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨x, hx⟩ : ∃ x : K, x ≠ 1 := by
      by_contra hc
      push Not at hc
      refine hnc fun a ha b hb => ?_
      have h1 := congrArg Subtype.val (hc ⟨a, ha⟩)
      have h2 := congrArg Subtype.val (hc ⟨b, hb⟩)
      simp only [OneMemClass.coe_one] at h1 h2
      rw [h1, h2]
    exact ⟨isSymplecticReflectionGroup_monomialGroup he hHK hKH,
      isSymplecticallyIrreducible_monomialGroup he (by simp; omega) hx⟩
  | pairs B =>
    obtain ⟨e₁, e₂, hfr, hB, rfl⟩ := h
    obtain ⟨h1, h2, -⟩ := isCohenRankTwo_proper hfr hτ.isCohenRankTwo hB
    exact ⟨h1, h2⟩
  | groupE t n tw =>
    obtain ⟨W, hW, hdim, f₁, f₂, hf₁, hf₂, hf₁₂, u₁, u₂, hu₁, hu₂, hn₁, hn₂, h₁₂, s, hs, hpar,
      hex, rfl⟩ := h
    obtain ⟨h1, h2, -⟩ := hs.cohenE_cohenH hW hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hf₁ hf₂ hf₁₂ hpar hex
    exact ⟨h1, isSymplecticallyIrreducible_of_isIrreducible h2⟩
  | primitive t =>
    have key : ∀ {G : Subgroup (V ≃ₗᵢ[ℂ] V)}, IsSymplecticReflectionGroup J G ∧
        IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) →
        IsSymplecticReflectionGroup J G ∧
          IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := fun h =>
      ⟨h.1, isSymplecticallyIrreducible_of_isIrreducible (isIrreducible_of_isPrimitive' h.2)⟩
    cases t with
    | four i =>
      obtain ⟨hV, a, f, hq, rfl⟩ := h
      refine key (OrderThree.models_four hq hV ?_)
      fin_cases i <;> simp [OrderThree.cohenFour]
    | six i =>
      obtain ⟨f, hf, rfl⟩ := h
      refine key (models_high.1 f hf _ ?_)
      fin_cases i <;> simp [sixSets]
    | eight i =>
      obtain ⟨f, hf, rfl⟩ := h
      refine key (models_high.2.1 f hf _ ?_)
      fin_cases i <;> simp [eightSets]
    | ten =>
      obtain ⟨f, hf, rfl⟩ := h
      exact key (models_high.2.2 f hf)

end SymplecticReflectionGroup
