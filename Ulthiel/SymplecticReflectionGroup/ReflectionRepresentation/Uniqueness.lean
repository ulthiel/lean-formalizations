/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.ExceptionalIsomorphisms

/-!
# Uniqueness of symplectic reflection representations

Two symplectically irreducible symplectic reflection representations of a finite group `G` of the
same dimension differ by an isomorphism of the symplectic spaces and an automorphism of `G`
(`SymplecticReflectionGroup.exists_linearEquiv_mulEquiv_of_isSymplecticReflectionRepresentation`).
For irreducible complex reflection representations this is [Thi23, Corollary 2.56], where the
dimensions always agree. Here they agree unless `G` is the binary tetrahedral or the binary
icosahedral group, which have such representations of dimension two and four
(`SymplecticReflectionGroup.finrank_eq_or_of_isSymplecticReflectionRepresentation`).

The results and their proofs are our own.

## References

* [Thi23] U. Thiel, *Complex and symplectic reflection groups*, lecture notes, Spring School
  "Real, Complex, and Symplectic Reflection Groups", Ruhr-Universität Bochum, March 2023.
-/

@[expose] public section

open Module End ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂] [Finite G] [Finite G₁] [Finite G₂]
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  {ω₁ : LinearMap.BilinForm ℂ V₁} {ω₂ : LinearMap.BilinForm ℂ V₂}

/-- Two representations on symplectic spaces are *symplectically equivalent* if a linear
isomorphism which respects the symplectic forms conjugates the image of the first onto the image of
the second. This is [Thi23, Definition 2.34] for symplectic spaces. -/
def AreSymplecticallyEquivalent (ω₁ : LinearMap.BilinForm ℂ V₁) (ω₂ : LinearMap.BilinForm ℂ V₂)
    (ρ₁ : Representation ℂ G₁ V₁) (ρ₂ : Representation ℂ G₂ V₂) : Prop :=
  ∃ f : V₁ ≃ₗ[ℂ] V₂, (∀ x y, ω₂ (f x) (f y) = ω₁ x y) ∧
    Set.range (fun g => (f : V₁ →ₗ[ℂ] V₂) ∘ₗ ρ₁ g ∘ₗ (f.symm : V₂ →ₗ[ℂ] V₁)) = Set.range ρ₂

/-- **Uniqueness of symplectic reflection representations.** Let `ρ₁`, `ρ₂` be symplectically
irreducible symplectic reflection representations of isomorphic finite groups `G₁`, `G₂`, of the
same dimension. Then there are a linear isomorphism `f` which respects the symplectic forms and a
group isomorphism `φ : G₁ ≃* G₂` with `f (ρ₁ g x) = ρ₂ (φ g) (f x)`. -/
theorem exists_linearEquiv_mulEquiv_of_isSymplecticReflectionRepresentation
    {ρ₁ : Representation ℂ G₁ V₁} {ρ₂ : Representation ℂ G₂ V₂}
    (h₁ : IsSymplecticReflectionRepresentation ω₁ ρ₁)
    (h₂ : IsSymplecticReflectionRepresentation ω₂ ρ₂)
    (hirr₁ : IsSymplecticallyIrreducibleRepresentation ω₁ ρ₁)
    (hirr₂ : IsSymplecticallyIrreducibleRepresentation ω₂ ρ₂) [Nontrivial V₁]
    (hd : finrank ℂ V₁ = finrank ℂ V₂) (ψ : G₁ ≃* G₂) :
    ∃ f : V₁ ≃ₗ[ℂ] V₂, ∃ φ : G₁ ≃* G₂, (∀ x y, ω₂ (f x) (f y) = ω₁ x y) ∧
      ∀ g x, f (ρ₁ g x) = ρ₂ (φ g) (f x) := by
  obtain ⟨e₁, he₁, J₁, hJ₁, hR₁⟩ := h₁.exists_unitaryRep rfl
  obtain ⟨e₂, he₂, J₂, hJ₂, hR₂⟩ := h₂.exists_unitaryRep hd.symm
  have : Nontrivial (EuclideanSpace ℂ (Fin (finrank ℂ V₁))) := e₁.symm.toEquiv.nontrivial
  obtain ⟨τ₁, ⟨hτ₁, ht₁⟩, -⟩ := cohen_compact.2.1 _ hR₁
    (isSymplecticallyIrreducible_unitaryRep he₁ hJ₁ hirr₁)
  obtain ⟨τ₂, ⟨hτ₂, ht₂⟩, -⟩ := cohen_compact.2.1 _ hR₂
    (isSymplecticallyIrreducible_unitaryRep he₂ hJ₂ hirr₂)
  set i₁ := MonoidHom.ofInjective (injective_unitaryRep he₁ h₁.injective)
  set i₂ := MonoidHom.ofInjective (injective_unitaryRep he₂ h₂.injective)
  obtain rfl := (ht₁.nonempty_mulEquiv_iff_eq hτ₁ hτ₂ ht₂ rfl).mp
    ⟨(i₁.symm.trans ψ).trans i₂⟩
  obtain ⟨w, hw, hwR⟩ := ht₁.exists_transport_eq hτ₁ ht₂
  set φ := ((i₁.trans (transportEquiv w _)).trans (MulEquiv.subgroupCongr hwR)).trans i₂.symm
  have hφ : ∀ g, unitaryRep ρ₂ e₂ he₂ (φ g) = conjIso w (unitaryRep ρ₁ e₁ he₁ g) := fun g => by
    have h1 : i₂ (φ g) = MulEquiv.subgroupCongr hwR (transportEquiv w _ (i₁ g)) :=
      i₂.apply_symm_apply _
    exact congrArg Subtype.val h1
  refine ⟨(e₁ ≪≫ₗ w.toLinearEquiv) ≪≫ₗ e₂.symm, φ, fun x y => ?_, fun g x => ?_⟩
  · simp only [LinearEquiv.trans_apply]
    rw [← hJ₂, e₂.apply_symm_apply, e₂.apply_symm_apply, ← hJ₁,
      QuaternionicStructure.symplecticForm_apply, QuaternionicStructure.symplecticForm_apply]
    change inner ℂ (J₂ (w _)) (w _) = _
    rw [hw, w.inner_map_map]
  · refine e₂.injective ?_
    have h1 := congrArg (fun u => u (w (e₁ x))) (hφ g)
    simp only [unitaryRep_apply, conjIso_apply, w.symm_apply_apply, e₁.symm_apply_apply] at h1
    simp only [LinearEquiv.trans_apply]
    rw [e₂.apply_symm_apply]
    exact h1.symm

/-- Symplectically irreducible symplectic reflection representations of isomorphic finite groups
are symplectically equivalent if they have the same dimension. -/
theorem areSymplecticallyEquivalent_of_isSymplecticReflectionRepresentation
    {ρ₁ : Representation ℂ G₁ V₁} {ρ₂ : Representation ℂ G₂ V₂}
    (h₁ : IsSymplecticReflectionRepresentation ω₁ ρ₁)
    (h₂ : IsSymplecticReflectionRepresentation ω₂ ρ₂)
    (hirr₁ : IsSymplecticallyIrreducibleRepresentation ω₁ ρ₁)
    (hirr₂ : IsSymplecticallyIrreducibleRepresentation ω₂ ρ₂) [Nontrivial V₁]
    (hd : finrank ℂ V₁ = finrank ℂ V₂) (ψ : G₁ ≃* G₂) :
    AreSymplecticallyEquivalent ω₁ ω₂ ρ₁ ρ₂ := by
  obtain ⟨f, φ, hf, hφ⟩ := exists_linearEquiv_mulEquiv_of_isSymplecticReflectionRepresentation
    h₁ h₂ hirr₁ hirr₂ hd ψ
  have h3 : ∀ g, (f : V₁ →ₗ[ℂ] V₂) ∘ₗ ρ₁ g ∘ₗ (f.symm : V₂ →ₗ[ℂ] V₁) = ρ₂ (φ g) := fun g => by
    ext y
    simp [hφ]
  refine ⟨f, hf, Set.ext fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨φ g, (h3 g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨φ.symm g, by simp only [h3, MulEquiv.apply_symm_apply]⟩

/-- **The dimension of a symplectic reflection representation.** Two symplectically irreducible
symplectic reflection representations of a finite group `G` have the same dimension, unless `G` is
the binary tetrahedral group `T` or the binary icosahedral group `I` and the dimensions are two and
four. -/
theorem finrank_eq_or_of_isSymplecticReflectionRepresentation
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (h₁ : IsSymplecticReflectionRepresentation ω₁ ρ₁)
    (h₂ : IsSymplecticReflectionRepresentation ω₂ ρ₂)
    (hirr₁ : IsSymplecticallyIrreducibleRepresentation ω₁ ρ₁)
    (hirr₂ : IsSymplecticallyIrreducibleRepresentation ω₂ ρ₂) [Nontrivial V₁] [Nontrivial V₂] :
    finrank ℂ V₁ = finrank ℂ V₂ ∨
      ((finrank ℂ V₁ = 2 ∧ finrank ℂ V₂ = 4 ∨ finrank ℂ V₁ = 4 ∧ finrank ℂ V₂ = 2) ∧
        (Nonempty (G ≃* cohenT) ∨ Nonempty (G ≃* cohenI))) := by
  obtain ⟨J₁, R₁, τ₁, hτ₁, ht₁, ⟨i₁⟩⟩ := h₁.exists_isQRTypeOf hirr₁ rfl
  obtain ⟨J₂, R₂, τ₂, hτ₂, ht₂, ⟨i₂⟩⟩ := h₂.exists_isQRTypeOf hirr₂ rfl
  have hr₁ := ht₁.1
  have hr₂ := ht₂.1
  rw [finrank_euclideanSpace_fin] at hr₁ hr₂
  rw [hr₁, hr₂]
  rcases ht₁.eq_or_isExceptionalPair_of_mulEquiv hτ₁ hτ₂ ht₂ (i₁.symm.trans i₂) with
    rfl | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact Or.inl rfl
  · obtain ⟨e⟩ := ht₁.nonempty_mulEquiv_of_rank_one hτ₁ trivial
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨i₁.trans e.symm⟩⟩
  · obtain ⟨e⟩ := ht₁.nonempty_mulEquiv_of_rank_one hτ₁ trivial
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨i₁.trans e.symm⟩⟩
  · obtain ⟨e⟩ := ht₂.nonempty_mulEquiv_of_rank_one hτ₂ trivial
    exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨i₂.trans e.symm⟩⟩
  · obtain ⟨e⟩ := ht₂.nonempty_mulEquiv_of_rank_one hτ₂ trivial
    exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨i₂.trans e.symm⟩⟩

end SymplecticReflectionGroup
