/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalCatBasis

/-!
# Classification by skeletal data

Two split semisimple linear monoidal categories with simple unit and finitely many simple objects
are equivalent by a `K`-linear monoidal equivalence if and only if their skeletal data are
equivalent, that is, agree after a renaming of the labels and a gauge transformation. The same
holds for braided categories, with the R-matrices.

This justifies describing a fusion category by its skeletal data up to gauge transformations, as
TensorCategories.jl does. The proofs are our own.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TensorCategory

set_option linter.unusedSectionVars false

universe w v uC

/-- The inverse of a braided monoidal equivalence is braided. -/
@[instance_reducible]
def inverseBraided {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] (e : C ≌ D)
    [e.functor.Braided] : letI := e.inverseMonoidal; e.inverse.Braided :=
  letI := e.inverseMonoidal
  { braided X Y := e.functor.map_injective <| by
      rw [← cancel_mono (e.counitIso.hom.app (Y ⊗ X))]
      simp only [Functor.map_comp, Category.assoc, Functor.map_braiding,
        Equivalence.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
        Functor.Monoidal.μ_δ_assoc]
      erw [e.counitIso.hom.naturality]
      simp only [Functor.id_map,
        Equivalence.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc,
        BraidedCategory.braiding_naturality] }

section Classification

open SimpleClass

attribute [local instance] Abelian.hasFiniteBiproducts simple_obj

variable (K : Type w) [Field K]
  {C : Type uC} [Category.{v} C] [Abelian C] [Linear K C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear K C] [IsSemisimple C] [HasFinitelyManySimples C]
  [IsSplit K C] [Simple (𝟙_ C)]
  {C' : Type uC} [Category.{v} C'] [Abelian C'] [Linear K C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear K C'] [IsSemisimple C'] [HasFinitelyManySimples C']
  [IsSplit K C'] [Simple (𝟙_ C')]

/-- The bijection between the classes of simple objects induced by an equivalence. -/
def SimpleClass.mapEquiv (e : C ≌ C') : SimpleClass C ≃ SimpleClass C' where
  toFun i := mk (e.functor.obj i.rep)
  invFun j := mk (e.inverse.obj j.rep)
  left_inv i := by
    rw [eq_comm, eq_mk_iff]
    exact ⟨e.unitIso.app i.rep ≪≫ e.inverse.mapIso (repIso _).symm⟩
  right_inv j := by
    rw [eq_comm, eq_mk_iff]
    exact ⟨e.counitIso.symm.app j.rep ≪≫ e.functor.mapIso (repIso _).symm⟩

theorem SimpleClass.mapEquiv_unit (e : C ≌ C') [e.functor.Monoidal] :
    mapEquiv e (mk (𝟙_ C)) = mk (𝟙_ C') :=
  mk_eq_mk_iff.mpr ⟨e.functor.mapIso (repIso _) ≪≫ (Functor.Monoidal.εIso e.functor).symm⟩

variable {K}

/-- A `K`-linear monoidal equivalence gives equivalent skeletal data. -/
theorem equivalent_of_monoidal (e : C ≌ C') [e.functor.Monoidal] [e.functor.Linear K] :
    (skeletalData K C').Equivalent (skeletalData K C) := by
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h := FusionBasis.gaugeEquivalent_of_iso ((skeletalBasis K C').reindex (mapEquiv e))
    ((skeletalBasis K C).image e.fullyFaithfulFunctor) (fun i => repIso _)
    ((mapEquiv e).symm (mk (𝟙_ C')))
  rw [FusionBasis.reindex_data] at h
  exact ⟨mapEquiv e, h.congr_right ((Equiv.symm_apply_eq _).mpr (mapEquiv_unit e).symm)
    (FusionBasis.image_Fmat _ _)⟩

/-- Equivalent skeletal data give a `K`-linear monoidal equivalence. -/
theorem exists_monoidal_of_equivalent (h : (skeletalData K C').Equivalent (skeletalData K C)) :
    ∃ e : C ≌ C', Nonempty e.functor.Monoidal ∧ e.functor.Linear K := by
  obtain ⟨e₀, ⟨m₀⟩, l₀⟩ := SkeletalData.Cat.exists_monoidal_equivalence h
  let E₁ := skeletalEquivalence K C
  let E₂ := skeletalEquivalence K C'
  let : E₁.functor.Monoidal := skeletalFunctor_monoidal K C
  let : E₁.inverse.Monoidal := E₁.inverseMonoidal
  let : E₂.functor.Monoidal := skeletalFunctor_monoidal K C'
  have : E₁.functor.Linear K := skeletalFunctor_linear K C
  have : E₂.functor.Linear K := skeletalFunctor_linear K C'
  exact ⟨E₁.symm.trans (e₀.trans E₂),
    ⟨inferInstanceAs (E₁.inverse ⋙ e₀.functor ⋙ E₂.functor).Monoidal⟩,
    inferInstanceAs ((E₁.inverse ⋙ e₀.functor ⋙ E₂.functor).Linear K)⟩

/-- Two split semisimple categories with simple unit and finitely many simple objects are
equivalent by a `K`-linear monoidal equivalence if and only if their skeletal data are equivalent:
they agree after a renaming of the labels and a gauge transformation. -/
theorem nonempty_monoidal_equivalence_iff :
    (∃ e : C ≌ C', Nonempty e.functor.Monoidal ∧ e.functor.Linear K) ↔
      (skeletalData K C').Equivalent (skeletalData K C) :=
  ⟨fun ⟨e, ⟨_⟩, _⟩ => equivalent_of_monoidal e, exists_monoidal_of_equivalent⟩

section Braided

variable [BraidedCategory C] [BraidedCategory C']

/-- A `K`-linear braided monoidal equivalence gives equivalent braided skeletal data. -/
theorem braidedEquivalent_of_braided (e : C ≌ C') [e.functor.Braided] [e.functor.Linear K] :
    (skeletalData K C').BraidedEquivalent (skeletalR K C') (skeletalData K C) (skeletalR K C) := by
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h := FusionBasis.braidedGaugeEquivalent_of_iso
    ((skeletalBasis K C').reindex (mapEquiv e))
    ((skeletalBasis K C).image e.fullyFaithfulFunctor) (fun i => repIso _)
    ((mapEquiv e).symm (mk (𝟙_ C')))
  exact ⟨mapEquiv e, h.congr_right ((Equiv.symm_apply_eq _).mpr (mapEquiv_unit e).symm)
    (FusionBasis.image_Fmat _ _) (FusionBasis.image_Rmat _ _)⟩

/-- Equivalent braided skeletal data give a `K`-linear braided monoidal equivalence. -/
theorem exists_braided_of_braidedEquivalent
    (h : (skeletalData K C').BraidedEquivalent (skeletalR K C') (skeletalData K C)
      (skeletalR K C)) :
    ∃ e : C ≌ C', Nonempty e.functor.Braided ∧ e.functor.Linear K := by
  obtain ⟨e₀, ⟨m₀⟩, l₀⟩ := SkeletalData.Cat.exists_braided_equivalence (skeletalR K C')
    (skeletalR_isBraiding K C') (skeletalR K C) (skeletalR_isBraiding K C) h
  let E₁ := skeletalEquivalence K C
  let E₂ := skeletalEquivalence K C'
  let : E₁.functor.Braided := skeletalFunctor_braided K C
  let : E₁.inverse.Braided := inverseBraided E₁
  let : E₂.functor.Braided := skeletalFunctor_braided K C'
  have : E₁.functor.Linear K := skeletalFunctor_linear K C
  have : E₂.functor.Linear K := skeletalFunctor_linear K C'
  exact ⟨E₁.symm.trans (e₀.trans E₂),
    ⟨inferInstanceAs (E₁.inverse ⋙ e₀.functor ⋙ E₂.functor).Braided⟩,
    inferInstanceAs ((E₁.inverse ⋙ e₀.functor ⋙ E₂.functor).Linear K)⟩

/-- Two braided split semisimple categories with simple unit and finitely many simple objects are
equivalent by a `K`-linear braided monoidal equivalence if and only if their skeletal data and
R-matrices are equivalent: they agree after a renaming of the labels and a gauge
transformation. -/
theorem nonempty_braided_equivalence_iff :
    (∃ e : C ≌ C', Nonempty e.functor.Braided ∧ e.functor.Linear K) ↔
      (skeletalData K C').BraidedEquivalent (skeletalR K C') (skeletalData K C)
        (skeletalR K C) :=
  ⟨fun ⟨e, ⟨_⟩, _⟩ => braidedEquivalent_of_braided e, exists_braided_of_braidedEquivalent⟩

end Braided

end Classification

end TensorCategory
