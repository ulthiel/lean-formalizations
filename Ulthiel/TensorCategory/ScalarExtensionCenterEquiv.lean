/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.ScalarExtensionCenter
public import Ulthiel.TensorCategory.ScalarExtensionPivotal
public import Ulthiel.TensorCategory.GlobalDimension

/-!
# The center of a scalar extension is the scalar extension of the center

Let `C` be a pivotal fusion category over `k` with `dim(C) ≠ 0` and `K/k` a field extension. The
fully faithful braided monoidal functor `Z(C) ⊠ K ⥤ Z(C ⊠ K)` of
`Ulthiel.TensorCategory.ScalarExtensionCenter` is an equivalence (`centerScalarExt_isEquivalence`),
so `Z(C) ⊠ K` and `Z(C ⊠ K)` are equivalent as braided monoidal categories. [MT, Algorithm 4]
computes the center over an extension field and relies on this equivalence; the paper does not
discuss it. The equivalence also gives the dimension of a center that is not split
(`Ulthiel.TensorCategory.CoendCenter`). The proof is our own.

It remains to show that every object `Z` of `Z(C ⊠ K)` is a retract of an object coming from
`Z(C)`. The category `C ⊠ K` is a pivotal fusion category over `K` with `dim(C ⊠ K) = dim(C) ≠ 0`,
so `Z(C ⊠ K)` is semisimple, and `Z` is a retract of the induced object `I(F(Z))`. The object
`F(Z)` is a retract of an object `Y` of `C`, hence `I(F(Z))` is a retract of `I(Y)`. Finally,
`I(Y)` in `Z(C ⊠ K)` is a retract of the image `A` of `I(Y)` from `Z(C)`
(`exists_retract_induced`): the two adjunctions `F ⊣ I` and `I ⊣ F` over `K` give morphisms
`u : A ⟶ I(Y)` and `v : I(Y) ⟶ A` from the counit and the unit of `F ⊣ I` over `k`, and
`v ≫ u = 𝟙` is checked on the components of `I(Y)`. At the summand of `𝟙` this is `η ≫ ε = 𝟙`; at
the other summands it reduces to `C`, since the maps `psi` of the induction are compatible with
scalar extension (`ExtendScalars.psi_ofExt`).

## References

* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Idempotents TensorProduct

universe w₁ w₂ v u

namespace TensorCategory.ExtendScalars

open KaroubiMonoidal

variable {k : Type w₁} [Field k] {K : Type w₂} [Field K] [Algebra k K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

attribute [-instance] hasRightDualUnit

set_option linter.unusedSimpArgs false

/-- The coevaluation of `(X, p)` in `Karoubi (C ⊗ K)`. -/
theorem coev_karoubi_f (P : Karoubi (ExtendScalars k K C)) :
    (η_ P Pᘁ).f = η_ P.X P.Xᘁ ≫ P.p ▷ P.Xᘁ := rfl

omit [RigidCategory C] in
/-- The inverse of the extended half-braiding. -/
theorem halfBraiding_β_inv_f {X : ExtendScalars k K C} (γ : HalfBraiding X)
    (P : Karoubi (ExtendScalars k K C)) :
    ((halfBraiding γ).β P).inv.f = (γ.β P.X).inv ≫ X ◁ P.p := rfl

/-- The idempotent of the dual of an object of `C ⊗ K` in `Karoubi (C ⊗ K)`. -/
theorem rightDual_toKaroubi_p (X : ExtendScalars k K C) :
    ((toKaroubi (ExtendScalars k K C)).obj X)ᘁ.p = 𝟙 _ := rightAdjointMate_id

/-- `pre` of `Ulthiel.TensorCategory.Induction` is compatible with scalar extension. -/
theorem pre_ofExt {Z : C} (γ : HalfBraiding Z) (X : C) :
    (Induction.pre (halfBraiding (extHalfBraiding (K := K) γ)) ((toKaroubi (ExtendScalars k K C)).obj ⟨X⟩)).f =
      pure (X := ⟨Z⟩) (Y := ⟨(X ⊗ Z) ⊗ Xᘁ⟩) (Induction.pre γ X) := by
  simp only [Induction.pre, monoidalComp, MonoidalCoherence.assoc_iso, MonoidalCoherence.refl_iso,
    MonoidalCoherence.whiskerRight_iso, MonoidalCoherence.whiskerLeft_iso,
    MonoidalCoherence.left_iso, MonoidalCoherence.right_iso, MonoidalCoherence.left'_iso,
    MonoidalCoherence.right'_iso, MonoidalCoherence.assoc'_iso, MonoidalCoherence.tensor_right_iso,
    MonoidalCoherence.tensor_right'_iso, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  simp only [Karoubi.comp_f, whiskerLeft_f, whiskerRight_f, associator_hom_f, associator_inv_f,
    leftUnitor_hom_f, leftUnitor_inv_f, rightUnitor_hom_f, rightUnitor_inv_f, Karoubi.id_f,
    toKaroubi_obj_p, tensorObj_p, coev_karoubi_f, halfBraiding_β_inv_f, rightDual_toKaroubi_p,
    tensorHom_id, id_tensorHom, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]
  simp only [extHalfBraiding, pureIso_inv, coevaluation_def, associator_hom_def, associator_inv_def,
    leftUnitor_hom_def, leftUnitor_inv_def, rightUnitor_hom_def, rightUnitor_inv_def, id_eq_pure,
    tensorHom_def', pure_whiskerRight, whiskerLeft_pure, pure_comp, pure_comp_assoc]
  refine congrArg (pure (X := ⟨Z⟩) (Y := ⟨(X ⊗ Z) ⊗ Xᘁ⟩)) ?_
  change ((λ_ Z).inv ≫ 𝟙_ C ◁ 𝟙 Z) ≫ ((η_ X Xᘁ ≫ 𝟙 X ▷ Xᘁ) ▷ Z ≫ (X ⊗ Xᘁ) ◁ 𝟙 Z) ≫
    ((𝟙 X ▷ Xᘁ ▷ Z ≫ (X ⊗ Xᘁ) ◁ 𝟙 Z) ≫ (α_ X Xᘁ Z).hom) ≫
    (𝟙 X ▷ (Xᘁ ⊗ Z) ≫ X ◁ (γ.β Xᘁ).inv) ≫ (𝟙 X ▷ (Z ⊗ Xᘁ) ≫ X ◁ 𝟙 Z ▷ Xᘁ) ≫
    (α_ X Z Xᘁ).inv = _
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Category.assoc]

/-- `psi` of `Ulthiel.TensorCategory.Induction` is compatible with scalar extension. -/
theorem psi_ofExt {Z : C} (γ : HalfBraiding Z) (V X : C) (p : Z ⟶ V) :
    (Induction.psi (halfBraiding (extHalfBraiding (K := K) γ))
      ((toKaroubi (ExtendScalars k K C)).obj ⟨V⟩) ((toKaroubi (ExtendScalars k K C)).obj ⟨X⟩)
      ((toKaroubi (ExtendScalars k K C)).map (pure p))).f =
      pure (X := ⟨Z⟩) (Y := ⟨(X ⊗ V) ⊗ Xᘁ⟩) (Induction.psi γ V X p) := by
  rw [Induction.psi, Karoubi.comp_f, pre_ofExt]
  simp only [whiskerLeft_f, whiskerRight_f, toKaroubi_obj_p, toKaroubi_map_f, rightDual_toKaroubi_p,
    tensorHom_def', id_eq_pure, whiskerLeft_pure, pure_whiskerRight, pure_comp]
  refine congrArg (pure (X := ⟨Z⟩) (Y := ⟨(X ⊗ V) ⊗ Xᘁ⟩)) ?_
  change Induction.pre γ X ≫ (𝟙 X ▷ Z ≫ X ◁ p) ▷ Xᘁ ≫ (X ⊗ V) ◁ 𝟙 Xᘁ = _
  rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rfl

end TensorCategory.ExtendScalars

namespace TensorCategory

open ExtendScalars KaroubiMonoidal Induction Limits

variable {k : Type w₁} [Field k] {K : Type w₂} [Field K] [Algebra k K]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusion k C]

attribute [local instance 2000] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

set_option linter.overlappingInstances false

variable (k K) in
/-- The class of `𝟙` of `C` is mapped to the class of `𝟙` of `C ⊠ K`. -/
theorem simpleClassMap_unitClass [Simple (𝟙_ C)] [Simple (𝟙_ (ScalarExt k K C))] :
    ScalarExt.simpleClassMap k K C (unitClass (C := C)) = unitClass (C := ScalarExt k K C) := by
  rw [ScalarExt.simpleClassMap, SimpleClass.mk_eq_mk_iff]
  exact ⟨(toKaroubi _).mapIso ((incl k K C).mapIso (SimpleClass.repIso (𝟙_ C)))⟩

/-- The component at `i ≠ 𝟙` of `η ≫ phi(ε)` vanishes in `C`. -/
theorem unit_comp_psi_eq_zero [Simple (𝟙_ C)] (Y : C) {i : SimpleClass C}
    (hi : i ≠ unitClass) :
    inv (cu Y) ≫ biproduct.ι (summand Y) unitClass ≫
      psi (halfBraiding k Y) Y i.rep (biproduct.π (summand Y) unitClass ≫ cu Y) = 0 := by
  have h : phi (halfBraiding k Y) Y (𝟙 (obj Y) ≫ biproduct.π (summand Y) unitClass ≫ cu Y) =
      𝟙 (obj Y) := phi_comp_cu (k := k) Y (halfBraiding k Y) (𝟙 _) (fun W => by simp)
  rw [Category.id_comp] at h
  have h2 : psi (halfBraiding k Y) Y i.rep (biproduct.π (summand Y) unitClass ≫ cu Y) =
      biproduct.π (summand Y) i := by
    have := congrArg (· ≫ biproduct.π (summand Y) i) h
    simpa only [phi, biproduct.lift_π, Category.id_comp] using this
  rw [h2, biproduct.ι_π_ne _ (Ne.symm hi), comp_zero]

section Retract

variable [PivotalCategory C] [IsSemisimple C] [HasFinitelyManySimples C]

/-- The image in `Z(C ⊠ K)` of the induced object `I(Y)` of `Z(C)`. -/
abbrev inducedExt (K : Type w₂) [Field K] [Algebra k K] (Y : C) : Center (ScalarExt k K C) :=
  (centerToKaroubi _).obj ((centerExtend k K C).obj ⟨induced k Y⟩)

variable (k K) in
/-- The induced object `I(Y)` in `Z(C ⊠ K)` is a retract of the image of the induced object `I(Y)`
of `Z(C)`. -/
theorem exists_retract_induced (hD : Center.globalDim (k := k) (C := C) ≠ 0) (Y : C) :
    letI := ScalarExt.isFusion (k := k) (K := K) (C := C)
    ∃ (s : induced K (ScalarExt.ofExt (⟨Y⟩ : ExtendScalars k K C)) ⟶ inducedExt K Y)
      (r : inducedExt K Y ⟶ induced K (ScalarExt.ofExt (⟨Y⟩ : ExtendScalars k K C))),
      s ≫ r = 𝟙 _ := by
  let _ := ScalarExt.isFusion (k := k) (K := K) (C := C)
  have : Simple (𝟙_ C) := IsWeakFusion.simple_unit (k := k)
  have : Simple (𝟙_ (ScalarExt k K C)) := IsWeakFusion.simple_unit (k := K)
  have hD' : Center.globalDim (k := K) (C := ScalarExt k K C) ≠ 0 := by
    rw [ScalarExt.globalDim_eq]; exact (map_ne_zero _).2 hD
  set V := ScalarExt.ofExt (⟨Y⟩ : ExtendScalars k K C)
  let ε : obj Y ⟶ Y := biproduct.π (summand Y) unitClass ≫ cu Y
  let η : Y ⟶ obj Y := inv (cu Y) ≫ biproduct.ι (summand Y) unitClass
  let εE : (inducedExt K Y).1 ⟶ V := (toKaroubi _).map (pure ε)
  let ηE : V ⟶ (inducedExt K Y).1 := (toKaroubi _).map (pure η)
  let u : inducedExt K Y ⟶ induced K V := phiHom (k := K) V (inducedExt K Y) εE
  let v : induced K V ⟶ inducedExt K Y :=
    (Equiv.ofBijective _ (res_bijective K V hD' (inducedExt K Y))).symm ηE
  refine ⟨v, u, res_injective K V (induced K V) ?_⟩
  rw [res_comp]
  have hv : res V (inducedExt K Y) v = ηE :=
    Equiv.ofBijective_apply_symm_apply _ (res_bijective K V hD' (inducedExt K Y)) ηE
  rw [hv]
  rw [res, Center.id_f]
  erw [Category.comp_id]
  have hu : u.f = phi (inducedExt K Y).2 V εE := rfl
  refine obj_hom_ext V fun j' => ?_
  erw [Category.assoc, hu, phi_π, Category.assoc]
  by_cases hj : j' = unitClass
  · subst hj
    rw [biproduct.ι_π_self, Category.comp_id, ← cancel_mono (cu V), Category.assoc, psi_cu,
      IsIso.inv_hom_id]
    ext
    change ExtendScalars.pure (X := ⟨Y⟩) (Y := ⟨obj Y⟩) η ≫ ExtendScalars.pure (Y := ⟨Y⟩) ε =
      ExtendScalars.pure (X := ⟨Y⟩) (Y := ⟨Y⟩) (𝟙 Y)
    rw [pure_comp]
    congr 1
    simp only [η, ε, Category.assoc, biproduct.ι_π_self_assoc, IsIso.inv_hom_id]
  · rw [biproduct.ι_π_ne _ (Ne.symm hj), comp_zero]
    obtain ⟨i, rfl⟩ := ScalarExt.simpleClassMap_bijective.2 j'
    have hi : i ≠ unitClass := fun h => hj (by rw [h, simpleClassMap_unitClass])
    set θ := SimpleClass.repIso (ScalarExt.ofExt (ExtendScalars.simpleRep k K i))
    have h0 : ηE ≫ psi (inducedExt K Y).2 V
        (ScalarExt.ofExt (ExtendScalars.simpleRep k K i)) εE = 0 := by
      have hp : (psi (inducedExt K Y).2 V (ScalarExt.ofExt (ExtendScalars.simpleRep k K i)) εE).f =
          ExtendScalars.pure (X := ⟨obj Y⟩) (Y := ⟨(i.rep ⊗ Y) ⊗ i.repᘁ⟩)
            (psi (halfBraiding k Y) Y i.rep ε) :=
        psi_ofExt (halfBraiding k Y) Y i.rep ε
      ext
      rw [Karoubi.comp_f, hp]
      change ExtendScalars.pure (X := ⟨Y⟩) (Y := ⟨obj Y⟩) η ≫ ExtendScalars.pure _ = 0
      rw [pure_comp, Category.assoc, unit_comp_psi_eq_zero Y hi, pure_def, TensorProduct.tmul_zero]
    have hd := psi_dinat (inducedExt K Y).2 V θ.hom εE
    refine (cancel_mono ((θ.hom ▷ V) ▷ HasRightDual.rightDual (ScalarExt.simpleClassMap k K C i).rep)).1 ?_
    erw [Category.assoc, hd, reassoc_of% h0]
    erw [zero_comp]

variable (k K) in
/-- Every object of `Z(C ⊠ K)` is a retract of an object coming from `Z(C)`. -/
theorem exists_retract (hD : Center.globalDim (k := k) (C := C) ≠ 0)
    (Z : Center (ScalarExt k K C)) : ∃ (X : ExtendScalars k K (Center C))
      (s : Z ⟶ (centerToKaroubi _).obj ((centerExtend k K C).obj X))
      (r : (centerToKaroubi _).obj ((centerExtend k K C).obj X) ⟶ Z), s ≫ r = 𝟙 Z := by
  let _ := ScalarExt.isFusion (k := k) (K := K) (C := C)
  have : Simple (𝟙_ (ScalarExt k K C)) := IsWeakFusion.simple_unit (k := K)
  have hD' : Center.globalDim (k := K) (C := ScalarExt k K C) ≠ 0 := by
    rw [ScalarExt.globalDim_eq]; exact (map_ne_zero _).2 hD
  let I := inductionFunctor K (C := ScalarExt k K C)
  set V := ScalarExt.ofExt (⟨Z.1.X.as⟩ : ExtendScalars k K C)
  obtain ⟨s₃, r₃, h₃⟩ := exists_retract_induced k K hD Z.1.X.as
  let s₃' : I.obj V ⟶ inducedExt K Z.1.X.as := s₃
  let r₃' : inducedExt K Z.1.X.as ⟶ I.obj V := r₃
  have h₃' : s₃' ≫ r₃' = 𝟙 _ := h₃
  let ηZ : Z ⟶ I.obj Z.1 := phiHom (k := K) Z.1 Z (𝟙 Z.1)
  have hη : ηZ.f ≫ biproduct.π (summand Z.1) unitClass ≫ cu Z.1 = 𝟙 Z.1 :=
    (adjEquiv (k := K) Z.1 Z).right_inv (𝟙 _)
  have : Mono ηZ.f := by
    have : IsSplitMono ηZ.f := IsSplitMono.mk' ⟨_, hη⟩
    infer_instance
  have : Mono ηZ := (Center.forget _).mono_of_mono_map this
  obtain ⟨r₁, h₁⟩ := Center.exists_retraction_center (k := K) hD' ηZ
  let i₀ : Z.1 ⟶ V := Karoubi.decompId_i Z.1
  let p₀ : V ⟶ Z.1 := Karoubi.decompId_p Z.1
  have h₀ : i₀ ≫ p₀ = 𝟙 Z.1 := (Karoubi.decompId Z.1).symm
  have hab : (ηZ ≫ I.map i₀) ≫ (I.map p₀ ≫ r₁) = 𝟙 Z := by
    rw [Category.assoc, ← I.map_comp_assoc, h₀, I.map_id, Category.id_comp, h₁]
  refine ⟨⟨induced k Z.1.X.as⟩, (ηZ ≫ I.map i₀) ≫ s₃', r₃' ≫ (I.map p₀ ≫ r₁), ?_⟩
  rw [Category.assoc, reassoc_of% h₃', hab]

end Retract

variable [PivotalCategory C] [IsSemisimple C] in
/-- For a pivotal fusion category `C` with `dim(C) ≠ 0`, the braided monoidal functor
`Z(C) ⊠ K ⥤ Z(C ⊠ K)` is an equivalence. [MT, Algorithm 4] relies on this. -/
theorem centerScalarExt_isEquivalence (hD : Center.globalDim (k := k) (C := C) ≠ 0) :
    (centerScalarExt k K C).IsEquivalence :=
  have : HasFinitelyManySimples C := (IsFusion.toIsWeakFusion (k := k)).toHasFinitelyManySimples
  centerScalarExt_isEquivalence_of_retract k K C (exists_retract k K hD)

variable [PivotalCategory C] [IsSemisimple C] [CharZero k] in
/-- In characteristic zero, `Z(C) ⊠ K ⥤ Z(C ⊠ K)` is an equivalence for every pivotal fusion
category `C`. -/
theorem centerScalarExt_isEquivalence_of_charZero : (centerScalarExt k K C).IsEquivalence :=
  centerScalarExt_isEquivalence (globalDim_ne_zero k)

end TensorCategory
