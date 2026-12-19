/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.ScalarExtensionFusion
public import Ulthiel.TensorCategory.KaroubiCenter
public import Ulthiel.TensorCategory.CenterAbelian
public import Ulthiel.CategoryTheory.KaroubiExtension
public import Mathlib.RingTheory.Flat.Basic

/-!
# The center of a scalar extension

Let `C` be a `k`-linear monoidal category and `K/k` a field extension. We compare the scalar
extension `Z(C) ⊠ K` of the center with the center `Z(C ⊠ K)` of the scalar extension.

A half-braiding `γ` of `X` gives the half-braiding `1 ⊗ γ` of `X` in `C ⊗ K`
(`extHalfBraiding`), and a morphism `a ⊗ f` of `Z(C) ⊗ K` is central in `C ⊗ K`. This is a functor
`Z(C) ⊗ K ⥤ Z(C ⊗ K)` (`centerExtend`). It is fully faithful: write a morphism of `C ⊗ K` in a basis
of `K` over `k`; it is central if and only if all its coefficients are
(`centerExtendFullyFaithful`). Extending it to Karoubi envelopes and composing with
`Karoubi (Z(C ⊗ K)) ⥤ Z(C ⊠ K)` of `Ulthiel.TensorCategory.KaroubiCenter` gives a fully faithful
functor `Z(C) ⊠ K ⥤ Z(C ⊠ K)` (`centerScalarExt`). Both steps are
braided monoidal, so `centerScalarExt` is a braided monoidal functor (`centerScalarExtBraided`). It
is an equivalence as soon as every object of `Z(C ⊠ K)` is a retract of an object coming from
`Z(C)` (`centerScalarExt_isEquivalence_of_retract`).

This is the first half of the proof that `Z(C) ⊠ K` and `Z(C ⊠ K)` are equivalent
(`Ulthiel.TensorCategory.ScalarExtensionCenterEquiv`). The arguments are our own.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Idempotents BraidedCategory

universe w₁ w₂ v u

namespace TensorCategory.ExtendScalars

variable {k : Type w₁} [Field k] {K : Type w₂} [Field K] [Algebra k K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

section

variable {X : C} (γ : HalfBraiding X)

/-- A half-braiding is natural with respect to all morphisms of `C ⊗ K`. -/
theorem halfBraiding_naturality {U U' : ExtendScalars k K C} (g : U ⟶ U') :
    (⟨X⟩ : ExtendScalars k K C) ◁ g ≫ pure (Y := U' ⊗ ⟨X⟩) (γ.β U'.as).hom =
      pure (X := ⟨X⟩ ⊗ U) (γ.β U.as).hom ≫ g ▷ ⟨X⟩ := by
  induction g using hom_induction with
  | tmul a g =>
    simp only [whiskerLeft_tmul, tmul_whiskerRight, pure_def, tmul_comp_tmul, mul_one]
    change _ = (show (⟨X⟩ : ExtendScalars k K C) ⊗ U ⟶ U ⊗ ⟨X⟩ from (1 : K) ⊗ₜ[k] (γ.β U.as).hom) ≫
      (show U ⊗ (⟨X⟩ : ExtendScalars k K C) ⟶ U' ⊗ ⟨X⟩ from a ⊗ₜ[k] (g ▷ X))
    rw [tmul_comp_tmul, one_mul]
    exact congrArg _ (γ.naturality g)
  | add f g hf hg => rw [whiskerLeft_add', Preadditive.add_comp, hf, hg, add_whiskerRight',
      Preadditive.comp_add]

/-- The half-braiding `1 ⊗ γ` of `X` in `C ⊗ K`. -/
def extHalfBraiding : HalfBraiding (⟨X⟩ : ExtendScalars k K C) where
  β U := pureIso (X := ⟨X⟩ ⊗ U) (Y := U ⊗ ⟨X⟩) (γ.β U.as)
  monoidal U U' := by
    simp only [pureIso_hom, associator_inv_def, associator_hom_def, pure_whiskerRight,
      whiskerLeft_pure, pure_comp]
    exact congrArg _ (γ.monoidal U.as U'.as)
  naturality g := halfBraiding_naturality γ g

end

variable (k K C) in
/-- The `k`-linear map `Hom_{Z(C)}(X, Y) ⟶ Hom_C(X, Y)`. -/
abbrev forgetL (X Y : Center C) : (X ⟶ Y) →ₗ[k] (X.1 ⟶ Y.1) :=
  (Center.forget C).mapLinearMap k

/-- The image of a morphism of `Z(C) ⊗ K` in `C ⊗ K`. -/
def centerExtendMap {X Y : ExtendScalars k K (Center C)} (f : X ⟶ Y) :
    (⟨X.as.1⟩ : ExtendScalars k K C) ⟶ ⟨Y.as.1⟩ :=
  LinearMap.lTensor K (forgetL k C X.as Y.as) f

theorem centerExtendMap_tmul {X Y : ExtendScalars k K (Center C)} (a : K) (h : X.as ⟶ Y.as) :
    centerExtendMap (show X ⟶ Y from a ⊗ₜ[k] h) = a ⊗ₜ[k] h.f := rfl

theorem centerExtendMap_add {X Y : ExtendScalars k K (Center C)} (f g : X ⟶ Y) :
    centerExtendMap (f + g) = centerExtendMap f + centerExtendMap g := map_add _ f g

theorem centerExtendMap_comm {X Y : ExtendScalars k K (Center C)} (f : X ⟶ Y)
    (U : ExtendScalars k K C) :
    centerExtendMap f ▷ U ≫ pure (X := ⟨Y.as.1⟩ ⊗ U) (Y := U ⊗ ⟨Y.as.1⟩) (Y.as.2.β U.as).hom =
      pure (X := ⟨X.as.1⟩ ⊗ U) (Y := U ⊗ ⟨X.as.1⟩) (X.as.2.β U.as).hom ≫ U ◁ centerExtendMap f := by
  induction f using hom_induction with
  | tmul a h =>
    rw [centerExtendMap_tmul, tmul_whiskerRight, whiskerLeft_tmul, pure_def, pure_def,
      tmul_comp_tmul, tmul_comp_tmul, mul_one, one_mul]
    exact congrArg _ (h.comm U.as)
  | add f g hf hg =>
    rw [centerExtendMap_add, add_whiskerRight', Preadditive.add_comp, hf, hg, whiskerLeft_add',
      Preadditive.comp_add]

theorem centerExtendMap_comp {X Y Z : ExtendScalars k K (Center C)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    centerExtendMap (f ≫ g) = centerExtendMap f ≫ centerExtendMap g := by
  induction f using hom_induction with
  | tmul a h =>
    induction g using hom_induction with
    | tmul b h' => rfl
    | add g g' hg hg' => rw [comp_add, centerExtendMap_add, hg, hg', centerExtendMap_add, comp_add]
  | add f f' hf hf' => rw [add_comp, centerExtendMap_add, hf, hf', centerExtendMap_add, add_comp]

variable (k K C) in
/-- The functor `Z(C) ⊗ K ⥤ Z(C ⊗ K)`. -/
def centerExtend : ExtendScalars k K (Center C) ⥤ Center (ExtendScalars k K C) where
  obj X := ⟨⟨X.as.1⟩, extHalfBraiding X.as.2⟩
  map {X Y} f :=
    { f := centerExtendMap f
      comm := fun U => centerExtendMap_comm f U }
  map_id X := by ext; rfl
  map_comp f g := by ext; exact centerExtendMap_comp f g

section Coeff

variable {ι : Type*} [DecidableEq ι] (b : Module.Basis ι k K)

/-- The coefficients of a morphism of `C ⊗ K` in a basis `b` of `K` over `k`. -/
abbrev coeff {A B : ExtendScalars k K C} (x : A ⟶ B) : ι →₀ (A.as ⟶ B.as) :=
  TensorProduct.equivFinsuppOfBasisLeft b x

theorem coeff_whiskerRight {A B : ExtendScalars k K C} (x : A ⟶ B) (U : ExtendScalars k K C)
    (i : ι) : coeff b (x ▷ U) i = coeff b x i ▷ U.as := by
  induction x using hom_induction with
  | tmul a f =>
    rw [tmul_whiskerRight]
    simp only [coeff, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    rw [MonoidalLinear.smul_whiskerRight]
  | add f g hf hg =>
    rw [add_whiskerRight']
    simp only [coeff, map_add, Finsupp.add_apply] at hf hg ⊢
    rw [hf, hg, MonoidalPreadditive.add_whiskerRight]

theorem coeff_whiskerLeft {A B : ExtendScalars k K C} (x : A ⟶ B) (U : ExtendScalars k K C)
    (i : ι) : coeff b (U ◁ x) i = U.as ◁ coeff b x i := by
  induction x using hom_induction with
  | tmul a f =>
    rw [whiskerLeft_tmul]
    simp only [coeff, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    rw [MonoidalLinear.whiskerLeft_smul]
  | add f g hf hg =>
    rw [whiskerLeft_add']
    simp only [coeff, map_add, Finsupp.add_apply] at hf hg ⊢
    rw [hf, hg, MonoidalPreadditive.whiskerLeft_add]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem coeff_comp_pure {A B E : ExtendScalars k K C} (x : A ⟶ B) (h : B.as ⟶ E.as) (i : ι) :
    coeff b (x ≫ pure h) i = coeff b x i ≫ h := by
  induction x using hom_induction with
  | tmul a f =>
    rw [pure_def, tmul_comp_tmul, mul_one]
    simp only [coeff, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    rw [Linear.smul_comp]
  | add f g hf hg =>
    rw [add_comp]
    simp only [coeff, map_add, Finsupp.add_apply] at hf hg ⊢
    rw [hf, hg, Preadditive.add_comp]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem coeff_pure_comp {A B E : ExtendScalars k K C} (h : A.as ⟶ B.as) (x : B ⟶ E) (i : ι) :
    coeff b (pure h ≫ x) i = h ≫ coeff b x i := by
  induction x using hom_induction with
  | tmul a f =>
    rw [pure_def, tmul_comp_tmul, one_mul]
    simp only [coeff, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    rw [Linear.comp_smul]
  | add f g hf hg =>
    rw [comp_add]
    simp only [coeff, map_add, Finsupp.add_apply] at hf hg ⊢
    rw [hf, hg, Preadditive.comp_add]

end Coeff

theorem centerExtendMap_injective {X Y : ExtendScalars k K (Center C)} :
    Function.Injective (centerExtendMap (X := X) (Y := Y)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (forgetL k C X.as Y.as)
    fun _ _ h => Center.ext _ _ h

instance : (centerExtend k K C).Faithful where
  map_injective h := centerExtendMap_injective (congrArg Center.Hom.f h)

instance : (centerExtend k K C).Full where
  map_surjective {X Y} g := by
    classical
    let b := Module.Basis.ofVectorSpace k K
    let φ : (⟨X.as.1⟩ : ExtendScalars k K C) ⟶ ⟨Y.as.1⟩ := g.f
    have hc : ∀ i (U : C), coeff b φ i ▷ U ≫ (Y.as.2.β U).hom =
        (X.as.2.β U).hom ≫ U ◁ coeff b φ i := fun i U => by
      have h : φ ▷ (⟨U⟩ : ExtendScalars k K C) ≫
          pure (X := ⟨Y.as.1⟩ ⊗ ⟨U⟩) (Y := ⟨U⟩ ⊗ ⟨Y.as.1⟩) (Y.as.2.β U).hom =
          pure (X := ⟨X.as.1⟩ ⊗ ⟨U⟩) (Y := ⟨U⟩ ⊗ ⟨X.as.1⟩) (X.as.2.β U).hom ≫
            (⟨U⟩ : ExtendScalars k K C) ◁ φ := g.comm ⟨U⟩
      have h' := congrArg (fun x => coeff b x i) h
      rwa [coeff_comp_pure, coeff_whiskerRight, coeff_pure_comp, coeff_whiskerLeft] at h'
    let H : _ → (X.as ⟶ Y.as) := fun i => ⟨coeff b φ i, hc i⟩
    refine ⟨∑ i ∈ (coeff b φ).support, (b i ⊗ₜ[k] H i : X ⟶ Y), ?_⟩
    ext1
    change centerExtendMap _ = φ
    rw [centerExtendMap, map_sum]
    conv_rhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply φ]
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum]
    rfl

/-- `Z(C) ⊗ K ⥤ Z(C ⊗ K)` is fully faithful. -/
def centerExtendFullyFaithful : (centerExtend k K C).FullyFaithful :=
  .ofFullyFaithful _

section CenterMonoidal

theorem centerExtendMap_pure {X Y : ExtendScalars k K (Center C)} (f : X.as ⟶ Y.as) :
    centerExtendMap (pure f) = pure (X := ⟨X.as.1⟩) (Y := ⟨Y.as.1⟩) f.f := rfl

theorem extHalfBraiding_tensor (X Y : Center C) (U : ExtendScalars k K C) :
    ((extHalfBraiding (K := K) (X ⊗ Y).2).β U).hom =
      ((((centerExtend k K C).obj ⟨X⟩ ⊗ (centerExtend k K C).obj ⟨Y⟩).2.β U).hom :) := by
  rw [Center.tensor_β]
  change pure (X := ⟨X.1 ⊗ Y.1⟩ ⊗ U) (Y := U ⊗ ⟨X.1 ⊗ Y.1⟩) ((X ⊗ Y).2.β U.as).hom =
    pure (α_ X.1 Y.1 U.as).hom ≫ (⟨X.1⟩ : ExtendScalars k K C) ◁ pure (Y.2.β U.as).hom ≫
      pure (α_ X.1 U.as Y.1).inv ≫ pure (X.2.β U.as).hom ▷ (⟨Y.1⟩ : ExtendScalars k K C) ≫
        pure (α_ U.as X.1 Y.1).hom
  rw [whiskerLeft_pure, pure_whiskerRight]
  simp only [pure_comp]
  rw [Center.tensor_β]
  rfl

theorem extHalfBraiding_unit (U : ExtendScalars k K C) :
    ((extHalfBraiding (K := K) (𝟙_ (Center C)).2).β U).hom =
      (((𝟙_ (Center (ExtendScalars k K C))).2.β U).hom :) := by
  rw [Center.tensorUnit_β]
  change pure (X := ⟨𝟙_ C⟩ ⊗ U) (Y := U ⊗ ⟨𝟙_ C⟩) ((𝟙_ (Center C)).2.β U.as).hom =
    pure (λ_ U.as).hom ≫ pure (ρ_ U.as).inv
  rw [pure_comp, Center.tensorUnit_β]
  rfl

variable (k K C) in
/-- The tensorator of `Z(C) ⊗ K ⥤ Z(C ⊗ K)`. -/
noncomputable def centerExtendμ (X Y : ExtendScalars k K (Center C)) :
    (centerExtend k K C).obj X ⊗ (centerExtend k K C).obj Y ⟶ (centerExtend k K C).obj (X ⊗ Y) :=
  ⟨𝟙 _, fun U => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact extHalfBraiding_tensor X.as Y.as U⟩

variable (k K C) in
/-- The inverse tensorator. -/
noncomputable def centerExtendδ (X Y : ExtendScalars k K (Center C)) :
    (centerExtend k K C).obj (X ⊗ Y) ⟶ (centerExtend k K C).obj X ⊗ (centerExtend k K C).obj Y :=
  ⟨𝟙 _, fun U => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact (extHalfBraiding_tensor X.as Y.as U).symm⟩

variable (k K C) in
/-- The unit morphism. -/
noncomputable def centerExtendε : 𝟙_ (Center (ExtendScalars k K C)) ⟶ (centerExtend k K C).obj (𝟙_ _) :=
  ⟨𝟙 _, fun U => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact extHalfBraiding_unit U⟩

variable (k K C) in
/-- The inverse unit morphism. -/
noncomputable def centerExtendη : (centerExtend k K C).obj (𝟙_ _) ⟶ 𝟙_ (Center (ExtendScalars k K C)) :=
  ⟨𝟙 _, fun U => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact (extHalfBraiding_unit U).symm⟩

theorem centerExtendMap_whiskerRight {X Y : ExtendScalars k K (Center C)} (f : X ⟶ Y)
    (Z : ExtendScalars k K (Center C)) :
    centerExtendMap (f ▷ Z) = centerExtendMap f ▷ (⟨Z.as.1⟩ : ExtendScalars k K C) := by
  induction f using hom_induction with
  | tmul a h => rfl
  | add f g hf hg =>
    rw [add_whiskerRight', centerExtendMap_add, hf, hg, centerExtendMap_add, add_whiskerRight']
    rfl

theorem centerExtendMap_whiskerLeft (Z : ExtendScalars k K (Center C)) {X Y : ExtendScalars k K (Center C)}
    (f : X ⟶ Y) :
    centerExtendMap (Z ◁ f) = (⟨Z.as.1⟩ : ExtendScalars k K C) ◁ centerExtendMap f := by
  induction f using hom_induction with
  | tmul a h => rfl
  | add f g hf hg =>
    rw [whiskerLeft_add', centerExtendMap_add, hf, hg, centerExtendMap_add, whiskerLeft_add']
    rfl

noncomputable instance : (centerExtend k K C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ⟨centerExtendε k K C, centerExtendη k K C,
        by ext1; erw [Center.comp_f]; exact Category.id_comp _,
        by ext1; erw [Center.comp_f]; exact Category.id_comp _⟩
      μIso := fun X Y => ⟨centerExtendμ k K C X Y, centerExtendδ k K C X Y,
        by ext1; erw [Center.comp_f]; exact Category.id_comp _,
        by ext1; erw [Center.comp_f]; exact Category.id_comp _⟩
      μIso_hom_natural_left := fun {X Y} f Z => by
        ext1
        change centerExtendMap f ▷ (⟨Z.as.1⟩ : ExtendScalars k K C) ≫ 𝟙 _ =
          𝟙 _ ≫ centerExtendMap (f ▷ Z)
        rw [Category.comp_id, Category.id_comp, centerExtendMap_whiskerRight]
      μIso_hom_natural_right := fun {X Y} Z f => by
        ext1
        change (⟨Z.as.1⟩ : ExtendScalars k K C) ◁ centerExtendMap f ≫ 𝟙 _ =
          𝟙 _ ≫ centerExtendMap (Z ◁ f)
        rw [Category.comp_id, Category.id_comp, centerExtendMap_whiskerLeft]
      associativity := fun X Y Z => by
        ext1
        change (𝟙 _ ▷ (⟨Z.as.1⟩ : ExtendScalars k K C)) ≫ 𝟙 _ ≫
            (α_ (⟨X.as.1⟩ : ExtendScalars k K C) ⟨Y.as.1⟩ ⟨Z.as.1⟩).hom =
          (α_ (⟨X.as.1⟩ : ExtendScalars k K C) ⟨Y.as.1⟩ ⟨Z.as.1⟩).hom ≫
            (⟨X.as.1⟩ : ExtendScalars k K C) ◁ 𝟙 _ ≫ 𝟙 _
        simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.comp_id]
      left_unitality := fun X => by
        ext1
        change (λ_ (⟨X.as.1⟩ : ExtendScalars k K C)).hom =
          𝟙 _ ▷ (⟨X.as.1⟩ : ExtendScalars k K C) ≫ 𝟙 _ ≫ (λ_ (⟨X.as.1⟩ : ExtendScalars k K C)).hom
        simp only [id_whiskerRight, Category.id_comp]
      right_unitality := fun X => by
        ext1
        change (ρ_ (⟨X.as.1⟩ : ExtendScalars k K C)).hom =
          (⟨X.as.1⟩ : ExtendScalars k K C) ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ (⟨X.as.1⟩ : ExtendScalars k K C)).hom
        simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] }

noncomputable instance : (centerExtend k K C).Braided where
  braided X Y := by
    ext1
    change 𝟙 _ ≫ pure (X := ⟨X.as.1 ⊗ Y.as.1⟩) (Y := ⟨Y.as.1 ⊗ X.as.1⟩) (X.as.2.β Y.as.1).hom =
      pure (X := ⟨X.as.1 ⊗ Y.as.1⟩) (Y := ⟨Y.as.1 ⊗ X.as.1⟩) (X.as.2.β Y.as.1).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end CenterMonoidal

end TensorCategory.ExtendScalars

namespace TensorCategory

open ExtendScalars KaroubiMonoidal

section Equivalence

variable (k : Type w₁) [Field k] (K : Type w₂) [Field K] [Algebra k K]
  (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The functor `Z(C) ⊠ K ⥤ Z(C ⊠ K)`: the extension of `Z(C) ⊗ K ⥤ Z(C ⊗ K)` to Karoubi
envelopes, followed by `Karoubi (Z(C ⊗ K)) ⥤ Z(C ⊠ K)`. It is braided monoidal. -/
abbrev centerScalarExt : ScalarExt k K (Center C) ⥤ Center (ScalarExt k K C) :=
  karoubiMap (centerExtend k K C) ⋙ centerKaroubiExt (ExtendScalars k K C)

/-- `Z(C) ⊠ K ⥤ Z(C ⊠ K)` is fully faithful. -/
def centerScalarExtFullyFaithful : (centerScalarExt k K C).FullyFaithful :=
  (karoubiMapFullyFaithful _ (centerExtendFullyFaithful (k := k) (K := K) (C := C))).comp
    centerKaroubiExtFullyFaithful

/-- `Z(C) ⊠ K ⥤ Z(C ⊠ K)` is a braided monoidal functor. -/
noncomputable instance centerScalarExtBraided : (centerScalarExt k K C).Braided := inferInstance

/-- If every object of `Z(C ⊠ K)` is a retract of an object coming from `Z(C) ⊗ K`, then
`Z(C) ⊠ K ⥤ Z(C ⊠ K)` is an equivalence. -/
theorem centerScalarExt_isEquivalence_of_retract
    (h : ∀ Z : Center (ScalarExt k K C), ∃ (X : ExtendScalars k K (Center C))
      (s : Z ⟶ (centerToKaroubi _).obj ((centerExtend k K C).obj X))
      (r : (centerToKaroubi _).obj ((centerExtend k K C).obj X) ⟶ Z), s ≫ r = 𝟙 Z) :
    (centerScalarExt k K C).IsEquivalence := by
  have hF := centerScalarExtFullyFaithful k K C
  have : (centerScalarExt k K C).Full := hF.full
  have : (centerScalarExt k K C).Faithful := hF.faithful
  have : (centerScalarExt k K C).EssSurj := ⟨fun Z => by
    obtain ⟨X, s, r, hsr⟩ := h Z
    let ι := centerToKaroubiIso ((centerExtend k K C).obj X)
    refine essImage_of_retract _ hF (P := (toKaroubi _).obj X) (s ≫ ι.hom) (ι.inv ≫ r) ?_
    erw [Category.assoc, ι.hom_inv_id_assoc, hsr]⟩
  exact { }

end Equivalence

end TensorCategory
