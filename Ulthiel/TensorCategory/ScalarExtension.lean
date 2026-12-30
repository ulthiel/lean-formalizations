/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.Tactic.Ring
public import Ulthiel.TensorCategory.Pivotal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Scalar extension of linear categories

Let `k ⊆ K` be fields and `C` a `k`-linear category. The category `C ⊗ K` has the objects of `C`
and the morphism spaces `Hom_{C ⊗ K}(X, Y) = K ⊗_k Hom_C(X, Y)`, with composition
`(a ⊗ f) ≫ (b ⊗ g) = ab ⊗ (f ≫ g)` [MT, Equation (5.1)]. It is `K`-linear. If `C` is monoidal with
`k`-bilinear tensor product, then so is `C ⊗ K` (with `K`-bilinear tensor product), with the same
tensor product of objects and the associators and unitors `1 ⊗ α`, `1 ⊗ λ`, `1 ⊗ ρ`. If `C` is
rigid, then so is `C ⊗ K`, with the same duals.

The scalar extension of [MT, Section 5.1] is the idempotent completion of `C ⊗ K`
(`Ulthiel.TensorCategory.ScalarExtensionFusion`). It reduces the results on the center of a fusion
category that is not split to the split case, see `Ulthiel.TensorCategory.CoendCenter` and
`Ulthiel.TensorCategory.ScalarExtensionModular`. The proofs are our own.

## Main definitions

* `TensorCategory.ExtendScalars k K C`: the category `C ⊗ K`.
* `TensorCategory.ExtendScalars.pure`: the morphism `1 ⊗ f`.

## References

* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

set_option linter.unusedSimpArgs false

open CategoryTheory TensorProduct

universe w₁ w₂ v u

namespace TensorCategory

variable (k : Type w₁) [Field k] (K : Type w₂) [Field K] [Algebra k K]
variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The scalar extension `C ⊗ K`: the objects of `C`, with morphism spaces `K ⊗[k] Hom(X, Y)`. -/
@[nolint unusedArguments]
structure ExtendScalars (k : Type w₁) (K : Type w₂) (C : Type u) where
  /-- The underlying object. -/
  as : C

namespace ExtendScalars

variable {k K C}

/-- Composition. -/
def compL (X Y Z : C) : (K ⊗[k] (X ⟶ Y)) →ₗ[k] (K ⊗[k] (Y ⟶ Z)) →ₗ[k] (K ⊗[k] (X ⟶ Z)) :=
  TensorProduct.map₂ (LinearMap.mul k K) (Linear.comp (S := k) X Y Z)

@[simp]
theorem compL_tmul {X Y Z : C} (a b : K) (f : X ⟶ Y) (g : Y ⟶ Z) :
    compL X Y Z (a ⊗ₜ[k] f) (b ⊗ₜ[k] g) = (a * b) ⊗ₜ[k] (f ≫ g) := rfl

instance : CategoryStruct.{max w₂ v} (ExtendScalars k K C) where
  Hom X Y := K ⊗[k] (X.as ⟶ Y.as)
  id X := (1 : K) ⊗ₜ[k] 𝟙 X.as
  comp f g := compL _ _ _ f g

instance (X Y : ExtendScalars k K C) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (K ⊗[k] (X.as ⟶ Y.as)))

instance (X Y : ExtendScalars k K C) : Module K (X ⟶ Y) :=
  inferInstanceAs (Module K (K ⊗[k] (X.as ⟶ Y.as)))

instance (X Y : ExtendScalars k K C) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (K ⊗[k] (X.as ⟶ Y.as)))

theorem id_def (X : ExtendScalars k K C) : 𝟙 X = (1 : K) ⊗ₜ[k] 𝟙 X.as := rfl

theorem comp_def {X Y Z : ExtendScalars k K C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = compL X.as Y.as Z.as f g := rfl

@[simp]
theorem tmul_comp_tmul {X Y Z : ExtendScalars k K C} (a b : K) (f : X.as ⟶ Y.as)
    (g : Y.as ⟶ Z.as) :
    (show X ⟶ Y from a ⊗ₜ[k] f) ≫ (show Y ⟶ Z from b ⊗ₜ[k] g) = (a * b) ⊗ₜ[k] (f ≫ g) := rfl

theorem add_comp {X Y Z : ExtendScalars k K C} (f f' : X ⟶ Y) (g : Y ⟶ Z) :
    (f + f') ≫ g = f ≫ g + f' ≫ g := by
  simp only [comp_def, map_add, LinearMap.add_apply]

theorem comp_add {X Y Z : ExtendScalars k K C} (f : X ⟶ Y) (g g' : Y ⟶ Z) :
    f ≫ (g + g') = f ≫ g + f ≫ g' := by
  simp only [comp_def, map_add]

instance : Category.{max w₂ v} (ExtendScalars k K C) where
  id_comp f := by
    induction f using TensorProduct.inductionOn with
    | tmul a f => simp [id_def]
    | add f g hf hg =>
      simp only [comp_def, map_add] at hf hg ⊢; rw [hf, hg]
  comp_id f := by
    induction f using TensorProduct.inductionOn with
    | tmul a f => simp [id_def]
    | add f g hf hg =>
      simp only [comp_def, map_add, LinearMap.add_apply] at hf hg ⊢; rw [hf, hg]
  assoc f g h := by
    induction f using TensorProduct.inductionOn with
    | add f f' hf hf' =>
      simp only [comp_def, map_add, LinearMap.add_apply] at hf hf' ⊢; rw [hf, hf']
    | tmul a f =>
      induction g using TensorProduct.inductionOn with
      | add g g' hg hg' =>
        simp only [comp_def, map_add, LinearMap.add_apply] at hg hg' ⊢; rw [hg, hg']
      | tmul b g =>
        induction h using TensorProduct.inductionOn with
        | add h h' hh hh' =>
          simp only [comp_def, map_add] at hh hh' ⊢; rw [hh, hh']
        | tmul c h => simp [mul_assoc]

/-- The morphism `1 ⊗ f` of `C ⊗ K`. -/
def pure {X Y : ExtendScalars k K C} (f : X.as ⟶ Y.as) : X ⟶ Y := (1 : K) ⊗ₜ[k] f

@[reassoc (attr := simp)]
theorem pure_comp {X Y Z : ExtendScalars k K C} (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as) :
    pure f ≫ pure g = pure (f ≫ g) := by
  simp [pure]

@[simp]
theorem pure_id (X : ExtendScalars k K C) : pure (𝟙 X.as) = 𝟙 X := rfl

/-- The isomorphism `1 ⊗ e` of `C ⊗ K`. -/
@[simps]
def pureIso {X Y : ExtendScalars k K C} (e : X.as ≅ Y.as) : X ≅ Y where
  hom := pure e.hom
  inv := pure e.inv

instance : Preadditive (ExtendScalars k K C) where
  add_comp _ _ _ f f' g := by
    change compL _ _ _ (f + f') g = compL _ _ _ f g + compL _ _ _ f' g
    simp
  comp_add _ _ _ f g g' := by
    change compL _ _ _ f (g + g') = compL _ _ _ f g + compL _ _ _ f g'
    simp

theorem smul_comp' {X Y Z : ExtendScalars k K C} (c : K) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (c • f) ≫ g = c • (f ≫ g) := by
  induction f using TensorProduct.inductionOn with
  | tmul a f =>
    induction g using TensorProduct.inductionOn with
    | tmul b g =>
      change compL _ _ _ (c • (a ⊗ₜ[k] f)) (b ⊗ₜ[k] g) = c • compL _ _ _ (a ⊗ₜ[k] f) (b ⊗ₜ[k] g)
      rw [TensorProduct.smul_tmul', compL_tmul, compL_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, mul_assoc]
    | add g g' hg hg' => rw [Preadditive.comp_add, Preadditive.comp_add, hg, hg', smul_add]
  | add f f' hf hf' => rw [smul_add, Preadditive.add_comp, Preadditive.add_comp, hf, hf', smul_add]

theorem comp_smul' {X Y Z : ExtendScalars k K C} (c : K) (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ (c • g) = c • (f ≫ g) := by
  induction f using TensorProduct.inductionOn with
  | tmul a f =>
    induction g using TensorProduct.inductionOn with
    | tmul b g =>
      change compL _ _ _ (a ⊗ₜ[k] f) (c • (b ⊗ₜ[k] g)) = c • compL _ _ _ (a ⊗ₜ[k] f) (b ⊗ₜ[k] g)
      rw [TensorProduct.smul_tmul', compL_tmul, compL_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, mul_left_comm]
    | add g g' hg hg' => rw [smul_add, Preadditive.comp_add, Preadditive.comp_add, hg, hg', smul_add]
  | add f f' hf hf' => rw [Preadditive.add_comp, Preadditive.add_comp, hf, hf', smul_add]

instance : Linear K (ExtendScalars k K C) where
  homModule X Y := inferInstanceAs (Module K (K ⊗[k] (X.as ⟶ Y.as)))
  smul_comp _ _ _ c f g := smul_comp' c f g
  comp_smul _ _ _ f c g := comp_smul' c f g

variable (k K C) in
/-- The functor `C ⥤ C ⊗ K`, `f ↦ 1 ⊗ f`. -/
@[simps]
def incl : C ⥤ ExtendScalars k K C where
  obj X := ⟨X⟩
  map f := pure f
  map_id _ := rfl
  map_comp f g := (pure_comp f g).symm

instance : (incl k K C).Additive where
  map_add {_ _ f g} := TensorProduct.tmul_add _ f g

open Limits in
instance [HasFiniteBiproducts C] : HasFiniteBiproducts (ExtendScalars k K C) :=
  ⟨fun _ => ⟨fun F => Functor.hasBiproduct_of_preserves (incl k K C) (fun j => (F j).as)⟩⟩

/-- Induction principle for morphisms of `C ⊗ K`. -/
@[elab_as_elim]
theorem hom_induction {X Y : ExtendScalars k K C} {P : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (tmul : ∀ (a : K) (g : X.as ⟶ Y.as), P (a ⊗ₜ[k] g)) (add : ∀ f g, P f → P g → P (f + g)) :
    P f :=
  TensorProduct.inductionOn f tmul add

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

open MonoidalCategory

/-- Left whiskering as a linear map. -/
def whiskerLeftL (X : C) {Y Z : C} : (Y ⟶ Z) →ₗ[k] (X ⊗ Y ⟶ X ⊗ Z) where
  toFun f := X ◁ f
  map_add' f g := MonoidalPreadditive.whiskerLeft_add f g
  map_smul' c f := MonoidalLinear.whiskerLeft_smul X c f

/-- Right whiskering as a linear map. -/
def whiskerRightL {X Y : C} (Z : C) : (X ⟶ Y) →ₗ[k] (X ⊗ Z ⟶ Y ⊗ Z) where
  toFun f := f ▷ Z
  map_add' f g := MonoidalPreadditive.add_whiskerRight f g
  map_smul' c f := MonoidalLinear.smul_whiskerRight c f Z

instance : MonoidalCategoryStruct (ExtendScalars k K C) where
  tensorObj X Y := ⟨X.as ⊗ Y.as⟩
  whiskerLeft X _ _ f := (whiskerLeftL X.as).baseChange K f
  whiskerRight f Y := (whiskerRightL Y.as).baseChange K f
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := pureIso (α_ X.as Y.as Z.as)
  leftUnitor X := pureIso (λ_ X.as)
  rightUnitor X := pureIso (ρ_ X.as)

@[simp]
theorem whiskerLeft_tmul (X : ExtendScalars k K C) {Y Z : ExtendScalars k K C} (a : K)
    (f : Y.as ⟶ Z.as) :
    X ◁ (show Y ⟶ Z from a ⊗ₜ[k] f) = (show X ⊗ Y ⟶ X ⊗ Z from a ⊗ₜ[k] (X.as ◁ f)) := rfl

@[simp]
theorem tmul_whiskerRight {X Y : ExtendScalars k K C} (Z : ExtendScalars k K C) (a : K)
    (f : X.as ⟶ Y.as) :
    (show X ⟶ Y from a ⊗ₜ[k] f) ▷ Z = (show X ⊗ Z ⟶ Y ⊗ Z from a ⊗ₜ[k] (f ▷ Z.as)) := rfl

@[simp]
theorem whiskerLeft_add' (X : ExtendScalars k K C) {Y Z : ExtendScalars k K C} (f g : Y ⟶ Z) :
    X ◁ (f + g) = X ◁ f + X ◁ g :=
  map_add ((whiskerLeftL X.as).baseChange K) f g

@[simp]
theorem add_whiskerRight' {X Y : ExtendScalars k K C} (f g : X ⟶ Y) (Z : ExtendScalars k K C) :
    (f + g) ▷ Z = f ▷ Z + g ▷ Z :=
  map_add ((whiskerRightL Z.as).baseChange K) f g

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem pure_def {X Y : ExtendScalars k K C} (f : X.as ⟶ Y.as) :
    pure f = (show X ⟶ Y from (1 : K) ⊗ₜ[k] f) := rfl

theorem whiskerLeft_comp' (X : ExtendScalars k K C) {Y Z W : ExtendScalars k K C} (f : Y ⟶ Z)
    (g : Z ⟶ W) : X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g := by
  induction f using hom_induction with
  | add f f' hf hf' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hf, hf']
  | tmul a f =>
    induction g using hom_induction with
    | add g g' hg hg' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hg, hg']
    | tmul b g => simp

theorem comp_whiskerRight' {X Y Z : ExtendScalars k K C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (W : ExtendScalars k K C) : (f ≫ g) ▷ W = f ▷ W ≫ g ▷ W := by
  induction f using hom_induction with
  | add f f' hf hf' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hf, hf']
  | tmul a f =>
    induction g using hom_induction with
    | add g g' hg hg' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hg, hg']
    | tmul b g => simp

theorem whisker_exchange' {W X Y Z : ExtendScalars k K C} (f : W ⟶ X) (g : Y ⟶ Z) :
    W ◁ g ≫ f ▷ Z = f ▷ Y ≫ X ◁ g := by
  induction f using hom_induction with
  | add f f' hf hf' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hf, hf']
  | tmul a f =>
    induction g using hom_induction with
    | add g g' hg hg' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hg, hg']
    | tmul b g => simp [whisker_exchange, mul_comm]

theorem pure_whiskerRight {X Y : ExtendScalars k K C} (f : X.as ⟶ Y.as) (Z : ExtendScalars k K C) :
    pure f ▷ Z = pure (X := X ⊗ Z) (Y := Y ⊗ Z) (f ▷ Z.as) := rfl

theorem whiskerLeft_pure (X : ExtendScalars k K C) {Y Z : ExtendScalars k K C} (f : Y.as ⟶ Z.as) :
    X ◁ pure f = pure (X := X ⊗ Y) (Y := X ⊗ Z) (X.as ◁ f) := rfl

theorem associator_hom_def (X Y Z : ExtendScalars k K C) :
    (α_ X Y Z).hom = pure (α_ X.as Y.as Z.as).hom := rfl

theorem associator_inv_def (X Y Z : ExtendScalars k K C) :
    (α_ X Y Z).inv = pure (α_ X.as Y.as Z.as).inv := rfl

theorem leftUnitor_hom_def (X : ExtendScalars k K C) : (λ_ X).hom = pure (λ_ X.as).hom := rfl

theorem leftUnitor_inv_def (X : ExtendScalars k K C) : (λ_ X).inv = pure (λ_ X.as).inv := rfl

theorem rightUnitor_hom_def (X : ExtendScalars k K C) : (ρ_ X).hom = pure (ρ_ X.as).hom := rfl

theorem rightUnitor_inv_def (X : ExtendScalars k K C) : (ρ_ X).inv = pure (ρ_ X.as).inv := rfl

theorem tensorHom_def' {X₁ Y₁ X₂ Y₂ : ExtendScalars k K C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g := rfl

theorem associator_naturality' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : ExtendScalars k K C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  simp only [tensorHom_def']
  induction f₁ using hom_induction with
  | add f f' hf hf' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hf, hf']
  | tmul a f₁ =>
    induction f₂ using hom_induction with
    | add g g' hg hg' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hg, hg']
    | tmul b f₂ =>
      induction f₃ using hom_induction with
      | add h h' hh hh' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hh, hh']
      | tmul c f₃ =>
        change _ ≫ pure _ = pure _ ≫ _
        simp only [pure_def, tmul_whiskerRight, whiskerLeft_tmul, tmul_comp_tmul, mul_one, one_mul]
        congr 1
        · ring
        · simp only [← tensorHom_def]
          exact associator_naturality f₁ f₂ f₃

theorem leftUnitor_naturality' {X Y : ExtendScalars k K C} (f : X ⟶ Y) :
    𝟙_ _ ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  induction f using hom_induction with
  | add f f' hf hf' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hf, hf']
  | tmul a f =>
    change _ ≫ pure _ = pure _ ≫ _
    simp only [pure_def, whiskerLeft_tmul, tmul_comp_tmul, mul_one, one_mul]
    exact congrArg _ (leftUnitor_naturality f)

theorem rightUnitor_naturality' {X Y : ExtendScalars k K C} (f : X ⟶ Y) :
    f ▷ 𝟙_ _ ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  induction f using hom_induction with
  | add f f' hf hf' => simp only [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_add', add_whiskerRight', hf, hf']
  | tmul a f =>
    change _ ≫ pure _ = pure _ ≫ _
    simp only [pure_def, tmul_whiskerRight, tmul_comp_tmul, mul_one, one_mul]
    exact congrArg _ (rightUnitor_naturality f)

instance : MonoidalCategory (ExtendScalars k K C) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    rw [tensorHom_def', ← pure_id, ← pure_id, pure_whiskerRight, whiskerLeft_pure, pure_comp]
    erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_def', comp_whiskerRight', whiskerLeft_comp', Category.assoc]
    rw [← Category.assoc (_ ◁ f₂), whisker_exchange', Category.assoc]
  whiskerLeft_id X Y := by
    rw [← pure_id, whiskerLeft_pure]
    exact congrArg _ (MonoidalCategory.whiskerLeft_id _ _)
  id_whiskerRight X Y := by
    rw [← pure_id, pure_whiskerRight]
    exact congrArg _ (MonoidalCategory.id_whiskerRight _ _)
  associator_naturality f₁ f₂ f₃ := associator_naturality' f₁ f₂ f₃
  leftUnitor_naturality f := leftUnitor_naturality' f
  rightUnitor_naturality f := rightUnitor_naturality' f
  pentagon W X Y Z := by
    simp only [associator_hom_def, pure_whiskerRight, whiskerLeft_pure, pure_comp]
    exact congrArg _ (pentagon _ _ _ _)
  triangle X Y := by
    simp only [associator_hom_def, leftUnitor_hom_def, rightUnitor_hom_def, pure_whiskerRight,
      whiskerLeft_pure, pure_comp]
    exact congrArg _ (triangle _ _)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
@[simp]
theorem pure_hom_inv_id {X Y : ExtendScalars k K C} (e : X.as ≅ Y.as) :
    pure (X := X) (Y := Y) e.hom ≫ pure e.inv = 𝟙 X := by
  rw [pure_comp, e.hom_inv_id, pure_id]

instance : MonoidalPreadditive (ExtendScalars k K C) where
  whiskerLeft_zero := by intros; exact map_zero ((whiskerLeftL _).baseChange K)
  zero_whiskerRight := by intros; exact map_zero ((whiskerRightL _).baseChange K)
  whiskerLeft_add := by intros; exact whiskerLeft_add' _ _ _
  add_whiskerRight := by intros; exact add_whiskerRight' _ _ _

instance : MonoidalLinear K (ExtendScalars k K C) where
  whiskerLeft_smul X _ _ c f := map_smul ((whiskerLeftL X.as).baseChange K) c f
  smul_whiskerRight c _ _ f Y := map_smul ((whiskerRightL Y.as).baseChange K) c f

end Monoidal

section Rigid

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

open MonoidalCategory

/-- The exact pairing of `C ⊗ K` induced by an exact pairing of `C`. -/
@[instance_reducible]
def exactPairing (X Y : ExtendScalars k K C) [ExactPairing X.as Y.as] : ExactPairing X Y where
  coevaluation' := pure (X := 𝟙_ _) (Y := X ⊗ Y) (η_ X.as Y.as)
  evaluation' := pure (X := Y ⊗ X) (Y := 𝟙_ _) (ε_ X.as Y.as)
  coevaluation_evaluation' := by
    simp only [associator_inv_def, leftUnitor_inv_def, rightUnitor_hom_def, pure_whiskerRight,
      whiskerLeft_pure, pure_comp]
    exact congrArg _ (ExactPairing.coevaluation_evaluation X.as Y.as)
  evaluation_coevaluation' := by
    simp only [associator_hom_def, leftUnitor_hom_def, rightUnitor_inv_def, pure_whiskerRight,
      whiskerLeft_pure, pure_comp]
    exact congrArg _ (ExactPairing.evaluation_coevaluation X.as Y.as)

variable [RigidCategory C]

instance (X : ExtendScalars k K C) : HasRightDual X where
  rightDual := ⟨(X.as)ᘁ⟩
  exact := exactPairing X ⟨(X.as)ᘁ⟩

instance (X : ExtendScalars k K C) : HasLeftDual X where
  leftDual := ⟨ᘁ(X.as)⟩
  exact := exactPairing ⟨ᘁ(X.as)⟩ X

instance : RigidCategory (ExtendScalars k K C) where

theorem coevaluation_def (X : ExtendScalars k K C) :
    η_ X Xᘁ = pure (X := 𝟙_ _) (Y := X ⊗ Xᘁ) (η_ X.as (X.as)ᘁ) := rfl

theorem evaluation_def (X : ExtendScalars k K C) :
    ε_ X Xᘁ = pure (X := Xᘁ ⊗ X) (Y := 𝟙_ _) (ε_ X.as (X.as)ᘁ) := rfl

/-- The right adjoint mate of a pure morphism is pure. -/
theorem rightAdjointMate_pure {X Y : ExtendScalars k K C} (f : X.as ⟶ Y.as) :
    rightAdjointMate (pure f) = pure (X := Yᘁ) (Y := Xᘁ) (rightAdjointMate f) := by
  simp only [rightAdjointMate, coevaluation_def, evaluation_def, associator_inv_def,
    leftUnitor_hom_def, rightUnitor_inv_def, pure_whiskerRight, whiskerLeft_pure, pure_comp]
  rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem id_eq_pure (X : ExtendScalars k K C) : 𝟙 X = pure (𝟙 X.as) := rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem pure_comp_tmul {X Y Z : ExtendScalars k K C} (f : X.as ⟶ Y.as) (a : K) (g : Y.as ⟶ Z.as) :
    pure f ≫ (show Y ⟶ Z from a ⊗ₜ[k] g) = (show X ⟶ Z from a ⊗ₜ[k] (f ≫ g)) := by
  simp [pure_def]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem tmul_comp_pure {X Y Z : ExtendScalars k K C} (a : K) (f : X.as ⟶ Y.as) (g : Y.as ⟶ Z.as) :
    (show X ⟶ Y from a ⊗ₜ[k] f) ≫ pure g = (show X ⟶ Z from a ⊗ₜ[k] (f ≫ g)) := by
  simp [pure_def]

theorem rightAdjointMate_tmul {X Y : ExtendScalars k K C} (a : K) (f : X.as ⟶ Y.as) :
    rightAdjointMate (show X ⟶ Y from a ⊗ₜ[k] f) =
      (show Yᘁ ⟶ Xᘁ from a ⊗ₜ[k] rightAdjointMate f) := by
  simp only [rightAdjointMate, coevaluation_def, evaluation_def, associator_inv_def,
    leftUnitor_hom_def, rightUnitor_inv_def, tmul_whiskerRight, whiskerLeft_tmul,
    whiskerLeft_pure, pure_whiskerRight, pure_comp_tmul, tmul_comp_pure, pure_comp]
  rfl

theorem rightAdjointMate_add {X Y : ExtendScalars k K C} (f g : X ⟶ Y) :
    rightAdjointMate (f + g) = rightAdjointMate f + rightAdjointMate g := by
  simp only [rightAdjointMate, add_whiskerRight', whiskerLeft_add', Preadditive.add_comp,
    Preadditive.comp_add]

theorem coev_tensor {D : Type*} [Category D] [MonoidalCategory D] {X₁ X₂ Y₁ Y₂ : D}
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ⊗≫ (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ⊗≫ 𝟙 _ := rfl

theorem ev_tensor {D : Type*} [Category D] [MonoidalCategory D] {X₁ X₂ Y₁ Y₂ : D}
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = 𝟙 _ ⊗≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ ε_ X₂ Y₂ := rfl

/-- The double dual tensor morphism of `C ⊗ K` is pure. -/
theorem doubleDualTensorHom_eq_pure (X Y : ExtendScalars k K C) :
    doubleDualTensorHom X Y = pure (doubleDualTensorHom X.as Y.as) := by
  simp only [doubleDualTensorHom, pairingMate, rightAdjointMate, rightDualTensorIso, rightDualIso,
    coev_tensor, ev_tensor, monoidalComp, MonoidalCoherence.assoc_iso, MonoidalCoherence.refl_iso,
    MonoidalCoherence.whiskerRight_iso, MonoidalCoherence.whiskerLeft_iso,
    MonoidalCoherence.left_iso, MonoidalCoherence.right_iso, MonoidalCoherence.left'_iso,
    MonoidalCoherence.right'_iso, MonoidalCoherence.assoc'_iso, MonoidalCoherence.tensor_right_iso,
    MonoidalCoherence.tensor_right'_iso, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  simp only [coevaluation_def, evaluation_def, associator_hom_def, associator_inv_def,
    leftUnitor_hom_def, leftUnitor_inv_def, rightUnitor_hom_def, rightUnitor_inv_def, id_eq_pure,
    pure_whiskerRight, whiskerLeft_pure, pure_comp, pure_comp_assoc]
  congr 1

instance [PivotalCategory C] : PivotalCategory (ExtendScalars k K C) where
  pivot X := pureIso (pivot X.as)
  pivot_naturality f := by
    induction f using hom_induction with
    | add f g hf hg =>
      rw [Preadditive.add_comp, hf, hg, rightAdjointMate_add, rightAdjointMate_add,
        Preadditive.comp_add]
    | tmul a f =>
      rw [rightAdjointMate_tmul, rightAdjointMate_tmul]
      change (show _ ⟶ _ from a ⊗ₜ[k] f) ≫ pure _ = pure _ ≫ (show _ ⟶ _ from a ⊗ₜ[k] _)
      rw [tmul_comp_pure, pure_comp_tmul, pivot_naturality]
  pivot_tensor X Y := by
    rw [doubleDualTensorHom_eq_pure]
    simp only [pureIso_hom, tensorHom_def', pure_whiskerRight, whiskerLeft_pure, pure_comp]
    exact congrArg _ ((pivot_tensor X.as Y.as).trans (by rw [tensorHom_def]; rfl))

/-- The left trace of `a ⊗ f` in `C ⊗ K` is `a ⊗ Tr^L(f)`. -/
theorem leftTrace_tmul [PivotalCategory C] {X : ExtendScalars k K C} (a : K) (f : X.as ⟶ X.as) :
    leftTrace (show X ⟶ X from a ⊗ₜ[k] f) =
      (show 𝟙_ (ExtendScalars k K C) ⟶ 𝟙_ _ from a ⊗ₜ[k] leftTrace f) := by
  change pure _ ≫ ((show X ⟶ X from a ⊗ₜ[k] f) ≫ pure (pivot X.as).hom) ▷ _ ≫ pure _ = _
  rw [tmul_comp_pure, tmul_whiskerRight]
  simp [pure_def, leftTrace, qtrace]
  rfl

end Rigid

section Braided

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

open MonoidalCategory

open BraidedCategory in
/-- If `C` is braided, so is `C ⊗ K`, with the braiding `1 ⊗ β`. -/
instance : BraidedCategory (ExtendScalars k K C) where
  braiding X Y := pureIso (X := X ⊗ Y) (Y := Y ⊗ X) (β_ X.as Y.as)
  braiding_naturality_right X {Y Z} f := by
    induction f using hom_induction with
    | tmul a g =>
      simp only [pureIso_hom, whiskerLeft_tmul, tmul_whiskerRight, pure_def, tmul_comp_tmul,
        mul_one, one_mul]
      exact congrArg _ (braiding_naturality_right X.as g)
    | add f g hf hg => rw [whiskerLeft_add', Preadditive.add_comp, hf, hg, add_whiskerRight',
        Preadditive.comp_add]
  braiding_naturality_left {X Y} f Z := by
    induction f using hom_induction with
    | tmul a g =>
      simp only [pureIso_hom, whiskerLeft_tmul, tmul_whiskerRight, pure_def, tmul_comp_tmul,
        mul_one, one_mul]
      exact congrArg _ (braiding_naturality_left g Z.as)
    | add f g hf hg => rw [add_whiskerRight', Preadditive.add_comp, hf, hg, whiskerLeft_add',
        Preadditive.comp_add]
  hexagon_forward X Y Z := by
    simp only [pureIso_hom, associator_hom_def, pure_whiskerRight, whiskerLeft_pure, pure_comp]
    exact congrArg _ (hexagon_forward X.as Y.as Z.as)
  hexagon_reverse X Y Z := by
    simp only [pureIso_hom, associator_inv_def, pure_whiskerRight, whiskerLeft_pure, pure_comp]
    exact congrArg _ (hexagon_reverse X.as Y.as Z.as)

theorem braiding_hom_def (X Y : ExtendScalars k K C) :
    (β_ X Y).hom = pure (X := X ⊗ Y) (Y := Y ⊗ X) (β_ X.as Y.as).hom := rfl

end Braided

end ExtendScalars

end TensorCategory
