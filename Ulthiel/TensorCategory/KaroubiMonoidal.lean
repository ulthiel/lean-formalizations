/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# The Karoubi envelope of a monoidal category

Let `C` be a monoidal category. Its Karoubi envelope `Karoubi C` (Mathlib) has as objects pairs
`(X, p)` of an object and an idempotent. It is again monoidal: `(X, p) ⊗ (Y, q) = (X ⊗ Y, p ⊗ q)`,
the unit is `(𝟙, id)`, and the associators and unitors are those of `C` composed with the
idempotents. If `C` is linear, so is `Karoubi C`, compatibly with the tensor product. If `C` is
rigid, so is `Karoubi C`: the right dual of `(X, p)` is `(X*, p*)` with the mate `p*` of `p`, and
similarly for left duals.

The coherence axioms are reduced to those of `C`: every structure morphism of `Karoubi C` is
given by the corresponding morphism of `C` composed with the idempotent of its source
(`IsGiven`), and this is stable under composition and whiskering.

The Karoubi envelope is needed for the scalar extension `C ⊠ K = Karoubi (C ⊗ K)` of a linear
monoidal category [MT, Section 5.1], see `Ulthiel.TensorCategory.ScalarExtensionFusion`. The
constructions and proofs are our own.

## Main definitions

* `TensorCategory.KaroubiMonoidal.exactPairing`: an exact pairing of `C` with compatible
  idempotents gives an exact pairing in `Karoubi C`.

## Reference

* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Idempotents

universe w v u

namespace TensorCategory.KaroubiMonoidal

variable {C : Type u} [Category.{v} C]

section Linear

variable (R : Type w) [Semiring R] [Preadditive C] [Linear R C]

instance (P Q : Karoubi C) : SMul R (P ⟶ Q) where
  smul c f := ⟨c • f.f, by simp⟩

@[simp]
theorem smul_f {P Q : Karoubi C} (c : R) (f : P ⟶ Q) : (c • f).f = c • f.f := rfl

instance (P Q : Karoubi C) : Module R (P ⟶ Q) :=
  Function.Injective.module R (Karoubi.inclusionHom P Q) (fun _ _ h => Karoubi.hom_ext _ _ h)
    (fun _ _ => rfl)

instance : Linear R (Karoubi C) where
  smul_comp _ _ _ c f g := Karoubi.hom_ext _ _ (by simp)
  comp_smul _ _ _ f c g := Karoubi.hom_ext _ _ (by simp)

end Linear

section Monoidal

variable [MonoidalCategory C]

instance : MonoidalCategoryStruct (Karoubi C) where
  tensorObj P Q := ⟨P.X ⊗ Q.X, P.p ⊗ₘ Q.p, by rw [tensorHom_comp_tensorHom, P.idem, Q.idem]⟩
  whiskerLeft P _ _ f := ⟨P.p ⊗ₘ f.f, by simp [P.idem]⟩
  whiskerRight f Q := ⟨f.f ⊗ₘ Q.p, by simp [Q.idem]⟩
  tensorHom f g := ⟨f.f ⊗ₘ g.f, by simp⟩
  tensorUnit := ⟨𝟙_ C, 𝟙 _, by simp⟩
  associator P Q R :=
    { hom := ⟨((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom, by
        simp only [Category.assoc, ← associator_naturality, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom, P.idem, Q.idem, R.idem]⟩
      inv := ⟨(P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv, by
        simp only [Category.assoc, ← associator_inv_naturality, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom, P.idem, Q.idem, R.idem]⟩
      hom_inv_id := by
        ext
        simp only [Karoubi.comp_f, Category.assoc, Karoubi.id_f]
        simp only [← associator_naturality_assoc, Iso.hom_inv_id, Category.comp_id,
          tensorHom_comp_tensorHom, P.idem, Q.idem, R.idem]
      inv_hom_id := by
        ext
        simp only [Karoubi.comp_f, Category.assoc, Karoubi.id_f]
        simp only [← associator_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
          tensorHom_comp_tensorHom, P.idem, Q.idem, R.idem] }
  leftUnitor P :=
    { hom := ⟨(𝟙 _ ⊗ₘ P.p) ≫ (λ_ P.X).hom, by simp⟩
      inv := ⟨(λ_ P.X).inv ≫ (𝟙 _ ⊗ₘ P.p), by simp⟩
      hom_inv_id := by ext; simp
      inv_hom_id := by ext; simp [P.idem] }
  rightUnitor P :=
    { hom := ⟨(P.p ⊗ₘ 𝟙 _) ≫ (ρ_ P.X).hom, by simp⟩
      inv := ⟨(ρ_ P.X).inv ≫ (P.p ⊗ₘ 𝟙 _), by simp⟩
      hom_inv_id := by ext; simp
      inv_hom_id := by ext; simp [P.idem] }

@[simp] theorem tensorObj_X (P Q : Karoubi C) : (P ⊗ Q).X = P.X ⊗ Q.X := rfl
@[simp] theorem tensorObj_p (P Q : Karoubi C) : (P ⊗ Q).p = P.p ⊗ₘ Q.p := rfl
@[simp] theorem tensorUnit_X : (𝟙_ (Karoubi C)).X = 𝟙_ C := rfl
@[simp] theorem tensorUnit_p : (𝟙_ (Karoubi C)).p = 𝟙 (𝟙_ C) := rfl
@[simp] theorem whiskerLeft_f (P : Karoubi C) {Q R : Karoubi C} (f : Q ⟶ R) :
    (P ◁ f).f = P.p ⊗ₘ f.f := rfl
@[simp] theorem whiskerRight_f {P Q : Karoubi C} (f : P ⟶ Q) (R : Karoubi C) :
    (f ▷ R).f = f.f ⊗ₘ R.p := rfl
@[simp] theorem tensorHom_f {P Q R S : Karoubi C} (f : P ⟶ Q) (g : R ⟶ S) :
    (f ⊗ₘ g).f = f.f ⊗ₘ g.f := rfl
@[simp] theorem associator_hom_f (P Q R : Karoubi C) :
    (α_ P Q R).hom.f = ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom := rfl
@[simp] theorem associator_inv_f (P Q R : Karoubi C) :
    (α_ P Q R).inv.f = (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫ (α_ P.X Q.X R.X).inv := rfl
@[simp] theorem leftUnitor_hom_f (P : Karoubi C) :
    (λ_ P).hom.f = (𝟙 _ ⊗ₘ P.p) ≫ (λ_ P.X).hom := rfl
@[simp] theorem leftUnitor_inv_f (P : Karoubi C) :
    (λ_ P).inv.f = (λ_ P.X).inv ≫ (𝟙 _ ⊗ₘ P.p) := rfl
@[simp] theorem rightUnitor_hom_f (P : Karoubi C) :
    (ρ_ P).hom.f = (P.p ⊗ₘ 𝟙 _) ≫ (ρ_ P.X).hom := rfl
@[simp] theorem rightUnitor_inv_f (P : Karoubi C) :
    (ρ_ P).inv.f = (ρ_ P.X).inv ≫ (P.p ⊗ₘ 𝟙 _) := rfl

/-- A morphism of `Karoubi C` given by a morphism `c` of `C` that commutes with the idempotents. -/
def IsGiven {P Q : Karoubi C} (f : P ⟶ Q) (c : P.X ⟶ Q.X) : Prop :=
  f.f = P.p ≫ c ∧ c ≫ Q.p = P.p ≫ c

omit [MonoidalCategory C] in
theorem IsGiven.comp {P Q R : Karoubi C} {f : P ⟶ Q} {g : Q ⟶ R} {c : P.X ⟶ Q.X}
    {d : Q.X ⟶ R.X} (hf : IsGiven f c) (hg : IsGiven g d) : IsGiven (f ≫ g) (c ≫ d) := by
  refine ⟨?_, ?_⟩
  · rw [Karoubi.comp_f, hf.1, hg.1, Category.assoc, reassoc_of% hf.2, ← Category.assoc P.p,
      P.idem]
  · rw [Category.assoc, hg.2, reassoc_of% hf.2]

omit [MonoidalCategory C] in
/-- Every morphism of `Karoubi C` is given by its underlying morphism. -/
theorem isGiven_self {P Q : Karoubi C} (f : P ⟶ Q) : IsGiven f f.f :=
  ⟨(Karoubi.p_comp f).symm, by rw [Karoubi.comp_p, Karoubi.p_comp]⟩

omit [MonoidalCategory C] in
/-- If the target idempotent is the identity, a morphism is equal to any morphism it is given by. -/
theorem IsGiven.eq_of_unit {P : Karoubi C} {Q : Karoubi C} (hQ : Q.p = 𝟙 _) {f : P ⟶ Q}
    {c : P.X ⟶ Q.X} (h : IsGiven f c) : f.f = c := by
  rw [h.1, ← h.2, hQ, Category.comp_id]

omit [MonoidalCategory C] in
/-- Two morphisms given by the same morphism of the underlying category are equal. -/
theorem IsGiven.eq {P Q : Karoubi C} {f g : P ⟶ Q} {c : P.X ⟶ Q.X} (hf : IsGiven f c)
    (hg : IsGiven g c) : f = g := Karoubi.hom_ext _ _ (hf.1.trans hg.1.symm)

omit [MonoidalCategory C] in
/-- The identity of `(X, p)` is given by the identity of `X`. -/
theorem isGiven_id (P : Karoubi C) : IsGiven (𝟙 P) (𝟙 P.X) :=
  ⟨by rw [Category.comp_id]; rfl, by rw [Category.id_comp, Category.comp_id]⟩

theorem isGiven_associator_hom (P Q R : Karoubi C) :
    IsGiven (α_ P Q R).hom (α_ P.X Q.X R.X).hom :=
  ⟨rfl, (associator_naturality _ _ _).symm⟩

theorem isGiven_associator_inv (P Q R : Karoubi C) :
    IsGiven (α_ P Q R).inv (α_ P.X Q.X R.X).inv :=
  ⟨rfl, (associator_inv_naturality _ _ _).symm⟩

theorem isGiven_leftUnitor_hom (P : Karoubi C) : IsGiven (λ_ P).hom (λ_ P.X).hom :=
  ⟨rfl, by simp⟩

theorem isGiven_rightUnitor_hom (P : Karoubi C) : IsGiven (ρ_ P).hom (ρ_ P.X).hom :=
  ⟨rfl, by simp⟩

theorem IsGiven.whiskerLeft (P : Karoubi C) {Q R : Karoubi C} {f : Q ⟶ R} {c : Q.X ⟶ R.X}
    (hf : IsGiven f c) : IsGiven (P ◁ f) (P.X ◁ c) := by
  refine ⟨?_, ?_⟩
  · rw [whiskerLeft_f, hf.1, tensorObj_p, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id]
  · rw [tensorObj_p, tensorObj_p, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, hf.2, Category.id_comp, Category.comp_id]

theorem IsGiven.whiskerRight {P Q : Karoubi C} {f : P ⟶ Q} {c : P.X ⟶ Q.X} (hf : IsGiven f c)
    (R : Karoubi C) : IsGiven (f ▷ R) (c ▷ R.X) := by
  refine ⟨?_, ?_⟩
  · rw [whiskerRight_f, hf.1, tensorObj_p, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id]
  · rw [tensorObj_p, tensorObj_p, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, hf.2, Category.id_comp, Category.comp_id]

instance : MonoidalCategory (Karoubi C) where
  tensorHom_def f g := by ext; simp
  id_tensorHom_id P Q := by ext; rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by ext; simp
  whiskerLeft_id P Q := by ext; rfl
  id_whiskerRight P Q := by ext; rfl
  associator_naturality f₁ f₂ f₃ := by
    ext
    simp only [Karoubi.comp_f, tensorHom_f, associator_hom_f, ← Category.assoc,
      tensorHom_comp_tensorHom, Karoubi.comp_p]
    rw [associator_naturality, Category.assoc, ← associator_naturality, ← Category.assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Karoubi.p_comp, Karoubi.p_comp,
      Karoubi.p_comp]
  leftUnitor_naturality f := by
    ext
    simp only [Karoubi.comp_f, whiskerLeft_f, leftUnitor_hom_f, tensorUnit_p, ← Category.assoc,
      tensorHom_comp_tensorHom]
    simp
  rightUnitor_naturality f := by
    ext
    simp only [Karoubi.comp_f, whiskerRight_f, rightUnitor_hom_f, tensorUnit_p, ← Category.assoc,
      tensorHom_comp_tensorHom]
    simp
  pentagon P Q R S := by
    ext
    rw [(((isGiven_associator_hom P Q R).whiskerRight S).comp ((isGiven_associator_hom P _ S).comp
        ((isGiven_associator_hom Q R S).whiskerLeft P))).1,
      ((isGiven_associator_hom _ R S).comp (isGiven_associator_hom P Q _)).1]
    exact congrArg _ (pentagon _ _ _ _)
  triangle P Q := by
    ext
    rw [((isGiven_associator_hom P _ Q).comp ((isGiven_leftUnitor_hom Q).whiskerLeft P)).1,
      ((isGiven_rightUnitor_hom P).whiskerRight Q).1]
    exact congrArg _ (triangle _ _)

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

instance : MonoidalPreadditive (Karoubi C) where
  whiskerLeft_zero := by intros; ext; simp
  zero_whiskerRight := by intros; ext; simp
  whiskerLeft_add := by intros; ext; simp [MonoidalPreadditive.tensor_add]
  add_whiskerRight := by intros; ext; simp [MonoidalPreadditive.add_tensor]

variable (R : Type w) [CommSemiring R] [Linear R C] [MonoidalLinear R C]

instance : MonoidalLinear R (Karoubi C) where
  whiskerLeft_smul := by
    intros; ext; simp only [smul_f, whiskerLeft_f, tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]
  smul_whiskerRight := by
    intros; ext; simp only [smul_f, whiskerRight_f, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp]

end Linear

section Pairing

variable {X Y : C} [ExactPairing X Y] {p : X ⟶ X} {q : Y ⟶ Y}

theorem pairing_zigzag₁ (hq : q ≫ q = q) :
    q ▷ 𝟙_ C ≫ Y ◁ (η_ X Y ≫ X ◁ q) ≫ (α_ Y X Y).inv ≫ (q ▷ X ≫ ε_ X Y) ▷ Y =
      q ▷ 𝟙_ C ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc, hq,
    reassoc_of% (ExactPairing.coevaluation_evaluation X Y), ← leftUnitor_inv_naturality,
    ← rightUnitor_naturality_assoc, ← comp_whiskerRight_assoc, hq]

theorem pairing_zigzag₂ (hp : p ≫ p = p) :
    𝟙_ C ◁ p ≫ (η_ X Y ≫ p ▷ Y) ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (Y ◁ p ≫ ε_ X Y) =
      𝟙_ C ◁ p ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hp,
    reassoc_of% (ExactPairing.evaluation_coevaluation X Y), ← rightUnitor_inv_naturality,
    ← leftUnitor_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp]

end Pairing

theorem isGiven_leftUnitor_inv (P : Karoubi C) : IsGiven (λ_ P).inv (λ_ P.X).inv :=
  ⟨by simp, by simp⟩

theorem isGiven_rightUnitor_inv (P : Karoubi C) : IsGiven (ρ_ P).inv (ρ_ P.X).inv :=
  ⟨by simp, by simp⟩

/-- An exact pairing of `C` together with compatible idempotents gives an exact pairing in
`Karoubi C`. -/
@[instance_reducible]
def exactPairing (P Q : Karoubi C) [ExactPairing P.X Q.X]
    (hη : η_ P.X Q.X ≫ P.X ◁ Q.p = η_ P.X Q.X ≫ P.p ▷ Q.X)
    (hε : Q.p ▷ P.X ≫ ε_ P.X Q.X = Q.X ◁ P.p ≫ ε_ P.X Q.X) : ExactPairing P Q := by
  have hcη : (η_ P.X Q.X ≫ P.p ▷ Q.X) ≫ (P.p ⊗ₘ Q.p) = η_ P.X Q.X ≫ P.p ▷ Q.X := by
    simp only [tensorHom_def, Category.assoc]
    rw [← comp_whiskerRight_assoc, P.idem, ← whisker_exchange, ← Category.assoc, hη, Category.assoc,
      ← comp_whiskerRight, P.idem]
  have hcε : (Q.p ⊗ₘ P.p) ≫ Q.X ◁ P.p ≫ ε_ P.X Q.X = Q.X ◁ P.p ≫ ε_ P.X Q.X := by
    rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, P.idem, ← hε,
      ← comp_whiskerRight_assoc, Q.idem]
  let coev : 𝟙_ (Karoubi C) ⟶ P ⊗ Q := ⟨η_ P.X Q.X ≫ P.p ▷ Q.X, by simpa using hcη⟩
  let ev : Q ⊗ P ⟶ 𝟙_ (Karoubi C) := ⟨Q.X ◁ P.p ≫ ε_ P.X Q.X, by simpa using hcε⟩
  have gη : IsGiven coev (η_ P.X Q.X ≫ P.p ▷ Q.X) := ⟨by simp [coev], by simpa using hcη⟩
  have gε : IsGiven ev (Q.X ◁ P.p ≫ ε_ P.X Q.X) := ⟨hcε.symm, by simpa using hcε.symm⟩
  exact
    { coevaluation' := coev
      evaluation' := ev
      coevaluation_evaluation' := by
        ext
        rw [((gη.whiskerLeft Q).comp ((isGiven_associator_inv Q P Q).comp
            (gε.whiskerRight Q))).1, ((isGiven_rightUnitor_hom Q).comp (isGiven_leftUnitor_inv Q)).1]
        rw [← hη, ← hε]
        have h := pairing_zigzag₁ (X := P.X) Q.idem
        rw [← tensorHom_id] at h
        exact h
      evaluation_coevaluation' := by
        ext
        rw [((gη.whiskerRight P).comp ((isGiven_associator_hom P Q P).comp
            (gε.whiskerLeft P))).1, ((isGiven_leftUnitor_hom P).comp (isGiven_rightUnitor_inv P)).1]
        have h := pairing_zigzag₂ (Y := Q.X) P.idem
        rw [← id_tensorHom] at h
        exact h }

section Rigid

/-- The right dual of an object of `Karoubi C`. -/
abbrev rightDualObj [RightRigidCategory C] (P : Karoubi C) : Karoubi C :=
  ⟨P.Xᘁ, rightAdjointMate P.p, by rw [← comp_rightAdjointMate, P.idem]⟩

instance [RightRigidCategory C] (P : Karoubi C) : HasRightDual P where
  rightDual := rightDualObj P
  exact := exactPairing P (rightDualObj P) (coevaluation_comp_rightAdjointMate P.p)
    (rightAdjointMate_comp_evaluation P.p)

instance [RightRigidCategory C] : RightRigidCategory (Karoubi C) where

/-- The left dual of an object of `Karoubi C`. -/
abbrev leftDualObj [LeftRigidCategory C] (P : Karoubi C) : Karoubi C :=
  ⟨ᘁP.X, leftAdjointMate P.p, by rw [← comp_leftAdjointMate, P.idem]⟩

instance [LeftRigidCategory C] (P : Karoubi C) : HasLeftDual P where
  leftDual := leftDualObj P
  exact := exactPairing (leftDualObj P) P (coevaluation_comp_leftAdjointMate P.p).symm
    (leftAdjointMate_comp_evaluation P.p).symm

instance [LeftRigidCategory C] : LeftRigidCategory (Karoubi C) where

instance [RigidCategory C] : RigidCategory (Karoubi C) where

end Rigid

end Monoidal

end TensorCategory.KaroubiMonoidal
