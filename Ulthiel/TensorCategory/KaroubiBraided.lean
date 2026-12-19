/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.KaroubiMonoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings and monoidal functors on Karoubi envelopes

If `D` is braided, so is `Karoubi D`: the braiding of `(X, p)` and `(Y, q)` is given by the
braiding of `X` and `Y`. A functor `F : A ⥤ B` extends to `karoubiMap F : Karoubi A ⥤ Karoubi B`,
`(X, p) ↦ (F X, F p)`. It is fully faithful if `F` is, monoidal if `F` is, and braided if `F` is.
All coherence conditions are reduced to those of `D`, resp. `F`, with `IsGiven`.

These constructions make the scalar extension of a braided category braided
(`Ulthiel.TensorCategory.ScalarExtensionModular`) and give the braided functor
`Z(C) ⊠ K ⥤ Z(C ⊠ K)` (`Ulthiel.TensorCategory.ScalarExtensionCenter`). They are our own.
-/

@[expose] public noncomputable section

set_option linter.unusedSimpArgs false

open CategoryTheory MonoidalCategory Idempotents BraidedCategory

universe v u

namespace TensorCategory.KaroubiMonoidal

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

section Braided

variable [BraidedCategory D]

/-- The braiding of `Karoubi D` at `(X, p)` and `(Y, q)`. -/
def braidingHom (P Q : Karoubi D) : P ⊗ Q ⟶ Q ⊗ P :=
  ⟨(β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p), by
    simp only [tensorObj_p, Category.assoc]
    rw [braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc, P.idem, Q.idem,
      tensorHom_comp_tensorHom, P.idem, Q.idem]⟩

theorem isGiven_braidingHom (P Q : Karoubi D) : IsGiven (braidingHom P Q) (β_ P.X Q.X).hom := by
  refine ⟨?_, ?_⟩ <;> simp only [braidingHom, tensorObj_p, braiding_naturality]

/-- The inverse braiding of `Karoubi D`. -/
def braidingInv (P Q : Karoubi D) : Q ⊗ P ⟶ P ⊗ Q :=
  ⟨(β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p), by
    simp only [tensorObj_p, Category.assoc]
    rw [braiding_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, P.idem, Q.idem,
      tensorHom_comp_tensorHom, P.idem, Q.idem]⟩

instance : BraidedCategory (Karoubi D) where
  braiding P Q :=
    { hom := braidingHom P Q
      inv := braidingInv P Q
      hom_inv_id := by
        ext
        simp [braidingHom, braidingInv, tensorHom_comp_tensorHom, P.idem, Q.idem]
      inv_hom_id := by
        ext
        simp [braidingHom, braidingInv, tensorHom_comp_tensorHom, P.idem, Q.idem] }
  braiding_naturality_right P {Q R} f :=
    (((isGiven_self f).whiskerLeft P).comp (isGiven_braidingHom P R)).eq
      (by simpa using ((isGiven_braidingHom P Q).comp ((isGiven_self f).whiskerRight P)))
  braiding_naturality_left {P Q} f R :=
    (((isGiven_self f).whiskerRight R).comp (isGiven_braidingHom Q R)).eq
      (by simpa using ((isGiven_braidingHom P R).comp ((isGiven_self f).whiskerLeft R)))
  hexagon_forward P Q R := by
    have hL := ((isGiven_associator_hom P Q R).comp (isGiven_braidingHom P (Q ⊗ R))).comp
      (isGiven_associator_hom Q R P)
    have hR := (((isGiven_braidingHom P Q).whiskerRight R).comp
      (isGiven_associator_hom Q P R)).comp ((isGiven_braidingHom P R).whiskerLeft Q)
    simp only [Category.assoc] at hL hR
    ext
    change ((α_ P Q R).hom ≫ braidingHom P (Q ⊗ R) ≫ (α_ Q R P).hom).f =
      (braidingHom P Q ▷ R ≫ (α_ Q P R).hom ≫ Q ◁ braidingHom P R).f
    rw [hL.1, hR.1]
    exact congrArg _ (hexagon_forward P.X Q.X R.X)
  hexagon_reverse P Q R := by
    have hL := ((isGiven_associator_inv P Q R).comp (isGiven_braidingHom (P ⊗ Q) R)).comp
      (isGiven_associator_inv R P Q)
    have hR := (((isGiven_braidingHom Q R).whiskerLeft P).comp
      (isGiven_associator_inv P R Q)).comp ((isGiven_braidingHom P R).whiskerRight Q)
    simp only [Category.assoc] at hL hR
    ext
    change ((α_ P Q R).inv ≫ braidingHom (P ⊗ Q) R ≫ (α_ R P Q).inv).f =
      (P ◁ braidingHom Q R ≫ (α_ P R Q).inv ≫ braidingHom P R ▷ Q).f
    rw [hL.1, hR.1]
    exact congrArg _ (hexagon_reverse P.X Q.X R.X)

end Braided

section KaroubiMap

variable {A B : Type*} [Category A] [Category B] (F : A ⥤ B)

/-- The extension `Karoubi A ⥤ Karoubi B` of a functor `F : A ⥤ B`. -/
abbrev karoubiMap : Karoubi A ⥤ Karoubi B where
  obj P := ⟨F.obj P.X, F.map P.p, by rw [← F.map_comp, P.idem]⟩
  map {P Q} f := ⟨F.map f.f, by
    change F.map P.p ≫ F.map f.f ≫ F.map Q.p = F.map f.f
    rw [← F.map_comp, ← F.map_comp, f.comm]⟩

@[simp] theorem karoubiMap_obj_X (P : Karoubi A) : ((karoubiMap F).obj P).X = F.obj P.X := rfl
@[simp] theorem karoubiMap_obj_p (P : Karoubi A) : ((karoubiMap F).obj P).p = F.map P.p := rfl
@[simp] theorem karoubiMap_map_f {P Q : Karoubi A} (f : P ⟶ Q) :
    ((karoubiMap F).map f).f = F.map f.f := rfl

/-- The extension of a fully faithful functor is fully faithful. -/
def karoubiMapFullyFaithful (hF : F.FullyFaithful) : (karoubiMap F).FullyFaithful where
  preimage {P Q} g :=
    let φ : F.obj P.X ⟶ F.obj Q.X := g.f
    have hφ : F.map P.p ≫ φ ≫ F.map Q.p = φ := g.comm
    ⟨hF.preimage φ, by
      apply hF.map_injective
      rw [F.map_comp, F.map_comp, hF.map_preimage]
      exact hφ⟩
  map_preimage g := by ext; exact hF.map_preimage g.f
  preimage_map f := by ext; exact hF.preimage_map f.f

variable [MonoidalCategory A] [MonoidalCategory B]

omit [MonoidalCategory A] [MonoidalCategory B] in
theorem isGiven_map {P Q : Karoubi A} {f : P ⟶ Q} {c : P.X ⟶ Q.X} (h : IsGiven f c) :
    IsGiven ((karoubiMap F).map f) (F.map c) :=
  ⟨by rw [karoubiMap_map_f, h.1, F.map_comp],
    by
      change F.map c ≫ F.map Q.p = F.map P.p ≫ F.map c
      rw [← F.map_comp, ← F.map_comp, h.2]⟩

variable [F.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The tensorator of the extension. -/
def karoubiMapμ (P Q : Karoubi A) :
    (karoubiMap F).obj P ⊗ (karoubiMap F).obj Q ⟶ (karoubiMap F).obj (P ⊗ Q) :=
  ⟨(F.map P.p ⊗ₘ F.map Q.p) ≫ μ F P.X Q.X, by
    simp only [tensorObj_p, karoubiMap_obj_p, karoubiMap_obj_X, Category.assoc]
    rw [← μ_natural]
    simp only [tensorHom_comp_tensorHom_assoc, ← F.map_comp, P.idem, Q.idem]⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
theorem isGiven_karoubiMapμ (P Q : Karoubi A) : IsGiven (karoubiMapμ F P Q) (μ F P.X Q.X) :=
  ⟨rfl, (μ_natural F P.p Q.p).symm⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The inverse tensorator of the extension. -/
def karoubiMapδ (P Q : Karoubi A) :
    (karoubiMap F).obj (P ⊗ Q) ⟶ (karoubiMap F).obj P ⊗ (karoubiMap F).obj Q :=
  ⟨δ F P.X Q.X ≫ (F.map P.p ⊗ₘ F.map Q.p), by
    change F.map (P.p ⊗ₘ Q.p) ≫ (δ F P.X Q.X ≫ (F.map P.p ⊗ₘ F.map Q.p)) ≫
      (F.map P.p ⊗ₘ F.map Q.p) = δ F P.X Q.X ≫ (F.map P.p ⊗ₘ F.map Q.p)
    rw [Category.assoc, ← δ_natural_assoc]
    simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, ← F.map_comp, P.idem,
      Q.idem]⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
theorem isGiven_karoubiMapδ (P Q : Karoubi A) : IsGiven (karoubiMapδ F P Q) (δ F P.X Q.X) :=
  ⟨δ_natural F P.p Q.p, by
    change δ F P.X Q.X ≫ (F.map P.p ⊗ₘ F.map Q.p) = F.map (P.p ⊗ₘ Q.p) ≫ δ F P.X Q.X
    exact δ_natural F P.p Q.p⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The unit morphism of the extension. -/
def karoubiMapε : 𝟙_ (Karoubi B) ⟶ (karoubiMap F).obj (𝟙_ (Karoubi A)) :=
  ⟨ε F, by
    change 𝟙 _ ≫ ε F ≫ F.map (𝟙 _) = ε F
    rw [F.map_id, Category.comp_id, Category.id_comp]⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
theorem isGiven_karoubiMapε : IsGiven (karoubiMapε F) (ε F) :=
  ⟨(Category.id_comp _).symm, by
    change ε F ≫ F.map (𝟙 _) = 𝟙 _ ≫ ε F
    rw [F.map_id, Category.comp_id, Category.id_comp]⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The inverse unit morphism of the extension. -/
def karoubiMapη : (karoubiMap F).obj (𝟙_ (Karoubi A)) ⟶ 𝟙_ (Karoubi B) :=
  ⟨η F, by
    change F.map (𝟙 _) ≫ η F ≫ 𝟙 _ = η F
    rw [F.map_id, Category.comp_id, Category.id_comp]⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
theorem isGiven_karoubiMapη : IsGiven (karoubiMapη F) (η F) :=
  ⟨by change η F = F.map (𝟙 _) ≫ η F; rw [F.map_id, Category.id_comp], by
    change η F ≫ 𝟙 _ = F.map (𝟙 _) ≫ η F
    rw [F.map_id, Category.comp_id, Category.id_comp]⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
instance : (karoubiMap F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ⟨karoubiMapε F, karoubiMapη F,
        ((isGiven_karoubiMapε F).comp (isGiven_karoubiMapη F)).eq (by
          rw [Functor.Monoidal.ε_η]; exact isGiven_id _),
        ((isGiven_karoubiMapη F).comp (isGiven_karoubiMapε F)).eq (by
          rw [Functor.Monoidal.η_ε]; exact isGiven_id _)⟩
      μIso := fun P Q => ⟨karoubiMapμ F P Q, karoubiMapδ F P Q,
        ((isGiven_karoubiMapμ F P Q).comp (isGiven_karoubiMapδ F P Q)).eq (by
          rw [Functor.Monoidal.μ_δ]; exact isGiven_id _),
        ((isGiven_karoubiMapδ F P Q).comp (isGiven_karoubiMapμ F P Q)).eq (by
          rw [Functor.Monoidal.δ_μ]; exact isGiven_id _)⟩
      μIso_hom_natural_left := fun {P Q} f R => by
        refine (((isGiven_map F (isGiven_self f)).whiskerRight _).comp
          (isGiven_karoubiMapμ F Q R)).eq ?_
        rw [μ_natural_left]
        exact (isGiven_karoubiMapμ F P R).comp (isGiven_map F ((isGiven_self f).whiskerRight R))
      μIso_hom_natural_right := fun {P Q} R f => by
        refine (((isGiven_map F (isGiven_self f)).whiskerLeft _).comp
          (isGiven_karoubiMapμ F R Q)).eq ?_
        rw [μ_natural_right]
        exact (isGiven_karoubiMapμ F R P).comp (isGiven_map F ((isGiven_self f).whiskerLeft R))
      associativity := fun P Q R => by
        refine (((isGiven_karoubiMapμ F P Q).whiskerRight _).comp ((isGiven_karoubiMapμ F _ R).comp
          (isGiven_map F (isGiven_associator_hom P Q R)))).eq ?_
        simp only [karoubiMap_obj_X, tensorObj_X]
        rw [Functor.LaxMonoidal.associativity]
        exact (isGiven_associator_hom _ _ _).comp (((isGiven_karoubiMapμ F Q R).whiskerLeft _).comp
          (isGiven_karoubiMapμ F P _))
      left_unitality := fun P => by
        refine (isGiven_leftUnitor_hom _).eq ?_
        rw [Functor.LaxMonoidal.left_unitality]
        exact ((isGiven_karoubiMapε F).whiskerRight _).comp ((isGiven_karoubiMapμ F _ P).comp
          (isGiven_map F (isGiven_leftUnitor_hom P)))
      right_unitality := fun P => by
        refine (isGiven_rightUnitor_hom _).eq ?_
        rw [Functor.LaxMonoidal.right_unitality]
        exact ((isGiven_karoubiMapε F).whiskerLeft _).comp ((isGiven_karoubiMapμ F P _).comp
          (isGiven_map F (isGiven_rightUnitor_hom P))) }

end KaroubiMap

section KaroubiMapBraided

variable {A B : Type*} [Category A] [Category B] (F : A ⥤ B) [MonoidalCategory A]
  [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B] [F.Braided]

open Functor.LaxMonoidal in
instance : (karoubiMap F).Braided where
  braided P Q := by
    refine ((isGiven_karoubiMapμ F P Q).comp (isGiven_map F (isGiven_braidingHom P Q))).eq ?_
    rw [Functor.map_braiding F P.X Q.X, Functor.Monoidal.μ_δ_assoc]
    exact (isGiven_braidingHom _ _).comp (isGiven_karoubiMapμ F Q P)

end KaroubiMapBraided

end TensorCategory.KaroubiMonoidal
