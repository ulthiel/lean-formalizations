/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.KaroubiBraided
public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The center of the Karoubi envelope

Let `D` be a monoidal category. A half-braiding `γ` of an object `X` of `D` extends to the Karoubi
envelope: at `(Y, p)` it is `γ_Y` followed by `p ⊗ X` (`halfBraiding`). This gives a functor
`Z(D) ⥤ Z(Karoubi D)` (`centerToKaroubi`), which is fully faithful. More generally, for a central
idempotent `e` of a central object `(X, γ)`, the object `(X, e)` of `Karoubi D` inherits a
half-braiding (`cHalfBraiding`); this gives a fully faithful braided monoidal functor
`Karoubi (Z(D)) ⥤ Z(Karoubi D)` (`centerKaroubiExt`).

The extended half-braiding at `(Y, p)` is given by `γ_Y` in the sense of `IsGiven`, so its
coherence follows from that of `γ`.

The functor `Karoubi (Z(D)) ⥤ Z(Karoubi D)` is one step of the comparison of `Z(C) ⊠ K` with
`Z(C ⊠ K)` in `Ulthiel.TensorCategory.ScalarExtensionCenter`. The constructions and proofs are our
own.
-/

@[expose] public noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open CategoryTheory MonoidalCategory Idempotents BraidedCategory

universe v u

namespace TensorCategory.KaroubiMonoidal

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

section

variable {X : D} (γ : HalfBraiding X)

/-- The half-braiding of `X` at an object `(Y, p)` of `Karoubi D`. -/
def halfBraidingHom (P : Karoubi D) : (toKaroubi D).obj X ⊗ P ⟶ P ⊗ (toKaroubi D).obj X :=
  ⟨(γ.β P.X).hom ≫ P.p ▷ X, by
    simp only [tensorObj_p, toKaroubi_obj_p, toKaroubi_obj_X, id_tensorHom, tensorHom_id,
      Category.assoc]
    rw [← comp_whiskerRight, P.idem, γ.naturality_assoc,
      ← comp_whiskerRight, P.idem]⟩

theorem inv_naturality {U U' : D} (g : U ⟶ U') :
    g ▷ X ≫ (γ.β U').inv = (γ.β U).inv ≫ X ◁ g := by
  rw [Iso.comp_inv_eq, Category.assoc, γ.naturality, Iso.inv_hom_id_assoc]

/-- The inverse half-braiding of `X` at an object of `Karoubi D`. -/
def halfBraidingInv (P : Karoubi D) : P ⊗ (toKaroubi D).obj X ⟶ (toKaroubi D).obj X ⊗ P :=
  ⟨(γ.β P.X).inv ≫ X ◁ P.p, by
    simp only [tensorObj_p, toKaroubi_obj_p, toKaroubi_obj_X, id_tensorHom, tensorHom_id,
      Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, P.idem, reassoc_of% (inv_naturality γ P.p),
      ← MonoidalCategory.whiskerLeft_comp, P.idem]⟩

@[simp] theorem halfBraidingHom_f (P : Karoubi D) :
    (halfBraidingHom γ P).f = (γ.β P.X).hom ≫ P.p ▷ X := rfl

@[simp] theorem halfBraidingInv_f (P : Karoubi D) :
    (halfBraidingInv γ P).f = (γ.β P.X).inv ≫ X ◁ P.p := rfl

/-- The half-braiding of `X` at `(Y, p)` is given by the half-braiding at `Y`. -/
theorem isGiven_halfBraidingHom (P : Karoubi D) : IsGiven (halfBraidingHom γ P) (γ.β P.X).hom := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [halfBraidingHom_f, tensorObj_p, toKaroubi_obj_p, toKaroubi_obj_X, id_tensorHom,
      tensorHom_id]
    rw [γ.naturality]

/-- The half-braiding of `X` at an object of `Karoubi D`, as an isomorphism. -/
def halfBraidingIso (P : Karoubi D) : (toKaroubi D).obj X ⊗ P ≅ P ⊗ (toKaroubi D).obj X where
  hom := halfBraidingHom γ P
  inv := halfBraidingInv γ P
  hom_inv_id := by
    ext
    simp only [Karoubi.comp_f, halfBraidingHom_f, halfBraidingInv_f, Karoubi.id_f, tensorObj_p,
      toKaroubi_obj_p, toKaroubi_obj_X, id_tensorHom, Category.assoc]
    rw [reassoc_of% (inv_naturality γ P.p), Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
      P.idem]
  inv_hom_id := by
    ext
    simp only [Karoubi.comp_f, halfBraidingHom_f, halfBraidingInv_f, Karoubi.id_f, tensorObj_p,
      toKaroubi_obj_p, toKaroubi_obj_X, tensorHom_id, Category.assoc]
    rw [γ.naturality_assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, P.idem]

/-- The half-braiding of `X`, extended to `Karoubi D`. -/
def halfBraiding : HalfBraiding ((toKaroubi D).obj X) where
  β := halfBraidingIso γ
  monoidal P Q := by
    ext
    change (halfBraidingHom γ (P ⊗ Q)).f = ((α_ _ P Q).inv ≫ halfBraidingHom γ P ▷ Q ≫
      (α_ P _ Q).hom ≫ P ◁ halfBraidingHom γ Q ≫ (α_ P Q _).inv).f
    rw [(isGiven_halfBraidingHom γ (P ⊗ Q)).1, ((isGiven_associator_inv _ _ _).comp
      (((isGiven_halfBraidingHom γ P).whiskerRight Q).comp ((isGiven_associator_hom _ _ _).comp
      (((isGiven_halfBraidingHom γ Q).whiskerLeft P).comp (isGiven_associator_inv _ _ _))))).1]
    exact congrArg _ (γ.monoidal P.X Q.X)
  naturality {P Q} f := by
    ext
    simp only [halfBraidingIso, Karoubi.comp_f, halfBraidingHom_f, whiskerLeft_f, whiskerRight_f,
      toKaroubi_obj_p, toKaroubi_obj_X, id_tensorHom, tensorHom_id]
    rw [γ.naturality_assoc, ← comp_whiskerRight, Karoubi.comp_p, Category.assoc,
      ← comp_whiskerRight, Karoubi.p_comp]

end

@[simp] theorem halfBraiding_β_hom_f {X : D} (γ : HalfBraiding X) (P : Karoubi D) :
    ((halfBraiding γ).β P).hom.f = (γ.β P.X).hom ≫ P.p ▷ X := rfl

variable (D) in
/-- The functor `Z(D) ⥤ Z(Karoubi D)`. -/
def centerToKaroubi : Center D ⥤ Center (Karoubi D) where
  obj X := ⟨(toKaroubi D).obj X.1, halfBraiding X.2⟩
  map {X Y} f :=
    { f := (toKaroubi D).map f.f
      comm := fun P => by
        ext
        simp only [Karoubi.comp_f, whiskerRight_f, whiskerLeft_f, halfBraiding_β_hom_f,
          toKaroubi_map_f]
        change (f.f ⊗ₘ P.p) ≫ (Y.2.β P.X).hom ≫ P.p ▷ Y.1 =
          ((X.2.β P.X).hom ≫ P.p ▷ X.1) ≫ (P.p ⊗ₘ f.f)
        rw [tensorHom_def, Category.assoc, Y.2.naturality_assoc, ← comp_whiskerRight, P.idem,
          reassoc_of% (f.comm P.X), whisker_exchange, tensorHom_def, Category.assoc,
          ← comp_whiskerRight_assoc, P.idem] }
  map_id X := by ext; rfl
  map_comp f g := by ext; rfl

@[simp] theorem centerToKaroubi_map_f_f {X Y : Center D} (f : X ⟶ Y) :
    ((centerToKaroubi D).map f).f.f = f.f := rfl

/-- `Z(D) ⥤ Z(Karoubi D)` is fully faithful. -/
def centerToKaroubiFullyFaithful : (centerToKaroubi D).FullyFaithful where
  preimage {X Y} g :=
    { f := g.f.f
      comm := fun U => by
        let φ : X.1 ⟶ Y.1 := g.f.f
        have h : (φ ⊗ₘ 𝟙 U) ≫ (Y.2.β U).hom ≫ 𝟙 U ▷ Y.1 =
            ((X.2.β U).hom ≫ 𝟙 U ▷ X.1) ≫ (𝟙 U ⊗ₘ φ) :=
          congrArg Karoubi.Hom.f (g.comm ((toKaroubi D).obj U))
        change φ ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ φ
        simpa using h }
  map_preimage g := by ext; rfl
  preimage_map f := by ext; rfl

section CenterKaroubi

/-- The underlying object of a central object. -/
def cX (A : Karoubi (Center D)) : D := A.X.1

/-- The half-braiding of a central object. -/
def cγ (A : Karoubi (Center D)) : HalfBraiding (cX A) := A.X.2

/-- The underlying idempotent. -/
def ce (A : Karoubi (Center D)) : cX A ⟶ cX A := A.p.f

theorem p_comm (A : Karoubi (Center D)) (U : D) :
    ce A ▷ U ≫ ((cγ A).β U).hom = ((cγ A).β U).hom ≫ U ◁ ce A := A.p.comm U

theorem idem_f (A : Karoubi (Center D)) : ce A ≫ ce A = ce A := by
  change A.p.f ≫ A.p.f = A.p.f
  rw [← Center.comp_f, A.idem]

/-- The object `(X, e)` of `Karoubi D` for an idempotent `e` of a central object `X`. -/
abbrev centerKaroubiObj (A : Karoubi (Center D)) : Karoubi D := ⟨cX A, ce A, idem_f A⟩

@[simp] theorem centerKaroubiObj_X (A : Karoubi (Center D)) : (centerKaroubiObj A).X = cX A := rfl
@[simp] theorem centerKaroubiObj_p (A : Karoubi (Center D)) : (centerKaroubiObj A).p = ce A := rfl

theorem tensor_comm (A : Karoubi (Center D)) (P : Karoubi D) :
    (ce A ⊗ₘ P.p) ≫ ((cγ A).β P.X).hom = ((cγ A).β P.X).hom ≫ (P.p ⊗ₘ ce A) := by
  rw [tensorHom_def, Category.assoc, (cγ A).naturality, ← Category.assoc, p_comm, Category.assoc,
    ← tensorHom_def']

/-- The half-braiding of `(X, e)` at `(Y, q)`. -/
def cHom (A : Karoubi (Center D)) (P : Karoubi D) :
    centerKaroubiObj A ⊗ P ⟶ P ⊗ centerKaroubiObj A :=
  ⟨((cγ A).β P.X).hom ≫ (P.p ⊗ₘ ce A), by
    change (ce A ⊗ₘ P.p) ≫ (((cγ A).β P.X).hom ≫ (P.p ⊗ₘ ce A)) ≫ (P.p ⊗ₘ ce A) = _
    rw [Category.assoc, reassoc_of% (tensor_comm A P)]
    simp only [tensorHom_comp_tensorHom, P.idem, idem_f]⟩

theorem isGiven_cHom (A : Karoubi (Center D)) (P : Karoubi D) :
    IsGiven (cHom A P) ((cγ A).β P.X).hom :=
  ⟨(tensor_comm A P).symm, (tensor_comm A P).symm⟩

/-- The inverse half-braiding of `(X, e)` at `(Y, q)`. -/
def cInv (A : Karoubi (Center D)) (P : Karoubi D) :
    P ⊗ centerKaroubiObj A ⟶ centerKaroubiObj A ⊗ P :=
  ⟨((cγ A).β P.X).inv ≫ (ce A ⊗ₘ P.p), by
    have h : (P.p ⊗ₘ ce A) ≫ ((cγ A).β P.X).inv = ((cγ A).β P.X).inv ≫ (ce A ⊗ₘ P.p) := by
      rw [Iso.comp_inv_eq, Category.assoc, tensor_comm, Iso.inv_hom_id_assoc]
    change (P.p ⊗ₘ ce A) ≫ (((cγ A).β P.X).inv ≫ (ce A ⊗ₘ P.p)) ≫ (ce A ⊗ₘ P.p) = _
    rw [Category.assoc, reassoc_of% h]
    simp only [tensorHom_comp_tensorHom, P.idem, idem_f]⟩

/-- The half-braiding of `(X, e)` in `Karoubi D`. -/
def cHalfBraiding (A : Karoubi (Center D)) : HalfBraiding (centerKaroubiObj A) where
  β P :=
    { hom := cHom A P
      inv := cInv A P
      hom_inv_id := by
        ext
        change (((cγ A).β P.X).hom ≫ (P.p ⊗ₘ ce A)) ≫ ((cγ A).β P.X).inv ≫ (ce A ⊗ₘ P.p) =
          ce A ⊗ₘ P.p
        rw [Category.assoc, ← reassoc_of% (tensor_comm A P), Iso.hom_inv_id_assoc,
          tensorHom_comp_tensorHom, idem_f, P.idem]
      inv_hom_id := by
        ext
        change (((cγ A).β P.X).inv ≫ (ce A ⊗ₘ P.p)) ≫ ((cγ A).β P.X).hom ≫ (P.p ⊗ₘ ce A) =
          P.p ⊗ₘ ce A
        rw [Category.assoc, reassoc_of% (tensor_comm A P), Iso.inv_hom_id_assoc,
          tensorHom_comp_tensorHom, idem_f, P.idem] }
  monoidal P Q := by
    ext
    change (cHom A (P ⊗ Q)).f = ((α_ _ P Q).inv ≫ cHom A P ▷ Q ≫
      (α_ P _ Q).hom ≫ P ◁ cHom A Q ≫ (α_ P Q _).inv).f
    rw [(isGiven_cHom A (P ⊗ Q)).1, ((isGiven_associator_inv _ _ _).comp
      (((isGiven_cHom A P).whiskerRight Q).comp ((isGiven_associator_hom _ _ _).comp
      (((isGiven_cHom A Q).whiskerLeft P).comp (isGiven_associator_inv _ _ _))))).1]
    exact congrArg _ ((cγ A).monoidal P.X Q.X)
  naturality {P Q} f := by
    have h1 := ((isGiven_self f).whiskerLeft (centerKaroubiObj A)).comp (isGiven_cHom A Q)
    have h2 := (isGiven_cHom A P).comp ((isGiven_self f).whiskerRight (centerKaroubiObj A))
    exact h1.eq (by rw [show _ ◁ f.f ≫ ((cγ A).β Q.X).hom = ((cγ A).β P.X).hom ≫ f.f ▷ _ from
      (cγ A).naturality f.f]; exact h2)

/-- The underlying morphism of a morphism of `Karoubi (Z(D))`. -/
def cf {A B : Karoubi (Center D)} (f : A ⟶ B) : cX A ⟶ cX B := f.f.f

theorem cf_comm {A B : Karoubi (Center D)} (f : A ⟶ B) : ce A ≫ cf f ≫ ce B = cf f := by
  change A.p.f ≫ f.f.f ≫ B.p.f = f.f.f
  rw [← Center.comp_f, ← Center.comp_f, f.comm]

theorem cf_central {A B : Karoubi (Center D)} (f : A ⟶ B) (U : D) :
    cf f ▷ U ≫ ((cγ B).β U).hom = ((cγ A).β U).hom ≫ U ◁ cf f := f.f.comm U

variable (D) in
/-- The functor `Karoubi (Z(D)) ⥤ Z(Karoubi D)`, `((X, γ), e) ↦ ((X, e), γ)`. -/
def centerKaroubiExt : Karoubi (Center D) ⥤ Center (Karoubi D) where
  obj A := ⟨centerKaroubiObj A, cHalfBraiding A⟩
  map {A B} f :=
    { f := ⟨cf f, cf_comm f⟩
      comm := fun P => by
        let g : centerKaroubiObj A ⟶ centerKaroubiObj B := ⟨cf f, cf_comm f⟩
        have h1 := ((isGiven_self g).whiskerRight P).comp (isGiven_cHom B P)
        have h2 := (isGiven_cHom A P).comp ((isGiven_self g).whiskerLeft P)
        rw [show g.f = cf f from rfl, cf_central] at h1
        exact h1.eq h2 }
  map_id A := rfl
  map_comp f g := rfl

theorem ce_comp {A : Karoubi (Center D)} {P : Karoubi D} (g : centerKaroubiObj A ⟶ P) :
    ce A ≫ g.f = g.f := Karoubi.p_comp g

/-- `Karoubi (Z(D)) ⥤ Z(Karoubi D)` is fully faithful. -/
def centerKaroubiExtFullyFaithful : (centerKaroubiExt D).FullyFaithful where
  preimage {A B} g :=
    let φ : centerKaroubiObj A ⟶ centerKaroubiObj B := g.f
    have hc : ∀ U : D, φ.f ▷ U ≫ ((cγ B).β U).hom = ((cγ A).β U).hom ≫ U ◁ φ.f := fun U => by
      let P := (toKaroubi D).obj U
      have h : (φ ▷ P ≫ cHom B P).f = (cHom A P ≫ P ◁ φ).f :=
        congrArg Karoubi.Hom.f (g.comm P)
      rw [(((isGiven_self φ).whiskerRight P).comp (isGiven_cHom B P)).1,
        ((isGiven_cHom A P).comp ((isGiven_self φ).whiskerLeft P)).1] at h
      change (ce A ⊗ₘ 𝟙 U) ≫ _ = (ce A ⊗ₘ 𝟙 U) ≫ _ at h
      rw [tensorHom_id] at h
      change ce A ▷ U ≫ φ.f ▷ U ≫ ((cγ B).β U).hom =
        ce A ▷ U ≫ ((cγ A).β U).hom ≫ U ◁ φ.f at h
      rw [← comp_whiskerRight_assoc, ce_comp, ← Category.assoc, p_comm, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ce_comp] at h
      exact h
    ⟨⟨φ.f, hc⟩, Center.ext _ _ φ.comm⟩
  map_preimage g := rfl
  preimage_map f := rfl

theorem cHom_tensor (A B : Karoubi (Center D)) (P : Karoubi D) :
    cHom (A ⊗ B) P = ((((centerKaroubiExt D).obj A ⊗ (centerKaroubiExt D).obj B).2.β P).hom :) := by
  rw [Center.tensor_β]
  refine (isGiven_cHom (A ⊗ B) P).eq ?_
  have h := (isGiven_associator_hom (centerKaroubiObj A) (centerKaroubiObj B) P).comp
    ((((isGiven_cHom B P).whiskerLeft (centerKaroubiObj A))).comp
    ((isGiven_associator_inv _ _ _).comp (((isGiven_cHom A P).whiskerRight
      (centerKaroubiObj B)).comp (isGiven_associator_hom _ _ _))))
  exact h

/-- The tensorator of `Karoubi (Z(D)) ⥤ Z(Karoubi D)`. -/
noncomputable def μhom (A B : Karoubi (Center D)) :
    (centerKaroubiExt D).obj A ⊗ (centerKaroubiExt D).obj B ⟶ (centerKaroubiExt D).obj (A ⊗ B) :=
  ⟨𝟙 _, fun P => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact cHom_tensor A B P⟩

/-- The inverse tensorator. -/
noncomputable def μinv (A B : Karoubi (Center D)) :
    (centerKaroubiExt D).obj (A ⊗ B) ⟶ (centerKaroubiExt D).obj A ⊗ (centerKaroubiExt D).obj B :=
  ⟨𝟙 _, fun P => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact (cHom_tensor A B P).symm⟩

theorem cHom_unit (P : Karoubi D) :
    cHom (𝟙_ (Karoubi (Center D))) P = (((𝟙_ (Center (Karoubi D))).2.β P).hom :) := by
  rw [Center.tensorUnit_β]
  refine (isGiven_cHom _ P).eq ?_
  exact (isGiven_leftUnitor_hom P).comp (isGiven_rightUnitor_inv P)

/-- The unit morphism of `Karoubi (Z(D)) ⥤ Z(Karoubi D)`. -/
noncomputable def εhom : 𝟙_ (Center (Karoubi D)) ⟶ (centerKaroubiExt D).obj (𝟙_ _) :=
  ⟨𝟙 _, fun P => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact cHom_unit P⟩

/-- The inverse unit morphism. -/
noncomputable def εinv : (centerKaroubiExt D).obj (𝟙_ _) ⟶ 𝟙_ (Center (Karoubi D)) :=
  ⟨𝟙 _, fun P => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact (cHom_unit P).symm⟩

@[simp] theorem map_f_f {A B : Karoubi (Center D)} (f : A ⟶ B) :
    ((centerKaroubiExt D).map f).f.f = cf f := rfl
@[simp] theorem μhom_f_f (A B : Karoubi (Center D)) : (μhom A B).f.f = ce A ⊗ₘ ce B := rfl
@[simp] theorem μinv_f_f (A B : Karoubi (Center D)) : (μinv A B).f.f = ce A ⊗ₘ ce B := rfl
@[simp] theorem εhom_f_f : (εhom (D := D)).f.f = 𝟙 (𝟙_ D) := rfl
@[simp] theorem εinv_f_f : (εinv (D := D)).f.f = 𝟙 (𝟙_ D) := rfl
@[simp] theorem obj_fst (A : Karoubi (Center D)) :
    ((centerKaroubiExt D).obj A).1 = centerKaroubiObj A := rfl
@[simp] theorem map_f {A B : Karoubi (Center D)} (f : A ⟶ B) :
    ((centerKaroubiExt D).map f).f = ⟨cf f, cf_comm f⟩ := rfl
@[simp] theorem μhom_f (A B : Karoubi (Center D)) :
    (μhom A B).f = (𝟙 (centerKaroubiObj A ⊗ centerKaroubiObj B) :) := rfl
@[simp] theorem unit_fst : (𝟙_ (Center (Karoubi D))).1 = 𝟙_ (Karoubi D) := rfl
@[simp] theorem εhom_f : (εhom (D := D)).f = (𝟙 (𝟙_ (Karoubi D)) :) := rfl
@[simp] theorem obj_fst_p (A : Karoubi (Center D)) : ((centerKaroubiExt D).obj A).1.p = ce A := rfl
@[simp] theorem obj_fst_X (A : Karoubi (Center D)) : ((centerKaroubiExt D).obj A).1.X = cX A := rfl
@[simp] theorem cX_tensor (A B : Karoubi (Center D)) : cX (A ⊗ B) = cX A ⊗ cX B := rfl
@[simp] theorem cX_unit : cX (𝟙_ (Karoubi (Center D))) = 𝟙_ D := rfl
@[simp] theorem ce_tensor (A B : Karoubi (Center D)) : ce (A ⊗ B) = ce A ⊗ₘ ce B := rfl
@[simp] theorem ce_unit : ce (𝟙_ (Karoubi (Center D))) = 𝟙 (𝟙_ D) := rfl
@[simp] theorem cf_comp {A B E : Karoubi (Center D)} (f : A ⟶ B) (g : B ⟶ E) :
    cf (f ≫ g) = cf f ≫ cf g := rfl
@[simp] theorem cf_whiskerRight {A B : Karoubi (Center D)} (f : A ⟶ B) (E : Karoubi (Center D)) :
    cf (f ▷ E) = cf f ⊗ₘ ce E := rfl
@[simp] theorem cf_whiskerLeft (E : Karoubi (Center D)) {A B : Karoubi (Center D)} (f : A ⟶ B) :
    cf (E ◁ f) = ce E ⊗ₘ cf f := rfl
@[simp] theorem cf_associator_hom (A B E : Karoubi (Center D)) :
    cf (α_ A B E).hom = ((ce A ⊗ₘ ce B) ⊗ₘ ce E) ≫ (α_ (cX A) (cX B) (cX E)).hom := rfl
@[simp] theorem cf_leftUnitor_hom (A : Karoubi (Center D)) :
    cf (λ_ A).hom = (𝟙 (𝟙_ D) ⊗ₘ ce A) ≫ (λ_ (cX A)).hom := rfl
@[simp] theorem cf_rightUnitor_hom (A : Karoubi (Center D)) :
    cf (ρ_ A).hom = (ce A ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ρ_ (cX A)).hom := rfl
@[simp] theorem cf_comp_ce {A B : Karoubi (Center D)} (f : A ⟶ B) : cf f ≫ ce B = cf f := by
  change f.f.f ≫ B.p.f = f.f.f
  rw [← Center.comp_f, Karoubi.comp_p]
@[simp] theorem ce_comp_cf {A B : Karoubi (Center D)} (f : A ⟶ B) : ce A ≫ cf f = cf f := by
  change A.p.f ≫ f.f.f = f.f.f
  rw [← Center.comp_f, Karoubi.p_comp]
@[simp] theorem ce_comp_ce (A : Karoubi (Center D)) : ce A ≫ ce A = ce A := idem_f A

noncomputable instance : (centerKaroubiExt D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ⟨εhom, εinv, (by ext1; erw [Center.comp_f]; exact Category.id_comp _), (by ext1; erw [Center.comp_f]; exact Category.id_comp _)⟩
      μIso := fun A B => ⟨μhom A B, μinv A B, (by ext1; erw [Center.comp_f]; exact Category.id_comp _),
        (by ext1; erw [Center.comp_f]; exact Category.id_comp _)⟩
      μIso_hom_natural_left := by
        intros
        ext
        simp only [Center.comp_f, Center.whiskerRight_f, obj_fst, map_f,
          μhom_f, Karoubi.comp_f, whiskerRight_f, whiskerLeft_f, Karoubi.id_f, map_f_f, μhom_f_f,
          centerKaroubiObj_p, cf_whiskerRight, tensorHom_comp_tensorHom, cf_comp_ce, ce_comp_cf,
          ce_comp_ce, ce_tensor, Category.comp_id, Category.id_comp]
        erw [Category.comp_id, Category.id_comp]
        rfl
      μIso_hom_natural_right := by
        intro X Y X' f
        ext
        simp only [Center.comp_f, Center.whiskerRight_f, obj_fst, map_f,
          μhom_f, Karoubi.comp_f, whiskerRight_f, whiskerLeft_f, Karoubi.id_f, map_f_f, μhom_f_f,
          centerKaroubiObj_p, cf_whiskerRight, cf_whiskerLeft, tensorHom_comp_tensorHom,
          cf_comp_ce, ce_comp_cf, ce_comp_ce, ce_tensor, Category.comp_id, Category.id_comp,
          Center.associator_hom_f, associator_hom_f, Center.leftUnitor_hom_f, leftUnitor_hom_f,
          Center.rightUnitor_hom_f, rightUnitor_hom_f, cf_associator_hom, cf_leftUnitor_hom,
          cf_rightUnitor_hom]
        repeat (first | erw [Karoubi.comp_f] | erw [Karoubi.id_f] | erw [whiskerRight_f] |
          erw [whiskerLeft_f] | erw [associator_hom_f] | erw [εhom_f])
        simp only [centerKaroubiObj_p, centerKaroubiObj_X, tensorHom_comp_tensorHom, ce_comp_ce,
          cf_comp_ce, ce_comp_cf, ce_tensor, ce_unit, Category.id_comp, Category.comp_id,
          Category.assoc, tensorUnit_p, tensorObj_p, Center.tensor_fst, obj_fst, unit_fst]
        change (ce X' ⊗ₘ cf f) ≫ (ce X' ⊗ₘ ce Y) = (ce X' ⊗ₘ ce X) ≫ (ce X' ⊗ₘ cf f)
        simp only [tensorHom_comp_tensorHom, ce_comp_ce, cf_comp_ce, ce_comp_cf]
      associativity := by
        intro X Y Z
        ext
        simp only [Center.comp_f, Center.whiskerRight_f, obj_fst, map_f,
          μhom_f, Karoubi.comp_f, whiskerRight_f, whiskerLeft_f, Karoubi.id_f, map_f_f, μhom_f_f,
          centerKaroubiObj_p, cf_whiskerRight, cf_whiskerLeft, tensorHom_comp_tensorHom,
          cf_comp_ce, ce_comp_cf, ce_comp_ce, ce_tensor, Category.comp_id, Category.id_comp,
          Center.associator_hom_f, associator_hom_f, Center.leftUnitor_hom_f, leftUnitor_hom_f,
          Center.rightUnitor_hom_f, rightUnitor_hom_f, cf_associator_hom, cf_leftUnitor_hom,
          cf_rightUnitor_hom]
        repeat (first | erw [Karoubi.comp_f] | erw [Karoubi.id_f] | erw [whiskerRight_f] |
          erw [whiskerLeft_f] | erw [associator_hom_f] | erw [εhom_f])
        simp only [centerKaroubiObj_p, centerKaroubiObj_X, tensorHom_comp_tensorHom, ce_comp_ce,
          cf_comp_ce, ce_comp_cf, ce_tensor, ce_unit, Category.id_comp, Category.comp_id,
          Category.assoc, tensorUnit_p, tensorObj_p, Center.tensor_fst, obj_fst, unit_fst]
        change ((ce X ⊗ₘ ce Y) ⊗ₘ ce Z) ≫ ((ce X ⊗ₘ ce Y) ⊗ₘ ce Z) ≫
            ((ce X ⊗ₘ ce Y) ⊗ₘ ce Z) ≫ (α_ (cX X) (cX Y) (cX Z)).hom =
          ((ce X ⊗ₘ ce Y) ⊗ₘ ce Z) ≫ (α_ (cX X) (cX Y) (cX Z)).hom ≫
            (ce X ⊗ₘ ce Y ⊗ₘ ce Z) ≫ (ce X ⊗ₘ ce Y ⊗ₘ ce Z)
        simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, ce_comp_ce]
        rw [← associator_naturality, ← Category.assoc, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom, ce_comp_ce, ce_comp_ce, ce_comp_ce]
      left_unitality := by
        intro X
        ext
        simp only [Center.comp_f, Center.whiskerRight_f, obj_fst, map_f,
          μhom_f, Karoubi.comp_f, whiskerRight_f, whiskerLeft_f, Karoubi.id_f, map_f_f, μhom_f_f,
          centerKaroubiObj_p, cf_whiskerRight, cf_whiskerLeft, tensorHom_comp_tensorHom,
          cf_comp_ce, ce_comp_cf, ce_comp_ce, ce_tensor, Category.comp_id, Category.id_comp,
          Center.associator_hom_f, associator_hom_f, Center.leftUnitor_hom_f, leftUnitor_hom_f,
          Center.rightUnitor_hom_f, rightUnitor_hom_f, cf_associator_hom, cf_leftUnitor_hom,
          cf_rightUnitor_hom]
        repeat (first | erw [Karoubi.comp_f] | erw [Karoubi.id_f] | erw [whiskerRight_f] |
          erw [whiskerLeft_f] | erw [associator_hom_f] | erw [εhom_f])
        simp only [centerKaroubiObj_p, centerKaroubiObj_X, tensorHom_comp_tensorHom, ce_comp_ce,
          cf_comp_ce, ce_comp_cf, ce_tensor, ce_unit, Category.id_comp, Category.comp_id,
          Category.assoc, tensorUnit_p, tensorObj_p, Center.tensor_fst, obj_fst, unit_fst]
        change (𝟙 (𝟙_ D) ⊗ₘ ce X) ≫ (λ_ (cX X)).hom = (𝟙 (𝟙_ D) ⊗ₘ ce X) ≫
          (𝟙 (𝟙_ D) ⊗ₘ ce X) ≫ (𝟙 (𝟙_ D) ⊗ₘ ce X) ≫ (λ_ (cX X)).hom
        simp only [tensorHom_comp_tensorHom_assoc, ce_comp_ce, Category.id_comp]
      right_unitality := by
        intro X
        ext
        simp only [Center.comp_f, Center.whiskerRight_f, obj_fst, map_f,
          μhom_f, Karoubi.comp_f, whiskerRight_f, whiskerLeft_f, Karoubi.id_f, map_f_f, μhom_f_f,
          centerKaroubiObj_p, cf_whiskerRight, cf_whiskerLeft, tensorHom_comp_tensorHom,
          cf_comp_ce, ce_comp_cf, ce_comp_ce, ce_tensor, Category.comp_id, Category.id_comp,
          Center.associator_hom_f, associator_hom_f, Center.leftUnitor_hom_f, leftUnitor_hom_f,
          Center.rightUnitor_hom_f, rightUnitor_hom_f, cf_associator_hom, cf_leftUnitor_hom,
          cf_rightUnitor_hom]
        repeat (first | erw [Karoubi.comp_f] | erw [Karoubi.id_f] | erw [whiskerRight_f] |
          erw [whiskerLeft_f] | erw [associator_hom_f] | erw [εhom_f])
        simp only [centerKaroubiObj_p, centerKaroubiObj_X, tensorHom_comp_tensorHom, ce_comp_ce,
          cf_comp_ce, ce_comp_cf, ce_tensor, ce_unit, Category.id_comp, Category.comp_id,
          Category.assoc, tensorUnit_p, tensorObj_p, Center.tensor_fst, obj_fst, unit_fst]
        change (ce X ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ρ_ (cX X)).hom = (ce X ⊗ₘ 𝟙 (𝟙_ D)) ≫
          (ce X ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ce X ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ρ_ (cX X)).hom
        simp only [tensorHom_comp_tensorHom_assoc, ce_comp_ce, Category.id_comp] }

@[simp] theorem μ_f_f (A B : Karoubi (Center D)) :
    (Functor.LaxMonoidal.μ (centerKaroubiExt D) A B).f.f = ce A ⊗ₘ ce B := rfl

noncomputable instance : (centerKaroubiExt D).Braided where
  braided A B := by
    ext
    erw [Center.comp_f, Center.comp_f, Karoubi.comp_f, Karoubi.comp_f, μ_f_f, μ_f_f, map_f_f]
    exact (ce_comp_cf (β_ A B).hom).trans (cf_comp_ce (β_ A B).hom).symm

/-- `Z(D) ⥤ Z(Karoubi D)` agrees with `Karoubi (Z(D)) ⥤ Z(Karoubi D)` on objects of `Z(D)`. -/
def centerToKaroubiIso (Y : Center D) :
    (centerToKaroubi D).obj Y ≅ (centerKaroubiExt D).obj ((toKaroubi _).obj Y) where
  hom := ⟨𝟙 _, fun P => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact (isGiven_cHom ((toKaroubi _).obj Y) P).eq (isGiven_halfBraidingHom Y.2 P)⟩
  inv := ⟨𝟙 _, fun P => by
    erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact ((isGiven_cHom ((toKaroubi _).obj Y) P).eq (isGiven_halfBraidingHom Y.2 P)).symm⟩
  hom_inv_id := Center.ext _ _ (by erw [Center.comp_f]; exact Category.id_comp _)
  inv_hom_id := Center.ext _ _ (by erw [Center.comp_f]; exact Category.id_comp _)

end CenterKaroubi

end TensorCategory.KaroubiMonoidal
