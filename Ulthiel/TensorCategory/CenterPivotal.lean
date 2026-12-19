/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.CenterRigid
public import Ulthiel.TensorCategory.PivotalFusion

/-!
# The pivotal structure of the center

Let `C` be a rigid monoidal category with a pivotal structure `a`. We show that `a_X` is a morphism
in the center for every central object `(X, γ)`. This gives a pivotal structure on the center
[EGNO, Exercise 7.13.6]. The forgetful functor preserves traces and dimensions, so the center of a
spherical category is spherical. Traces and dimensions in the center enter the dimension and the
modularity of the center in [MT, Theorem 2.1], see `Ulthiel.TensorCategory.CenterDimension` and
`Ulthiel.TensorCategory.CenterModular`.

The proof rests on a formula for the half-braiding of `X*` at `U*`: it is the mate of `γ_U`
with respect to the tensor products of the pairings `(X ⊗ U, U* ⊗ X*)` and
`(U ⊗ X, X* ⊗ U*)`, see `dualσ_rightDual`. Applied twice, the half-braiding of `X**` at `U**`
is the double mate of `γ_U`. Changing pairings expresses this double mate through Mathlib's double
mate and the monoidal structure of `X ↦ X**`. Naturality and monoidality of `a` then show that
`a_X ⊗ a_U` intertwines `γ_U` with the half-braiding of `X**` at `U**`. Naturality of the
half-braiding of `X**` in `U`, applied to `a_U`, gives the claim.

## Main results

* `TensorCategory.Center.pivot_comm`: `a_X` commutes with the half-braidings.
* `TensorCategory.Center.pivotalCategory`: the center of a pivotal category is pivotal.
* `TensorCategory.Center.leftTrace_f`, `TensorCategory.Center.leftDim_f`: the forgetful functor
  preserves traces and dimensions.
* `TensorCategory.Center.isSpherical`: the center of a spherical category is spherical.

## Comparison with the literature

[EGNO, Exercise 7.13.6] leaves the pivotal structure as an exercise, with a hint that we follow.
[BV, Section 1J] states that the forgetful functor preserves traces and dimensions.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [-instance] hasRightDualUnit

section Mate

variable {X : C} (γ : HalfBraiding X)

/-- The inverse half-braiding at `U*`, followed by the evaluation of `U`. -/
theorem halfBraiding_inv_evaluation (U : C) [HasRightDual U] :
    (γ.β (HasRightDual.rightDual U)).inv ▷ U ⊗≫ X ◁ ε_ U (HasRightDual.rightDual U) =
      𝟙 _ ⊗≫ (HasRightDual.rightDual U) ◁ (γ.β U).hom ⊗≫ ε_ U (HasRightDual.rightDual U) ▷ X ⊗≫ 𝟙 _ := by
  have hn := γ.naturality (ε_ U (HasRightDual.rightDual U))
  rw [γ.monoidal, halfBraiding_unit] at hn
  calc
    _ = 𝟙 _ ⊗≫ (γ.β (HasRightDual.rightDual U)).inv ▷ U ⊗≫
          (X ◁ ε_ U (HasRightDual.rightDual U) ≫ (ρ_ X).hom ≫ (λ_ X).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((γ.β (HasRightDual.rightDual U)).inv ≫ (γ.β (HasRightDual.rightDual U)).hom) ▷ U ⊗≫
          (HasRightDual.rightDual U) ◁ (γ.β U).hom ⊗≫ ε_ U (HasRightDual.rightDual U) ▷ X ⊗≫ 𝟙 _ := by rw [hn]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

variable [HasRightDual X]

/-- The half-braiding of `X*` at `U*` is the mate of the half-braiding of `X` at `U`, for the tensor
products of the pairings. -/
theorem dualσ_rightDual (U : C) [HasRightDual U] :
    dualσ γ (HasRightDual.rightDual U) =
      pairingMate ((HasRightDual.rightDual U) ⊗ (HasRightDual.rightDual X)) ((HasRightDual.rightDual X) ⊗ (HasRightDual.rightDual U)) (γ.β U).hom := by
  symm
  rw [pairingMate_eq_iff, evaluation_tensor, evaluation_tensor]
  calc
    _ = 𝟙 _ ⊗≫ (dualσ γ (HasRightDual.rightDual U) ▷ X ⊗≫ (HasRightDual.rightDual U) ◁ ε_ X (HasRightDual.rightDual X)) ▷ U ⊗≫
          ε_ U (HasRightDual.rightDual U) := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (HasRightDual.rightDual X) ◁ (γ.β (HasRightDual.rightDual U)).inv ⊗≫
          ε_ X (HasRightDual.rightDual X) ▷ (HasRightDual.rightDual U) ⊗≫ 𝟙 _) ▷ U ⊗≫ ε_ U (HasRightDual.rightDual U) := by
      rw [dualσ_evaluation]
    _ = 𝟙 _ ⊗≫ (HasRightDual.rightDual X) ◁ ((γ.β (HasRightDual.rightDual U)).inv ▷ U) ⊗≫
          (ε_ X (HasRightDual.rightDual X) ▷ ((HasRightDual.rightDual U) ⊗ U) ≫ 𝟙_ C ◁ ε_ U (HasRightDual.rightDual U)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (HasRightDual.rightDual X) ◁ ((γ.β (HasRightDual.rightDual U)).inv ▷ U ⊗≫ X ◁ ε_ U (HasRightDual.rightDual U)) ⊗≫
          ε_ X (HasRightDual.rightDual X) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (HasRightDual.rightDual X) ◁ (𝟙 _ ⊗≫ (HasRightDual.rightDual U) ◁ (γ.β U).hom ⊗≫
          ε_ U (HasRightDual.rightDual U) ▷ X ⊗≫ 𝟙 _) ⊗≫ ε_ X (HasRightDual.rightDual X) ⊗≫ 𝟙 _ := by
      rw [halfBraiding_inv_evaluation]
    _ = _ := by monoidal

end Mate

section Pivot

variable [RigidCategory C]

local postfix:max "ᵛ" => HasRightDual.rightDual

/-- The mate for the tensor products of pairings, in terms of Mathlib's mate. -/
theorem pairingMate_tensor (X U : C) (f : X ⊗ U ⟶ U ⊗ X) :
    pairingMate (Uᵛ ⊗ Xᵛ) (Xᵛ ⊗ Uᵛ) f =
      (rightDualTensorIso U X).inv ≫ rightAdjointMate f ≫ (rightDualTensorIso X U).hom := by
  have h1 := pairingMate_comp (A' := Uᵛ ⊗ Xᵛ) (B' := (X ⊗ U)ᵛ) (E' := (U ⊗ X)ᵛ) (𝟙 (X ⊗ U)) f
  have h2 := pairingMate_comp (A' := Uᵛ ⊗ Xᵛ) (B' := (U ⊗ X)ᵛ) (E' := Xᵛ ⊗ Uᵛ)
    (𝟙 (X ⊗ U) ≫ f) (𝟙 (U ⊗ X))
  simp only [Category.id_comp, Category.comp_id] at h1 h2
  rw [h2, h1]
  rfl

/-- The double mate for the tensor products of pairings, in terms of Mathlib's double mate and
the monoidal structure of the double dual functor. -/
theorem pairingMate_pairingMate_tensor (X U : C) (f : X ⊗ U ⟶ U ⊗ X) :
    pairingMate (Uᵛᵛ ⊗ Xᵛᵛ) (Xᵛᵛ ⊗ Uᵛᵛ) (pairingMate (Uᵛ ⊗ Xᵛ) (Xᵛ ⊗ Uᵛ) f) =
      doubleDualTensorHom X U ≫ rightAdjointMate (rightAdjointMate f) ≫
        pairingMate (Uᵛᵛ ⊗ Xᵛᵛ) ((U ⊗ X)ᵛᵛ) (rightDualTensorIso U X).inv := by
  rw [pairingMate_tensor X U f, pairingMate_comp (B' := (U ⊗ X)ᵛᵛ),
    pairingMate_comp (B' := (X ⊗ U)ᵛᵛ), Category.assoc]
  rfl

/-- An inverse of `doubleDualTensorHom`. -/
theorem doubleDualTensorHom_comp_inv (U X : C) :
    doubleDualTensorHom U X ≫
      pairingMate (Uᵛᵛ ⊗ Xᵛᵛ) ((U ⊗ X)ᵛᵛ) (rightDualTensorIso U X).inv = 𝟙 _ := by
  unfold doubleDualTensorHom
  rw [← pairingMate_comp, Iso.inv_hom_id, pairingMate_id]

variable [PivotalCategory C]

/-- The pivotal structure of `C` is compatible with half-braidings [EGNO, Exercise 7.13.6]. -/
theorem pivot_comm {X : C} (γ : HalfBraiding X) (U : C) :
    (pivot X).hom ▷ U ≫ dualσ (dualHalfBraiding γ) U = (γ.β U).hom ≫ U ◁ (pivot X).hom := by
  have hA := dualσ_rightDual (dualHalfBraiding γ) (Uᵛ)
  rw [dualHalfBraiding_β_hom, dualσ_rightDual γ U, pairingMate_pairingMate_tensor] at hA
  rw [← cancel_mono ((pivot U).hom ▷ Xᵛᵛ)]
  calc
    _ = (pivot X).hom ▷ U ≫ Xᵛᵛ ◁ (pivot U).hom ≫ dualσ (dualHalfBraiding γ) (Uᵛᵛ) := by
      rw [Category.assoc, dualσ_naturality]
    _ = ((pivot X).hom ⊗ₘ (pivot U).hom) ≫ doubleDualTensorHom X U ≫
          rightAdjointMate (rightAdjointMate (γ.β U).hom) ≫
            pairingMate (Uᵛᵛ ⊗ Xᵛᵛ) ((U ⊗ X)ᵛᵛ) (rightDualTensorIso U X).inv := by
      rw [hA, tensorHom_def]; simp only [Category.assoc]
    _ = (pivot (X ⊗ U)).hom ≫ rightAdjointMate (rightAdjointMate (γ.β U).hom) ≫
            pairingMate (Uᵛᵛ ⊗ Xᵛᵛ) ((U ⊗ X)ᵛᵛ) (rightDualTensorIso U X).inv := by
      rw [pivot_tensor, Category.assoc]
    _ = (γ.β U).hom ≫ (pivot (U ⊗ X)).hom ≫
            pairingMate (Uᵛᵛ ⊗ Xᵛᵛ) ((U ⊗ X)ᵛᵛ) (rightDualTensorIso U X).inv := by
      rw [← Category.assoc, ← pivot_naturality, Category.assoc]
    _ = (γ.β U).hom ≫ ((pivot U).hom ⊗ₘ (pivot X).hom) := by
      rw [pivot_tensor, Category.assoc, doubleDualTensorHom_comp_inv, Category.comp_id]
    _ = _ := by rw [tensorHom_def']; simp only [Category.assoc]

end Pivot

/-! ### The pivotal structure of the center -/

section CenterPivotal

variable [RigidCategory C]

/-- The forgetful functor maps the evaluation of the center to that of `C`. -/
@[simp] theorem evaluation_f (Z : CategoryTheory.Center C) :
    (ε_ Z (HasRightDual.rightDual Z)).f = ε_ Z.1 (HasRightDual.rightDual Z.1) := rfl

/-- The forgetful functor maps the coevaluation of the center to that of `C`. -/
@[simp] theorem coevaluation_f (Z : CategoryTheory.Center C) :
    (η_ Z (HasRightDual.rightDual Z)).f = η_ Z.1 (HasRightDual.rightDual Z.1) := rfl

/-- The forgetful functor commutes with mates. -/
theorem rightAdjointMate_f {Z W : CategoryTheory.Center C} (f : Z ⟶ W) :
    (rightAdjointMate f).f = rightAdjointMate f.f := by
  simp [rightAdjointMate]
  rfl

/-- The forgetful functor maps the monoidal structure of the double dual functor of the center
to that of `C`. -/
theorem doubleDualTensorHom_f (Z W : CategoryTheory.Center C) :
    (doubleDualTensorHom Z W).f = doubleDualTensorHom Z.1 W.1 := by
  simp [doubleDualTensorHom, pairingMate, rightAdjointMate, rightDualTensorIso, rightDualIso,
    ExactPairing.tensor_evaluation, ExactPairing.tensor_coevaluation, monoidalComp]
  rfl

variable [PivotalCategory C]

/-- The pivotal structure of `C` as a morphism in the center. -/
def centerPivotHom (Z : CategoryTheory.Center C) :
    Z ⟶ HasRightDual.rightDual (HasRightDual.rightDual Z) :=
  CategoryTheory.Center.Hom.mk (pivot Z.1).hom (pivot_comm Z.2)

/-- The underlying morphism of `centerPivotHom`. -/
@[simp] theorem centerPivotHom_f (Z : CategoryTheory.Center C) :
    (centerPivotHom Z).f = (pivot Z.1).hom := rfl

instance (Z : CategoryTheory.Center C) : IsIso (centerPivotHom Z).f := by
  rw [centerPivotHom_f]; exact Iso.isIso_hom _

/-- The pivotal structure of the center: the pivotal structure of `C` [EGNO, Exercise 7.13.6]. -/
def centerPivot (Z : CategoryTheory.Center C) :
    Z ≅ HasRightDual.rightDual (HasRightDual.rightDual Z) :=
  CategoryTheory.Center.isoMk (centerPivotHom Z)

/-- The center of a pivotal category is pivotal [EGNO, Exercise 7.13.6]. -/
instance pivotalCategory : PivotalCategory (CategoryTheory.Center C) where
  pivot := centerPivot
  pivot_naturality f := by
    ext
    simp only [CategoryTheory.Center.comp_f, centerPivot, CategoryTheory.Center.isoMk_hom,
      centerPivotHom_f, rightAdjointMate_f]
    exact pivot_naturality f.f
  pivot_tensor Z W := by
    ext
    simp only [CategoryTheory.Center.comp_f, centerPivot, CategoryTheory.Center.isoMk_hom,
      centerPivotHom_f, CategoryTheory.Center.tensor_f, doubleDualTensorHom_f]
    exact pivot_tensor Z.1 W.1

/-- The pivotal structure of the center is that of `C`. -/
@[simp] theorem pivot_hom_f (Z : CategoryTheory.Center C) : (pivot Z).hom.f = (pivot Z.1).hom :=
  rfl

/-- The pivotal structure of the center is that of `C`. -/
@[simp] theorem pivot_inv_f (Z : CategoryTheory.Center C) : (pivot Z).inv.f = (pivot Z.1).inv := by
  change inv (pivot Z.1).hom = (pivot Z.1).inv
  simp

/-! ### Traces and dimensions in the center -/

omit [PivotalCategory C] in
/-- The forgetful functor preserves quantum traces. -/
theorem qtrace_f {Z : CategoryTheory.Center C}
    (b : Z ⟶ HasRightDual.rightDual (HasRightDual.rightDual Z)) : (qtrace b).f = qtrace b.f := by
  simp [qtrace]
  rfl

omit [PivotalCategory C] in
/-- The forgetful functor preserves right quantum traces. -/
theorem rqtrace_f {Z : CategoryTheory.Center C}
    (c : HasRightDual.rightDual (HasRightDual.rightDual Z) ⟶ Z) :
    (rqtrace c).f = rqtrace c.f := by
  simp [rqtrace]
  rfl

/-- The forgetful functor preserves left traces [BV, Section 1J]. -/
theorem leftTrace_f {Z : CategoryTheory.Center C} (f : Z ⟶ Z) :
    (leftTrace f).f = leftTrace f.f := by
  simp [leftTrace, qtrace_f]
  rfl

/-- The forgetful functor preserves right traces [BV, Section 1J]. -/
theorem rightTrace_f {Z : CategoryTheory.Center C} (f : Z ⟶ Z) :
    (rightTrace f).f = rightTrace f.f := by
  simp [rightTrace, rqtrace_f]
  rfl

/-- The forgetful functor preserves dimensions [BV, Section 1J]. -/
theorem leftDim_f (Z : CategoryTheory.Center C) :
    (leftDim (CategoryTheory.Center C) Z).f = leftDim C Z.1 := by
  simp [leftDim, leftTrace_f]
  rfl

/-- The center of a spherical category is spherical. -/
theorem isSpherical (h : IsSpherical C) : IsSpherical (CategoryTheory.Center C) := fun Z => by
  ext
  rw [leftDim_f, leftDim_f]
  exact h Z.1

end CenterPivotal

end TensorCategory.Center
