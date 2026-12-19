/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.CenterAbelian

/-!
# Duals in the center

Let `C` be a monoidal category in which every object has a left and a right dual. We show that the
Drinfeld center `Center C` is rigid, and that the forgetful functor maps the duals of the center to
the duals of `C`. The duals in the center are needed for its pivotal structure
(`Ulthiel.TensorCategory.CenterPivotal`).

Let `(X, γ)` be a central object. The half-braiding of the right dual `X*` at `U` is
```
X* ⊗ U ⟶ X* ⊗ U ⊗ X ⊗ X* ⟶ X* ⊗ X ⊗ U ⊗ X* ⟶ U ⊗ X*,
```
built from the coevaluation of `X`, the inverse `γ_U⁻¹` and the evaluation of `X`, see `dualσ`.
This expression does not involve a dual of `U`. Its inverse does: a family
`σ U : K ⊗ U ⟶ U ⊗ K` which is natural, satisfies the hexagon and is unital is automatically
invertible at every `U` with a left dual, with an explicit inverse built from `σ` at that dual,
see `lax_hom_inv` and [Müger 2003, Lemma 3.2]. For the left dual `ᘁX` the formula gives the
inverse direction `U ⊗ ᘁX ⟶ ᘁX ⊗ U`, see `dualτ`, and the mirror image of the same argument
applies. The invertibility criterion `lax_hom_inv` is also used for the half-braidings of induced
objects (`Ulthiel.TensorCategory.Induction`) and of families given on simple objects
(`Ulthiel.TensorCategory.HalfBraidingSimple`).

The evaluation and coevaluation of `X` commute with these half-braidings, so they are morphisms in
the center. The zigzag identities hold since they hold in `C`.

## Main results

* `TensorCategory.Center.dualHalfBraiding`, `TensorCategory.Center.leftHalfBraiding`: the
  half-braidings of the duals.
* `TensorCategory.Center.rigidCategory`: the center of a rigid category is rigid.

## Comparison with the literature

[EGNO, Section 7.13] defines the half-braiding of `X*` as the dual of the inverse half-braiding
at `U*`, and states without proof that the center of a rigid category is rigid. We use the
formula above, which needs no dual of `U`, and obtain invertibility separately. That the two
definitions agree is `TensorCategory.Center.dualσ_rightDual` in
`Ulthiel.TensorCategory.CenterPivotal`. As everywhere in this project, Mathlib's right dual is
EGNO's left dual.

## References

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [Müger 2003] M. Müger, *From subfactors to categories and topology II: The quantum double of
  tensor categories and subfactors*, J. Pure Appl. Algebra 180 (2003), 159–219.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Invertible

variable {K : C} (σ : ∀ U : C, K ⊗ U ⟶ U ⊗ K)
  (hnat : ∀ {U U' : C} (g : U ⟶ U'), K ◁ g ≫ σ U' = σ U ≫ g ▷ K)
  (hmon : ∀ U U' : C, σ (U ⊗ U') =
    (α_ _ _ _).inv ≫ σ U ▷ U' ≫ (α_ _ _ _).hom ≫ U ◁ σ U' ≫ (α_ _ _ _).inv)
  (hunit : σ (𝟙_ C) = (ρ_ K).hom ≫ (λ_ K).inv)

/-- The inverse of `σ U`, built from `σ` at the left dual of `U`. -/
def laxInv (U : C) [HasLeftDual U] : U ⊗ K ⟶ K ⊗ U :=
  (ρ_ _).inv ⊗≫ (U ⊗ K) ◁ η_ (ᘁU : C) U ⊗≫ U ◁ σ (ᘁU : C) ▷ U ⊗≫ ε_ (ᘁU : C) U ▷ (K ⊗ U) ⊗≫ 𝟙 _

include hnat hmon hunit in
/-- A natural, monoidal and unital family `σ U : K ⊗ U ⟶ U ⊗ K` is invertible at every `U` with
a left dual. Generalizes [Müger 2003, Lemma 3.2], which assumes a strict monoidal category. -/
theorem lax_hom_inv (U : C) [HasLeftDual U] : σ U ≫ laxInv σ U = 𝟙 _ := by
  set V := ᘁU
  have hm : σ (U ⊗ V) = 𝟙 _ ⊗≫ σ U ▷ V ⊗≫ U ◁ σ V ⊗≫ 𝟙 _ := by rw [hmon]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (σ U ▷ 𝟙_ C ≫ (U ⊗ K) ◁ η_ V U) ⊗≫ U ◁ σ V ▷ U ⊗≫
          ε_ V U ▷ (K ⊗ U) ⊗≫ 𝟙 _ := by simp only [laxInv]; monoidal
    _ = 𝟙 _ ⊗≫ (K ⊗ U) ◁ η_ V U ⊗≫ (𝟙 _ ⊗≫ σ U ▷ V ⊗≫ U ◁ σ V ⊗≫ ε_ V U ▷ K : K ⊗ U ⊗ V ⟶ 𝟙_ C ⊗ K) ▷ U ⊗≫
          𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (K ⊗ U) ◁ η_ V U ⊗≫ (σ (U ⊗ V) ≫ ε_ V U ▷ K : K ⊗ U ⊗ V ⟶ 𝟙_ C ⊗ K) ▷ U ⊗≫ 𝟙 _ := by
          rw [hm]; monoidal
    _ = 𝟙 _ ⊗≫ (K ⊗ U) ◁ η_ V U ⊗≫ (K ◁ ε_ V U ≫ σ (𝟙_ C)) ▷ U ⊗≫ 𝟙 _ := by
          rw [hnat]
    _ = 𝟙 _ ⊗≫ K ◁ (U ◁ η_ V U ⊗≫ ε_ V U ▷ U) ⊗≫ 𝟙 _ := by rw [hunit]; monoidal
    _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

include hnat hmon hunit in
/-- See `lax_hom_inv`. -/
theorem lax_inv_hom (U : C) [HasLeftDual U] : laxInv σ U ≫ σ U = 𝟙 _ := by
  set V := ᘁU
  have hm : σ (V ⊗ U) = 𝟙 _ ⊗≫ σ V ▷ U ⊗≫ V ◁ σ U ⊗≫ 𝟙 _ := by rw [hmon]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (U ⊗ K) ◁ η_ V U ⊗≫ U ◁ σ V ▷ U ⊗≫
          (ε_ V U ▷ (K ⊗ U) ≫ 𝟙_ C ◁ σ U) ⊗≫ 𝟙 _ := by simp only [laxInv]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (K ◁ η_ V U ≫ (𝟙 _ ⊗≫ σ V ▷ U ⊗≫ V ◁ σ U ⊗≫ 𝟙 _ : K ⊗ V ⊗ U ⟶ (V ⊗ U) ⊗ K)) ⊗≫
          ε_ V U ▷ (U ⊗ K) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (K ◁ η_ V U ≫ σ (V ⊗ U) : K ⊗ 𝟙_ C ⟶ (V ⊗ U) ⊗ K) ⊗≫ ε_ V U ▷ (U ⊗ K) ⊗≫ 𝟙 _ := by
          rw [hm]
    _ = 𝟙 _ ⊗≫ U ◁ (σ (𝟙_ C) ≫ η_ V U ▷ K) ⊗≫ ε_ V U ▷ (U ⊗ K) ⊗≫ 𝟙 _ := by
          rw [hnat]
    _ = 𝟙 _ ⊗≫ (U ◁ η_ V U ⊗≫ ε_ V U ▷ U) ▷ K ⊗≫ 𝟙 _ := by rw [hunit]; monoidal
    _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Invertible

section InvertibleLeft

variable {K : C} (τ : ∀ U : C, U ⊗ K ⟶ K ⊗ U)
  (hnat : ∀ {U U' : C} (g : U ⟶ U'), g ▷ K ≫ τ U' = τ U ≫ K ◁ g)
  (hmon : ∀ U U' : C, τ (U ⊗ U') =
    (α_ _ _ _).hom ≫ U ◁ τ U' ≫ (α_ _ _ _).inv ≫ τ U ▷ U' ≫ (α_ _ _ _).hom)
  (hunit : τ (𝟙_ C) = (λ_ K).hom ≫ (ρ_ K).inv)

/-- The inverse of `τ U`, built from `τ` at the right dual of `U`. -/
def laxInv' (U : C) [HasRightDual U] : K ⊗ U ⟶ U ⊗ K :=
  (λ_ _).inv ⊗≫ η_ U (Uᘁ : C) ▷ (K ⊗ U) ⊗≫ U ◁ (τ (Uᘁ : C) ▷ U) ⊗≫ (U ⊗ K) ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 _

include hnat hmon hunit in
/-- The mirror image of `lax_hom_inv`, for families `U ⊗ K ⟶ K ⊗ U` and right duals. -/
theorem lax'_hom_inv (U : C) [HasRightDual U] : τ U ≫ laxInv' τ U = 𝟙 _ := by
  set V := HasRightDual.rightDual U
  have hm : τ (V ⊗ U) = 𝟙 _ ⊗≫ V ◁ τ U ⊗≫ τ V ▷ U ⊗≫ 𝟙 _ := by rw [hmon]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ τ U ≫ η_ U V ▷ (K ⊗ U)) ⊗≫ U ◁ (τ V ▷ U) ⊗≫
          (U ⊗ K) ◁ ε_ U V ⊗≫ 𝟙 _ := by simp only [laxInv']; monoidal
    _ = 𝟙 _ ⊗≫ η_ U V ▷ (U ⊗ K) ⊗≫ U ◁ (𝟙 _ ⊗≫ V ◁ τ U ⊗≫ τ V ▷ U ⊗≫ K ◁ ε_ U V :
          (V ⊗ U) ⊗ K ⟶ K ⊗ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ U V ▷ (U ⊗ K) ⊗≫ U ◁ (τ (V ⊗ U) ≫ K ◁ ε_ U V) ⊗≫ 𝟙 _ := by
          rw [hm]; monoidal
    _ = 𝟙 _ ⊗≫ η_ U V ▷ (U ⊗ K) ⊗≫ U ◁ (ε_ U V ▷ K ≫ τ (𝟙_ C)) ⊗≫ 𝟙 _ := by rw [hnat]
    _ = 𝟙 _ ⊗≫ (η_ U V ▷ U ⊗≫ U ◁ ε_ U V) ▷ K ⊗≫ 𝟙 _ := by rw [hunit]; monoidal
    _ = 𝟙 _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

include hnat hmon hunit in
/-- See `lax'_hom_inv`. -/
theorem lax'_inv_hom (U : C) [HasRightDual U] : laxInv' τ U ≫ τ U = 𝟙 _ := by
  set V := HasRightDual.rightDual U
  have hm : τ (U ⊗ V) = 𝟙 _ ⊗≫ U ◁ τ V ⊗≫ τ U ▷ V ⊗≫ 𝟙 _ := by rw [hmon]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ η_ U V ▷ (K ⊗ U) ⊗≫ U ◁ (τ V ▷ U) ⊗≫
          ((U ⊗ K) ◁ ε_ U V ≫ τ U ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by simp only [laxInv']; monoidal
    _ = 𝟙 _ ⊗≫ (η_ U V ▷ K ≫ (𝟙 _ ⊗≫ U ◁ τ V ⊗≫ τ U ▷ V ⊗≫ 𝟙 _ :
          (U ⊗ V) ⊗ K ⟶ K ⊗ (U ⊗ V))) ▷ U ⊗≫ (K ⊗ U) ◁ ε_ U V ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ U V ▷ K ≫ τ (U ⊗ V)) ▷ U ⊗≫ (K ⊗ U) ◁ ε_ U V ⊗≫ 𝟙 _ := by rw [hm]
    _ = 𝟙 _ ⊗≫ (τ (𝟙_ C) ≫ K ◁ η_ U V) ▷ U ⊗≫ (K ⊗ U) ◁ ε_ U V ⊗≫ 𝟙 _ := by rw [hnat]
    _ = 𝟙 _ ⊗≫ K ◁ (η_ U V ▷ U ⊗≫ U ◁ ε_ U V) ⊗≫ 𝟙 _ := by rw [hunit]; monoidal
    _ = 𝟙 _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end InvertibleLeft

/-! ### The unit component of a half-braiding -/

/-- The component of a half-braiding at `𝟙` is given by the unitors. -/
theorem halfBraiding_unit {X : C} (γ : HalfBraiding X) :
    (γ.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  have h := γ.naturality (λ_ (𝟙_ C)).hom
  rw [γ.monoidal] at h
  have h' : (X ◁ (λ_ (𝟙_ C)).hom ≫ (γ.β (𝟙_ C)).hom) ≫ ((λ_ X).hom ≫ (ρ_ X).inv ≫
      (γ.β (𝟙_ C)).hom) = (X ◁ (λ_ (𝟙_ C)).hom ≫ (γ.β (𝟙_ C)).hom) ≫ 𝟙 _ := by
    rw [Category.comp_id, Category.assoc, h]
    simp only [whiskerRight_id, id_whiskerLeft]
    monoidal
  rw [cancel_epi] at h'
  rw [← cancel_epi ((λ_ X).hom ≫ (ρ_ X).inv), Category.assoc, h']
  simp

/-- Naturality of the inverse of a half-braiding. -/
theorem halfBraiding_inv_naturality {X : C} (γ : HalfBraiding X) {U U' : C} (g : U ⟶ U') :
    g ▷ X ≫ (γ.β U').inv = (γ.β U).inv ≫ X ◁ g := by
  rw [Iso.comp_inv_eq, Category.assoc, γ.naturality, Iso.inv_hom_id_assoc]

/-- The hexagon for the inverse of a half-braiding. -/
theorem halfBraiding_inv_monoidal {X : C} (γ : HalfBraiding X) (U U' : C) :
    (γ.β (U ⊗ U')).inv = 𝟙 _ ⊗≫ U ◁ (γ.β U').inv ⊗≫ (γ.β U).inv ▷ U' ⊗≫ 𝟙 _ := by
  apply Iso.inv_ext
  rw [γ.monoidal]
  calc
    _ = 𝟙 _ ⊗≫ (γ.β U).hom ▷ U' ⊗≫ U ◁ ((γ.β U').hom ≫ (γ.β U').inv) ⊗≫
          (γ.β U).inv ▷ U' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ := by
      rw [Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
      calc
        _ = 𝟙 _ ⊗≫ ((γ.β U).hom ≫ (γ.β U).inv) ▷ U' ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ := by rw [Iso.hom_inv_id, id_whiskerRight]; monoidal

/-! ### Right duals -/

section RightDual

open HasRightDual

variable {X : C} [HasRightDual X] (γ : HalfBraiding X)

/-- The half-braiding of the right dual, before knowing that it is invertible. -/
def dualσ (U : C) : (rightDual X) ⊗ U ⟶ U ⊗ (rightDual X) :=
  𝟙 _ ⊗≫ ((rightDual X) ⊗ U) ◁ η_ X (rightDual X) ⊗≫ (rightDual X) ◁ ((γ.β U).inv ▷ (rightDual X)) ⊗≫ ε_ X (rightDual X) ▷ (U ⊗ (rightDual X)) ⊗≫ 𝟙 _

/-- Two morphisms into `Z ⊗ (rightDual X)` agree if they agree after evaluation. -/
theorem ext_evaluation {A Z : C} {f g : A ⟶ Z ⊗ (rightDual X)}
    (h : f ▷ X ⊗≫ Z ◁ ε_ X (rightDual X) = g ▷ X ⊗≫ Z ◁ ε_ X (rightDual X)) : f = g := by
  apply (tensorRightHomEquiv A X (rightDual X) Z).symm.injective
  have h' : f ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ X (rightDual X) = g ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ X (rightDual X) := by
    simpa [monoidalComp] using h
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  rw [reassoc_of% h']

/-- The evaluation is compatible with `dualσ`. -/
theorem dualσ_evaluation (U : C) :
    dualσ γ U ▷ X ⊗≫ U ◁ ε_ X (rightDual X) = 𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).inv ⊗≫ ε_ X (rightDual X) ▷ U ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (((rightDual X) ⊗ U) ◁ η_ X (rightDual X)) ▷ X ⊗≫ ((rightDual X) ◁ ((γ.β U).inv ▷ (rightDual X))) ▷ X ⊗≫
          (ε_ X (rightDual X) ▷ (U ⊗ (rightDual X) ⊗ X) ≫ 𝟙_ C ◁ (U ◁ ε_ X (rightDual X))) ⊗≫ 𝟙 _ := by
      simp only [dualσ]; monoidal
    _ = 𝟙 _ ⊗≫ (((rightDual X) ⊗ U) ◁ η_ X (rightDual X)) ▷ X ⊗≫ (((rightDual X) ◁ (γ.β U).inv) ▷ ((rightDual X) ⊗ X) ≫
          ((rightDual X) ⊗ X ⊗ U) ◁ ε_ X (rightDual X)) ⊗≫ ε_ X (rightDual X) ▷ U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((rightDual X) ⊗ U) ◁ (η_ X (rightDual X) ▷ X ⊗≫ X ◁ ε_ X (rightDual X)) ⊗≫ (rightDual X) ◁ (γ.β U).inv ⊗≫
          ε_ X (rightDual X) ▷ U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- `dualσ` is natural. -/
theorem dualσ_naturality {U U' : C} (g : U ⟶ U') :
    (rightDual X) ◁ g ≫ dualσ γ U' = dualσ γ U ≫ g ▷ (rightDual X) := by
  apply ext_evaluation
  calc
    _ = 𝟙 _ ⊗≫ ((rightDual X) ◁ g) ▷ X ⊗≫ (dualσ γ U' ▷ X ⊗≫ U' ◁ ε_ X (rightDual X)) := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((rightDual X) ◁ g) ▷ X ⊗≫ (𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U').inv ⊗≫
          ε_ X (rightDual X) ▷ U' ⊗≫ 𝟙 _) := by rw [dualσ_evaluation]
    _ = 𝟙 _ ⊗≫ (rightDual X) ◁ (g ▷ X ≫ (γ.β U').inv) ⊗≫ ε_ X (rightDual X) ▷ U' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).inv ⊗≫
          (((rightDual X) ⊗ X) ◁ g ≫ ε_ X (rightDual X) ▷ U') ⊗≫ 𝟙 _ := by
      rw [halfBraiding_inv_naturality]; monoidal
    _ = 𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).inv ⊗≫ (ε_ X (rightDual X) ▷ U ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).inv ⊗≫ ε_ X (rightDual X) ▷ U ⊗≫ 𝟙 _ :
          ((rightDual X) ⊗ U) ⊗ X ⟶ U ⊗ 𝟙_ C) ⊗≫ g ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (dualσ γ U ▷ X ⊗≫ U ◁ ε_ X (rightDual X)) ⊗≫ g ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      rw [dualσ_evaluation]
    _ = 𝟙 _ ⊗≫ dualσ γ U ▷ X ⊗≫ (U ◁ ε_ X (rightDual X) ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- `dualσ` satisfies the hexagon. -/
theorem dualσ_monoidal (U U' : C) : dualσ γ (U ⊗ U') =
    (α_ _ _ _).inv ≫ dualσ γ U ▷ U' ≫ (α_ _ _ _).hom ≫ U ◁ dualσ γ U' ≫ (α_ _ _ _).inv := by
  apply ext_evaluation
  symm
  calc
    _ = 𝟙 _ ⊗≫ (dualσ γ U ▷ U') ▷ X ⊗≫ U ◁ (dualσ γ U' ▷ X ⊗≫ U' ◁ ε_ X (rightDual X)) ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (dualσ γ U ▷ U') ▷ X ⊗≫ U ◁ (𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U').inv ⊗≫
          ε_ X (rightDual X) ▷ U' ⊗≫ 𝟙 _) ⊗≫ 𝟙 _ := by rw [dualσ_evaluation]
    _ = 𝟙 _ ⊗≫ (dualσ γ U ▷ (U' ⊗ X) ≫ (U ⊗ (rightDual X)) ◁ (γ.β U').inv) ⊗≫
          U ◁ (ε_ X (rightDual X) ▷ U') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (((rightDual X) ⊗ U) ◁ (γ.β U').inv ≫ dualσ γ U ▷ (X ⊗ U')) ⊗≫
          U ◁ (ε_ X (rightDual X) ▷ U') ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((rightDual X) ⊗ U) ◁ (γ.β U').inv ⊗≫
          (dualσ γ U ▷ X ⊗≫ U ◁ ε_ X (rightDual X)) ▷ U' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((rightDual X) ⊗ U) ◁ (γ.β U').inv ⊗≫
          (𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).inv ⊗≫ ε_ X (rightDual X) ▷ U ⊗≫ 𝟙 _) ▷ U' ⊗≫
            𝟙 _ := by rw [dualσ_evaluation]
    _ = 𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β (U ⊗ U')).inv ⊗≫ ε_ X (rightDual X) ▷ (U ⊗ U') ⊗≫ 𝟙 _ := by
      rw [halfBraiding_inv_monoidal]; monoidal
    _ = _ := by rw [dualσ_evaluation]; monoidal

/-- `dualσ` is unital. -/
theorem dualσ_unit : dualσ γ (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv := by
  have h : (γ.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
    apply Iso.inv_ext; rw [halfBraiding_unit]; simp
  apply ext_evaluation
  rw [dualσ_evaluation, h]
  monoidal

end RightDual


/-! ### Left duals -/

section LeftDual

open HasLeftDual

variable {X : C} [HasLeftDual X] (γ : HalfBraiding X)

/-- The inverse half-braiding of the left dual, before knowing that it is invertible. -/
def dualτ (U : C) : U ⊗ (leftDual X) ⟶ (leftDual X) ⊗ U :=
  𝟙 _ ⊗≫ η_ (leftDual X) X ▷ (U ⊗ (leftDual X)) ⊗≫ (leftDual X) ◁ ((γ.β U).hom ▷ (leftDual X)) ⊗≫
    ((leftDual X) ⊗ U) ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _

/-- Two morphisms into `ᘁX ⊗ Z` agree if they agree after evaluation. -/
theorem ext_evaluation' {A Z : C} {f g : A ⟶ (leftDual X) ⊗ Z}
    (h : X ◁ f ⊗≫ ε_ (leftDual X) X ▷ Z = X ◁ g ⊗≫ ε_ (leftDual X) X ▷ Z) : f = g := by
  apply (tensorLeftHomEquiv A (leftDual X) X Z).symm.injective
  have h' : X ◁ f ≫ (α_ _ _ _).inv ≫ ε_ (leftDual X) X ▷ Z =
      X ◁ g ≫ (α_ _ _ _).inv ≫ ε_ (leftDual X) X ▷ Z := by
    simpa [monoidalComp] using h
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  rw [reassoc_of% h']

/-- The evaluation is compatible with `dualτ`. -/
theorem dualτ_evaluation (U : C) :
    X ◁ dualτ γ U ⊗≫ ε_ (leftDual X) X ▷ U =
      𝟙 _ ⊗≫ (γ.β U).hom ▷ (leftDual X) ⊗≫ U ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (leftDual X) X ▷ (U ⊗ (leftDual X))) ⊗≫
          X ◁ ((leftDual X) ◁ ((γ.β U).hom ▷ (leftDual X))) ⊗≫
          ((X ⊗ (leftDual X)) ◁ (U ◁ ε_ (leftDual X) X) ≫ ε_ (leftDual X) X ▷ (U ⊗ 𝟙_ C)) ⊗≫
            𝟙 _ := by simp only [dualτ]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (leftDual X) X ▷ (U ⊗ (leftDual X))) ⊗≫
          ((X ⊗ (leftDual X)) ◁ ((γ.β U).hom ▷ (leftDual X)) ≫
            ε_ (leftDual X) X ▷ ((U ⊗ X) ⊗ (leftDual X))) ⊗≫ U ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ (leftDual X) X ⊗≫ ε_ (leftDual X) X ▷ X) ▷ (U ⊗ (leftDual X)) ⊗≫
          (γ.β U).hom ▷ (leftDual X) ⊗≫ U ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- `dualτ` is natural. -/
theorem dualτ_naturality {U U' : C} (g : U ⟶ U') :
    g ▷ (leftDual X) ≫ dualτ γ U' = dualτ γ U ≫ (leftDual X) ◁ g := by
  apply ext_evaluation'
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (g ▷ (leftDual X)) ⊗≫ (X ◁ dualτ γ U' ⊗≫ ε_ (leftDual X) X ▷ U') := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (g ▷ (leftDual X)) ⊗≫ (𝟙 _ ⊗≫ (γ.β U').hom ▷ (leftDual X) ⊗≫
          U' ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _) := by rw [dualτ_evaluation]
    _ = 𝟙 _ ⊗≫ (X ◁ g ≫ (γ.β U').hom) ▷ (leftDual X) ⊗≫ U' ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (γ.β U).hom ▷ (leftDual X) ⊗≫
          (g ▷ (X ⊗ (leftDual X)) ≫ U' ◁ ε_ (leftDual X) X) ⊗≫ 𝟙 _ := by
      rw [HalfBraiding.naturality]; monoidal
    _ = 𝟙 _ ⊗≫ (γ.β U).hom ▷ (leftDual X) ⊗≫ (U ◁ ε_ (leftDual X) X ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (γ.β U).hom ▷ (leftDual X) ⊗≫ U ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _ :
          X ⊗ U ⊗ (leftDual X) ⟶ 𝟙_ C ⊗ U) ⊗≫ 𝟙_ C ◁ g ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ dualτ γ U ⊗≫ ε_ (leftDual X) X ▷ U) ⊗≫ 𝟙_ C ◁ g ⊗≫ 𝟙 _ := by
      rw [dualτ_evaluation]
    _ = 𝟙 _ ⊗≫ X ◁ dualτ γ U ⊗≫ ((X ⊗ (leftDual X)) ◁ g ≫ ε_ (leftDual X) X ▷ U') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by monoidal

/-- `dualτ` satisfies the hexagon for inverse half-braidings. -/
theorem dualτ_monoidal (U U' : C) : dualτ γ (U ⊗ U') =
    (α_ _ _ _).hom ≫ U ◁ dualτ γ U' ≫ (α_ _ _ _).inv ≫ dualτ γ U ▷ U' ≫ (α_ _ _ _).hom := by
  apply ext_evaluation'
  symm
  calc
    _ = 𝟙 _ ⊗≫ (X ⊗ U) ◁ dualτ γ U' ⊗≫ (X ◁ dualτ γ U ⊗≫ ε_ (leftDual X) X ▷ U) ▷ U' ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ U) ◁ dualτ γ U' ⊗≫ (𝟙 _ ⊗≫ (γ.β U).hom ▷ (leftDual X) ⊗≫
          U ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _) ▷ U' ⊗≫ 𝟙 _ := by rw [dualτ_evaluation]
    _ = 𝟙 _ ⊗≫ ((X ⊗ U) ◁ dualτ γ U' ≫ (γ.β U).hom ▷ ((leftDual X) ⊗ U')) ⊗≫
          U ◁ (ε_ (leftDual X) X ▷ U') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((γ.β U).hom ▷ (U' ⊗ (leftDual X)) ≫ (U ⊗ X) ◁ dualτ γ U') ⊗≫
          U ◁ (ε_ (leftDual X) X ▷ U') ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (γ.β U).hom ▷ (U' ⊗ (leftDual X)) ⊗≫
          U ◁ (X ◁ dualτ γ U' ⊗≫ ε_ (leftDual X) X ▷ U') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (γ.β U).hom ▷ (U' ⊗ (leftDual X)) ⊗≫
          U ◁ (𝟙 _ ⊗≫ (γ.β U').hom ▷ (leftDual X) ⊗≫ U' ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _) ⊗≫ 𝟙 _ := by
      rw [dualτ_evaluation]
    _ = 𝟙 _ ⊗≫ (γ.β (U ⊗ U')).hom ▷ (leftDual X) ⊗≫ (U ⊗ U') ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _ := by
      rw [γ.monoidal]; monoidal
    _ = _ := by rw [dualτ_evaluation]; monoidal

/-- `dualτ` is unital. -/
theorem dualτ_unit : dualτ γ (𝟙_ C) = (λ_ _).hom ≫ (ρ_ _).inv := by
  apply ext_evaluation'
  rw [dualτ_evaluation, halfBraiding_unit]
  monoidal

/-- The coevaluation is compatible with `dualτ`. -/
theorem dualτ_coevaluation (U : C) :
    (𝟙 _ ⊗≫ U ◁ η_ (leftDual X) X ⊗≫ dualτ γ U ▷ X : 𝟙_ C ⊗ U ⟶ ((leftDual X) ⊗ U) ⊗ X) =
      𝟙 _ ⊗≫ η_ (leftDual X) X ▷ U ⊗≫ (leftDual X) ◁ (γ.β U).hom ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (U ◁ η_ (leftDual X) X) ≫ η_ (leftDual X) X ▷ (U ⊗ ((leftDual X) ⊗ X))) ⊗≫
          ((leftDual X) ◁ ((γ.β U).hom ▷ (leftDual X))) ▷ X ⊗≫
          (((leftDual X) ⊗ U) ◁ ε_ (leftDual X) X) ▷ X ⊗≫ 𝟙 _ := by simp only [dualτ]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (leftDual X) X ▷ U ⊗≫ (((leftDual X) ⊗ (X ⊗ U)) ◁ η_ (leftDual X) X ≫
          ((leftDual X) ◁ (γ.β U).hom) ▷ ((leftDual X) ⊗ X)) ⊗≫
          (((leftDual X) ⊗ U) ◁ ε_ (leftDual X) X) ▷ X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (leftDual X) X ▷ U ⊗≫ (leftDual X) ◁ (γ.β U).hom ⊗≫
          ((leftDual X) ⊗ U) ◁ (X ◁ η_ (leftDual X) X ⊗≫ ε_ (leftDual X) X ▷ X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end LeftDual

section Rigid

variable [RigidCategory C]

open HasRightDual

/-- The half-braiding of the right dual of a central object. -/
@[simps]
def dualHalfBraiding {X : C} (γ : HalfBraiding X) : HalfBraiding (rightDual X) where
  β U :=
    { hom := dualσ γ U
      inv := laxInv (dualσ γ) U
      hom_inv_id := lax_hom_inv _ (dualσ_naturality γ) (dualσ_monoidal γ) (dualσ_unit γ) U
      inv_hom_id := lax_inv_hom _ (dualσ_naturality γ) (dualσ_monoidal γ) (dualσ_unit γ) U }
  monoidal := dualσ_monoidal γ
  naturality := dualσ_naturality γ

/-- The right dual of a central object. -/
def dualObj (X : Center C) : Center C := ⟨rightDual X.1, dualHalfBraiding X.2⟩

/-- The evaluation `X* ⊗ X ⟶ 𝟙` commutes with the half-braidings. -/
theorem ev_comm {X : C} (γ : HalfBraiding X) (U : C) :
    ε_ X (rightDual X) ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) =
      ((α_ _ _ _).hom ≫ (rightDual X) ◁ (γ.β U).hom ≫ (α_ _ _ _).inv ≫ dualσ γ U ▷ X ≫
        (α_ _ _ _).hom) ≫ U ◁ ε_ X (rightDual X) := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).hom ⊗≫
            (dualσ γ U ▷ X ⊗≫ U ◁ ε_ X (rightDual X)) := by monoidal
      _ = 𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).hom ⊗≫ (𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).inv ⊗≫
            ε_ X (rightDual X) ▷ U ⊗≫ 𝟙 _) := by rw [dualσ_evaluation]
      _ = 𝟙 _ ⊗≫ (rightDual X) ◁ ((γ.β U).hom ≫ (γ.β U).inv) ⊗≫
            ε_ X (rightDual X) ▷ U ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
/-- The coevaluation `𝟙 ⟶ X ⊗ X*` commutes with the half-braidings. -/
theorem coev_comm {X : C} (γ : HalfBraiding X) (U : C) :
    η_ X (rightDual X) ▷ U ≫ ((α_ _ _ _).hom ≫ X ◁ dualσ γ U ≫ (α_ _ _ _).inv ≫
      (γ.β U).hom ▷ (rightDual X) ≫ (α_ _ _ _).hom) =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X (rightDual X) := by
    rw [← cancel_mono (α_ U X (rightDual X)).inv]
    apply ext_evaluation
    calc
      _ = 𝟙 _ ⊗≫ (η_ X (rightDual X) ▷ U) ▷ X ⊗≫ (X ◁ dualσ γ U) ▷ X ⊗≫
            ((γ.β U).hom ▷ ((rightDual X) ⊗ X) ≫ (U ⊗ X) ◁ ε_ X (rightDual X)) ⊗≫
              𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ X (rightDual X) ▷ U) ▷ X ⊗≫
            X ◁ (dualσ γ U ▷ X ⊗≫ U ◁ ε_ X (rightDual X)) ⊗≫ (γ.β U).hom ⊗≫
              𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ X (rightDual X) ▷ U) ▷ X ⊗≫
            X ◁ (𝟙 _ ⊗≫ (rightDual X) ◁ (γ.β U).inv ⊗≫ ε_ X (rightDual X) ▷ U ⊗≫ 𝟙 _) ⊗≫
              (γ.β U).hom ⊗≫ 𝟙 _ := by rw [dualσ_evaluation]
      _ = 𝟙 _ ⊗≫ (η_ X (rightDual X) ▷ (U ⊗ X) ≫ (X ⊗ rightDual X) ◁ (γ.β U).inv) ⊗≫
            X ◁ ε_ X (rightDual X) ▷ U ⊗≫ (γ.β U).hom ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (γ.β U).inv ≫ η_ X (rightDual X) ▷ (X ⊗ U)) ⊗≫
            X ◁ ε_ X (rightDual X) ▷ U ⊗≫ (γ.β U).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (γ.β U).inv ⊗≫
            (η_ X (rightDual X) ▷ X ⊗≫ X ◁ ε_ X (rightDual X)) ▷ U ⊗≫
              (γ.β U).hom ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((γ.β U).inv ≫ (γ.β U).hom) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ U ◁ (η_ X (rightDual X) ▷ X ⊗≫ X ◁ ε_ X (rightDual X)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, ExactPairing.evaluation_coevaluation'']; monoidal
      _ = _ := by monoidal
/-- The evaluation of a central object, as a morphism in the center. -/
def ev (X : Center C) : dualObj X ⊗ X ⟶ 𝟙_ (Center C) :=
  CategoryTheory.Center.Hom.mk (ε_ X.1 (rightDual X.1)) (fun U => ev_comm X.2 U)

/-- The coevaluation of a central object, as a morphism in the center. -/
def coev (X : Center C) : 𝟙_ (Center C) ⟶ X ⊗ dualObj X :=
  CategoryTheory.Center.Hom.mk (η_ X.1 (rightDual X.1)) (fun U => coev_comm X.2 U)

@[simp] theorem ev_f (X : Center C) : (ev X).f = ε_ X.1 (rightDual X.1) := rfl
@[simp] theorem coev_f (X : Center C) : (coev X).f = η_ X.1 (rightDual X.1) := rfl

/-- A central object and its right dual form an exact pairing in the center. -/
instance exactPairing (X : Center C) : ExactPairing X (dualObj X) where
  coevaluation' := coev X
  evaluation' := ev X
  coevaluation_evaluation' := by
    ext
    simp only [CategoryTheory.Center.comp_f, CategoryTheory.Center.whiskerLeft_f,
      CategoryTheory.Center.whiskerRight_f, CategoryTheory.Center.associator_inv_f,
      CategoryTheory.Center.leftUnitor_inv_f, CategoryTheory.Center.rightUnitor_hom_f, ev_f,
      coev_f]
    exact ExactPairing.coevaluation_evaluation X.1 (rightDual X.1)
  evaluation_coevaluation' := by
    ext
    simp only [CategoryTheory.Center.comp_f, CategoryTheory.Center.whiskerLeft_f,
      CategoryTheory.Center.whiskerRight_f, CategoryTheory.Center.associator_hom_f,
      CategoryTheory.Center.leftUnitor_hom_f, CategoryTheory.Center.rightUnitor_inv_f, ev_f,
      coev_f]
    exact ExactPairing.evaluation_coevaluation X.1 (rightDual X.1)

instance (X : Center C) : HasRightDual X := ⟨dualObj X⟩

/-- The center of a rigid category is right rigid. -/
instance rightRigidCategory : RightRigidCategory (Center C) where

open HasLeftDual in
/-- The components of the half-braiding of the left dual. -/
@[simps]
def leftβ {X : C} (γ : HalfBraiding X) (U : C) : leftDual X ⊗ U ≅ U ⊗ leftDual X where
  hom := laxInv' (dualτ γ) U
  inv := dualτ γ U
  hom_inv_id := lax'_inv_hom _ (dualτ_naturality γ) (dualτ_monoidal γ) (dualτ_unit γ) U
  inv_hom_id := lax'_hom_inv _ (dualτ_naturality γ) (dualτ_monoidal γ) (dualτ_unit γ) U

open HasLeftDual in
/-- The half-braiding of the left dual of a central object. -/
@[simps]
def leftHalfBraiding {X : C} (γ : HalfBraiding X) : HalfBraiding (leftDual X) where
  β := leftβ γ
  monoidal U U' := by
    rw [← cancel_mono (leftβ γ (U ⊗ U')).inv, Iso.hom_inv_id, leftβ_inv, dualτ_monoidal,
      ← leftβ_inv γ U, ← leftβ_inv γ U']
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
      hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
  naturality {U U'} g := by
    rw [← cancel_mono (leftβ γ U').inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc, leftβ_inv, dualτ_naturality, ← leftβ_inv, Iso.hom_inv_id_assoc]

open HasLeftDual in
/-- The left dual of a central object. -/
def leftObj (X : Center C) : Center C := ⟨leftDual X.1, leftHalfBraiding X.2⟩

open HasLeftDual in
/-- The evaluation of the left dual commutes with the half-braidings. -/
theorem evL_comm {X : C} (γ : HalfBraiding X) (U : C) :
    ε_ (leftDual X) X ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) =
      ((α_ _ _ _).hom ≫ X ◁ ((leftHalfBraiding γ).β U).hom ≫ (α_ _ _ _).inv ≫
        (γ.β U).hom ▷ (leftDual X) ≫ (α_ _ _ _).hom) ≫ U ◁ ε_ (leftDual X) X := by
  have h := lax'_inv_hom _ (dualτ_naturality γ) (dualτ_monoidal γ) (dualτ_unit γ) U
  symm
  calc
    _ = 𝟙 _ ⊗≫ X ◁ laxInv' (dualτ γ) U ⊗≫ (𝟙 _ ⊗≫ (γ.β U).hom ▷ (leftDual X) ⊗≫
          U ◁ ε_ (leftDual X) X ⊗≫ 𝟙 _ : X ⊗ (U ⊗ (leftDual X)) ⟶ 𝟙_ C ⊗ U) ⊗≫ 𝟙 _ := by
      simp only [leftHalfBraiding_β, leftβ_hom]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ laxInv' (dualτ γ) U ⊗≫ (X ◁ dualτ γ U ⊗≫ ε_ (leftDual X) X ▷ U) ⊗≫ 𝟙 _ := by
      rw [dualτ_evaluation]
    _ = 𝟙 _ ⊗≫ X ◁ (laxInv' (dualτ γ) U ≫ dualτ γ U) ⊗≫ ε_ (leftDual X) X ▷ U ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [h]; monoidal

open HasLeftDual in
/-- The coevaluation of the left dual commutes with the half-braidings. -/
theorem coevL_comm {X : C} (γ : HalfBraiding X) (U : C) :
    η_ (leftDual X) X ▷ U ≫ ((α_ _ _ _).hom ≫ (leftDual X) ◁ (γ.β U).hom ≫ (α_ _ _ _).inv ≫
      ((leftHalfBraiding γ).β U).hom ▷ X ≫ (α_ _ _ _).hom) =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ (leftDual X) X := by
  have h := lax'_hom_inv _ (dualτ_naturality γ) (dualτ_monoidal γ) (dualτ_unit γ) U
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ η_ (leftDual X) X ▷ U ⊗≫ (leftDual X) ◁ (γ.β U).hom ⊗≫ 𝟙 _ :
          𝟙_ C ⊗ U ⟶ ((leftDual X) ⊗ U) ⊗ X) ⊗≫ laxInv' (dualτ γ) U ▷ X ⊗≫ 𝟙 _ := by
      simp only [leftHalfBraiding_β, leftβ_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ U ◁ η_ (leftDual X) X ⊗≫ dualτ γ U ▷ X :
          𝟙_ C ⊗ U ⟶ ((leftDual X) ⊗ U) ⊗ X) ⊗≫ laxInv' (dualτ γ) U ▷ X ⊗≫ 𝟙 _ := by
      rw [dualτ_coevaluation]
    _ = 𝟙 _ ⊗≫ U ◁ η_ (leftDual X) X ⊗≫ (dualτ γ U ≫ laxInv' (dualτ γ) U) ▷ X ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [h]; monoidal

open HasLeftDual in
/-- The evaluation of a left dual, as a morphism in the center. -/
def evL (X : Center C) : X ⊗ leftObj X ⟶ 𝟙_ (Center C) :=
  CategoryTheory.Center.Hom.mk (ε_ (leftDual X.1) X.1) (fun U => evL_comm X.2 U)

open HasLeftDual in
/-- The coevaluation of a left dual, as a morphism in the center. -/
def coevL (X : Center C) : 𝟙_ (Center C) ⟶ leftObj X ⊗ X :=
  CategoryTheory.Center.Hom.mk (η_ (leftDual X.1) X.1) (fun U => coevL_comm X.2 U)

open HasLeftDual in
@[simp] theorem evL_f (X : Center C) : (evL X).f = ε_ (leftDual X.1) X.1 := rfl
open HasLeftDual in
@[simp] theorem coevL_f (X : Center C) : (coevL X).f = η_ (leftDual X.1) X.1 := rfl

open HasLeftDual in
/-- The left dual of a central object and the object form an exact pairing in the center. -/
instance exactPairingLeft (X : Center C) : ExactPairing (leftObj X) X where
  coevaluation' := coevL X
  evaluation' := evL X
  coevaluation_evaluation' := by
    ext
    simp only [CategoryTheory.Center.comp_f, CategoryTheory.Center.whiskerLeft_f,
      CategoryTheory.Center.whiskerRight_f, CategoryTheory.Center.associator_inv_f,
      CategoryTheory.Center.leftUnitor_inv_f, CategoryTheory.Center.rightUnitor_hom_f, evL_f,
      coevL_f]
    exact ExactPairing.coevaluation_evaluation (leftDual X.1) X.1
  evaluation_coevaluation' := by
    ext
    simp only [CategoryTheory.Center.comp_f, CategoryTheory.Center.whiskerLeft_f,
      CategoryTheory.Center.whiskerRight_f, CategoryTheory.Center.associator_hom_f,
      CategoryTheory.Center.leftUnitor_hom_f, CategoryTheory.Center.rightUnitor_inv_f, evL_f,
      coevL_f]
    exact ExactPairing.evaluation_coevaluation (leftDual X.1) X.1

instance (X : Center C) : HasLeftDual X := ⟨leftObj X⟩

/-- The center of a rigid category is left rigid. -/
instance leftRigidCategory : LeftRigidCategory (Center C) where

/-- The center of a rigid category is rigid [EGNO, Section 7.13]. -/
instance rigidCategory : RigidCategory (Center C) where

end Rigid

end TensorCategory.Center
