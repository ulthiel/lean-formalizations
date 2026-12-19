/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.UnitaryEnd
public import Ulthiel.TensorCategory.CenterSemisimple
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The unitary center

Let `C` be an abelian `ℂ`-linear rigid fusion category with a dagger structure for which the
monoidal structure is unitary (`UnitaryMonoidal`). The duals are not required to be compatible with
the dagger. A half-braiding `γ` on an object `X` of `C` is unitary if every component
`γ_U : X ⊗ U ≅ U ⊗ X` is unitary. The unitary center `Z₁*(C)` is the full subcategory of the center
`Z(C)` on the objects with unitary half-braiding [Müger 2003, Definition 6.1]. The dagger of `C`
restricts to it [Müger 2003, Lemma 6.2], and the inclusion `Z₁*(C) ⥤ Z(C)` is an equivalence
[Müger 2003, Theorem 6.4].

* `unitaryCenter C` is the property of objects of `Center C` with unitary half-braiding, and
  `UnitaryCenter C` is its full subcategory. It is closed under the tensor product and contains
  the unit, so Mathlib makes it a braided monoidal category and the inclusion
  `ObjectProperty.ι (unitaryCenter C)` a braided monoidal functor.
* `UnitaryCenter.dag` is the dagger of morphisms. `UnitaryCenter C` is abelian and, with this
  dagger, has the instances `Dagger`, `UnitaryMonoidal` and `UnitaryBraided`.
* `exists_iso_isUnitaryHalfBraiding`: every object of the center is isomorphic to an object with
  the same underlying object and a unitary half-braiding.
* `isEquivalence_unitaryCenter_ι`: the inclusion is an equivalence. Since the inclusion is braided
  monoidal, it is a braided monoidal equivalence.

## Comparison with the literature

* Müger states Theorem 6.4 as a monoidal equivalence. The inclusion is braided, so the equivalence
  is braided as well.
* Müger deduces Theorem 6.4 from the construction of Section 4, by replacing the idempotent
  attached to a central object with a similar orthogonal projection. The formal proof avoids this
  construction. For a half-braiding `γ` on `X`, a weighted sum over the simple objects `A` of
  partial traces of `γ_A ≫ γ_A†` is a positive definite endomorphism `H` of `X` that commutes with
  the half-braidings in the sense of `UnitaryAverage.average_conj`. Writing `H = g ≫ g†` with an
  automorphism `g`, the half-braiding transported along `g` is unitary. The weights are the
  scalars `ε_A† ≫ ε_A` of the evaluations, so the duals need not be normalized.

## Reference

* [Müger 2003] M. Müger, *From subfactors to categories and topology II: The quantum double of
  tensor categories and subfactors*, J. Pure Appl. Algebra 180 (2003), 159–219.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory

set_option linter.unusedSectionVars false

attribute [-instance] hasRightDualUnit

section Basic

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] [Dagger C]
  [UnitaryMonoidal C]

open UnitaryMonoidal

theorem UnitaryMonoidal.dag_associator_inv (P Q R : C) : dag (α_ P Q R).inv = (α_ P Q R).hom :=
  dag_iso_inv _ (dag_associator P Q R)

theorem UnitaryMonoidal.dag_leftUnitor_inv (P : C) : dag (λ_ P).inv = (λ_ P).hom :=
  dag_iso_inv _ (dag_leftUnitor P)

theorem UnitaryMonoidal.dag_rightUnitor_inv (P : C) : dag (ρ_ P).inv = (ρ_ P).hom :=
  dag_iso_inv _ (dag_rightUnitor P)

/-- A half-braiding is unitary if all its components are unitary [Müger 2003, Definition 6.1]. -/
def IsUnitaryHalfBraiding {X : C} (γ : HalfBraiding X) : Prop :=
  ∀ U : C, dag (γ.β U).hom = (γ.β U).inv

/-- The conjugate half-braiding `U ↦ (γ_U⁻¹)†` of a half-braiding `γ`. -/
@[simps]
def conjHalfBraiding {X : C} (γ : HalfBraiding X) : HalfBraiding X where
  β U :=
    { hom := dag (γ.β U).inv
      inv := dag (γ.β U).hom
      hom_inv_id := by rw [← Dagger.dag_comp, Iso.hom_inv_id, dag_id]
      inv_hom_id := by rw [← Dagger.dag_comp, Iso.inv_hom_id, dag_id] }
  monoidal U U' := by
    have h : (γ.β (U ⊗ U')).inv = (α_ U U' X).hom ≫ U ◁ (γ.β U').inv ≫ (α_ U X U').inv ≫
        (γ.β U).inv ▷ U' ≫ (α_ X U U').hom := by
      apply Iso.inv_ext
      rw [γ.monoidal]
      simp
    change dag (γ.β (U ⊗ U')).inv = (α_ X U U').inv ≫ dag (γ.β U).inv ▷ U' ≫ (α_ U X U').hom ≫
      U ◁ dag (γ.β U').inv ≫ (α_ U U' X).inv
    rw [h]
    simp only [Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, dag_associator,
      UnitaryMonoidal.dag_associator_inv, Category.assoc]
  naturality {U U'} f := by
    have h := Center.halfBraiding_inv_naturality γ (dag f)
    have h' := congrArg dag h
    simp only [Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, Dagger.dag_dag] at h'
    exact h'.symm

/-- A morphism `f : X ⟶ X` commutes with the half-braiding `γ` at `U` on the source and its
conjugate on the target if and only if `γ_U ≫ (U ◁ f) ≫ γ_U† = f ▷ U`. -/
theorem comm_conjHalfBraiding_iff {X : C} (γ : HalfBraiding X) (f : X ⟶ X) (U : C) :
    f ▷ U ≫ ((conjHalfBraiding γ).β U).hom = (γ.β U).hom ≫ U ◁ f ↔
      (γ.β U).hom ≫ U ◁ f ≫ dag (γ.β U).hom = f ▷ U := by
  simp only [conjHalfBraiding_β_hom]
  constructor
  · intro h
    rw [← Category.assoc, ← h, Category.assoc, ← Dagger.dag_comp, Iso.hom_inv_id, dag_id,
      Category.comp_id]
  · intro h
    rw [← h, Category.assoc, Category.assoc, ← Dagger.dag_comp, Iso.inv_hom_id, dag_id,
      Category.comp_id]

/-- The half-braiding transported along an isomorphism `e : X ≅ Y`. -/
@[simps]
def transportHalfBraiding {X Y : C} (γ : HalfBraiding X) (e : X ≅ Y) : HalfBraiding Y where
  β U := whiskerRightIso e.symm U ≪≫ γ.β U ≪≫ whiskerLeftIso U e
  monoidal U U' := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, γ.monoidal]
    calc _ = 𝟙 _ ⊗≫ e.inv ▷ U ▷ U' ⊗≫ (γ.β U).hom ▷ U' ⊗≫ U ◁ (γ.β U').hom ⊗≫ U ◁ U' ◁ e.hom ⊗≫
          𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ e.inv ▷ U ▷ U' ⊗≫ (γ.β U).hom ▷ U' ⊗≫ U ◁ ((e.hom ≫ e.inv) ▷ U') ⊗≫
          U ◁ (γ.β U').hom ⊗≫ U ◁ U' ◁ e.hom ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; monoidal
      _ = _ := by monoidal
  naturality f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
    rw [whisker_exchange_assoc, γ.naturality_assoc, ← whisker_exchange]
    simp only [Category.assoc]

end Basic

/-! ### Averaging -/

namespace UnitaryAverage

open Center (sandwich sandwich_dinat_left sandwich_dinat_right sandwich_sum sandwich_smul
  halfBraiding_inv_comp_evaluation cupL cupR frobA cupL_frobA)

section Loop

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [Dagger C] [UnitaryMonoidal C]

open UnitaryMonoidal

/-- The dagger of the coevaluation, an evaluation `A ⊗ A* ⟶ 𝟙`. -/
def uev (A : C) : A ⊗ Aᘁ ⟶ 𝟙_ C := dag (η_ A Aᘁ)

/-- The dagger of the evaluation, a coevaluation `𝟙 ⟶ A* ⊗ A`. -/
def ucoev (A : C) : 𝟙_ C ⟶ Aᘁ ⊗ A := dag (ε_ A Aᘁ)

theorem ucoev_uev (A : C) : ucoev A ▷ Aᘁ ⊗≫ Aᘁ ◁ uev A = ⊗𝟙.hom := by
  have h := congrArg dag (ExactPairing.coevaluation_evaluation A Aᘁ)
  simp only [Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, dag_associator_inv,
    dag_leftUnitor_inv, dag_rightUnitor, Category.assoc] at h
  calc _ = (ucoev A ▷ Aᘁ ≫ (α_ _ _ _).hom ≫ Aᘁ ◁ uev A) ≫ (ρ_ _).hom ≫ (λ_ _).inv ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [ucoev, uev, h]; monoidal

theorem uev_ucoev (A : C) : A ◁ ucoev A ⊗≫ uev A ▷ A = ⊗𝟙.hom := by
  have h := congrArg dag (ExactPairing.evaluation_coevaluation A Aᘁ)
  simp only [Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, dag_associator,
    dag_leftUnitor, dag_rightUnitor_inv, Category.assoc] at h
  calc _ = (A ◁ ucoev A ≫ (α_ _ _ _).inv ≫ uev A ▷ A) ≫ (λ_ _).hom ≫ (ρ_ _).inv ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [ucoev, uev, h]; monoidal

/-- The evaluation `uev` of `A`, attached to `U` on the right. -/
def capL (A U : C) : A ⊗ (Aᘁ ⊗ U) ⟶ U := 𝟙 _ ⊗≫ uev A ▷ U ⊗≫ 𝟙 _

/-- The evaluation `uev` of `A`, attached to `U` on the left. -/
def capR (A U : C) : (U ⊗ A) ⊗ Aᘁ ⟶ U := 𝟙 _ ⊗≫ U ◁ uev A ⊗≫ 𝟙 _

/-- The right partial trace over `A` with respect to `η_A` and `η_A†`. -/
def ptr {X Y A : C} (g : X ⊗ A ⟶ Y ⊗ A) : X ⟶ Y :=
  𝟙 _ ⊗≫ X ◁ η_ A Aᘁ ⊗≫ g ▷ Aᘁ ⊗≫ Y ◁ uev A ⊗≫ 𝟙 _

variable {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (f : X ⟶ Y)

/-- The partial trace over `A` of `f`, conjugated by the half-braidings at `A`. -/
def loop (A : C) : X ⟶ Y := ptr ((γ.β A).hom ≫ A ◁ f ≫ (δ.β A).inv)

/-- The loop of `f`, followed by the half-braiding of `Y`, as a sandwich. -/
theorem loop_whiskerRight_comp (A U : C) :
    loop γ δ f A ▷ U ≫ (δ.β U).hom =
      sandwich γ δ f A (Aᘁ ⊗ U) (cupL A U) (capL A U) := by
  have hn := δ.naturality (uev A ▷ U ≫ (λ_ U).hom)
  rw [δ.monoidal, δ.monoidal] at hn
  unfold loop sandwich cupL capL ptr
  rw [δ.monoidal (Aᘁ) U]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ η_ A Aᘁ) ▷ U ⊗≫ ((γ.β A).hom ▷ Aᘁ) ▷ U ⊗≫ ((A ◁ f) ▷ Aᘁ) ▷ U ⊗≫
          ((δ.β A).inv ▷ Aᘁ) ▷ U ⊗≫ (Y ◁ (uev A ▷ U ≫ (λ_ U).hom) ≫ (δ.β U).hom) ⊗≫ 𝟙 _ := by
      simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ A Aᘁ) ▷ U ⊗≫ ((γ.β A).hom ▷ Aᘁ) ▷ U ⊗≫ ((A ◁ f) ▷ Aᘁ) ▷ U ⊗≫
          (((δ.β A).inv ≫ (δ.β A).hom) ▷ Aᘁ) ▷ U ⊗≫ (A ◁ (δ.β Aᘁ).hom) ▷ U ⊗≫
            (A ⊗ Aᘁ) ◁ (δ.β U).hom ⊗≫ (uev A ▷ U) ▷ Y ⊗≫ 𝟙 _ := by
      rw [hn]; simp only [comp_whiskerRight]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- The half-braiding of `X`, followed by the loop of `f`, as a sandwich. -/
theorem halfBraiding_comp_whiskerLeft_loop (A U : C) :
    (γ.β U).hom ≫ U ◁ loop γ δ f A =
      sandwich γ δ f (U ⊗ A) Aᘁ (cupR A U) (capR A U) := by
  have he := halfBraiding_inv_comp_evaluation δ (uev A)
  unfold loop sandwich cupR capR ptr
  rw [γ.monoidal]
  calc
    _ = 𝟙 _ ⊗≫ ((γ.β U).hom ▷ 𝟙_ C ≫ (U ⊗ X) ◁ η_ A Aᘁ) ⊗≫ U ◁ ((γ.β A).hom ▷ Aᘁ) ⊗≫
          U ◁ ((A ◁ f) ▷ Aᘁ) ⊗≫ U ◁ ((δ.β A).inv ▷ Aᘁ ⊗≫ Y ◁ uev A) ⊗≫ 𝟙 _ := by
      simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ U) ◁ η_ A Aᘁ ≫ (γ.β U).hom ▷ (A ⊗ Aᘁ)) ⊗≫ U ◁ ((γ.β A).hom ▷ Aᘁ) ⊗≫
          U ◁ ((A ◁ f) ▷ Aᘁ) ⊗≫ U ◁ (𝟙 _ ⊗≫ A ◁ (δ.β Aᘁ).hom ⊗≫ uev A ▷ Y ⊗≫ 𝟙 _) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, he]
    _ = _ := by monoidal

/-! ### Frobenius reciprocity for sandwiches -/

/-- Moving the left strand of `b : A ⊗ M ⟶ U` to the other side. -/
def frobB (A : C) {U M : C} (b : A ⊗ M ⟶ U) : M ⟶ Aᘁ ⊗ U :=
  𝟙 _ ⊗≫ ucoev A ▷ M ⊗≫ Aᘁ ◁ b ⊗≫ 𝟙 _

/-- `frobB` is inverse to attaching the evaluation `uev`. -/
theorem frobB_capL (A : C) {U M : C} (b : A ⊗ M ⟶ U) : A ◁ frobB A b ≫ capL A U = b := by
  unfold capL frobB
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (ucoev A ▷ M) ⊗≫ ((A ⊗ Aᘁ) ◁ b ≫ uev A ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ ucoev A ⊗≫ uev A ▷ A) ▷ M ⊗≫ b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = b := by rw [uev_ucoev]; monoidal

/-- Every morphism into `A* ⊗ U` is in the image of `frobB`. -/
theorem frobB_whiskerLeft_comp_capL (A : C) {U M : C} (h : M ⟶ Aᘁ ⊗ U) :
    frobB A (A ◁ h ≫ capL A U) = h := by
  unfold capL frobB
  calc
    _ = 𝟙 _ ⊗≫ (ucoev A ▷ M ≫ (Aᘁ ⊗ A) ◁ h) ⊗≫ Aᘁ ◁ (uev A ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ h ⊗≫ (ucoev A ▷ Aᘁ ⊗≫ Aᘁ ◁ uev A) ▷ U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = h := by rw [ucoev_uev]; monoidal

/-- Frobenius reciprocity on the right. -/
theorem eq_whiskerRight_comp_capR (A T : C) {U : C} (b : A ⊗ Tᘁ ⟶ U) :
    b = (𝟙 _ ⊗≫ A ◁ ucoev T ⊗≫ b ▷ T ⊗≫ 𝟙 _ : A ⟶ U ⊗ T) ▷ Tᘁ ≫ capR T U := by
  unfold capR
  symm
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (ucoev T ▷ Tᘁ) ⊗≫ (b ▷ (T ⊗ Tᘁ) ≫ U ◁ uev T) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (ucoev T ▷ Tᘁ ⊗≫ Tᘁ ◁ uev T) ⊗≫ b ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = b := by rw [ucoev_uev]; monoidal

/-- A sandwich over `A ⊗ M` with `A` on the left is a sandwich over `A ⊗ (A* ⊗ U)`. -/
theorem sandwich_frob (A : C) {U M : C} (a : U ⟶ A ⊗ M) (b : A ⊗ M ⟶ U) :
    sandwich γ δ f A M a b =
      sandwich γ δ f A (Aᘁ ⊗ U) (cupL A U) (A ◁ (frobA A a ≫ frobB A b) ≫ capL A U) := by
  conv_lhs => rw [← cupL_frobA A a, ← frobB_capL A b]
  rw [sandwich_dinat_right, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- `frobB` is linear. -/
theorem frobB_eq_comp (A : C) {U M : C} (b : A ⊗ M ⟶ U) :
    frobB A b = ((λ_ M).inv ≫ ucoev A ▷ M ≫ (α_ _ _ _).hom) ≫ Aᘁ ◁ b := by
  unfold frobB; monoidal

/-- Closing the composite of the two Frobenius transforms with `ucoev T` and `ε_T` gives the
closure of `v ≫ u` with `ucoev A` and `ε_A`. -/
theorem close_frobB_comp_frobA (A T U : C) (u : U ⊗ T ⟶ A) (v : A ⟶ U ⊗ T) :
    ucoev T ≫ (frobB A (v ▷ Tᘁ ≫ capR T U) ≫ frobA A (cupR T U ≫ u ▷ Tᘁ)) ▷ T ≫ ε_ T Tᘁ =
      ucoev A ≫ Aᘁ ◁ (v ≫ u) ≫ ε_ A Aᘁ := by
  set P : 𝟙_ C ⟶ Aᘁ ⊗ (U ⊗ T) := ucoev A ≫ Aᘁ ◁ v
  set Q : Aᘁ ⊗ (U ⊗ T) ⟶ 𝟙_ C := Aᘁ ◁ u ≫ ε_ A Aᘁ
  have hR : ucoev A ≫ Aᘁ ◁ (v ≫ u) ≫ ε_ A Aᘁ = P ≫ Q := by
    simp only [P, Q, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hR]
  unfold frobB frobA cupR capR
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ucoev T ≫ P ▷ (Tᘁ ⊗ T)) ⊗≫ (Aᘁ ⊗ U) ◁ (uev T ▷ T) ⊗≫
        (Aᘁ ⊗ U) ◁ (η_ T Tᘁ ▷ T) ⊗≫ Q ▷ (Tᘁ ⊗ T) ⊗≫ ε_ T Tᘁ := by
        simp only [P, Q, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = 𝟙 _ ⊗≫ P ⊗≫ (Aᘁ ⊗ U) ◁ (T ◁ ucoev T ⊗≫ uev T ▷ T) ⊗≫
        (Aᘁ ⊗ U) ◁ (η_ T Tᘁ ▷ T) ⊗≫ Q ▷ (Tᘁ ⊗ T) ⊗≫ ε_ T Tᘁ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ P ⊗≫ (Aᘁ ⊗ U) ◁ (η_ T Tᘁ ▷ T) ⊗≫ (Q ▷ (Tᘁ ⊗ T) ≫ 𝟙_ C ◁ ε_ T Tᘁ) ⊗≫ 𝟙 _ := by
        rw [uev_ucoev]; monoidal
    _ = 𝟙 _ ⊗≫ P ⊗≫ (Aᘁ ⊗ U) ◁ (η_ T Tᘁ ▷ T ⊗≫ T ◁ ε_ T Tᘁ) ⊗≫ Q ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = P ≫ Q := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Loop

section Fusion

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusion ℂ C] [Dagger C]
  [UnitaryMonoidal C]

/-- The scalar `ε_A† ≫ ε_A` of an object `A`, where `ε_A` is the evaluation. For simple `A` it is a
positive real number. -/
def weight (A : C) : ℂ :=
  ((IsWeakFusion.isScalar_unit (k := ℂ) (C := C)).2 (ucoev A ≫ ε_ A Aᘁ)).choose

theorem weight_spec (A : C) : weight A • 𝟙 (𝟙_ C) = ucoev A ≫ ε_ A Aᘁ :=
  ((IsWeakFusion.isScalar_unit (k := ℂ) (C := C)).2 (ucoev A ≫ ε_ A Aᘁ)).choose_spec

theorem unit_scalar_injective {a b : ℂ} (h : a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C)) : a = b :=
  (IsWeakFusion.isScalar_unit (k := ℂ) (C := C)).1 h

theorem evaluation_ne_zero (A : C) (hA : 𝟙 A ≠ 0) : ε_ A Aᘁ ≠ 0 := by
  intro h
  have h3 := ExactPairing.evaluation_coevaluation A Aᘁ
  rw [h] at h3
  simp at h3
  apply hA
  rw [← cancel_epi (λ_ A).hom, ← cancel_mono (ρ_ A).inv]
  simp [← h3]

theorem weight_pos (A : C) [Simple A] : ∃ r : ℝ, 0 < r ∧ weight A = r := by
  have hne : ucoev A ≠ 0 := by
    intro h
    apply evaluation_ne_zero A (id_ne_zero A)
    have h' := congrArg dag h
    rwa [ucoev, Dagger.dag_dag, dag_zero] at h'
  obtain ⟨r, hr, h⟩ := Dagger.pos (ucoev A) hne
  refine ⟨r, hr, unit_scalar_injective (C := C) ?_⟩
  rw [weight_spec, ← h, ucoev, Dagger.dag_dag]

theorem weight_ne_zero (A : C) [Simple A] : weight A ≠ 0 := by
  obtain ⟨r, hr, h⟩ := weight_pos A
  rw [h]
  exact_mod_cast hr.ne'

/-- The composite of the two Frobenius transforms is scalar, with the scalar given by the
weights. -/
theorem frobB_comp_frobA (A T U : C) [Simple A] [Simple T]
    (u : U ⊗ T ⟶ A) (v : A ⟶ U ⊗ T) (c : ℂ) (hc : v ≫ u = c • 𝟙 A) :
    frobB A (v ▷ Tᘁ ≫ capR T U) ≫ frobA A (cupR T U ≫ u ▷ Tᘁ) =
      (c * weight A / weight T) • 𝟙 _ := by
  obtain ⟨x, hx⟩ := (IsSplit.isScalar (k := ℂ) (C := C) Tᘁ).2
    (frobB A (v ▷ Tᘁ ≫ capR T U) ≫ frobA A (cupR T U ≫ u ▷ Tᘁ))
  rw [← hx]
  congr 1
  have h1 := close_frobB_comp_frobA A T U u v
  rw [← hx, hc] at h1
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h1
  rw [← weight_spec, ← weight_spec, smul_smul, smul_smul] at h1
  have h2 : x * weight T = c * weight A := unit_scalar_injective h1
  rw [eq_div_iff (weight_ne_zero T), h2]

variable {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (f : X ⟶ Y)

/-- The sliding lemma: the loop `∑ wᵢ Xᵢ` can be slid across a strand `U`. -/
theorem sum_sandwich_eq (U : C) :
    ∑ T : SimpleClass C, weight T.rep •
        sandwich γ δ f (U ⊗ T.rep) T.repᘁ (cupR T.rep U) (capR T.rep U) =
      ∑ i : SimpleClass C, weight i.rep •
        sandwich γ δ f i.rep (i.repᘁ ⊗ U) (cupL i.rep U) (capL i.rep U) := by
  classical
  have : IsSemisimple C := (IsFusion.toIsWeakFusion (k := ℂ) (C := C)).toIsSemisimple
  choose ι hfin hdec u v hsum horth using fun T : SimpleClass C => exists_decomposition (U ⊗ T.rep)
  set β := fun (T i : SimpleClass C) (a : ι T i) =>
    frobA i.rep (cupR T.rep U ≫ u T i a ▷ T.repᘁ) with hβ
  set α := fun (T i : SimpleClass C) (a : ι T i) =>
    frobB i.rep (v T i a ▷ T.repᘁ ≫ capR T.rep U) with hα
  -- Decompose `U ⊗ T` into simple objects.
  have hR : ∀ T : SimpleClass C, sandwich γ δ f (U ⊗ T.rep) T.repᘁ (cupR T.rep U) (capR T.rep U) =
      ∑ i, ∑ a, sandwich γ δ f i.rep (i.repᘁ ⊗ U) (cupL i.rep U)
        (i.rep ◁ (β T i a ≫ α T i a) ≫ capL i.rep U) := by
    intro T
    conv_lhs => rw [← Category.id_comp (capR T.rep U), ← id_whiskerRight, ← hsum T,
      CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, sandwich_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, sandwich_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [comp_whiskerRight, Category.assoc, ← sandwich_dinat_left, sandwich_frob]
  -- The dual families.
  have hdual : ∀ (T i : SimpleClass C) (a b : ι T i),
      α T i a ≫ β T i b = if a = b then (weight i.rep / weight T.rep) • 𝟙 _ else 0 := by
    intro T i a b
    have hc : v T i a ≫ u T i b = (if a = b then (1 : ℂ) else 0) • 𝟙 _ := by
      rw [horth]; split_ifs <;> simp
    rw [hα, hβ]; dsimp only
    rw [frobB_comp_frobA i.rep T.rep U (u T i b) (v T i a) _ hc]
    split_ifs <;> simp
  have hΨ : ∀ i : SimpleClass C,
      ∑ T, ∑ a, weight T.rep • (β T i a ≫ α T i a) = weight i.rep • 𝟙 (i.repᘁ ⊗ U) := by
    intro i
    have hcomp := sum_comp_eq_id ℂ (J := SimpleClass C) (fun T => T.repᘁ)
      (fun T T' ⟨e⟩ => by
        obtain ⟨e1⟩ := nonempty_iso_dual_dual ℂ T.rep
        obtain ⟨e2⟩ := nonempty_iso_dual_dual ℂ T'.rep
        exact (SimpleClass.eq_iff T T').2 ⟨e1 ≪≫ dualIso e ≪≫ e2.symm⟩)
      (fun S hS => by
        obtain ⟨e1⟩ := nonempty_iso_dual_dual ℂ S
        exact ⟨SimpleClass.mk Sᘁ, ⟨e1 ≪≫ (dualIso (SimpleClass.repIso Sᘁ)).symm⟩⟩)
      (ι := fun T => ι T i) (v := fun T a => α T i a)
      (u := fun T a => (weight T.rep / weight i.rep) • β T i a)
      (fun T a b => by
        rw [Linear.comp_smul, hdual]
        split_ifs
        · rw [smul_smul, div_mul_div_cancel₀ (weight_ne_zero i.rep),
            div_self (weight_ne_zero T.rep), one_smul]
        · rw [smul_zero])
      (fun T h => by
        obtain ⟨c, hc⟩ := exists_eq_sum_of_decomposition (k := ℂ) (u T) (v T) (hsum T) i
          (𝟙 _ ⊗≫ i.rep ◁ ucoev T.rep ⊗≫ (i.rep ◁ h ≫ capL i.rep U) ▷ T.rep ⊗≫ 𝟙 _)
        refine ⟨c, ?_⟩
        conv_lhs => rw [← frobB_whiskerLeft_comp_capL i.rep h,
          eq_whiskerRight_comp_capR i.rep T.rep (i.rep ◁ h ≫ capL i.rep U), hc]
        simp only [hα, frobB_eq_comp, CategoryTheory.sum_whiskerRight, Preadditive.sum_comp,
          CategoryTheory.whiskerLeft_sum, Preadditive.comp_sum, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])
    simp only [Linear.smul_comp] at hcomp
    calc ∑ T, ∑ a, weight T.rep • (β T i a ≫ α T i a)
        = weight i.rep • ∑ T, ∑ a, (weight T.rep / weight i.rep) • (β T i a ≫ α T i a) := by
          simp only [Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun a _ => ?_
          rw [mul_div_cancel₀ _ (weight_ne_zero i.rep)]
      _ = _ := by rw [hcomp]
  calc _ = ∑ T, ∑ i, ∑ a, weight T.rep • sandwich γ δ f i.rep (i.repᘁ ⊗ U) (cupL i.rep U)
        (i.rep ◁ (β T i a ≫ α T i a) ≫ capL i.rep U) := by
        simp only [hR, Finset.smul_sum]
    _ = ∑ i, sandwich γ δ f i.rep (i.repᘁ ⊗ U) (cupL i.rep U)
        (i.rep ◁ (∑ T, ∑ a, weight T.rep • (β T i a ≫ α T i a)) ≫ capL i.rep U) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp, sandwich_sum,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, sandwich_smul]
    _ = _ := by
        simp only [hΨ, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
          Linear.smul_comp, Category.id_comp, sandwich_smul]

/-- The sum of the loops of `f` over representatives `Xᵢ` of the simple objects, weighted by
`weight Xᵢ`. -/
def average : X ⟶ Y := ∑ i : SimpleClass C, weight i.rep • loop γ δ f i.rep

/-- The average of a morphism commutes with the half-braidings. -/
theorem average_comm (U : C) :
    average γ δ f ▷ U ≫ (δ.β U).hom = (γ.β U).hom ≫ U ◁ average γ δ f := by
  simp only [average, CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Preadditive.sum_comp, loop_whiskerRight_comp, MonoidalLinear.whiskerLeft_smul,
    CategoryTheory.whiskerLeft_sum, Linear.comp_smul, Preadditive.comp_sum,
    halfBraiding_comp_whiskerLeft_loop]
  rw [sum_sandwich_eq γ δ f U]

end Fusion

end UnitaryAverage

/-! ### Every half-braiding is isomorphic to a unitary one -/

section Main

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusion ℂ C] [Dagger C]
  [UnitaryMonoidal C]

open UnitaryMonoidal UnitaryAverage

/-- The morphism `X ⟶ (A ⊗ X) ⊗ A*` whose composite with its dagger is a loop. -/
def UnitaryAverage.loopFactor {X : C} (γ : HalfBraiding X) (A : C) : X ⟶ (A ⊗ X) ⊗ Aᘁ :=
  (ρ_ X).inv ≫ X ◁ η_ A Aᘁ ≫ (α_ X A Aᘁ).inv ≫ (γ.β A).hom ▷ Aᘁ

theorem UnitaryAverage.loop_conjHalfBraiding {X : C} (γ : HalfBraiding X) (A : C) :
    loop γ (conjHalfBraiding γ) (𝟙 X) A = loopFactor γ A ≫ dag (loopFactor γ A) := by
  simp only [loop, loopFactor, conjHalfBraiding_β_inv, Dagger.dag_comp, dag_whiskerLeft,
    dag_whiskerRight, dag_associator_inv, dag_rightUnitor_inv, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  rw [UnitaryAverage.ptr, uev, comp_whiskerRight]
  monoidal

theorem UnitaryAverage.loopFactor_retraction {X : C} (γ : HalfBraiding X) (A : C) [Simple A] :
    ∃ r, loopFactor γ A ≫ r = 𝟙 X := by
  obtain ⟨c, hc, h⟩ := Dagger.pos (η_ A Aᘁ) (coevaluation_ne_zero ℂ A)
  refine ⟨(γ.β A).inv ▷ Aᘁ ≫ (α_ X A Aᘁ).hom ≫ X ◁ ((c : ℂ)⁻¹ • uev A) ≫ (ρ_ X).hom, ?_⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  calc _ = (ρ_ X).inv ≫ X ◁ (η_ A Aᘁ ≫ ((c : ℂ)⁻¹ • uev A)) ≫ (ρ_ X).hom := by
        simp only [loopFactor, Category.assoc, MonoidalCategory.whiskerLeft_comp]
        simp
    _ = 𝟙 X := by
        rw [Linear.comp_smul, uev, h, smul_smul, inv_mul_cancel₀ hc', one_smul]
        simp

/-- The average of the identity of `X`, from `γ` to the conjugate half-braiding, is positive
definite. -/
theorem UnitaryAverage.isPosDef_average {X : C} (γ : HalfBraiding X) :
    IsPosDef (average γ (conjHalfBraiding γ) (𝟙 X)) := by
  choose w hw hw' using fun i : SimpleClass C => weight_pos i.rep
  have hH : average γ (conjHalfBraiding γ) (𝟙 X) =
      ∑ i ∈ Finset.univ, (w i : ℂ) • (loopFactor γ i.rep ≫ dag (loopFactor γ i.rep)) := by
    simp only [average, hw', loop_conjHalfBraiding]
  rw [hH]
  have : Simple (𝟙_ C) := inferInstance
  obtain ⟨r, hr⟩ := loopFactor_retraction γ (SimpleClass.mk (𝟙_ C)).rep
  exact isPosDef_sum _ _ _ w (fun i _ => hw i) _ (Finset.mem_univ _) r hr

/-- The average `H` of the identity of `X`, from `γ` to the conjugate half-braiding, satisfies
`γ_U ≫ (U ◁ H) ≫ γ_U† = H ▷ U`. -/
theorem UnitaryAverage.average_conj {X : C} (γ : HalfBraiding X) (U : C) :
    (γ.β U).hom ≫ U ◁ average γ (conjHalfBraiding γ) (𝟙 X) ≫ dag (γ.β U).hom =
      average γ (conjHalfBraiding γ) (𝟙 X) ▷ U :=
  (comm_conjHalfBraiding_iff γ _ U).1 (average_comm γ (conjHalfBraiding γ) (𝟙 X) U)

/-- If `γ_U ≫ (U ◁ (g ≫ g†)) ≫ γ_U† = (g ≫ g†) ▷ U` for all `U`, then the half-braiding transported
along `g` is unitary. -/
theorem isUnitary_transportHalfBraiding {X : C} (γ : HalfBraiding X) (g : X ≅ X)
    (hg : ∀ U, (γ.β U).hom ≫ U ◁ (g.hom ≫ dag g.hom) ≫ dag (γ.β U).hom = (g.hom ≫ dag g.hom) ▷ U) :
    IsUnitaryHalfBraiding (transportHalfBraiding γ g) := by
  intro U
  set b := (transportHalfBraiding γ g).β U
  have h1 : b.hom ≫ dag b.hom = 𝟙 _ := by
    simp only [b, transportHalfBraiding_β, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
      whiskerLeftIso_hom, Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (hg U), ← comp_whiskerRight_assoc,
      ← comp_whiskerRight, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Dagger.dag_comp, Iso.inv_hom_id,
      dag_id, id_whiskerRight]
  calc dag b.hom = b.inv ≫ b.hom ≫ dag b.hom := by rw [Iso.inv_hom_id_assoc]
    _ = b.inv := by rw [h1, Category.comp_id]

/-- Every object of the center of a unitary fusion category is isomorphic to an object with the
same underlying object and a unitary half-braiding. This is the essential surjectivity in
[Müger 2003, Theorem 6.4]. -/
theorem exists_iso_isUnitaryHalfBraiding (Z : CategoryTheory.Center C) :
    ∃ γ : HalfBraiding Z.1, IsUnitaryHalfBraiding γ ∧ Nonempty (Z ≅ ⟨Z.1, γ⟩) := by
  have : IsSemisimple C := (IsFusion.toIsWeakFusion (k := ℂ) (C := C)).toIsSemisimple
  obtain ⟨g, hg⟩ := exists_iso_comp_dag_eq (isPosDef_average Z.2)
  refine ⟨transportHalfBraiding Z.2 g, isUnitary_transportHalfBraiding Z.2 g fun U => ?_, ⟨?_⟩⟩
  · rw [hg]; exact average_conj Z.2 U
  · let φ : Z ⟶ (⟨Z.1, transportHalfBraiding Z.2 g⟩ : CategoryTheory.Center C) :=
      ⟨g.hom, fun U => by simp⟩
    have : IsIso φ.f := inferInstanceAs (IsIso g.hom)
    exact CategoryTheory.Center.isoMk φ

end Main

/-! ### The unitary center -/

section UnitaryCenter

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Dagger C] [UnitaryMonoidal C]

open UnitaryMonoidal

/-- The dagger of the tensor product of two unitary components of half-braidings. -/
theorem dag_tensor_halfBraiding {X Y U : C} (a : X ⊗ U ≅ U ⊗ X) (b : Y ⊗ U ≅ U ⊗ Y)
    (ha : dag a.hom = a.inv) (hb : dag b.hom = b.inv) :
    dag ((α_ X Y U).hom ≫ X ◁ b.hom ≫ (α_ X U Y).inv ≫ a.hom ▷ Y ≫ (α_ U X Y).hom) =
      (α_ U X Y).inv ≫ a.inv ▷ Y ≫ (α_ X U Y).hom ≫ X ◁ b.inv ≫ (α_ X Y U).inv := by
  simp only [Dagger.dag_comp, dag_associator, dag_associator_inv, dag_whiskerLeft,
    dag_whiskerRight, ha, hb, Category.assoc]

/-- The objects of the center with unitary half-braiding [Müger 2003, Definition 6.1]. -/
def unitaryCenter : ObjectProperty (CategoryTheory.Center C) := fun Z => IsUnitaryHalfBraiding Z.2

instance : ObjectProperty.IsMonoidal (unitaryCenter C) where
  prop_unit U := by
    change dag ((λ_ U).hom ≫ (ρ_ U).inv) = (ρ_ U).hom ≫ (λ_ U).inv
    rw [Dagger.dag_comp, dag_rightUnitor_inv, dag_leftUnitor]
  prop_tensor Z W hZ hW U := by
    simp only [CategoryTheory.Center.tensor_β, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc]
    exact dag_tensor_halfBraiding C _ _ (hZ U) (hW U)

/-- The unitary center `Z₁*(C)`, the full braided monoidal subcategory of the center on the objects
with unitary half-braiding [Müger 2003, Definition 6.1]. -/
abbrev UnitaryCenter : Type _ := ObjectProperty.FullSubcategory (unitaryCenter C)

variable {C}

/-- The dagger of a morphism of central objects with unitary half-braidings is a morphism of
central objects [Müger 2003, Lemma 6.2]. -/
theorem dag_comm {Z W : CategoryTheory.Center C} (hZ : IsUnitaryHalfBraiding Z.2)
    (hW : IsUnitaryHalfBraiding W.2) (f : Z ⟶ W) (U : C) :
    dag f.f ▷ U ≫ (Z.2.β U).hom = (W.2.β U).hom ≫ U ◁ dag f.f := by
  have h := congrArg dag (f.comm U)
  simp only [Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, hZ U, hW U] at h
  rw [← cancel_epi (W.2.β U).inv, Iso.inv_hom_id_assoc, reassoc_of% h, Iso.inv_hom_id,
    Category.comp_id]

namespace UnitaryCenter

/-- The dagger of a morphism of the unitary center [Müger 2003, Lemma 6.2]. -/
def dag {Z W : UnitaryCenter C} (f : Z ⟶ W) : W ⟶ Z :=
  ObjectProperty.homMk ⟨Dagger.dag f.hom.f, dag_comm Z.property W.property f.hom⟩

@[simp]
theorem dag_hom_f {Z W : UnitaryCenter C} (f : Z ⟶ W) : (dag f).hom.f = Dagger.dag f.hom.f := rfl

theorem dag_dag {Z W : UnitaryCenter C} (f : Z ⟶ W) : dag (dag f) = f := by
  ext; simp [Dagger.dag_dag]

theorem dag_comp {Z W V : UnitaryCenter C} (f : Z ⟶ W) (g : W ⟶ V) :
    dag (f ≫ g) = dag g ≫ dag f := by
  ext; simp [Dagger.dag_comp]

theorem dag_id (Z : UnitaryCenter C) : dag (𝟙 Z) = 𝟙 Z := by
  ext; simp [TensorCategory.dag_id]

theorem dag_add {Z W : UnitaryCenter C} (f g : Z ⟶ W) : dag (f + g) = dag f + dag g := by
  ext
  change Dagger.dag (f.hom.f + g.hom.f) = Dagger.dag f.hom.f + Dagger.dag g.hom.f
  exact Dagger.dag_add _ _

theorem dag_smul {Z W : UnitaryCenter C} (c : ℂ) (f : Z ⟶ W) : dag (c • f) = star c • dag f := by
  ext
  change Dagger.dag (c • f.hom.f) = star c • Dagger.dag f.hom.f
  exact Dagger.dag_smul _ _

/-- The braiding of the unitary center is unitary. -/
theorem dag_hom_eq_inv {Z W : UnitaryCenter C} (e : Z ≅ W)
    (h : e.hom.hom.f ≫ Dagger.dag e.hom.hom.f = 𝟙 _) : dag e.hom = e.inv := by
  rw [← cancel_epi e.hom, Iso.hom_inv_id]
  ext
  exact h

theorem dag_braiding (Z W : UnitaryCenter C) : dag (β_ Z W).hom = (β_ Z W).inv := by
  apply dag_hom_eq_inv
  change (Z.obj.2.β W.obj.1).hom ≫ Dagger.dag (Z.obj.2.β W.obj.1).hom = 𝟙 _
  rw [Z.property W.obj.1, Iso.hom_inv_id]

end UnitaryCenter

end UnitaryCenter

/-! ### The inclusion of the unitary center is an equivalence -/

section Equivalence

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusion ℂ C] [Dagger C]
  [UnitaryMonoidal C]

/-- Every object of the center is isomorphic to an object of the unitary center. -/
instance essSurj_unitaryCenter_ι : (ObjectProperty.ι (unitaryCenter C)).EssSurj where
  mem_essImage Z := by
    obtain ⟨γ, hγ, ⟨e⟩⟩ := exists_iso_isUnitaryHalfBraiding Z
    exact ⟨⟨⟨Z.1, γ⟩, hγ⟩, ⟨e.symm⟩⟩

/-- The inclusion `Z₁*(C) ⥤ Z(C)` of the unitary center into the center of a unitary fusion
category is an equivalence [Müger 2003, Theorem 6.4]. Mathlib makes the inclusion of a full
monoidal subcategory a braided monoidal functor, so it is a braided monoidal equivalence. -/
instance isEquivalence_unitaryCenter_ι : (ObjectProperty.ι (unitaryCenter C)).IsEquivalence where

/-- The unitary center is equivalent to the center. -/
def unitaryCenterEquivalence : UnitaryCenter C ≌ CategoryTheory.Center C :=
  (ObjectProperty.ι (unitaryCenter C)).asEquivalence

instance : Limits.HasFiniteProducts (UnitaryCenter C) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (ObjectProperty.ι (unitaryCenter C))⟩

/-- The unitary center is abelian, since it is equivalent to the center. -/
instance : Abelian (UnitaryCenter C) := abelianOfEquivalence (ObjectProperty.ι (unitaryCenter C))

instance (Z W : UnitaryCenter C) : FiniteDimensional ℂ (Z ⟶ W) := by
  let F : (Z ⟶ W) →ₗ[ℂ] (Z.obj.1 ⟶ W.obj.1) :=
    { toFun := fun f => f.hom.f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective F fun f g h => ?_
  ext
  exact h

/-- For a nonzero morphism `f` from a simple object of the unitary center, `f ≫ f†` is a positive
multiple of the identity. -/
theorem UnitaryCenter.pos {T P : UnitaryCenter C} [Simple T] (f : T ⟶ P) (hf : f ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ f ≫ UnitaryCenter.dag f = (c : ℂ) • 𝟙 T := by
  have : IsSemisimple C := (IsFusion.toIsWeakFusion (k := ℂ) (C := C)).toIsSemisimple
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (f ≫ UnitaryCenter.dag f)
  have hcf : f.hom.f ≫ Dagger.dag f.hom.f = c • 𝟙 T.obj.1 := by
    have := congrArg (fun g => g.hom.f) hc
    exact this.symm
  have hF : f.hom.f ≠ 0 := fun h => hf (by ext; exact h)
  obtain ⟨i, s, hs⟩ : ∃ (i : SimpleClass C) (s : i.rep ⟶ T.obj.1), s ≫ f.hom.f ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (hom_ext_rep fun i s => by rw [h i s, Limits.comp_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, Limits.zero_comp])
  obtain ⟨d, hd, hd'⟩ := Dagger.pos (s ≫ f.hom.f) hs
  obtain ⟨e, he, he'⟩ := Dagger.pos s hs0
  have hcd : c * e = d := by
    have h1 : (s ≫ f.hom.f) ≫ Dagger.dag (s ≫ f.hom.f) = (c * e) • 𝟙 i.rep := by
      rw [Dagger.dag_comp, Category.assoc, reassoc_of% hcf, Linear.smul_comp, Category.id_comp,
        Linear.comp_smul, he', smul_smul]
    rw [hd'] at h1
    exact (smul_left_injective ℂ (id_ne_zero i.rep) h1).symm
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨d / e, div_pos hd he, ?_⟩
  rw [← hc]
  congr 1
  rw [Complex.ofReal_div, ← hcd, mul_div_cancel_right₀ _ he0]

/-- The dagger structure of the unitary center [Müger 2003, Lemma 6.2]. -/
instance dagger_unitaryCenter : Dagger (UnitaryCenter C) where
  dag := UnitaryCenter.dag
  dag_dag := UnitaryCenter.dag_dag
  dag_comp := UnitaryCenter.dag_comp
  dag_add := UnitaryCenter.dag_add
  dag_smul := UnitaryCenter.dag_smul
  pos := UnitaryCenter.pos

/-- The unitary center is a unitary monoidal category. -/
instance unitaryMonoidal_unitaryCenter : UnitaryMonoidal (UnitaryCenter C) where
  dag_whiskerLeft P _ _ f := by
    ext
    exact UnitaryMonoidal.dag_whiskerLeft P.obj.1 f.hom.f
  dag_whiskerRight f P := by
    ext
    exact UnitaryMonoidal.dag_whiskerRight f.hom.f P.obj.1
  dag_associator P Q R := by
    apply UnitaryCenter.dag_hom_eq_inv
    change (α_ P.obj.1 Q.obj.1 R.obj.1).hom ≫ Dagger.dag (α_ P.obj.1 Q.obj.1 R.obj.1).hom = 𝟙 _
    rw [UnitaryMonoidal.dag_associator, Iso.hom_inv_id]
  dag_leftUnitor P := by
    apply UnitaryCenter.dag_hom_eq_inv
    change (λ_ P.obj.1).hom ≫ Dagger.dag (λ_ P.obj.1).hom = 𝟙 _
    rw [UnitaryMonoidal.dag_leftUnitor, Iso.hom_inv_id]
  dag_rightUnitor P := by
    apply UnitaryCenter.dag_hom_eq_inv
    change (ρ_ P.obj.1).hom ≫ Dagger.dag (ρ_ P.obj.1).hom = 𝟙 _
    rw [UnitaryMonoidal.dag_rightUnitor, Iso.hom_inv_id]

/-- The unitary center is a unitary braided category. -/
instance unitaryBraided_unitaryCenter : UnitaryBraided (UnitaryCenter C) where
  dag_braiding := UnitaryCenter.dag_braiding

end Equivalence

end TensorCategory
