/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Kinks

Let `Z` and `W` be objects of a braided monoidal category. For morphisms `cup : 𝟙 ⟶ Z ⊗ W` and `cap : Z ⊗ W ⟶ 𝟙` we
consider the partial trace of the braiding of `Z` with itself with respect to `cup` and `cap`. This is the
endomorphism of `Z` given by a strand with a kink. The twist of a unitary braided fusion category
is built from kinks (`Ulthiel.TensorCategory.UnitaryRibbon`). The proofs are our own.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u
namespace TensorCategory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The right partial trace of the braiding of `Z` with itself. -/
def kink {Z W : C} (cup : 𝟙_ C ⟶ Z ⊗ W) (cap : Z ⊗ W ⟶ 𝟙_ C) : Z ⟶ Z :=
  (ρ_ Z).inv ≫ Z ◁ cup ≫ (α_ Z Z W).inv ≫ (β_ Z Z).hom ▷ W ≫ (α_ Z Z W).hom ≫ Z ◁ cap ≫ (ρ_ Z).hom

/-- The left partial trace of the braiding of `Z` with itself. -/
def kink' {Z W : C} (cup : 𝟙_ C ⟶ W ⊗ Z) (cap : W ⊗ Z ⟶ 𝟙_ C) : Z ⟶ Z :=
  (λ_ Z).inv ≫ cup ▷ Z ≫ (α_ W Z Z).hom ≫ W ◁ (β_ Z Z).hom ≫ (α_ W Z Z).inv ≫ cap ▷ Z ≫ (λ_ Z).hom

theorem kink_natural {T Z W : C} (f : T ⟶ Z) (p : Z ⟶ T) (cup : 𝟙_ C ⟶ Z ⊗ W) (cap : Z ⊗ W ⟶ 𝟙_ C) :
    f ≫ kink cup cap ≫ p = kink (cup ≫ p ▷ W) (f ▷ W ≫ cap) := by
  have h : f ▷ Z ≫ (β_ Z Z).hom ≫ p ▷ Z = T ◁ p ≫ (β_ T T).hom ≫ T ◁ f := by
    rw [BraidedCategory.braiding_naturality_left_assoc, whisker_exchange,
      BraidedCategory.braiding_naturality_right_assoc]
  have a : f ≫ (ρ_ Z).inv ≫ Z ◁ cup = (ρ_ T).inv ≫ T ◁ cup ≫ f ▷ (Z ⊗ W) := by
    rw [rightUnitor_inv_naturality_assoc, whisker_exchange]
  have b : Z ◁ cap ≫ (ρ_ Z).hom ≫ p = p ▷ (Z ⊗ W) ≫ T ◁ cap ≫ (ρ_ T).hom := by
    rw [← rightUnitor_naturality, whisker_exchange_assoc]
  calc f ≫ kink cup cap ≫ p = (ρ_ T).inv ≫ T ◁ cup ≫ (α_ T Z W).inv ≫
        (f ▷ Z ≫ (β_ Z Z).hom ≫ p ▷ Z) ▷ W ≫ (α_ T Z W).hom ≫ T ◁ cap ≫ (ρ_ T).hom := by
        unfold kink
        simp only [Category.assoc]
        rw [reassoc_of% a, b]
        monoidal
    _ = _ := by
        rw [h]; unfold kink; monoidal

theorem kink_dual {T W W' : C} (g : W' ⟶ W) (g' : W ⟶ W') (cup : 𝟙_ C ⟶ T ⊗ W') (cap : T ⊗ W' ⟶ 𝟙_ C) :
    kink (cup ≫ T ◁ g) (T ◁ g' ≫ cap) = kink cup (T ◁ (g ≫ g') ≫ cap) := by
  unfold kink
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

theorem kink_eq {Z W : C} (cup : 𝟙_ C ⟶ Z ⊗ W) (cap : Z ⊗ W ⟶ 𝟙_ C) :
    kink cup cap = (λ_ Z).inv ≫ cup ▷ Z ≫ (α_ Z W Z).hom ≫ Z ◁ ((β_ Z W).inv ≫ cap) ≫ (ρ_ Z).hom := by
  have h := BraidedCategory.braiding_naturality_right Z cup
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  have h2 : Z ◁ cup ≫ (α_ Z Z W).inv ≫ (β_ Z Z).hom ▷ W ≫ (α_ Z Z W).hom =
      (ρ_ Z).hom ≫ (λ_ Z).inv ≫ cup ▷ Z ≫ (α_ Z W Z).hom ≫ Z ◁ (β_ Z W).inv := by
    rw [← cancel_mono (Z ◁ (β_ Z W).hom), ← cancel_mono (α_ Z W Z).inv]
    simpa using h
  unfold kink
  rw [reassoc_of% h2]
  simp

theorem kink'_eq {Z W : C} (cup : 𝟙_ C ⟶ W ⊗ Z) (cap : W ⊗ Z ⟶ 𝟙_ C) :
    kink' cup cap = (ρ_ Z).inv ≫ Z ◁ cup ≫ (α_ Z W Z).inv ≫ ((β_ W Z).inv ≫ cap) ▷ Z ≫ (λ_ Z).hom := by
  have h := BraidedCategory.braiding_naturality_left cup Z
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  have h2 : cup ▷ Z ≫ (α_ W Z Z).hom ≫ W ◁ (β_ Z Z).hom ≫ (α_ W Z Z).inv =
      (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ cup ≫ (α_ Z W Z).inv ≫ (β_ W Z).inv ▷ Z := by
    rw [← cancel_mono ((β_ W Z).hom ▷ Z), ← cancel_mono (α_ Z W Z).hom]
    simpa using h
  unfold kink'
  rw [reassoc_of% h2]
  simp

/-- Both sides are the trace of the braiding. -/
theorem kink_trace {Z W : C} (cup : 𝟙_ C ⟶ Z ⊗ W) (cap : Z ⊗ W ⟶ 𝟙_ C) (cup' : 𝟙_ C ⟶ W ⊗ Z)
    (cap' : W ⊗ Z ⟶ 𝟙_ C) :
    cup' ≫ W ◁ kink cup cap ≫ cap' = cup ≫ kink' cup' cap' ▷ W ≫ cap := by
  unfold kink kink'
  calc _ = 𝟙 _ ⊗≫ (cup' ▷ 𝟙_ C ≫ (W ⊗ Z) ◁ cup) ⊗≫ W ◁ (β_ Z Z).hom ▷ W ⊗≫
        ((W ⊗ Z) ◁ cap ≫ cap' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ cup ≫ cup' ▷ (Z ⊗ W)) ⊗≫ W ◁ (β_ Z Z).hom ▷ W ⊗≫
        (cap' ▷ (Z ⊗ W) ≫ 𝟙_ C ◁ cap) ⊗≫ 𝟙 _ := by rw [whisker_exchange, whisker_exchange]
    _ = _ := by monoidal

/-- The morphism `𝟙 ⟶ X ⊗ Y ⊗ Y' ⊗ X'` given by `𝟙 ⟶ X ⊗ X'` and `𝟙 ⟶ Y ⊗ Y'`. -/
def tensorCup {X Y X' Y' : C} (cX : 𝟙_ C ⟶ X ⊗ X') (cY : 𝟙_ C ⟶ Y ⊗ Y') : 𝟙_ C ⟶ (X ⊗ Y) ⊗ (Y' ⊗ X') :=
  cX ≫ X ◁ (λ_ X').inv ≫ X ◁ cY ▷ X' ≫ X ◁ (α_ Y Y' X').hom ≫ (α_ X Y (Y' ⊗ X')).inv

/-- The morphism `X ⊗ Y ⊗ Y' ⊗ X' ⟶ 𝟙` given by `X ⊗ X' ⟶ 𝟙` and `Y ⊗ Y' ⟶ 𝟙`. -/
def tensorCap {X Y X' Y' : C} (dX : X ⊗ X' ⟶ 𝟙_ C) (dY : Y ⊗ Y' ⟶ 𝟙_ C) : (X ⊗ Y) ⊗ (Y' ⊗ X') ⟶ 𝟙_ C :=
  (α_ X Y (Y' ⊗ X')).hom ≫ X ◁ (α_ Y Y' X').inv ≫ X ◁ dY ▷ X' ≫ X ◁ (λ_ X').hom ≫ dX

/-- The kink of `X ⊗ Y` is given by the kinks of `X` and `Y` and the double braiding. -/
theorem kink_tensor {X Y X' Y' : C} (cX : 𝟙_ C ⟶ X ⊗ X') (dX : X ⊗ X' ⟶ 𝟙_ C) (cY : 𝟙_ C ⟶ Y ⊗ Y')
    (dY : Y ⊗ Y' ⟶ 𝟙_ C) :
    kink (tensorCup cX cY) (tensorCap dX dY) =
    (β_ X Y).hom ≫ Y ◁ kink cX dX ≫ (β_ Y X).hom ≫ X ◁ kink cY dY := by
  have yb := BraidedCategory.yang_baxter X Y X
  let K : Y ⟶ Y ⊗ Y ⊗ Y' := 𝟙 _ ⊗≫ Y ◁ cY ⊗≫ (β_ Y Y).hom ▷ Y' ⊗≫ 𝟙 _
  let L : Y ⊗ Y ⊗ Y' ⟶ Y := Y ◁ dY ⊗≫ 𝟙 _
  have hKL : K ≫ L = kink cY dY := by
    simp only [K, L]; unfold kink; monoidal
  calc kink (tensorCup cX cY) (tensorCap dX dY)
      = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ cX ⊗≫ ((X ⊗ Y ⊗ X) ◁ cY ≫ (X ◁ (β_ Y X).hom) ▷ (Y ⊗ Y')) ▷ X' ⊗≫
        (X ⊗ X) ◁ (β_ Y Y).hom ▷ Y' ▷ X' ⊗≫ (β_ X X).hom ▷ (Y ⊗ Y ⊗ Y') ▷ X' ⊗≫
        ((X ◁ (β_ X Y).hom) ▷ (Y ⊗ Y') ≫ (X ⊗ Y ⊗ X) ◁ dY) ▷ X' ⊗≫ (X ⊗ Y) ◁ dX ⊗≫ 𝟙 _ := by
        unfold kink tensorCup tensorCap
        rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ cX ⊗≫ (X ◁ (β_ Y X).hom) ▷ X' ⊗≫ ((X ⊗ X) ◁ K ≫
        (β_ X X).hom ▷ (Y ⊗ Y ⊗ Y')) ▷ X' ⊗≫
        (X ⊗ X ⊗ Y) ◁ dY ▷ X' ⊗≫ X ◁ (β_ X Y).hom ▷ X' ⊗≫ (X ⊗ Y) ◁ dX ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange (X ◁ (β_ X Y).hom) dY]
        simp only [K]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ cX ⊗≫ (X ◁ (β_ Y X).hom) ▷ X' ⊗≫ (β_ X X).hom ▷ Y ▷ X' ⊗≫
        X ◁ (X ◁ (K ≫ L) ≫ (β_ X Y).hom) ▷ X' ⊗≫ (X ⊗ Y) ◁ dX ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [L]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ cX ⊗≫ ((X ◁ (β_ Y X).hom ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫
        X ◁ (β_ X Y).hom)) ▷ X' ⊗≫ ((X ◁ kink cY dY) ▷ (X ⊗ X') ≫ (X ⊗ Y) ◁ dX) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right, hKL]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ Y) ◁ cX ≫ (β_ X Y).hom ▷ (X ⊗ X')) ⊗≫ Y ◁ (β_ X X).hom ▷ X' ⊗≫
        ((β_ Y X).hom ▷ (X ⊗ X') ≫ (X ⊗ Y) ◁ dX) ⊗≫ X ◁ kink cY dY := by
        rw [← yb, ← whisker_exchange]
        monoidal
    _ = _ := by
        rw [whisker_exchange, ← whisker_exchange (β_ Y X).hom dX]
        generalize kink cY dY = k
        unfold kink
        monoidal
end TensorCategory
