/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Pivotal

/-!
# Partial traces

Let `C` be a rigid monoidal category with a pivotal structure. We define the pivotal evaluation
`A ⊗ A* ⟶ 𝟙` and coevaluation `𝟙 ⟶ A* ⊗ A`, and the right partial trace `ptr g : X ⟶ Y` of a
morphism `g : X ⊗ A ⟶ Y ⊗ A`. Partial traces are natural, cyclic, and the trace `Tr^L(a f)`
[EGNO, Definition 4.7.1] of an endomorphism `f` of `X ⊗ A` is the trace of its partial trace.

Partial traces enter the averaging operator of `Ulthiel.TensorCategory.CenterSemisimple` and the
study of the radical of the trace pairing in `Ulthiel.TensorCategory.Modular`. The proofs are our
own.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

attribute [-instance] hasRightDualUnit

/-! ### The pivotal pairing -/

/-- The exact pairing `(A*, A)` given by the pivotal structure. -/
@[instance_reducible]
def pivotalPairing (A : C) : ExactPairing Aᘁ A := exactPairingCongrRight (pivot A)

/-- The pivotal evaluation `A ⊗ A* ⟶ 𝟙`. -/
def pev (A : C) : A ⊗ Aᘁ ⟶ 𝟙_ C := (pivot A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ

/-- The pivotal coevaluation `𝟙 ⟶ A* ⊗ A`. -/
def pcoev (A : C) : 𝟙_ C ⟶ Aᘁ ⊗ A := η_ Aᘁ (Aᘁ)ᘁ ≫ Aᘁ ◁ (pivot A).inv

/-- The pivotal evaluation is the evaluation of `pivotalPairing`. -/
theorem pev_eq (A : C) : pev A = @ExactPairing.evaluation C _ _ Aᘁ A (pivotalPairing A) := rfl

/-- The pivotal coevaluation is the coevaluation of `pivotalPairing`. -/
theorem pcoev_eq (A : C) : pcoev A = @ExactPairing.coevaluation C _ _ Aᘁ A (pivotalPairing A) :=
  rfl

/-- A zigzag identity for the pivotal pairing. -/
theorem pcoev_pev (A : C) : pcoev A ▷ Aᘁ ⊗≫ Aᘁ ◁ pev A = ⊗𝟙.hom := by
  rw [pev_eq, pcoev_eq]
  exact @ExactPairing.evaluation_coevaluation'' C _ _ Aᘁ A (pivotalPairing A)

/-- A zigzag identity for the pivotal pairing. -/
theorem pev_pcoev (A : C) : A ◁ pcoev A ⊗≫ pev A ▷ A = ⊗𝟙.hom := by
  rw [pev_eq, pcoev_eq]
  exact @ExactPairing.coevaluation_evaluation'' C _ _ Aᘁ A (pivotalPairing A)

/-- The pivotal evaluation is dinatural. -/
theorem whiskerLeft_rightAdjointMate_pev {A B : C} (φ : A ⟶ B) :
    A ◁ rightAdjointMate φ ≫ pev A = φ ▷ Bᘁ ≫ pev B := by
  unfold pev
  rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    ← pivot_naturality, comp_whiskerRight_assoc]

/-- The left dimension is the pivotal evaluation after the coevaluation. -/
theorem leftDim_eq (A : C) : leftDim C A = η_ A Aᘁ ≫ pev A := by
  simp [leftDim, leftTrace, qtrace, pev]

/-! ### Partial traces -/

/-- The right partial trace over `A` of a morphism `X ⊗ A ⟶ Y ⊗ A`. -/
def ptr {X Y A : C} (g : X ⊗ A ⟶ Y ⊗ A) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ A Aᘁ ≫ (α_ _ _ _).inv ≫ g ▷ Aᘁ ≫ (α_ _ _ _).hom ≫ Y ◁ pev A ≫ (ρ_ Y).hom

/-- The partial trace in monoidal composition notation. -/
theorem ptr_eq {X Y A : C} (g : X ⊗ A ⟶ Y ⊗ A) :
    ptr g = 𝟙 _ ⊗≫ X ◁ η_ A Aᘁ ⊗≫ g ▷ Aᘁ ⊗≫ Y ◁ pev A ⊗≫ 𝟙 _ := by
  simp [ptr, monoidalComp]

/-- Partial traces are natural in the target. -/
theorem ptr_comp_whiskerRight {X Y Z A : C} (g : X ⊗ A ⟶ Y ⊗ A) (v : Y ⟶ Z) :
    ptr (g ≫ v ▷ A) = ptr g ≫ v := by
  simp only [ptr, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

/-- Partial traces are natural in the source. -/
theorem ptr_whiskerRight_comp {W X Y A : C} (u : W ⟶ X) (g : X ⊗ A ⟶ Y ⊗ A) :
    ptr (u ▷ A ≫ g) = u ≫ ptr g := by
  rw [ptr, ptr, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- Partial traces are cyclic. -/
theorem ptr_cyclic {X Y A B : C} (φ : A ⟶ B) (g : X ⊗ B ⟶ Y ⊗ A) :
    ptr (X ◁ φ ≫ g) = ptr (g ≫ Y ◁ φ) := by
  rw [ptr_eq, ptr_eq]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (η_ A Aᘁ ≫ φ ▷ Aᘁ) ⊗≫ g ▷ Aᘁ ⊗≫ Y ◁ pev A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ B Bᘁ ⊗≫ ((X ⊗ B) ◁ rightAdjointMate φ ≫ g ▷ Aᘁ) ⊗≫
          Y ◁ pev A ⊗≫ 𝟙 _ := by rw [← coevaluation_comp_rightAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ B Bᘁ ⊗≫ g ▷ Bᘁ ⊗≫ Y ◁ (A ◁ rightAdjointMate φ ≫ pev A) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whiskerLeft_rightAdjointMate_pev]; monoidal

/-- The partial trace of a whiskered morphism. -/
theorem ptr_whiskerRight {X Y A : C} (f : X ⟶ Y) :
    ptr (f ▷ A) = f ≫ (ρ_ Y).inv ≫ Y ◁ leftDim C A ≫ (ρ_ Y).hom := by
  rw [← Category.comp_id (f ▷ A), ptr_whiskerRight_comp, ptr, leftDim_eq]
  simp

/-- The trace of a morphism of a tensor product is the trace of its partial trace. -/
theorem leftTrace_eq_leftTrace_ptr {X Y : C} (g : X ⊗ Y ⟶ X ⊗ Y) :
    leftTrace g = leftTrace (ptr g) := by
  set M : X ⊗ Y ⟶ (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ := g ≫ (pivot X).hom ▷ Y ≫ (Xᘁ)ᘁ ◁ (pivot Y).hom
  have hM : g ≫ (pivot (X ⊗ Y)).hom = M ≫ doubleDualTensorHom X Y := by
    rw [pivot_tensor, tensorHom_def]; simp [M]
  have h1 : leftTrace g = η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ M ▷ (X ⊗ Y)ᘁ ≫
      ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) ◁ (rightDualTensorIso X Y).hom ≫ ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) := by
    rw [leftTrace, qtrace, hM, comp_whiskerRight, Category.assoc,
      doubleDualTensorHom_comp_evaluation]
  have h2 : leftTrace g = η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ≫ M ▷ (Yᘁ ⊗ Xᘁ) ≫
      ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) := by
    rw [h1, ← whisker_exchange_assoc, ← Category.assoc, rightDualTensorIso,
      coevaluation_rightDualIso]
  rw [h2, coevaluation_tensor, evaluation_tensor, leftTrace, qtrace, ptr_eq]
  simp only [M, pev]
  calc
    _ = η_ X Xᘁ ⊗≫ X ◁ η_ Y Yᘁ ▷ Xᘁ ⊗≫ g ▷ (Yᘁ ⊗ Xᘁ) ⊗≫
          ((pivot X).hom ▷ (Y ⊗ Yᘁ) ≫ (Xᘁ)ᘁ ◁ ((pivot Y).hom ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ)) ▷ Xᘁ ⊗≫
            ε_ Xᘁ (Xᘁ)ᘁ := by
      simp only [comp_whiskerRight]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [comp_whiskerRight]; monoidal

end TensorCategory
