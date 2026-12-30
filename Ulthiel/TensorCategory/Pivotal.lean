/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Duals
public import Ulthiel.TensorCategory.Fusion
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Pivotal categories, traces and dimensions

A pivotal structure on a rigid monoidal category is an isomorphism of monoidal functors
`a_X : X ≅ X**` [EGNO, Definition 4.7.7]. With it, every endomorphism has a left and a right trace
in `End(𝟙)`, and every object has a left and a right dimension [EGNO, Definitions 4.7.1, 4.7.11].
Traces and dimensions enter the dimension of a fusion category, the S-matrix and the trace pairing
(`Ulthiel.TensorCategory.Modular`), and the averaging operator on the center
(`Ulthiel.TensorCategory.CenterSemisimple`).

## Conventions

* `X*` is the left dual of EGNO, which is Mathlib's `Xᘁ`, see `Ulthiel.TensorCategory.Duals`.
* The monoidal structure `X** ⊗ Y** ≅ (X ⊗ Y)**` of the double dual functor is the mate of the
  canonical isomorphism `(X ⊗ Y)* ≅ Y* ⊗ X*`, see `doubleDualTensorHom`.
* As in TensorCategories.jl, the traces are defined for endomorphisms `f : X ⟶ X`:
  the left trace is `ev_{X*} ∘ (a_X f ⊗ id) ∘ coev_X`, which is `Tr^L(a_X f)` of
  [EGNO, Equation (4.8)], and the right trace is `ev_X ∘ (id ⊗ f a_X⁻¹) ∘ coev_{X*}`.

## Main results

* `leftTrace_comp`, `rightTrace_comp`: traces are cyclic [EGNO, Proposition 4.7.3(4)].
* `leftTrace_tensor`: if `End(𝟙) = k`, the left trace is multiplicative
  [EGNO, Proposition 4.7.3(3)].
* `doubleDualTensorHom_comp_evaluation_mate`: the double dual functor maps `ev_X` to `ev_{X**}`.
* `pivot_dual`: if `a_𝟙` is canonical, then `a_{X*} = (a_X*)⁻¹` [EGNO, Exercise 4.7.9].
* `rightTrace_eq_leftTrace_dual`: then `Tr^R(f) = Tr^L(f*)` [EGNO, Proposition 4.7.3(1)].

## Comparison with the literature

* EGNO state the multiplicativity of traces for all rigid monoidal categories. It needs
  `End(𝟙) = k`: in a multifusion category, the trace of `g` stays inside the loop of `f` in
  `Tr(f ⊗ g)`.
* By [EGNO, Remark 2.4.9], `a_𝟙` is always the canonical isomorphism. We assume this where it is
  needed, and prove it for fusion categories in `Ulthiel.TensorCategory.PivotalFusion`.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Transport

/-- The coevaluation of the tensor product of exact pairings. -/
theorem coevaluation_tensor {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ⊗≫ (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ⊗≫ 𝟙 _ := rfl

/-- The evaluation of the tensor product of exact pairings. -/
theorem evaluation_tensor {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = 𝟙 _ ⊗≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ ε_ X₂ Y₂ := rfl

/-- The coevaluation of one exact pairing, transported along the comparison isomorphism of right
duals, is the coevaluation of the other. -/
theorem coevaluation_rightDualIso {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    @ExactPairing.coevaluation C _ _ X Y₁ p₁ ≫ X ◁ (rightDualIso p₁ p₂).hom =
      @ExactPairing.coevaluation C _ _ X Y₂ p₂ := by
  have := @coevaluation_comp_rightAdjointMate C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simpa [rightDualIso] using this

/-- A morphism `h` is the mate of `f` if and only if it satisfies the defining identity. -/
theorem pairingMate_eq_iff {A B A' B' : C} [ExactPairing A A'] [ExactPairing B B'] (f : A ⟶ B)
    (h : B' ⟶ A') : pairingMate A' B' f = h ↔ h ▷ A ≫ ε_ A A' = B' ◁ f ≫ ε_ B B' := by
  constructor
  · rintro rfl
    exact pairingMate_comp_evaluation f
  · intro hh
    have h2 := congrArg (tensorRightHomEquiv B' A A' (𝟙_ C))
      ((pairingMate_comp_evaluation (A' := A') (B' := B') f).trans hh.symm)
    rw [tensorRightHomEquiv_pairing, tensorRightHomEquiv_pairing] at h2
    exact (cancel_mono _).mp h2

/-- Composition with the evaluation of an exact pairing is injective. -/
theorem whiskerRight_evaluation_injective {A A' B : C} [ExactPairing A A'] {g h : B ⟶ A'}
    (hgh : g ▷ A ≫ ε_ A A' = h ▷ A ≫ ε_ A A') : g = h := by
  have h2 := congrArg (tensorRightHomEquiv B A A' (𝟙_ C)) hgh
  rw [tensorRightHomEquiv_pairing, tensorRightHomEquiv_pairing] at h2
  exact (cancel_mono _).mp h2

/-- The mate of a coevaluation, with respect to the unit pairing and a tensor product of pairings,
is the evaluation. -/
theorem pairingMate_coevaluation {X Y Z : C} [ExactPairing X Y] [ExactPairing Y Z] :
    pairingMate (𝟙_ C) (Z ⊗ Y) (η_ X Y) = ε_ Y Z := by
  rw [pairingMate_eq_iff, evaluation_tensor]
  change ε_ Y Z ▷ 𝟙_ C ≫ (ρ_ _).hom = _
  calc ε_ Y Z ▷ 𝟙_ C ≫ (ρ_ _).hom = 𝟙 _ ⊗≫ Z ◁ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ ε_ Y Z := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = _ := by monoidal

/-- The mate of an evaluation, with respect to a tensor product of pairings and the unit pairing,
is the coevaluation. -/
theorem pairingMate_evaluation {X Y Z : C} [ExactPairing X Y] [ExactPairing Y Z] :
    pairingMate (Y ⊗ Z) (𝟙_ C) (ε_ X Y) = η_ Y Z := by
  rw [pairingMate_eq_iff, evaluation_tensor]
  change _ = 𝟙_ C ◁ ε_ X Y ≫ (ρ_ _).hom
  calc η_ Y Z ▷ (Y ⊗ X) ≫ 𝟙 _ ⊗≫ Y ◁ (ε_ Y Z ▷ X) ⊗≫ ε_ X Y
      = 𝟙 _ ⊗≫ (η_ Y Z ▷ Y ⊗≫ Y ◁ ε_ Y Z) ▷ X ⊗≫ ε_ X Y := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Transport

variable [RightRigidCategory C]

/- Mathlib has a second right dual of `𝟙`, namely `𝟙` itself. We only use the duals of the rigid
structure. -/
attribute [-instance] hasRightDualUnit

/-- The monoidal structure `X** ⊗ Y** ⟶ (X ⊗ Y)**` of the double dual functor: the mate of the
canonical isomorphism `(X ⊗ Y)* ≅ Y* ⊗ X*`. -/
def doubleDualTensorHom (X Y : C) : (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ ⟶ ((X ⊗ Y)ᘁ)ᘁ :=
  pairingMate ((X ⊗ Y)ᘁ)ᘁ ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) (rightDualTensorIso X Y).hom

theorem doubleDualTensorHom_comp_evaluation (X Y : C) :
    doubleDualTensorHom X Y ▷ (X ⊗ Y)ᘁ ≫ ε_ (X ⊗ Y)ᘁ ((X ⊗ Y)ᘁ)ᘁ =
      ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) ◁ (rightDualTensorIso X Y).hom ≫ ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) :=
  pairingMate_comp_evaluation _

/-- The canonical isomorphism `𝟙 ⟶ 𝟙**`: the mate of `𝟙* ≅ 𝟙`. -/
def doubleDualUnitHom : 𝟙_ C ⟶ ((𝟙_ C)ᘁ)ᘁ :=
  pairingMate ((𝟙_ C)ᘁ)ᘁ (𝟙_ C) (rightDualIso HasRightDual.exact exactPairingUnit).hom

instance : IsIso (doubleDualUnitHom (C := C)) := isIso_pairingMate _

/-- The double dual functor maps the evaluation of `X` to the evaluation of `X**`. -/
theorem doubleDualTensorHom_comp_evaluation_mate (X : C) :
    doubleDualTensorHom Xᘁ X ≫ ((ε_ X Xᘁ)ᘁ)ᘁ = ε_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ ≫ doubleDualUnitHom := by
  set ψ := (rightDualIso (HasRightDual.exact (X := 𝟙_ C)) exactPairingUnit).hom
  have e1 : doubleDualTensorHom Xᘁ X ≫ ((ε_ X Xᘁ)ᘁ)ᘁ =
      pairingMate ((𝟙_ C)ᘁ)ᘁ (((Xᘁ)ᘁ)ᘁ ⊗ (Xᘁ)ᘁ) ((ε_ X Xᘁ)ᘁ ≫ (rightDualTensorIso Xᘁ X).hom) :=
    (pairingMate_comp (A' := ((𝟙_ C)ᘁ)ᘁ) (B' := ((Xᘁ ⊗ X)ᘁ)ᘁ) (E' := ((Xᘁ)ᘁ)ᘁ ⊗ (Xᘁ)ᘁ) _ _).symm
  have e2 : ε_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ ≫ doubleDualUnitHom =
      pairingMate ((𝟙_ C)ᘁ)ᘁ (((Xᘁ)ᘁ)ᘁ ⊗ (Xᘁ)ᘁ) (ψ ≫ η_ Xᘁ (Xᘁ)ᘁ) := by
    rw [pairingMate_comp (A' := ((𝟙_ C)ᘁ)ᘁ) (B' := 𝟙_ C) (E' := ((Xᘁ)ᘁ)ᘁ ⊗ (Xᘁ)ᘁ),
      pairingMate_coevaluation]
    rfl
  have h1 := pairingMate_comp (A' := Xᘁ ⊗ (Xᘁ)ᘁ) (B' := (Xᘁ ⊗ X)ᘁ) (E' := (𝟙_ C)ᘁ)
    (𝟙 (Xᘁ ⊗ X)) (ε_ X Xᘁ)
  have h2 := pairingMate_comp (A' := Xᘁ ⊗ (Xᘁ)ᘁ) (B' := 𝟙_ C) (E' := (𝟙_ C)ᘁ)
    (ε_ X Xᘁ) (𝟙 (𝟙_ C))
  rw [Category.id_comp] at h1
  rw [Category.comp_id, pairingMate_evaluation] at h2
  have e3 : (ε_ X Xᘁ)ᘁ ≫ (rightDualTensorIso Xᘁ X).hom = ψ ≫ η_ Xᘁ (Xᘁ)ᘁ :=
    h1.symm.trans h2
  rw [e1, e2, e3]

variable (C) in
/-- A pivotal structure: an isomorphism of monoidal functors `a_X : X ≅ X**`
[EGNO, Definition 4.7.7]. -/
class PivotalCategory where
  /-- The pivotal structure `a_X : X ≅ X**`. -/
  pivot (X : C) : X ≅ (Xᘁ)ᘁ
  pivot_naturality {X Y : C} (f : X ⟶ Y) : f ≫ (pivot Y).hom = (pivot X).hom ≫ (fᘁ)ᘁ
  pivot_tensor (X Y : C) :
    (pivot (X ⊗ Y)).hom = ((pivot X).hom ⊗ₘ (pivot Y).hom) ≫ doubleDualTensorHom X Y

export PivotalCategory (pivot pivot_naturality pivot_tensor)

variable [PivotalCategory C]

theorem pivot_inv_naturality {X Y : C} (f : X ⟶ Y) :
    (fᘁ)ᘁ ≫ (pivot Y).inv = (pivot X).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, pivot_naturality, Iso.inv_hom_id_assoc]

/-! ### Traces -/

/-- The quantum trace `ev_{X*} ∘ (b ⊗ id) ∘ coev_X` of a morphism `b : X ⟶ X**`
[EGNO, Definition 4.7.1]. -/
def qtrace {X : C} (b : X ⟶ (Xᘁ)ᘁ) : 𝟙_ C ⟶ 𝟙_ C := η_ X Xᘁ ≫ b ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

omit [PivotalCategory C] in
/-- `Tr^L(b ∘ f) = Tr^L(f** ∘ b)` [EGNO, Proposition 4.7.3(4)]. -/
theorem qtrace_comp {X Y : C} (f : X ⟶ Y) (b : Y ⟶ (Xᘁ)ᘁ) :
    qtrace (f ≫ b) = qtrace (b ≫ (fᘁ)ᘁ) := by
  unfold qtrace
  calc η_ X Xᘁ ≫ (f ≫ b) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ = (η_ X Xᘁ ≫ f ▷ Xᘁ) ≫ b ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        rw [comp_whiskerRight]; simp only [Category.assoc]
    _ = (η_ Y Yᘁ ≫ Y ◁ fᘁ) ≫ b ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ := by rw [coevaluation_comp_rightAdjointMate]
    _ = η_ Y Yᘁ ≫ b ▷ Yᘁ ≫ (Xᘁ)ᘁ ◁ fᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        rw [Category.assoc, whisker_exchange_assoc]
    _ = η_ Y Yᘁ ≫ b ▷ Yᘁ ≫ (fᘁ)ᘁ ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ := by rw [rightAdjointMate_comp_evaluation]
    _ = η_ Y Yᘁ ≫ (b ≫ (fᘁ)ᘁ) ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ := by rw [comp_whiskerRight, Category.assoc]

/-- The right quantum trace `ev_X ∘ (id ⊗ c) ∘ coev_{X*}` of a morphism `c : X** ⟶ X`. -/
def rqtrace {X : C} (c : (Xᘁ)ᘁ ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ c ≫ ε_ X Xᘁ

omit [PivotalCategory C] in
theorem rqtrace_comp {X Y : C} (c : (Xᘁ)ᘁ ⟶ Y) (g : Y ⟶ X) :
    rqtrace (c ≫ g) = rqtrace ((gᘁ)ᘁ ≫ c) := by
  unfold rqtrace
  calc η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ (c ≫ g) ≫ ε_ X Xᘁ = η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ c ≫ Xᘁ ◁ g ≫ ε_ X Xᘁ := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ c ≫ gᘁ ▷ Y ≫ ε_ Y Yᘁ := by rw [rightAdjointMate_comp_evaluation]
    _ = (η_ Xᘁ (Xᘁ)ᘁ ≫ gᘁ ▷ (Xᘁ)ᘁ) ≫ Yᘁ ◁ c ≫ ε_ Y Yᘁ := by
        rw [whisker_exchange_assoc, Category.assoc]
    _ = (η_ Yᘁ (Yᘁ)ᘁ ≫ Yᘁ ◁ (gᘁ)ᘁ) ≫ Yᘁ ◁ c ≫ ε_ Y Yᘁ := by
        rw [coevaluation_comp_rightAdjointMate]
    _ = η_ Yᘁ (Yᘁ)ᘁ ≫ Yᘁ ◁ ((gᘁ)ᘁ ≫ c) ≫ ε_ Y Yᘁ := by
        rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- The left trace `Tr^L(a_X f)` of an endomorphism. -/
def leftTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := qtrace (f ≫ (pivot X).hom)

/-- The right trace `ev_X ∘ (id ⊗ f a_X⁻¹) ∘ coev_{X*}` of an endomorphism. -/
def rightTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := rqtrace ((pivot X).inv ≫ f)

variable (C) in
/-- The left dimension `Tr^L(a_X)` of an object [EGNO, Definition 4.7.11]. -/
def leftDim (X : C) : 𝟙_ C ⟶ 𝟙_ C := leftTrace (𝟙 X)

variable (C) in
/-- The right dimension of an object. -/
def rightDim (X : C) : 𝟙_ C ⟶ 𝟙_ C := rightTrace (𝟙 X)

/-- The left trace is cyclic [EGNO, Proposition 4.7.3(4)]. -/
theorem leftTrace_comp {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
  unfold leftTrace
  rw [Category.assoc, qtrace_comp, Category.assoc, ← pivot_naturality, Category.assoc]

/-- The right trace is cyclic [EGNO, Proposition 4.7.3(4)]. -/
theorem rightTrace_comp {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    rightTrace (f ≫ g) = rightTrace (g ≫ f) := by
  unfold rightTrace
  rw [← Category.assoc, rqtrace_comp, ← Category.assoc, pivot_inv_naturality, Category.assoc]

theorem leftTrace_conj {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    leftTrace (e.hom ≫ f ≫ e.inv) = leftTrace f := by
  rw [leftTrace_comp, Category.assoc, e.inv_hom_id, Category.comp_id]

theorem rightTrace_conj {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    rightTrace (e.hom ≫ f ≫ e.inv) = rightTrace f := by
  rw [rightTrace_comp, Category.assoc, e.inv_hom_id, Category.comp_id]

theorem leftDim_of_iso {X Y : C} (e : X ≅ Y) : leftDim C X = leftDim C Y := by
  rw [leftDim, leftDim, ← leftTrace_conj e (𝟙 Y)]
  simp

theorem rightDim_of_iso {X Y : C} (e : X ≅ Y) : rightDim C X = rightDim C Y := by
  rw [rightDim, rightDim, ← rightTrace_conj e (𝟙 Y)]
  simp

/-! ### Duals -/

section Dual

variable (hunit : (pivot (𝟙_ C)).hom = doubleDualUnitHom)
include hunit

/-- If `a_𝟙` is the canonical isomorphism, then `a_{X*} = (a_X*)⁻¹` [EGNO, Exercise 4.7.9]. -/
theorem pivot_dual (X : C) : (pivot Xᘁ).hom = ((pivot X).inv)ᘁ := by
  have key : ((pivot Xᘁ).hom ⊗ₘ (pivot X).hom) ≫ ε_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ = ε_ X Xᘁ := by
    have h := pivot_naturality (ε_ X Xᘁ)
    rw [hunit, pivot_tensor, Category.assoc, doubleDualTensorHom_comp_evaluation_mate,
      ← Category.assoc] at h
    exact (cancel_mono doubleDualUnitHom).mp h.symm
  have h1 : (pivot Xᘁ).hom ≫ ((pivot X).hom)ᘁ = 𝟙 _ := by
    apply whiskerRight_evaluation_injective (A := X) (A' := Xᘁ)
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation, id_whiskerRight,
      Category.id_comp, ← key, tensorHom_def, Category.assoc]
  have h2 : ((pivot X).hom)ᘁ ≫ ((pivot X).inv)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  calc (pivot Xᘁ).hom = (pivot Xᘁ).hom ≫ ((pivot X).hom)ᘁ ≫ ((pivot X).inv)ᘁ := by
        rw [h2, Category.comp_id]
    _ = ((pivot X).inv)ᘁ := by rw [← Category.assoc, h1, Category.id_comp]

/-- The right trace is the left trace of the dual morphism [EGNO, Proposition 4.7.3(1)]. -/
theorem rightTrace_eq_leftTrace_dual {X : C} (f : X ⟶ X) :
    rightTrace f = leftTrace (rightAdjointMate f) := by
  rw [leftTrace, qtrace, pivot_dual hunit, ← comp_rightAdjointMate, rightAdjointMate_comp_evaluation]
  rfl

theorem rightDim_eq_leftDim_dual (X : C) : rightDim C X = leftDim C Xᘁ := by
  rw [rightDim, leftDim, rightTrace_eq_leftTrace_dual hunit, rightAdjointMate_id]

end Dual

omit [PivotalCategory C] in
/-- The quantum trace of the canonical isomorphism `𝟙 ⟶ 𝟙**` is the identity. -/
theorem qtrace_doubleDualUnitHom : qtrace (doubleDualUnitHom (C := C)) = 𝟙 _ := by
  rw [qtrace, doubleDualUnitHom, pairingMate_comp_evaluation, ← Category.assoc,
    coevaluation_rightDualIso]
  change (ρ_ _).inv ≫ (ρ_ _).hom = _
  simp

/-! ### Linear categories -/

section Linear

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [PivotalCategory C] in
theorem qtrace_smul {X : C} (c : k) (b : X ⟶ (Xᘁ)ᘁ) : qtrace (c • b) = c • qtrace b := by
  simp [qtrace]

theorem leftTrace_add {X : C} (f g : X ⟶ X) : leftTrace (f + g) = leftTrace f + leftTrace g := by
  simp [leftTrace, qtrace]

theorem leftTrace_smul {X : C} (c : k) (f : X ⟶ X) : leftTrace (c • f) = c • leftTrace f := by
  simp [leftTrace, qtrace]

theorem rightTrace_add {X : C} (f g : X ⟶ X) : rightTrace (f + g) = rightTrace f + rightTrace g := by
  simp [rightTrace, rqtrace]

theorem rightTrace_smul {X : C} (c : k) (f : X ⟶ X) : rightTrace (c • f) = c • rightTrace f := by
  simp [rightTrace, rqtrace]

variable {k}

/-- If `End(𝟙) = k`, the left trace is multiplicative [EGNO, Proposition 4.7.3(3)]. -/
theorem leftTrace_tensor (h1 : IsScalar k (𝟙_ C)) {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g := by
  obtain ⟨c, hc⟩ := h1.2 (leftTrace g)
  set F := f ≫ (pivot X).hom
  set G := g ≫ (pivot Y).hom
  set M : X ⊗ Y ⟶ (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ := F ▷ Y ≫ (Xᘁ)ᘁ ◁ G
  have hM : (f ⊗ₘ g) ≫ (pivot (X ⊗ Y)).hom = M ≫ doubleDualTensorHom X Y := by
    rw [pivot_tensor, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_def]
  have h1 : leftTrace (f ⊗ₘ g) = η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ M ▷ (X ⊗ Y)ᘁ ≫
      ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) ◁ (rightDualTensorIso X Y).hom ≫ ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) := by
    rw [leftTrace, qtrace, hM, comp_whiskerRight, Category.assoc,
      doubleDualTensorHom_comp_evaluation]
  have h2 : leftTrace (f ⊗ₘ g) = η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ≫ M ▷ (Yᘁ ⊗ Xᘁ) ≫
      ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) := by
    rw [h1, ← whisker_exchange_assoc, ← Category.assoc, rightDualTensorIso,
      coevaluation_rightDualIso]
  have ht : η_ Y Yᘁ ≫ G ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ = c • 𝟙 (𝟙_ C) := hc.symm
  rw [h2, coevaluation_tensor, evaluation_tensor]
  calc _ = η_ X Xᘁ ⊗≫ ((X ◁ η_ Y Yᘁ ≫ F ▷ (Y ⊗ Yᘁ)) ▷ Xᘁ) ⊗≫
        (Xᘁ)ᘁ ◁ (G ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ Xᘁ ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        simp only [M]; monoidal
    _ = η_ X Xᘁ ⊗≫ F ▷ Xᘁ ⊗≫ (Xᘁ)ᘁ ◁ (η_ Y Yᘁ ≫ G ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ Xᘁ ⊗≫
        ε_ Xᘁ (Xᘁ)ᘁ := by rw [whisker_exchange]; monoidal
    _ = c • (η_ X Xᘁ ≫ F ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) := by
        rw [ht]; simp [monoidalComp]
    _ = _ := by rw [← hc]; simp [leftTrace, qtrace, F]

end Linear

end TensorCategory
