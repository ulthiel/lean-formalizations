/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalFusion
public import Ulthiel.TensorCategory.Pivotal
public import Ulthiel.TensorCategory.PivotalFunctor

/-!
# Pivotal structures of skeletal data

For a fusion basis normalized at the unit, a vertex `s^{ab}_c` is rotated by bending the leg `a`
down and the leg `c` up with the cups and caps of the basis. The coefficients of the rotation are
entries of F-matrices with total charge `1`. Three rotations bring a vertex back to its space; this
is how the double dual acts on vertices (`Dmat_eq`).

The square of this action is multiplication by a ratio of the entries `[F^{aa'a}_a]_{11}`
(`Dmat_sq`, `Fsum_sq`). The proof compares the closure of `p ∘ s` on the left with its closure on
the right: closing one tensor factor at a time reduces both to endomorphisms of simple objects
(`closeL_tensor_eq`), and the closures are cyclic up to the double mate (`closeR_comp`,
`closeL_comp`). This is the argument behind [FG, Lemma 3.7] and needs no pivotal structure.

For a pivotal structure, its P-symbols `p_a` (`pSymbol`) satisfy the pivotal equations of
[Ver24, Definition 2.2.1] (`pSymbol_eq_vercleyen`). The normalizations `p_1 = 1` and
`p_{a'} = p_a⁻¹` [Ver24, Eqs. (2.15), (2.16)] follow from these equations at `(1, 1, 1)` and
`(a, a', 1)` (`IsPSolution.unit`, `IsPSolution.dual`), and the left dimensions are
`p_a / [F^{aa'a}_a]_{11}` [Ver24, Eq. (2.18)] (`leftDim_eq`).

Conversely, every solution with nonzero `p_a` comes from exactly one pivotal structure, provided
every object is a sum of the `X_a` (`pivotalEquiv`). The pivotal structure is `p_a` times the
comparison `X_a ≅ X_a**` on `X_a` and is extended to sums; its compatibility with the tensor
product reduces, on `X_c ⊆ X_a ⊗ X_b`, to the equations. For the category of skeletal data this
is `SkeletalData.Cat.pivotalEquiv`.

TensorCategories.jl uses these results to certify the P-symbols it has computed
(`SkeletalData.Cat.pivotalEquiv`, `FusionBasis.functor_isPivotalFunctor`).

The pivotal structure is spherical if and only if `d_a = d_{a'}` for all labels [Ver24, Definition
2.2.1], that is, `p_a² = [F^{aa'a}_a]_{11} / [F^{a'aa'}_{a'}]_{11}` (`isSpherical_iff`,
`isSpherical_iff_sq`). Here spherical means `dim X = dim X*` for all objects [EGNO, Definition
4.7.14]; the left dimension is additive, so the labels suffice.

A change of basis `u` multiplies `p_a` by `u^{aa'}_1 / u^{a'a}_1` [Ver24, Eq. (2.19)]
(`pSymbol_rebase`). The proof uses that `p_a / [F^{aa'a}_a]_{11}` is the left dimension of `X_a`
and computes the change of `[F^{aa'a}_a]_{11}`.

## References

* [Ver24] G. Vercleyen, *On low-rank multiplicity-free fusion categories*, PhD thesis, Maynooth
  University, 2024, arXiv:2405.20075.
* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [FG] J. Fuchs, T. Grøsfjeld, *Tetrahedral symmetry of 6j-symbols in fusion categories*,
  J. Pure Appl. Algebra 227 (2023) 107112.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TensorCategory

set_option linter.unusedSectionVars false

/-! ### Mates for explicit pairings

Self-dual objects carry two pairings `(A, A)`, one for each side, so the pairings are explicit
arguments here. -/

section Mates

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The mate `B' ⟶ A'` of `f : A ⟶ B` for explicit exact pairings. -/
abbrev pm {A B A' B' : C} (p : ExactPairing A A') (q : ExactPairing B B') (f : A ⟶ B) : B' ⟶ A' :=
  @pairingMate C _ _ A B A' B' p q f

theorem pm_comp {A B E A' B' E' : C} (p : ExactPairing A A') (q : ExactPairing B B')
    (r : ExactPairing E E') (f : A ⟶ B) (g : B ⟶ E) :
    pm p r (f ≫ g) = pm q r g ≫ pm p q f :=
  @pairingMate_comp C _ _ A A' B B' E E' p q r f g

theorem pm_id {A A' : C} (p : ExactPairing A A') : pm p p (𝟙 A) = 𝟙 A' :=
  @pairingMate_id C _ _ A A' p

theorem pm_eq_iff {A B A' B' : C} (p : ExactPairing A A') (q : ExactPairing B B') (f : A ⟶ B)
    (h : B' ⟶ A') :
    pm p q f = h ↔ h ▷ A ≫ @ExactPairing.evaluation C _ _ A A' p =
      B' ◁ f ≫ @ExactPairing.evaluation C _ _ B B' q :=
  @pairingMate_eq_iff C _ _ A B A' B' p q f h

theorem pm_comp_evaluation {A B A' B' : C} (p : ExactPairing A A') (q : ExactPairing B B')
    (f : A ⟶ B) :
    pm p q f ▷ A ≫ @ExactPairing.evaluation C _ _ A A' p =
      B' ◁ f ≫ @ExactPairing.evaluation C _ _ B B' q :=
  @pairingMate_comp_evaluation C _ _ A A' B B' p q f

theorem coevaluation_comp_pm {A B A' B' : C} (p : ExactPairing A A') (q : ExactPairing B B')
    (f : A ⟶ B) :
    @ExactPairing.coevaluation C _ _ B B' q ≫ B ◁ pm p q f =
      @ExactPairing.coevaluation C _ _ A A' p ≫ f ▷ A' :=
  let := p; let := q
  @coevaluation_comp_rightAdjointMate C _ _ A B { rightDual := A' } { rightDual := B' } f

/-- The mate of `f ▷ A₂` for tensor product pairings. -/
theorem pm_whiskerRight {A₁ B₁ A₂ A₁' B₁' A₂' : C} (p₁ : ExactPairing A₁ A₁')
    (q₁ : ExactPairing B₁ B₁') (p₂ : ExactPairing A₂ A₂') (f : A₁ ⟶ B₁) :
    pm (@ExactPairing.tensor C _ _ A₁ A₂ A₁' A₂' p₁ p₂)
        (@ExactPairing.tensor C _ _ B₁ A₂ B₁' A₂' q₁ p₂) (f ▷ A₂) =
      A₂' ◁ pm p₁ q₁ f := by
  let := p₁; let := q₁; let := p₂
  rw [pm_eq_iff, ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  have h := pm_comp_evaluation p₁ q₁ f
  calc (A₂' ◁ pm p₁ q₁ f) ▷ (A₁ ⊗ A₂) ≫ 𝟙 _ ⊗≫ A₂' ◁ (ε_ A₁ A₁' ▷ A₂) ⊗≫ ε_ A₂ A₂'
      = 𝟙 _ ⊗≫ A₂' ◁ ((pm p₁ q₁ f ▷ A₁ ≫ ε_ A₁ A₁') ▷ A₂) ⊗≫ ε_ A₂ A₂' := by monoidal
    _ = 𝟙 _ ⊗≫ A₂' ◁ ((B₁' ◁ f ≫ ε_ B₁ B₁') ▷ A₂) ⊗≫ ε_ A₂ A₂' := by rw [h]
    _ = _ := by monoidal

/-- The mate of `A₁ ◁ g` for tensor product pairings. -/
theorem pm_whiskerLeft {A₁ A₂ B₂ A₁' A₂' B₂' : C} (p₁ : ExactPairing A₁ A₁')
    (p₂ : ExactPairing A₂ A₂') (q₂ : ExactPairing B₂ B₂') (g : A₂ ⟶ B₂) :
    pm (@ExactPairing.tensor C _ _ A₁ A₂ A₁' A₂' p₁ p₂)
        (@ExactPairing.tensor C _ _ A₁ B₂ A₁' B₂' p₁ q₂) (A₁ ◁ g) =
      pm p₂ q₂ g ▷ A₁' := by
  let := p₁; let := p₂; let := q₂
  rw [pm_eq_iff, ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  have h := pm_comp_evaluation p₂ q₂ g
  calc (pm p₂ q₂ g ▷ A₁') ▷ (A₁ ⊗ A₂) ≫ 𝟙 _ ⊗≫ A₂' ◁ (ε_ A₁ A₁' ▷ A₂) ⊗≫ ε_ A₂ A₂'
      = 𝟙 _ ⊗≫ (pm p₂ q₂ g ▷ (A₁' ⊗ A₁) ≫ A₂' ◁ ε_ A₁ A₁') ▷ A₂ ⊗≫ ε_ A₂ A₂' := by monoidal
    _ = 𝟙 _ ⊗≫ (B₂' ◁ ε_ A₁ A₁' ≫ pm p₂ q₂ g ▷ 𝟙_ C) ▷ A₂ ⊗≫ ε_ A₂ A₂' := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ B₂' ◁ (ε_ A₁ A₁' ▷ A₂) ⊗≫ (pm p₂ q₂ g ▷ A₂ ≫ ε_ A₂ A₂') := by monoidal
    _ = 𝟙 _ ⊗≫ B₂' ◁ (ε_ A₁ A₁' ▷ A₂ ≫ 𝟙_ C ◁ g) ⊗≫ ε_ B₂ B₂' := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ B₂' ◁ ((A₁' ⊗ A₁) ◁ g ≫ ε_ A₁ A₁' ▷ B₂) ⊗≫ ε_ B₂ B₂' := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- The mate of a tensor product for tensor product pairings. -/
theorem pm_tensorHom {A₁ B₁ A₂ B₂ A₁' B₁' A₂' B₂' : C} (p₁ : ExactPairing A₁ A₁')
    (q₁ : ExactPairing B₁ B₁') (p₂ : ExactPairing A₂ A₂') (q₂ : ExactPairing B₂ B₂')
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    pm (@ExactPairing.tensor C _ _ A₁ A₂ A₁' A₂' p₁ p₂)
        (@ExactPairing.tensor C _ _ B₁ B₂ B₁' B₂' q₁ q₂) (f ⊗ₘ g) =
      pm p₂ q₂ g ⊗ₘ pm p₁ q₁ f := by
  rw [tensorHom_def, pm_comp _ (@ExactPairing.tensor C _ _ B₁ A₂ B₁' A₂' q₁ p₂),
    pm_whiskerRight, pm_whiskerLeft, tensorHom_def']
  exact (whisker_exchange _ _).symm

/-- The double mate of `f : A → B` for pairings `(A, A')`, `(A', A)`, `(B, B')`, `(B', B)`. -/
abbrev dm {A B A' B' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A)
    (pB : ExactPairing B B') (qB : ExactPairing B' B) (f : A ⟶ B) : A ⟶ B :=
  pm qB qA (pm pA pB f)

theorem dm_comp {A B E A' B' E' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A)
    (pB : ExactPairing B B') (qB : ExactPairing B' B) (pE : ExactPairing E E')
    (qE : ExactPairing E' E) (f : A ⟶ B) (g : B ⟶ E) :
    dm pA qA pE qE (f ≫ g) = dm pA qA pB qB f ≫ dm pB qB pE qE g := by
  simp only [dm, pm_comp _ pB]
  rw [pm_comp _ qB]

theorem dm_id {A A' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A) :
    dm pA qA pA qA (𝟙 A) = 𝟙 A := by
  simp only [dm, pm_id]

/-- Closing an endomorphism on the right, with the coevaluation of `(A, A')` and the evaluation
of `(A', A)`. -/
def closeR {A A' : C} (p : ExactPairing A A') (q : ExactPairing A' A) (f : A ⟶ A) :
    𝟙_ C ⟶ 𝟙_ C :=
  @ExactPairing.coevaluation C _ _ A A' p ≫ f ▷ A' ≫ @ExactPairing.evaluation C _ _ A' A q

/-- Closing an endomorphism on the left, with the coevaluation of `(A', A)` and the evaluation
of `(A, A')`. -/
def closeL {A A' : C} (p : ExactPairing A A') (q : ExactPairing A' A) (f : A ⟶ A) :
    𝟙_ C ⟶ 𝟙_ C :=
  @ExactPairing.coevaluation C _ _ A' A q ≫ A' ◁ f ≫ @ExactPairing.evaluation C _ _ A A' p

/-- The right closure is cyclic up to the double mate. -/
theorem closeR_comp {A B A' B' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A)
    (pB : ExactPairing B B') (qB : ExactPairing B' B) (g : A ⟶ B) (h : B ⟶ A) :
    closeR pA qA (g ≫ h) = closeR pB qB (h ≫ dm pA qA pB qB g) := by
  simp only [closeR, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc, ← coevaluation_comp_pm pA pB g, Category.assoc,
    whisker_exchange_assoc, ← pm_comp_evaluation qB qA]

/-- The left closure is cyclic up to the double mate. -/
theorem closeL_comp {A B A' B' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A)
    (pB : ExactPairing B B') (qB : ExactPairing B' B) (g : A ⟶ B) (h : B ⟶ A) :
    closeL pA qA (g ≫ h) = closeL pB qB (dm pB qB pA qA h ≫ g) := by
  simp only [closeL, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← pm_comp_evaluation pB pA h, whisker_exchange_assoc, ← Category.assoc,
    ← coevaluation_comp_pm qA qB, Category.assoc]

section PartialTrace

variable {A₁ A₂ A₁' A₂' : C} (p₁ : ExactPairing A₁ A₁') (q₁ : ExactPairing A₁' A₁)
  (p₂ : ExactPairing A₂ A₂') (q₂ : ExactPairing A₂' A₂)

/-- The partial right closure of an endomorphism of `A₁ ⊗ A₂` over `A₂`. -/
def ptrR (f : A₁ ⊗ A₂ ⟶ A₁ ⊗ A₂) : A₁ ⟶ A₁ :=
  (ρ_ A₁).inv ≫ A₁ ◁ @ExactPairing.coevaluation C _ _ A₂ A₂' p₂ ≫ (α_ _ _ _).inv ≫
    f ▷ A₂' ≫ (α_ _ _ _).hom ≫ A₁ ◁ @ExactPairing.evaluation C _ _ A₂' A₂ q₂ ≫ (ρ_ A₁).hom

/-- The partial left closure of an endomorphism of `A₁ ⊗ A₂` over `A₁`. -/
def ptrL (f : A₁ ⊗ A₂ ⟶ A₁ ⊗ A₂) : A₂ ⟶ A₂ :=
  (λ_ A₂).inv ≫ @ExactPairing.coevaluation C _ _ A₁' A₁ q₁ ▷ A₂ ≫ (α_ _ _ _).hom ≫
    A₁' ◁ f ≫ (α_ _ _ _).inv ≫ @ExactPairing.evaluation C _ _ A₁ A₁' p₁ ▷ A₂ ≫ (λ_ A₂).hom

theorem closeR_tensor (f : A₁ ⊗ A₂ ⟶ A₁ ⊗ A₂) :
    closeR (@ExactPairing.tensor C _ _ _ _ _ _ p₁ p₂) (@ExactPairing.tensor C _ _ _ _ _ _ q₂ q₁) f =
      closeR p₁ q₁ (ptrR p₂ q₂ f) := by
  let := p₁; let := q₁; let := p₂; let := q₂
  change η_ (A₁ ⊗ A₂) (A₂' ⊗ A₁') ≫ f ▷ _ ≫ ε_ (A₂' ⊗ A₁') (A₁ ⊗ A₂) = _
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  simp only [closeR, ptrR]
  monoidal

theorem closeL_tensor (f : A₁ ⊗ A₂ ⟶ A₁ ⊗ A₂) :
    closeL (@ExactPairing.tensor C _ _ _ _ _ _ p₁ p₂) (@ExactPairing.tensor C _ _ _ _ _ _ q₂ q₁) f =
      closeL p₂ q₂ (ptrL p₁ q₁ f) := by
  let := p₁; let := q₁; let := p₂; let := q₂
  change η_ (A₂' ⊗ A₁') (A₁ ⊗ A₂) ≫ _ ◁ f ≫ ε_ (A₁ ⊗ A₂) (A₂' ⊗ A₁') = _
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  simp only [closeL, ptrL]
  monoidal

/-- Closing `A₁` on the left and `A₂` on the right does not depend on the order. -/
theorem closeL_ptrR (f : A₁ ⊗ A₂ ⟶ A₁ ⊗ A₂) :
    closeL p₁ q₁ (ptrR p₂ q₂ f) = closeR p₂ q₂ (ptrL p₁ q₁ f) := by
  let := p₁; let := q₁; let := p₂; let := q₂
  simp only [closeL, closeR, ptrL, ptrR]
  calc η_ A₁' A₁ ≫ A₁' ◁ ((ρ_ A₁).inv ≫ A₁ ◁ η_ A₂ A₂' ≫ (α_ _ _ _).inv ≫ f ▷ A₂' ≫
        (α_ _ _ _).hom ≫ A₁ ◁ ε_ A₂' A₂ ≫ (ρ_ A₁).hom) ≫ ε_ A₁ A₁'
      = 𝟙 _ ⊗≫ (η_ A₁' A₁ ▷ 𝟙_ C ≫ (A₁' ⊗ A₁) ◁ η_ A₂ A₂') ⊗≫ A₁' ◁ f ▷ A₂' ⊗≫
          ((A₁' ⊗ A₁) ◁ ε_ A₂' A₂ ≫ ε_ A₁ A₁' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ A₂ A₂' ≫ η_ A₁' A₁ ▷ (A₂ ⊗ A₂')) ⊗≫ A₁' ◁ f ▷ A₂' ⊗≫
          (ε_ A₁ A₁' ▷ (A₂ ⊗ A₂') ≫ 𝟙_ C ◁ ε_ A₂' A₂) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
    _ = _ := by monoidal

end PartialTrace

end Mates

/-! ### Double duals for explicit pairings -/

section Kappa

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

attribute [-instance] hasRightDualUnit

/-- The isomorphism `A ⟶ A**` given by pairings `(A, A')` and `(A', A)`: the mate of the comparison
`A* ≅ A'` of right duals. -/
def kappa {A A' : C} (p : ExactPairing A A') (q : ExactPairing A' A) : A ⟶ (Aᘁ)ᘁ :=
  pm (HasRightDual.exact (X := Aᘁ)) q (pm p (HasRightDual.exact (X := A)) (𝟙 A))

instance {A A' : C} (p : ExactPairing A A') (q : ExactPairing A' A) : IsIso (kappa p q) := by
  let := p
  let := q
  have : IsIso (pm p (HasRightDual.exact (X := A)) (𝟙 A)) :=
    isIso_pairingMate (A' := A') (B' := Aᘁ) (𝟙 A)
  exact isIso_pairingMate (A' := (Aᘁ)ᘁ) (B' := A) (pm p (HasRightDual.exact (X := A)) (𝟙 A))

/-- The double dual of `f` corresponds to the double mate of `f` for explicit pairings. -/
theorem kappa_naturality {A B A' B' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A)
    (pB : ExactPairing B B') (qB : ExactPairing B' B) (f : A ⟶ B) :
    kappa pA qA ≫ (fᘁ)ᘁ = pm qB qA (pm pA pB f) ≫ kappa pB qB := by
  have e1 : (fᘁ)ᘁ = pm (HasRightDual.exact (X := Bᘁ)) (HasRightDual.exact (X := Aᘁ))
      (pm (HasRightDual.exact (X := A)) (HasRightDual.exact (X := B)) f) := rfl
  rw [kappa, kappa, e1, ← pm_comp, ← pm_comp, ← pm_comp (HasRightDual.exact (X := Bᘁ)) qB qA,
    ← pm_comp pA pB (HasRightDual.exact (X := B)), Category.id_comp, Category.comp_id]

/-- The comparison for tensor product pairings is the tensor product of the comparisons, followed
by the monoidal structure of the double dual functor. -/
theorem kappa_tensor {A B A' B' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A)
    (pB : ExactPairing B B') (qB : ExactPairing B' B) :
    kappa (@ExactPairing.tensor C _ _ A B A' B' pA pB)
        (@ExactPairing.tensor C _ _ B' A' B A qB qA) =
      (kappa pA qA ⊗ₘ kappa pB qB) ≫ doubleDualTensorHom A B := by
  have e1 : doubleDualTensorHom A B = pm (HasRightDual.exact (X := (A ⊗ B)ᘁ))
      (@ExactPairing.tensor C _ _ Bᘁ Aᘁ (Bᘁ)ᘁ (Aᘁ)ᘁ HasRightDual.exact HasRightDual.exact)
      (rightDualTensorIso A B).hom := rfl
  have e2 : (rightDualTensorIso A B).hom =
      pm (@ExactPairing.tensor C _ _ A B Aᘁ Bᘁ HasRightDual.exact HasRightDual.exact)
        (HasRightDual.exact (X := A ⊗ B)) (𝟙 (A ⊗ B)) := rfl
  rw [kappa, kappa, kappa, ← pm_tensorHom, e1, ← pm_comp, e2, ← pm_tensorHom, ← pm_comp,
    id_tensorHom_id, Category.comp_id]

/-- The monoidal structure of the double dual functor is natural. -/
theorem doubleDualTensorHom_naturality {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    ((fᘁ)ᘁ ⊗ₘ (gᘁ)ᘁ) ≫ doubleDualTensorHom A' B' = doubleDualTensorHom A B ≫ ((f ⊗ₘ g)ᘁ)ᘁ := by
  have e1 : ∀ A B : C, doubleDualTensorHom A B = pm (HasRightDual.exact (X := (A ⊗ B)ᘁ))
      (@ExactPairing.tensor C _ _ Bᘁ Aᘁ (Bᘁ)ᘁ (Aᘁ)ᘁ HasRightDual.exact HasRightDual.exact)
      (rightDualTensorIso A B).hom := fun _ _ => rfl
  have e2 : ∀ A B : C, (rightDualTensorIso A B).hom =
      pm (@ExactPairing.tensor C _ _ A B Aᘁ Bᘁ HasRightDual.exact HasRightDual.exact)
        (HasRightDual.exact (X := A ⊗ B)) (𝟙 (A ⊗ B)) := fun _ _ => rfl
  have e3 : ((fᘁ)ᘁ ⊗ₘ (gᘁ)ᘁ) = pm
      (@ExactPairing.tensor C _ _ B'ᘁ A'ᘁ (B'ᘁ)ᘁ (A'ᘁ)ᘁ HasRightDual.exact HasRightDual.exact)
      (@ExactPairing.tensor C _ _ Bᘁ Aᘁ (Bᘁ)ᘁ (Aᘁ)ᘁ HasRightDual.exact HasRightDual.exact)
      (pm (@ExactPairing.tensor C _ _ A B Aᘁ Bᘁ HasRightDual.exact HasRightDual.exact)
        (@ExactPairing.tensor C _ _ A' B' A'ᘁ B'ᘁ HasRightDual.exact HasRightDual.exact)
        (f ⊗ₘ g)) := by
    rw [pm_tensorHom, pm_tensorHom]; rfl
  have e4 : ((f ⊗ₘ g)ᘁ)ᘁ = pm (HasRightDual.exact (X := (A' ⊗ B')ᘁ))
      (HasRightDual.exact (X := (A ⊗ B)ᘁ))
      (pm (HasRightDual.exact (X := A ⊗ B)) (HasRightDual.exact (X := A' ⊗ B')) (f ⊗ₘ g)) := rfl
  rw [e3, e4, e1, e1, ← pm_comp, ← pm_comp, e2, e2, ← pm_comp, ← pm_comp, Category.id_comp,
    Category.comp_id]

/-- The quantum trace of the comparison is the composite of the coevaluation of the first pairing
and the evaluation of the second. -/
theorem qtrace_kappa {A A' : C} (p : ExactPairing A A') (q : ExactPairing A' A) :
    qtrace (kappa p q) = @ExactPairing.coevaluation C _ _ A A' p ≫
      @ExactPairing.evaluation C _ _ A' A q := by
  rw [qtrace, kappa, pm_comp_evaluation, ← Category.assoc,
    coevaluation_comp_pm p (HasRightDual.exact (X := A)), id_whiskerRight, Category.comp_id]

end Kappa

section MatesLinear

variable {K : Type*} [Field K] {C : Type*} [Category C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

theorem pm_smul {A B A' B' : C} (p : ExactPairing A A') (q : ExactPairing B B') (r : K)
    (f : A ⟶ B) : pm p q (r • f) = r • pm p q f := by
  simp [pm, pairingMate, rightAdjointMate]

end MatesLinear

section DoubleDualLinear

variable {K : Type*} [Field K] {C : Type*} [Category C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] [RightRigidCategory C]

attribute [-instance] hasRightDualUnit

theorem rightAdjointMate_sum' {A B : C} {J : Type*} (t : Finset J) (f : J → (A ⟶ B)) :
    (∑ j ∈ t, f j)ᘁ = ∑ j ∈ t, (f j)ᘁ := by
  induction t using Finset.cons_induction with
  | empty => simp [rightAdjointMate]
  | cons j t hj ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    simp [rightAdjointMate, MonoidalPreadditive.whiskerLeft_add,
      MonoidalPreadditive.add_whiskerRight]

theorem ddual_comp {A B E : C} (f : A ⟶ B) (g : B ⟶ E) : ((f ≫ g)ᘁ)ᘁ = (fᘁ)ᘁ ≫ (gᘁ)ᘁ := by
  rw [comp_rightAdjointMate, comp_rightAdjointMate]

theorem rightAdjointMate_smul' {A B : C} (r : K) (f : A ⟶ B) : (r • f)ᘁ = r • fᘁ := by
  simp [rightAdjointMate]

end DoubleDualLinear

namespace FusionBasis

variable {K : Type*} [Field K] {C : Type*} [Category C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → C} {N : ι → ι → ι → ℕ}
  (B : FusionBasis K X N) {o : ι} (ε : X o ≅ 𝟙_ C)

/-! ### Cups, caps and rotations -/

/-- The cup `𝟙 → X_a ⊗ X_{a'}` of a vertex `s^{aa'}_1`. -/
def cup (a a' : ι) (i : Fin (N a a' o)) : 𝟙_ C ⟶ X a ⊗ X a' := ε.inv ≫ B.s a a' o i

/-- The cap `X_{a'} ⊗ X_a → 𝟙` of a vertex `p^{a'a}_1`. -/
def cap (a' a : ι) (i : Fin (N a' a o)) : X a' ⊗ X a ⟶ 𝟙_ C := B.p a' a o i ≫ ε.hom

variable {a b c a' c' : ι} (j : Fin (N a' a o)) (k : Fin (N c c' o))

/-- The rotation `Hom(X_c, X_a ⊗ X_b) → Hom(X_{a'}, X_b ⊗ X_{c'})`: the leg `c` is bent up with
the cup of `c` on the right, and the leg `a` is bent down with the cap of `a` on the left. -/
def rot (f : X c ⟶ X a ⊗ X b) : X a' ⟶ X b ⊗ X c' :=
  (ρ_ (X a')).inv ≫ X a' ◁ B.cup ε c c' k ≫ X a' ◁ (f ▷ X c') ≫ X a' ◁ (α_ _ _ _).hom ≫
    (α_ _ _ _).inv ≫ B.cap ε a' a j ▷ _ ≫ (λ_ _).hom

theorem rot_comp (f : X c ⟶ X a ⊗ X b) {d : ι} (q : X b ⊗ X c' ⟶ X d) :
    B.rot ε j k f ≫ q = (ρ_ (X a')).inv ≫
      X a' ◁ (B.cup ε c c' k ≫ f ▷ X c' ≫ (α_ _ _ _).hom ≫ X a ◁ q) ≫ (α_ _ _ _).inv ≫
        B.cap ε a' a j ▷ X d ≫ (λ_ _).hom := by
  simp only [rot, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

variable {B ε}

/-- The second zigzag composite of the cup and the cap of `a` is the same entry of `F^{aa'a}_a`
as the first. -/
theorem IsNormalized.zigzag_eq' (hB : B.IsNormalized ε) (a a' : ι) (ν : Fin (N a a' o))
    (β : Fin (N o a a)) (j : Fin (N a' a o)) (ν' : Fin (N a o a)) :
    (ρ_ (X a')).inv ≫ X a' ◁ B.cup ε a a' ν ≫ (α_ _ _ _).inv ≫ B.cap ε a' a j ▷ X a' ≫
        (λ_ (X a')).hom = B.Fmat a a' a a ⟨o, ν, β⟩ ⟨o, j, ν'⟩ • 𝟙 (X a') := by
  have hcap : B.cap ε a' a j ≠ 0 := fun h => B.p_ne_zero a' a o j (by
    simpa [cap] using congrArg (· ≫ ε.inv) h)
  rw [zigzag_scalar_eq K (B.cup ε a a' ν) (B.cap ε a' a j) _ _ (hB.zigzag_eq a a' ν β j ν')
    (B.scal_smul_id _).symm hcap]
  exact (B.scal_smul_id _).symm

/-- A morphism `𝟙 → X_a ⊗ X_{a'}` is a multiple of the cup if `N_{aa'}^1 = 1`. -/
theorem eq_smul_cup {a a' : ι} (hN : N a a' o = 1) (ν : Fin (N a a' o)) (G : 𝟙_ C ⟶ X a ⊗ X a') :
    G = B.scal (ε.hom ≫ G ≫ B.p a a' o ν) • B.cup ε a a' ν := by
  have : Subsingleton (Fin (N a a' o)) := by rw [hN]; infer_instance
  have h := B.expand (B.s a a') (B.p a a') (B.sum_p_s a a') (ε.hom ≫ G)
  rw [Fintype.sum_subsingleton _ ν] at h
  calc G = ε.inv ≫ ε.hom ≫ G := by simp
    _ = _ := by rw [h, Linear.comp_smul, cup, Category.assoc]

/-- The coefficients of the rotation of a vertex are entries of the F-matrix `F^{abc'}_1`, up to
the zigzag scalar of `a`. -/
theorem IsNormalized.scal_rot (hB : B.IsNormalized ε) (hN : N a a' o = 1) (α : Fin (N a b c))
    (μ : Fin (N b c' a')) (ν : Fin (N a a' o)) (β : Fin (N o a a)) (ν' : Fin (N a o a)) :
    B.scal (B.rot ε j k (B.s a b c α) ≫ B.p b c' a' μ) =
      B.Fmat a a' a a ⟨o, ν, β⟩ ⟨o, j, ν'⟩ * B.Fmat a b c' o ⟨c, α, k⟩ ⟨a', μ, ν⟩ := by
  rw [rot_comp, eq_smul_cup (B := B) (ε := ε) hN ν (B.cup ε c c' k ≫ _),
    MonoidalLinear.whiskerLeft_smul]
  have hz := hB.zigzag_eq' a a' ν β j ν'
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hz, smul_smul, scal_smul_one]
  rw [B.Fmat_mk a b c' o c a' α k μ ν, cup, Category.assoc, Iso.hom_inv_id_assoc, mul_comm]

/-! ### Linearity of the rotation -/

section RotLinear

variable {a b c a' c' : ι} (j : Fin (N a' a o)) (k : Fin (N c c' o))

variable (B ε) in
/-- The rotation as a linear map. -/
def rotL : (X c ⟶ X a ⊗ X b) →ₗ[K] (X a' ⟶ X b ⊗ X c') where
  toFun := B.rot ε j k
  map_add' f g := by
    simp [rot, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add]
  map_smul' r f := by
    simp [rot]

theorem rotL_apply (f : X c ⟶ X a ⊗ X b) : B.rotL ε j k f = B.rot ε j k f := rfl

theorem rot_expand (f : X c ⟶ X a ⊗ X b) :
    B.rot ε j k f = ∑ t, B.scal (f ≫ B.p a b c t) • B.rot ε j k (B.s a b c t) := by
  have h := congrArg (B.rotL ε j k) (B.expand (B.s a b) (B.p a b) (B.sum_p_s a b) f)
  simpa only [map_sum, map_smul, rotL_apply] using h

/-- The coefficients of a triple rotation. -/
theorem scal_rot3 {a b c a' b' c' : ι} (j1 : Fin (N a' a o)) (k1 : Fin (N c c' o))
    (j2 : Fin (N b' b o)) (k2 : Fin (N a' a o)) (j3 : Fin (N c c' o)) (k3 : Fin (N b' b o))
    (f : X c ⟶ X a ⊗ X b) (q : X a ⊗ X b ⟶ X c) :
    B.scal (B.rot ε j3 k3 (B.rot ε j2 k2 (B.rot ε j1 k1 f)) ≫ q) =
      ∑ μ : Fin (N b c' a'), ∑ κ : Fin (N c' a b'), B.scal (B.rot ε j1 k1 f ≫ B.p b c' a' μ) *
        B.scal (B.rot ε j2 k2 (B.s b c' a' μ) ≫ B.p c' a b' κ) *
          B.scal (B.rot ε j3 k3 (B.s c' a b' κ) ≫ q) := by
  have e2 := rot_expand (B := B) (ε := ε) j2 k2 (B.rot ε j1 k1 f)
  have e3 := fun μ => rot_expand (B := B) (ε := ε) j3 k3 (B.rot ε j2 k2 (B.s b c' a' μ))
  rw [e2, ← rotL_apply, map_sum]
  simp only [map_smul, rotL_apply, e3, Linear.smul_comp, Preadditive.sum_comp, scal_sum,
    scal_smul, Finset.mul_sum, mul_assoc]

end RotLinear

/-! ### Mates of vertices -/

section MateRot

variable (B ε)
variable {a b c a' b' c' : ι} (j : Fin (N a' a o)) (k : Fin (N c c' o)) (l : Fin (N b' b o))

/-- The cap of `b` applied after a rotation. -/
def capRot (g : X a' ⟶ X b ⊗ X c') : X b' ⊗ X a' ⟶ X c' :=
  X b' ◁ g ≫ (α_ _ _ _).inv ≫ B.cap ε b' b l ▷ X c' ≫ (λ_ _).hom

variable {B ε}

/-- The mate of `f : X_c → X_a ⊗ X_b` for pairings given by the cups and caps of the basis is the
cap of `b` applied after the rotation of `f`. -/
theorem pm_eq_capRot (pc : ExactPairing (X c) (X c')) (pa : ExactPairing (X a) (X a'))
    (pb : ExactPairing (X b) (X b')) (t : K)
    (hc : @ExactPairing.coevaluation C _ _ _ _ pc = t • B.cup ε c c' k)
    (ha : @ExactPairing.evaluation C _ _ _ _ pa = B.cap ε a' a j)
    (hb : @ExactPairing.evaluation C _ _ _ _ pb = B.cap ε b' b l) (f : X c ⟶ X a ⊗ X b) :
    pm pc (@ExactPairing.tensor C _ _ _ _ _ _ pa pb) f = t • B.capRot ε l (B.rot ε j k f) := by
  let := pa; let := pb; let := pc
  change (ρ_ _).inv ≫ _ ◁ η_ (X c) (X c') ≫ _ ◁ f ▷ _ ≫ (α_ _ _ _).inv ≫
    ε_ (X a ⊗ X b) (X b' ⊗ X a') ▷ _ ≫ (λ_ _).hom = _
  rw [ExactPairing.tensor_evaluation]
  change (ρ_ _).inv ≫ _ ◁ @ExactPairing.coevaluation C _ _ _ _ pc ≫ _ ◁ f ▷ _ ≫ (α_ _ _ _).inv ≫
    (𝟙 _ ⊗≫ X b' ◁ (@ExactPairing.evaluation C _ _ _ _ pa ▷ X b) ⊗≫
      @ExactPairing.evaluation C _ _ _ _ pb) ▷ _ ≫ (λ_ _).hom = _
  rw [hc, ha, hb, MonoidalLinear.whiskerLeft_smul]
  simp only [Linear.smul_comp, Linear.comp_smul, capRot, rot]
  congr 1
  monoidal

/-- The mate of the cap of `b` after `g`, for pairings given by the cups and caps of the basis, is
the double rotation of `g`. -/
theorem pm_capRot (pb' : ExactPairing (X b') (X b)) (pa' : ExactPairing (X a') (X a))
    (pc' : ExactPairing (X c') (X c)) (t u : K) (m : Fin (N a' a o)) (n : Fin (N b' b o))
    (r : Fin (N c c' o))
    (hb : @ExactPairing.coevaluation C _ _ _ _ pb' = t • B.cup ε b' b n)
    (ha : @ExactPairing.coevaluation C _ _ _ _ pa' = u • B.cup ε a' a m)
    (hc : @ExactPairing.evaluation C _ _ _ _ pc' = B.cap ε c c' r) (g : X a' ⟶ X b ⊗ X c') :
    pm (@ExactPairing.tensor C _ _ _ _ _ _ pb' pa') pc' (B.capRot ε l g) =
      (t * u) • B.rot ε r n (B.rot ε l m g) := by
  let := pb'; let := pa'; let := pc'
  change (ρ_ _).inv ≫ _ ◁ η_ (X b' ⊗ X a') (X a ⊗ X b) ≫ _ ◁ B.capRot ε l g ▷ _ ≫
    (α_ _ _ _).inv ≫ ε_ (X c') (X c) ▷ _ ≫ (λ_ _).hom = _
  rw [ExactPairing.tensor_coevaluation]
  change (ρ_ _).inv ≫ _ ◁ (@ExactPairing.coevaluation C _ _ _ _ pb' ⊗≫
      (X b' ◁ @ExactPairing.coevaluation C _ _ _ _ pa') ▷ X b ⊗≫ 𝟙 _) ≫
    _ ◁ B.capRot ε l g ▷ _ ≫ (α_ _ _ _).inv ≫ @ExactPairing.evaluation C _ _ _ _ pc' ▷ _ ≫
      (λ_ _).hom = _
  rw [hb, ha, hc]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    monoidalComp, Linear.smul_comp, Linear.comp_smul, smul_smul, capRot, rot]
  rw [mul_comm]
  congr 1
  monoidal

end MateRot

/-! ### Dual labels and pairings of rigid data -/

section RigidData

variable (B ε) (hD : (B.data o).IsRigid)

/-- The dual label of `a` chosen by the rigidity of the data. -/
def dualL (a : ι) : ι := (hD a).choose

theorem N_dualL (a : ι) : N a (B.dualL hD a) o = 1 := (hD a).choose_spec.1

theorem N_dualL' (a : ι) : N (B.dualL hD a) a o = 1 := (hD a).choose_spec.2.1

/-- The index of the cup `s^{aa'}_1`. -/
def iL (a : ι) : Fin (N a (B.dualL hD a) o) := ⟨0, by rw [B.N_dualL hD a]; exact one_pos⟩

/-- The index of the cap `p^{a'a}_1`. -/
def iR (a : ι) : Fin (N (B.dualL hD a) a o) := ⟨0, by rw [B.N_dualL' hD a]; exact one_pos⟩

/-- The index of the unit constraint `X_a → X_1 ⊗ X_a`. -/
def uL (a : ι) : Fin (N o a a) := ⟨0, by rw [B.N_left ε]; simp⟩

/-- The index of the unit constraint `X_a → X_a ⊗ X_1`. -/
def uR (a : ι) : Fin (N a o a) := ⟨0, by rw [B.N_right ε]; simp⟩

/-- The entry `[F^{aa'a}_a]_{11}`. -/
def phiL (a : ι) : K :=
  B.Fmat a (B.dualL hD a) a a ⟨o, B.iL hD a, B.uL ε a⟩ ⟨o, B.iR hD a, B.uR ε a⟩

/-- The entry `[F^{a'aa'}_{a'}]_{11}`. -/
def phiR (a : ι) : K :=
  B.Fmat (B.dualL hD a) a (B.dualL hD a) (B.dualL hD a) ⟨o, B.iR hD a, B.uL ε _⟩
    ⟨o, B.iL hD a, B.uR ε _⟩

theorem phiL_ne_zero (a : ι) : B.phiL ε hD a ≠ 0 :=
  (hD a).choose_spec.2.2.1 _ _ rfl rfl

theorem phiR_ne_zero (a : ι) : B.phiR ε hD a ≠ 0 :=
  (hD a).choose_spec.2.2.2 _ _ rfl rfl

variable {B ε}
variable (hB : B.IsNormalized ε)

/-- The pairing `(X_a, X_{a'})` with evaluation `p^{a'a}_1` and coevaluation
`s^{aa'}_1 / [F^{aa'a}_a]_{11}`. -/
@[instance_reducible]
def pairL (a : ι) : ExactPairing (X a) (X (B.dualL hD a)) :=
  hB.exactPairing a _ (B.iL hD a) (B.uL ε a) (B.iR hD a) (B.uR ε a) (B.phiL_ne_zero ε hD a)

/-- The pairing `(X_{a'}, X_a)` with evaluation `p^{aa'}_1` and coevaluation
`s^{a'a}_1 / [F^{a'aa'}_{a'}]_{11}`. -/
@[instance_reducible]
def pairR (a : ι) : ExactPairing (X (B.dualL hD a)) (X a) :=
  hB.exactPairing _ a (B.iR hD a) (B.uL ε _) (B.iL hD a) (B.uR ε _) (B.phiR_ne_zero ε hD a)

theorem pairL_coev (a : ι) : @ExactPairing.coevaluation C _ _ _ _ (pairL hD hB a) =
    (B.phiL ε hD a)⁻¹ • B.cup ε a _ (B.iL hD a) := rfl

theorem pairL_ev (a : ι) : @ExactPairing.evaluation C _ _ _ _ (pairL hD hB a) =
    B.cap ε _ a (B.iR hD a) := rfl

theorem pairR_coev (a : ι) : @ExactPairing.coevaluation C _ _ _ _ (pairR hD hB a) =
    (B.phiR ε hD a)⁻¹ • B.cup ε _ a (B.iR hD a) := rfl

theorem pairR_ev (a : ι) : @ExactPairing.evaluation C _ _ _ _ (pairR hD hB a) =
    B.cap ε a _ (B.iL hD a) := rfl

end RigidData

/-! ### The square of the double mate -/

section DoubleMate

variable (hD : (B.data o).IsRigid) (hB : B.IsNormalized ε)

/-- The pairing `(X_a ⊗ X_b, X_{b'} ⊗ X_{a'})`. -/
abbrev pairTL (a b : ι) := @ExactPairing.tensor C _ _ _ _ _ _ (pairL hD hB a) (pairL hD hB b)

/-- The pairing `(X_{b'} ⊗ X_{a'}, X_a ⊗ X_b)`. -/
abbrev pairTR (a b : ι) := @ExactPairing.tensor C _ _ _ _ _ _ (pairR hD hB b) (pairR hD hB a)

/-- The double mate on `Hom(X_c, X_a ⊗ X_b)`. -/
abbrev dmS {a b c : ι} (f : X c ⟶ X a ⊗ X b) : X c ⟶ X a ⊗ X b :=
  dm (pairL hD hB c) (pairR hD hB c) (pairTL hD hB a b) (pairTR hD hB a b) f

/-- The double mate on `Hom(X_a ⊗ X_b, X_c)`. -/
abbrev dmP {a b c : ι} (f : X a ⊗ X b ⟶ X c) : X a ⊗ X b ⟶ X c :=
  dm (pairTL hD hB a b) (pairTR hD hB a b) (pairL hD hB c) (pairR hD hB c) f

/-- The matrix of the double mate on `Hom(X_c, X_a ⊗ X_b)`. -/
def Dmat (a b c : ι) (α β : Fin (N a b c)) : K :=
  B.scal (dmS hD hB (B.s a b c α) ≫ B.p a b c β)

omit [Fintype ι] [DecidableEq ι] in
theorem closeR_smul {A A' : C} (p : ExactPairing A A') (q : ExactPairing A' A) (r : K)
    (f : A ⟶ A) : closeR p q (r • f) = r • closeR p q f := by
  simp [closeR]

omit [Fintype ι] [DecidableEq ι] in
theorem closeL_smul {A A' : C} (p : ExactPairing A A') (q : ExactPairing A' A) (r : K)
    (f : A ⟶ A) : closeL p q (r • f) = r • closeL p q f := by
  simp [closeL]

theorem closeR_simple (a : ι) (f : X a ⟶ X a) :
    closeR (pairL hD hB a) (pairR hD hB a) f = (B.scal f * (B.phiL ε hD a)⁻¹) • 𝟙 (𝟙_ C) := by
  rw [← B.scal_smul_id f, closeR_smul, closeR, pairL_coev, pairR_ev, id_whiskerRight,
    Category.id_comp, Linear.smul_comp, cup, cap, Category.assoc, ← Category.assoc (B.s _ _ _ _),
    B.s_p, ite_eq_left rfl, Category.id_comp, Iso.inv_hom_id, smul_smul, scal_smul_one]

theorem closeL_simple (a : ι) (f : X a ⟶ X a) :
    closeL (pairL hD hB a) (pairR hD hB a) f = (B.scal f * (B.phiR ε hD a)⁻¹) • 𝟙 (𝟙_ C) := by
  rw [← B.scal_smul_id f, closeL_smul, closeL, pairR_coev, pairL_ev, whiskerLeft_id,
    Category.id_comp, Linear.smul_comp, cup, cap, Category.assoc, ← Category.assoc (B.s _ _ _ _),
    B.s_p, ite_eq_left rfl, Category.id_comp, Iso.inv_hom_id, smul_smul, scal_smul_one]

omit hD hB in
theorem eq_of_smul_id_unit (B₀ : FusionBasis K X N) (ε₀ : X o ≅ 𝟙_ C) {r t : K}
    (h : r • 𝟙 (𝟙_ C) = t • 𝟙 (𝟙_ C)) : r = t := by
  have := congrArg (fun x => B₀.scal (ε₀.hom ≫ x ≫ ε₀.inv)) h
  simpa using this

/-- The left and the right closure of an endomorphism of `X_a ⊗ X_b` agree up to the entries
`[F^{aa'a}_a]_{11}` and `[F^{a'aa'}_{a'}]_{11}`; both are computed by closing one factor at a time,
which gives an endomorphism of a simple object. -/
theorem closeL_tensor_eq (a b : ι) (f : X a ⊗ X b ⟶ X a ⊗ X b) :
    (B.phiR ε hD a * B.phiR ε hD b) • closeL (pairTL hD hB a b) (pairTR hD hB a b) f =
      (B.phiL ε hD a * B.phiL ε hD b) • closeR (pairTL hD hB a b) (pairTR hD hB a b) f := by
  have hm := closeL_ptrR (pairL hD hB a) (pairR hD hB a) (pairL hD hB b) (pairR hD hB b) f
  rw [closeL_simple, closeR_simple] at hm
  have hm' := eq_of_smul_id_unit B ε hm
  rw [closeL_tensor, closeR_tensor, closeL_simple, closeR_simple, smul_smul, smul_smul]
  congr 1
  have h1 := B.phiL_ne_zero ε hD a
  have h2 := B.phiL_ne_zero ε hD b
  have h3 := B.phiR_ne_zero ε hD a
  have h4 := B.phiR_ne_zero ε hD b
  field_simp at hm' ⊢
  linear_combination -hm'

variable (B ε) in
/-- The ratio `[F^{aa'a}_a]_{11} [F^{bb'b}_b]_{11} [F^{c'cc'}_{c'}]_{11} /
([F^{cc'c}_c]_{11} [F^{a'aa'}_{a'}]_{11} [F^{b'bb'}_{b'}]_{11})`. -/
def phiRatio (a b c : ι) : K :=
  B.phiL ε hD a * B.phiL ε hD b * B.phiR ε hD c /
    (B.phiL ε hD c * B.phiR ε hD a * B.phiR ε hD b)

omit hB in
variable (B ε) in
theorem phiRatio_ne_zero (a b c : ι) : B.phiRatio ε hD a b c ≠ 0 := by
  have := B.phiL_ne_zero ε hD; have := B.phiR_ne_zero ε hD
  unfold phiRatio
  apply div_ne_zero <;> apply mul_ne_zero <;> (try apply mul_ne_zero) <;> simp_all

/-- The coefficients of the double mate on `Hom(X_a ⊗ X_b, X_c)` are those on `Hom(X_c, X_a ⊗ X_b)`
divided by `phiRatio`. -/
theorem scal_s_dmP (a b c : ι) (α β : Fin (N a b c)) :
    B.scal (B.s a b c α ≫ dmP hD hB (B.p a b c β)) =
      Dmat hD hB a b c α β / B.phiRatio ε hD a b c := by
  have hR := closeR_comp (pairTL hD hB a b) (pairTR hD hB a b) (pairL hD hB c) (pairR hD hB c)
    (B.p a b c β) (B.s a b c α)
  have hL := closeL_comp (pairTL hD hB a b) (pairTR hD hB a b) (pairL hD hB c) (pairR hD hB c)
    (B.p a b c β) (B.s a b c α)
  have h := closeL_tensor_eq hD hB a b (B.p a b c β ≫ B.s a b c α)
  rw [hR, hL, closeR_simple, closeL_simple, smul_smul, smul_smul] at h
  have h' := eq_of_smul_id_unit B ε h
  have h1 := B.phiL_ne_zero ε hD; have h2 := B.phiR_ne_zero ε hD
  unfold phiRatio Dmat
  have := h1 a; have := h1 b; have := h1 c; have := h2 a; have := h2 b; have := h2 c
  field_simp at h' ⊢
  linear_combination -h'

/-- **The square of the double mate.** On `Hom(X_c, X_a ⊗ X_b)` the square of the double mate is
multiplication by `phiRatio`. This is the skeletal form of the statement that the quadruple dual
acts by scalars [FG, Lemma 3.7]; the proof compares the left and the right closure of a vertex. -/
theorem Dmat_sq (a b c : ι) (α β : Fin (N a b c)) :
    ∑ γ, Dmat hD hB a b c α γ * Dmat hD hB a b c γ β =
      if α = β then B.phiRatio ε hD a b c else 0 := by
  have hf := dm_comp (pairL hD hB c) (pairR hD hB c) (pairTL hD hB a b) (pairTR hD hB a b)
    (pairL hD hB c) (pairR hD hB c) (B.s a b c α) (B.p a b c β)
  have he := B.expand (B.s a b) (B.p a b) (B.sum_p_s a b) (dmS hD hB (B.s a b c α))
  rw [← dmS, ← dmP, he, Preadditive.sum_comp] at hf
  have h := congrArg B.scal hf
  simp only [Linear.smul_comp, scal_sum, scal_smul, scal_s_dmP, B.s_p] at h
  have hR := B.phiRatio_ne_zero ε hD a b c
  have key : ∑ γ, Dmat hD hB a b c α γ * Dmat hD hB a b c γ β =
      B.phiRatio ε hD a b c * B.scal (dm (pairL hD hB c) (pairR hD hB c) (pairL hD hB c)
        (pairR hD hB c) (if α = β then 𝟙 (X c) else 0)) := by
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    unfold Dmat
    field_simp
  rw [key]
  split_ifs
  · rw [dm_id, scal_id, mul_one]
  · have h0 : (0 : X c ⟶ X c) = (0 : K) • (0 : X c ⟶ X c) := by simp
    rw [h0, dm, pm_smul, pm_smul, zero_smul, scal_zero, mul_zero]

variable (B ε) in
/-- The sum `∑_{μ,κ} F^{abc'}_1 F^{bc'a}_1 F^{c'ab}_1` of [Ver24, Eq. (2.17)], with the entry `(α,
β)` in place of the diagonal entry `(i, i)`. -/
def Fsum (a b c : ι) (α β : Fin (N a b c)) : K :=
  ∑ μ : Fin (N b (B.dualL hD c) (B.dualL hD a)),
    ∑ κ : Fin (N (B.dualL hD c) a (B.dualL hD b)),
      B.Fmat a b (B.dualL hD c) o ⟨c, α, B.iL hD c⟩ ⟨_, μ, B.iL hD a⟩ *
      B.Fmat b (B.dualL hD c) a o ⟨_, μ, B.iR hD a⟩ ⟨_, κ, B.iL hD b⟩ *
      B.Fmat (B.dualL hD c) a b o ⟨_, κ, B.iR hD b⟩ ⟨c, β, B.iR hD c⟩

/-- The double mate on vertices is the triple rotation; its matrix is `phiRatio` times the sum of
products of three F-matrix entries. -/
theorem Dmat_eq (a b c : ι) (α β : Fin (N a b c)) :
    Dmat hD hB a b c α β = B.phiRatio ε hD a b c * B.Fsum hD a b c α β := by
  unfold Dmat dmS dm
  rw [pm_eq_capRot (B := B) (ε := ε) (B.iR hD a) (B.iL hD c) (B.iR hD b) _ _ _ _
      (pairL_coev hD hB c) (pairL_ev hD hB a) (pairL_ev hD hB b), pm_smul,
    pm_capRot (B := B) (ε := ε) (B.iR hD b) _ _ _ _ _ (B.iR hD a) (B.iR hD b) (B.iL hD c)
      (pairR_coev hD hB b) (pairR_coev hD hB a) (pairR_ev hD hB c), smul_smul,
    Linear.smul_comp, scal_smul, scal_rot3]
  have r1 := fun μ => hB.scal_rot (B.iR hD a) (B.iL hD c) (B.N_dualL hD a) α μ (B.iL hD a)
    (B.uL ε a) (B.uR ε a)
  have r2 := fun (μ : Fin (N b (B.dualL hD c) (B.dualL hD a))) κ => hB.scal_rot (B.iR hD b)
    (B.iR hD a) (B.N_dualL hD b) μ κ (B.iL hD b) (B.uL ε b) (B.uR ε b)
  have r3 := fun (κ : Fin (N (B.dualL hD c) a (B.dualL hD b))) => hB.scal_rot (B.iL hD c)
    (B.iR hD b) (B.N_dualL' hD c) κ β (B.iR hD c) (B.uL ε _) (B.uR ε _)
  simp only [r1, r2, r3]
  change _ * ∑ μ, ∑ κ, (B.phiL ε hD a * _) * (B.phiL ε hD b * _) * (B.phiR ε hD c * _) = _
  simp only [show ∀ x y z : K, B.phiL ε hD a * x * (B.phiL ε hD b * y) * (B.phiR ε hD c * z) =
    B.phiL ε hD a * B.phiL ε hD b * B.phiR ε hD c * (x * y * z) from fun _ _ _ => by ring,
    ← Finset.mul_sum]
  unfold phiRatio Fsum
  have h1 := B.phiL_ne_zero ε hD c
  have h2 := B.phiR_ne_zero ε hD a
  have h3 := B.phiR_ne_zero ε hD b
  field_simp

include hB in
/-- **The identity `R·M² = 1`.** The matrix `∑_{μ,κ} F^{abc'}_1 F^{bc'a}_1 F^{c'ab}_1` squares to
the inverse of `phiRatio`. No pivotal structure is needed. -/
theorem Fsum_sq (a b c : ι) (α β : Fin (N a b c)) :
    B.phiRatio ε hD a b c * ∑ γ, B.Fsum hD a b c α γ * B.Fsum hD a b c γ β =
      if α = β then 1 else 0 := by
  have h := Dmat_sq hD hB a b c α β
  simp only [Dmat_eq] at h
  have hR := B.phiRatio_ne_zero ε hD a b c
  have h' : B.phiRatio ε hD a b c * (B.phiRatio ε hD a b c *
      ∑ γ, B.Fsum hD a b c α γ * B.Fsum hD a b c γ β) =
      B.phiRatio ε hD a b c * (if α = β then 1 else 0) := by
    calc _ = ∑ γ, B.phiRatio ε hD a b c * B.Fsum hD a b c α γ *
          (B.phiRatio ε hD a b c * B.Fsum hD a b c γ β) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun γ _ => by ring
      _ = _ := h
      _ = _ := by split_ifs <;> simp
  exact mul_left_cancel₀ hR h'

/-! #### Entries with a unit label -/

omit [Fintype ι] [DecidableEq ι] in
theorem heq_of_card_one {n m : ℕ} (i : Fin n) (j : Fin m) (hn : n = 1) (hm : m = 1) : HEq i j := by
  subst hn hm; exact heq_of_eq (Subsingleton.elim _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem fin_eq_of_card_one {n : ℕ} (hn : n = 1) (i j : Fin n) : i = j := by
  subst hn; exact Subsingleton.elim _ _

include hB in
theorem Fmat_eq_one_left {a b c d : ι} (ha : a = o) (x : LeftPath N a b c d)
    (y : RightPath N a b c d) (hx : N x.1 c d = 1) (hy : N b c y.1 = 1) :
    B.Fmat a b c d x y = 1 := by
  subst ha; rw [hB.Fmat_left]; simp [heq_of_card_one _ _ hx hy]

include hB in
theorem Fmat_eq_one_middle {a b c d : ι} (hb : b = o) (x : LeftPath N a b c d)
    (y : RightPath N a b c d) (hx : N x.1 c d = 1) (hy : N a y.1 d = 1) :
    B.Fmat a b c d x y = 1 := by
  subst hb; rw [hB.Fmat_middle]; simp [heq_of_card_one _ _ hx hy]

include hB in
theorem Fmat_eq_one_right {a b c d : ι} (hc : c = o) (x : LeftPath N a b c d)
    (y : RightPath N a b c d) (hx : N a b x.1 = 1) (hy : N a y.1 d = 1) :
    B.Fmat a b c d x y = 1 := by
  subst hc; rw [hB.Fmat_right]; simp [heq_of_card_one _ _ hx hy]

omit hB in
variable (ε) in
include ε in
/-- The dual of the unit label is the unit label. -/
theorem dualL_unit : B.dualL hD o = o := (B.eq_of_left ε (B.iL hD o)).symm

include hB in
/-- The dual of the dual of `a` is `a`: both are right duals of `X_{a'}`. -/
theorem dualL_dualL (a : ι) : B.dualL hD (B.dualL hD a) = a := by
  by_contra h
  have e := rightDualIso (pairL hD hB (B.dualL hD a)) (pairR hD hB a)
  have h0 := B.hom_eq_zero _ _ h e.hom
  exact B.id_ne_zero' _ (by rw [← e.hom_inv_id, h0, Limits.zero_comp])

set_option linter.unusedSimpArgs false in
include hB in
theorem phiL_unit : B.phiL ε hD o = 1 := by
  have := dualL_unit ε hD
  unfold phiL
  rw [Fmat_eq_one_left hB rfl] <;> simp [B.N_left ε, B.N_right ε, this]

set_option linter.unusedSimpArgs false in
include hB in
theorem phiR_unit : B.phiR ε hD o = 1 := by
  have := dualL_unit ε hD
  unfold phiR
  rw [Fmat_eq_one_left hB this] <;> simp [B.N_left ε, B.N_right ε, this]

include hB in
theorem phiL_dualL (a : ι) : B.phiL ε hD (B.dualL hD a) = B.phiR ε hD a := by
  have key : ∀ b, b = a → ∀ (x : LeftPath N (B.dualL hD a) b (B.dualL hD a) (B.dualL hD a))
      (y : RightPath N (B.dualL hD a) b (B.dualL hD a) (B.dualL hD a)), x.1 = o → y.1 = o →
      B.Fmat _ b _ _ x y = B.phiR ε hD a := by
    intro b hb
    subst hb
    rintro ⟨e, α, β⟩ ⟨f, μ, ν⟩ (he : e = o) (hf : f = o)
    subst he hf
    unfold phiR
    rw [fin_eq_of_card_one (B.N_dualL' hD b) α (B.iR hD b),
      fin_eq_of_card_one (by simp [B.N_left ε]) β (B.uL ε _),
      fin_eq_of_card_one (B.N_dualL hD b) μ (B.iL hD b),
      fin_eq_of_card_one (by simp [B.N_right ε]) ν (B.uR ε _)]
  exact key _ (dualL_dualL hD hB a) _ _ rfl rfl

include hB in
theorem phiR_dualL (a : ι) : B.phiR ε hD (B.dualL hD a) = B.phiL ε hD a := by
  have key : ∀ b, b = a → ∀ (x : LeftPath N b (B.dualL hD a) b b)
      (y : RightPath N b (B.dualL hD a) b b), x.1 = o → y.1 = o →
      B.Fmat b _ b b x y = B.phiL ε hD a := by
    intro b hb
    subst hb
    rintro ⟨e, α, β⟩ ⟨f, μ, ν⟩ (he : e = o) (hf : f = o)
    subst he hf
    unfold phiL
    rw [fin_eq_of_card_one (B.N_dualL hD b) α (B.iL hD b),
      fin_eq_of_card_one (by simp [B.N_left ε]) β (B.uL ε _),
      fin_eq_of_card_one (B.N_dualL' hD b) μ (B.iR hD b),
      fin_eq_of_card_one (by simp [B.N_right ε]) ν (B.uR ε _)]
  exact key _ (dualL_dualL hD hB a) _ _ rfl rfl

set_option linter.unusedSimpArgs false in
theorem Dmat_unit (α β : Fin (N o o o)) : Dmat hD hB o o o α β = 1 := by
  have hu := dualL_unit ε hD
  have h1 : ∀ μ κ,
      B.Fmat o o (B.dualL hD o) o ⟨o, α, B.iL hD o⟩ ⟨_, μ, B.iL hD o⟩ *
      B.Fmat o (B.dualL hD o) o o ⟨_, μ, B.iR hD o⟩ ⟨_, κ, B.iL hD o⟩ *
      B.Fmat (B.dualL hD o) o o o ⟨_, κ, B.iR hD o⟩ ⟨o, β, B.iR hD o⟩ = 1 := by
    intro μ κ
    rw [Fmat_eq_one_left hB rfl, Fmat_eq_one_left hB rfl, Fmat_eq_one_left hB hu] <;>
      simp [B.N_left ε, B.N_right ε, hu]
  rw [Dmat_eq, phiRatio, Fsum]
  simp only [h1, phiL_unit hD hB, phiR_unit hD hB, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp [B.N_left ε, B.N_right ε, hu]

set_option linter.unusedSimpArgs false in
theorem Dmat_dualL (a : ι) (α β : Fin (N a (B.dualL hD a) o)) :
    Dmat hD hB a (B.dualL hD a) o α β = 1 := by
  have hu := dualL_unit ε hD
  have hd := dualL_dualL hD hB a
  have h1 : ∀ μ κ,
      B.Fmat a (B.dualL hD a) (B.dualL hD o) o ⟨o, α, B.iL hD o⟩ ⟨_, μ, B.iL hD a⟩ *
      B.Fmat (B.dualL hD a) (B.dualL hD o) a o ⟨_, μ, B.iR hD a⟩
        ⟨_, κ, B.iL hD (B.dualL hD a)⟩ *
      B.Fmat (B.dualL hD o) a (B.dualL hD a) o ⟨_, κ, B.iR hD (B.dualL hD a)⟩
        ⟨o, β, B.iR hD o⟩ = 1 := by
    intro μ κ
    rw [Fmat_eq_one_right hB hu, Fmat_eq_one_middle hB hu, Fmat_eq_one_left hB hu] <;>
      simp [B.N_left ε, B.N_right ε, hu, hd, B.N_dualL, B.N_dualL']
  rw [Dmat_eq, phiRatio, Fsum]
  simp only [h1, phiL_unit hD hB, phiR_unit hD hB, phiL_dualL hD hB, phiR_dualL hD hB,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have := B.phiL_ne_zero ε hD a
  have := B.phiR_ne_zero ε hD a
  field_simp
  simp [B.N_left ε, B.N_right ε, hu, hd]

end DoubleMate

/-! ### The pivotal equations -/

section PivotalEq

variable [RightRigidCategory C] [PivotalCategory C]

attribute [-instance] hasRightDualUnit

omit [Fintype ι] [DecidableEq ι] in
/-- If the pivotal structure is a multiple of the comparison for explicit pairings on `A` and on
`B`, then the double mate of `f : A → B` is a multiple of `f`. -/
theorem smul_eq_smul_pm_pm {A B A' B' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A)
    (pB : ExactPairing B B') (qB : ExactPairing B' B) (f : A ⟶ B) (rA rB : K)
    (hA : (pivot A).hom = rA • kappa pA qA) (hB : (pivot B).hom = rB • kappa pB qB) :
    rB • f = rA • pm qB qA (pm pA pB f) := by
  have h := pivot_naturality f
  rw [hA, hB, Linear.comp_smul, Linear.smul_comp, kappa_naturality pA qA pB qB f,
    ← Linear.smul_comp, ← Linear.smul_comp] at h
  exact (cancel_mono (kappa pB qB)).mp h

omit [Fintype ι] [DecidableEq ι] in
theorem pivot_tensor_smul {A B A' B' : C} (pA : ExactPairing A A') (qA : ExactPairing A' A)
    (pB : ExactPairing B B') (qB : ExactPairing B' B) (rA rB : K)
    (hA : (pivot A).hom = rA • kappa pA qA) (hB : (pivot B).hom = rB • kappa pB qB) :
    (pivot (A ⊗ B)).hom = (rA * rB) • kappa (@ExactPairing.tensor C _ _ A B A' B' pA pB)
      (@ExactPairing.tensor C _ _ B' A' B A qB qA) := by
  rw [pivot_tensor, hA, hB, kappa_tensor, tensorHom_def, tensorHom_def]
  simp [smul_smul, mul_comm]

variable (hD : (B.data o).IsRigid) (hB : B.IsNormalized ε)

/-- The P-symbol of `a`: the pivotal structure of `X_a` as a multiple of the comparison
`X_a ≅ X_a**` given by the pairings `(X_a, X_{a'})` and `(X_{a'}, X_a)`. -/
def pSymbol (a : ι) : K :=
  B.scal ((pivot (X a)).hom ≫ inv (kappa (pairL hD hB a) (pairR hD hB a)))

theorem pivot_eq (a : ι) :
    (pivot (X a)).hom = pSymbol hD hB a • kappa (pairL hD hB a) (pairR hD hB a) := by
  calc (pivot (X a)).hom = ((pivot (X a)).hom ≫ inv (kappa (pairL hD hB a) (pairR hD hB a))) ≫
        kappa (pairL hD hB a) (pairR hD hB a) := by simp
    _ = _ := by rw [← B.scal_smul_id ((pivot (X a)).hom ≫ _), Linear.smul_comp, Category.id_comp,
        pSymbol]

/-- The pivotal structure acts on vertices through the double mate: `p_a p_b δ_{αβ} = p_c D_{αβ}`.
-/
theorem pSymbol_eq_Dmat (a b c : ι) (α β : Fin (N a b c)) :
    (if α = β then pSymbol hD hB a * pSymbol hD hB b else 0) =
      pSymbol hD hB c * Dmat hD hB a b c α β := by
  have hf := smul_eq_smul_pm_pm (pairL hD hB c) (pairR hD hB c) (pairTL hD hB a b)
    (pairTR hD hB a b) (B.s a b c α) _ _ (pivot_eq hD hB c)
    (pivot_tensor_smul _ _ _ _ _ _ (pivot_eq hD hB a) (pivot_eq hD hB b))
  have h := congrArg (fun g => B.scal (g ≫ B.p a b c β)) hf
  simp only [Linear.smul_comp, scal_smul, B.s_p] at h
  unfold Dmat
  split_ifs at h ⊢
  · simpa using h
  · simpa using h

/-- The pivotal equation in the form given by the triple rotation of a vertex:
`p_a p_b δ_{αβ} = p_c · phiRatio · ∑ F^{abc'}_1 F^{bc'a}_1 F^{c'ab}_1`. -/
theorem pSymbol_eq (a b c : ι) (α β : Fin (N a b c)) :
    (if α = β then pSymbol hD hB a * pSymbol hD hB b else 0) =
      pSymbol hD hB c * B.phiRatio ε hD a b c * B.Fsum hD a b c α β := by
  rw [pSymbol_eq_Dmat, Dmat_eq, mul_assoc]

theorem pSymbol_ne_zero (a : ι) : pSymbol hD hB a ≠ 0 := by
  intro h
  have h1 := (pivot (X a)).hom_inv_id
  rw [pivot_eq hD hB a, h, zero_smul, Limits.zero_comp] at h1
  have := congrArg B.scal h1
  simp at this

/-- **The pivotal equation [Ver24, Eq. (2.17)]**, as an identity of matrices:
`p_c / (p_a p_b) δ_{αβ} = ∑_{μ,κ} F^{abc'}_1 F^{bc'a}_1 F^{c'ab}_1`. -/
theorem pSymbol_eq_vercleyen (a b c : ι) (α β : Fin (N a b c)) :
    (if α = β then pSymbol hD hB c / (pSymbol hD hB a * pSymbol hD hB b) else 0) =
      B.Fsum hD a b c α β := by
  have hpa := pSymbol_ne_zero hD hB a
  have hpb := pSymbol_ne_zero hD hB b
  have hpc := pSymbol_ne_zero hD hB c
  set r := pSymbol hD hB a * pSymbol hD hB b / pSymbol hD hB c with hr
  have hD' : ∀ γ δ, Dmat hD hB a b c γ δ = if γ = δ then r else 0 := by
    intro γ δ
    have := pSymbol_eq_Dmat hD hB a b c γ δ
    split_ifs at this ⊢
    · rw [hr]; field_simp; linear_combination -this
    · exact (mul_eq_zero.mp this.symm).resolve_left hpc
  have hsq := Dmat_sq hD hB a b c α α
  simp only [hD'] at hsq
  rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [hγ, Ne.symm hγ]) (by simp)] at hsq
  simp only [ite_true] at hsq
  have hR := B.phiRatio_ne_zero ε hD a b c
  have hF : B.Fsum hD a b c α β = Dmat hD hB a b c α β / B.phiRatio ε hD a b c := by
    rw [Dmat_eq]; field_simp
  rw [hF, hD', ← hsq]
  split_ifs
  · rw [hr]; field_simp
  · simp

/-- The left dimension of `X_a` is `p_a / [F^{aa'a}_a]_{11}` [Ver24, Eq. (2.18)]. -/
theorem leftDim_eq (a : ι) :
    leftDim C (X a) = (pSymbol hD hB a / B.phiL ε hD a) • 𝟙 (𝟙_ C) := by
  have hq : qtrace ((pSymbol hD hB a) • kappa (pairL hD hB a) (pairR hD hB a)) =
      pSymbol hD hB a • qtrace (kappa (pairL hD hB a) (pairR hD hB a)) := by
    simp [qtrace]
  rw [leftDim, leftTrace, Category.id_comp, pivot_eq hD hB a, hq, qtrace_kappa, pairL_coev,
    pairR_ev, Linear.smul_comp, smul_smul, cup, cap, Category.assoc, ← Category.assoc (B.s _ _ _ _),
    B.s_p, ite_eq_left rfl, Category.id_comp, Iso.inv_hom_id, div_eq_mul_inv]

end PivotalEq

/-! ### From P-symbols to a pivotal structure -/

section Converse

variable [RightRigidCategory C]

attribute [-instance] hasRightDualUnit

variable (hD : (B.data o).IsRigid) (hB : B.IsNormalized ε) (r : ι → K)

/-- The candidate pivotal structure on `X_a`: `r_a` times the comparison `X_a ≅ X_a**`. -/
abbrev kr (a : ι) : X a ⟶ ((X a)ᘁ)ᘁ := r a • kappa (pairL hD hB a) (pairR hD hB a)

/-- On morphisms between simple objects the candidate is natural. -/
theorem kr_naturality {a b : ι} (g : X a ⟶ X b) :
    kr hD hB r a ≫ (gᘁ)ᘁ = g ≫ kr hD hB r b := by
  by_cases hab : a = b
  · subst hab
    rw [← B.scal_smul_id g, rightAdjointMate_smul', rightAdjointMate_smul', rightAdjointMate_id,
      rightAdjointMate_id, Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
  · rw [B.hom_eq_zero a b hab g]
    have h0 : (0 : X a ⟶ X b) = (0 : K) • 0 := by simp
    rw [h0, rightAdjointMate_smul', rightAdjointMate_smul']
    simp

variable {r}

/-- The candidate pivotal structure on an object with a decomposition into the `X_a`. -/
def pivSum {Y : C} {n : ℕ} (a : Fin n → ι) (p : ∀ m, Y ⟶ X (a m)) (q : ∀ m, X (a m) ⟶ Y) :
    Y ⟶ (Yᘁ)ᘁ :=
  ∑ m, p m ≫ kr hD hB r (a m) ≫ ((q m)ᘁ)ᘁ

theorem comp_pivSum {Y : C} {n : ℕ} (a : Fin n → ι) (p : ∀ m, Y ⟶ X (a m))
    (q : ∀ m, X (a m) ⟶ Y) (hpq : ∑ m, p m ≫ q m = 𝟙 Y) {b : ι} (g : X b ⟶ Y) :
    g ≫ pivSum hD hB (r := r) a p q = kr hD hB r b ≫ (gᘁ)ᘁ := by
  calc g ≫ pivSum hD hB a p q = ∑ m, kr hD hB r b ≫ ((g ≫ p m ≫ q m)ᘁ)ᘁ := by
        rw [pivSum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Category.assoc, ← Category.assoc (g ≫ p m), ← kr_naturality hD hB r (g ≫ p m),
          Category.assoc,
          ← ddual_comp, Category.assoc]
    _ = kr hD hB r b ≫ (gᘁ)ᘁ := by
        rw [← Preadditive.comp_sum, ← rightAdjointMate_sum', ← rightAdjointMate_sum']
        simp only [← Preadditive.comp_sum, hpq, Category.comp_id]

variable (hdec : ∀ Y : C, ∃ (n : ℕ) (a : Fin n → ι) (p : ∀ m, Y ⟶ X (a m))
  (q : ∀ m, X (a m) ⟶ Y), ∑ m, p m ≫ q m = 𝟙 Y)

variable (r) in
/-- The candidate pivotal structure, defined through a chosen decomposition. -/
def piv (Y : C) : Y ⟶ (Yᘁ)ᘁ :=
  pivSum hD hB (r := r) (hdec Y).choose_spec.choose (hdec Y).choose_spec.choose_spec.choose
    (hdec Y).choose_spec.choose_spec.choose_spec.choose

theorem simple_comp_piv {Y : C} {b : ι} (g : X b ⟶ Y) :
    g ≫ piv hD hB r hdec Y = kr hD hB r b ≫ (gᘁ)ᘁ :=
  comp_pivSum hD hB _ _ _ (hdec Y).choose_spec.choose_spec.choose_spec.choose_spec g

theorem piv_simple (b : ι) : piv hD hB r hdec (X b) = kr hD hB r b := by
  simpa using simple_comp_piv hD hB hdec (r := r) (𝟙 (X b))

theorem piv_naturality {Y Z : C} (f : Y ⟶ Z) :
    f ≫ piv hD hB r hdec Z = piv hD hB r hdec Y ≫ (fᘁ)ᘁ := by
  obtain ⟨n, a, p, q, hpq⟩ := hdec Y
  calc f ≫ piv hD hB r hdec Z = (∑ m, p m ≫ q m) ≫ f ≫ piv hD hB r hdec Z := by
        rw [hpq, Category.id_comp]
    _ = (∑ m, p m ≫ q m) ≫ piv hD hB r hdec Y ≫ (fᘁ)ᘁ := by
        simp only [Preadditive.sum_comp, Category.assoc]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Category.assoc (q m) f, simple_comp_piv, ← Category.assoc (q m), simple_comp_piv,
          Category.assoc, ddual_comp]
    _ = _ := by rw [hpq, Category.id_comp]

theorem isIso_kr {a : ι} (h : r a ≠ 0) : IsIso (kr hD hB r a) :=
  ⟨⟨(r a)⁻¹ • inv (kappa (pairL hD hB a) (pairR hD hB a)), by simp [smul_smul, h],
    by simp [smul_smul, h]⟩⟩

theorem isIso_piv (hr : ∀ a, r a ≠ 0) (Y : C) : IsIso (piv hD hB r hdec Y) := by
  obtain ⟨n, a, p, q, hpq⟩ := hdec Y
  have := fun m => isIso_kr hD hB (r := r) (hr (a m))
  refine ⟨⟨∑ m, ((p m)ᘁ)ᘁ ≫ inv (kr hD hB r (a m)) ≫ q m, ?_, ?_⟩⟩
  · rw [Preadditive.comp_sum, ← hpq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Category.assoc, ← piv_naturality, Category.assoc, ← Category.assoc _ (inv _),
      piv_simple, IsIso.hom_inv_id, Category.id_comp]
  · simp only [Preadditive.sum_comp, Category.assoc, simple_comp_piv, IsIso.inv_hom_id_assoc,
      ← ddual_comp]
    rw [← rightAdjointMate_sum', ← rightAdjointMate_sum', hpq, rightAdjointMate_id,
      rightAdjointMate_id]

variable (r) in
/-- The P-symbol equations, in the form `r_a r_b δ_{αβ} = r_c D_{αβ}`. -/
def IsPSolution : Prop :=
  ∀ a b c (α β : Fin (N a b c)),
    (if α = β then r a * r b else 0) = r c * Dmat hD hB a b c α β

theorem smul_dmS (hr : IsPSolution hD hB r) (a b c : ι) (α : Fin (N a b c)) :
    r c • dmS hD hB (B.s a b c α) = (r a * r b) • B.s a b c α := by
  rw [B.expand (B.s a b) (B.p a b) (B.sum_p_s a b) (dmS hD hB (B.s a b c α)), Finset.smul_sum]
  simp only [smul_smul]
  calc ∑ t, (r c * B.scal (dmS hD hB (B.s a b c α) ≫ B.p a b c t)) • B.s a b c t
      = ∑ t, (if α = t then r a * r b else 0) • B.s a b c t :=
        Finset.sum_congr rfl fun t _ => by rw [hr a b c α t]; rfl
    _ = _ := by simp

theorem piv_tensor_simple (hr : IsPSolution hD hB r) (a b : ι) :
    piv hD hB r hdec (X a ⊗ X b) =
      (kr hD hB r a ⊗ₘ kr hD hB r b) ≫ doubleDualTensorHom (X a) (X b) := by
  have hR : (kr hD hB r a ⊗ₘ kr hD hB r b) ≫ doubleDualTensorHom (X a) (X b) =
      (r a * r b) • kappa (pairTL hD hB a b) (pairTR hD hB a b) := by
    rw [kappa_tensor, tensorHom_def, tensorHom_def]
    simp [smul_smul, mul_comm]
  rw [hR, ← Category.id_comp (piv hD hB r hdec _), ← B.sum_p_s a b]
  simp only [Preadditive.sum_comp, Category.assoc, simple_comp_piv]
  rw [← Category.id_comp (kappa (pairTL hD hB a b) _), ← B.sum_p_s a b, Preadditive.sum_comp,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [kr, Linear.smul_comp, kappa_naturality (pairL hD hB c) (pairR hD hB c) (pairTL hD hB a b)
    (pairTR hD hB a b), ← Linear.smul_comp]
  change B.p a b c α ≫ (r c • dmS hD hB (B.s a b c α)) ≫ _ = _
  rw [smul_dmS hD hB hr, Linear.smul_comp, Linear.comp_smul, Category.assoc]

theorem piv_tensor (hr : IsPSolution hD hB r) (Y Z : C) :
    piv hD hB r hdec (Y ⊗ Z) =
      (piv hD hB r hdec Y ⊗ₘ piv hD hB r hdec Z) ≫ doubleDualTensorHom Y Z := by
  obtain ⟨n, a, p, q, hpq⟩ := hdec Y
  obtain ⟨n', a', p', q', hpq'⟩ := hdec Z
  have h1 : 𝟙 (Y ⊗ Z) = ∑ m, ∑ m', (p m ⊗ₘ p' m') ≫ (q m ⊗ₘ q' m') := by
    rw [← id_tensorHom_id, ← hpq, ← hpq', sum_tensor]
    simp only [tensor_sum, tensorHom_comp_tensorHom]
  rw [← Category.id_comp (piv hD hB r hdec (Y ⊗ Z)),
    ← Category.id_comp ((piv hD hB r hdec Y ⊗ₘ piv hD hB r hdec Z) ≫ doubleDualTensorHom Y Z), h1]
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  congr 1
  rw [piv_naturality, piv_tensor_simple hD hB hdec hr, Category.assoc,
    ← doubleDualTensorHom_naturality, ← Category.assoc, tensorHom_comp_tensorHom,
    ← simple_comp_piv, ← simple_comp_piv, ← tensorHom_comp_tensorHom, Category.assoc]

/-- **The pivotal structure of a solution of the P-symbol equations.** It is `r_a` times the
comparison `X_a ≅ X_a**` on the simple objects, and extended to all objects through their
decompositions. -/
@[instance_reducible]
def pivotalOfPSymbol (hr0 : ∀ a, r a ≠ 0) (hr : IsPSolution hD hB r) : PivotalCategory C where
  pivot Y := have := isIso_piv hD hB hdec hr0 Y; asIso (piv hD hB r hdec Y)
  pivot_naturality f := piv_naturality hD hB hdec f
  pivot_tensor Y Z := piv_tensor hD hB hdec hr Y Z

/-- The P-symbols of the constructed pivotal structure are the given solution. -/
theorem pSymbol_pivotalOfPSymbol (hr0 : ∀ a, r a ≠ 0) (hr : IsPSolution hD hB r) (a : ι) :
    letI := pivotalOfPSymbol hD hB hdec hr0 hr
    pSymbol hD hB a = r a := by
  change B.scal (piv hD hB r hdec (X a) ≫ inv _) = r a
  rw [piv_simple, kr, Linear.smul_comp, IsIso.hom_inv_id, scal_smul_one]

/-- A pivotal structure is the extension of its P-symbols. -/
theorem pivot_eq_pivSum [PivotalCategory C] {Y : C} {n : ℕ} (a : Fin n → ι)
    (p : ∀ m, Y ⟶ X (a m)) (q : ∀ m, X (a m) ⟶ Y) (hpq : ∑ m, p m ≫ q m = 𝟙 Y) :
    (pivot Y).hom = pivSum hD hB (r := pSymbol hD hB) a p q := by
  rw [← Category.id_comp (pivot Y).hom, ← hpq, Preadditive.sum_comp, pivSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Category.assoc, pivot_naturality, pivot_eq hD hB]

include hdec in
/-- A pivotal structure is determined by its P-symbols. -/
theorem pivotalCategory_ext (P Q : PivotalCategory C)
    (h : ∀ a, (letI := P; pSymbol hD hB a) = (letI := Q; pSymbol hD hB a)) : P = Q := by
  have hP : ∀ Y, (P.pivot Y).hom = (Q.pivot Y).hom := by
    intro Y
    obtain ⟨n, a, p, q, hpq⟩ := hdec Y
    have h1 := (letI := P; pivot_eq_pivSum hD hB a p q hpq)
    have h2 := (letI := Q; pivot_eq_pivSum hD hB a p q hpq)
    simp only [pivSum, kr, h] at h1
    exact h1.trans h2.symm
  obtain ⟨pP, nP, tP⟩ := P
  obtain ⟨pQ, nQ, tQ⟩ := Q
  have : pP = pQ := funext fun Y => Iso.ext (hP Y)
  subst this
  rfl

/-- Vercleyen's form of the equations implies the form `r_a r_b δ_{αβ} = r_c D_{αβ}`. -/
theorem isPSolution_of_vercleyen (hr0 : ∀ a, r a ≠ 0)
    (hV : ∀ a b c (α β : Fin (N a b c)),
      (if α = β then r c / (r a * r b) else 0) = B.Fsum hD a b c α β) :
    IsPSolution hD hB r := by
  intro a b c α β
  set t := B.phiRatio ε hD a b c * (r c / (r a * r b)) with ht
  have hDm : ∀ γ δ, Dmat hD hB a b c γ δ = if γ = δ then t else 0 := by
    intro γ δ
    rw [Dmat_eq, ← hV]
    split_ifs <;> simp [ht]
  have hsq := Dmat_sq hD hB a b c α α
  simp only [hDm] at hsq
  rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [hγ, Ne.symm hγ]) (by simp)] at hsq
  simp only [ite_true] at hsq
  have hR := B.phiRatio_ne_zero ε hD a b c
  have hra := hr0 a; have hrb := hr0 b; have hrc := hr0 c
  have htt : t ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsq; exact hR hsq.symm
  have key : r a * r b = r c * t := by
    have hsq' : t * t = B.phiRatio ε hD a b c := by rw [ht]; exact hsq
    have h3 : t * (r a * r b) = t * (r c * t) := by
      rw [show t * (r c * t) = r c * (t * t) by ring, hsq', ht]
      field_simp
    exact mul_left_cancel₀ htt h3
  rw [hDm]
  split_ifs
  · exact key
  · simp

/-- Every solution of the pivotal equations has `p_1 = 1` [Ver24, Eq. (2.15)]. -/
theorem IsPSolution.unit (hr0 : ∀ a, r a ≠ 0) (hr : IsPSolution hD hB r) : r o = 1 := by
  have h := hr o o o (B.uL ε o) (B.uL ε o)
  rw [ite_eq_left rfl, Dmat_unit, mul_one] at h
  exact mul_left_cancel₀ (hr0 o) (h.trans (mul_one _).symm)

/-- Every solution of the pivotal equations has `p_a p_{a'} = 1` [Ver24, Eq. (2.16)]. -/
theorem IsPSolution.dual (hr0 : ∀ a, r a ≠ 0) (hr : IsPSolution hD hB r) (a : ι) :
    r a * r (B.dualL hD a) = 1 := by
  have h := hr a (B.dualL hD a) o (B.iL hD a) (B.iL hD a)
  rwa [ite_eq_left rfl, Dmat_dualL, mul_one, hr.unit hD hB hr0] at h

/-- The P-symbols of a pivotal structure solve the pivotal equations. -/
theorem isPSolution_pSymbol [PivotalCategory C] : IsPSolution hD hB (pSymbol hD hB) :=
  pSymbol_eq_Dmat hD hB

/-- `p_1 = 1` [Ver24, Eq. (2.15)]. -/
theorem pSymbol_unit [PivotalCategory C] : pSymbol hD hB o = 1 :=
  (isPSolution_pSymbol hD hB).unit hD hB (pSymbol_ne_zero hD hB)

/-- `p_{a'} = p_a⁻¹` [Ver24, Eq. (2.16)]. -/
theorem pSymbol_dualL [PivotalCategory C] (a : ι) :
    pSymbol hD hB (B.dualL hD a) = (pSymbol hD hB a)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((isPSolution_pSymbol hD hB).dual hD hB (pSymbol_ne_zero hD hB) a)

/-- **Pivotal structures and P-symbols.** If every object is a sum of the `X_a`, the pivotal
structures on `C` correspond bijectively to the solutions of the pivotal equations
[Ver24, Definition 2.2.1, Eq. (2.17)] with nonzero `p_a`, by taking P-symbols. -/
noncomputable def pivotalEquiv : PivotalCategory C ≃
    {r : ι → K // (∀ a, r a ≠ 0) ∧ ∀ a b c (α β : Fin (N a b c)),
      (if α = β then r c / (r a * r b) else 0) = B.Fsum hD a b c α β} where
  toFun P := ⟨fun a => letI := P; pSymbol hD hB a, fun a => (letI := P; pSymbol_ne_zero hD hB a),
    fun a b c α β => (letI := P; pSymbol_eq_vercleyen hD hB a b c α β)⟩
  invFun r := pivotalOfPSymbol hD hB hdec r.2.1 (isPSolution_of_vercleyen hD hB r.2.1 r.2.2)
  left_inv _ := (pivotalCategory_ext hD hB hdec _ _ fun a =>
    pSymbol_pivotalOfPSymbol hD hB hdec _ _ a)
  right_inv _ := Subtype.ext (funext fun a => pSymbol_pivotalOfPSymbol hD hB hdec _ _ a)

end Converse

/-! ### Sphericality -/

section Spherical

variable [RightRigidCategory C]

attribute [-instance] hasRightDualUnit

variable (hD : (B.data o).IsRigid) (hB : B.IsNormalized ε)

include hB in
/-- The only label `b` with `N_{ab}^1 ≠ 0` is the dual label `a'`. -/
theorem eq_dualL_of_N {a b : ι} (h : N a b o ≠ 0) : b = B.dualL hD a := by
  by_contra hb
  let := pairL hD hB a
  let μ : Fin (N a b o) := ⟨0, Nat.pos_of_ne_zero h⟩
  let e := tensorLeftHomEquiv (𝟙_ C) (X a) (X (B.dualL hD a)) (X b)
  have h0 : e.symm (B.cup ε a b μ) = 0 := by
    have h1 : e.symm (B.cup ε a b μ) = (ρ_ _).hom ≫ ((ρ_ _).inv ≫ e.symm (B.cup ε a b μ)) := by
      simp
    rw [h1, B.hom_eq_zero _ _ (Ne.symm hb) ((ρ_ _).inv ≫ _), Limits.comp_zero]
  have h1 := congrArg e h0
  rw [Equiv.apply_symm_apply] at h1
  have h2 : e 0 = 0 := by simp [e, tensorLeftHomEquiv]
  rw [h2, cup] at h1
  apply B.s_ne_zero a b o μ
  simpa using congrArg (ε.hom ≫ ·) h1

variable [PivotalCategory C]

omit [Fintype ι] [DecidableEq ι] in
theorem leftTrace_sum' {Y : C} {J : Type*} (t : Finset J) (f : J → (Y ⟶ Y)) :
    leftTrace (∑ j ∈ t, f j) = ∑ j ∈ t, leftTrace (f j) := by
  simp [leftTrace, qtrace, Preadditive.sum_comp, sum_whiskerRight, Preadditive.comp_sum]

omit [Fintype ι] [DecidableEq ι] in
theorem leftTrace_smul' {Y : C} (c : K) (f : Y ⟶ Y) : leftTrace (c • f) = c • leftTrace f := by
  simp [leftTrace, qtrace]

include hB in
/-- `X_a*` and `X_{a'}` have the same left dimension. -/
theorem leftDim_dual_eq (a : ι) : leftDim C (X a)ᘁ = leftDim C (X (B.dualL hD a)) :=
  leftDim_of_iso (rightDualIso (HasRightDual.exact (X := X a)) (pairL hD hB a))

variable (hdec : ∀ Y : C, ∃ (n : ℕ) (a : Fin n → ι) (p : ∀ m, Y ⟶ X (a m))
  (q : ∀ m, X (a m) ⟶ Y), ∑ m, p m ≫ q m = 𝟙 Y)

include hdec in
/-- **Sphericality.** If every object is a sum of the `X_a`, the pivotal structure is spherical
(`dim X = dim X*` for all `X` [EGNO, Definition 4.7.14]) if and only if `d_a = d_{a'}` for all
labels, where `d_a = p_a / [F^{aa'a}_a]_{11}` [Ver24, Definition 2.2.1]. -/
theorem isSpherical_iff :
    (∀ Y : C, leftDim C Y = leftDim C Yᘁ) ↔
      ∀ a, pSymbol hD hB a / B.phiL ε hD a =
        pSymbol hD hB (B.dualL hD a) / B.phiL ε hD (B.dualL hD a) := by
  constructor
  · intro h a
    refine eq_of_smul_id_unit B ε ?_
    rw [← leftDim_eq hD hB, ← leftDim_eq hD hB, ← leftDim_dual_eq hD hB]
    exact h _
  · intro h Y
    have hs : ∀ b, leftDim C (X b) = leftDim C (X b)ᘁ := fun b => by
      rw [leftDim_dual_eq hD hB, leftDim_eq hD hB, leftDim_eq hD hB, h b]
    obtain ⟨n, a, p, q, hpq⟩ := hdec Y
    have hl : leftDim C Y = ∑ m, B.scal (q m ≫ p m) • leftDim C (X (a m)) := by
      rw [leftDim, ← hpq, leftTrace_sum']
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [leftTrace_comp]
      conv_lhs => rw [← B.scal_smul_id (q m ≫ p m)]
      rw [leftTrace_smul', leftDim]
    have hr : leftDim C Yᘁ = ∑ m, B.scal (q m ≫ p m) • leftDim C (X (a m))ᘁ := by
      rw [leftDim, ← rightAdjointMate_id, ← hpq, rightAdjointMate_sum', leftTrace_sum']
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [comp_rightAdjointMate, leftTrace_comp, ← comp_rightAdjointMate]
      conv_lhs => rw [← B.scal_smul_id (q m ≫ p m)]
      rw [rightAdjointMate_smul', leftTrace_smul', rightAdjointMate_id, leftDim]
    rw [hl, hr]
    simp only [hs]

include hdec in
/-- Sphericality as an equation for the P-symbols:
`p_a² = [F^{aa'a}_a]_{11} / [F^{a'aa'}_{a'}]_{11}` for all labels. -/
theorem isSpherical_iff_sq :
    (∀ Y : C, leftDim C Y = leftDim C Yᘁ) ↔
      ∀ a, pSymbol hD hB a ^ 2 = B.phiL ε hD a / B.phiR ε hD a := by
  rw [isSpherical_iff hD hB hdec]
  refine forall_congr' fun a => ?_
  rw [pSymbol_dualL, phiL_dualL hD hB]
  have hp := pSymbol_ne_zero hD hB a
  have hL := B.phiL_ne_zero ε hD a
  have hR := B.phiR_ne_zero ε hD a
  rw [div_eq_div_iff hL hR, eq_div_iff hR, inv_mul_eq_div, eq_div_iff hp]
  constructor <;> intro h <;> linear_combination h

end Spherical

/-! ### Change of basis -/

section Gauge

variable [RightRigidCategory C] [PivotalCategory C]

attribute [-instance] hasRightDualUnit

variable (hD : (B.data o).IsRigid) (hB : B.IsNormalized ε)

/-- `p_a / [F^{aa'a}_a]_{11}` does not depend on the normalized basis: it is the left dimension of
`X_a`. -/
theorem pSymbol_div_phiL_eq {B' : FusionBasis K X N} {o' : ι} {ε' : X o' ≅ 𝟙_ C}
    (hD' : (B'.data o').IsRigid) (hB' : B'.IsNormalized ε') (a : ι) :
    pSymbol hD' hB' a / B'.phiL ε' hD' a = pSymbol hD hB a / B.phiL ε hD a :=
  eq_of_smul_id_unit B ε (by rw [← leftDim_eq hD hB, ← leftDim_eq hD' hB'])

include hB in
/-- How a change of basis acts on the entry `[F^{ada}_a]_{(1,α,β),(1,μ,ν)}` for `d = a'`. -/
theorem Fmat_rebase_vacuum (u : Gauge K N) {ε' : X o ≅ 𝟙_ C}
    (hB' : (B.rebase u).IsNormalized ε') {a d : ι} (h1 : N a d o = 1) (h2 : N d a o = 1)
    (α : Fin (N a d o)) (β : Fin (N o a a)) (μ : Fin (N d a o)) (ν : Fin (N a o a)) :
    (B.rebase u).Fmat a d a a ⟨o, α, β⟩ ⟨o, μ, ν⟩ * (u d a o : Matrix _ _ K) μ μ =
      (u a d o : Matrix _ _ K) α α * B.Fmat a d a a ⟨o, α, β⟩ ⟨o, μ, ν⟩ := by
  have : Subsingleton (Fin (N a d o)) := by rw [h1]; infer_instance
  have : Subsingleton (Fin (N d a o)) := by rw [h2]; infer_instance
  have : Subsingleton (Fin (N o a a)) := by
    rw [Fin.subsingleton_iff_le_one, B.N_left ε, ite_eq_left rfl]
  have : Subsingleton (Fin (N a o a)) := by
    rw [Fin.subsingleton_iff_le_one, B.N_right ε, ite_eq_left rfl]
  have hU : ((B.data o).gauge u).UnitNormalized := by
    rw [data_gauge]; exact hB'.data_unitNormalized
  let γ : Fin (N o o o) := ⟨0, by simp [B.N_left ε]⟩
  obtain ⟨hl, hr⟩ := SkeletalData.UnitNormalized.gauge_unit (B.data o) u
    (hB.data_unitNormalized) hU γ
  have hlβ := hl a β
  have hrν := hr a ν
  have i1 := u.inv_mul_apply a o a ν
  have i2 := u.inv_mul_apply d a o μ
  rw [rebase_Fmat]
  simp only [gaugeF, Fintype.sum_subsingleton _ ν, Fintype.sum_subsingleton _ μ,
    Fintype.sum_subsingleton _ α, Fintype.sum_subsingleton _ β]
  change _ = (u o o o : Matrix _ _ K) γ γ at hlβ hrν
  linear_combination (u a d o : Matrix _ _ K) α α * B.Fmat a d a a ⟨o, α, β⟩ ⟨o, μ, ν⟩ *
    ((((u a o a)⁻¹ : GL _ K) : Matrix _ _ K) ν ν * (u o a a : Matrix _ _ K) β β * i2 +
      (((u a o a)⁻¹ : GL _ K) : Matrix _ _ K) ν ν * (hlβ - hrν) + i1)

include hB in
/-- A change of basis `u` multiplies `[F^{aa'a}_a]_{11}` by `u^{aa'}_1 / u^{a'a}_1`. -/
theorem phiL_rebase (u : Gauge K N) {ε' : X o ≅ 𝟙_ C} (hD' : ((B.rebase u).data o).IsRigid)
    (hB' : (B.rebase u).IsNormalized ε') (a : ι) :
    (B.rebase u).phiL ε' hD' a *
        (u (B.dualL hD a) a o : Matrix _ _ K) (B.iR hD a) (B.iR hD a) =
      (u a (B.dualL hD a) o : Matrix _ _ K) (B.iL hD a) (B.iL hD a) * B.phiL ε hD a := by
  have hd : (B.rebase u).dualL hD' a = B.dualL hD a :=
    eq_dualL_of_N hD hB (by rw [(B.rebase u).N_dualL hD' a]; exact one_ne_zero)
  have key : ∀ d, d = B.dualL hD a → ∀ (α : Fin (N a d o)) (β : Fin (N o a a))
      (μ : Fin (N d a o)) (ν : Fin (N a o a)),
      (B.rebase u).Fmat a d a a ⟨o, α, β⟩ ⟨o, μ, ν⟩ *
          (u (B.dualL hD a) a o : Matrix _ _ K) (B.iR hD a) (B.iR hD a) =
        (u a (B.dualL hD a) o : Matrix _ _ K) (B.iL hD a) (B.iL hD a) * B.phiL ε hD a := by
    intro d hd α β μ ν
    subst hd
    rw [fin_eq_of_card_one (B.N_dualL hD a) α (B.iL hD a),
      fin_eq_of_card_one (by simp [B.N_left ε]) β (B.uL ε a),
      fin_eq_of_card_one (B.N_dualL' hD a) μ (B.iR hD a),
      fin_eq_of_card_one (by simp [B.N_right ε]) ν (B.uR ε a)]
    exact Fmat_rebase_vacuum hB u hB' (B.N_dualL hD a) (B.N_dualL' hD a) _ _ _ _
  exact key _ hd _ _ _ _

include hB in
/-- **P-symbols and change of basis [Ver24, Eq. (2.19)].** A change of basis `u` between normalized
bases multiplies `p_a` by `u^{aa'}_1 / u^{a'a}_1`. -/
theorem pSymbol_rebase (u : Gauge K N) {ε' : X o ≅ 𝟙_ C} (hD' : ((B.rebase u).data o).IsRigid)
    (hB' : (B.rebase u).IsNormalized ε') (a : ι) :
    pSymbol hD' hB' a =
      (u a (B.dualL hD a) o : Matrix _ _ K) (B.iL hD a) (B.iL hD a) /
        (u (B.dualL hD a) a o : Matrix _ _ K) (B.iR hD a) (B.iR hD a) * pSymbol hD hB a := by
  have h := pSymbol_div_phiL_eq hD hB hD' hB' a
  have hφ := phiL_rebase hD hB u hD' hB' a
  have : Subsingleton (Fin (N (B.dualL hD a) a o)) := by rw [B.N_dualL' hD a]; infer_instance
  have hu := u.apply_ne_zero (B.dualL hD a) a o (B.iR hD a)
  have hL := B.phiL_ne_zero ε hD a
  have hL' := (B.rebase u).phiL_ne_zero ε' hD' a
  rw [div_eq_div_iff hL' hL] at h
  rw [div_mul_eq_mul_div, eq_div_iff hu]
  refine mul_left_cancel₀ hL ?_
  linear_combination (u (B.dualL hD a) a o : Matrix _ _ K) (B.iR hD a) (B.iR hD a) * h +
    pSymbol hD hB a * hφ

end Gauge

end FusionBasis

/-! ### Pivotal structures on the category of skeletal data -/

namespace SkeletalData.Cat

universe u w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type w} [Field K] {D : SkeletalData K ι}
  [D.IsMonoidal]

/-- Every object of the category of skeletal data is a sum of the simple objects `δ_c`. -/
theorem exists_decomp (W : D.Cat) : ∃ (n : ℕ) (a : Fin n → ι) (p : ∀ m, W ⟶ simple D (a m))
    (q : ∀ m, simple D (a m) ⟶ W), ∑ m, p m ≫ q m = 𝟙 W := by
  let e := Fintype.equivFin (Σ c, W.V c)
  refine ⟨Fintype.card (Σ c, W.V c), fun m => (e.symm m).1, fun m => unpick W _ (e.symm m).2,
    fun m => pick W _ (e.symm m).2, ?_⟩
  rw [Equiv.sum_comp e.symm (fun x => unpick W x.1 x.2 ≫ pick W x.1 x.2), Fintype.sum_sigma]
  exact sum_unpick_pick W

theorem catBasis_isRigid (hD : D.IsRigid) : ((catBasis D).data D.unit).IsRigid :=
  by rw [catBasis_data]; exact hD

/-- **Pivotal structures on the category of skeletal data.** For rigid skeletal data `D`, the
pivotal structures on `Cat(D)` correspond bijectively to the solutions of the pivotal equations
[Ver24, Definition 2.2.1] with nonzero `p_a`. The F-matrices of the basis are those of `D`
(`catBasis_Fmat`). -/
noncomputable def pivotalEquiv (hD : D.IsRigid) :
    letI := rigidCategory hD
    PivotalCategory D.Cat ≃
      {r : ι → K // (∀ a, r a ≠ 0) ∧ ∀ a b c (α β : Fin (D.N a b c)),
        (if α = β then r c / (r a * r b) else 0) =
          (catBasis D).Fsum (catBasis_isRigid hD) a b c α β} :=
  letI := rigidCategory hD
  FusionBasis.pivotalEquiv (catBasis_isRigid hD) catBasis_isNormalized exists_decomp

/-- **Spherical structures on the category of skeletal data.** A pivotal structure on `Cat(D)` is
spherical if and only if its P-symbols satisfy `p_a² = [F^{aa'a}_a]_{11} / [F^{a'aa'}_{a'}]_{11}`
for all labels. -/
theorem isSpherical_iff (hD : D.IsRigid) :
    letI := rigidCategory hD
    ∀ [PivotalCategory D.Cat], (∀ Y : D.Cat, leftDim D.Cat Y = leftDim D.Cat Yᘁ) ↔
      ∀ a, FusionBasis.pSymbol (catBasis_isRigid hD) catBasis_isNormalized a ^ 2 =
        (catBasis D).phiL (unitIso D) (catBasis_isRigid hD) a /
          (catBasis D).phiR (unitIso D) (catBasis_isRigid hD) a :=
  letI := rigidCategory hD
  FusionBasis.isSpherical_iff_sq (catBasis_isRigid hD) catBasis_isNormalized
    exists_decomp

end SkeletalData.Cat

/-! ### The equivalence preserves traces -/

namespace FusionBasis

open SkeletalData.Cat

section Traces

universe uC vC

variable {K : Type w} [Field K] {C : Type uC} [Category.{vC} C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] [RightRigidCategory C]
  [PivotalCategory C]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {X : ι → C} {N : ι → ι → ι → ℕ}
  (B : FusionBasis K X N)

/-- The left trace of an endomorphism of an object decomposed into the `X_c`. -/
theorem leftTrace_eq_sum {Y : C} {T : ι → Type*} [∀ c, Fintype (T c)]
    (i : ∀ c, T c → (X c ⟶ Y)) (q : ∀ c, T c → (Y ⟶ X c))
    (hsum : ∑ c, ∑ t, q c t ≫ i c t = 𝟙 Y) (g : Y ⟶ Y) :
    leftTrace g = ∑ c, ∑ t, B.scal (i c t ≫ g ≫ q c t) • leftDim C (X c) := by
  conv_lhs => rw [← Category.id_comp g, ← hsum]
  rw [Preadditive.sum_comp, leftTrace_sum']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Preadditive.sum_comp, leftTrace_sum']
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Category.assoc, leftTrace_comp, Category.assoc]
  conv_lhs => rw [← B.scal_smul_id (i c t ≫ g ≫ q c t)]
  rw [leftTrace_smul', leftDim]

variable [HasFiniteBiproducts C] {o : ι} {ε : X o ≅ 𝟙_ C} (hD : (B.data o).IsRigid)
  (hB : B.IsNormalized ε) [(B.data o).IsMonoidal]

include hB in
/-- The basis of the category of skeletal data of `B` has the same entry `[F^{aa'a}_a]_{11}`. -/
theorem phiL_catBasis (a : ι) :
    letI := rigidCategory hD
    (catBasis (B.data o)).phiL (unitIso _) (catBasis_isRigid hD) a = B.phiL ε hD a := by
  let := rigidCategory hD
  have hd : B.dualL hD a = (catBasis (B.data o)).dualL (catBasis_isRigid hD) a :=
    eq_dualL_of_N (catBasis_isRigid hD) catBasis_isNormalized
      (by change N a _ o ≠ 0; rw [B.N_dualL hD a]; exact one_ne_zero)
  have key : ∀ d, d = B.dualL hD a → ∀ (α : Fin (N a d o)) (β : Fin (N o a a))
      (μ : Fin (N d a o)) (ν : Fin (N a o a)),
      (catBasis (B.data o)).Fmat a d a a ⟨o, α, β⟩ ⟨o, μ, ν⟩ = B.phiL ε hD a := by
    intro d hd α β μ ν
    subst hd
    rw [catBasis_Fmat]
    change B.Fmat _ _ _ _ _ _ = _
    rw [fin_eq_of_card_one (B.N_dualL hD a) α (B.iL hD a),
      fin_eq_of_card_one (by simp [B.N_left ε]) β (B.uL ε a),
      fin_eq_of_card_one (B.N_dualL' hD a) μ (B.iR hD a),
      fin_eq_of_card_one (by simp [B.N_right ε]) ν (B.uR ε a)]
    rfl
  exact key _ hd.symm _ _ _ _

include hB in
/-- **The equivalence preserves traces.** Give the category of skeletal data of a normalized basis
`B` a pivotal structure whose P-symbols are those of the pivotal structure of `C` in `B`. Then the
functor to `C` preserves left traces: if `tr(f) = r` then `tr(Φ(f)) = r`. -/
theorem leftTrace_functor_map :
    letI := rigidCategory hD
    ∀ [PivotalCategory (B.data o).Cat],
      (∀ a, pSymbol (catBasis_isRigid hD) catBasis_isNormalized a = pSymbol hD hB a) →
      ∀ {V : (B.data o).Cat} (f : V ⟶ V) (r : K), leftTrace f = r • 𝟙 (𝟙_ _) →
        leftTrace ((B.functor o).map f) = r • 𝟙 (𝟙_ C) := by
  let := rigidCategory hD
  intro _ hp V f r hr
  set s : ι → K := fun c => pSymbol hD hB c / B.phiL ε hD c
  have hcat := (catBasis (B.data o)).leftTrace_eq_sum (Y := V) (T := V.V) (fun c v => pick V c v)
    (fun c v => unpick V c v) (sum_unpick_pick V) f
  have hC := B.leftTrace_eq_sum (Y := B.obj V) (T := V.V) (B.incl V) (B.proj V)
    (B.sum_proj_incl V) (B.map f)
  have hs1 : ∀ c (v : V.V c), (catBasis (B.data o)).scal (pick V c v ≫ f ≫ unpick V c v) =
      f.mat c v v := by
    intro c v
    rw [← Category.assoc, pick_comp, Preadditive.sum_comp]
    simp [pick_unpick]
  have hs2 : ∀ c (v : V.V c), B.scal (B.incl V c v ≫ B.map f ≫ B.proj V c v) = f.mat c v v := by
    intro c v
    rw [incl_map_proj, scal_smul_one]
  have hd1 : ∀ c, leftDim (B.data o).Cat (simple (B.data o) c) = s c • 𝟙 (𝟙_ _) := by
    intro c
    rw [leftDim_eq (catBasis_isRigid hD) catBasis_isNormalized c, hp c, phiL_catBasis B hD hB c]
  have hd2 : ∀ c, leftDim C (X c) = s c • 𝟙 (𝟙_ C) := fun c => leftDim_eq hD hB c
  simp only [hs1, hd1, smul_smul, ← Finset.sum_smul] at hcat
  simp only [hs2, hd2, smul_smul, ← Finset.sum_smul] at hC
  have hr' := eq_of_smul_id_unit (catBasis (B.data o)) (unitIso _) (hr.symm.trans hcat)
  change leftTrace (B.map f) = _
  rw [hC, hr']

include hB in
/-- **The equivalence is pivotal.** Give the category of skeletal data of a normalized basis `B` a
pivotal structure whose P-symbols are those of the pivotal structure of `C` in `B`. Then the
functor to `C` is a pivotal functor. -/
theorem functor_isPivotalFunctor :
    letI := rigidCategory hD
    ∀ [PivotalCategory (B.data o).Cat],
      (∀ a, pSymbol (catBasis_isRigid hD) catBasis_isNormalized a = pSymbol hD hB a) →
      letI := B.monoidal o ε hB
      IsPivotalFunctor (B.functor o) := by
  let := rigidCategory hD
  intro _ hp
  let := B.monoidal o ε hB
  intro V
  refine isPivotalFunctorAt_of_decomp _ (fun c v => pick V c v) (fun c v => unpick V c v)
    (sum_unpick_pick V) fun c => ?_
  set s : K := pSymbol hD hB c / B.phiL ε hD c
  have hd1 : leftDim (B.data o).Cat (simple (B.data o) c) = s • 𝟙 (𝟙_ _) := by
    rw [leftDim_eq (catBasis_isRigid hD) catBasis_isNormalized c, hp c, phiL_catBasis B hD hB c]
  have hd2 : leftDim C ((B.functor o).obj (simple (B.data o) c)) = s • 𝟙 (𝟙_ C) := by
    have := leftTrace_functor_map B hD hB hp (𝟙 (simple (B.data o) c)) s hd1
    rwa [CategoryTheory.Functor.map_id] at this
  refine isPivotalFunctorAt_of_leftDim (K := K) _ (fun g => ?_) ?_ ?_
  · obtain ⟨h, rfl⟩ := (B.fullyFaithful o).map_surjective g
    refine ⟨(catBasis (B.data o)).scal h, ?_⟩
    conv_lhs => rw [← (catBasis (B.data o)).scal_smul_id h]
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  · rw [hd2]
    intro h0
    have hs : s ≠ 0 := div_ne_zero (pSymbol_ne_zero hD hB c) (B.phiL_ne_zero ε hD c)
    exact hs (eq_of_smul_id_unit B ε (h0.trans (zero_smul K _).symm))
  · rw [hd1, hd2, Functor.Linear.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Functor.Monoidal.ε_η]

end Traces

end FusionBasis

/-! ### Rigidity of the data of a given basis -/

section GivenBasisRigid

open SimpleClass

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type w} [Field K] {C : Type uC} [Category.{v} C] [Abelian C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [IsSemisimple C] [HasFinitelyManySimples C] [RigidCategory C]
  {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → C} {N : ι → ι → ι → ℕ} (B : FusionBasis K X N) (o : ι)

/-- Let `C` be rigid and semisimple with finitely many simple objects, and let every simple object
be isomorphic to some `X_i`. Then the skeletal data of a fusion basis normalized at the unit are
rigid: the monoidal equivalence to `C` pulls back the duals of `C`. -/
theorem FusionBasis.isRigid_of_isNormalized [(B.data o).IsMonoidal] {ε : X o ≅ 𝟙_ C}
    (hB : B.IsNormalized ε) (hX : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) :
    (B.data o).IsRigid := by
  let := B.monoidal o ε hB
  have := B.functor_isEquivalence o hX
  let := rigidCategoryOfEquivalence (B.functor o).adjunction
  exact SkeletalData.Cat.isRigid_of_rigidCategory

end GivenBasisRigid

end TensorCategory
