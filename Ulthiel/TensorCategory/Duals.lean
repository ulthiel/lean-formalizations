/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Simple

/-!
# Left duals

We follow [EGNO, Definition 2.10.1]: a left dual of `X` is an object `X*` with morphisms
`ev : X* ⊗ X ⟶ 𝟙` and `coev : 𝟙 ⟶ X ⊗ X*` satisfying the two triangle identities.

**Difference to Mathlib.** Mathlib calls the same object the *right* dual of `X` and writes `Xᘁ`.
Here we only introduce names; `leftDual X` is by definition Mathlib's `Xᘁ`. Conversely,
`rightDual X` is Mathlib's left dual `ᘁX`, with `rightEv : X ⊗ *X ⟶ 𝟙` and
`rightCoev : 𝟙 ⟶ *X ⊗ X` as in [EGNO, Definition 2.10.2]. Mathlib's `RigidCategory` is a rigid
monoidal category in the sense of [EGNO, Definition 2.10.11], with chosen duals. These names let
the other files on tensor categories follow the conventions of EGNO.

Compositions in diagrammatic order `f ≫ g` are written `g ∘ f` in EGNO.

In a rigid abelian monoidal category the duals of a simple object are simple, see
`simple_leftDual` and `simple_rightDual`. More generally, if `Y` is a left dual of `X`, then `X` is
simple if and only if `Y` is simple, see `simple_iff_of_exactPairing`. The reason is that taking
mates is a bijection `Hom(A, B) → Hom(B*, A*)` which reverses composition, see `pairingMate`.
This argument is our own.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Left

variable (X : C) [HasRightDual X]

/-- The chosen left dual `X*` [EGNO, Definition 2.10.1]. Mathlib calls it the right dual. -/
abbrev leftDual : C := HasRightDual.rightDual X

/-- The evaluation `X* ⊗ X ⟶ 𝟙`. -/
abbrev ev : leftDual X ⊗ X ⟶ 𝟙_ C := ExactPairing.evaluation X (leftDual X)

/-- The coevaluation `𝟙 ⟶ X ⊗ X*`. -/
abbrev coev : 𝟙_ C ⟶ X ⊗ leftDual X := ExactPairing.coevaluation X (leftDual X)

/-- The first triangle identity: the composition
`𝟙 ⊗ X ⟶ (X ⊗ X*) ⊗ X ⟶ X ⊗ (X* ⊗ X) ⟶ X ⊗ 𝟙` is the identity of `X`. -/
theorem coev_ev :
    coev X ▷ X ≫ (α_ X (leftDual X) X).hom ≫ X ◁ ev X = (λ_ X).hom ≫ (ρ_ X).inv :=
  ExactPairing.evaluation_coevaluation X (leftDual X)

/-- The second triangle identity: the composition
`X* ⊗ 𝟙 ⟶ X* ⊗ (X ⊗ X*) ⟶ (X* ⊗ X) ⊗ X* ⟶ 𝟙 ⊗ X*` is the identity of `X*`. -/
theorem ev_coev :
    leftDual X ◁ coev X ≫ (α_ (leftDual X) X (leftDual X)).inv ≫ ev X ▷ leftDual X =
      (ρ_ (leftDual X)).hom ≫ (λ_ (leftDual X)).inv :=
  ExactPairing.coevaluation_evaluation X (leftDual X)

end Left

section Right

variable (X : C) [HasLeftDual X]

/-- The chosen right dual `*X` [EGNO, Definition 2.10.2]. Mathlib calls it the left dual. -/
abbrev rightDual : C := HasLeftDual.leftDual X

/-- The evaluation `X ⊗ *X ⟶ 𝟙`. -/
abbrev rightEv : X ⊗ rightDual X ⟶ 𝟙_ C := ExactPairing.evaluation (rightDual X) X

/-- The coevaluation `𝟙 ⟶ *X ⊗ X`. -/
abbrev rightCoev : 𝟙_ C ⟶ rightDual X ⊗ X := ExactPairing.coevaluation (rightDual X) X

end Right

section Mate

/-! ### Mates with respect to exact pairings

An exact pairing `(A, A')` means that `A'` is a left dual of `A` in the sense of EGNO. For pairings
`(A, A')` and `(B, B')`, a morphism `f : A ⟶ B` has a mate `B' ⟶ A'`. This is Mathlib's
`rightAdjointMate`, with the duals given by the pairings instead of chosen duals. -/

/-- The mate `B' ⟶ A'` of a morphism `f : A ⟶ B`, for exact pairings `(A, A')` and `(B, B')`. -/
def pairingMate {A B : C} (A' B' : C) [ExactPairing A A'] [ExactPairing B B'] (f : A ⟶ B) : B' ⟶ A' :=
  @rightAdjointMate C _ _ A B { rightDual := A' } { rightDual := B' } f

/-- The inverse of `pairingMate`. This is Mathlib's `leftAdjointMate`. -/
def pairingComate (A B : C) {A' B' : C} [ExactPairing A A'] [ExactPairing B B'] (g : B' ⟶ A') : A ⟶ B :=
  @leftAdjointMate C _ _ B' A' { leftDual := B } { leftDual := A } g

variable {A A' B B' E E' : C} [ExactPairing A A'] [ExactPairing B B'] [ExactPairing E E']

@[simp]
theorem pairingMate_id : pairingMate A' A' (𝟙 A) = 𝟙 A' :=
  @rightAdjointMate_id C _ _ A { rightDual := A' }

theorem pairingMate_comp (f : A ⟶ B) (g : B ⟶ E) :
    pairingMate A' E' (f ≫ g) = pairingMate B' E' g ≫ pairingMate A' B' f :=
  @comp_rightAdjointMate C _ _ A B E { rightDual := A' } { rightDual := B' } { rightDual := E' } f g

theorem pairingMate_comp_evaluation (f : A ⟶ B) :
    pairingMate A' B' f ▷ A ≫ ε_ A A' = B' ◁ f ≫ ε_ B B' :=
  @rightAdjointMate_comp_evaluation C _ _ A B { rightDual := A' } { rightDual := B' } f

theorem pairingComate_comp_evaluation (g : B' ⟶ A') :
    B' ◁ pairingComate A B g ≫ ε_ B B' = g ▷ A ≫ ε_ A A' :=
  @leftAdjointMate_comp_evaluation C _ _ B' A' { leftDual := B } { leftDual := A } g

theorem tensorLeftHomEquiv_pairing (f : A ⟶ B) :
    tensorLeftHomEquiv A B B' (𝟙_ C) (B' ◁ f ≫ ε_ B B') = f ≫ (ρ_ B).inv :=
  @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ A B' { leftDual := B } f

theorem tensorRightHomEquiv_pairing (g : B' ⟶ A') :
    tensorRightHomEquiv B' A A' (𝟙_ C) (g ▷ A ≫ ε_ A A') = g ≫ (λ_ A').inv :=
  @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ A B' { rightDual := A' } g

theorem pairingMate_injective : Function.Injective (pairingMate A' B' : (A ⟶ B) → (B' ⟶ A')) := by
  intro f g h
  have h1 : B' ◁ f ≫ ε_ B B' = B' ◁ g ≫ ε_ B B' := by
    rw [← pairingMate_comp_evaluation (A' := A'), ← pairingMate_comp_evaluation (A' := A'), h]
  have h2 := congrArg (tensorLeftHomEquiv A B B' (𝟙_ C)) h1
  rw [tensorLeftHomEquiv_pairing, tensorLeftHomEquiv_pairing] at h2
  exact (cancel_mono _).mp h2

theorem pairingMate_surjective : Function.Surjective (pairingMate A' B' : (A ⟶ B) → (B' ⟶ A')) := by
  intro g
  refine ⟨pairingComate A B g, ?_⟩
  have h := congrArg (tensorRightHomEquiv B' A A' (𝟙_ C))
    ((pairingMate_comp_evaluation (A' := A') (B' := B') (pairingComate A B g)).trans (pairingComate_comp_evaluation g))
  rw [tensorRightHomEquiv_pairing, tensorRightHomEquiv_pairing] at h
  exact (cancel_mono _).mp h

theorem isIso_pairingMate (f : A ⟶ B) [IsIso f] : IsIso (pairingMate A' B' f) :=
  ⟨pairingMate B' A' (inv f), by rw [← pairingMate_comp (A' := B') (B' := A') (E' := B')]; simp,
    by rw [← pairingMate_comp (A' := A') (B' := B') (E' := A')]; simp⟩

theorem isIso_of_isIso_pairingMate (f : A ⟶ B) [IsIso (pairingMate A' B' f)] : IsIso f := by
  obtain ⟨g, hg⟩ := pairingMate_surjective (A := B) (B := A) (A' := B') (B' := A')
    (inv (pairingMate A' B' f))
  refine ⟨g, pairingMate_injective (A' := A') (B' := A') ?_,
    pairingMate_injective (A' := B') (B' := B') ?_⟩
  · rw [pairingMate_comp (B' := B'), hg, pairingMate_id, IsIso.inv_hom_id]
  · rw [pairingMate_comp (B' := A'), hg, pairingMate_id, IsIso.hom_inv_id]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

@[simp]
theorem pairingMate_zero : pairingMate A' B' (0 : A ⟶ B) = 0 := by
  simp [pairingMate, rightAdjointMate]

theorem pairingMate_eq_zero_iff (f : A ⟶ B) : pairingMate A' B' f = 0 ↔ f = 0 :=
  ⟨fun h => pairingMate_injective (by rw [h, pairingMate_zero]), fun h => by rw [h, pairingMate_zero]⟩

end Preadditive

section Rigid

variable [RigidCategory C]

/-- If the mate of `f` is a monomorphism, then `f` is an epimorphism. -/
theorem epi_of_mono_pairingMate (f : A ⟶ B) [Mono (pairingMate A' B' f)] : Epi f where
  left_cancellation {T} a b h := by
    apply pairingMate_injective (A' := B') (B' := Tᘁ)
    rw [← cancel_mono (pairingMate A' B' f), ← pairingMate_comp, ← pairingMate_comp, h]

/-- The mate of a monomorphism is an epimorphism. -/
theorem epi_pairingMate (f : A ⟶ B) [Mono f] : Epi (pairingMate A' B' f) where
  left_cancellation {T} a b h := by
    obtain ⟨a, rfl⟩ := pairingMate_surjective (A := (ᘁT : C)) (B := A) (A' := T) (B' := A') a
    obtain ⟨b, rfl⟩ := pairingMate_surjective (A := (ᘁT : C)) (B := A) (A' := T) (B' := A') b
    rw [← pairingMate_comp, ← pairingMate_comp] at h
    rw [(cancel_mono f).mp (pairingMate_injective h)]

variable [Abelian C] [MonoidalPreadditive C]

/-- Let `Y` be a left dual of `X`. If `X` is simple, then so is `Y`. -/
theorem simple_of_exactPairing_left (X Y : C) [ExactPairing X Y] [Simple X] : Simple Y where
  mono_isIso_iff_nonzero {Z} f _ := by
    obtain ⟨g, rfl⟩ := pairingMate_surjective (A := X) (B := (ᘁZ : C)) (A' := Y) (B' := Z) f
    have : Epi g := epi_of_mono_pairingMate (A' := Y) (B' := Z) g
    constructor
    · intro hi h0
      apply id_ne_zero X
      obtain ⟨u, -, hu⟩ := hi.out
      have hY : 𝟙 Y = 0 := by rw [← hu, h0, comp_zero]
      apply pairingMate_injective (A' := Y) (B' := Y)
      rw [pairingMate_id, pairingMate_zero, hY]
    · intro h
      have : IsIso g := isIso_of_epi_of_ne_zero fun h0 => h ((pairingMate_eq_zero_iff g).mpr h0)
      exact isIso_pairingMate g

/-- Let `Y` be a left dual of `X`. If `Y` is simple, then so is `X`. -/
theorem simple_of_exactPairing_right (X Y : C) [ExactPairing X Y] [Simple Y] : Simple X where
  mono_isIso_iff_nonzero {Z} f _ := by
    have : Epi (pairingMate Zᘁ Y f) := epi_pairingMate f
    constructor
    · intro hi h0
      apply id_ne_zero Y
      obtain ⟨u, -, hu⟩ := hi.out
      have hX : 𝟙 X = 0 := by rw [← hu, h0, comp_zero]
      rw [← pairingMate_id (A := X), hX, pairingMate_zero]
    · intro h
      have : IsIso (pairingMate Zᘁ Y f) :=
        isIso_of_epi_of_ne_zero fun h0 => h ((pairingMate_eq_zero_iff f).mp h0)
      exact isIso_of_isIso_pairingMate (A' := Zᘁ) (B' := Y) f

/-- If `Y` is a left dual of `X`, then `X` is simple if and only if `Y` is simple. -/
theorem simple_iff_of_exactPairing (X Y : C) [ExactPairing X Y] : Simple X ↔ Simple Y :=
  ⟨fun _ => simple_of_exactPairing_left X Y, fun _ => simple_of_exactPairing_right X Y⟩

/-- The left dual `X*` of a simple object is simple. -/
instance simple_leftDual (X : C) [Simple X] : Simple (leftDual X) :=
  simple_of_exactPairing_left X _

/-- The right dual `*X` of a simple object is simple. -/
instance simple_rightDual (X : C) [Simple X] : Simple (rightDual X) :=
  simple_of_exactPairing_right _ X

end Rigid

end Mate

end TensorCategory
