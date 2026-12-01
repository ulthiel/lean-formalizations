module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Left duals

We follow [EGNO, Definition 2.10.1]: a left dual of `X` is an object `X*` with morphisms
`ev : X* ⊗ X ⟶ 𝟙` and `coev : 𝟙 ⟶ X ⊗ X*` satisfying the two triangle identities.

**Difference to Mathlib.** Mathlib calls the same object the *right* dual of `X` and writes `Xᘁ`.
Here we only introduce names; `leftDual X` is by definition Mathlib's `Xᘁ`. Conversely,
`rightDual X` is Mathlib's left dual `ᘁX`, with `rightEv : X ⊗ *X ⟶ 𝟙` and
`rightCoev : 𝟙 ⟶ *X ⊗ X` as in [EGNO, Definition 2.10.2].

Compositions in diagrammatic order `f ≫ g` are written `g ∘ f` in EGNO.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Left

variable (X : C) [HasRightDual X]

/-- The chosen left dual `X*` in the sense of EGNO. Mathlib calls it the right dual. -/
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

/-- The chosen right dual `*X` in the sense of EGNO. Mathlib calls it the left dual. -/
abbrev rightDual : C := HasLeftDual.leftDual X

/-- The evaluation `X ⊗ *X ⟶ 𝟙`. -/
abbrev rightEv : X ⊗ rightDual X ⟶ 𝟙_ C := ExactPairing.evaluation (rightDual X) X

/-- The coevaluation `𝟙 ⟶ *X ⊗ X`. -/
abbrev rightCoev : 𝟙_ C ⟶ rightDual X ⊗ X := ExactPairing.coevaluation (rightDual X) X

end Right

end TensorCategory
