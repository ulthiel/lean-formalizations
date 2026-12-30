/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Conventions for the center

Mathlib's Drinfeld center `Center C` has the conventions of [MT, Equations (1.2)--(1.4)] and of
TensorCategories.jl: a half-braiding of `X` is a family of isomorphisms
`γ U : X ⊗ U ⟶ U ⊗ X`, and the braiding of `(X, γ)` and `(Y, δ)` is `γ Y`.

**Difference to EGNO.** In [EGNO, Definition 7.13.1] the half-braiding is of the form
`U ⊗ X ⟶ X ⊗ U`. The two conventions are related by taking inverses, and under this identification
one obtains the reverse braiding. This identification is not yet proved in Lean.

This file only records Mathlib's conventions as theorems.

## References

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The hexagon [MT, Equation (1.3)] for a half-braiding. Half-braidings are the inverses of those
of [EGNO, Definition 7.13.1]. -/
theorem halfBraiding_hexagon {X : C} (γ : HalfBraiding X) (Y Z : C) :
    (α_ X Y Z).hom ≫ (γ.β (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (γ.β Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (γ.β Z).hom := by
  simp

/-- The braiding of the center is given by the half-braiding of the first object [MT, Section 1].
Under the identification of the half-braidings it is the reverse of the braiding of
[EGNO, Proposition 8.5.1]. -/
theorem braiding_hom_f (X Y : CategoryTheory.Center C) : (β_ X Y).hom.f = (X.2.β Y.1).hom := rfl

end TensorCategory.Center
