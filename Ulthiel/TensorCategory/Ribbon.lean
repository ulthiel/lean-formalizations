/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Twists and ribbon structures

We follow [EGNO, Definition 8.10.1]: a twist on a braided monoidal category is an automorphism `θ` of the
identity functor such that `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. If the category is rigid, a twist is a
ribbon structure if `(θ_X)* = θ_{X*}`.

In EGNO a pre-modular category is a ribbon fusion category [EGNO, Definition 8.13.1]. In Lean, these are the two
assumptions `IsFusion k C` and `RibbonStructure C`. Twists are needed for Vafa's theorem (`Ulthiel.TensorCategory.Vafa`)
and for the ribbon structure of a unitary braided fusion category (`Ulthiel.TensorCategory.UnitaryRibbon`).

The left dual `X*` in EGNO is Mathlib's right dual, see `Ulthiel.TensorCategory.Duals`.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory

/-- A twist on a braided monoidal category [EGNO, Definition 8.10.1]. -/
class TwistStructure (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The twist of an object. -/
  twist (X : C) : X ≅ X
  twist_naturality {X Y : C} (f : X ⟶ Y) : f ≫ (twist Y).hom = (twist X).hom ≫ f
  twist_tensor (X Y : C) : (twist (X ⊗ Y)).hom =
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((twist X).hom ⊗ₘ (twist Y).hom)

export TwistStructure (twist twist_naturality twist_tensor)

/-- A ribbon structure on a rigid braided monoidal category [EGNO, Definition 8.10.1]. -/
class RibbonStructure (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] extends TwistStructure C where
  twist_dual (X : C) : (twist X).homᘁ = (twist Xᘁ).hom

export RibbonStructure (twist_dual)

end TensorCategory
