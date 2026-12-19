/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Reflections

A *reflection* of a vector space `V` over a field `K` is a linear map of finite order which fixes
a hyperplane pointwise [LT, Definition 1.7]. Reflections generate the groups of the Shephard–Todd
classification (`ComplexReflectionGroup.shephardTodd_classification`).

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear map `g` is a *reflection* if it has finite order and `1 - g` has rank `1`, that is,
`g` fixes a hyperplane pointwise [LT, Definition 1.7]. Some authors call this a
pseudo-reflection. -/
def IsReflection (g : End K V) : Prop :=
  IsOfFinOrder g ∧ finrank K (LinearMap.range (1 - g)) = 1

end Module.End
