module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Order.SupIndep

/-!
# Primitive sets of linear maps

A set of linear maps of a vector space `V` acts *imprimitively* if `V` is the direct sum of at
least two nonzero subspaces which the maps permute, and *primitively* otherwise
[LT, Definition 2.1].

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A set `S` of linear maps acts *imprimitively* on `V` if `V` is the direct sum of at least two
nonzero subspaces which every element of `S` permutes [LT, Definition 2.1]. Such a set of
subspaces is a *system of imprimitivity*. -/
def IsImprimitive (S : Set (End K V)) : Prop :=
  ∃ 𝒲 : Set (Submodule K V), 𝒲.Nontrivial ∧ ⊥ ∉ 𝒲 ∧ sSupIndep 𝒲 ∧ sSup 𝒲 = ⊤ ∧
    ∀ g ∈ S, ∀ W ∈ 𝒲, W.map g ∈ 𝒲

/-- A set of linear maps acts *primitively* if it does not act imprimitively [LT, Definition 2.1].
If `S` is a group acting primitively on `V`, then `V` is irreducible (see
`UnitaryGroup.isImprimitive_of_map_eq` for unitary groups). -/
def IsPrimitive (S : Set (End K V)) : Prop := ¬ IsImprimitive S

end Module.End
