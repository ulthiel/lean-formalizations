/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Order.SupIndep

/-!
# Primitive sets of linear maps

A set of linear maps of a vector space `V` acts *imprimitively* if `V` is the direct sum of at
least two nonzero subspaces which the maps permute, and *primitively* otherwise
[LT, Definition 2.1]. These notions are used throughout the Shephard–Todd classification
(`ComplexReflectionGroup.shephardTodd_classification`) and the Cohen classification
(`SymplecticReflectionGroup.cohen_compact`).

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

/-- A *system of imprimitivity* for a set `S` of linear maps: a set of at least two nonzero
subspaces of `V` whose direct sum is `V` and which every element of `S` permutes
[LT, Definition 2.1]. -/
structure IsSystemOfImprimitivity (S : Set (End K V)) (𝒲 : Set (Submodule K V)) : Prop where
  nontrivial : 𝒲.Nontrivial
  bot_notMem : ⊥ ∉ 𝒲
  sSupIndep : sSupIndep 𝒲
  sSup_eq_top : sSup 𝒲 = ⊤
  map_mem : ∀ g ∈ S, ∀ W ∈ 𝒲, W.map g ∈ 𝒲

theorem isImprimitive_iff {S : Set (End K V)} :
    IsImprimitive S ↔ ∃ 𝒲, IsSystemOfImprimitivity S 𝒲 :=
  ⟨fun ⟨𝒲, h₁, h₂, h₃, h₄, h₅⟩ => ⟨𝒲, h₁, h₂, h₃, h₄, h₅⟩,
    fun ⟨𝒲, h₁, h₂, h₃, h₄, h₅⟩ => ⟨𝒲, h₁, h₂, h₃, h₄, h₅⟩⟩

/-- A set of linear maps acts *primitively* if it does not act imprimitively [LT, Definition 2.1].
If `S` is a group acting primitively on `V`, then `V` is irreducible (see
`UnitaryGroup.isImprimitive_of_map_eq` for unitary groups). -/
def IsPrimitive (S : Set (End K V)) : Prop := ¬ IsImprimitive S

end Module.End
