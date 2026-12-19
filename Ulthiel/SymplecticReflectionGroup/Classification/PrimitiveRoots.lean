/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordClass
public import Ulthiel.SymplecticReflectionGroup.Classification.TSystemFrame
public import Ulthiel.SymplecticReflectionGroup.Classification.ThreeSystemsU

/-!
# The roots of a primitive symplectic reflection group of dimension greater than four

Let `G` be a symplectic reflection group acting primitively on `V` as a complex space, with
`dim_ℂ V > 4`. Every symplectic reflection in `G` has order two
(`SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two`), and the roots of `G` form a
root system whose squared angles lie in `{0, 1/4, 1/2, (3 ± √5)/8, 1}`. This file combines the
three cases treated so far into one statement
(`SymplecticReflectionGroup.roots2_primitive`):

* two roots have the squared angle `1/2`: the roots are the systems `Q`, `R`, `S₂` or `S₃` of
  [Coh80, Table II] in a suitable frame (`SymplecticReflectionGroup.roots2_eq_coordSystem`);
* otherwise, two roots have a golden squared angle `(3 ± √5)/8`: the roots are the system `T`
  (`SymplecticReflectionGroup.roots2_eq_tSet`);
* otherwise, the squared angles lie in `{0, 1/4, 1}`: the roots are the lines of `S` (that is,
  `S₁`) or of `U` (`SymplecticReflectionGroup.roots_eq_S_or_U`).

Used for `SymplecticReflectionGroup.classification_high` [Coh80, Theorem 4.2]. Cohen reads these
groups off the classifications of primitive linear groups by Huffman and Wales (proof of
[Coh80, Proposition 4.1]); the arguments here are our own and work with the roots directly.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

omit [FiniteDimensional ℂ V] in
/-- A pair of roots at the squared angle `(3 - √5)/8` gives a pair at `(3 + √5)/8`. -/
theorem exists_gold_plus {R : Set V} (hR : IsRootSystem J R) {a b : V} (ha : a ∈ R) (hb : b ∈ R)
    (hab : normSq (J.qinner a b) = (3 - Real.sqrt 5) / 8) :
    ∃ c ∈ R, normSq (J.qinner b c) = (3 + Real.sqrt 5) / 8 := by
  refine ⟨qrefl J a b, hR.qrefl_mem _ ha _ hb, ?_⟩
  rw [qinner_qrefl, hR.qinner_self hb, J.qinner_comm a b, mul_assoc, self_mul_star, hab,
    two_eq_coe, ← Quaternion.coe_mul, ← Quaternion.coe_one, ← Quaternion.coe_sub, normSq_coe]
  nlinarith [sqrt5_sq]

/-- **The roots of a primitive group of dimension greater than four.** Let `G` be a symplectic
reflection group acting primitively on `V` with `dim_ℂ V > 4`. Then, in a suitable orthonormal
frame of roots, the roots of `G` are one of the systems `Q`, `R` (three vectors), `S₂`, `S₃`, `T`
(four vectors) of [Coh80, Table II], or they are the lines of `S` with respect to a frame of four
roots spanning `V`, or the lines of `S` and `U` with respect to a frame of four roots and a
further vector spanning `V`. -/
theorem roots2_primitive (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V) :
    (∃ f : Fin 3 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J f v = v) ∧
      ({w | fcomb J f w ∈ roots2 J G} = qSet ∨ {w | fcomb J f w ∈ roots2 J G} = rSet)) ∨
    (∃ f : Fin 4 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J f v = v) ∧
      ({w | fcomb J f w ∈ roots2 J G} = s2Set ∨ {w | fcomb J f w ∈ roots2 J G} = s3Set ∨
        {w | fcomb J f w ∈ roots2 J G} = tSet)) ∨
    ∃ f : Fin 4 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ b, IsSLine J f b → ‖b‖ = 1 → b ∈ roots2 J G) ∧
      (((∀ v, v = comb J f (coord J f v)) ∧ ∀ b ∈ roots2 J G, IsSLine J f b) ∨
        ∃ h : V, (∀ i, J.qinner (f i) h = 0) ∧ ‖h + h‖ = 1 ∧
          (∀ b, IsULine J f h b → ‖b‖ = 1 → b ∈ roots2 J G) ∧
          (∀ v, v = comb J f (coord J f v) + J.qsmul (J.qinner (h + h) v) (h + h)) ∧
          ∀ b ∈ roots2 J G, IsSLine J f b ∨ IsULine J f h b) := by
  have hR := isRootSystem_roots2 hG hprim hV
  by_cases hhalf : ∃ a ∈ roots2 J G, ∃ b ∈ roots2 J G, normSq (J.qinner a b) = 1 / 2
  · obtain ⟨a, ha, b, hb, hab⟩ := hhalf
    rcases roots2_eq_coordSystem hG hprim hV ha hb hab with h | ⟨f, hf, hspan, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨f, hf, hspan, by tauto⟩)
  push Not at hhalf
  by_cases hgold : ∃ a ∈ roots2 J G, ∃ b ∈ roots2 J G,
      normSq (J.qinner a b) = (3 + Real.sqrt 5) / 8
  · obtain ⟨a, ha, b, hb, hab⟩ := hgold
    obtain ⟨f, hf, hspan, h⟩ := roots2_eq_tSet hG hprim hV hhalf ha hb hab
    exact Or.inr (Or.inl ⟨f, hf, hspan, Or.inr (Or.inr h)⟩)
  push Not at hgold
  right; right
  refine roots_eq_S_or_U hG hprim hV ⟨hR.norm_eq, hR.qsmul_mem, hR.qrefl_mem, fun a ha b hb => ?_⟩
  rcases isAngle_cases (hR.angle _ ha _ hb) with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h (hhalf _ ha _ hb)
  · exact Or.inr (Or.inr h)
  · obtain ⟨c, hc, hbc⟩ := exists_gold_plus hR ha hb h
    exact absurd hbc (hgold _ hb _ hc)
  · exact absurd h (hgold _ ha _ hb)

end SymplecticReflectionGroup
