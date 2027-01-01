/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.AbstractIsomorphism

/-!
# Self-centralizing and largest abelian normal subgroups

To compare symplectic reflection groups as abstract groups we use their abelian normal subgroups.
Two properties of an abelian normal subgroup `B` of a group `Γ` matter. It is *self-centralizing*
if every element commuting with `B` lies in `B`, and it is *largest* if it contains every abelian
normal subgroup. If `B` is self-centralizing in `Γ` and `B'` is largest in `Δ`, then every
isomorphism `Γ ≃ Δ` maps `B` onto `B'` (`Subgroup.IsSelfCentralizing.map_eq`). So the order, the
exponent and the index of `B` and `B'` agree, also if `B` is not largest.

This extends the argument for the groups `G(m, p, n)` in
`ComplexReflectionGroup.map_diagonalPart_eq`. The proofs are our own.
-/

@[expose] public section

namespace Subgroup

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-- An abelian normal subgroup which contains every element commuting with it. -/
def IsSelfCentralizing (B : Subgroup Γ) : Prop :=
  B.IsAbelianNormal ∧ ∀ x, (∀ y ∈ B, Commute x y) → x ∈ B

/-- An abelian normal subgroup which contains every abelian normal subgroup. -/
def IsLargestAbelianNormal (B : Subgroup Γ) : Prop :=
  B.IsAbelianNormal ∧ ∀ N : Subgroup Γ, N.IsAbelianNormal → N ≤ B

theorem mem_map_mulEquiv {B : Subgroup Γ} (e : Γ ≃* Δ) {y : Δ} :
    y ∈ B.map e.toMonoidHom ↔ e.symm y ∈ B := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨_, h, by simp⟩

/-- Isomorphisms map self-centralizing abelian normal subgroups to such subgroups. -/
theorem IsSelfCentralizing.map_mulEquiv {B : Subgroup Γ} (hB : B.IsSelfCentralizing)
    (e : Γ ≃* Δ) : (B.map e.toMonoidHom).IsSelfCentralizing := by
  refine ⟨hB.1.map_mulEquiv e, fun x hx => (mem_map_mulEquiv e).mpr (hB.2 _ fun y hy => ?_)⟩
  have := (hx (e y) ⟨y, hy, rfl⟩).map e.symm
  simpa using this

/-- Isomorphisms map the largest abelian normal subgroup to the largest one. -/
theorem IsLargestAbelianNormal.map_mulEquiv {B : Subgroup Γ} (hB : B.IsLargestAbelianNormal)
    (e : Γ ≃* Δ) : (B.map e.toMonoidHom).IsLargestAbelianNormal := by
  refine ⟨hB.1.map_mulEquiv e, fun N hN x hx => (mem_map_mulEquiv e).mpr ?_⟩
  exact hB.2 _ (hN.comap_mulEquiv e) (by simpa using hx)

/-- A largest abelian normal subgroup is unique. -/
theorem IsLargestAbelianNormal.eq {B B' : Subgroup Γ} (hB : B.IsLargestAbelianNormal)
    (hB' : B'.IsLargestAbelianNormal) : B = B' :=
  le_antisymm (hB'.2 _ hB.1) (hB.2 _ hB'.1)

/-- A self-centralizing abelian normal subgroup contained in an abelian subgroup is equal to it. -/
theorem IsSelfCentralizing.eq_of_le {B B' : Subgroup Γ} (hB : B.IsSelfCentralizing)
    (hB' : ∀ x ∈ B', ∀ y ∈ B', Commute x y) (h : B ≤ B') : B = B' :=
  le_antisymm h fun x hx => hB.2 x fun y hy => hB' x hx y (h hy)

/-- **An isomorphism maps a self-centralizing abelian normal subgroup onto the largest abelian
normal subgroup.** -/
theorem IsSelfCentralizing.map_eq {B : Subgroup Γ} (hB : B.IsSelfCentralizing) {B' : Subgroup Δ}
    (hB' : B'.IsLargestAbelianNormal) (e : Γ ≃* Δ) : B.map e.toMonoidHom = B' :=
  (hB.map_mulEquiv e).eq_of_le hB'.1.2 (hB'.2 _ (hB.1.map_mulEquiv e))

/-- An isomorphism maps the largest abelian normal subgroup of `Γ` onto that of `Δ`. -/
theorem IsLargestAbelianNormal.map_eq {B : Subgroup Γ} (hB : B.IsLargestAbelianNormal)
    {B' : Subgroup Δ} (hB' : B'.IsLargestAbelianNormal) (e : Γ ≃* Δ) :
    B.map e.toMonoidHom = B' :=
  (hB.map_mulEquiv e).eq hB'

/-- A largest abelian normal subgroup is self-centralizing if there is a self-centralizing one. -/
theorem IsLargestAbelianNormal.isSelfCentralizing {B B' : Subgroup Γ}
    (hB : B.IsLargestAbelianNormal) (hB' : B'.IsSelfCentralizing) : B.IsSelfCentralizing :=
  hB'.eq_of_le hB.1.2 (hB.2 _ hB'.1) ▸ hB'

/-- A self-centralizing abelian normal subgroup of a non-abelian group is not central. -/
theorem IsSelfCentralizing.not_le_center {B : Subgroup Γ} (hB : B.IsSelfCentralizing)
    (hΓ : ¬ ∀ x y : Γ, Commute x y) : ¬ B ≤ center Γ := fun h => hΓ fun x y =>
  hB.1.2 _ (hB.2 x fun _ hz => (mem_center_iff.mp (h hz) x)) _
    (hB.2 y fun _ hz => (mem_center_iff.mp (h hz) y))

section Invariants

variable {B : Subgroup Γ} {B' : Subgroup Δ} (e : Γ ≃* Δ) (h : B.map e.toMonoidHom = B')
include h

theorem mem_iff_of_map_eq (x : Γ) : e x ∈ B' ↔ x ∈ B := by
  rw [← h, mem_map_mulEquiv, MulEquiv.symm_apply_apply]

theorem card_eq_of_map_eq : Nat.card B = Nat.card B' :=
  Nat.card_congr ((e.subgroupMap B).trans (MulEquiv.subgroupCongr h)).toEquiv

theorem pow_eq_one_iff_of_map_eq (k : ℕ) : (∀ x ∈ B, x ^ k = 1) ↔ ∀ y ∈ B', y ^ k = 1 := by
  constructor
  · intro hk y hy
    have := hk (e.symm y) ((mem_iff_of_map_eq e h _).mp (by simpa using hy))
    simpa using congrArg e this
  · intro hk x hx
    have := hk (e x) ((mem_iff_of_map_eq e h x).mpr hx)
    rw [← map_pow] at this
    exact (map_eq_one_iff e e.injective).mp this

end Invariants

end Subgroup
