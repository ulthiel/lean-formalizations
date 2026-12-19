/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.GroupTheory.Coset.Card

/-!
# Counting poles

Let a finite group `α` act on a finite set `β`, and let `Z` be a subgroup acting trivially such
that every element outside `Z` fixes exactly two points. This is the situation of a finite group of
rotations of the sphere, with `Z` the kernel of the action and `β` the set of poles, i.e. the
points fixed by some nontrivial rotation. Counting the pairs `(g, b)` with `g • b = b` in two ways
(Burnside's lemma) gives

  `∑_O (1 - 1 / n_O) = 2 (1 - 1 / N)`,

where `O` runs over the orbits, `N = |α| / |Z|` and `n_O = |α_b| / |Z|` for `b ∈ O`
(`MulAction.sum_pole_orbits`).

If every orbit has at least three points, the only solutions are three orbits with
`(n_O) = (2, 3, 3), (2, 3, 4), (2, 3, 5)` and `N = 12, 24, 60` (`pole_numeric`). These are the
tetrahedral, octahedral and icosahedral cases of the classification of the finite rotation groups
[LT, Theorem 5.13]; the orbits with at most two points belong to the cyclic and dihedral groups.

The count is the one in the proof of [LT, Theorem 5.12], where a finite group of unit quaternions
acts by conjugation on the sphere of pure unit quaternions, with `Z = {±1}`. It yields the orders
of the finite primitive unitary groups of rank two modulo scalars (`UnitaryGroup.poleType`).

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open MulAction

/-- If `1 / x + 1 / y + 1 / z = 1 + 2 / N` with `x, y, z ≥ 2` and `3 z ≤ N`, then `z ≤ 5`. -/
theorem pole_bound {x y z N : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hN : 3 * z ≤ N)
    (h : (1 / x + 1 / y + 1 / z : ℚ) = 1 + 2 / N) : z ≤ 5 := by
  by_contra hz6
  push Not at hz6
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hy' : (2 : ℚ) ≤ y := by exact_mod_cast hy
  have hz' : (6 : ℚ) ≤ z := by exact_mod_cast hz6
  have hN' : (3 : ℚ) * z ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℚ) < N := by linarith
  have h1z : (1 : ℚ) / z ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2N : (0 : ℚ) < 2 / N := by positivity
  have hxle : (1 : ℚ) / x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hyle : (1 : ℚ) / y ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- One of `x, y` equals `2`, and then so does the other.
  have key : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      (1 / a + 1 / b + 1 / z : ℚ) = 1 + 2 / N → False := by
    intro a b ha hb hab
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
    have hble : (1 : ℚ) / b ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    rcases (by omega : a = 2 ∨ 3 ≤ a) with rfl | ha3
    · rcases (by omega : b = 2 ∨ 3 ≤ b) with rfl | hb3
      · -- `1 / z = 2 / N`, so `N = 2 z < 3 z`.
        have hzN : (1 : ℚ) / z = 2 / N := by push_cast at hab; linarith
        rw [div_eq_div_iff (by linarith) (by linarith)] at hzN
        linarith
      · have hb3' : (3 : ℚ) ≤ b := by exact_mod_cast hb3
        have : (1 : ℚ) / b ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        push_cast at hab
        linarith
    · have ha3' : (3 : ℚ) ≤ a := by exact_mod_cast ha3
      have : (1 : ℚ) / a ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
  exact key x y hx hy h

/-- `(x, y, z)` is a permutation of `(2, 3, t)`. -/
def IsPerm23 (x y z t : ℕ) : Prop :=
  (x = 2 ∧ y = 3 ∧ z = t) ∨ (x = 2 ∧ y = t ∧ z = 3) ∨ (x = 3 ∧ y = 2 ∧ z = t) ∨
    (x = 3 ∧ y = t ∧ z = 2) ∨ (x = t ∧ y = 2 ∧ z = 3) ∨ (x = t ∧ y = 3 ∧ z = 2)

/-- The solutions of `1 / x + 1 / y + 1 / z = 1 + 2 / N` with `x, y, z ≥ 2` and
`3 x, 3 y, 3 z ≤ N`: `(x, y, z)` is a permutation of `(2, 3, t)` and `N = 12, 24, 60` for
`t = 3, 4, 5`. -/
theorem pole_triple {x y z N : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hxN : 3 * x ≤ N)
    (hyN : 3 * y ≤ N) (hzN : 3 * z ≤ N) (h : (1 / x + 1 / y + 1 / z : ℚ) = 1 + 2 / N) :
    (N = 12 ∧ IsPerm23 x y z 3) ∨ (N = 24 ∧ IsPerm23 x y z 4) ∨ (N = 60 ∧ IsPerm23 x y z 5) := by
  have hz5 := pole_bound hx hy hzN h
  have hy5 := pole_bound hx hz hyN (by linarith)
  have hx5 := pole_bound hz hy hxN (by linarith)
  have hNpos : (0 : ℚ) < N := by
    have : (6 : ℚ) ≤ N := by exact_mod_cast (by omega : 6 ≤ N)
    linarith
  -- Clear denominators: `N (xy + yz + zx) = N xyz + 2 xyz`.
  have hint : N * (y * z + x * z + x * y) = N * (x * y * z) + 2 * (x * y * z) := by
    have hx0 : (x : ℚ) ≠ 0 := by positivity
    have hy0 : (y : ℚ) ≠ 0 := by positivity
    have hz0 : (z : ℚ) ≠ 0 := by positivity
    field_simp at h
    exact_mod_cast (by linear_combination h :
      (N : ℚ) * (y * z + x * z + x * y) = N * (x * y * z) + 2 * (x * y * z))
  unfold IsPerm23
  clear h hNpos
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    (revert hint; norm_num; try omega)

/-- **Numerical classification of the pole orbits.** Let `n : Ω → ℕ` be the stabilizer orders of
the orbits, with `n_O ≥ 2`, and suppose that every orbit has at least three points, i.e.
`3 n_O ≤ N`. If `∑_O (1 - 1 / n_O) = 2 - 2 / N`, then there are exactly three orbits, with orders
`2, 3, t` for some `t ∈ {3, 4, 5}`, and `N = 12, 24, 60`. -/
theorem pole_numeric {Ω : Type*} [Fintype Ω] (n : Ω → ℕ) (N : ℕ) (hN : 2 ≤ N) (hn : ∀ ω, 2 ≤ n ω)
    (hbig : ∀ ω, 3 * n ω ≤ N) (heq : ∑ ω, (1 - 1 / (n ω : ℚ)) = 2 - 2 / N) :
    ∃ t : ℕ, (t = 3 ∨ t = 4 ∨ t = 5) ∧ N = (if t = 3 then 12 else if t = 4 then 24 else 60) ∧
      ∃ a b c : Ω, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ ω, ω = a ∨ ω = b ∨ ω = c) ∧
        n a = 2 ∧ n b = 3 ∧ n c = t := by
  classical
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℚ) < N := by linarith
  have h1N : (0 : ℚ) < 1 / N := by positivity
  have h1N' : (1 : ℚ) / N ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
  have e2 : (2 : ℚ) / N = 2 * (1 / N) := by ring
  have e3 : (3 : ℚ) / N = 3 * (1 / N) := by ring
  have hlow : ∀ ω, (1 : ℚ) / 2 ≤ 1 - 1 / n ω := fun ω => by
    have : (2 : ℚ) ≤ n ω := by exact_mod_cast hn ω
    have : (1 : ℚ) / n ω ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hup : ∀ ω, (1 : ℚ) - 1 / n ω ≤ 1 - 3 / N := fun ω => by
    have h3 : (3 : ℚ) * n ω ≤ N := by exact_mod_cast hbig ω
    have : (2 : ℚ) ≤ n ω := by exact_mod_cast hn ω
    have : (3 : ℚ) / N ≤ 1 / n ω := by
      rw [div_le_div_iff₀ hNpos (by linarith)]; linarith
    linarith
  have hsum_low : (Fintype.card Ω : ℚ) * (1 / 2) ≤ 2 - 2 / N := by
    rw [← heq]
    have := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hlow ω
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hsum_up : (2 : ℚ) - 2 / N ≤ Fintype.card Ω * (1 - 3 / N) := by
    rw [← heq]
    have := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hup ω
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have h2N : (0 : ℚ) < 2 / N := by positivity
  have hcard : Fintype.card Ω = 3 := by
    have hle : Fintype.card Ω ≤ 3 := by
      by_contra h4
      have : (4 : ℚ) ≤ Fintype.card Ω := by exact_mod_cast (by omega : 4 ≤ Fintype.card Ω)
      linarith
    rw [e2, e3] at hsum_up
    interval_cases hk : Fintype.card Ω
    · push_cast at hsum_up; linarith
    · push_cast at hsum_up; linarith
    · push_cast at hsum_up; linarith
    · rfl
  obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ := Finset.card_eq_three.mp hcard
  have hmem : ∀ ω, ω = a ∨ ω = b ∨ ω = c := fun ω => by
    have : ω ∈ ({a, b, c} : Finset Ω) := huniv ▸ Finset.mem_univ ω
    simpa using this
  have hsum : ∑ ω, (1 - 1 / (n ω : ℚ)) = (1 - 1 / n a) + (1 - 1 / n b) + (1 - 1 / n c) := by
    rw [huniv, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_pair hbc]
    ring
  have h : (1 / (n a : ℕ) + 1 / (n b : ℕ) + 1 / (n c : ℕ) : ℚ) = 1 + 2 / N := by
    rw [hsum] at heq; linarith
  -- Reorder the three orbits.
  have hperm : ∀ t : ℕ, IsPerm23 (n a) (n b) (n c) t →
      ∃ a' b' c' : Ω, a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' ∧ (∀ ω, ω = a' ∨ ω = b' ∨ ω = c') ∧
        n a' = 2 ∧ n b' = 3 ∧ n c' = t := by
    intro t hp
    have hm : ∀ ω, ω = a ∨ ω = b ∨ ω = c := hmem
    rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩
    · exact ⟨a, b, c, hab, hac, hbc, hm, h1, h2, h3⟩
    · exact ⟨a, c, b, hac, hab, hbc.symm, fun ω => by rcases hm ω with h | h | h <;> simp [h],
        h1, h3, h2⟩
    · exact ⟨b, a, c, hab.symm, hbc, hac, fun ω => by rcases hm ω with h | h | h <;> simp [h],
        h2, h1, h3⟩
    · exact ⟨c, a, b, hac.symm, hbc.symm, hab, fun ω => by rcases hm ω with h | h | h <;> simp [h],
        h3, h1, h2⟩
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, fun ω => by rcases hm ω with h | h | h <;> simp [h],
        h2, h3, h1⟩
    · exact ⟨c, b, a, hbc.symm, hac.symm, hab.symm, fun ω => by
        rcases hm ω with h | h | h <;> simp [h], h3, h2, h1⟩
  rcases pole_triple (hn a) (hn b) (hn c) (hbig a) (hbig b) (hbig c) h with
    ⟨hN', hp⟩ | ⟨hN', hp⟩ | ⟨hN', hp⟩
  · exact ⟨3, Or.inl rfl, by simp [hN'], hperm 3 hp⟩
  · exact ⟨4, Or.inr (Or.inl rfl), by simp [hN'], hperm 4 hp⟩
  · exact ⟨5, Or.inr (Or.inr rfl), by simp [hN'], hperm 5 hp⟩

namespace MulAction

variable {α β : Type*} [Group α] [MulAction α β]

/-- **Counting poles.** Let a finite group `α` act on a finite set `β` such that a subgroup `Z`
acts trivially and every element outside `Z` has exactly two fixed points. Then
`∑_O (1 - |Z| / |α_b|) = 2 - 2 |Z| / |α|`, where `O` runs over the orbits and `b = O.out`. -/
theorem sum_pole_orbits [Fintype α] [Fintype β] [Fintype (Quotient (orbitRel α β))]
    [∀ g : α, Fintype (fixedBy β g)] [∀ b : β, Fintype (stabilizer α b)] (Z : Subgroup α)
    [Fintype Z] [DecidablePred (· ∈ Z)] (hZ : ∀ g ∈ Z, ∀ b : β, g • b = b)
    (h2 : ∀ g ∉ Z, Fintype.card (fixedBy β g) = 2) :
    ∑ ω : Quotient (orbitRel α β),
        (1 - (Fintype.card Z : ℚ) / Fintype.card (stabilizer α ω.out)) =
      2 - 2 * (Fintype.card Z : ℚ) / Fintype.card α := by
  classical
  have hburn := sum_card_fixedBy_eq_card_orbits_mul_card_group α β
  have hclass := card_eq_sum_card_group_div_card_stabilizer α β
  -- The left side of Burnside's lemma is `|Z| |β| + 2 (|α| - |Z|)`.
  have hfix : ∀ g : α, (Fintype.card (fixedBy β g) : ℚ) =
      if g ∈ Z then (Fintype.card β : ℚ) else 2 := by
    intro g
    split_ifs with hg
    · norm_cast
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun b => hZ g hg b)
    · exact_mod_cast h2 g hg
  have hsplit : (∑ g : α, (Fintype.card (fixedBy β g) : ℚ)) =
      Fintype.card Z * Fintype.card β + 2 * (Fintype.card α - Fintype.card Z) := by
    simp_rw [hfix]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hZcard : (Finset.univ.filter (· ∈ Z)).card = Fintype.card Z := by
      rw [Fintype.card_subtype]
    have hcompl : (Finset.univ.filter (fun g : α => g ∉ Z)).card =
        Fintype.card α - Fintype.card Z := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.card_univ, hZcard]
    rw [hZcard, hcompl, Nat.cast_sub (by rw [← hZcard]; exact Finset.card_le_univ _)]
    ring
  have hburnQ : (∑ g : α, (Fintype.card (fixedBy β g) : ℚ)) =
      Fintype.card (Quotient (orbitRel α β)) * Fintype.card α := by
    have := congrArg (Nat.cast : ℕ → ℚ) hburn
    push_cast at this
    exact this
  -- The class formula, with exact divisions.
  have hstab : ∀ b : β, (Fintype.card α : ℚ) / Fintype.card (stabilizer α b) =
      ((Fintype.card α / Fintype.card (stabilizer α b) : ℕ) : ℚ) := by
    intro b
    have hd : Fintype.card (stabilizer α b) ∣ Fintype.card α := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card (stabilizer α b)
    have h0 : Fintype.card (stabilizer α b) ≠ 0 := Fintype.card_ne_zero
    rw [Nat.cast_div hd (by exact_mod_cast h0)]
  have hβ : (Fintype.card β : ℚ) =
      ∑ ω : Quotient (orbitRel α β), (Fintype.card α : ℚ) / Fintype.card (stabilizer α ω.out) := by
    rw [hclass]; push_cast; simp_rw [hstab]
  have hα : (0 : ℚ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [hsplit, hβ] at hburnQ
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  have : ∑ ω : Quotient (orbitRel α β),
      (Fintype.card Z : ℚ) / Fintype.card (stabilizer α ω.out) =
      (Fintype.card Z : ℚ) / Fintype.card α *
        ∑ ω : Quotient (orbitRel α β),
          (Fintype.card α : ℚ) / Fintype.card (stabilizer α ω.out) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    field_simp
  rw [this]
  field_simp
  linear_combination (-1) * hburnQ

end MulAction
