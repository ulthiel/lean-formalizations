/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Squared angles of roots

The squared angles `|⟨a, b⟩|²` of two roots of order two of a primitive symplectic reflection group
with `dim_ℂ V > 4` lie in `{0, 1/4, 1/2, 1}` or are roots of `16 t² - 12 t + 1`
(`SymplecticReflectionGroup.qangle_mem`). This file classifies the squared coordinates of a root
with respect to the two orthonormal frames of a `B₂`-plane (`SymplecticReflectionGroup.pattern_cases`).

It serves the classification of the primitive groups of rank at least three
(`SymplecticReflectionGroup.classification_high`), in the files `HalfAngle` and `CoordThree`.
The arithmetic is our own.
-/

@[expose] public section

namespace SymplecticReflectionGroup

/-! ### Arithmetic of the angles -/

/-- The squared angles of two roots of a primitive group with `dim_ℂ V > 4`. -/
def IsAngle (t : ℝ) : Prop :=
  t = 0 ∨ t = 1 / 4 ∨ t = 1 / 2 ∨ t = 1 ∨ 16 * t ^ 2 - 12 * t + 1 = 0

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_lo : 2.236 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt5_hi : Real.sqrt 5 < 2.237 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem isAngle_cases {t : ℝ} (h : IsAngle t) : t = 0 ∨ t = 1 / 4 ∨ t = 1 / 2 ∨ t = 1 ∨
    t = (3 - Real.sqrt 5) / 8 ∨ t = (3 + Real.sqrt 5) / 8 := by
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · right; right; right; right
    have e : (t - (3 - Real.sqrt 5) / 8) * (t - (3 + Real.sqrt 5) / 8) = 0 := by
      linear_combination h / 16 - sqrt5_sq / 64
    rcases mul_eq_zero.mp e with e | e
    · left; linarith
    · right; linarith

/-- The pairs of squared coordinates of a root outside a `B₂`-plane and not orthogonal to it. -/
theorem pair_cases {a b : ℝ} (ha : IsAngle a) (hb : IsAngle b) (h0 : 0 < a + b) (h1 : a + b < 1)
    (hs : IsAngle ((1 - 2 * (a + b)) ^ 2)) :
    (a = 0 ∧ b = 1 / 2) ∨ (a = 1 / 2 ∧ b = 0) ∨ (a = 1 / 4 ∧ b = 1 / 4) ∨
    (a = 1 / 4 ∧ b = 1 / 2) ∨ (a = 1 / 2 ∧ b = 1 / 4) ∨
    (a = 0 ∧ b = 1 / 4) ∨ (a = 1 / 4 ∧ b = 0) ∨
    (a = 0 ∧ b = (3 - Real.sqrt 5) / 8) ∨ (a = (3 - Real.sqrt 5) / 8 ∧ b = 0) ∨
    (a = 0 ∧ b = (3 + Real.sqrt 5) / 8) ∨ (a = (3 + Real.sqrt 5) / 8 ∧ b = 0) ∨
    (a = (3 - Real.sqrt 5) / 8 ∧ b = (3 + Real.sqrt 5) / 8) ∨
    (a = (3 + Real.sqrt 5) / 8 ∧ b = (3 - Real.sqrt 5) / 8) ∨
    (a = 1 / 4 ∧ b = (3 - Real.sqrt 5) / 8) ∨ (a = (3 - Real.sqrt 5) / 8 ∧ b = 1 / 4) ∨
    (a = 1 / 4 ∧ b = (3 + Real.sqrt 5) / 8) ∨ (a = (3 + Real.sqrt 5) / 8 ∧ b = 1 / 4) := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases isAngle_cases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (exfalso; nlinarith)
  | (exfalso; rcases isAngle_cases hs with h | h | h | h | h | h <;> nlinarith)
  | simp only [true_and, and_true, true_or, or_true]

macro "peq" : tactic => `(tactic| first | (norm_num <;> done) | (ring_nf <;> done) |
  nlinarith [sqrt5_sq, sqrt5_lo, sqrt5_hi])

set_option maxHeartbeats 4000000 in
/-- Combining the two frames of a `B₂`-plane. -/
theorem pattern_cases {m1 m2 α β : ℝ} (hm1 : IsAngle m1) (hm2 : IsAngle m2) (hα : IsAngle α)
    (hβ : IsAngle β) (h0 : 0 < m1 + m2) (h1 : m1 + m2 < 1)
    (hs : IsAngle ((1 - 2 * (m1 + m2)) ^ 2)) (hsum : α + β = m1 + m2)
    (cs1 : (α - β) ^ 2 ≤ 4 * m1 * m2) (cs2 : (m1 - m2) ^ 2 ≤ 4 * α * β) :
    (m1 = 1 / 2 ∧ m2 = 0) ∨ (m1 = 0 ∧ m2 = 1 / 2) ∨ (α = 1 / 2 ∧ β = 0) ∨
    (α = 0 ∧ β = 1 / 2) ∨ (m1 = 1 / 4 ∧ m2 = 1 / 4 ∧ α = 1 / 4 ∧ β = 1 / 4) ∨
    (m1 + m2 = 3 / 4 ∧ (m1 = 1 / 2 ∨ m2 = 1 / 2 ∨ α = 1 / 2 ∨ β = 1 / 2)) ∨
    ((m1 + m2 = (5 - Real.sqrt 5) / 8 ∨ m1 + m2 = (5 + Real.sqrt 5) / 8) ∧
      (16 * m1 * (1 - (m1 + m2)) = 1 ∨ 16 * m2 * (1 - (m1 + m2)) = 1 ∨
        16 * α * (1 - (m1 + m2)) = 1 ∨ 16 * β * (1 - (m1 + m2)) = 1)) := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  have p1 := pair_cases hm1 hm2 h0 h1 hs
  have p2 := pair_cases hα hβ (hsum ▸ h0) (hsum ▸ h1) (hsum ▸ hs)
  rcases p1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases p2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first
  | (exfalso; linarith)
  | (exfalso; norm_num at cs1 cs2; done)
  | (refine Or.inl ⟨?_, ?_⟩ <;> norm_num <;> done)
  | (refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> norm_num <;> done)
  | (refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> norm_num <;> done)
  | (refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))) <;> norm_num <;> done)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)))) <;> norm_num <;> done)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))) <;> peq)
  | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))) <;>
      first
      | (left; peq) | (right; peq) | (right; left; peq))


end SymplecticReflectionGroup
