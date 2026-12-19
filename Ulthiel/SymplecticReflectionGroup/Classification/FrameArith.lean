/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AngleArith

/-!
# Squared coordinates of a root with respect to orthonormal roots

Let `m₁, m₂, …` be the squared norms of the coordinates of a root with respect to orthonormal
roots. They are angles, and so is `(1 - 2s)²` for every partial sum `s` of them
(`SymplecticReflectionGroup.isAngle_partial`). This file draws the arithmetic consequences: at
most four of them are nonzero (`SymplecticReflectionGroup.false_of_five`), and three nonzero ones
with sum less than `1` are all `1/4` (`SymplecticReflectionGroup.triple_cases`).

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

namespace SymplecticReflectionGroup

/-! ### Arithmetic of coordinates -/

/-- If `m` and `m/2` are angles, then `m ∈ {0, 1/2, 1}`. -/
theorem half_cases {m : ℝ} (hm : IsAngle m) (h2 : IsAngle (m / 2)) :
    m = 0 ∨ m = 1 / 2 ∨ m = 1 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (left; rfl) | (right; left; rfl) | (right; right; rfl)
  | (exfalso; rcases isAngle_cases h2 with h | h | h | h | h | h <;> nlinarith)

theorem low_or_small {m : ℝ} (hm : IsAngle m) (h0 : 0 < m) :
    1 / 4 ≤ m ∨ m = (3 - Real.sqrt 5) / 8 := by
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h0 (lt_irrefl 0)
  · left; norm_num
  · left; norm_num
  · left; norm_num
  · right; rfl
  · left; linarith

theorem not_isAngle_small_small :
    ¬ IsAngle ((1 - 2 * ((3 - Real.sqrt 5) / 8 + (3 - Real.sqrt 5) / 8)) ^ 2) := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  intro h
  rcases isAngle_cases h with h | h | h | h | h | h <;> nlinarith

/-- **At most four nonzero coordinates.** Five positive angles whose pairwise sums `s` all have
`(1 - 2s)²` an angle cannot add up to at most `1`. -/
theorem false_of_five {a b c d e : ℝ} (ha : IsAngle a) (hb : IsAngle b) (hc : IsAngle c)
    (hd : IsAngle d) (he : IsAngle e) (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (he0 : 0 < e) (hab : IsAngle ((1 - 2 * (a + b)) ^ 2)) (hac : IsAngle ((1 - 2 * (a + c)) ^ 2))
    (had : IsAngle ((1 - 2 * (a + d)) ^ 2)) (hae : IsAngle ((1 - 2 * (a + e)) ^ 2))
    (hbc : IsAngle ((1 - 2 * (b + c)) ^ 2)) (hbd : IsAngle ((1 - 2 * (b + d)) ^ 2))
    (hbe : IsAngle ((1 - 2 * (b + e)) ^ 2)) (hcd : IsAngle ((1 - 2 * (c + d)) ^ 2))
    (hce : IsAngle ((1 - 2 * (c + e)) ^ 2)) (hde : IsAngle ((1 - 2 * (d + e)) ^ 2))
    (hsum : a + b + c + d + e ≤ 1) : False := by
  rcases low_or_small ha ha0 with ha' | rfl <;> rcases low_or_small hb hb0 with hb' | rfl <;>
  rcases low_or_small hc hc0 with hc' | rfl <;> rcases low_or_small hd hd0 with hd' | rfl <;>
  rcases low_or_small he he0 with he' | rfl <;>
  first
  | linarith
  | exact not_isAngle_small_small hab | exact not_isAngle_small_small hac
  | exact not_isAngle_small_small had | exact not_isAngle_small_small hae
  | exact not_isAngle_small_small hbc | exact not_isAngle_small_small hbd
  | exact not_isAngle_small_small hbe | exact not_isAngle_small_small hcd
  | exact not_isAngle_small_small hce | exact not_isAngle_small_small hde

theorem mid_cases {m : ℝ} (hm : IsAngle m) (h0 : 0 < m) (h1 : m < 1) :
    m = 1 / 4 ∨ m = 1 / 2 ∨ m = (3 - Real.sqrt 5) / 8 ∨ m = (3 + Real.sqrt 5) / 8 := by
  rcases isAngle_cases hm with h | h | h | h | h | h
  · linarith
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · linarith
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

set_option maxHeartbeats 1000000 in
/-- **Three nonzero coordinates.** Three angles in `(0, 1)` whose partial sums `s` all have
`(1 - 2s)²` an angle, with sum at most `1`, add up to `1` or are all `1/4`. -/
theorem triple_cases {a b c : ℝ} (ha : IsAngle a) (hb : IsAngle b) (hc : IsAngle c)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1)
    (hab : IsAngle ((1 - 2 * (a + b)) ^ 2)) (hac : IsAngle ((1 - 2 * (a + c)) ^ 2))
    (hbc : IsAngle ((1 - 2 * (b + c)) ^ 2)) (habc : IsAngle ((1 - 2 * (a + b + c)) ^ 2))
    (hsum : a + b + c ≤ 1) : a + b + c = 1 ∨ (a = 1 / 4 ∧ b = 1 / 4 ∧ c = 1 / 4) := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases mid_cases ha ha0 ha1 with rfl | rfl | rfl | rfl <;>
  rcases mid_cases hb hb0 hb1 with rfl | rfl | rfl | rfl <;>
  rcases mid_cases hc hc0 hc1 with rfl | rfl | rfl | rfl <;>
  first
  | (exfalso; linarith)
  | (left; norm_num; done)
  | (left; ring_nf; done)
  | (right; refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> done)
  | (exfalso; rcases isAngle_cases hab with h | h | h | h | h | h <;> nlinarith)
  | (exfalso; rcases isAngle_cases hac with h | h | h | h | h | h <;> nlinarith)
  | (exfalso; rcases isAngle_cases hbc with h | h | h | h | h | h <;> nlinarith)
  | (exfalso; rcases isAngle_cases habc with h | h | h | h | h | h <;> nlinarith)


end SymplecticReflectionGroup
