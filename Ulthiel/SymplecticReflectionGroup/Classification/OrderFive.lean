/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ReflectionOrders

/-!
# Symplectic reflections of order five: pairs of roots

Let `p, q` be symplectic reflections in a finite group `G` of unitary maps commuting with `J`,
with roots `a, b` and the same eigenvalue `ζ`, `Re ζ = (√5 - 1)/4`. Iterated conjugation by `p`
moves the coordinates `x = |⟪a, b⟫|²`, `y = |⟪J a, b⟫|²` by
`x' = (1 + (Re ζ - 1)(x + y))² + (Im ζ)² (x - y)²`, `y' = 4 (Im ζ)² x y`. In a finite group these
sequences are eventually periodic. The angle `c = x + y` then settles at `c* = (5 + √5)/10`
(`OrderFive.angle_eq`), and `y` at `0`, `c*` or `√5/5` (`OrderFive.ycoord`). The pair with
`y = √5/5` is excluded by an arithmetic argument in `ℚ(√5)` (`OrderFive.false_of_fixedPair`).
Going back along the conjugation, every pair at an angle `c ∉ {0, 1}` is complex, `x y = 0`
(`OrderFive.pair_weak`). This is used in `OrderFiveLines` to exclude reflections of order five
from primitive groups. The arguments are our own.
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderFive

/-! ### Real dynamics -/

/-- `√5`. -/
noncomputable abbrev s : ℝ := Real.sqrt 5

theorem s_sq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem two_lt_s : 2 < s := by nlinarith [s_sq, Real.sqrt_nonneg 5]

theorem s_lt : s < 9 / 4 := by nlinarith [s_sq, Real.sqrt_nonneg 5]

/-- The fixed angle `c* = (5 + √5)/10`. -/
noncomputable abbrev cs : ℝ := (5 + s) / 10

/-- **Angle dynamics for order five.** If `cₙ₊₁ = 1 - k cₙ (1 - cₙ)` with `k = (5 - √5)/2`,
`0 ≤ cₙ ≤ 1`, the sequence is eventually periodic and `c₀ ∉ {0, 1}`, then `cₙ = c*` for `n ≥ 1`.
Indeed `cₙ₊₁ - c* = k (cₙ - c*)(cₙ + c* - 1)` and `|k (c + c* - 1)| ≤ 1` on `[0, 1]`, with equality
only at `c = 1`; the preimages of `{0, 1, c*, 1 - c*}` lie in this set. -/
theorem angle_eq (c : ℕ → ℝ) (h0 : ∀ n, 0 ≤ c n) (h1 : ∀ n, c n ≤ 1)
    (hrec : ∀ n, c (n + 1) = 1 - (5 - s) / 2 * c n * (1 - c n)) {N M : ℕ} (hNM : N < M)
    (hper : ∀ j, c (N + 1 + j) = c (M + 1 + j)) (hc0 : c 0 ≠ 0) (hc1 : c 0 ≠ 1) :
    ∀ n, 1 ≤ n → c n = cs := by
  have hs := s_sq
  have hs2 := two_lt_s
  have hs3 := s_lt
  have hk1 : (5 - s) / 2 * cs = 1 := by linear_combination (-(1 : ℝ) / 20) * hs
  have hk2 : (5 - s) / 2 * (cs - 1) = (s - 3) / 2 := by linear_combination (-(1 : ℝ) / 20) * hs
  have hkc : ∀ n, 0 ≤ (5 - s) / 2 * c n := fun n => mul_nonneg (by linarith) (h0 n)
  have hkc1 : ∀ n, (5 - s) / 2 * c n ≤ (5 - s) / 2 := fun n => by nlinarith [h1 n]
  set F : ℕ → ℝ := fun n => (c n - cs) ^ 2 with hF
  have hstep : ∀ n, c (n + 1) - cs = (5 - s) / 2 * (c n - cs) * (c n + cs - 1) := fun n => by
    rw [hrec]; linear_combination (-(1 : ℝ) / 200 * s + 1 / 40) * hs
  have hFle : ∀ n, F (n + 1) ≤ F n := fun n => by
    simp only [hF]
    rw [hstep, mul_pow, mul_pow]
    have hb : ((5 - s) / 2) ^ 2 * (c n + cs - 1) ^ 2 ≤ 1 := by
      have e : (5 - s) / 2 * (c n + cs - 1) = (5 - s) / 2 * c n + (s - 3) / 2 := by
        rw [← hk2]; ring
      have hu : (5 - s) / 2 * (c n + cs - 1) ≤ 1 := by rw [e]; linarith [hkc1 n]
      have hl : -1 ≤ (5 - s) / 2 * (c n + cs - 1) := by rw [e]; linarith [hkc n]
      nlinarith
    nlinarith [sq_nonneg (c n - cs)]
  have hanti : Antitone F := antitone_nat_of_succ_le hFle
  have hfix : F (N + 2) = F (N + 1) := by
    refine le_antisymm (hanti (by omega)) ?_
    have e : F (M + 1) = F (N + 1) := by simp only [hF, ← hper 0, add_zero]
    rw [← e]; exact hanti (by omega)
  -- `c (N + 1) ∈ {c*, 1}`
  have hN : c (N + 1) = cs ∨ c (N + 1) = 1 := by
    have e := hstep (N + 1)
    have h2 : (c (N + 1) - cs) ^ 2 * (((5 - s) / 2 * (c (N + 1) + cs - 1)) ^ 2 - 1) = 0 := by
      have := hfix
      simp only [hF, show N + 2 = N + 1 + 1 by omega, e] at this
      linear_combination this
    have e : (5 - s) / 2 * (c (N + 1) + cs - 1) = (5 - s) / 2 * c (N + 1) + (s - 3) / 2 := by
      rw [← hk2]; ring
    rcases mul_eq_zero.mp h2 with h | h
    · left; exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    · have : ((5 - s) / 2 * (c (N + 1) + cs - 1) - 1) * ((5 - s) / 2 * (c (N + 1) + cs - 1) + 1)
          = 0 := by linear_combination h
      rw [e] at this
      rcases mul_eq_zero.mp this with h | h
      · right
        have : (5 - s) / 2 * (c (N + 1) - 1) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left (by linarith)
        linarith
      · exfalso; linarith [hkc (N + 1)]
  -- preimages
  set S : ℝ → Prop := fun x => x = 0 ∨ x = 1 ∨ x = cs ∨ x = 1 - cs with hS
  have hpre : ∀ n, S (c (n + 1)) → S (c n) := by
    intro n h
    have hq : c n * (1 - c n) ≤ 1 / 4 := by nlinarith [sq_nonneg (c n - 1 / 2)]
    have hkq : (5 - s) / 2 * (c n * (1 - c n)) ≤ (5 - s) / 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    rcases h with h | h | h | h <;> rw [hrec] at h
    · exfalso; nlinarith
    · have : c n * (1 - c n) = 0 := by
        have : (5 - s) / 2 * (c n * (1 - c n)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (by linarith)
      rcases mul_eq_zero.mp this with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (by linarith))
    · have : (c n - cs) * (c n - (1 - cs)) * (5 - s) = 0 := by
        linear_combination (2 : ℝ) * h + ((1 : ℝ) / 100 * s - 1 / 20) * hs
      rcases mul_eq_zero.mp this with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · exfalso; linarith
    · exfalso; nlinarith
  have hdown : ∀ d, d ≤ N + 1 → S (c (N + 1 - d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      rcases hN with h | h
      · exact Or.inr (Or.inr (Or.inl (by simpa using h)))
      · exact Or.inr (Or.inl (by simpa using h))
    | succ d ih =>
      intro hd
      have := ih (by omega)
      rw [show N + 1 - d = (N + 1 - (d + 1)) + 1 by omega] at this
      exact hpre _ this
  have hS0 := hdown (N + 1) le_rfl
  rw [Nat.sub_self] at hS0
  have hc1' : c 1 = cs := by
    rw [hrec]
    rcases hS0 with h | h | h | h
    · exact absurd h hc0
    · exact absurd h hc1
    · rw [h]; linear_combination (-(1 : ℝ) / 200 * s + 1 / 40) * hs
    · rw [h]; linear_combination (-(1 : ℝ) / 200 * s + 1 / 40) * hs
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact hc1'
    · rw [hrec, ih hpos]; linear_combination (-(1 : ℝ) / 200 * s + 1 / 40) * hs

/-- **Second coordinate for order five.** On the angle `c*` the second coordinate follows
`yₙ₊₁ = σ (c* - yₙ) yₙ` with `σ = (5 + √5)/2`. If `0 ≤ yₙ` and the sequence is eventually
periodic, then `y₀ ∈ {0, c*}` or some `yₙ` is the fixed point `√5/5`. Indeed
`yₙ₊₁ - √5/5 = (1 - σ yₙ)(yₙ - √5/5)` and `|1 - σ y| ≤ 1` on the image of the map, with equality
only at `y = 0`. -/
theorem ycoord (y : ℕ → ℝ) (h0 : ∀ n, 0 ≤ y n)
    (hrec : ∀ n, y (n + 1) = (5 + s) / 2 * (cs - y n) * y n) {N M : ℕ} (hNM : N < M)
    (hper : ∀ j, y (N + 1 + j) = y (M + 1 + j)) :
    y 0 = 0 ∨ y 0 = cs ∨ ∃ n, y n = s / 5 := by
  have hs := s_sq
  have hs2 := two_lt_s
  have hs3 := s_lt
  have hmu : (5 + s) / 2 * cs = (3 + s) / 2 := by linear_combination (1 / 20 : ℝ) * hs
  -- the image of the map
  have himg : ∀ n, (5 + s) / 2 * y (n + 1) ≤ ((3 + s) / 2) ^ 2 / 4 := fun n => by
    rw [hrec, ← hmu]
    have : (cs - y n) * y n ≤ cs ^ 2 / 4 := by nlinarith [sq_nonneg (y n - cs / 2)]
    have hσ : 0 ≤ (5 + s) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hσ, mul_nonneg hσ hσ]
  have himg2 : ∀ n, (5 + s) / 2 * y (n + 1) < 2 := fun n => by nlinarith [himg n]
  have hσy : ∀ n, 0 ≤ (5 + s) / 2 * y n := fun n => mul_nonneg (by linarith) (h0 n)
  set G : ℕ → ℝ := fun n => (y n - s / 5) ^ 2 with hG
  have hstep : ∀ n, y (n + 1) - s / 5 = (1 - (5 + s) / 2 * y n) * (y n - s / 5) := fun n => by
    rw [hrec]; linear_combination (-(1 : ℝ) / 20 * y n) * hs
  have hGle : ∀ n, G (n + 2) ≤ G (n + 1) := fun n => by
    simp only [hG]
    rw [hstep (n + 1), mul_pow]
    have : (1 - (5 + s) / 2 * y (n + 1)) ^ 2 ≤ 1 := by nlinarith [himg2 n, hσy (n + 1)]
    nlinarith [sq_nonneg (y (n + 1) - s / 5)]
  have hanti : ∀ a b, a ≤ b → G (b + 1) ≤ G (a + 1) := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (hGle b).trans ih
  have hfix : G (N + 2) = G (N + 1) := by
    refine le_antisymm (hanti N (N + 1) (by omega)) ?_
    have e : G (M + 1) = G (N + 1) := by simp only [hG, ← hper 0, add_zero]
    rw [← e]; exact hanti (N + 1) M (by omega)
  have hN : y (N + 1) = s / 5 ∨ y (N + 1) = 0 := by
    have h2 : (y (N + 1) - s / 5) ^ 2 * ((1 - (5 + s) / 2 * y (N + 1)) ^ 2 - 1) = 0 := by
      have := hfix
      simp only [hG, show N + 2 = N + 1 + 1 by omega, hstep (N + 1)] at this
      linear_combination this
    rcases mul_eq_zero.mp h2 with h | h
    · left; exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    · right
      have : (5 + s) / 2 * y (N + 1) * ((5 + s) / 2 * y (N + 1) - 2) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact (mul_eq_zero.mp h').resolve_left (by linarith)
      · exfalso; linarith [himg2 N]
  rcases hN with h | h
  · exact Or.inr (Or.inr ⟨_, h⟩)
  · -- backwards from `0`
    have hpre : ∀ n, (y (n + 1) = 0 ∨ y (n + 1) = cs) → (y n = 0 ∨ y n = cs) := by
      intro n hn
      rw [hrec] at hn
      rcases hn with hn | hn
      · rcases mul_eq_zero.mp hn with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exfalso; linarith
          · right; linarith
        · left; exact h'
      · exfalso
        have : (cs - y n) * y n ≤ cs ^ 2 / 4 := by nlinarith [sq_nonneg (y n - cs / 2)]
        have hσ : 0 ≤ (5 + s) / 2 := by linarith
        have := mul_le_mul_of_nonneg_left this hσ
        nlinarith
    have hdown : ∀ d, d ≤ N + 1 → (y (N + 1 - d) = 0 ∨ y (N + 1 - d) = cs) := by
      intro d
      induction d with
      | zero => intro _; exact Or.inl (by simpa using h)
      | succ d ih =>
        intro hd
        have := ih (by omega)
        rw [show N + 1 - d = (N + 1 - (d + 1)) + 1 by omega] at this
        exact hpre _ this
    have := hdown (N + 1) le_rfl
    rw [Nat.sub_self] at this
    rcases this with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')

/-! ### Numbers in `ℚ(√5)` -/

/-- `z ∈ ℚ(√5)`. -/
def IsQ5 (z : ℝ) : Prop := ∃ a b : ℚ, z = a + b * s

theorem IsQ5.add {z w : ℝ} (hz : IsQ5 z) (hw : IsQ5 w) : IsQ5 (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem IsQ5.mul {z w : ℝ} (hz : IsQ5 z) (hw : IsQ5 w) : IsQ5 (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a * c + 5 * b * d, a * d + b * c, by push_cast; linear_combination b * d * s_sq⟩

theorem IsQ5.neg {z : ℝ} (hz : IsQ5 z) : IsQ5 (-z) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨-a, -b, by push_cast; ring⟩

/-- `(5 √5 - 9)/10` is not a square in `ℚ(√5)`. -/
theorem sq_ne {w : ℝ} (hw : IsQ5 w) : w ^ 2 ≠ (5 * s - 9) / 10 := by
  obtain ⟨A, B, rfl⟩ := hw
  intro h
  have hs := s_sq
  have e : ((A : ℝ) ^ 2 + 5 * B ^ 2 + 9 / 10) + (2 * A * B - 1 / 2) * s = 0 := by
    linear_combination h - (B : ℝ) ^ 2 * hs
  have hcast : (2 * (A : ℝ) * B - 1 / 2) = ((2 * A * B - 1 / 2 : ℚ) : ℝ) := by push_cast; ring
  by_cases hc : (2 * A * B - 1 / 2 : ℚ) = 0
  · rw [hcast, hc, Rat.cast_zero, zero_mul, add_zero] at e
    nlinarith [sq_nonneg (A : ℝ), sq_nonneg (B : ℝ)]
  · have hirr : Irrational s := Nat.prime_five.irrational_sqrt
    apply hirr
    refine ⟨-(A ^ 2 + 5 * B ^ 2 + 9 / 10) / (2 * A * B - 1 / 2), ?_⟩
    have hc' : (2 * (A : ℝ) * B - 1 / 2) ≠ 0 := by rw [hcast]; exact_mod_cast hc
    push_cast
    rw [eq_comm, eq_div_iff hc']
    linarith [e]

/-- The point `(5 - √5)/10` has no preimage in `ℚ(√5)` under `y ↦ σ (c* - y) y`. -/
theorem ne_xs {z : ℝ} (hz : IsQ5 z) : (5 + s) / 2 * (cs - z) * z ≠ (5 - s) / 10 := by
  intro h
  have hs := s_sq
  apply sq_ne (w := 2 * z - cs)
  · obtain ⟨a, b, rfl⟩ := hz
    exact ⟨2 * a - 1 / 2, 2 * b - 1 / 10, by push_cast; ring⟩
  · have hσ : (5 + s) / 2 ≠ 0 := by linarith [two_lt_s]
    have e : (5 + s) / 2 * ((2 * z - cs) ^ 2 - (5 * s - 9) / 10) = 0 := by
      linear_combination (-4 : ℝ) * h + ((1 : ℝ) / 200 * s - 7 / 40) * hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hσ)

/-- **No return to the fixed point.** If `yₙ₊₁ = σ (c* - yₙ) yₙ`, `y₀ ∈ ℚ(√5)` and some `yₙ` is
the fixed point `√5/5`, then `y₀ ∈ {√5/5, (5 - √5)/10}`. -/
theorem eq_of_isQ5 (y : ℕ → ℝ) (hrec : ∀ n, y (n + 1) = (5 + s) / 2 * (cs - y n) * y n)
    (hy0 : IsQ5 (y 0)) {m : ℕ} (hm : y m = s / 5) : y 0 = s / 5 ∨ y 0 = (5 - s) / 10 := by
  have hs := s_sq
  have hQ : ∀ n, IsQ5 (y n) := fun n => by
    induction n with
    | zero => exact hy0
    | succ n ih =>
      rw [hrec]
      have hσ : IsQ5 ((5 + s) / 2) := ⟨5 / 2, 1 / 2, by push_cast; ring⟩
      have hc : IsQ5 cs := ⟨1 / 2, 1 / 10, by push_cast; ring⟩
      have e : (5 + s) / 2 * (cs - y n) * y n = (5 + s) / 2 * (cs + -y n) * y n := by ring
      rw [e]
      exact (hσ.mul (hc.add ih.neg)).mul ih
  have hfac : ∀ z, (5 + s) / 2 * (cs - z) * z = s / 5 → z = s / 5 ∨ z = (5 - s) / 10 := by
    intro z h
    have e : (5 + s) / 2 * ((z - s / 5) * (z - (5 - s) / 10)) = 0 := by
      linear_combination -h + (-(1 : ℝ) / 100 * s) * hs
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith [two_lt_s])) with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · exact Or.inr (sub_eq_zero.mp h')
  have claim : ∀ n, (y n = s / 5 ∨ y n = (5 - s) / 10) → (y 0 = s / 5 ∨ y 0 = (5 - s) / 10) := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih =>
      intro h
      rw [hrec] at h
      rcases h with h | h
      · exact ih (hfac _ h)
      · exact absurd h (ne_xs (hQ n))
  exact claim m (Or.inl hm)

/-! ### Reflections of order five -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- **The fixed pair.** Two reflections with eigenvalue `ζ`, `Re ζ = (√5 - 1)/4`, and roots
`a, b` with `|⟪a, b⟫|² = (5 - √5)/10` and `|⟪J a, b⟫|² = √5/5` cannot lie in a finite group of
unitary maps commuting with `J`. Conjugating first by `q²` (eigenvalue `ζ²`) and then by `p`, the
second coordinate becomes `(7√5 - 15)/10` on the angle `c*`; from there it never returns to the
fixed point (`eq_of_isQ5`), contradicting finiteness (`ycoord`). -/
theorem false_of_fixedPair {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = (s - 1) / 4)
    (him : ζ.im ^ 2 = (5 + s) / 8) (hx : ‖⟪a, b⟫_ℂ‖ ^ 2 = (5 - s) / 10)
    (hy : ‖⟪J a, b⟫_ℂ‖ ^ 2 = s / 5) : False := by
  have hs := s_sq
  have hs2 := two_lt_s
  have hs3 := s_lt
  have ha := hpa.1
  set q2 := q * q
  have hq2 : q2 ∈ G := G.mul_mem hq hq
  have hq2b : IsQRoot J q2 b (ζ * ζ) := by
    rw [show (⇑q2 : V → V) = q ∘ q from LinearIsometryEquiv.coe_mul q q]; exact hqb.comp hqb
  have hξre : (ζ * ζ).re = -(1 + s) / 4 := by
    rw [Complex.mul_re, ← sq, ← sq, him, hζ]; linear_combination (1 / 16 : ℝ) * hs
  have hξim : (ζ * ζ).im ^ 2 = (5 - s) / 8 := by
    rw [Complex.mul_im, show ζ.re * ζ.im + ζ.im * ζ.re = 2 * ζ.re * ζ.im by ring, mul_pow,
      mul_pow, him, hζ]
    linear_combination ((1 : ℝ) / 32 * s + 3 / 32) * hs
  have hpJ := hGJ p hp
  have hq2J := hGJ q2 hq2
  set R := conjRoot p q2 a b
  set X : ℕ → ℝ := fun n => ‖⟪a, R n⟫_ℂ‖ ^ 2
  set Y : ℕ → ℝ := fun n => ‖⟪J a, R n⟫_ℂ‖ ^ 2
  have hrec := coordSeq hpa hq2b hpJ hq2J
  have hX0 : ∀ n, 0 ≤ X n := fun n => by positivity
  have hY0 : ∀ n, 0 ≤ Y n := fun n => by positivity
  have hR1 : ∀ n, ‖R n‖ = 1 := fun n => (isQRoot_conjSeq hpa hq2b hpJ hq2J n).1
  have hc1 : ∀ n, X n + Y n ≤ 1 := fun n => qangle_le_one ha (hR1 n)
  -- the first step, with eigenvalue `ζ²`
  have hX1 : X 1 = (5 - 2 * s) / 5 := by
    have h := (hrec 0).1
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hξre, hξim] at h
    change X 1 = (1 + (-(1 + s) / 4 - 1) * (X 0 + Y 0)) ^ 2 + (5 - s) / 8 * (X 0 - Y 0) ^ 2 at h
    rw [h, show X 0 = (5 - s) / 10 from hx, show Y 0 = s / 5 from hy]
    linear_combination ((1 : ℝ) / 1600 * s ^ 2 + 1 / 800 * s + 9 / 64) * hs
  have hY1 : Y 1 = (3 * s - 5) / 10 := by
    have h := (hrec 0).2
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hξim] at h
    change Y 1 = 4 * ((5 - s) / 8) * X 0 * Y 0 at h
    rw [h, show X 0 = (5 - s) / 10 from hx, show Y 0 = s / 5 from hy]
    linear_combination ((1 : ℝ) / 100 * s - 1 / 10) * hs
  -- the later steps, with eigenvalue `ζ`
  have hXrec : ∀ n, 1 ≤ n →
      X (n + 1) = (1 + (ζ.re - 1) * (X n + Y n)) ^ 2 + ζ.im ^ 2 * (X n - Y n) ^ 2 := by
    intro n hn
    have h := (hrec n).1
    rwa [ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at h
  have hYrec : ∀ n, 1 ≤ n → Y (n + 1) = 4 * ζ.im ^ 2 * X n * Y n := by
    intro n hn
    have h := (hrec n).2
    rwa [ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at h
  have hcrec : ∀ n, 1 ≤ n → X (n + 1) + Y (n + 1) =
      1 - (5 - s) / 2 * (X n + Y n) * (1 - (X n + Y n)) := by
    intro n hn
    rw [hXrec n hn, hYrec n hn, hζ, him]
    linear_combination ((1 : ℝ) / 16 * X n ^ 2 + 1 / 8 * X n * Y n + 1 / 16 * Y n ^ 2) * hs
  have hc2 : ∀ n, 2 ≤ n → X n + Y n = cs := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [hcrec 1 le_rfl, hX1, hY1]
      linear_combination (-(1 : ℝ) / 200 * s + 1 / 40) * hs
    | succ n hn ih =>
      rw [hcrec n (by omega), ih]
      linear_combination (-(1 : ℝ) / 200 * s + 1 / 40) * hs
  -- the second coordinate from `n = 2` on
  set Z : ℕ → ℝ := fun m => Y (m + 2)
  have hZrec : ∀ m, Z (m + 1) = (5 + s) / 2 * (cs - Z m) * Z m := fun m => by
    simp only [Z]
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, hYrec (m + 2) (by omega), him,
      show X (m + 2) = cs - Y (m + 2) by linarith [hc2 (m + 2) (by omega)]]
    ring
  have hZ0 : ∀ m, 0 ≤ Z m := fun m => hY0 _
  obtain ⟨N, M, hNM, hper⟩ := exists_conjRoot_periodic hp hq2 a b
  have hZper : ∀ j, Z (N + 1 + j) = Z (M + 1 + j) := fun j => by
    have := hper (j + 2)
    simp only [Z, Y]
    rw [show N + 1 + j + 2 = N + 1 + (j + 2) by omega,
      show M + 1 + j + 2 = M + 1 + (j + 2) by omega]
    exact congrArg (fun v => ‖⟪J a, v⟫_ℂ‖ ^ 2) this
  have hZ00 : Z 0 = (7 * s - 15) / 10 := by
    simp only [Z]
    rw [hYrec 1 le_rfl, hX1, hY1, him]
    linear_combination (-(3 : ℝ) / 50 * s - 1 / 20) * hs
  rcases ycoord Z hZ0 hZrec hNM hZper with h | h | ⟨m, hm⟩
  · rw [hZ00] at h; nlinarith
  · rw [hZ00] at h; simp only [cs] at h; nlinarith
  · rcases eq_of_isQ5 Z hZrec ⟨-3 / 2, 7 / 10, by rw [hZ00]; push_cast; ring⟩ hm with h | h
    · rw [hZ00] at h; nlinarith
    · rw [hZ00] at h; nlinarith

/-- **Pairs of roots of order five in any dimension.** Two reflections `p, q` in a finite group
`G` with eigenvalue `ζ`, `Re ζ = (√5 - 1)/4`, and roots `a, b` at an angle `c ∉ {0, 1}` form a
complex pair: `|⟪a, b⟫|² |⟪J a, b⟫|² = 0`.

Along the iterated conjugation the pair becomes complex (`angle_eq`, `ycoord`; the fixed pair is
excluded by `false_of_fixedPair`). Going back, a preimage of a complex pair is complex: if
`y' = 4 (Im ζ)² x y = 0` this is clear, and `x' = 0` would force
`c = 1/(1 - Re ζ) = 4/(5 - √5) > 1`. -/
theorem pair_weak {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = (s - 1) / 4)
    (hc0 : qangle J a b ≠ 0) (hc1 : qangle J a b ≠ 1) :
    ‖⟪a, b⟫_ℂ‖ ^ 2 * ‖⟪J a, b⟫_ℂ‖ ^ 2 = 0 := by
  have hs := s_sq
  have hs2 := two_lt_s
  have ha := hpa.1
  have hpJ := hGJ p hp
  have hqJ := hGJ q hq
  have him : ζ.im ^ 2 = (5 + s) / 8 := by
    have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have := Complex.sq_norm ζ; rw [hpa.2.1, Complex.normSq_apply] at this; nlinarith
    rw [hζ] at h1
    linear_combination h1 + (-(1 : ℝ) / 16) * hs
  have hite : ∀ n, (if n = 0 then ζ else ζ) = ζ := fun n => by split_ifs <;> rfl
  have hR : ∀ n, IsQRoot J (conjSeq p q n) (conjRoot p q a b n) ζ := fun n => by
    have := isQRoot_conjSeq hpa hqb hpJ hqJ n; rwa [hite] at this
  set R := conjRoot p q a b
  set X : ℕ → ℝ := fun n => ‖⟪a, R n⟫_ℂ‖ ^ 2
  set Y : ℕ → ℝ := fun n => ‖⟪J a, R n⟫_ℂ‖ ^ 2
  have hXrec : ∀ n,
      X (n + 1) = (1 + (ζ.re - 1) * (X n + Y n)) ^ 2 + ζ.im ^ 2 * (X n - Y n) ^ 2 := fun n => by
    have h := (coordSeq hpa hqb hpJ hqJ n).1; rwa [hite] at h
  have hYrec : ∀ n, Y (n + 1) = 4 * ζ.im ^ 2 * X n * Y n := fun n => by
    have h := (coordSeq hpa hqb hpJ hqJ n).2; rwa [hite] at h
  have hX0 : ∀ n, 0 ≤ X n := fun n => by positivity
  have hY0 : ∀ n, 0 ≤ Y n := fun n => by positivity
  have hc1' : ∀ n, X n + Y n ≤ 1 := fun n => qangle_le_one ha (hR n).1
  obtain ⟨N, M, hNM, hper⟩ := exists_conjRoot_periodic hp hq a b
  have hcrec : ∀ n, X (n + 1) + Y (n + 1) =
      1 - (5 - s) / 2 * (X n + Y n) * (1 - (X n + Y n)) := fun n => by
    rw [hXrec, hYrec, hζ, him]
    linear_combination ((1 : ℝ) / 16 * X n ^ 2 + 1 / 8 * X n * Y n + 1 / 16 * Y n ^ 2) * hs
  have hc := angle_eq (fun n => X n + Y n) (fun n => add_nonneg (hX0 n) (hY0 n)) hc1' hcrec hNM
    (fun j => by
      have := hper j
      exact congrArg (fun v => ‖⟪a, v⟫_ℂ‖ ^ 2 + ‖⟪J a, v⟫_ℂ‖ ^ 2) this) hc0 hc1
  -- going back: preimages of complex pairs are complex
  have hpull : ∀ n, X (n + 1) * Y (n + 1) = 0 → X n * Y n = 0 := by
    intro n h
    rcases mul_eq_zero.mp h with h | h
    · exfalso
      rw [hXrec, hζ, him] at h
      have hi : 0 < (5 + s) / 8 := by linarith
      have e1 : 1 + ((s - 1) / 4 - 1) * (X n + Y n) = 0 := by
        nlinarith [sq_nonneg (1 + ((s - 1) / 4 - 1) * (X n + Y n)), sq_nonneg (X n - Y n),
          mul_nonneg hi.le (sq_nonneg (X n - Y n))]
      nlinarith [hc1' n, hX0 n, hY0 n]
    · rw [hYrec, him] at h
      have hi : 4 * ((5 + s) / 8) ≠ 0 := by positivity
      have : 4 * ((5 + s) / 8) * (X n * Y n) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hi
  -- going forward: some pair is complex
  set Z : ℕ → ℝ := fun m => Y (m + 1)
  have hZrec : ∀ m, Z (m + 1) = (5 + s) / 2 * (cs - Z m) * Z m := fun m => by
    simp only [Z]
    rw [hYrec (m + 1), him, show X (m + 1) = cs - Y (m + 1) by linarith [hc (m + 1) (by omega)]]
    ring
  have hZ0 : ∀ m, 0 ≤ Z m := fun m => hY0 _
  have hZper : ∀ j, Z (N + 1 + j) = Z (M + 1 + j) := fun j => by
    have := hper (j + 1)
    simp only [Z, Y]
    rw [show N + 1 + j + 1 = N + 1 + (j + 1) by omega,
      show M + 1 + j + 1 = M + 1 + (j + 1) by omega]
    exact congrArg (fun v => ‖⟪J a, v⟫_ℂ‖ ^ 2) this
  have hc11 := hc 1 le_rfl
  have h1 : X 1 * Y 1 = 0 := by
    rcases ycoord Z hZ0 hZrec hNM hZper with h | h | ⟨m, hm⟩
    · change Y 1 = 0 at h; rw [h, mul_zero]
    · change Y 1 = cs at h
      have : X 1 = 0 := by change X 1 + Y 1 = cs at hc11; linarith
      rw [this, zero_mul]
    · have hcm := hc (m + 1) (by omega)
      exact (false_of_fixedPair hGJ hp (conjSeq_mem hp hq (m + 1)) hpa (hR (m + 1)) hζ him
        (by change X (m + 1) = _; change Y (m + 1) = _ at hm; simp only [cs] at hcm; linarith)
        hm).elim
  exact hpull 0 h1

end OrderFive

end SymplecticReflectionGroup
