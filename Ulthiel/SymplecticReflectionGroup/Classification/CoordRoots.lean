/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordPhases
public import Ulthiel.SymplecticReflectionGroup.Classification.FrameArith

/-!
# Coordinate systems: roots

Further symmetries and constraints of a coordinate system `S ⊆ ℍᵏ`
(`SymplecticReflectionGroup.IsCoordSystem`). For a phase `u` and `l ≠ m`, the product of the
reflections in `(eₗ + u eₘ)/√2` and `(eₗ + eₘ)/√2` multiplies the `l`-th coordinate by `u`
and the `m`-th by `ū` on the right (`SymplecticReflectionGroup.IsCoordSystem.twist_mem`). A
root with two nonzero coordinates is a multiple of `(eₗ + u eₘ)/√2` for a phase `u`. For a root
`x` and a set `T` of indices, `1 - 2 ∑_{i ∈ T} |xᵢ|²` is the inner product of `x` with the root
obtained by changing the signs of the coordinates in `T`; so its square is an angle. For four
coordinates this forces all `|xᵢ|²` to be `1/4` if `x` has no zero coordinate.

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

variable {k : ℕ} {S : Set (Fin k → ℍ)}

theorem two_isq_mul_isq (x : ℍ) : 2 * (isq * x) * isq = x := by
  rw [isq_comm, ← mul_assoc, two_mul_isq_isq]

/-- A unit with real part `±1` is `±1`. -/
theorem eq_pm_one_of_re {u : ℍ} (hn : normSq u = 1) (hr : u.re = 1 ∨ u.re = -1) :
    u = 1 ∨ u = -1 := by
  rw [normSq_def'] at hn
  have h0 : u.imI = 0 ∧ u.imJ = 0 ∧ u.imK = 0 := by
    rcases hr with hr | hr <;> rw [hr] at hn <;>
      exact ⟨by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK],
        by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK],
        by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]⟩
  rcases hr with hr | hr
  · left; ext <;> simp [hr, h0.1, h0.2.1, h0.2.2]
  · right; ext <;> simp [hr, h0.1, h0.2.1, h0.2.2]

/-- Two units `u, v` with `Re (u v̄) = ±1` agree up to sign. -/
theorem eq_or_eq_neg_of_re {u v : ℍ} (hu : normSq u = 1) (hv : normSq v = 1)
    (h : (u * star v).re = 1 ∨ (u * star v).re = -1) : u = v ∨ u = -v := by
  have hn : normSq (u * star v) = 1 := by rw [map_mul, normSq_star, hu, hv, one_mul]
  have hvv : star v * v = 1 := by rw [star_mul_self, hv, coe_one]
  rcases eq_pm_one_of_re hn h with h1 | h1
  · left
    calc u = u * star v * v := by rw [mul_assoc, hvv, mul_one]
      _ = v := by rw [h1, one_mul]
  · right
    calc u = u * star v * v := by rw [mul_assoc, hvv, mul_one]
      _ = -v := by rw [h1, neg_one_mul]

variable (hS : IsCoordSystem k S)
include hS

omit hS in
/-- The reflection in `(eₗ + u eₘ)/√2` for a unit `u`. -/
theorem crefl_pv {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (hsu : star u * u = 1) (b : Fin k → ℍ) :
    (fun i => b i - 2 * cinner (pv l m u) b * pv l m u i) =
      fun i => if i = l then -(b m * star u) else if i = m then -(b l * u) else b i := by
  funext i
  rw [cinner_pv l m hlm]
  by_cases hil : i = l
  · subst hil
    simp only [pv, cbasis, ↓reduceIte, hlm, mul_one, mul_zero, add_zero]
    rw [two_isq_mul_isq]; noncomm_ring
  · by_cases him : i = m
    · subst him
      simp only [pv, cbasis, ↓reduceIte, hil, hlm.symm, mul_one, mul_zero, zero_add]
      rw [← mul_assoc, two_isq_mul_isq, add_mul, mul_assoc, hsu, mul_one]
      noncomm_ring
    · simp [pv, cbasis, hil, him]

/-- **Twists.** For a phase `u` and `l ≠ m`, multiplying the `l`-th coordinate by `u` and the
`m`-th by `ū` on the right maps roots to roots. -/
theorem IsCoordSystem.twist_mem {w : Fin k → ℍ} (hw : w ∈ S) {l m : Fin k} (hlm : l ≠ m)
    {u : ℍ} (hu : IsPhase S u) :
    (fun i => if i = l then w i * u else if i = m then w i * star u else w i) ∈ S := by
  have hn := hS.normSq_of_pv hlm (hu l m hlm)
  have hsu : star u * u = 1 := by rw [star_mul_self, hn, coe_one]
  have h1 := hS.refl_mem _ (hu l m hlm) _ hw
  rw [crefl_pv hlm hsu] at h1
  have h2 := hS.refl_mem _ (hS.pv_mem_one hlm) _ h1
  rw [crefl_pv hlm (by rw [star_one, one_mul])] at h2
  convert h2 using 1
  funext i
  by_cases hil : i = l
  · subst hil; simp [hlm.symm]
  · by_cases him : i = m
    · subst him; simp [hil]
    · simp [hil, him]

/-- **Roots with two nonzero coordinates.** A root `w` with `|wₗ|² = |wₘ|² = 1/2` and all other
coordinates zero is a multiple of `(eₗ + u eₘ)/√2` with the phase `u = 2 w̄ₗ wₘ`. -/
theorem IsCoordSystem.isPhase_of_pair {w : Fin k → ℍ} (hw : w ∈ S) {l m : Fin k} (hlm : l ≠ m)
    (hl : normSq (w l) = 1 / 2) (hrest : ∀ i, i ≠ l → i ≠ m → w i = 0) :
    IsPhase S (2 * star (w l) * w m) := by
  refine hS.isPhase_of_mem hlm ?_
  have hq : normSq (2 * isq * star (w l)) = 1 := by
    rw [map_mul, map_mul, normSq_star, hl, normSq_isq, two_coe, normSq_coe]; norm_num
  have h := hS.smul_mem _ hw _ hq
  convert h using 1
  funext i
  have hll : star (w l) * w l = ((1 / 2 : ℝ) : ℍ) := by rw [star_mul_self, hl]
  by_cases hil : i = l
  · subst hil
    simp only [pv, cbasis, ↓reduceIte, hlm, mul_one, mul_zero, add_zero]
    rw [mul_assoc, hll, two_coe, isq, ← coe_mul, ← coe_mul]; congr 1; ring
  · by_cases him : i = m
    · subst him
      simp only [pv, cbasis, ↓reduceIte, hil, mul_one, mul_zero, zero_add]
      rw [← mul_assoc, ← mul_assoc, isq_comm 2]
    · simp [pv, cbasis, hil, him, hrest i hil him]

/-! ### Partial sums of squared norms -/

/-- Changing the signs of the coordinates in `T`. -/
theorem IsCoordSystem.flip_mem {w : Fin k → ℍ} (hw : w ∈ S) (T : Finset (Fin k)) :
    (fun i => if i ∈ T then -w i else w i) ∈ S := by
  induction T using Finset.induction_on with
  | empty => simpa using hw
  | insert j T hj ih =>
    convert hS.neg_mem ih j using 1
    funext i
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]

omit hS in
theorem cinner_flip (w : Fin k → ℍ) (T : Finset (Fin k)) :
    cinner w (fun i => if i ∈ T then -w i else w i) =
      ((∑ i, normSq (w i) - 2 * ∑ i ∈ T, normSq (w i) : ℝ) : ℍ) := by
  simp only [cinner]
  have : ∀ i, (if i ∈ T then -w i else w i) * star (w i) =
      ((normSq (w i) - 2 * (if i ∈ T then normSq (w i) else 0) : ℝ) : ℍ) := fun i => by
    split_ifs with h
    · rw [neg_mul, self_mul_star, show normSq (w i) - 2 * normSq (w i) = -normSq (w i) by ring,
        coe_neg]
    · rw [self_mul_star, mul_zero, sub_zero]
  simp only [this, ← coe_finset_sum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]

/-- **Partial sums.** For a root `w` and a set `T` of indices, `(1 - 2 ∑_{i ∈ T} |wᵢ|²)²` is an
angle. -/
theorem IsCoordSystem.isAngle_partial {w : Fin k → ℍ} (hw : w ∈ S) (T : Finset (Fin k)) :
    IsAngle ((1 - 2 * ∑ i ∈ T, normSq (w i)) ^ 2) := by
  have := hS.angle _ hw _ (hS.flip_mem hw T)
  rwa [cinner_flip, normSq_coe, hS.norm_eq w hw] at this

/-- **The diagonal constraint.** If `|wₗ|² = |wₘ|² = 1/4` and `u` is a phase, the angle between
`w` and `(eₗ ± u eₘ)/√2` is `1/4 ± Re (wₗ u w̄ₘ)`, so `Re (wₗ u w̄ₘ) ∈ {0, ±1/4}`. -/
theorem IsCoordSystem.diag_re {w : Fin k → ℍ} (hw : w ∈ S) {l m : Fin k} (hlm : l ≠ m)
    (hl : normSq (w l) = 1 / 4) (hm : normSq (w m) = 1 / 4) {u : ℍ} (hu : IsPhase S u) :
    (w l * u * star (w m)).re = 0 ∨ (w l * u * star (w m)).re = 1 / 4 ∨
      (w l * u * star (w m)).re = -1 / 4 := by
  have key : ∀ v, IsPhase S v → IsAngle (1 / 4 + (w l * v * star (w m)).re) := fun v hv => by
    have hvn := hS.normSq_of_pv hlm (hv l m hlm)
    have := hS.angle _ (hv l m hlm) _ hw
    rw [cinner_pv l m hlm, map_mul, normSq_isq, normSq_add, map_mul, normSq_star, hl, hm, hvn,
      star_mul, star_star, ← mul_assoc] at this
    convert this using 1; ring
  have h2 := key (-u) (hS.isPhase_neg hu)
  rw [mul_neg, neg_mul, Quaternion.re_neg, ← sub_eq_add_neg] at h2
  exact quarter_pm_cases (key u hu) h2

/-- Permuting the coordinates of a root gives a root. -/
theorem IsCoordSystem.perm_mem {w : Fin k → ℍ} (hw : w ∈ S) (σ : Equiv.Perm (Fin k)) :
    (fun i => w (σ i)) ∈ S := by
  induction σ using Equiv.Perm.swap_induction_on generalizing w with
  | one => simpa using hw
  | swap_mul f x y _ ih =>
    exact ih (w := fun j => w (Equiv.swap x y j)) (hS.swap_mem hw x y)

/-- **Roots with four nonzero coordinates.** For `k = 4`, a root without zero coordinates has
`|wᵢ|² = 1/4` for all `i`. -/
theorem IsCoordSystem.quarter_of_ne_zero (hk : k = 4) {w : Fin k → ℍ} (hw : w ∈ S)
    (hne : ∀ i, w i ≠ 0) (i : Fin k) : normSq (w i) = 1 / 4 := by
  subst hk
  have hpos : ∀ j, 0 < normSq (w j) := fun j =>
    lt_of_le_of_ne normSq_nonneg fun h => hne j (normSq_eq_zero.mp h.symm)
  have hA : ∀ j, IsAngle (normSq (w j)) := fun j => by
    have := hS.angle _ (hS.basis_mem j) _ hw
    rwa [cinner_cbasis] at this
  have hsum := hS.norm_eq w hw
  rw [Fin.sum_univ_four] at hsum
  have hp : ∀ a b : Fin 4, a ≠ b →
      IsAngle ((1 - 2 * (normSq (w a) + normSq (w b))) ^ 2) := fun a b hab => by
    have := hS.isAngle_partial hw {a, b}
    rwa [Finset.sum_pair hab] at this
  have ht : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      IsAngle ((1 - 2 * (normSq (w a) + normSq (w b) + normSq (w c))) ^ 2) := by
    intro a b c hab hac hbc
    have := hS.isAngle_partial hw {a, b, c}
    rwa [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc] at this
  have hlt : ∀ j, normSq (w j) < 1 := fun j => by
    fin_cases j <;> simp <;> linarith [hpos 0, hpos 1, hpos 2, hpos 3]
  rcases triple_cases (hA 0) (hA 1) (hA 2) (hpos 0) (hpos 1) (hpos 2) (hlt 0) (hlt 1) (hlt 2)
      (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 1 2 (by decide))
      (ht 0 1 2 (by decide) (by decide) (by decide)) (by linarith [hpos 3])
      with h | ⟨h0, h1, h2⟩
  · linarith [hpos 3]
  rcases triple_cases (hA 1) (hA 2) (hA 3) (hpos 1) (hpos 2) (hpos 3) (hlt 1) (hlt 2) (hlt 3)
      (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide))
      (ht 1 2 3 (by decide) (by decide) (by decide)) (by linarith [hpos 0])
      with h | ⟨-, -, h3⟩
  · linarith
  · fin_cases i <;> assumption

end SymplecticReflectionGroup
