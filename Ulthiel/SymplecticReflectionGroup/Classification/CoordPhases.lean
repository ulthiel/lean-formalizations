/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.FrameCoords

/-!
# Coordinate systems: the phase group

Let `S ⊆ ℍᵏ` be a coordinate system (`SymplecticReflectionGroup.IsCoordSystem`). This file
collects its elementary symmetries and introduces its phases. The reflection in `eₗ` changes the
sign of the `l`-th coordinate, and the reflection in `(eₗ - eₘ)/√2` exchanges the coordinates `l`
and `m`; so `S` is stable under signed permutations of the coordinates.

A *phase* is a unit `u` with `(eₗ + u eₘ)/√2 ∈ S`; by the symmetries this does not depend on
the pair `l ≠ m`. The phases form a group `P` (for `k ≥ 3`), and `Re (u v̄) ∈ {0, ±1}` for
phases `u, v`, because both `(eₗ ± v eₘ)/√2` are roots and the angle between `(eₗ + u eₘ)/√2`
and `(eₗ ± v eₘ)/√2` is `(1 ± Re (u v̄))/2`.

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

variable {k : ℕ} {S : Set (Fin k → ℍ)}

/-- The vector `(eₗ + u eₘ)/√2`. -/
noncomputable def pv (l m : Fin k) (u : ℍ) : Fin k → ℍ :=
  fun j => isq * cbasis l j + isq * u * cbasis m j

theorem two_coe : (2 : ℍ) = ((2 : ℝ) : ℍ) := by norm_cast

theorem coe_eq_smul_one (r : ℝ) : (r : ℍ) = r • (1 : ℍ) := by
  rw [← coe_mul_eq_smul, mul_one]

theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Moves the real scalars `isq` and `2` out of products. -/
macro "qnorm" : tactic => `(tactic| simp only [isq, two_coe, Quaternion.coe_mul_eq_smul,
  Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_smul_comm, smul_smul, zero_add, add_zero,
  zero_sub, sub_zero, smul_neg, neg_mul, mul_neg, neg_neg, mul_zero, zero_mul, smul_zero, mul_one,
  one_mul, smul_add, smul_sub])

theorem two_mul_isq_isq (x : ℍ) : 2 * x * isq * isq = x := by
  calc 2 * x * isq * isq = 2 * (x * (isq * isq)) := by noncomm_ring
    _ = 2 * ((isq * isq) * x) := by rw [isq_mul_isq, Quaternion.coe_commutes]
    _ = x := by rw [← mul_assoc, two_isq_isq, one_mul]

theorem cinner_cbasis (l : Fin k) (b : Fin k → ℍ) : cinner (cbasis l) b = b l := by
  simp only [cinner, cbasis]
  rw [Finset.sum_eq_single l (fun j _ hj => by rw [ite_eq_right hj, star_zero, mul_zero])
    (by simp), ite_eq_left rfl, star_one, mul_one]

theorem cinner_pv (l m : Fin k) (hlm : l ≠ m) (u : ℍ) (b : Fin k → ℍ) :
    cinner (pv l m u) b = isq * (b l + b m * star u) := by
  simp only [cinner, pv, cbasis, star_add, star_mul, star_isq]
  rw [Finset.sum_eq_add_of_mem l m (Finset.mem_univ _) (Finset.mem_univ _) hlm]
  · simp only [hlm, hlm.symm, ↓reduceIte, star_one, star_zero, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul]
    rw [isq_comm (b l + _)]
    noncomm_ring
  · intro j _ hj
    rw [ite_eq_right hj.1, ite_eq_right hj.2]
    simp

variable (hS : IsCoordSystem k S)
include hS

/-- Changing the sign of one coordinate. -/
theorem IsCoordSystem.neg_mem {w : Fin k → ℍ} (hw : w ∈ S) (l : Fin k) :
    (fun i => if i = l then -w i else w i) ∈ S := by
  have h := hS.refl_mem _ (hS.basis_mem l) _ hw
  convert h using 1
  funext i
  rw [cinner_cbasis]
  by_cases hi : i = l
  · subst hi; simp only [cbasis, ↓reduceIte]; noncomm_ring
  · simp [cbasis, hi]

theorem IsCoordSystem.pv_mem_one {l m : Fin k} (hlm : l ≠ m) : pv l m 1 ∈ S := by
  convert hS.plus_mem l m hlm using 1
  funext j; simp only [pv, mul_one, mul_add]

theorem IsCoordSystem.pv_mem_neg_one {l m : Fin k} (hlm : l ≠ m) : pv l m (-1) ∈ S := by
  convert hS.neg_mem (hS.pv_mem_one hlm) m using 1
  funext j
  by_cases hj : j = m
  · subst hj; simp [pv, cbasis, hlm.symm]
  · simp [pv, cbasis, hj]

/-- Exchanging two coordinates. -/
theorem IsCoordSystem.swap_mem {w : Fin k → ℍ} (hw : w ∈ S) (l m : Fin k) :
    (fun i => w (Equiv.swap l m i)) ∈ S := by
  rcases eq_or_ne l m with rfl | hlm
  · simpa using hw
  have h := hS.refl_mem _ (hS.pv_mem_neg_one hlm) _ hw
  convert h using 1
  funext i
  have hc : 2 * cinner (pv l m (-1)) w * isq = w l - w m := by
    rw [cinner_pv l m hlm, star_neg, star_one, mul_neg_one, ← sub_eq_add_neg, isq_comm,
      ← mul_assoc, two_mul_isq_isq]
  by_cases hil : i = l
  · subst hil
    simp only [Equiv.swap_apply_left, pv, cbasis, ↓reduceIte, hlm, mul_one, mul_zero, add_zero]
    rw [hc]; noncomm_ring
  · by_cases him : i = m
    · subst him
      simp only [Equiv.swap_apply_right, pv, cbasis, ↓reduceIte, hil, mul_one, mul_zero, zero_add]
      rw [mul_neg_one, mul_neg, hc]; noncomm_ring
    · simp [Equiv.swap_apply_of_ne_of_ne hil him, pv, cbasis, hil, him]

omit hS in
/-- If `(1 + t)/2` and `(1 - t)/2` are angles, then `t ∈ {0, ±1}`. -/
theorem half_pm_cases {t : ℝ} (h1 : IsAngle ((1 + t) / 2)) (h2 : IsAngle ((1 - t) / 2)) :
    t = 0 ∨ t = 1 ∨ t = -1 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases h1 with h | h | h | h | h | h <;>
  rcases isAngle_cases h2 with h' | h' | h' | h' | h' | h' <;>
  first
  | (left; linarith) | (right; left; linarith) | (right; right; linarith)

omit hS in
theorem normSq_isq_isq_add (w : ℍ) (hw : normSq w = 1) :
    normSq (isq * (isq + isq * w)) = (1 + w.re) / 2 := by
  have e : isq * (isq + isq * w) = ((1 / 2 : ℝ) : ℍ) * (1 + w) := by
    rw [mul_add, ← mul_assoc, isq_mul_isq, mul_add, mul_one]
  rw [e, map_mul, normSq_coe, normSq_add, hw, one_mul, Quaternion.re_star, map_one]
  ring

omit hS in
theorem pv_swap (l m a b : Fin k) (u : ℍ) :
    (fun i => pv l m u (Equiv.swap a b i)) = pv (Equiv.swap a b l) (Equiv.swap a b m) u := by
  funext j; simp only [pv, cbasis, Equiv.swap_apply_eq_iff]

theorem IsCoordSystem.normSq_of_pv {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (h : pv l m u ∈ S) :
    normSq u = 1 := by
  have := hS.norm_eq _ h
  rw [Finset.sum_eq_add_of_mem l m (Finset.mem_univ _) (Finset.mem_univ _) hlm
    (fun j _ hj => by simp [pv, cbasis, hj.1, hj.2])] at this
  simp only [pv, cbasis, hlm, hlm.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    map_mul, normSq_isq] at this
  linarith

/-! ### Phases -/

/-- A *phase* of `S`: a unit `u` with `(eₗ + u eₘ)/√2 ∈ S` for all `l ≠ m`. -/
def IsPhase (S : Set (Fin k → ℍ)) (u : ℍ) : Prop := ∀ l m : Fin k, l ≠ m → pv l m u ∈ S

/-- A phase for one pair is a phase for all pairs. -/
theorem IsCoordSystem.isPhase_of_mem {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (h : pv l m u ∈ S) :
    IsPhase S u := by
  intro l' m' hlm'
  have h1 := hS.swap_mem h l l'
  rw [pv_swap, Equiv.swap_apply_left] at h1
  have hm1 : l' ≠ Equiv.swap l l' m := fun h' => hlm (by
    have := (Equiv.swap_apply_eq_iff.mp h'.symm)
    rw [Equiv.swap_apply_right] at this
    exact this.symm)
  have h2 := hS.swap_mem h1 (Equiv.swap l l' m) m'
  rwa [pv_swap, Equiv.swap_apply_of_ne_of_ne hm1 hlm', Equiv.swap_apply_left] at h2

theorem IsCoordSystem.isPhase_one : IsPhase S 1 := fun _ _ hlm => hS.pv_mem_one hlm

theorem IsCoordSystem.isPhase_neg {u : ℍ} (hu : IsPhase S u) : IsPhase S (-u) := by
  intro l m hlm
  convert hS.neg_mem (hu l m hlm) m using 1
  funext j
  by_cases hj : j = m
  · subst hj; simp [pv, cbasis, hlm.symm]
  · simp [pv, cbasis, hj]

theorem IsCoordSystem.isPhase_star {u : ℍ} (hu : IsPhase S u) : IsPhase S (star u) := by
  intro l m hlm
  have hn := hS.normSq_of_pv hlm (hu l m hlm)
  have h0 := hS.swap_mem (hu l m hlm) l m
  rw [pv_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0
  have h := hS.smul_mem _ h0 (star u) (by rw [normSq_star, hn])
  convert h using 1
  funext j
  have hsu : star u * u = 1 := by rw [star_mul_self, hn, coe_one]
  by_cases hjl : j = l
  · subst hjl
    simp only [pv, cbasis, ↓reduceIte, hlm, mul_one, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← isq_comm, mul_assoc, hsu, mul_one]
  · by_cases hjm : j = m
    · subst hjm
      simp only [pv, cbasis, ↓reduceIte, hjl, mul_one, mul_zero, add_zero, zero_add]
      rw [isq_comm]
    · simp [pv, cbasis, hjl, hjm]

/-- **Real parts of quotients of phases.** For phases `u, v` the angle between
`(eₗ + u eₘ)/√2` and `(eₗ ± v eₘ)/√2` is `(1 ± Re (u v̄))/2`, so `Re (u v̄) ∈ {0, ±1}`. -/
theorem IsCoordSystem.re_cases {l m : Fin k} (hlm : l ≠ m) {u v : ℍ} (hu : IsPhase S u)
    (hv : IsPhase S v) : (u * star v).re = 0 ∨ (u * star v).re = 1 ∨ (u * star v).re = -1 := by
  have hn : ∀ w, IsPhase S w → normSq (u * star w) = 1 := fun w hw => by
    rw [map_mul, normSq_star, hS.normSq_of_pv hlm (hu l m hlm), hS.normSq_of_pv hlm (hw l m hlm),
      one_mul]
  have key : ∀ w, IsPhase S w → IsAngle ((1 + (u * star w).re) / 2) := fun w hw => by
    have := hS.angle _ (hw l m hlm) _ (hu l m hlm)
    rw [cinner_pv l m hlm] at this
    simp only [pv, cbasis, ↓reduceIte, hlm, hlm.symm, mul_one, mul_zero, add_zero, zero_add]
      at this
    rwa [mul_assoc isq u, normSq_isq_isq_add _ (hn w hw)] at this
  have h1 := key v hv
  have h2 := key (-v) (hS.isPhase_neg hv)
  rw [star_neg, mul_neg, Quaternion.re_neg, ← sub_eq_add_neg] at h2
  exact half_pm_cases h1 h2

/-- **Products of phases.** If `k ≥ 3`, the reflection in `(eₗ + u eₘ)/√2` maps
`(eₘ + v eₙ)/√2` to `-ū (eₗ - u v eₙ)/√2`. -/
theorem IsCoordSystem.isPhase_mul {l m n : Fin k} (hlm : l ≠ m) (hln : l ≠ n) (hmn : m ≠ n)
    {u v : ℍ} (hu : IsPhase S u) (hv : IsPhase S v) : IsPhase S (u * v) := by
  have hn := hS.normSq_of_pv hlm (hu l m hlm)
  have hus : u * star u = 1 := by rw [self_mul_star, hn, coe_one]
  have h := hS.smul_mem _ (hS.refl_mem _ (hu l m hlm) _ (hv m n hmn)) (-u)
    (by rw [normSq_neg, hn])
  rw [cinner_pv l m hlm] at h
  have hsu : star u * u = 1 := by rw [star_mul_self, hn, coe_one]
  have h' : pv l n (-(u * v)) ∈ S := by
    convert h using 1
    funext j
    by_cases hjl : j = l
    · subst hjl
      simp only [pv, cbasis, ↓reduceIte, hlm, hln, hlm.symm, hmn, hln.symm, hmn.symm, mul_one,
        mul_zero, add_zero, zero_add, zero_sub]
      qnorm
      rw [mul_assoc, hus, coe_eq_smul_one (Real.sqrt 2)⁻¹]
      congr 1
      linear_combination (-2 * (Real.sqrt 2)⁻¹) * inv_sqrt_two_sq
    · by_cases hjm : j = m
      · subst hjm
        simp only [pv, cbasis, ↓reduceIte, hjl, hlm, hln, hlm.symm, hmn, hln.symm, hmn.symm,
          mul_one, mul_zero, add_zero, zero_add]
        qnorm
        rw [hsu, coe_eq_smul_one (Real.sqrt 2)⁻¹, ← sub_smul,
          show (Real.sqrt 2)⁻¹ - (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2) = 0 by
            linear_combination (-2 * (Real.sqrt 2)⁻¹) * inv_sqrt_two_sq]
        simp
      · by_cases hjn : j = n
        · subst hjn
          simp only [pv, cbasis, ↓reduceIte, hjl, hjm, hlm, hln, hlm.symm, hmn, hln.symm,
            hmn.symm, mul_one, mul_zero, add_zero, zero_add, sub_zero]
          qnorm
        · simp [pv, cbasis, hjl, hjm, hjn]
  exact neg_neg (u * v) ▸ hS.isPhase_neg (hS.isPhase_of_mem hln h')

theorem IsCoordSystem.smul_mem_iff {w : Fin k → ℍ} {q : ℍ} (hq : normSq q = 1) :
    (fun i => q * w i) ∈ S ↔ w ∈ S := by
  refine ⟨fun h => ?_, fun h => hS.smul_mem _ h q hq⟩
  have := hS.smul_mem _ h (star q) (by rw [normSq_star, hq])
  simp only [← mul_assoc, star_mul_self, hq, coe_one, one_mul] at this
  exact this

/-! ### Change of frame -/

/-- The coordinate vectors with respect to the frame `d̄ᵢ fᵢ`: `w` lies in `rmulSet S d` if
`(wᵢ dᵢ)ᵢ ∈ S`. -/
def rmulSet (S : Set (Fin k → ℍ)) (d : Fin k → ℍ) : Set (Fin k → ℍ) :=
  {w | (fun i => w i * d i) ∈ S}

omit hS in
theorem cinner_rmul {d : Fin k → ℍ} (hd : ∀ i, normSq (d i) = 1) (a b : Fin k → ℍ) :
    cinner (fun i => a i * d i) (fun i => b i * d i) = cinner a b := by
  simp only [cinner, star_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← mul_assoc (d i), self_mul_star, hd, coe_one, one_mul]

theorem IsCoordSystem.pv_mem_rmul_iff {d : Fin k → ℍ} (hd : ∀ i, normSq (d i) = 1) {l m : Fin k}
    (hlm : l ≠ m) (u : ℍ) : pv l m u ∈ rmulSet S d ↔ pv l m (star (d l) * u * d m) ∈ S := by
  have hdl : d l * star (d l) = 1 := by rw [self_mul_star, hd, coe_one]
  have e : (fun i => pv l m u i * d i) = fun i => d l * pv l m (star (d l) * u * d m) i := by
    funext j
    by_cases hjl : j = l
    · subst hjl; simp [pv, cbasis, hlm, isq_comm]
    · by_cases hjm : j = m
      · subst hjm
        simp only [pv, cbasis, ↓reduceIte, hjl, mul_zero, zero_add, mul_one]
        rw [← mul_assoc, ← isq_comm, ← mul_assoc, ← mul_assoc, mul_assoc isq (d l), hdl, mul_one]
      · simp [pv, cbasis, hjl, hjm]
  change (fun i => pv l m u i * d i) ∈ S ↔ _
  rw [e, hS.smul_mem_iff (hd l)]

/-- **Change of frame.** Right multiplication of the coordinates by units `dᵢ` gives a
coordinate system, provided the quotients `d̄ₗ dₘ` are phases. -/
theorem IsCoordSystem.rmul {d : Fin k → ℍ} (hd : ∀ i, normSq (d i) = 1)
    (hP : ∀ l m, l ≠ m → IsPhase S (star (d l) * d m)) : IsCoordSystem k (rmulSet S d) := by
  have hds : ∀ i, d i * star (d i) = 1 := fun i => by rw [self_mul_star, hd, coe_one]
  have hback : ∀ w ∈ S, (fun i => w i * star (d i)) ∈ rmulSet S d := fun w hw => by
    change (fun i => w i * star (d i) * d i) ∈ S
    simpa only [mul_assoc, star_mul_self, hd, coe_one, mul_one] using hw
  refine ⟨(fun w hw => ?_), (fun w hw q hq => ?_), (fun a ha b hb => ?_),
    (fun a ha b hb => ?_), (fun i => ?_), (fun l m hlm => ?_), ?_, (fun w hw => ?_), ?_⟩
  · have := hS.norm_eq _ hw
    simpa only [map_mul, hd, mul_one] using this
  · change (fun i => q * w i * d i) ∈ S
    simpa only [mul_assoc] using hS.smul_mem _ hw q hq
  · change (fun i => (b i - 2 * cinner a b * a i) * d i) ∈ S
    have := hS.refl_mem _ ha _ hb
    rw [cinner_rmul hd] at this
    simpa only [sub_mul, mul_assoc] using this
  · have := hS.angle _ ha _ hb
    rwa [cinner_rmul hd] at this
  · change (fun j => cbasis i j * d j) ∈ S
    have e : (fun j => cbasis i j * d j) = fun j => d i * cbasis i j := by
      funext j; by_cases hj : j = i
      · subst hj; simp [cbasis]
      · simp [cbasis, hj]
    rw [e]; exact hS.smul_mem _ (hS.basis_mem i) _ (hd i)
  · have := (hS.pv_mem_rmul_iff hd hlm 1).mpr (by rw [mul_one]; exact hP l m hlm l m hlm)
    convert this using 1
    funext j; simp only [pv, mul_one, mul_add]
  · rintro ⟨d', hd', hcx⟩
    apply hS.not_complex
    refine ⟨fun i => star (d i) * d' i, fun i => by rw [map_mul, normSq_star, hd, hd', one_mul],
      fun w hw => ?_⟩
    obtain ⟨q, hq, h⟩ := hcx _ (hback w hw)
    exact ⟨q, hq, fun i => by simpa only [mul_assoc] using h i⟩
  · have h := hS.support _ hw
    simp only [map_mul, hd, mul_one, mul_ne_zero_iff, ne_eq, mul_eq_zero, or_false] at h
    have hne : ∀ i, d i ≠ 0 := fun i h0 => by simpa [h0] using hd i
    simp only [hne, or_false] at h
    exact h
  · obtain ⟨w, hw, hne⟩ := hS.full_mem
    refine ⟨_, hback w hw, fun i => mul_ne_zero (hne i) fun h0 => ?_⟩
    have := hd i
    rw [star_eq_zero.mp h0, map_zero] at this
    exact zero_ne_one this

/-- The phases after a change of frame by a common unit `c` are the conjugates `c u c̄`. -/
theorem IsCoordSystem.isPhase_rmul_iff {c : ℍ} (hc : normSq c = 1) (hk : 2 ≤ k) (u : ℍ) :
    IsPhase (rmulSet S fun _ => c) u ↔ IsPhase S (star c * u * c) := by
  have hl : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  constructor
  · intro h
    exact hS.isPhase_of_mem hl ((hS.pv_mem_rmul_iff (fun _ => hc) hl u).mp (h _ _ hl))
  · intro h
    have hr := hS.rmul (d := fun _ => c) (fun _ => hc) fun l m hlm => by
      rw [star_mul_self, hc, coe_one]; exact hS.isPhase_one
    exact hr.isPhase_of_mem hl ((hS.pv_mem_rmul_iff (fun _ => hc) hl u).mpr (h _ _ hl))

omit hS in
theorem rmulSet_rmulSet (a b : Fin k → ℍ) :
    rmulSet (rmulSet S a) b = rmulSet S fun i => b i * a i := by
  ext w; simp only [rmulSet, Set.mem_ofPred_eq, mul_assoc]

/-! ### Normal form of the phase group -/

/-- The phase group `{±1}`. -/
def phC2 : Set ℍ := {1, -1}
/-- The phase group `{±1, ±i}`. -/
def phC4 : Set ℍ := {1, -1, qI, -qI}
/-- The phase group `{±1, ±i, ±j, ±k}`. -/
def phQ8 : Set ℍ := {1, -1, qI, -qI, qJ, -qJ, qK, -qK}

omit hS in
theorem star_conj_one_sub (a p : ℍ) (ha0 : a.re = 0) (hp0 : p.re = 0) (ha : normSq a = 1)
    (hp : normSq p = 1) :
    star (1 - a * p) * a * (1 - a * p) = ((2 - 2 * (a * p).re : ℝ) : ℍ) * p := by
  rw [normSq_def'] at ha hp
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨p0, p1, p2, p3⟩ := p
  simp only at ha0 hp0 ha hp
  subst ha0 hp0
  ext <;> simp
  · ring
  · linear_combination (a1*p1^2 - a1*p2^2 - a1*p3^2 + 2*a2*p1*p2 + 2*a3*p1*p3 + 2*p1) * ha
      + (-a1) * hp
  · linear_combination (2*a1*p1*p2 - a2*p1^2 + a2*p2^2 - a2*p3^2 + 2*a3*p2*p3 + 2*p2) * ha
      + (-a2) * hp
  · linear_combination (2*a1*p1*p3 + 2*a2*p2*p3 - a3*p1^2 - a3*p2^2 + a3*p3^2 + 2*p3) * ha
      + (-a3) * hp

omit hS in
/-- **Conjugating pure units.** For pure units `a, p` with `p ≠ -a` the unit
`c = (1 - a p)/|1 - a p|` satisfies `c̄ a c = p`. -/
theorem exists_conj {a p : ℍ} (ha0 : a.re = 0) (hp0 : p.re = 0) (ha : normSq a = 1)
    (hp : normSq p = 1) (hne : p ≠ -a) :
    ∃ r : ℝ, normSq ((r : ℍ) * (1 - a * p)) = 1 ∧ star ((r : ℍ) * (1 - a * p)) * a *
      ((r : ℍ) * (1 - a * p)) = p := by
  have hN : normSq (1 - a * p) = 2 - 2 * (a * p).re := by
    rw [sub_eq_add_neg, normSq_add, map_one, normSq_neg, map_mul, ha, hp, one_mul, one_mul,
      star_neg, Quaternion.re_neg, Quaternion.re_star]; ring
  have hpos : 0 < normSq (1 - a * p) := by
    refine lt_of_le_of_ne normSq_nonneg fun h => hne ?_
    have h1 : a * p = 1 := (sub_eq_zero.mp (normSq_eq_zero.mp h.symm)).symm
    have haa : a * a = -1 := by
      have : star a = -a := by
        ext <;> simp [ha0]
      rw [← neg_neg (a * a), ← neg_mul, ← this, star_mul_self, ha, coe_one]
    calc p = -(a * a) * p := by rw [haa, neg_neg, one_mul]
      _ = -a := by rw [neg_mul, mul_assoc, h1, mul_one]
  set N := normSq (1 - a * p)
  refine ⟨(Real.sqrt N)⁻¹, ?_, ?_⟩
  · rw [map_mul, normSq_coe, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · have e : star (((Real.sqrt N)⁻¹ : ℝ) * (1 - a * p)) * a * (((Real.sqrt N)⁻¹ : ℝ) * (1 - a * p))
        = ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹) • (star (1 - a * p) * a * (1 - a * p)) := by
      simp only [Quaternion.coe_mul_eq_smul, Quaternion.star_smul, smul_mul_assoc,
        mul_smul_comm, smul_smul]
    rw [e, star_conj_one_sub a p ha0 hp0 ha hp, ← hN, Quaternion.coe_mul_eq_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', one_smul]

omit hS in
theorem re_mul_star_qi (u : ℍ) : (u * star qI).re = u.imI := by simp [qI]
omit hS in
theorem re_mul_star_qj (u : ℍ) : (u * star qJ).re = u.imJ := by simp [qJ]
omit hS in
theorem re_mul_star_qk (u : ℍ) : (u * star qK).re = u.imK := by simp [qK]
omit hS in
theorem qi_mul_qj : qI * qJ = qK := by ext <;> simp [qI, qJ, qK]

omit hS in
theorem normSq_qi : normSq qI = 1 := by simp [normSq_def', qI]
omit hS in
theorem normSq_qj : normSq qJ = 1 := by simp [normSq_def', qJ]

omit hS in
/-- A unit whose four components lie in `{0, ±1}` is one of `±1, ±i, ±j, ±k`. -/
theorem mem_phQ8 {u : ℍ} (hn : normSq u = 1)
    (h0 : u.re = 0 ∨ u.re = 1 ∨ u.re = -1) (h1 : u.imI = 0 ∨ u.imI = 1 ∨ u.imI = -1)
    (h2 : u.imJ = 0 ∨ u.imJ = 1 ∨ u.imJ = -1) (h3 : u.imK = 0 ∨ u.imK = 1 ∨ u.imK = -1) :
    u ∈ phQ8 := by
  rw [normSq_def'] at hn
  obtain ⟨a, b, c, d⟩ := u
  simp only at h0 h1 h2 h3 hn
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;> norm_num at hn <;>
    simp [phQ8, qI, qJ, qK, Quaternion.ext_iff]

omit hS in
theorem star_mul_qi_mul {x : ℍ} (hJ : x.imJ = 0) (hK : x.imK = 0) (hn : normSq x = 1) :
    star x * qI * x = qI := by
  rw [normSq_def', hJ, hK] at hn
  obtain ⟨a, b, c, d⟩ := x
  simp only at hJ hK hn
  subst hJ hK
  ext <;> simp [qI] <;> first | linear_combination hn | ring

theorem IsCoordSystem.phase_cases {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (hu : IsPhase S u) :
    u.re = 0 ∨ u.re = 1 ∨ u.re = -1 := by
  have := hS.re_cases hlm hu hS.isPhase_one
  rwa [star_one, mul_one] at this

/-- **Normal form of the phase group.** For `k ≥ 3`, after a change of frame by a common unit
the phases form one of the groups `{±1}`, `{±1, ±i}`, `{±1, ±i, ±j, ±k}`. -/
theorem IsCoordSystem.exists_normal (hk : 3 ≤ k) : ∃ c : ℍ, normSq c = 1 ∧
    IsCoordSystem k (rmulSet S fun _ => c) ∧
    ({u | IsPhase (rmulSet S fun _ => c) u} = phC2 ∨ {u | IsPhase (rmulSet S fun _ => c) u} = phC4 ∨
      {u | IsPhase (rmulSet S fun _ => c) u} = phQ8) := by
  set l0 : Fin k := ⟨0, by omega⟩
  set l1 : Fin k := ⟨1, by omega⟩
  set l2 : Fin k := ⟨2, by omega⟩
  have h01 : l0 ≠ l1 := by simp [l0, l1, Fin.ext_iff]
  have h02 : l0 ≠ l2 := by simp [l0, l2, Fin.ext_iff]
  have h12 : l1 ≠ l2 := by simp [l1, l2, Fin.ext_iff]
  have hrm : ∀ {T : Set (Fin k → ℍ)}, IsCoordSystem k T → ∀ c : ℍ, normSq c = 1 →
      IsCoordSystem k (rmulSet T fun _ => c) := fun hT c hc =>
    hT.rmul (fun _ => hc) fun _ _ _ => by rw [star_mul_self, hc, coe_one]; exact hT.isPhase_one
  -- a unit with real part `±1` is `±1`
  have hreal : ∀ u : ℍ, normSq u = 1 → (u.re = 1 ∨ u.re = -1) → u = 1 ∨ u = -1 := by
    intro u hn hr
    rw [normSq_def'] at hn
    have h0 : u.imI = 0 ∧ u.imJ = 0 ∧ u.imK = 0 := by
      rcases hr with hr | hr <;> rw [hr] at hn <;>
        exact ⟨by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK],
          by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK],
          by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]⟩
    rcases hr with hr | hr
    · left; ext <;> simp [hr, h0.1, h0.2.1, h0.2.2]
    · right; ext <;> simp [hr, h0.1, h0.2.1, h0.2.2]
  have hmemC2 : ∀ {T : Set (Fin k → ℍ)}, IsCoordSystem k T → ∀ u ∈ phC2, IsPhase T u := by
    intro T hT u hu
    rcases hu with rfl | rfl
    · exact hT.isPhase_one
    · exact hT.isPhase_neg hT.isPhase_one
  by_cases hpure : ∃ p, IsPhase S p ∧ p.re = 0
  swap
  · push Not at hpure
    refine ⟨1, map_one _, hrm hS 1 (map_one _), Or.inl ?_⟩
    ext u
    simp only [Set.mem_ofPred_eq, hS.isPhase_rmul_iff (map_one _) (by omega), star_one, one_mul,
      mul_one]
    refine ⟨fun hu => ?_, hmemC2 hS u⟩
    rcases hS.phase_cases h01 hu with h | h | h
    · exact absurd h (hpure u hu)
    all_goals rcases hreal u (hS.normSq_of_pv h01 (hu _ _ h01)) (by tauto) with rfl | rfl <;>
      simp [phC2]
  obtain ⟨p, hp, hp0⟩ := hpure
  have hpn := hS.normSq_of_pv h01 (hp _ _ h01)
  -- a frame change making `i` a phase
  obtain ⟨c1, hc1, hc1i⟩ : ∃ c1 : ℍ, normSq c1 = 1 ∧ IsPhase S (star c1 * qI * c1) := by
    by_cases hpi : p = -qI
    · refine ⟨1, map_one _, ?_⟩
      rw [star_one, one_mul, mul_one, ← neg_neg qI, ← hpi]
      exact hS.isPhase_neg hp
    · obtain ⟨r, hr1, hr2⟩ := exists_conj (by simp [qI]) hp0 normSq_qi hpn hpi
      exact ⟨_, hr1, by rw [hr2]; exact hp⟩
  set S1 := rmulSet S fun _ => c1
  have hS1 : IsCoordSystem k S1 := hrm hS c1 hc1
  have hP1 : ∀ u, IsPhase S1 u ↔ IsPhase S (star c1 * u * c1) := hS.isPhase_rmul_iff hc1 (by omega)
  have hi1 : IsPhase S1 qI := (hP1 qI).mpr hc1i
  by_cases hq : ∃ q, IsPhase S1 q ∧ q.re = 0 ∧ q.imI = 0
  swap
  · push Not at hq
    refine ⟨c1, hc1, hS1, Or.inr (Or.inl ?_)⟩
    ext u
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · have hn := hS1.normSq_of_pv h01 (hu _ _ h01)
      rcases hS1.phase_cases h01 hu with h | h | h
      · have hI := hS1.re_cases h01 hu hi1
        rw [re_mul_star_qi] at hI
        rcases hI with hI | hI | hI
        · exact absurd hI (hq u hu h)
        all_goals
          rw [normSq_def', h, hI] at hn
          have h0 : u.imJ = 0 ∧ u.imK = 0 := ⟨by nlinarith [sq_nonneg u.imJ, sq_nonneg u.imK],
            by nlinarith [sq_nonneg u.imJ, sq_nonneg u.imK]⟩
        · have : u = qI := by ext <;> simp [qI, h, hI, h0.1, h0.2]
          simp [phC4, this]
        · have : u = -qI := by ext <;> simp [qI, h, hI, h0.1, h0.2]
          simp [phC4, this]
      all_goals rcases hreal u hn (by tauto) with rfl | rfl <;> simp [phC4]
    · rcases hu with rfl | rfl | rfl | rfl
      · exact hS1.isPhase_one
      · exact hS1.isPhase_neg hS1.isPhase_one
      · exact hi1
      · exact hS1.isPhase_neg hi1
  obtain ⟨q, hq, hq0, hqI⟩ := hq
  have hqn := hS1.normSq_of_pv h01 (hq _ _ h01)
  -- a frame change fixing `i` and making `j` a phase
  obtain ⟨d1, hd1, hd1i, hd1j⟩ : ∃ d1 : ℍ, normSq d1 = 1 ∧ star d1 * qI * d1 = qI ∧
      IsPhase S1 (star d1 * qJ * d1) := by
    by_cases hqj : q = -qJ
    · refine ⟨1, map_one _, by simp, ?_⟩
      rw [star_one, one_mul, mul_one, ← neg_neg qJ, ← hqj]
      exact hS1.isPhase_neg hq
    · obtain ⟨r, hr1, hr2⟩ := exists_conj (by simp [qJ]) hq0 normSq_qj hqn hqj
      refine ⟨_, hr1, star_mul_qi_mul ?_ ?_ hr1, by rw [hr2]; exact hq⟩
      · simp [qJ, hq0, hqI]
      · simp [qJ, hq0, hqI]
  set S2 := rmulSet S1 fun _ => d1
  have hS2 : IsCoordSystem k S2 := hrm hS1 d1 hd1
  have hP2 : ∀ u, IsPhase S2 u ↔ IsPhase S1 (star d1 * u * d1) :=
    hS1.isPhase_rmul_iff hd1 (by omega)
  have hi2 : IsPhase S2 qI := (hP2 qI).mpr (by rw [hd1i]; exact hi1)
  have hj2 : IsPhase S2 qJ := (hP2 qJ).mpr hd1j
  have hk2 : IsPhase S2 qK := qi_mul_qj ▸ hS2.isPhase_mul h01 h02 h12 hi2 hj2
  have e : rmulSet S (fun _ => d1 * c1) = S2 := (rmulSet_rmulSet _ _).symm
  refine ⟨d1 * c1, by rw [map_mul, hd1, hc1, one_mul], e ▸ hS2, Or.inr (Or.inr ?_)⟩
  rw [e]
  ext u
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have hn := hS2.normSq_of_pv h01 (hu _ _ h01)
    have hI := hS2.re_cases h01 hu hi2
    have hJ := hS2.re_cases h01 hu hj2
    have hK := hS2.re_cases h01 hu hk2
    rw [re_mul_star_qi] at hI
    rw [re_mul_star_qj] at hJ
    rw [re_mul_star_qk] at hK
    exact mem_phQ8 hn (hS2.phase_cases h01 hu) hI hJ hK
  · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hS2.isPhase_one
    · exact hS2.isPhase_neg hS2.isPhase_one
    · exact hi2
    · exact hS2.isPhase_neg hi2
    · exact hj2
    · exact hS2.isPhase_neg hj2
    · exact hk2
    · exact hS2.isPhase_neg hk2

end SymplecticReflectionGroup
