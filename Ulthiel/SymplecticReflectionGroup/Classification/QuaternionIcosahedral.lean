/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionAut
public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Int.Basic

/-!
# Automorphisms of Cohen's group `I`

This file prepares the cases `K = I` of the classification of the imprimitive quaternionic
reflection groups of rank two.

The main tool is a rigidity statement for pairs of unit quaternions
(`SymplecticReflectionGroup.exists_conj_of_re`): two pairs of noncommuting quaternions with the same
norms and the same real parts of `x₁`, `x₂` and `x₁ x₂` are conjugate by a single nonzero
quaternion. Geometrically, the pure parts of the two pairs have the same Gram matrix, so a rotation
maps one pair to the other, and every rotation of the pure quaternions is a conjugation.

The rigidity statement replaces Cohen's use of the automorphism group of `A₅`; the argument is our
own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

section Rigidity

theorem pure_mul_add_mul {a b : ℍ} (ha : a.re = 0) (hb : b.re = 0) :
    a * b + b * a = ((2 * (a * b).re : ℝ) : ℍ) := by
  ext <;> simp [ha, hb] <;> ring

theorem pure_mul_self {a : ℍ} (ha : a.re = 0) : a * a = (((a * a).re : ℝ) : ℍ) := by
  have h := pure_mul_add_mul ha ha
  have : a * a = (1 / 2 : ℝ) • (a * a + a * a) := by
    rw [← two_smul ℝ (a * a), smul_smul]; norm_num
  rw [this, h, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]; congr 1

theorem normSq_of_pure {a : ℍ} (ha : a.re = 0) : Quaternion.normSq a = -(a * a).re := by
  rw [Quaternion.normSq_def']; simp [ha]; ring

theorem re_mul_comm' (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

/-- For pure quaternions `u`, `v` of the same norm `n` with `v ≠ -u`, the quaternion `n² - v u`
is nonzero and satisfies `(n² - v u) u = v (n² - v u)`. -/
theorem conj_pure_aux {u v : ℍ} (hu : u.re = 0) (hv : v.re = 0)
    (huv : (u * u).re = (v * v).re) (hvu : v ≠ -u) :
    (((-(u * u).re : ℝ) : ℍ) - v * u) ≠ 0 ∧
      (((-(u * u).re : ℝ) : ℍ) - v * u) * u = v * (((-(u * u).re : ℝ) : ℍ) - v * u) := by
  set n : ℝ := -(u * u).re
  have hu2 : u * u = -(n : ℍ) := by rw [pure_mul_self hu]; simp [n]
  have hv2 : v * v = -(n : ℍ) := by rw [pure_mul_self hv, ← huv]; simp [n]
  refine ⟨fun h0 => hvu ?_, ?_⟩
  · have hn : (n : ℍ) = v * u := sub_eq_zero.mp h0
    by_cases hn0 : n = 0
    · have hu0 : u = 0 := Quaternion.normSq_eq_zero.mp (by rw [normSq_of_pure hu]; exact hn0)
      have hv0 : v = 0 :=
        Quaternion.normSq_eq_zero.mp (by rw [normSq_of_pure hv, ← huv]; exact hn0)
      rw [hu0, hv0, neg_zero]
    · have h1 : (n : ℍ) * u = -((n : ℍ) * v) := by
        calc (n : ℍ) * u = v * u * u := by rw [hn]
          _ = v * (u * u) := mul_assoc _ _ _
          _ = -((n : ℍ) * v) := by rw [hu2, mul_neg, Quaternion.coe_commutes]
      have hn' : (n : ℍ) ≠ 0 := fun h => hn0 (Quaternion.coe_injective (by simpa using h))
      have := mul_left_cancel₀ hn' (h1.trans (mul_neg _ _).symm)
      exact this.symm ▸ by rw [neg_neg]
  · rw [sub_mul, mul_sub, mul_assoc, hu2, ← mul_assoc, hv2, Quaternion.coe_commutes]
    simp only [mul_neg, neg_mul, sub_neg_eq_add]
    rw [Quaternion.coe_commutes]; abel

/-- **One pure quaternion.** If `u`, `v` are pure quaternions of the same norm and `w ≠ 0`
anticommutes with `u`, then `r u = v r` for some `r ≠ 0`. -/
theorem exists_conj_pure {u v w : ℍ} (hu : u.re = 0) (hv : v.re = 0)
    (huv : (u * u).re = (v * v).re) (hw : w ≠ 0) (hwu : w * u = -(u * w)) :
    ∃ r : ℍ, r ≠ 0 ∧ r * u = v * r := by
  by_cases hvu : v = -u
  · exact ⟨w, hw, by rw [hwu, hvu, neg_mul]⟩
  exact ⟨_, (conj_pure_aux hu hv huv hvu).1, (conj_pure_aux hu hv huv hvu).2⟩

/-- **Rotation about an axis.** If `p`, `q` are pure quaternions of the same norm that
anticommute with a pure `v ≠ 0`, then some `r ≠ 0` commutes with `v` and satisfies `r p = q r`. -/
theorem exists_conj_pure_axis {v p q : ℍ} (hv0 : v ≠ 0) (hp : p.re = 0) (hq : q.re = 0)
    (hpq : (p * p).re = (q * q).re) (hpv : p * v = -(v * p)) (hqv : q * v = -(v * q)) :
    ∃ r : ℍ, r ≠ 0 ∧ r * v = v * r ∧ r * p = q * r := by
  by_cases hqp : q = -p
  · exact ⟨v, hv0, rfl, by rw [hqp, neg_mul, hpv, neg_neg]⟩
  obtain ⟨h0, h⟩ := conj_pure_aux hp hq hpq hqp
  refine ⟨_, h0, ?_, h⟩
  rw [sub_mul, mul_sub, Quaternion.coe_commutes, mul_assoc, hpv, mul_neg, ← mul_assoc, hqv,
    neg_mul, neg_neg, mul_assoc]

theorem normSq_eq_re_add_im (x : ℍ) :
    Quaternion.normSq x = x.re ^ 2 + Quaternion.normSq x.im := by
  simp [Quaternion.normSq_def']; ring

theorem re_mul_eq_re_add_im (x y : ℍ) : (x * y).re = x.re * y.re + (x.im * y.im).re := by
  simp; ring

/-- **Rigidity of pairs of quaternions.** If two pairs of noncommuting quaternions have the same
norms and the same real parts of `x₁`, `x₂` and `x₁ x₂`, then they are conjugate by a single
nonzero quaternion. -/
theorem exists_conj_of_re {x₁ x₂ y₁ y₂ : ℍ} (h1 : x₁.re = y₁.re) (h2 : x₂.re = y₂.re)
    (hn1 : Quaternion.normSq x₁ = Quaternion.normSq y₁)
    (hn2 : Quaternion.normSq x₂ = Quaternion.normSq y₂) (h12 : (x₁ * x₂).re = (y₁ * y₂).re)
    (hc : x₁ * x₂ ≠ x₂ * x₁) : ∃ r : ℍ, r ≠ 0 ∧ r * x₁ = y₁ * r ∧ r * x₂ = y₂ * r := by
  set u₁ := x₁.im
  set u₂ := x₂.im
  set v₁ := y₁.im
  set v₂ := y₂.im
  have hu₁ : u₁.re = 0 := Quaternion.re_im _
  have hu₂ : u₂.re = 0 := Quaternion.re_im _
  have hv₁ : v₁.re = 0 := Quaternion.re_im _
  have hv₂ : v₂.re = 0 := Quaternion.re_im _
  have hx₁ : x₁ = (x₁.re : ℍ) + u₁ := (Quaternion.re_add_im _).symm
  have hx₂ : x₂ = (x₂.re : ℍ) + u₂ := (Quaternion.re_add_im _).symm
  have hy₁ : y₁ = (x₁.re : ℍ) + v₁ := by rw [h1]; exact (Quaternion.re_add_im _).symm
  have hy₂ : y₂ = (x₂.re : ℍ) + v₂ := by rw [h2]; exact (Quaternion.re_add_im _).symm
  have huv₁ : (u₁ * u₁).re = (v₁ * v₁).re := by
    have := hn1; rw [normSq_eq_re_add_im x₁, normSq_eq_re_add_im y₁, normSq_of_pure hu₁,
      normSq_of_pure hv₁, h1] at this; linarith
  have huv₂ : (u₂ * u₂).re = (v₂ * v₂).re := by
    have := hn2; rw [normSq_eq_re_add_im x₂, normSq_eq_re_add_im y₂, normSq_of_pure hu₂,
      normSq_of_pure hv₂, h2] at this; linarith
  have huv₁₂ : (u₁ * u₂).re = (v₁ * v₂).re := by
    have := h12; rw [re_mul_eq_re_add_im x₁, re_mul_eq_re_add_im y₁, h1, h2] at this; linarith
  have hcomm : x₁ * x₂ - x₂ * x₁ = u₁ * u₂ - u₂ * u₁ := by
    ext <;> simp [u₁, u₂] <;> ring
  set w := u₁ * u₂ - u₂ * u₁
  have hw : w ≠ 0 := fun h => hc (sub_eq_zero.mp (hcomm.trans h))
  have hwu : w * u₁ = -(u₁ * w) := by
    ext <;> simp [w, hu₁] <;> ring
  obtain ⟨r₁, hr₁, hr₁u⟩ := exists_conj_pure hu₁ hv₁ huv₁ hw hwu
  set u₂' := r₁ * u₂ * r₁⁻¹
  have hconj : ∀ z, (r₁ * z * r₁⁻¹).re = z.re := fun z => re_conj r₁ z hr₁
  have hv₁' : v₁ = r₁ * u₁ * r₁⁻¹ := by rw [hr₁u, mul_inv_cancel_right₀ hr₁]
  have hu₂' : u₂'.re = 0 := by rw [hconj, hu₂]
  have huu₂' : (u₂' * u₂').re = (u₂ * u₂).re := by
    rw [← hconj (u₂ * u₂)]; congr 1; simp only [u₂', mul_assoc, inv_mul_cancel_left₀ hr₁]
  have huv₂' : (u₂' * v₁).re = (u₂ * u₁).re := by
    rw [← hconj (u₂ * u₁), hv₁']; congr 1; simp only [u₂', mul_assoc, inv_mul_cancel_left₀ hr₁]
  have hu₁0 : u₁ ≠ 0 := fun h => hw (by simp [w, h])
  have hv₁0 : v₁ ≠ 0 := by
    intro h
    apply hu₁0
    refine Quaternion.normSq_eq_zero.mp ?_
    rw [normSq_of_pure hu₁, huv₁, h]; simp
  set c := (v₁ * v₁).re
  have hc0 : c ≠ 0 := by
    intro h; apply hv₁0
    refine Quaternion.normSq_eq_zero.mp ?_
    rw [normSq_of_pure hv₁]; simp [c] at h; simp [h]
  set α := (u₂' * v₁).re / c
  set p := u₂' - α • v₁
  set q := v₂ - α • v₁
  have hsre : ∀ a b z : ℍ, ((a - α • b) * z).re = (a * z).re - α * (b * z).re := fun a b z => by
    simp [sub_mul]
  have hsre' : ∀ a b z : ℍ, (z * (a - α • b)).re = (z * a).re - α * (z * b).re := fun a b z => by
    simp [mul_sub]
  have hp : p.re = 0 := by simp [p, hu₂', hv₁]
  have hq : q.re = 0 := by simp [q, hv₂, hv₁]
  have hvq : (v₂ * v₁).re = (u₂' * v₁).re := by
    rw [huv₂', re_mul_comm', ← huv₁₂, re_mul_comm']
  have hαc : α * c = (u₂' * v₁).re := div_mul_cancel₀ _ hc0
  have hanti : ∀ a : ℍ, a.re = 0 → (a * v₁).re = 0 → a * v₁ = -(v₁ * a) := fun a ha h0 => by
    have h := pure_mul_add_mul ha hv₁
    rw [h0] at h; simpa [eq_neg_iff_add_eq_zero] using h
  have hpv : p * v₁ = -(v₁ * p) := hanti p hp (by rw [hsre]; linarith)
  have hqv : q * v₁ = -(v₁ * q) := hanti q hq (by rw [hsre]; linarith)
  have hpq : (p * p).re = (q * q).re := by
    simp only [p, q, hsre, hsre']
    rw [re_mul_comm' v₁ u₂', re_mul_comm' v₁ v₂, hvq, huu₂', huv₂]
  obtain ⟨r₂, hr₂, hr₂v, hr₂p⟩ := exists_conj_pure_axis hv₁0 hp hq hpq hpv hqv
  have hu₂r : r₁ * u₂ = u₂' * r₁ := by simp only [u₂', inv_mul_cancel_right₀ hr₁]
  have hu₂p : u₂' = p + α • v₁ := by simp [p]
  have hv₂q : v₂ = q + α • v₁ := by simp [q]
  refine ⟨r₂ * r₁, mul_ne_zero hr₂ hr₁, ?_, ?_⟩
  · rw [hx₁, hy₁, mul_add, add_mul, Quaternion.coe_commutes]
    congr 1
    rw [mul_assoc, hr₁u, ← mul_assoc, hr₂v, mul_assoc]
  · rw [hx₂, hy₂, mul_add, add_mul, Quaternion.coe_commutes]
    congr 1
    rw [mul_assoc, hu₂r, ← mul_assoc, hu₂p, hv₂q, mul_add, mul_smul_comm, hr₂p, hr₂v, add_mul,
      add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]

end Rigidity

section Traces

/-- A quaternion of norm one satisfies `x² = (2 Re x) x - 1`. -/
theorem sq_eq_two_re_mul_sub_one {x : ℍ} (hx : Quaternion.normSq x = 1) :
    x * x = ((2 * x.re : ℝ) : ℍ) * x - 1 := by
  have h1 : x * star x = 1 := by rw [Quaternion.self_mul_star, hx]; simp
  have h2 : x + star x = ((2 * x.re : ℝ) : ℍ) := by ext <;> simp; ring
  have h3 : star x * x = x * star x := by
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self]
  calc x * x = (x + star x) * x - x * star x := by rw [add_mul, h3]; abel
    _ = _ := by rw [h1, h2]

/-- The imaginary part of a quaternion is a real multiple of a square root of `-1`. -/
theorem exists_sqrt_neg_one_smul (x : ℍ) : ∃ u : ℍ, u * u = -1 ∧ ‖x.im‖ • u = x.im := by
  by_cases h : x.im = 0
  · refine ⟨⟨0, 1, 0, 0⟩, by ext <;> simp, by rw [h]; simp⟩
  have hn : ‖x.im‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨‖x.im‖⁻¹ • x.im, ?_, by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  rw [smul_mul_smul_comm, pure_mul_self (Quaternion.re_im x),
    ← neg_neg (x.im * x.im).re, ← normSq_of_pure (Quaternion.re_im x),
    Quaternion.normSq_eq_norm_mul_self, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
  rw [show ‖x.im‖⁻¹ * ‖x.im‖⁻¹ * -(‖x.im‖ * ‖x.im‖) = -1 by field_simp]
  simp

/-- **Integrality of traces.** If `x ∈ ℍ` has finite order, then `2 Re x` is an algebraic
integer. -/
theorem isIntegral_two_re {x : ℍ} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    IsIntegral ℤ (2 * x.re) := by
  obtain ⟨u, hu, hxu⟩ := exists_sqrt_neg_one_smul x
  set f : ℂ →ₐ[ℝ] ℍ := Complex.lift ⟨u, hu⟩
  set z : ℂ := ⟨x.re, ‖x.im‖⟩
  have hfz : f z = x := by
    simp only [f, Complex.lift_apply, Complex.liftAux_apply, z, hxu]
    conv_rhs => rw [← Quaternion.re_add_im x]
    rfl
  have hzn : z ^ n = 1 := f.toRingHom.injective (by simp [map_pow, hfz, hx])
  have hz : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hzn]; exact isIntegral_one)
  have hz' : IsIntegral ℤ ((starRingEnd ℂ) z) :=
    IsIntegral.of_pow hn (by rw [← map_pow, hzn, map_one]; exact isIntegral_one)
  have hsum : ((2 * x.re : ℝ) : ℂ) = z + (starRingEnd ℂ) z := by
    rw [Complex.add_conj]
  have : IsIntegral ℤ (algebraMap ℝ ℂ (2 * x.re)) := by
    rw [Complex.coe_algebraMap, hsum]; exact hz.add hz'
  exact isIntegral_algebraMap_iff.mp this

/-- **Elements of order `10`.** If `‖x‖ = 1`, `x⁵ = -1` and `x ≠ -1`, then `t = 2 Re x` satisfies
`t² = t + 1`, so `t` is `ρ` or `1 - ρ`. -/
theorem two_re_sq_of_pow_five {x : ℍ} (hx : Quaternion.normSq x = 1) (h5 : x ^ 5 = -1)
    (h1 : x ≠ -1) : (2 * x.re) ^ 2 = 2 * x.re + 1 := by
  set t := 2 * x.re
  have hsq := sq_eq_two_re_mul_sub_one hx
  have hfac : x ^ 5 + 1 = (x + 1) * (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) := by noncomm_ring
  have hQ : x ^ 4 - x ^ 3 + x ^ 2 - x + 1 = 0 := by
    have h0 : (x + 1) * (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) = 0 := by rw [← hfac, h5]; abel
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (eq_neg_of_add_eq_zero_left h) h1
    · exact h
  have hid : x ^ 4 - x ^ 3 + x ^ 2 - x + 1 - ((t ^ 2 - t - 1 : ℝ) : ℍ) * x ^ 2 =
      (x * x - (t : ℍ) * x + 1) * (x ^ 2 + ((t - 1 : ℝ) : ℍ) * x + 1) := by
    ext <;> simp [pow_succ] <;> ring
  have hP : x * x - (t : ℍ) * x + 1 = 0 := by rw [hsq]; abel
  rw [hP, zero_mul, hQ, zero_sub, neg_eq_zero] at hid
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  rcases mul_eq_zero.mp hid with h | h
  · have : t ^ 2 - t - 1 = 0 := Quaternion.coe_injective (by simpa using h)
    linarith
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hx0

/-- **Elements of order `6`.** If `‖x‖ = 1`, `x³ = -1` and `x ≠ -1`, then `2 Re x = 1`. -/
theorem two_re_of_pow_three {x : ℍ} (hx : Quaternion.normSq x = 1) (h3 : x ^ 3 = -1)
    (h1 : x ≠ -1) : 2 * x.re = 1 := by
  have hsq := sq_eq_two_re_mul_sub_one hx
  have hfac : x ^ 3 + 1 = (x + 1) * (x * x - x + 1) := by noncomm_ring
  have hQ : x * x - x + 1 = 0 := by
    have h0 : (x + 1) * (x * x - x + 1) = 0 := by rw [← hfac, h3]; abel
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (eq_neg_of_add_eq_zero_left h) h1
    · exact h
  rw [hsq] at hQ
  have h' : ((2 * x.re - 1 : ℝ) : ℍ) * x = 0 := by
    rw [Quaternion.coe_sub, sub_mul, ← sub_eq_zero.mpr hQ.symm.symm]; simp; abel
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  rcases mul_eq_zero.mp h' with h | h
  · have : 2 * x.re - 1 = 0 := Quaternion.coe_injective (by simpa using h)
    linarith
  · exact absurd h hx0

end Traces

section GroupI

theorem ju_mem_cohenI : ju ∈ cohenI := Subgroup.subset_closure (Or.inl ju_mem_dicyclicQ)

theorem neg_one_mem_of {K : Subgroup ℍˣ} (hiK : iu ∈ K) : (-1 : ℍˣ) ∈ K := by
  have : (-1 : ℍˣ) = iu * iu := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
  rw [this]; exact K.mul_mem hiK hiK

theorem σu_sq_mul_ωu : σu * σu * ωu = ju * σu := Units.ext (by
  have h2 := gr_sq
  simp only [Units.val_mul, σu, Units.val_mk0, ωu, qω, qσ]
  rw [val_ju]
  ext <;> simp <;> ring_nf <;> nlinarith [h2])

/-- `T ⊆ I`: `ω = σ⁻² j σ`. -/
theorem ωu_mem_cohenI : ωu ∈ cohenI := by
  have : ωu = σu⁻¹ * σu⁻¹ * (ju * σu) := by rw [← σu_sq_mul_ωu]; group
  rw [this]
  exact cohenI.mul_mem (cohenI.mul_mem (cohenI.inv_mem σu_mem_cohenI)
    (cohenI.inv_mem σu_mem_cohenI)) (cohenI.mul_mem ju_mem_cohenI σu_mem_cohenI)

theorem cohenT_le_cohenI : cohenT ≤ cohenI := by
  rw [cohenT, Subgroup.closure_le]
  rintro x (hx | hx)
  · exact Subgroup.subset_closure (Or.inl hx)
  · rw [Set.mem_singleton_iff.mp hx]; exact ωu_mem_cohenI

theorem σu_ωu_sq_ne : σu ^ 2 * (-ωu) ^ 2 ≠ (-ωu) ^ 2 * σu ^ 2 := by
  intro h
  have := congrArg (fun z : ℍˣ => (z : ℍ).imI) h
  simp [σu, ωu, qσ, qω, pow_two] at this
  nlinarith [gr_pos, gr_sq]

/-- **Generators of `I`.** `I` is generated by `σ` (order `10`) and `-ω` (order `6`). -/
theorem cohenI_eq_closure : cohenI = Subgroup.closure {σu, -ωu} := by
  set C := Subgroup.closure ({σu, -ωu} : Set ℍˣ)
  have hC : C ≤ cohenI := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact σu_mem_cohenI
    · have := cohenI.mul_mem (neg_one_mem_of iu_mem_cohenI) ωu_mem_cohenI
      rwa [neg_one_mul] at this
  have : Finite C := Finite.of_injective _ (Subgroup.inclusion_injective hC)
  have hσ : σu ∈ C := Subgroup.subset_closure (by simp)
  have hω : -ωu ∈ C := Subgroup.subset_closure (by simp)
  have h5 : 5 ∣ Nat.card C := five_dvd_orderOf_σu.trans (Subgroup.orderOf_dvd_natCard _ hσ)
  have hcard : Nat.card cohenI ≤ Nat.card C := by
    rw [card_cohenI]
    rcases card_of_not_conj (not_conj_of_sq_ne hσ hω σu_ωu_sq_ne) with h | h | h <;>
      rw [h] at h5 ⊢ <;> omega
  exact (Subgroup.eq_of_le_of_card_ge hC hcard).symm

/-- **The normalizer of `I`.** A unit quaternion that normalizes `I` lies in `I`. -/
theorem mem_cohenI_of_conj {r : ℍˣ} (hr : ‖(r : ℍ)‖ = 1)
    (h : ∀ x ∈ cohenI, r * x * r⁻¹ ∈ cohenI) : r ∈ cohenI := by
  set X : Set ℍ := (fun u : ℍˣ => (u : ℍ)) '' (cohenI : Set ℍˣ)
  have hfin : (cohenI : Set ℍˣ).Finite := @Set.toFinite _ _ finite_cohenI
  have : Finite X := (hfin.image _).to_subtype
  have hconj : ∀ g : ℍˣ, (∀ x ∈ cohenI, g * x * g⁻¹ ∈ cohenI) →
      ∀ x ∈ X, (g : ℍ) * x * (g : ℍ)⁻¹ ∈ X := by
    rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨g * x * g⁻¹, hg x hx, by simp [Units.val_inv_eq_inv_val]⟩
  have hreal : ∀ q : ℍ, (∀ x ∈ X, q * x = x * q) → ∃ t : ℝ, q = t := fun q hq =>
    real_of_comm_dicyclicTwo q fun x ⟨d, hd, hdx⟩ =>
      hq x ⟨d, Subgroup.subset_closure (Or.inl hd), hdx⟩
  have := finite_conjStab X hreal
  have hle : cohenI ≤ conjStab X := fun g hg =>
    ⟨norm_eq_one_of_finite hg, hconj g fun x hx =>
      cohenI.mul_mem (cohenI.mul_mem hg hx) (cohenI.inv_mem hg)⟩
  have hdvd : 120 ∣ Nat.card (conjStab X) := card_cohenI ▸ Subgroup.card_dvd_of_le hle
  have hcard : Nat.card (conjStab X) ≤ Nat.card cohenI := by
    rw [card_cohenI]
    have hσ := hle σu_mem_cohenI
    have hσ' := hle (cohenI.mul_mem (cohenI.mul_mem iu_mem_cohenI σu_mem_cohenI)
      (cohenI.inv_mem iu_mem_cohenI))
    rcases card_of_not_conj (not_conj_of_sq_ne hσ hσ' cohenI_sq_ne) with h | h | h <;>
      rw [h] at hdvd ⊢ <;> omega
  have heq := Subgroup.eq_of_le_of_card_ge hle hcard
  rw [heq]
  exact ⟨hr, hconj r h⟩

end GroupI

/-! ### The Galois twist of `I`

The coordinates of the elements of `I` lie in `ℚ(√5) = ℚ(ρ)`. We model this field as the quadratic
algebra `𝕂 = ℚ[ω]/(ω² - ω - 1)` with `ω ↦ ρ`. The Galois automorphism `ρ ↦ 1 - ρ` is the conjugation
`star` of `𝕂`. Applied to the coordinates, and followed by the conjugation by `j + k`, it gives the
ring automorphism `galTw` of the quaternions over `𝕂`, which maps `I` to itself. -/

section Galois

open scoped QuadraticAlgebra

/-- The field `ℚ(ρ)`, `ρ² = ρ + 1`, as a quadratic algebra over `ℚ`. -/
abbrev GoldenField := QuadraticAlgebra ℚ 1 1

theorem gr_mul_gr : gr * gr = (1 : ℚ) • (1 : ℝ) + (1 : ℚ) • gr := by
  have := gr_sq; rw [pow_two] at this; rw [this]; simp; ring

/-- The embedding `ℚ(ρ) → ℝ`, `ω ↦ ρ`. -/
noncomputable def ιK : GoldenField →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨gr, gr_mul_gr⟩

theorem ιK_apply (z : GoldenField) : ιK z = z.re + z.im * gr := by
  simp [ιK, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

@[simp] theorem ιK_two : ιK 2 = 2 := map_ofNat ιK 2

theorem irrational_gr : Irrational gr := by
  have h5 : Irrational √5 := Nat.prime_five.irrational_sqrt
  have : gr = (1 / 2 : ℚ) + (1 / 2 : ℚ) * √5 := by rw [gr]; push_cast; ring
  rw [this]
  exact (h5.ratCast_mul (q := 1 / 2) (by norm_num)).ratCast_add (1 / 2)

theorem ιK_injective : Function.Injective ιK := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [ιK_apply] at hz
  by_cases him : z.im = 0
  · rw [him] at hz; simp at hz; ext <;> simp [hz, him]
  · exfalso
    apply irrational_gr
    refine ⟨-z.re / z.im, ?_⟩
    have : (z.im : ℝ) ≠ 0 := by exact_mod_cast him
    push_cast; field_simp; linarith

/-- The embedding of the quaternions over `ℚ(ρ)` into `ℍ`. -/
noncomputable def ιH : ℍ[GoldenField] →+* ℍ where
  toFun q := ⟨ιK q.re, ιK q.imI, ιK q.imJ, ιK q.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem ιH_re (q : ℍ[GoldenField]) : (ιH q).re = ιK q.re := rfl
@[simp] theorem ιH_imI (q : ℍ[GoldenField]) : (ιH q).imI = ιK q.imI := rfl
@[simp] theorem ιH_imJ (q : ℍ[GoldenField]) : (ιH q).imJ = ιK q.imJ := rfl
@[simp] theorem ιH_imK (q : ℍ[GoldenField]) : (ιH q).imK = ιK q.imK := rfl

theorem ιH_injective : Function.Injective ιH := fun x y h => by
  have h0 := congrArg (fun q : ℍ => q.re) h
  have h1 := congrArg (fun q : ℍ => q.imI) h
  have h2 := congrArg (fun q : ℍ => q.imJ) h
  have h3 := congrArg (fun q : ℍ => q.imK) h
  simp only [ιH_re, ιH_imI, ιH_imJ, ιH_imK] at h0 h1 h2 h3
  refine Quaternion.ext (a := x) (b := y) ?_ ?_ ?_ ?_ <;> apply ιK_injective <;> assumption

/-- **The twisted Galois automorphism.** Galois conjugation `ρ ↦ 1 - ρ` of the coordinates,
followed by the conjugation by `j + k`, which maps `i ↦ -i`, `j ↦ k`, `k ↦ j`. -/
def galTw : ℍ[GoldenField] →+* ℍ[GoldenField] where
  toFun q := ⟨star q.re, -star q.imI, star q.imK, star q.imJ⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> abel

theorem galTw_galTw (q : ℍ[GoldenField]) : galTw (galTw q) = q := by
  ext <;> simp [galTw]

/-- A quaternion over `ℚ(ρ)` with `q star q = 1` as a unit. -/
def unitOf (q : ℍ[GoldenField]) (h : q * star q = 1) : ℍ[GoldenField]ˣ :=
  ⟨q, star q, h, by rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, h]⟩

/-- The lift `(ρ + (1 - ρ) i - j)/2` of `σ`. -/
def σK : ℍ[GoldenField] := ⟨⟨0, 1 / 2⟩, ⟨1 / 2, -1 / 2⟩, ⟨-1 / 2, 0⟩, ⟨0, 0⟩⟩

/-- The lift of `ω = (-1 + i + j + k)/2`. -/
def ωK : ℍ[GoldenField] := ⟨⟨-1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩⟩

/-- The lift of `i`. -/
def iK : ℍ[GoldenField] := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

theorem σK_mul_star : σK * star σK = 1 := by
  ext <;> simp [σK] <;> norm_num

theorem ωK_mul_star : ωK * star ωK = 1 := by
  ext <;> simp [ωK] <;> norm_num

theorem iK_mul_star : iK * star iK = 1 := by
  ext <;> simp [iK]

theorem ιH_σK : ιH σK = qσ := by
  ext <;> simp [σK, qσ, ιK_apply] <;> ring

theorem ιH_ωK : ιH ωK = qω := by
  ext <;> simp [ωK, qω]

theorem ιH_iK : ιH iK = (iu : ℍ) := by
  rw [val_iu]; ext <;> simp [iK, ιK_apply]

theorem galTw_σK : galTw σK = -(σK * iK) := by
  ext <;> simp [galTw, σK, iK] <;> norm_num

theorem galTw_ωK : galTw (-ωK) = σK * iK * σK * σK := by
  ext <;> simp [galTw, σK, iK, ωK] <;> norm_num

theorem galTw_iK : galTw iK = -iK := by
  ext <;> simp [galTw, iK]

/-- `σ`, `ω`, `i` over `ℚ(ρ)` as units. -/
def σKu : ℍ[GoldenField]ˣ := unitOf σK σK_mul_star
def ωKu : ℍ[GoldenField]ˣ := unitOf ωK ωK_mul_star
def iKu : ℍ[GoldenField]ˣ := unitOf iK iK_mul_star

theorem val_σKu : (σKu : ℍ[GoldenField]) = σK := rfl
theorem val_ωKu : (ωKu : ℍ[GoldenField]) = ωK := rfl
theorem val_iKu : (iKu : ℍ[GoldenField]) = iK := rfl

/-- The embedding on units. -/
noncomputable def ιU : ℍ[GoldenField]ˣ →* ℍˣ := Units.map ιH.toMonoidHom

/-- The twist on units. -/
def gU : ℍ[GoldenField]ˣ →* ℍ[GoldenField]ˣ := Units.map galTw.toMonoidHom

theorem ιU_injective : Function.Injective ιU := fun _ _ h =>
  Units.ext (ιH_injective (congrArg Units.val h))

theorem gU_gU (x : ℍ[GoldenField]ˣ) : gU (gU x) = x := Units.ext (galTw_galTw _)

theorem ιU_σKu : ιU σKu = σu := Units.ext ιH_σK
theorem ιU_ωKu : ιU ωKu = ωu := Units.ext ιH_ωK
theorem ιU_iKu : ιU iKu = iu := Units.ext ιH_iK

theorem gU_σKu : gU σKu = -(σKu * iKu) := Units.ext (by
  change galTw σK = _
  rw [Units.val_neg, Units.val_mul, val_σKu, val_iKu]; exact galTw_σK)
theorem gU_ωKu : gU (-ωKu) = σKu * iKu * σKu * σKu := Units.ext (by
  change galTw ((-ωKu : ℍ[GoldenField]ˣ) : ℍ[GoldenField]) = _
  rw [Units.val_neg, Units.val_mul, Units.val_mul, Units.val_mul, val_σKu, val_ωKu, val_iKu]
  exact galTw_ωK)
theorem gU_iKu : gU iKu = -iKu := Units.ext (by
  change galTw iK = _
  rw [Units.val_neg, val_iKu]; exact galTw_iK)

theorem ιU_neg (x : ℍ[GoldenField]ˣ) : ιU (-x) = -ιU x := Units.ext (by
  simp [ιU])

/-- Cohen's group `I` over `ℚ(ρ)`. -/
def cohenIK : Subgroup ℍ[GoldenField]ˣ := Subgroup.closure {σKu, -ωKu, iKu}

theorem neg_one_mem_cohenIK : (-1 : ℍ[GoldenField]ˣ) ∈ cohenIK := by
  have : (-1 : ℍ[GoldenField]ˣ) = iKu * iKu := Units.ext (by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, iKu, unitOf]
    ext <;> simp [iK])
  rw [this]
  exact cohenIK.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

theorem map_cohenIK : cohenIK.map ιU = cohenI := by
  rw [cohenIK, MonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, ιU_σKu, ιU_neg, ιU_ωKu, ιU_iKu]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact σu_mem_cohenI
    · have := cohenI.mul_mem (neg_one_mem_of iu_mem_cohenI) ωu_mem_cohenI
      rwa [neg_one_mul] at this
    · exact iu_mem_cohenI
  · rw [cohenI_eq_closure]
    exact Subgroup.closure_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)

theorem gU_mem_cohenIK {x : ℍ[GoldenField]ˣ} (hx : x ∈ cohenIK) : gU x ∈ cohenIK := by
  have hle : cohenIK.map gU ≤ cohenIK := by
    have hσ : σKu ∈ cohenIK := Subgroup.subset_closure (by simp)
    have hω : -ωKu ∈ cohenIK := Subgroup.subset_closure (by simp)
    have hi : iKu ∈ cohenIK := Subgroup.subset_closure (by simp)
    have hm := neg_one_mem_cohenIK
    rw [cohenIK, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl | rfl
    · have := cohenIK.mul_mem hm (cohenIK.mul_mem hσ hi)
      rwa [neg_one_mul, ← gU_σKu] at this
    · rw [gU_ωKu]
      exact cohenIK.mul_mem (cohenIK.mul_mem (cohenIK.mul_mem hσ hi) hσ) hσ
    · have := cohenIK.mul_mem hm hi
      rwa [neg_one_mul, ← gU_iKu] at this
  exact hle ⟨x, hx, rfl⟩

/-! ### Arithmetic in `ℚ(ρ)` -/

/-- No rational `x` satisfies `5 x² = n` for an integer `0 < n < 5`. -/
theorem five_mul_sq_ne {x : ℚ} {n : ℤ} (h : 5 * x ^ 2 = n) (h0 : 0 < n) (h5 : n < 5) : False := by
  have hq : IsIntegral ℤ ((5 * x) ^ 2) := by
    rw [show (5 * x) ^ 2 = ((5 * n : ℤ) : ℚ) by push_cast; rw [← h]; ring]
    exact isIntegral_algebraMap
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := ℤ)
    (by norm_num) hq
  have hk2 : k ^ 2 = 5 * n := by
    have : ((k ^ 2 : ℤ) : ℚ) = ((5 * n : ℤ) : ℚ) := by
      push_cast; rw [← h]; simp at hk; rw [hk]; ring
    exact_mod_cast this
  have hb : k ^ 2 ≤ 20 := by omega
  have hk4 : -4 ≤ k ∧ k ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hk4l, hk4r⟩ := hk4
  interval_cases k <;> omega

theorem ιK_star_add (z : GoldenField) :
    ιK z + ιK (star z) = ((QuadraticAlgebra.trace z : ℚ) : ℝ) := by
  rw [ιK_apply, ιK_apply, QuadraticAlgebra.star_eq, QuadraticAlgebra.trace_def]
  simp; ring

theorem ιK_star_mul (z : GoldenField) :
    ιK z * ιK (star z) = ((QuadraticAlgebra.norm z : ℚ) : ℝ) := by
  rw [← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]; simp

/-- An algebraic integer `z ∈ ℚ(ρ)` with `γ(z) = -z` and `|z| ≤ 2` is zero. -/
theorem eq_zero_of_star_eq_neg {z : GoldenField} (hz : star z = -z) (hint : IsIntegral ℤ z)
    (hb : ιK z ^ 2 ≤ 4) : z = 0 := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := QuadraticAlgebra.isIntegral_iff.mp hint
  have hn' : (n : ℝ) = -(ιK z) ^ 2 := by
    have := ιK_star_mul z
    rw [hz, map_neg, mul_neg, ← pow_two] at this
    rw [this, ← hn]; simp
  have hn0 : n ≤ 0 := by
    have : (n : ℝ) ≤ 0 := by rw [hn']; nlinarith
    exact_mod_cast this
  have hn4 : -4 ≤ n := by
    have : (-4 : ℝ) ≤ n := by rw [hn']; linarith
    exact_mod_cast this
  -- `z = x (1 - 2 ω)` and `N(z) = -5 x²`
  have hy : z.im = -2 * z.re := by
    have := congrArg QuadraticAlgebra.re hz
    rw [QuadraticAlgebra.star_mk] at this
    simp at this; linarith
  have hN : QuadraticAlgebra.norm z = -5 * z.re ^ 2 := by
    rw [QuadraticAlgebra.norm_def, hy]; ring
  have h5 : 5 * z.re ^ 2 = -n := by
    have : ((n : ℤ) : ℚ) = QuadraticAlgebra.norm z := by simpa using hn
    rw [hN] at this; linarith
  by_cases hn00 : n = 0
  · have hx : z.re = 0 := by rw [hn00] at h5; simpa using h5
    ext <;> simp [hx, hy]
  · exact (five_mul_sq_ne (n := -n) (by exact_mod_cast h5) (by omega) (by omega)).elim

/-- No algebraic integer `B ∈ ℚ(ρ)` satisfies `B² + γ(B)² = 4` (in `ℝ`). -/
theorem not_sq_add_star_sq {B : GoldenField} (hint : IsIntegral ℤ B)
    (h : ιK B ^ 2 + ιK (star B) ^ 2 = 4) : False := by
  obtain ⟨⟨s, hs⟩, ⟨P, hP⟩⟩ := QuadraticAlgebra.isIntegral_iff.mp hint
  have hsum := ιK_star_add B
  have hprod := ιK_star_mul B
  rw [← hs] at hsum
  rw [← hP] at hprod
  simp only [eq_intCast, Rat.cast_intCast] at hsum hprod
  have hsP : s ^ 2 - 2 * P = 4 := by
    have : ((s ^ 2 - 2 * P : ℤ) : ℝ) = 4 := by
      push_cast; rw [← hsum, ← hprod]; linarith
    exact_mod_cast this
  have hdisc : 0 ≤ s ^ 2 - 4 * P := by
    have : (0 : ℝ) ≤ ((s ^ 2 - 4 * P : ℤ) : ℝ) := by
      push_cast; rw [← hsum, ← hprod]; nlinarith [sq_nonneg (ιK B - ιK (star B))]
    exact_mod_cast this
  have hs2 : s ^ 2 ≤ 8 := by linarith
  have hs3 : -2 ≤ s ∧ s ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hsl, hsr⟩ := hs3
  have hy : B.im = s - 2 * B.re := by
    have := hs; simp [QuadraticAlgebra.trace_def] at this; linarith
  interval_cases s
  · -- `s = -2`: `P = 0`, so `B = 0`, contradicting `s ≠ 0`
    have hP0 : P = 0 := by omega
    have : ιK B * ιK (star B) = 0 := by rw [hprod, hP0]; simp
    rcases mul_eq_zero.mp this with h0 | h0
    · have hB := ιK_injective (h0.trans (map_zero ιK).symm)
      rw [hB] at hs; simp at hs
    · have hB := ιK_injective (h0.trans (map_zero ιK).symm)
      rw [star_eq_zero] at hB; rw [hB] at hs; simp at hs
  · omega
  · -- `s = 0`: `P = -2` and `N(B) = -5 x²`
    have hP2 : P = -2 := by omega
    have hN : QuadraticAlgebra.norm B = -5 * B.re ^ 2 := by
      rw [QuadraticAlgebra.norm_def, hy]; push_cast; ring
    have : 5 * B.re ^ 2 = ((2 : ℤ) : ℚ) := by
      have h' : ((P : ℤ) : ℚ) = QuadraticAlgebra.norm B := by simpa using hP
      rw [hN, hP2] at h'; push_cast at h' ⊢; linarith
    exact five_mul_sq_ne this (by norm_num) (by norm_num)
  · omega
  · have hP0 : P = 0 := by omega
    have : ιK B * ιK (star B) = 0 := by rw [hprod, hP0]; simp
    rcases mul_eq_zero.mp this with h0 | h0
    · have hB := ιK_injective (h0.trans (map_zero ιK).symm)
      rw [hB] at hs; simp at hs
    · have hB := ιK_injective (h0.trans (map_zero ιK).symm)
      rw [star_eq_zero] at hB; rw [hB] at hs; simp at hs

/-! ### The pairs `(x, α(x))` -/

/-- `x ↦ (x, α(x))` on the units over `ℚ(ρ)`. -/
noncomputable def graphI : ℍ[GoldenField]ˣ →* ℍˣ × ℍˣ := ιU.prod (ιU.comp gU)

/-- **Cohen's pairs `(I, 1, α)`** for the outer automorphism `α` of `I` induced by the Galois
twist: the pairs `(x, α(x))`, `x ∈ I`. -/
noncomputable def galPairs : Subgroup (ℍˣ × ℍˣ) := cohenIK.map graphI

theorem swap_mem_galPairs : ∀ p ∈ galPairs, p.swap ∈ galPairs := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨gU x, gU_mem_cohenIK hx, by simp [graphI, gU_gU]⟩

theorem map_fst_galPairs : galPairs.map (MonoidHom.fst ℍˣ ℍˣ) = cohenI := by
  rw [galPairs, Subgroup.map_map, ← map_cohenIK]; rfl

theorem eq_one_of_mem_galPairs {h : ℍˣ} (hh : (h, 1) ∈ galPairs) : h = 1 := by
  obtain ⟨x, -, hx⟩ := hh
  simp only [graphI, MonoidHom.prod_apply, MonoidHom.comp_apply, Prod.mk.injEq] at hx
  have h1 : gU x = 1 := ιU_injective (by rw [hx.2, map_one])
  have : x = 1 := by rw [← gU_gU x, h1, map_one]
  rw [← hx.1, this, map_one]

theorem mem_galPairs_of {x : ℍ[GoldenField]ˣ} (hx : x ∈ cohenIK) :
    (ιU x, ιU (gU x)) ∈ galPairs := ⟨x, hx, rfl⟩

theorem σu_mem_galPairs : (σu, -(σu * iu)) ∈ galPairs := by
  have := mem_galPairs_of (Subgroup.subset_closure (by simp) : σKu ∈ cohenIK)
  rwa [gU_σKu, ιU_neg, map_mul, ιU_σKu, ιU_iKu] at this

theorem ωu_mem_galPairs : (-ωu, σu * iu * σu * σu) ∈ galPairs := by
  have := mem_galPairs_of (Subgroup.subset_closure (by simp) : -ωKu ∈ cohenIK)
  rwa [gU_ωKu, ιU_neg, ιU_ωKu, map_mul, map_mul, map_mul, ιU_σKu, ιU_iKu] at this

theorem isIntegral_of_ιK {w : GoldenField} (h : IsIntegral ℤ (ιK w)) : IsIntegral ℤ w :=
  (isIntegral_algHom_iff (ιK.restrictScalars ℤ) ιK_injective).mp h

theorem isIntegral_two_re_of_mem_cohenI {y : ℍˣ} (hy : y ∈ cohenI) :
    IsIntegral ℤ (2 * (y : ℍ).re) := by
  have hfin := isOfFinOrder_of_finite (⟨y, hy⟩ : cohenI)
  refine isIntegral_two_re (n := orderOf y) ?_ ?_
  · exact orderOf_pos_iff.mpr (cohenI.subtype.isOfFinOrder hfin)
  · rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

theorem normSq_ιH (q : ℍ[GoldenField]) :
    Quaternion.normSq (ιH q) = ιK (Quaternion.normSq q) := by
  simp [Quaternion.normSq_def']

/-- **No element `r` of `I` satisfies `α(r) = -r⁻¹`.** -/
theorem not_mem_galPairs_neg_inv (r : ℍˣ) : (r, -r⁻¹) ∉ galPairs := by
  rintro ⟨x, hx, hrx⟩
  simp only [graphI, MonoidHom.prod_apply, MonoidHom.comp_apply, Prod.mk.injEq] at hrx
  obtain ⟨h1, h2⟩ := hrx
  have hr : r ∈ cohenI := by rw [← map_cohenIK, ← h1]; exact ⟨x, hx, rfl⟩
  set q : ℍ[GoldenField] := (x : ℍ[GoldenField])
  have hrq : (r : ℍ) = ιH q := by rw [← h1]; rfl
  -- `N(q) = 1`
  have hN : Quaternion.normSq q = 1 := by
    have h := norm_eq_one_of_finite hr
    rw [hrq] at h
    have : Quaternion.normSq (ιH q) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, h, one_mul]
    rw [normSq_ιH] at this
    exact ιK_injective (this.trans (map_one ιK).symm)
  -- `γ(q) = -q⁻¹ = -star q`
  have hg : galTw q = -star q := by
    have h3 : gU x = -x⁻¹ := ιU_injective (by rw [h2, ιU_neg, map_inv, h1])
    have hinv : ((x⁻¹ : ℍ[GoldenField]ˣ) : ℍ[GoldenField]) = star q := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [Quaternion.self_mul_star, hN]; simp
    have := congrArg Units.val h3
    rw [Units.val_neg, hinv] at this
    exact this
  have c0 := congrArg (fun z : ℍ[GoldenField] => z.re) hg
  have c1 := congrArg (fun z : ℍ[GoldenField] => z.imI) hg
  have c2 := congrArg (fun z : ℍ[GoldenField] => z.imJ) hg
  simp [galTw] at c0 c1 c2
  -- integrality of the coordinates
  have hint : ∀ y : ℍˣ, y ∈ cohenI → ∀ w : GoldenField, ιK w = 2 * (y : ℍ).re →
      IsIntegral ℤ w := fun y hy w hw =>
    isIntegral_of_ιK (by rw [hw]; exact isIntegral_two_re_of_mem_cohenI hy)
  have hku : iu * ju ∈ cohenI := cohenI.mul_mem iu_mem_cohenI ju_mem_cohenI
  have hNr : ιK q.re ^ 2 + ιK q.imI ^ 2 + ιK q.imJ ^ 2 + ιK q.imK ^ 2 = 1 := by
    have := congrArg ιK hN
    rw [Quaternion.normSq_def', map_one] at this
    simpa using this
  -- the real part vanishes
  have hre : q.re = 0 := by
    have h0 := eq_zero_of_star_eq_neg (z := 2 * q.re) (by rw [star_mul', c0]; simp)
      (hint r hr _ (by rw [map_mul, hrq]; simp))
      (by rw [map_mul]; simp; nlinarith [sq_nonneg (ιK q.imI), sq_nonneg (ιK q.imJ),
        sq_nonneg (ιK q.imK)])
    exact ιK_injective (by have := congrArg ιK h0; simp at this; simpa using this)
  -- the `i`-coordinate vanishes
  have hI : q.imI = 0 := by
    have hi := hint (r * iu) (cohenI.mul_mem hr iu_mem_cohenI) (-(2 * q.imI))
      (by rw [Units.val_mul, hrq, val_iu]; simp)
    have h0 := eq_zero_of_star_eq_neg (z := 2 * q.imI)
      (by rw [star_mul', ← neg_neg (star q.imI), c1]; simp) (by simpa using hi.neg)
      (by rw [map_mul]; simp; nlinarith [sq_nonneg (ιK q.re), sq_nonneg (ιK q.imJ),
        sq_nonneg (ιK q.imK)])
    exact ιK_injective (by have := congrArg ιK h0; simp at this; simpa using this)
  -- the `j`- and `k`-coordinates
  have hj := hint (r * ju) (cohenI.mul_mem hr ju_mem_cohenI) (-(2 * q.imJ))
    (by rw [Units.val_mul, hrq, val_ju]; simp)
  have hstar : star (2 * q.imJ) = 2 * q.imK := by rw [star_mul', ← c2, star_star]; simp
  refine not_sq_add_star_sq (B := 2 * q.imJ) (by simpa using hj.neg) ?_
  rw [hstar, map_mul, map_mul]
  rw [hre, hI] at hNr
  simp at hNr ⊢
  nlinarith

end Galois

end SymplecticReflectionGroup
