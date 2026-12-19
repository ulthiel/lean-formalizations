/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyPairs

/-!
# Reflections of the groups `G_m(a, b, r)`

The antidiagonal reflections of `G_m(a, b, r)` are given by the `x` with `(x, x⁻¹)` in the group
of pairs: `x = ω^i` with `a ∣ i`, or `x = ω^i k` with `b ∣ i`. Hence the product of two
reflections has order dividing `2m/a`, `2m/b` or `4` (if `H ⊆ {±1}`), and the orders `2m/a`
and `2m/b` occur.

These invariants serve the non-conjugacy of the groups of rank two
(`SymplecticReflectionGroup.isCohenPM_eq_of_conj`) in the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`). The groups `G_m(a, b, r)` are Waldron's
[Wal25, Theorems 5.1, 5.2]; the arguments are our own.

## References

* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

variable {m a b r : ℕ}

/-- The arithmetic step: if `2m ∣ 2 y b + c r` for `r = 2ab` or `r = ab` odd, then `a ∣ y`. -/
theorem dvd_of_two_mul_dvd (ham : a ∣ m) (hab : Nat.Coprime a b)
    (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) {y c : ℤ}
    (h : (2 * m : ℤ) ∣ 2 * y * b + c * r) : (a : ℤ) ∣ y := by
  have hab' : IsCoprime (a : ℤ) b := Nat.isCoprime_iff_coprime.mpr hab
  have ham' : (a : ℤ) ∣ m := Int.natCast_dvd_natCast.mpr ham
  obtain ⟨t, ht⟩ := h
  refine hab'.dvd_of_dvd_mul_right ?_
  rcases hr with rfl | ⟨rfl, hodd⟩
  · have : y * b = m * t - c * (a * b) := by push_cast at ht; linarith
    rw [this]
    exact dvd_sub (ham'.mul_right t) ⟨c * b, by ring⟩
  · have ha2 : IsCoprime (a : ℤ) 2 :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr (Nat.odd_mul.mp hodd).1)
    refine ha2.dvd_of_dvd_mul_left ?_
    have : 2 * (y * b) = 2 * m * t - c * (a * b) := by push_cast at ht; linarith
    rw [this]
    exact dvd_sub ((ham'.mul_left 2).mul_right t) ⟨c * b, by ring⟩

/-- **The reflection system of `G_m(a, b, r)`.** If `(x, x⁻¹)` lies in `G_m(a, b, r)`, then
`x = ω^i` with `a ∣ i` or `x = ω^i k` with `b ∣ i`. -/
theorem L_dicPairs (hm : 0 < m) (ham : a ∣ m) (hbm : b ∣ m) (hab : Nat.Coprime a b)
    (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) {x : ℍˣ}
    (hx : (x, x⁻¹) ∈ dicPairs m a b r) :
    (∃ i : ℤ, (a : ℤ) ∣ i ∧ x = ωD m ^ i) ∨ ∃ i : ℤ, (b : ℤ) ∣ i ∧ x = ωD m ^ i * kD := by
  have har : (a : ℤ) ∣ r := by
    rcases hr with rfl | ⟨rfl, -⟩
    · exact ⟨2 * b, by push_cast; ring⟩
    · exact ⟨b, by push_cast; ring⟩
  have hbr : (b : ℤ) ∣ r := by
    rcases hr with rfl | ⟨rfl, -⟩
    · exact ⟨2 * a, by push_cast; ring⟩
    · exact ⟨a, by push_cast; ring⟩
  have hr' : r = 2 * (b * a) ∨ (r = b * a ∧ Odd (b * a)) := by rwa [mul_comm b a]
  obtain ⟨i, j, ⟨x', y, z, w, h1, h2⟩, hp | hp⟩ := mem_dicPairs_cases hm hbm hx
  · left
    have hx1 : x = ωD m ^ i := congrArg Prod.fst hp
    have hx2 : x⁻¹ = ωD m ^ j := congrArg Prod.snd hp
    have hij : ωD m ^ (i + j) = 1 := by rw [zpow_add, ← hx1, ← hx2, mul_inv_cancel]
    rw [ωD_zpow_eq_one_iff hm, h1, h2] at hij
    have hay : (a : ℤ) ∣ y := dvd_of_two_mul_dvd ham hab hr (c := z + w)
      (by convert hij using 1; ring)
    refine ⟨i, ?_, hx1⟩
    rw [h1]
    exact dvd_add (dvd_add ⟨x', by ring⟩ (hay.mul_right _)) (har.mul_left _)
  · right
    have hx1 : x = ωD m ^ i * kD := congrArg Prod.fst hp
    have hx2 : x⁻¹ = ωD m ^ (j + m) * kD := congrArg Prod.snd hp
    rw [hx1, inv_ωD_zpow_mul_kD hm] at hx2
    have hij : ωD m ^ (i - j) = 1 := by
      have := mul_right_cancel hx2
      rw [zpow_add, zpow_add] at this
      have := mul_right_cancel this
      rw [zpow_sub, this, mul_inv_cancel]
    rw [ωD_zpow_eq_one_iff hm, h1, h2] at hij
    have hbx : (b : ℤ) ∣ x' := dvd_of_two_mul_dvd hbm hab.symm hr' (c := z - w)
      (by convert hij using 1; ring)
    refine ⟨i, ?_, hx1⟩
    rw [h1]
    exact dvd_add (dvd_add (hbx.mul_right _) ⟨y, by ring⟩) (hbr.mul_left _)

theorem ωD_zpow_pow_eq_one (hm : 0 < m) {d : ℕ} (hd : 0 < d) (hdm : d ∣ m) {i : ℤ}
    (hi : (d : ℤ) ∣ i) : (ωD m ^ i) ^ (2 * (m / d)) = 1 := by
  rw [← zpow_natCast, ← zpow_mul, ωD_zpow_eq_one_iff hm]
  obtain ⟨c, rfl⟩ := hi
  obtain ⟨e, he⟩ := hdm
  rw [he, Nat.mul_div_cancel_left e hd]
  exact ⟨c, by push_cast; ring⟩

theorem mul_kD_pow_four (hm : 0 < m) (s : ℤ) : (ωD m ^ s * kD) ^ 4 = 1 := by
  have h := mul_kD_sq (by omega : 0 < 2 * m) (zpow_mem (ωD_mem_cyclicQ hm) s)
  rw [show 4 = 2 * 2 by rfl, pow_mul, pow_two (ωD m ^ s * kD), h]
  simp

theorem ωD_zpow_two_mul (hm : 0 < m) : ωD m ^ ((2 * m : ℕ) : ℤ) = 1 := by
  rw [zpow_natCast, ωD_pow_eq_one_iff hm]

/-- `|D_m| = 4m`. -/
theorem card_dicyclicQ (hm : 0 < m) : Nat.card (dicyclicQ m) = 4 * m := by
  have hpos : 0 < 2 * m := by omega
  let F : Fin (2 * m) × Bool → dicyclicQ m := fun p =>
    if p.2 then ⟨ωD m ^ (p.1 : ℕ) * kD, mul_kD_mem (pow_mem (ωD_mem_cyclicQ hm) _)⟩
    else ⟨ωD m ^ (p.1 : ℕ), pow_mem (ωD_mem hm) _⟩
  have hinj : ∀ i j : Fin (2 * m), ωD m ^ (i : ℕ) = ωD m ^ (j : ℕ) → i = j := fun i j h => by
    have := pow_injOn_Iio_orderOf (x := ωD m) (by rw [orderOf_ωD hm]; exact i.2)
      (by rw [orderOf_ωD hm]; exact j.2) h
    exact Fin.ext this
  have hne : ∀ i j : ℕ, ωD m ^ i ≠ ωD m ^ j * kD := fun i j h =>
    mul_kD_not_mem (n' := 2 * m) hpos (pow_mem (ωD_mem_cyclicQ hm) j)
      (h ▸ pow_mem (ωD_mem_cyclicQ hm) i)
  have hF : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp only [F, Bool.false_eq_true, ↓reduceIte,
        Subtype.mk.injEq] at h
      · rw [hinj i j h]
      · exact (hne _ _ h).elim
      · exact (hne _ _ h.symm).elim
      · rw [hinj i j (mul_right_cancel h)]
    · rintro ⟨x, hx⟩
      have hred : ∀ i : ℕ, ωD m ^ i = ωD m ^ (i % (2 * m)) := fun i => by
        rw [← orderOf_ωD hm, pow_mod_orderOf]
      rcases mem_dicyclicQ_cases hx with hc | ⟨t, ht, rfl⟩
      · obtain ⟨i, rfl⟩ := exists_pow_of_mem_cyclicQ hm hc
        exact ⟨(⟨i % (2 * m), Nat.mod_lt _ hpos⟩, false), by simp [F, ← hred]⟩
      · obtain ⟨i, rfl⟩ := exists_pow_of_mem_cyclicQ hm ht
        exact ⟨(⟨i % (2 * m), Nat.mod_lt _ hpos⟩, true), by simp [F, ← hred]⟩
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simp; ring

theorem card_zpowers_ωD_pow (hm : 0 < m) (hr : 0 < r) (hrm : r ∣ 2 * m) :
    Nat.card (Subgroup.zpowers (ωD m ^ r)) = 2 * m / r := by
  rw [Nat.card_zpowers, orderOf_pow' _ hr.ne', orderOf_ωD hm, Nat.gcd_eq_right hrm]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
include hfr

/-- **Products of two reflections of `G_m(a, b, r)`** for `H ⊆ {±1}`: their order divides
`2m/a`, `2m/b` or `4`. -/
theorem reflProdBound_dicPairs [FiniteDimensional ℂ V] (hm : 0 < m) (ham : a ∣ m) (hbm : b ∣ m)
    (hab : Nat.Coprime a b) (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b)))
    (hH : ∀ h : ℍˣ, (h, 1) ∈ dicPairs m a b r → h = 1 ∨ h = -1) :
    ReflProdBound (pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r))
      {2 * (m / a), 2 * (m / b), 4} := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ham hm
  have hb : 0 < b := Nat.pos_of_dvd_of_pos hbm hm
  refine reflProdBound_pairGroup hfr _ (by simp) hH fun x₁ x₂ h₁ h₂ => ?_
  rcases L_dicPairs hm ham hbm hab hr h₁ with ⟨i₁, hi₁, rfl⟩ | ⟨i₁, hi₁, rfl⟩ <;>
    rcases L_dicPairs hm ham hbm hab hr h₂ with ⟨i₂, hi₂, rfl⟩ | ⟨i₂, hi₂, rfl⟩
  · refine ⟨2 * (m / a), by simp, ?_⟩
    rw [← zpow_neg, ← zpow_add]
    exact ωD_zpow_pow_eq_one hm ha ham (dvd_add (dvd_neg.mpr hi₂) hi₁)
  · refine ⟨4, by simp, ?_⟩
    rw [inv_ωD_zpow_mul_kD hm, mul_assoc, kD_mul_ωD_zpow hm, ← mul_assoc, ← zpow_add]
    exact mul_kD_pow_four hm _
  · refine ⟨4, by simp, ?_⟩
    rw [← zpow_neg, ← mul_assoc, ← zpow_add]
    exact mul_kD_pow_four hm _
  · refine ⟨2 * (m / b), by simp, ?_⟩
    rw [inv_ωD_zpow_mul_kD hm, ωD_zpow_mul_kD_mul hm,
      show i₂ + m - i₁ + m = (i₂ - i₁) + ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_add,
      ωD_zpow_two_mul hm, mul_one]
    exact ωD_zpow_pow_eq_one hm hb hbm (dvd_sub hi₂ hi₁)

/-- The order `2m/a` occurs for a product of two reflections of `G_m(a, b, r)`. -/
theorem hasReflProdDvd_dicPairs_a [FiniteDimensional ℂ V] (hm : 0 < m) (ha : 0 < a)
    (ham : a ∣ m) (hab : Nat.Coprime a b) :
    HasReflProdDvd (pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r))
      (2 * (m / a)) := by
  have := finite_dicyclicQ hm
  have h1 : ((1 : ℍˣ), (1 : ℍˣ)⁻¹) ∈ dicPairs m a b r := by rw [inv_one]; exact one_mem _
  refine hasReflProdDvd_of_fst hfr _ (map_fst_dicPairs hm hab) (dicGens_mem₁ (l := kD)) h1
    fun e he => ?_
  rw [inv_one, one_mul, ← pow_mul, ωD_pow_eq_one_iff hm] at he
  obtain ⟨c, hc⟩ := ham
  rw [hc, Nat.mul_div_cancel_left c ha]
  rw [hc, show 2 * (a * c) = a * (2 * c) by ring] at he
  exact Nat.dvd_of_mul_dvd_mul_left ha he

/-- The order `2m/b` occurs for a product of two reflections of `G_m(a, b, r)`. -/
theorem hasReflProdDvd_dicPairs_b [FiniteDimensional ℂ V] (hm : 0 < m) (hb : 0 < b)
    (hbm : b ∣ m) (hab : Nat.Coprime a b) :
    HasReflProdDvd (pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r))
      (2 * (m / b)) := by
  have := finite_dicyclicQ hm
  refine hasReflProdDvd_of_fst hfr _ (map_fst_dicPairs hm hab) (dicGens_mem₂ (l := kD))
    (dicGens_mem₃ (l := kD)) fun e he => ?_
  have key : (ωD m ^ b * kD)⁻¹ * kD = ωD m ^ b := by
    rw [← zpow_natCast (ωD m) b, inv_ωD_zpow_mul_kD hm, mul_assoc, kD_mul_kD hm, ← zpow_add,
      show (b : ℤ) + m + m = b + ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_add,
      ωD_zpow_two_mul hm, mul_one]
  rw [key, ← pow_mul, ωD_pow_eq_one_iff hm] at he
  have he' : 2 * m ∣ b * e := he
  obtain ⟨c, hc⟩ := hbm
  rw [hc, Nat.mul_div_cancel_left c hb]
  rw [hc, show 2 * (b * c) = b * (2 * c) by ring] at he'
  exact Nat.dvd_of_mul_dvd_mul_left hb he'

/-- **The order of `G_m(a, b, r)`**: `|G| = 2 · 4m · (2m/r)`. -/
theorem card_dicPairs_group [FiniteDimensional ℂ V] (hm : 0 < m) (ham : a ∣ m) (hbm : b ∣ m)
    (hab : Nat.Coprime a b) (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) :
    Nat.card (pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r)) =
      2 * (4 * m * (2 * m / r)) := by
  have := finite_dicyclicQ hm
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ham hm
  have hb : 0 < b := Nat.pos_of_dvd_of_pos hbm hm
  have habm : a * b ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ham hbm
  have hr' : r = 2 * (a * b) ∨ r = a * b := hr.imp id (·.1)
  have hrpos : 0 < r := by rcases hr' with rfl | rfl <;> positivity
  have hrm : r ∣ 2 * m := by
    rcases hr' with rfl | rfl
    · exact Nat.mul_dvd_mul_left 2 habm
    · exact habm.trans (Nat.dvd_mul_left m 2)
  obtain ⟨-, hc⟩ := card_pairGroup hfr (swap_mem_dicPairs m a b r) (K := dicyclicQ m)
    (H := Subgroup.zpowers (ωD m ^ r)) (map_fst_dicPairs hm hab)
    (fun h => (mem_H_dicPairs hm ham hbm hab hr' h).symm)
  rw [hc, card_dicyclicQ hm, card_zpowers_ωD_pow hm hrpos hrm]

end SymplecticReflectionGroup
