/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionGroups

/-!
# Normal subgroups of Cohen's groups `T`, `O`, `I`

The normal subgroups of the binary polyhedral groups are

* `1, C₂, D₂, T` in `T`,
* `1, C₂, D₂, T, O` in `O`,
* `1, C₂, I` in `I`,

where `C₂ = {±1}` and `D₂ = {±1, ±i, ±j, ±k}`. Cohen uses these lists for Theorem 2.6 and
refers to Du Val's book for them [Coh80, p. 301].

A normal subgroup `H` is itself a finite subgroup of `ℍˣ`, so it is conjugate to some `C_m`,
`D_m`, `T`, `O` or `I`. If `H` is conjugate to `C_m` or `D_m` with `m ≥ 3`, then, after
conjugation, every element `k` of the group maps a non-real complex number `x ∈ H` to `x` or `x̄`.
Hence `k²` commutes with `x`, so `k²` is complex, and all squares commute. This is impossible in
`T`, `O`, `I` (`SymplecticReflectionGroup.cohenT_sq_ne`).

In `T`, the elements of `D₂` are the elements with real part `0` or `±1`, since `T` consists of the
`24` Hurwitz units. So a normal subgroup conjugate to `D₂` is `D₂`, and a normal subgroup of order
`24` is `T`. In `O`, a subgroup `H` meets `T` in at least half of its elements, since
`O = T ∪ T η`, and `H ∩ T` is normal in `T`. In `I`, a normal subgroup conjugate to `D₂` or `T`
would give a conjugate of `I` normalizing `D₂`. But the unit quaternions normalizing `D₂` form a
finite group containing `O`, hence of order `48`.

Used for the imprimitive groups of rank two with `K = T, O, I`
(`Ulthiel.SymplecticReflectionGroup.Classification.RankTwoClassification`) and for the list of pairs
`(K, H)` (`Ulthiel.SymplecticReflectionGroup.Classification.QuaternionList`). The proofs are our
own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion UnitaryGroup

namespace SymplecticReflectionGroup

/-! ### Groups normalizing a complex line -/

section ComplexLine

theorem re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]; ring

theorem re_conj (k x : ℍ) (hk : k ≠ 0) : (k * x * k⁻¹).re = x.re := by
  rw [mul_assoc, re_mul_comm, mul_assoc, inv_mul_cancel₀ hk, mul_one]

/-- A quaternion commuting with a non-real complex number is complex. -/
theorem exists_coe_of_comm {y : ℍ} {x : ℂ} (hx : x.im ≠ 0) (h : y * x = x * y) :
    ∃ c : ℂ, y = c := by
  have h2 := congrArg (fun q : ℍ => q.imJ) h
  have h3 := congrArg (fun q : ℍ => q.imK) h
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coeComplex,
    Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex] at h2 h3
  have hJ : y.imJ = 0 := by
    have : y.imJ * x.im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hx
  have hK : y.imK = 0 := by
    have : y.imK * x.im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hx
  exact ⟨⟨y.re, y.imI⟩, by ext <;> simp [hJ, hK]⟩

/-- **A normalized complex line.** If every element `k` of `K` conjugates a non-real complex
number `x` of norm `1` to a complex number, then all squares in `K` commute. -/
theorem sq_comm_of_conj_coe {K : Subgroup ℍˣ} {x : ℂ} (hx : x.im ≠ 0) (hx1 : ‖x‖ = 1)
    (hK : ∀ k ∈ K, ∃ c : ℂ, (k : ℍ) * x * (k : ℍ)⁻¹ = c) {a b : ℍˣ} (ha : a ∈ K) (hb : b ∈ K) :
    a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 := by
  -- Every square commutes with `x`.
  have hsq : ∀ k ∈ K, ∃ c : ℂ, ((k ^ 2 : ℍˣ) : ℍ) = c := by
    intro k hk
    obtain ⟨c, hc⟩ := hK k hk
    have hk0 : (k : ℍ) ≠ 0 := k.ne_zero
    have hre : c.re = x.re := by
      have := re_conj (k : ℍ) x hk0
      rw [hc] at this; simpa using this
    have hnorm : ‖c‖ = 1 := by
      have := congrArg norm hc
      rw [norm_mul, norm_mul, norm_inv, norm_coeC, hx1, norm_coeC] at this
      rw [← this]; field_simp [norm_ne_zero_iff.mpr hk0]
    have him : c.im = x.im ∨ c.im = -x.im := by
      have e1 : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have e2 : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have : c.im ^ 2 = x.im ^ 2 := by rw [hnorm] at e1; rw [hx1] at e2; rw [hre] at e1; linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    have hxinv : ((x : ℍ))⁻¹ = (starRingEnd ℂ x : ℍ) := by
      rw [← coe_inv, Complex.inv_eq_conj hx1]
    have hcomm : (k : ℍ) ^ 2 * x = x * (k : ℍ) ^ 2 := by
      rcases him with h | h
      · have hcx : c = x := Complex.ext hre h
        rw [hcx] at hc
        have : (k : ℍ) * x = x * k := by
          calc (k : ℍ) * x = (k : ℍ) * x * (k : ℍ)⁻¹ * k := by
                rw [inv_mul_cancel_right₀ hk0]
            _ = x * k := by rw [hc]
        rw [pow_two, mul_assoc, this, ← mul_assoc, this, mul_assoc]
      · have hcx : c = starRingEnd ℂ x := Complex.ext (by simp [hre]) (by simp [h])
        rw [hcx, ← hxinv] at hc
        -- `k x k⁻¹ = x⁻¹`, hence `k x⁻¹ k⁻¹ = x`.
        have h2 : (k : ℍ) * (x : ℍ)⁻¹ * (k : ℍ)⁻¹ = x := by
          have := congrArg (·⁻¹) hc
          simp only [mul_inv_rev, inv_inv] at this
          simpa [mul_assoc] using this
        have hx0 : (x : ℍ) ≠ 0 := by
          intro h0; have := congrArg norm h0; rw [norm_coeC, hx1, norm_zero] at this
          exact one_ne_zero this
        calc (k : ℍ) ^ 2 * x = k * ((k : ℍ) * x * (k : ℍ)⁻¹) * k := by
              rw [pow_two]; simp [mul_assoc, hk0]
          _ = k * (x : ℍ)⁻¹ * k := by rw [hc]
          _ = ((k : ℍ) * (x : ℍ)⁻¹ * (k : ℍ)⁻¹) * k * k := by simp [mul_assoc, hk0]
          _ = x * (k : ℍ) ^ 2 := by rw [h2, pow_two, mul_assoc]
    obtain ⟨c', hc'⟩ := exists_coe_of_comm hx hcomm
    exact ⟨c', by rw [Units.val_pow_eq_pow_val, hc']⟩
  obtain ⟨u, hu⟩ := hsq a ha
  obtain ⟨v, hv⟩ := hsq b hb
  exact Units.ext (by rw [Units.val_mul, Units.val_mul, hu, hv, coe_mul_comm])

end ComplexLine

/-! ### Cyclic and dicyclic normal subgroups -/

section NormalCyclic

theorem zetaT_eq (t : ℕ) : zetaT t = Complex.exp (((2 * Real.pi / t : ℝ) : ℂ) * Complex.I) := by
  rw [zetaT]; congr 1; push_cast; ring

theorem zetaT_im (t : ℕ) : (zetaT t).im = Real.sin (2 * Real.pi / t) := by
  rw [zetaT_eq]; exact Complex.exp_ofReal_mul_I_im _

theorem zetaT_im_ne_zero {t : ℕ} (ht : 3 ≤ t) : (zetaT t).im ≠ 0 := by
  rw [zetaT_im]
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

theorem zetaT_re_pos {t : ℕ} (ht : 5 ≤ t) : 0 < (zetaT t).re := by
  rw [zetaT_re]
  have ht' : (5 : ℝ) ≤ t := by exact_mod_cast ht
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show 0 < 2 * Real.pi / t by positivity], ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

theorem zetaT_pow (t : ℕ) (ht : t ≠ 0) : zetaT t ^ t = 1 :=
  (zetaT_isPrimitiveRoot ht).pow_eq_one

theorem coe_zetaT_ne_zero (t : ℕ) : ((zetaT t : ℂ) : ℍ) ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_coeC, norm_zetaT, norm_zero] at this
  exact one_ne_zero this

/-- If a normal subgroup `H` of `K` is conjugate to a group `L` containing a non-real complex
number `x` of norm `1` such that every element of `L` with the real part of `x` is complex, then
all squares in `K` commute. -/
theorem sq_comm_of_normal {K H : Subgroup ℍˣ} (hHK : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    {r : ℍˣ} {L : Subgroup ℍˣ} (hL : H.map (MulAut.conj r).toMonoidHom = L) {x : ℂ}
    (hx : x.im ≠ 0) (hx1 : ‖x‖ = 1) {u : ℍˣ} (hu : (u : ℍ) = x) (huL : u ∈ L)
    (hre : ∀ z ∈ L, (z : ℍ).re = x.re → ∃ c : ℂ, (z : ℍ) = c) {a b : ℍˣ} (ha : a ∈ K)
    (hb : b ∈ K) : a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 := by
  set K' := K.map (MulAut.conj r).toMonoidHom
  have hconj : ∀ k ∈ K', k * u * k⁻¹ ∈ L := by
    rintro _ ⟨k, hk, rfl⟩
    rw [← hL] at huL ⊢
    obtain ⟨h, hh, rfl⟩ := huL
    refine ⟨k * h * k⁻¹, hHK k hk h hh, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  have hK' : ∀ k ∈ K', ∃ c : ℂ, (k : ℍ) * x * (k : ℍ)⁻¹ = c := by
    intro k hk
    have hm := hconj k hk
    have hval : ((k * u * k⁻¹ : ℍˣ) : ℍ) = (k : ℍ) * x * (k : ℍ)⁻¹ := by
      rw [Units.val_mul, Units.val_mul, hu, Units.val_inv_eq_inv_val]
    obtain ⟨c, hc⟩ := hre _ hm (by rw [hval, re_conj _ _ k.ne_zero, Quaternion.re_coeComplex])
    exact ⟨c, by rw [← hval, hc]⟩
  have h := sq_comm_of_conj_coe hx hx1 hK' (a := r * a * r⁻¹) (b := r * b * r⁻¹)
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have hsq : ∀ z : ℍˣ, (r * z * r⁻¹) ^ 2 = r * z ^ 2 * r⁻¹ := fun z => by
    simp [pow_two, mul_assoc]
  rw [hsq, hsq] at h
  have h' := congrArg (fun w => r⁻¹ * w * r) h
  simpa [mul_assoc] using h'

/-- **No cyclic normal subgroups of order at least `3`.** -/
theorem sq_comm_of_normal_cyclicQ {K H : Subgroup ℍˣ}
    (hHK : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H) {r : ℍˣ} {m : ℕ} (hm : 3 ≤ m)
    (hL : H.map (MulAut.conj r).toMonoidHom = cyclicQ m) {a b : ℍˣ} (ha : a ∈ K) (hb : b ∈ K) :
    a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 :=
  sq_comm_of_normal hHK hL (zetaT_im_ne_zero hm) (norm_zetaT m)
    (u := Units.mk0 _ (coe_zetaT_ne_zero m)) rfl
    ⟨zetaT m, zetaT_pow m (by omega), rfl⟩ (fun z ⟨c, _, hc⟩ _ => ⟨c, hc⟩) ha hb

theorem re_coe_mul_qk (c : ℂ) : ((c : ℍ) * qk).re = 0 := by simp [qk]

/-- **No dicyclic normal subgroups `D_m` with `m ≥ 3`.** -/
theorem sq_comm_of_normal_dicyclicQ {K H : Subgroup ℍˣ}
    (hHK : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H) {r : ℍˣ} {m : ℕ} (hm : 3 ≤ m)
    (hL : H.map (MulAut.conj r).toMonoidHom = dicyclicQ m) {a b : ℍˣ} (ha : a ∈ K)
    (hb : b ∈ K) : a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 := by
  have hre0 : (zetaT (2 * m)).re ≠ 0 := (zetaT_re_pos (by omega)).ne'
  refine sq_comm_of_normal hHK hL (zetaT_im_ne_zero (by omega)) (norm_zetaT _)
    (u := Units.mk0 _ (coe_zetaT_ne_zero (2 * m))) rfl
    ⟨zetaT (2 * m), zetaT_pow _ (by omega), Or.inl rfl⟩ (fun z ⟨c, _, hc⟩ hz => ?_) ha hb
  rcases hc with hc | hc
  · exact ⟨c, hc⟩
  · exfalso; rw [hc, re_coe_mul_qk] at hz; exact hre0 hz.symm

end NormalCyclic

/-! ### The normal subgroups of `T` -/

section NormalT

theorem cohenT_eq_hurwitzUnits : cohenT = hurwitzUnits := by
  have := finite_hurwitzUnits
  exact Subgroup.eq_of_le_of_card_ge cohenT_le_hurwitzUnits (by
    rw [card_cohenT]; exact card_hurwitzUnits_le)

theorem eq_one_or_neg_of_re {q : ℍ} (hq : ‖q‖ = 1) (hre : q.re = 1 ∨ q.re = -1) :
    q = 1 ∨ q = -1 := by
  have hn : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  rw [Quaternion.normSq_def'] at hn
  have s1 := sq_nonneg q.imI; have s2 := sq_nonneg q.imJ; have s3 := sq_nonneg q.imK
  have hr2 : q.re ^ 2 = 1 := by rcases hre with h | h <;> rw [h] <;> norm_num
  have h1 : q.imI = 0 := by nlinarith
  have h2 : q.imJ = 0 := by nlinarith
  have h3 : q.imK = 0 := by nlinarith
  rcases hre with h | h
  · left; ext <;> simp [h, h1, h2, h3]
  · right; ext <;> simp [h, h1, h2, h3]

/-- The elements of `D₂` have real part `0` or `±1`. -/
theorem re_of_mem_dicyclicQ_two {x : ℍˣ} (hx : x ∈ dicyclicQ 2) :
    (x : ℍ).re = 0 ∨ (x : ℍ).re = 1 ∨ (x : ℍ).re = -1 := by
  obtain ⟨c, hc, hx | hx⟩ := hx <;> rw [hx]
  · rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl <;> simp
  · left; exact re_coe_mul_qk c

/-- **`D₂` in `T`.** An element of `T` with real part `0` or `±1` lies in `D₂`. -/
theorem mem_dicyclicQ_two_of_re {x : ℍˣ} (hx : x ∈ cohenT)
    (hre : (x : ℍ).re = 0 ∨ (x : ℍ).re = 1 ∨ (x : ℍ).re = -1) : x ∈ dicyclicQ 2 := by
  rw [cohenT_eq_hurwitzUnits] at hx
  obtain ⟨⟨e, a, b, c, d, hq⟩, hq1⟩ := hx
  rcases hre with h0 | h1
  · -- real part `0`: then `x ∈ {±i, ±j, ±k}`.
    have hA : 2 * a + e = 0 := by
      have := congrArg (fun q : ℍ => q.re) hq
      simp only at this
      rw [h0] at this
      exact_mod_cast (by linarith : ((2 * a + e : ℤ) : ℝ) = 0)
    have hn : Quaternion.normSq (x : ℍ) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hq1, mul_one]
    rw [hq, Quaternion.normSq_def'] at hn
    simp only at hn
    obtain ⟨b', hb'⟩ : ∃ b', 2 * b + e = 2 * b' := ⟨b - a, by omega⟩
    obtain ⟨c', hc'⟩ : ∃ c', 2 * c + e = 2 * c' := ⟨c - a, by omega⟩
    obtain ⟨d', hd'⟩ : ∃ d', 2 * d + e = 2 * d' := ⟨d - a, by omega⟩
    rw [hA, hb', hc', hd'] at hn
    push_cast at hn
    have hn' : (b' * b' + c' * c' + d' * d' : ℤ) = 1 := by
      have : ((b' * b' + c' * c' + d' * d' : ℤ) : ℝ) = 1 := by push_cast; nlinarith
      exact_mod_cast this
    have sq1 : ∀ z : ℤ, z * z ≤ 1 → z = -1 ∨ z = 0 ∨ z = 1 := fun z h => by
      have : z ≤ 1 := by nlinarith
      have : -1 ≤ z := by nlinarith
      omega
    have nb := mul_self_nonneg b'; have nc := mul_self_nonneg c'; have nd := mul_self_nonneg d'
    have hval : (x : ℍ) = ⟨0, b', c', d'⟩ := by
      rw [hq, hA, hb', hc', hd']; ext <;> push_cast <;> ring
    rcases sq1 b' (by linarith) with rfl | rfl | rfl <;>
      rcases sq1 c' (by linarith) with rfl | rfl | rfl <;>
      rcases sq1 d' (by linarith) with rfl | rfl | rfl <;> norm_num at hn' <;> rw [Subgroup.mem_carrier.symm]
    · exact ⟨-Complex.I, negI_pow, Or.inl (by rw [hval]; ext <;> simp)⟩
    · exact ⟨Complex.I, by norm_num [pow_mul, Complex.I_sq], Or.inr (by rw [hval]; ext <;> simp [qk])⟩
    · exact ⟨-1, by norm_num, Or.inr (by rw [hval]; ext <;> simp [qk])⟩
    · exact ⟨1, by norm_num, Or.inr (by rw [hval]; ext <;> simp [qk])⟩
    · exact ⟨-Complex.I, negI_pow, Or.inr (by rw [hval]; ext <;> simp [qk])⟩
    · exact ⟨Complex.I, by norm_num [pow_mul, Complex.I_sq], Or.inl (by rw [hval]; ext <;> simp)⟩
  · rcases eq_one_or_neg_of_re hq1 h1 with h | h
    · exact ⟨1, by norm_num, Or.inl (by rw [h]; simp)⟩
    · exact ⟨-1, by norm_num, Or.inl (by rw [h]; ext <;> simp)⟩

theorem card_map_conj (H : Subgroup ℍˣ) (r : ℍˣ) :
    Nat.card (H.map (MulAut.conj r).toMonoidHom) = Nat.card H :=
  Subgroup.card_map_of_injective (MulAut.conj r).injective

/-- `T` contains two elements whose squares do not commute. -/
theorem cohenT_not_sq_comm : ¬ ∀ a ∈ cohenT, ∀ b ∈ cohenT, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 :=
  fun h => cohenT_sq_ne (h _ ωu_mem_cohenT _ (cohenT.mul_mem (cohenT.mul_mem iu_mem_cohenT
    ωu_mem_cohenT) (cohenT.inv_mem iu_mem_cohenT)))

theorem eq_one_or_neg_one_of_sq {x : ℍˣ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h' : (x : ℍ) * x = 1 := by rw [← pow_two, ← Units.val_pow_eq_pow_val, h, Units.val_one]
  have : ((x : ℍ) - 1) * ((x : ℍ) + 1) = 0 := by
    rw [sub_mul, mul_add, mul_add, h']; noncomm_ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact Or.inl (Units.ext (sub_eq_zero.mp h0))
  · exact Or.inr (Units.ext (by simpa using eq_neg_of_add_eq_zero_left h0))

/-- A subgroup conjugate to `C₂ = {±1}` is `C₂`. -/
theorem eq_cyclicQ_two_of_map {H : Subgroup ℍˣ} {r : ℍˣ}
    (h : H.map (MulAut.conj r).toMonoidHom = cyclicQ 2) : H = cyclicQ 2 := by
  have hpm : ∀ z ∈ cyclicQ 2, z = 1 ∨ z = -1 := by
    rintro z ⟨c, hc, hz⟩
    refine eq_one_or_neg_one_of_sq (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, hz, pow_two, ← coeComplex_mul, ← pow_two, hc]; rfl
  have hmem : ∀ z : ℍˣ, (z = 1 ∨ z = -1) → z ∈ cyclicQ 2 := by
    rintro z (rfl | rfl)
    · exact (cyclicQ 2).one_mem
    · exact ⟨-1, by norm_num, by ext <;> simp⟩
  have hcent : ∀ z : ℍˣ, (z = 1 ∨ z = -1) → ∀ s : ℍˣ, s * z * s⁻¹ = z := by
    rintro z (rfl | rfl) s <;> simp
  ext x
  constructor
  · intro hx
    have hx' : r * x * r⁻¹ ∈ cyclicQ 2 := by rw [← h]; exact ⟨x, hx, rfl⟩
    have h1 := hpm _ hx'
    have hc := hcent _ h1 r⁻¹
    rw [inv_inv] at hc
    have : x = r⁻¹ * (r * x * r⁻¹) * r := by group
    rw [this, hc]
    exact hmem _ h1
  · intro hx
    have h1 := hpm x hx
    rw [← h] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
    have hc := hcent _ h1 r⁻¹
    rw [inv_inv] at hc
    have : y = x := by rw [← hc, ← hyx]; group
    rw [← this]; exact hy

/-- **The normal subgroups of `T`**: `1, C₂, D₂, T`. -/
theorem normal_cohenT {H : Subgroup ℍˣ} (hHT : H ≤ cohenT)
    (hn : ∀ k ∈ cohenT, ∀ h ∈ H, k * h * k⁻¹ ∈ H) :
    H = ⊥ ∨ H = cyclicQ 2 ∨ H = dicyclicQ 2 ∨ H = cohenT := by
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHT)
  have hcard : Nat.card H ≤ 24 := card_cohenT ▸ Subgroup.card_le_of_le hHT
  rcases finite_subgroup_quaternion H with ⟨r, h⟩ | ⟨r, m, hm, h⟩ | hc
  · by_cases h3 : 3 ≤ Nat.card H
    · exact absurd (fun a ha b hb => sq_comm_of_normal_cyclicQ hn h3 h ha hb) cohenT_not_sq_comm
    · have hpos : 0 < Nat.card H := Nat.card_pos
      interval_cases hH : Nat.card H
      · left; exact Subgroup.eq_bot_of_card_eq H hH
      · right; left; exact eq_cyclicQ_two_of_map h
  · by_cases h3 : 3 ≤ m
    · exact absurd (fun a ha b hb => sq_comm_of_normal_dicyclicQ hn h3 h ha hb)
        cohenT_not_sq_comm
    · have hm2 : m = 2 := by omega
      subst hm2
      right; right; left
      have hle : H ≤ dicyclicQ 2 := fun x hx => by
        have hx' : r * x * r⁻¹ ∈ dicyclicQ 2 := by rw [← h]; exact ⟨x, hx, rfl⟩
        refine mem_dicyclicQ_two_of_re (hHT hx) ?_
        have := re_of_mem_dicyclicQ_two hx'
        rwa [show ((r * x * r⁻¹ : ℍˣ) : ℍ) = (r : ℍ) * x * (r : ℍ)⁻¹ by
          simp [Units.val_inv_eq_inv_val], re_conj _ _ r.ne_zero] at this
      have : Finite (dicyclicQ 2) := by
        have hfin : Finite (H.map (MulAut.conj r).toMonoidHom) := by
          rw [← SetLike.coe_sort_coe, Subgroup.coe_map]
          exact ((Set.toFinite (H : Set ℍˣ)).image _).to_subtype
        rwa [h] at hfin
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [← h, card_map_conj])
  · right; right; right
    exact Subgroup.eq_of_le_of_card_ge hHT (by rw [card_cohenT]; omega)

end NormalT

/-! ### Orders of `C₂` and `D₂` -/

section Orders

theorem card_cyclicQ_two_le : Nat.card (cyclicQ 2) ≤ 2 := by
  classical
  have hpm : ∀ z ∈ cyclicQ 2, z = 1 ∨ z = -1 := by
    rintro z ⟨c, hc, hz⟩
    refine eq_one_or_neg_one_of_sq (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, hz, pow_two, ← coeComplex_mul, ← pow_two, hc]; rfl
  let f : cyclicQ 2 → Bool := fun z => decide ((z : ℍˣ) = 1)
  have hneg : (-1 : ℍˣ) ≠ 1 := fun h => by
    have := congrArg (fun u : ℍˣ => (u : ℍ).re) h
    norm_num at this
  have hf : Function.Injective f := fun x y h => by
    rcases hpm x x.2 with hx | hx <;> rcases hpm y y.2 with hy | hy
    · exact Subtype.ext (hx.trans hy.symm)
    · simp only [f, hx, hy] at h; simp [hneg] at h
    · simp only [f, hx, hy] at h; simp [hneg] at h
    · exact Subtype.ext (hx.trans hy.symm)
  calc Nat.card (cyclicQ 2) ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf
    _ = 2 := by simp

/-- The twice coordinates of the elements of `D₂`. -/
def dicyclicTwoList : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0), (0, 0, 2, 0), (0, 0, -2, 0),
    (0, 0, 0, 2), (0, 0, 0, -2)}

theorem card_dicyclicQ_two_le : Nat.card (dicyclicQ 2) ≤ 8 := by
  have hT : dicyclicQ 2 ≤ hurwitzUnits := dicyclicQ_two_le_hurwitzUnits
  have hmem : ∀ x ∈ dicyclicQ 2, twice (x : ℍ) ∈ dicyclicTwoList := by
    intro x hx
    obtain ⟨hh, hn⟩ := hT hx
    have hl := twice_mem hh hn
    have hre := re_of_mem_dicyclicQ_two hx
    have hfst : (twice (x : ℍ)).1 = 0 ∨ (twice (x : ℍ)).1 = 2 ∨ (twice (x : ℍ)).1 = -2 := by
      simp only [twice]
      rcases hre with h | h | h <;> rw [h] <;> norm_num
    revert hl hfst
    generalize twice (x : ℍ) = v
    intro hl hfst
    simp only [hurwitzList, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h <;> subst h <;> simp_all [dicyclicTwoList]
  let f : dicyclicQ 2 → dicyclicTwoList := fun x => ⟨twice (x : ℍˣ), hmem x x.2⟩
  have hf : Function.Injective f := fun x y h => by
    have := congrArg Subtype.val h
    exact Subtype.ext (Units.ext (twice_injective (hT x.2).1 (hT y.2).1 this))
  calc Nat.card (dicyclicQ 2) ≤ Nat.card dicyclicTwoList := Nat.card_le_card_of_injective f hf
    _ = 8 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide

theorem twice_int (a b c d : ℤ) : twice (⟨a, b, c, d⟩ : ℍ) = (2 * a, 2 * b, 2 * c, 2 * d) := by
  have h : ∀ x : ℤ, ⌊2 * (x : ℝ)⌋ = 2 * x := fun x => by
    rw [show 2 * (x : ℝ) = ((2 * x : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
  simp only [twice, h]

theorem card_dicyclicQ_two : Nat.card (dicyclicQ 2) = 8 := by
  refine le_antisymm card_dicyclicQ_two_le ?_
  have hT : dicyclicQ 2 ≤ hurwitzUnits := dicyclicQ_two_le_hurwitzUnits
  have hmem : ∀ x ∈ dicyclicQ 2, twice (x : ℍ) ∈ dicyclicTwoList := by
    intro x hx
    obtain ⟨hh, hn⟩ := hT hx
    have hl := twice_mem hh hn
    have hre := re_of_mem_dicyclicQ_two hx
    have hfst : (twice (x : ℍ)).1 = 0 ∨ (twice (x : ℍ)).1 = 2 ∨ (twice (x : ℍ)).1 = -2 := by
      simp only [twice]
      rcases hre with h | h | h <;> rw [h] <;> norm_num
    revert hl hfst
    generalize twice (x : ℍ) = v
    intro hl hfst
    simp only [hurwitzList, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h <;> subst h <;> simp_all [dicyclicTwoList]
  let f : dicyclicQ 2 → dicyclicTwoList := fun x => ⟨twice (x : ℍˣ), hmem x x.2⟩
  have hne : ∀ {q : ℍ}, ‖q‖ = 1 → q ≠ 0 := fun hq h => by
    rw [h, norm_zero] at hq; exact zero_ne_one hq
  have hn : ∀ a b c d : ℤ, Quaternion.normSq (⟨a, b, c, d⟩ : ℍ) = 1 → ‖(⟨a, b, c, d⟩ : ℍ)‖ = 1 :=
    fun a b c d h => norm_eq_one_of_normSq h
  -- Preimages of the eight coordinate vectors.
  have hpre : ∀ (a b c d : ℤ) (z : ℂ) (hz : z ^ (2 * 2) = 1) (w : Bool),
      (⟨a, b, c, d⟩ : ℍ) = (if w then (z : ℍ) * qk else (z : ℍ)) →
      Quaternion.normSq (⟨a, b, c, d⟩ : ℍ) = 1 →
      ∃ x : dicyclicQ 2, twice ((x : ℍˣ) : ℍ) = (2 * a, 2 * b, 2 * c, 2 * d) := by
    intro a b c d z hz w hq hns
    refine ⟨⟨Units.mk0 _ (hne (hn a b c d hns)), z, hz, ?_⟩, by simp [twice_int]⟩
    cases w
    · exact Or.inl (by simpa using hq)
    · exact Or.inr (by simpa using hq)
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    simp only [dicyclicTwoList, Finset.mem_insert, Finset.mem_singleton] at hv
    have hI : Complex.I ^ (2 * 2) = 1 := by norm_num [pow_mul, Complex.I_sq]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, hx⟩ := hpre 1 0 0 0 1 (by norm_num) false (by ext <;> simp)
        (by rw [Quaternion.normSq_def']; norm_num)
      exact ⟨x, Subtype.ext (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := hpre (-1) 0 0 0 (-1) (by norm_num) false (by ext <;> simp)
        (by rw [Quaternion.normSq_def']; norm_num)
      exact ⟨x, Subtype.ext (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := hpre 0 1 0 0 Complex.I hI false (by ext <;> simp)
        (by rw [Quaternion.normSq_def']; norm_num)
      exact ⟨x, Subtype.ext (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := hpre 0 (-1) 0 0 (-Complex.I) negI_pow false (by ext <;> simp)
        (by rw [Quaternion.normSq_def']; norm_num)
      exact ⟨x, Subtype.ext (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := hpre 0 0 1 0 (-Complex.I) negI_pow true (by ext <;> simp [qk])
        (by rw [Quaternion.normSq_def']; norm_num)
      exact ⟨x, Subtype.ext (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := hpre 0 0 (-1) 0 Complex.I hI true (by ext <;> simp [qk])
        (by rw [Quaternion.normSq_def']; norm_num)
      exact ⟨x, Subtype.ext (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := hpre 0 0 0 1 1 (by norm_num) true (by ext <;> simp [qk])
        (by rw [Quaternion.normSq_def']; norm_num)
      exact ⟨x, Subtype.ext (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := hpre 0 0 0 (-1) (-1) (by norm_num) true (by ext <;> simp [qk])
        (by rw [Quaternion.normSq_def']; norm_num)
      exact ⟨x, Subtype.ext (by simpa using hx)⟩
  have := finite_hurwitzUnits
  have : Finite (dicyclicQ 2) := Finite.of_injective _ (Subgroup.inclusion_injective hT)
  calc 8 = Nat.card dicyclicTwoList := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
    _ ≤ Nat.card (dicyclicQ 2) := Nat.card_le_card_of_surjective f hsurj

end Orders

/-! ### The normal subgroups of `O` -/

section NormalO

theorem cohenT_le_cohenO : cohenT ≤ cohenO := cohenT_lt_cohenO.le

theorem cohenO_not_sq_comm : ¬ ∀ a ∈ cohenO, ∀ b ∈ cohenO, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 :=
  fun h => cohenT_not_sq_comm fun a ha b hb => h a (cohenT_le_cohenO ha) b (cohenT_le_cohenO hb)

/-- A subgroup of `O` meets `T` in at least half of its elements, since `O = T ∪ T η`. -/
theorem card_le_two_mul_inf {H : Subgroup ℍˣ} (hHO : H ≤ cohenO) :
    Nat.card H ≤ 2 * Nat.card (H ⊓ cohenT : Subgroup ℍˣ) := by
  classical
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHO)
  set S : Subgroup ℍˣ := H ⊓ cohenT
  have hSfin : (S : Set ℍˣ).Finite := Set.Finite.subset (Set.toFinite (H : Set ℍˣ)) fun x hx => hx.1
  by_cases hex : ∃ h₀ ∈ H, h₀ ∉ cohenT
  · obtain ⟨h₀, hh₀, hh₀T⟩ := hex
    have hcover : (H : Set ℍˣ) ⊆ (S : Set ℍˣ) ∪ (fun s => h₀ * s) '' (S : Set ℍˣ) := by
      intro h hh
      by_cases hT : h ∈ cohenT
      · exact Or.inl ⟨hh, hT⟩
      · right
        have h1 : h * ηu⁻¹ ∈ cohenT := (cohenO_le (hHO hh)).resolve_left hT
        have h2 : h₀ * ηu⁻¹ ∈ cohenT := (cohenO_le (hHO hh₀)).resolve_left hh₀T
        have h3 : h₀⁻¹ * h ∈ cohenT := by
          have := conj_ηu_inv_mem_cohenT (cohenT.mul_mem (cohenT.inv_mem h2) h1)
          convert this using 1; group
        exact ⟨h₀⁻¹ * h, ⟨H.mul_mem (H.inv_mem hh₀) hh, h3⟩, by group⟩
    change Nat.card (H : Set ℍˣ) ≤ 2 * Nat.card (S : Set ℍˣ)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    calc (H : Set ℍˣ).ncard ≤ ((S : Set ℍˣ) ∪ (fun s => h₀ * s) '' (S : Set ℍˣ)).ncard :=
          Set.ncard_le_ncard hcover (hSfin.union (hSfin.image _))
      _ ≤ (S : Set ℍˣ).ncard + ((fun s => h₀ * s) '' (S : Set ℍˣ)).ncard := Set.ncard_union_le _ _
      _ ≤ (S : Set ℍˣ).ncard + (S : Set ℍˣ).ncard :=
          Nat.add_le_add_left (Set.ncard_image_le hSfin) _
      _ = 2 * (S : Set ℍˣ).ncard := by ring
  · push Not at hex
    have : S = H := le_antisymm inf_le_left fun x hx => ⟨hx, hex x hx⟩
    rw [this]; omega

/-- **The normal subgroups of `O`**: `1, C₂, D₂, T, O`. -/
theorem normal_cohenO {H : Subgroup ℍˣ} (hHO : H ≤ cohenO)
    (hn : ∀ k ∈ cohenO, ∀ h ∈ H, k * h * k⁻¹ ∈ H) :
    H = ⊥ ∨ H = cyclicQ 2 ∨ H = dicyclicQ 2 ∨ H = cohenT ∨ H = cohenO := by
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHO)
  have hcard : Nat.card H ≤ 48 := card_cohenO ▸ Subgroup.card_le_of_le hHO
  set S : Subgroup ℍˣ := H ⊓ cohenT
  have hST : S ≤ cohenT := inf_le_right
  have hSn : ∀ k ∈ cohenT, ∀ h ∈ S, k * h * k⁻¹ ∈ S := fun k hk h hh =>
    ⟨hn k (cohenT_le_cohenO hk) h hh.1, cohenT.mul_mem (cohenT.mul_mem hk hh.2) (cohenT.inv_mem hk)⟩
  have hS := normal_cohenT hST hSn
  have h2 : Nat.card H ≤ 2 * Nat.card S := card_le_two_mul_inf hHO
  have hc2 := card_cyclicQ_two_le
  have hd2 := card_dicyclicQ_two
  have hbot : Nat.card (⊥ : Subgroup ℍˣ) = 1 := Subgroup.card_bot
  rcases finite_subgroup_quaternion H with ⟨r, h⟩ | ⟨r, m, hm, h⟩ | hc
  · by_cases h3 : 3 ≤ Nat.card H
    · exact absurd (fun a ha b hb => sq_comm_of_normal_cyclicQ hn h3 h ha hb) cohenO_not_sq_comm
    · have hpos : 0 < Nat.card H := Nat.card_pos
      interval_cases hH : Nat.card H
      · left; exact Subgroup.eq_bot_of_card_eq H hH
      · right; left; exact eq_cyclicQ_two_of_map h
  · by_cases h3 : 3 ≤ m
    · exact absurd (fun a ha b hb => sq_comm_of_normal_dicyclicQ hn h3 h ha hb)
        cohenO_not_sq_comm
    · have hm2 : m = 2 := by omega
      subst hm2
      have hH8 : Nat.card H = 8 := by rw [← card_map_conj H r, h, hd2]
      right; right; left
      rcases hS with hS | hS | hS | hS <;> rw [hS] at h2
      · rw [hbot] at h2; omega
      · omega
      · have hle : dicyclicQ 2 ≤ H := hS ▸ inf_le_left
        have : Finite (dicyclicQ 2) := Nat.finite_of_card_ne_zero (by omega)
        exact (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm
      · have hle : cohenT ≤ H := hS ▸ inf_le_left
        have := Subgroup.card_le_of_le hle
        rw [card_cohenT] at this; omega
  · right; right; right
    have hH24 : Nat.card H = 24 ∨ Nat.card H = 48 := by omega
    rcases hH24 with hH | hH
    · left
      rcases hS with hS | hS | hS | hS <;> rw [hS] at h2
      · rw [hbot] at h2; omega
      · omega
      · omega
      · have hle : cohenT ≤ H := hS ▸ inf_le_left
        exact (Subgroup.eq_of_le_of_card_ge hle (by rw [card_cohenT]; omega)).symm
    · right
      exact Subgroup.eq_of_le_of_card_ge hHO (by rw [card_cohenO]; omega)

end NormalO

/-! ### The normal subgroups of `I` -/

section NormalI

/-- The quaternions of `D₂`. -/
def dicyclicTwoSet : Set ℍ := (fun d : ℍˣ => (d : ℍ)) '' (dicyclicQ 2 : Set ℍˣ)

instance finite_dicyclicTwoSet : Finite dicyclicTwoSet := by
  have := finite_hurwitzUnits
  have : Finite (dicyclicQ 2) :=
    Finite.of_injective _ (Subgroup.inclusion_injective dicyclicQ_two_le_hurwitzUnits)
  exact ((Set.toFinite (dicyclicQ 2 : Set ℍˣ)).image _).to_subtype

theorem real_of_comm_dicyclicTwo (q : ℍ) (h : ∀ x ∈ dicyclicTwoSet, q * x = x * q) :
    ∃ r : ℝ, q = r := by
  have hI : ((Complex.I : ℂ) : ℍ) ∈ dicyclicTwoSet :=
    ⟨iu, iu_mem_dicyclicQ, rfl⟩
  have hk : qk ∈ dicyclicTwoSet :=
    ⟨Units.mk0 qk (by intro h0; have := congrArg (fun q : ℍ => q.imK) h0; simp [qk] at this),
      ⟨1, by norm_num, Or.inr (by simp)⟩, rfl⟩
  obtain ⟨c, rfl⟩ := exists_coe_of_comm (x := Complex.I) (by simp) (h _ hI)
  have h2 := h _ hk
  rw [qk_mul_coe] at h2
  have h3 := congrArg (fun q : ℍ => q.imK) h2
  have h4 := congrArg (fun q : ℍ => q.imJ) h2
  simp [qk] at h3 h4
  exact ⟨c.re, by ext <;> simp; linarith⟩

theorem conj_mem_dicyclicTwo_of_cohenT {g : ℍˣ} (hg : ∀ d ∈ dicyclicQ 2, g * d * g⁻¹ ∈ cohenT) :
    ∀ d ∈ dicyclicQ 2, g * d * g⁻¹ ∈ dicyclicQ 2 := by
  intro d hd
  refine mem_dicyclicQ_two_of_re (hg d hd) ?_
  have hval : ((g * d * g⁻¹ : ℍˣ) : ℍ) = (g : ℍ) * d * (g : ℍ)⁻¹ := by
    simp [Units.val_inv_eq_inv_val]
  rw [hval, re_conj _ _ g.ne_zero]
  exact re_of_mem_dicyclicQ_two hd

/-- **No group of order `120` normalizes `D₂`.** The normalizer of `D₂` among the unit quaternions
is finite and contains `O`, so it has order `48`. -/
theorem not_normalizes_dicyclicTwo {K : Subgroup ℍˣ} [Finite K] (hK : Nat.card K = 120)
    (hn : ∀ k ∈ K, ∀ d ∈ dicyclicQ 2, k * d * k⁻¹ ∈ dicyclicQ 2) : False := by
  set N := conjStab dicyclicTwoSet
  have hNfin := finite_conjStab dicyclicTwoSet real_of_comm_dicyclicTwo
  have hmemN : ∀ g : ℍˣ, ‖(g : ℍ)‖ = 1 → (∀ d ∈ dicyclicQ 2, g * d * g⁻¹ ∈ dicyclicQ 2) →
      g ∈ N := by
    intro g hg1 hg
    refine ⟨hg1, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨_, hg d hd, by simp [Units.val_inv_eq_inv_val]⟩
  have hON : cohenO ≤ N := by
    rw [cohenO, Subgroup.closure_le]
    rintro g (hg | hg)
    · refine hmemN g (norm_eq_one_of_finite hg) (conj_mem_dicyclicTwo_of_cohenT fun d hd => ?_)
      exact cohenT.mul_mem (cohenT.mul_mem hg (dicyclicQ_two_le_cohenT hd)) (cohenT.inv_mem hg)
    · rw [Set.mem_singleton_iff.mp hg]
      refine hmemN ηu (norm_eq_one_of_finite (K := cohenO) (Subgroup.subset_closure
        (Or.inr rfl))) (conj_mem_dicyclicTwo_of_cohenT fun d hd => ?_)
      exact conj_ηu_mem_cohenT (dicyclicQ_two_le_cohenT hd)
  have hKN : K ≤ N := fun k hk => hmemN k (norm_eq_one_of_finite hk) (hn k hk)
  have hTN : cohenT ≤ N := cohenT_le_cohenO.trans hON
  have hnc := not_conj_of_sq_ne (K := N) (hTN ωu_mem_cohenT) (hTN (cohenT.mul_mem
    (cohenT.mul_mem iu_mem_cohenT ωu_mem_cohenT) (cohenT.inv_mem iu_mem_cohenT))) cohenT_sq_ne
  have hcN := card_of_not_conj hnc
  have h48 : 48 ∣ Nat.card N := card_cohenO ▸ Subgroup.card_dvd_of_le hON
  have h120 : 120 ≤ Nat.card N := hK ▸ Subgroup.card_le_of_le hKN
  omega

theorem cohenI_not_sq_comm : ¬ ∀ a ∈ cohenI, ∀ b ∈ cohenI, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 :=
  fun h => cohenI_sq_ne (h _ σu_mem_cohenI _ (cohenI.mul_mem (cohenI.mul_mem iu_mem_cohenI
    σu_mem_cohenI) (cohenI.inv_mem iu_mem_cohenI)))

/-- `cyclicQ m` with `m ≤ 2` does not have `24` elements. -/
theorem card_cyclicQ_ne_of_le {m : ℕ} (hm : m ≤ 2) (h : Nat.card (cyclicQ m) = 24) : False := by
  interval_cases m
  · have : Infinite (cyclicQ 0) := Infinite.of_injective
      (fun n : ℕ => (⟨Units.mk0 (((n + 1 : ℕ) : ℂ) : ℍ) (by
        intro h0; have := congrArg (fun q : ℍ => q.re) h0
        exact (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) (by simpa using this)),
        ((n + 1 : ℕ) : ℂ), by simp, rfl⟩ : cyclicQ 0))
      (fun a b hab => by
        have := congrArg (fun z : cyclicQ 0 => ((z : ℍˣ) : ℍ).re) hab
        simp at this; exact_mod_cast this)
    rw [Nat.card_eq_zero_of_infinite] at h; omega
  · have : cyclicQ 1 = ⊥ := by
      ext x; constructor
      · rintro ⟨c, hc, hx⟩; rw [pow_one] at hc; subst hc; exact Units.ext (by simpa using hx)
      · rintro rfl; exact (cyclicQ 1).one_mem
    rw [this, Subgroup.card_bot] at h; omega
  · have := card_cyclicQ_two_le; omega

/-- `dicyclicQ m` with `m ≤ 2` does not have `24` or more elements. -/
theorem card_dicyclicQ_ne_of_le {m : ℕ} (hm : m ≤ 2) (h : 24 ≤ Nat.card (dicyclicQ m)) :
    False := by
  have hD := card_dicyclicQ_two
  have : Finite (dicyclicQ 2) := Nat.finite_of_card_ne_zero (by omega)
  interval_cases m
  · have : Infinite (dicyclicQ 0) := Infinite.of_injective
      (fun n : ℕ => (⟨Units.mk0 (((n + 1 : ℕ) : ℂ) : ℍ) (by
        intro h0; have := congrArg (fun q : ℍ => q.re) h0
        exact (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) (by simpa using this)),
        ((n + 1 : ℕ) : ℂ), by simp, Or.inl rfl⟩ : dicyclicQ 0))
      (fun a b hab => by
        have := congrArg (fun z : dicyclicQ 0 => ((z : ℍˣ) : ℍ).re) hab
        simp at this; exact_mod_cast this)
    rw [Nat.card_eq_zero_of_infinite] at h; omega
  · have hle : dicyclicQ 1 ≤ dicyclicQ 2 := by
      rintro x ⟨c, hc, hx⟩
      exact ⟨c, by rw [show 2 * 2 = 2 * 1 * 2 by ring, pow_mul, hc, one_pow], hx⟩
    have := Subgroup.card_le_of_le hle; omega
  · omega

/-- **The normal subgroups of `I`**: `1, C₂, I`. -/
theorem normal_cohenI {H : Subgroup ℍˣ} (hHI : H ≤ cohenI)
    (hn : ∀ k ∈ cohenI, ∀ h ∈ H, k * h * k⁻¹ ∈ H) :
    H = ⊥ ∨ H = cyclicQ 2 ∨ H = cohenI := by
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHI)
  have hdvd : Nat.card H ∣ 120 := card_cohenI ▸ Subgroup.card_dvd_of_le hHI
  -- A conjugate of `I` normalizing `D₂` is impossible.
  have hnorm : ∀ r : ℍˣ, (∀ k ∈ cohenI.map (MulAut.conj r).toMonoidHom, ∀ d ∈ dicyclicQ 2,
      k * d * k⁻¹ ∈ dicyclicQ 2) → False := fun r h => by
    have : Finite (cohenI : Set ℍˣ) := finite_cohenI
    have : Finite (cohenI.map (MulAut.conj r).toMonoidHom) := by
      rw [← SetLike.coe_sort_coe, Subgroup.coe_map]
      exact ((Set.toFinite (cohenI : Set ℍˣ)).image _).to_subtype
    exact not_normalizes_dicyclicTwo (by rw [card_map_conj, card_cohenI]) h
  -- Conjugates of elements of `I` normalize the conjugate of `H`.
  have hconj : ∀ r : ℍˣ, ∀ k ∈ cohenI.map (MulAut.conj r).toMonoidHom,
      ∀ d ∈ H.map (MulAut.conj r).toMonoidHom, k * d * k⁻¹ ∈ H.map (MulAut.conj r).toMonoidHom := by
    rintro r _ ⟨k, hk, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨k * h * k⁻¹, hn k hk h hh, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
  rcases finite_subgroup_quaternion H with ⟨r, h⟩ | ⟨r, m, hm, h⟩ | hc
  · by_cases h3 : 3 ≤ Nat.card H
    · exact absurd (fun a ha b hb => sq_comm_of_normal_cyclicQ hn h3 h ha hb) cohenI_not_sq_comm
    · have hpos : 0 < Nat.card H := Nat.card_pos
      interval_cases hH : Nat.card H
      · left; exact Subgroup.eq_bot_of_card_eq H hH
      · right; left; exact eq_cyclicQ_two_of_map h
  · by_cases h3 : 3 ≤ m
    · exact absurd (fun a ha b hb => sq_comm_of_normal_dicyclicQ hn h3 h ha hb)
        cohenI_not_sq_comm
    · have hm2 : m = 2 := by omega
      subst hm2
      exact (hnorm r fun k hk d hd => h ▸ hconj r k hk d (h ▸ hd)).elim
  · right; right
    rcases hc with hH | hH | hH
    · -- `|H| = 24`: `H` is conjugate to `T`, and then `I` normalizes `D₂`.
      exfalso
      rcases cohen_finite_subgroup H with ⟨r, m, h⟩ | ⟨r, m, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩
      · by_cases h3 : 3 ≤ m
        · exact cohenI_not_sq_comm fun a ha b hb => sq_comm_of_normal_cyclicQ hn h3 h ha hb
        · exact card_cyclicQ_ne_of_le (m := m) (by omega) (by rw [← h, card_map_conj, hH])
      · by_cases h3 : 3 ≤ m
        · exact cohenI_not_sq_comm fun a ha b hb => sq_comm_of_normal_dicyclicQ hn h3 h ha hb
        · exact card_dicyclicQ_ne_of_le (m := m) (by omega)
            (show Nat.card (dicyclicQ m) = 24 by rw [← h, card_map_conj, hH]).symm.le
      · refine hnorm r fun k hk => conj_mem_dicyclicTwo_of_cohenT fun d hd => ?_
        rw [← h]
        exact hconj r k hk d (h ▸ dicyclicQ_two_le_cohenT hd)
      · have := card_map_conj H r; rw [h, card_cohenO, hH] at this; omega
      · have := card_map_conj H r; rw [h, card_cohenI, hH] at this; omega
    · rw [hH] at hdvd; omega
    · exact Subgroup.eq_of_le_of_card_ge hHI (by rw [card_cohenI, hH])

end NormalI

end SymplecticReflectionGroup
