/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.RankTwoClassification

/-!
# The imprimitive groups of rank two with `K = I`

Cohen's Theorem 2.6 lists the proper groups `G(K, H, α)` up to conjugacy [Coh80, Theorem 2.6].
This file treats `K = I`, the binary icosahedral group. Its normal subgroups are `1`, `C₂` and `I`
(`SymplecticReflectionGroup.normal_cohenI`).

Cohen identifies the automorphisms of `I` through `Aut(A₅) ≅ S₅`. We avoid this. `I` is generated
by `σ` (order `10`) and `-ω` (order `6`), and `σ · (-ω)` has order `4`. A group of pairs with
`H ⊆ {±1}` maps these to elements `y₁, y₂` with `y₁⁵ = -1`, `y₂³ = -1` and `(y₁ y₂)² = -1`. Hence
`2 Re y₂ = 1`, `Re (y₁ y₂) = 0`, and `t = 2 Re y₁` satisfies `t² = t + 1`, so `t = ρ` or
`t = 1 - ρ`. By the rigidity of pairs of quaternions (`SymplecticReflectionGroup.exists_conj_of_re`),
`(y₁, y₂)` is conjugate to `(σ, -ω)` in the first case and to `(α(σ), α(-ω))` in the second, where
`α` is the automorphism induced by the Galois twist `√5 ↦ -√5`.

Used for the classification of the imprimitive groups of rank two
(`SymplecticReflectionGroup.cohen_rankTwo`). The argument for `H ⊆ {±1}` is our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### Elements of `I` -/

section Elements

theorem neg_one_ne_one_units : (-1 : ℍˣ) ≠ 1 := by
  intro h
  have := congrArg (fun z : ℍˣ => (z : ℍ).re) h
  norm_num at this

theorem σu_pow_five : σu ^ 5 = -1 := Units.ext (by simp [σu, qσ_pow_five])

theorem neg_ωu_pow_three_eq : (-ωu) ^ 3 = -1 := by
  rw [Odd.neg_pow (by decide), ωu_pow_three]

theorem σu_neg_ωu_sq : (σu * -ωu) ^ 2 = -1 := Units.ext (by
  have h2 := gr_sq
  simp only [Units.val_mul, Units.val_neg, σu, Units.val_mk0, ωu, qω, qσ, Units.val_one, pow_two]
  ext <;> simp <;> ring_nf; nlinarith [h2])

theorem two_re_σu : 2 * (σu : ℍ).re = gr := by simp [σu, qσ]; ring

theorem two_re_neg_ωu : 2 * ((-ωu : ℍˣ) : ℍ).re = 1 := by simp [ωu, qω]; norm_num

theorem σu_ne_one : σu ≠ 1 ∧ σu ≠ -1 := by
  have h := two_re_σu
  have h2 := gr_sq
  constructor <;> intro he <;> rw [he] at h <;> simp at h <;> nlinarith

theorem neg_ωu_ne_one : -ωu ≠ 1 ∧ -ωu ≠ -1 := by
  have h := two_re_neg_ωu
  constructor <;> intro he <;> rw [he] at h <;> norm_num at h

/-- `σ` and `-ω` neither commute nor anticommute. -/
theorem σu_neg_ωu_comm : σu * -ωu ≠ -ωu * σu ∧ σu * -ωu ≠ -(-ωu * σu) := by
  have h2 := gr_sq
  have h0 := gr_pos
  constructor <;> intro h
  · have := congrArg (fun z : ℍˣ => (z : ℍ).imI) h
    simp [σu, ωu, qσ, qω] at this
    linarith
  · have := congrArg (fun z : ℍˣ => (z : ℍ).imK) h
    simp [σu, ωu, qσ, qω] at this
    nlinarith

/-- A quaternion `x` of norm `1` with `x² = -1` is pure. -/
theorem re_eq_zero_of_sq {x : ℍ} (hx : Quaternion.normSq x = 1) (h : x * x = -1) : x.re = 0 := by
  have hsq := sq_eq_two_re_mul_sub_one hx
  rw [h] at hsq
  have h' : ((2 * x.re : ℝ) : ℍ) * x = 0 := by
    rw [eq_sub_iff_add_eq] at hsq; rw [← hsq]; simp
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
  rcases mul_eq_zero.mp h' with h0 | h0
  · have : 2 * x.re = 0 := Quaternion.coe_injective (by simpa using h0)
    linarith
  · exact absurd h0 hx0

theorem neg_ωu_mem_cohenI : -ωu ∈ cohenI := by
  have := cohenI.mul_mem (neg_one_mem_of iu_mem_cohenI) ωu_mem_cohenI
  rwa [neg_one_mul] at this

theorem normSq_of_mem_cohenI {y : ℍˣ} (hy : y ∈ cohenI) : Quaternion.normSq (y : ℍ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_eq_one_of_finite hy, one_mul]

end Elements

/-! ### Images of the generators -/

section Images

variable {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
  (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenI)
  (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1) (hm : ((-1 : ℍˣ), (-1 : ℍˣ)) ∈ A)

include hA hfst in
theorem snd_mem_cohenI_of {x y : ℍˣ} (h : (x, y) ∈ A) : y ∈ cohenI :=
  hfst ▸ ⟨_, hA _ h, rfl⟩

include hfst in
theorem exists_snd_of {x : ℍˣ} (hx : x ∈ cohenI) : ∃ y, (x, y) ∈ A := by
  rw [← hfst] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q.2, by simpa using hq⟩

include hH hm in
/-- Pairs `(x, ±1)` of `A` have `x = ±1`. -/
theorem eq_one_of_snd {x y : ℍˣ} (h : (x, y) ∈ A) (hy : y = 1 ∨ y = -1) : x = 1 ∨ x = -1 := by
  rcases hy with rfl | rfl
  · exact hH x h
  · have := A.mul_mem h hm
    simp only [Prod.mk_mul_mk, mul_neg, mul_one, neg_neg] at this
    rcases hH _ this with h1 | h1
    · right; rw [← neg_neg x, h1]
    · left; rw [← neg_neg x, h1, neg_neg]

include hA hH hm in
/-- Pairs `(-1, y)` of `A` have `y = ±1`. -/
theorem snd_eq_of_neg_one {y : ℍˣ} (h : ((-1 : ℍˣ), y) ∈ A) : y = 1 ∨ y = -1 := by
  have := A.mul_mem h hm
  simp only [Prod.mk_mul_mk, mul_neg, mul_one, neg_neg] at this
  have := hA _ this
  simp only [Prod.swap_prod_mk] at this
  rcases hH _ this with h1 | h1
  · right; rw [← neg_neg y, h1]
  · left; rw [← neg_neg y, h1, neg_neg]

include hA hfst hH hm in
/-- After a sign change, the images of `σ` and `-ω` satisfy `y₁⁵ = -1` and `y₂³ = -1`. -/
theorem exists_images :
    ∃ y₁ y₂ : ℍˣ, (σu, y₁) ∈ A ∧ (-ωu, y₂) ∈ A ∧ y₁ ^ 5 = -1 ∧ y₂ ^ 3 = -1 := by
  obtain ⟨y, hy⟩ := exists_snd_of hfst σu_mem_cohenI
  obtain ⟨y', hy'⟩ := exists_snd_of hfst neg_ωu_mem_cohenI
  have h5 : y ^ 5 = 1 ∨ y ^ 5 = -1 := by
    have := A.pow_mem hy 5
    simp only [Prod.pow_mk, σu_pow_five] at this
    exact snd_eq_of_neg_one hA hH hm this
  have h3 : y' ^ 3 = 1 ∨ y' ^ 3 = -1 := by
    have := A.pow_mem hy' 3
    simp only [Prod.pow_mk, neg_ωu_pow_three_eq] at this
    exact snd_eq_of_neg_one hA hH hm this
  refine ⟨-y ^ 6, -y' ^ 4, ?_, ?_, ?_, ?_⟩
  · have := A.mul_mem (A.pow_mem hy 6) hm
    simp only [Prod.pow_mk, Prod.mk_mul_mk, mul_neg, mul_one] at this
    convert this using 2
    rw [show 6 = 5 + 1 by rfl, pow_succ, σu_pow_five]; simp
  · have := A.mul_mem (A.pow_mem hy' 4) hm
    simp only [Prod.pow_mk, Prod.mk_mul_mk, mul_neg, mul_one] at this
    convert this using 2
    rw [show 4 = 3 + 1 by rfl, pow_succ, neg_ωu_pow_three_eq]; simp
  · rw [Odd.neg_pow (by decide), ← pow_mul, show 6 * 5 = 5 * 6 by rfl, pow_mul]
    rcases h5 with h | h <;> rw [h] <;> simp [Even.neg_one_pow (α := ℍˣ) (show Even 6 by decide)]
  · rw [Odd.neg_pow (by decide), ← pow_mul, show 4 * 3 = 3 * 4 by rfl, pow_mul]
    rcases h3 with h | h <;> rw [h] <;> simp [Even.neg_one_pow (α := ℍˣ) (show Even 4 by decide)]

include hA hfst hH hm in
/-- **The images of `σ` and `-ω`.** If `y₁⁵ = -1` and `y₂³ = -1`, then `2 Re y₁ ∈ {ρ, 1 - ρ}`,
`2 Re y₂ = 1`, `Re (y₁ y₂) = 0`, and `y₁`, `y₂` do not commute. -/
theorem images_facts {y₁ y₂ : ℍˣ} (h₁ : (σu, y₁) ∈ A) (h₂ : (-ωu, y₂) ∈ A) (hy₁ : y₁ ^ 5 = -1)
    (hy₂ : y₂ ^ 3 = -1) :
    Quaternion.normSq (y₁ : ℍ) = 1 ∧ Quaternion.normSq (y₂ : ℍ) = 1 ∧
      (2 * (y₁ : ℍ).re = gr ∨ 2 * (y₁ : ℍ).re = 1 - gr) ∧ 2 * (y₂ : ℍ).re = 1 ∧
      ((y₁ : ℍ) * y₂).re = 0 ∧ (y₁ : ℍ) * y₂ ≠ y₂ * y₁ := by
  have hn₁ := normSq_of_mem_cohenI (snd_mem_cohenI_of hA hfst h₁)
  have hn₂ := normSq_of_mem_cohenI (snd_mem_cohenI_of hA hfst h₂)
  have hne₁ : (y₁ : ℍ) ≠ -1 := fun h => by
    have : y₁ = -1 := Units.ext (by simpa using h)
    rcases eq_one_of_snd hH hm h₁ (Or.inr this) with h' | h'
    · exact σu_ne_one.1 h'
    · exact σu_ne_one.2 h'
  have hne₂ : (y₂ : ℍ) ≠ -1 := fun h => by
    have : y₂ = -1 := Units.ext (by simpa using h)
    rcases eq_one_of_snd hH hm h₂ (Or.inr this) with h' | h'
    · exact neg_ωu_ne_one.1 h'
    · exact neg_ωu_ne_one.2 h'
  have hp₁ : (y₁ : ℍ) ^ 5 = -1 := by
    have := congrArg Units.val hy₁; simpa using this
  have hp₂ : (y₂ : ℍ) ^ 3 = -1 := by
    have := congrArg Units.val hy₂; simpa using this
  refine ⟨hn₁, hn₂, ?_, two_re_of_pow_three hn₂ hp₂ hne₂, ?_, ?_⟩
  · have ht := two_re_sq_of_pow_five hn₁ hp₁ hne₁
    have h2 := gr_sq
    have : (2 * (y₁ : ℍ).re - gr) * (2 * (y₁ : ℍ).re - (1 - gr)) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · -- `(y₁ y₂)² = -1`
    have hsq : (y₁ * y₂) ^ 2 = -1 := by
      have := A.pow_mem (A.mul_mem h₁ h₂) 2
      simp only [Prod.mk_mul_mk, Prod.pow_mk, σu_neg_ωu_sq] at this
      rcases snd_eq_of_neg_one hA hH hm this with h | h
      · exfalso
        have hP := A.mul_mem h₁ h₂
        simp only [Prod.mk_mul_mk] at hP
        rcases eq_one_of_snd hH hm hP (eq_one_or_neg_one_of_sq h) with h' | h' <;>
          · have := σu_neg_ωu_sq
            rw [h'] at this
            simp at this
            exact neg_one_ne_one_units this.symm
      · exact h
    have hn : Quaternion.normSq ((y₁ : ℍ) * (y₂ : ℍ)) = 1 := by rw [map_mul, hn₁, hn₂, one_mul]
    refine re_eq_zero_of_sq hn ?_
    have := congrArg Units.val hsq
    simpa [pow_two] using this
  · intro hc
    have hc' : y₁ * y₂ = y₂ * y₁ := Units.ext (by simpa using hc)
    have := A.mul_mem (A.mul_mem (A.mul_mem h₁ h₂) (A.inv_mem h₁)) (A.inv_mem h₂)
    simp only [Prod.mk_mul_mk, Prod.inv_mk, hc'] at this
    rw [show y₂ * y₁ * y₁⁻¹ * y₂⁻¹ = 1 by group] at this
    rcases hH _ this with h | h
    · apply σu_neg_ωu_comm.1
      calc σu * -ωu = σu * -ωu * σu⁻¹ * (-ωu)⁻¹ * (-ωu * σu) := by group
        _ = -ωu * σu := by rw [h, one_mul]
    · apply σu_neg_ωu_comm.2
      calc σu * -ωu = σu * -ωu * σu⁻¹ * (-ωu)⁻¹ * (-ωu * σu) := by group
        _ = -(-ωu * σu) := by rw [h]; simp

include hA hH in
/-- Second coordinates are unique up to sign. -/
theorem snd_eq_or_neg {x y y' : ℍˣ} (h : (x, y) ∈ A) (h' : (x, y') ∈ A) : y' = y ∨ y' = -y := by
  have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
  have h1' := hA _ h1
  simp only [Prod.swap_prod_mk] at h1'
  rcases hH _ h1' with h2 | h2
  · left; exact (inv_mul_eq_one.mp h2).symm
  · right
    have : y' = y * (y⁻¹ * y') := by group
    rw [this, h2]; simp

end Images

/-! ### Conjugating the generators -/

section Conj

/-- Rigidity for unit quaternions, with a conjugating element of norm `1`. -/
theorem exists_unit_conj {x₁ x₂ y₁ y₂ : ℍˣ} (h1 : (x₁ : ℍ).re = (y₁ : ℍ).re)
    (h2 : (x₂ : ℍ).re = (y₂ : ℍ).re)
    (hn1 : Quaternion.normSq (x₁ : ℍ) = Quaternion.normSq (y₁ : ℍ))
    (hn2 : Quaternion.normSq (x₂ : ℍ) = Quaternion.normSq (y₂ : ℍ))
    (h12 : ((x₁ : ℍ) * x₂).re = ((y₁ : ℍ) * y₂).re) (hc : (x₁ : ℍ) * x₂ ≠ x₂ * x₁) :
    ∃ R : ℍˣ, ‖(R : ℍ)‖ = 1 ∧ R * x₁ * R⁻¹ = y₁ ∧ R * x₂ * R⁻¹ = y₂ := by
  obtain ⟨r, hr, hr1, hr2⟩ := exists_conj_of_re h1 h2 hn1 hn2 h12 hc
  have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  set r' : ℍ := ((‖r‖⁻¹ : ℝ) : ℍ) * r
  have hr' : r' ≠ 0 := mul_ne_zero (by
    intro h; have := congrArg (fun q : ℍ => q.re) h
    simp only [Quaternion.re_coe, Quaternion.re_zero] at this
    exact inv_ne_zero hpos.ne' this) hr
  have hconj : ∀ x y : ℍ, r * x = y * r → r' * x = y * r' := fun x y h => by
    simp only [r']; rw [mul_assoc, h, ← mul_assoc, Quaternion.coe_commutes, mul_assoc]
  refine ⟨Units.mk0 r' hr', ?_, ?_, ?_⟩
  · simp only [Units.val_mk0, r', norm_mul, Quaternion.norm_coe, Real.norm_eq_abs, abs_inv,
      abs_norm]
    exact inv_mul_cancel₀ hpos.ne'
  · rw [mul_inv_eq_iff_eq_mul]; exact Units.ext (hconj _ _ hr1)
  · rw [mul_inv_eq_iff_eq_mul]; exact Units.ext (hconj _ _ hr2)

theorem neg_one_mem_galPairs : ((-1 : ℍˣ), (-1 : ℍˣ)) ∈ galPairs := by
  have := mem_galPairs_of neg_one_mem_cohenIK
  have hg : gU (-1) = -1 := Units.ext (by simp [gU])
  rwa [hg, ιU_neg, map_one] at this

theorem galPairs_unique {x y y' : ℍˣ} (h : (x, y) ∈ galPairs) (h' : (x, y') ∈ galPairs) :
    y = y' := by
  have := galPairs.mul_mem (galPairs.inv_mem h) h'
  simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel] at this
  exact inv_mul_eq_one.mp (eq_one_of_mem_galPairs (swap_mem_galPairs _ this))

/-- `(I, 1, α)` is generated by `(σ, α(σ))` and `(-ω, α(-ω))`. -/
theorem galPairs_eq_closure :
    galPairs = Subgroup.closure {(σu, -(σu * iu)), (-ωu, σu * iu * σu * σu)} := by
  set C := Subgroup.closure ({(σu, -(σu * iu)), (-ωu, σu * iu * σu * σu)} : Set (ℍˣ × ℍˣ))
  have hC : C ≤ galPairs := by
    rw [Subgroup.closure_le]
    rintro p (rfl | rfl)
    · exact σu_mem_galPairs
    · exact ωu_mem_galPairs
  have hfstC : cohenI ≤ C.map (MonoidHom.fst ℍˣ ℍˣ) := by
    rw [cohenI_eq_closure, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨(σu, -(σu * iu)), Subgroup.subset_closure (by simp), rfl⟩
    · exact ⟨(-ωu, σu * iu * σu * σu), Subgroup.subset_closure (by simp), rfl⟩
  refine le_antisymm (fun p hp => ?_) hC
  have hx : p.1 ∈ cohenI := by rw [← map_fst_galPairs]; exact ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hqp⟩ := hfstC hx
  have hq' : (p.1, q.2) ∈ C := by rw [← hqp]; exact hq
  have := galPairs_unique (hC hq') (show (p.1, p.2) ∈ galPairs from hp)
  rw [show p = (p.1, q.2) from Prod.ext rfl this.symm]; exact hq'

theorem galPairs_images : (-(σu * iu)) ^ 5 = -1 ∧ (σu * iu * σu * σu) ^ 3 = -1 := by
  constructor
  · have := galPairs.pow_mem σu_mem_galPairs 5
    simp only [Prod.pow_mk, σu_pow_five] at this
    exact galPairs_unique this neg_one_mem_galPairs
  · have := galPairs.pow_mem ωu_mem_galPairs 3
    simp only [Prod.pow_mk, neg_ωu_pow_three_eq] at this
    exact galPairs_unique this neg_one_mem_galPairs

theorem two_re_galσ : 2 * ((-(σu * iu) : ℍˣ) : ℍ).re = 1 - gr := by
  simp [σu, qσ, val_iu]; ring

variable {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
  (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenI)
  (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1) (hm : ((-1 : ℍˣ), (-1 : ℍˣ)) ∈ A)

include hA hfst hH hm in
/-- **The two cases.** Up to conjugation by some `R` of norm `1`, a group of pairs with first
projection `I` and `H ⊆ {±1}` contains the pairs `(x, x)`, `x ∈ I`, or the pairs `(x, α(x))`. -/
theorem exists_conj_of_cohenI :
    ∃ R : ℍˣ, ‖(R : ℍ)‖ = 1 ∧ ((∀ x ∈ cohenI, (x, R * x * R⁻¹) ∈ A) ∨
      (∀ p ∈ galPairs, (p.1, R * p.2 * R⁻¹) ∈ A)) := by
  obtain ⟨y₁, y₂, h₁, h₂, hy₁, hy₂⟩ := exists_images hA hfst hH hm
  obtain ⟨hn₁, hn₂, ht | ht, hr₂, hr₁₂, -⟩ := images_facts hA hfst hH hm h₁ h₂ hy₁ hy₂
  · have hnσ := normSq_of_mem_cohenI σu_mem_cohenI
    have hnω := normSq_of_mem_cohenI neg_ωu_mem_cohenI
    have hre : ((σu : ℍ) * ((-ωu : ℍˣ) : ℍ)).re = 0 := by
      have h1 : Quaternion.normSq ((σu : ℍ) * ((-ωu : ℍˣ) : ℍ)) = 1 := by
        rw [map_mul, hnσ, hnω, one_mul]
      refine re_eq_zero_of_sq h1 ?_
      have := congrArg Units.val σu_neg_ωu_sq
      simpa [pow_two] using this
    have hcomm : (σu : ℍ) * ((-ωu : ℍˣ) : ℍ) ≠ ((-ωu : ℍˣ) : ℍ) * σu := fun h =>
      σu_neg_ωu_comm.1 (Units.ext (by simpa using h))
    obtain ⟨R, hR, hR1, hR2⟩ := exists_unit_conj (x₁ := σu) (x₂ := -ωu) (y₁ := y₁) (y₂ := y₂)
      (by linarith [two_re_σu]) (by linarith [two_re_neg_ωu]) (hnσ.trans hn₁.symm)
      (hnω.trans hn₂.symm) (hre.trans hr₁₂.symm) hcomm
    refine ⟨R, hR, Or.inl fun x hx => ?_⟩
    rw [cohenI_eq_closure] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [hR1]; exact h₁
      · rw [hR2]; exact h₂
    | one => rw [mul_one, mul_inv_cancel]; exact A.one_mem
    | mul x y _ _ hx hy =>
      have := A.mul_mem hx hy
      convert this using 1; simp only [Prod.mk_mul_mk]; congr 1; group
    | inv x _ hx =>
      have := A.inv_mem hx
      convert this using 1; simp only [Prod.inv_mk]; congr 1; group
  · obtain ⟨g5, g3⟩ := galPairs_images
    obtain ⟨hn₁', hn₂', -, hr₂', hr₁₂', hc'⟩ := images_facts swap_mem_galPairs map_fst_galPairs
      (fun h hh => Or.inl (eq_one_of_mem_galPairs hh)) neg_one_mem_galPairs σu_mem_galPairs
      ωu_mem_galPairs g5 g3
    obtain ⟨R, hR, hR1, hR2⟩ := exists_unit_conj (x₁ := -(σu * iu)) (x₂ := σu * iu * σu * σu)
      (y₁ := y₁) (y₂ := y₂) (by linarith [two_re_galσ]) (by linarith) (hn₁'.trans hn₁.symm)
      (hn₂'.trans hn₂.symm) (hr₁₂'.trans hr₁₂.symm) hc'
    refine ⟨R, hR, Or.inr fun p hp => ?_⟩
    rw [galPairs_eq_closure] at hp
    induction hp using Subgroup.closure_induction with
    | mem p hp =>
      rcases hp with rfl | rfl
      · show (σu, R * -(σu * iu) * R⁻¹) ∈ A
        rw [hR1]; exact h₁
      · show (-ωu, R * (σu * iu * σu * σu) * R⁻¹) ∈ A
        rw [hR2]; exact h₂
    | one =>
      simp only [Prod.fst_one, Prod.snd_one, mul_one, mul_inv_cancel]; exact A.one_mem
    | mul p q _ _ hp hq =>
      have := A.mul_mem hp hq
      convert this using 1; simp only [Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk]; congr 1; group
    | inv p _ hp =>
      have := A.inv_mem hp
      convert this using 1; simp only [Prod.fst_inv, Prod.snd_inv, Prod.inv_mk]; congr 1; group

end Conj

/-! ### Signs and generation -/

section Signs

/-- If `z x z⁻¹ = ±x` for all `x ∈ I`, then `z = ±1` (for `‖z‖ = 1`). The sign is `+` on the
elements `ω` and `σ²` of odd order, and these generate `I` together with `-1`. -/
theorem eq_one_or_neg_of_conj_sign_cohenI {z : ℍˣ} (hz : ‖(z : ℍ)‖ = 1)
    (h : ∀ x ∈ cohenI, z * x * z⁻¹ = x ∨ z * x * z⁻¹ = -x) : z = 1 ∨ z = -1 := by
  have hω : z * ωu * z⁻¹ = ωu := by
    rcases h _ ωu_mem_cohenI with h1 | h1
    · exact h1
    · exfalso
      have : (z * ωu * z⁻¹) ^ 3 = 1 := by rw [conj_pow, ωu_pow_three]; group
      rw [h1, Odd.neg_pow (by decide), ωu_pow_three] at this
      exact neg_one_ne_one_units this
  have hσ10 : (σu ^ 2) ^ 5 = 1 := by
    rw [← pow_mul, show 2 * 5 = 5 * 2 by rfl, pow_mul, σu_pow_five]; simp
  have hσ2 : z * σu ^ 2 * z⁻¹ = σu ^ 2 := by
    rcases h _ (cohenI.pow_mem σu_mem_cohenI 2) with h1 | h1
    · exact h1
    · exfalso
      have : (z * σu ^ 2 * z⁻¹) ^ 5 = 1 := by rw [conj_pow, hσ10]; group
      rw [h1, Odd.neg_pow (by decide), hσ10] at this
      exact neg_one_ne_one_units this
  have e : σu = -(σu ^ 2) ^ 3 := by
    rw [← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_succ, σu_pow_five]; simp
  have hσ : z * σu * z⁻¹ = σu := by
    calc z * σu * z⁻¹ = -(z * σu ^ 2 * z⁻¹) ^ 3 := by
          conv_lhs => rw [e]
          rw [conj_pow, mul_neg, neg_mul]
      _ = σu := by rw [hσ2, ← e]
  have hle : cohenI ≤ Subgroup.centralizer {z} := by
    rw [cohenI_eq_closure, Subgroup.closure_le]
    rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] <;>
      intro w hw <;> rw [Set.mem_singleton_iff.mp hw]
    · calc z * σu = z * σu * z⁻¹ * z := by group
        _ = σu * z := by rw [hσ]
    · rw [mul_neg, neg_mul]
      congr 1
      calc z * ωu = z * ωu * z⁻¹ * z := by group
        _ = ωu * z := by rw [hω]
  have hc : ∀ x ∈ cohenI, z * x = x * z := fun x hx =>
    Subgroup.mem_centralizer_iff.mp (hle hx) z rfl
  exact eq_one_or_neg_of_comm_ij hz (hc _ iu_mem_cohenI) (hc _ ju_mem_cohenI)

variable {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
  (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenI)
  (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1)

include hA hfst in
/-- **Generation by `L`.** The subgroup generated by `L = {x : (x, x⁻¹) ∈ A}` is normal in `I`;
if `L ⊄ {±1}`, it is `I`. -/
theorem cohenI_le_closure_of_mem {x : ℍˣ} (hx : (x, x⁻¹) ∈ A) (h1 : x ≠ 1) (h2 : x ≠ -1) :
    cohenI ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A} := by
  set N := Subgroup.closure {x | (x, x⁻¹) ∈ A}
  have hNI : N ≤ cohenI := by
    rw [Subgroup.closure_le]; intro y hy; rw [← hfst]; exact ⟨_, hy, rfl⟩
  have hL : ∀ k ∈ cohenI, ∀ y, (y, y⁻¹) ∈ A → k * y * k⁻¹ ∈ N := by
    intro k hk y hy
    obtain ⟨k', hk'⟩ := exists_snd_of hfst hk
    have hk'' := hA _ hk'
    simp only [Prod.swap_prod_mk] at hk''
    have e1 : (k * y * k'⁻¹, (k * y * k'⁻¹)⁻¹) ∈ A := by
      have := A.mul_mem (A.mul_mem hk' hy) (A.inv_mem hk'')
      convert this using 1; simp only [Prod.inv_mk, Prod.mk_mul_mk]; congr 1; group
    have e2 : (k * k'⁻¹, (k * k'⁻¹)⁻¹) ∈ A := by
      have := A.mul_mem hk' (A.inv_mem hk'')
      convert this using 1
    have := N.mul_mem (Subgroup.subset_closure e1) (N.inv_mem (Subgroup.subset_closure e2))
    convert this using 1; group
  have hn : ∀ k ∈ cohenI, ∀ h ∈ N, k * h * k⁻¹ ∈ N := by
    intro k hk h hh
    induction hh using Subgroup.closure_induction with
    | mem y hy => exact hL k hk y hy
    | one => simp
    | mul a b _ _ ha hb =>
      have := N.mul_mem ha hb; convert this using 1; group
    | inv a _ ha =>
      have := N.inv_mem ha; convert this using 1; group
  have hxN : x ∈ N := Subgroup.subset_closure hx
  rcases normal_cohenI hNI hn with h | h | h
  · rw [h] at hxN; exact absurd (Subgroup.mem_bot.mp hxN) h1
  · rw [h] at hxN
    rcases mem_cyclicQ_two_iff.mp hxN with h' | h'
    · exact absurd h' h1
    · exact absurd h' h2
  · exact h.ge

include hA hfst hH in
/-- **The first case.** If `(x, R x R⁻¹) ∈ A` for all `x ∈ I`, then `R ∈ I` and `R² = ±1`. -/
theorem mem_cohenI_sq_of {R : ℍˣ} (hR1 : ‖(R : ℍ)‖ = 1)
    (hR : ∀ x ∈ cohenI, (x, R * x * R⁻¹) ∈ A) : R ∈ cohenI ∧ (R ^ 2 = 1 ∨ R ^ 2 = -1) := by
  have hc : ∀ x ∈ cohenI, R * x * R⁻¹ ∈ cohenI := fun x hx =>
    snd_mem_cohenI_of hA hfst (hR x hx)
  refine ⟨mem_cohenI_of_conj hR1 hc, eq_one_or_neg_of_conj_sign_cohenI ?_ fun x hx => ?_⟩
  · rw [Units.val_pow_eq_pow_val, norm_pow, hR1, one_pow]
  · have h1 := hA _ (hR x hx)
    simp only [Prod.swap_prod_mk] at h1
    rcases snd_eq_or_neg hA hH h1 (hR _ (hc x hx)) with h2 | h2
    · left
      calc R ^ 2 * x * (R ^ 2)⁻¹ = R * (R * x * R⁻¹) * R⁻¹ := by rw [pow_two]; group
        _ = x := h2
    · right
      calc R ^ 2 * x * (R ^ 2)⁻¹ = R * (R * x * R⁻¹) * R⁻¹ := by rw [pow_two]; group
        _ = -x := h2

include hA hfst hH in
/-- **The second case.** If `(x, R α(x) R⁻¹) ∈ A` for all `x ∈ I`, then `R ∈ I` and
`α(R) = ±R⁻¹`. -/
theorem mem_galPairs_inv_of {R : ℍˣ} (hR1 : ‖(R : ℍ)‖ = 1)
    (hR : ∀ p ∈ galPairs, (p.1, R * p.2 * R⁻¹) ∈ A) :
    R ∈ cohenI ∧ ((R, R⁻¹) ∈ galPairs ∨ (R, -R⁻¹) ∈ galPairs) := by
  have hex : ∀ x ∈ cohenI, ∃ y, (x, y) ∈ galPairs := fun x hx => by
    rw [← map_fst_galPairs] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.2, hq⟩
  have hsnd : ∀ {x y : ℍˣ}, (x, y) ∈ galPairs → y ∈ cohenI := fun h => by
    rw [← map_fst_galPairs]; exact ⟨_, swap_mem_galPairs _ h, rfl⟩
  have hRI : R ∈ cohenI := mem_cohenI_of_conj hR1 fun x hx => by
    obtain ⟨u, hu⟩ := hex x hx
    have h1 : (u, R * x * R⁻¹) ∈ A := hR _ (swap_mem_galPairs _ hu)
    exact snd_mem_cohenI_of hA hfst h1
  obtain ⟨β, hβ⟩ := hex R hRI
  have hz1 : ‖((R * β : ℍˣ) : ℍ)‖ = 1 := norm_eq_one_of_finite (cohenI.mul_mem hRI (hsnd hβ))
  have hz := eq_one_or_neg_of_conj_sign_cohenI hz1 fun u hu => by
    obtain ⟨v, hv⟩ := hex u hu
    have h1 : (R * v * R⁻¹, u) ∈ A := hA _ (hR _ hv)
    have h2 : (R * v * R⁻¹, β * u * β⁻¹) ∈ galPairs := by
      have := galPairs.mul_mem (galPairs.mul_mem hβ (swap_mem_galPairs _ hv)) (galPairs.inv_mem hβ)
      simp only [Prod.swap_prod_mk, Prod.inv_mk, Prod.mk_mul_mk] at this
      exact this
    have h3 : (R * v * R⁻¹, R * (β * u * β⁻¹) * R⁻¹) ∈ A := hR _ h2
    have e : R * β * u * (R * β)⁻¹ = R * (β * u * β⁻¹) * R⁻¹ := by group
    rcases snd_eq_or_neg hA hH h1 h3 with h4 | h4
    · left; rw [e, h4]
    · right; rw [e, h4]
  refine ⟨hRI, ?_⟩
  rcases hz with h | h
  · left
    rw [show R⁻¹ = β by rw [← mul_eq_one_iff_inv_eq.mp h]] ; exact hβ
  · right
    rw [show -R⁻¹ = β by
      have : β = R⁻¹ * (R * β) := by group
      rw [this, h]; simp]
    exact hβ

end Signs

/-! ### The groups `(I, C₂, α)` -/

section GalC2

theorem exists_mem_galPairs {x : ℍˣ} (hx : x ∈ cohenI) : ∃ y, (x, y) ∈ galPairs := by
  rw [← map_fst_galPairs] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q.2, hq⟩

theorem neg_mem_galPairs {x y : ℍˣ} (h : (x, y) ∈ galPairs) : (-x, -y) ∈ galPairs := by
  have := galPairs.mul_mem h neg_one_mem_galPairs
  simp only [Prod.mk_mul_mk, mul_neg, mul_one] at this
  exact this

/-- **Cohen's pairs `(I, C₂, α)`**: the pairs `(x, ±α(x))`, `x ∈ I`. -/
noncomputable def galPairsC2 : Subgroup (ℍˣ × ℍˣ) where
  carrier := {p | p ∈ galPairs ∨ (p.1, -p.2) ∈ galPairs}
  one_mem' := Or.inl galPairs.one_mem
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hp hq
    simp only [Set.mem_ofPred_eq, Prod.mk_mul_mk] at hp hq ⊢
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact Or.inl (galPairs.mul_mem hp hq)
    · right; have := galPairs.mul_mem hp hq; simpa using this
    · right; have := galPairs.mul_mem hp hq; simpa using this
    · left; have := galPairs.mul_mem hp hq; simpa using this
  inv_mem' := by
    rintro ⟨x, y⟩ hp
    simp only [Set.mem_ofPred_eq, Prod.inv_mk] at hp ⊢
    rcases hp with hp | hp
    · exact Or.inl (galPairs.inv_mem hp)
    · right; have := galPairs.inv_mem hp; simpa using this

theorem swap_mem_galPairsC2 : ∀ p ∈ galPairsC2, p.swap ∈ galPairsC2 := by
  rintro ⟨x, y⟩ (hp | hp)
  · exact Or.inl (swap_mem_galPairs _ hp)
  · right
    have := neg_mem_galPairs (swap_mem_galPairs _ hp)
    simpa using this

theorem galPairs_le_galPairsC2 : galPairs ≤ galPairsC2 := fun _ h => Or.inl h

theorem map_fst_galPairsC2 : galPairsC2.map (MonoidHom.fst ℍˣ ℍˣ) = cohenI := by
  refine le_antisymm ?_ (map_fst_galPairs ▸ Subgroup.map_mono galPairs_le_galPairsC2)
  rintro _ ⟨⟨x, y⟩, hp | hp, rfl⟩
  · rw [← map_fst_galPairs]; exact ⟨_, hp, rfl⟩
  · rw [← map_fst_galPairs]; exact ⟨_, hp, rfl⟩

end GalC2

/-! ### The case theorems -/

section Cases

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])

include hfr in
/-- If `A` is the image of `B` under `(x, y) ↦ (x, R y R⁻¹)`, `‖R‖ = 1`, and `(R, R⁻¹) ∈ B`, then
`G(A)` and `G(B)` are conjugate. -/
theorem conj_of_map_conjPair {A B : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hB : ∀ p ∈ B, p.swap ∈ B) {R : ℍˣ} (hR : ‖(R : ℍ)‖ = 1) (hu : (R, R⁻¹) ∈ B)
    (hmap : B.map (conjPair 1 R) = A) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ B hB ↔ g ∈ pairGroup J e₁ e₂ A hA := by
  have hu' : ((1⁻¹ * R, R⁻¹ * 1) : ℍˣ × ℍˣ) ∈ B := by simpa using hu
  have hA' : ∀ q ∈ B.map (conjPair 1 R), q.swap ∈ B.map (conjPair 1 R) := hmap ▸ hA
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hB (by simp) hR hu' hA'
  have hwinv : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    change J (w.symm x) = w.symm (J x)
    apply w.injective
    rw [← hw, w.apply_symm_apply, w.apply_symm_apply]
  refine ⟨w⁻¹, hwinv, fun g => ?_⟩
  rw [← hwg, pairGroup_congr (hA' := hA) hmap]
  group

theorem neg_one_mem_cohenI : (-1 : ℍˣ) ∈ cohenI := neg_one_mem_of iu_mem_cohenI

include hfr in
/-- **Cohen's groups with `K = I`, `H = 1`** [Coh80, Theorem 2.6, Table I]. If a group of pairs
`A` has first projection `I`, contains no `(h, 1)` with `h ≠ 1`, and `L` generates `I`, then
`G(A)` is complex, or it is conjugate to `G(I, 1, α)`. In the first case `A` consists of the pairs
`(x, r x r⁻¹)` with `r ∈ I`, `r² = -1`. -/
theorem complex_or_conj_galPairs {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenI) (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1)
    (hgen : cohenI ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) ∨
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ galPairs swap_mem_galPairs ↔
        g ∈ pairGroup J e₁ e₂ A hA := by
  have hH' : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1 := fun h hh => Or.inl (hH h hh)
  have huniq : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y = y' := by
    intro x y y' h h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
    have h1' : (y⁻¹ * y', (1 : ℍˣ)) ∈ A := hA _ h1
    exact inv_mul_eq_one.mp (hH _ h1')
  have hmemI : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenI := fun h => hfst ▸ ⟨_, h, rfl⟩
  have hm : ((-1 : ℍˣ), (-1 : ℍˣ)) ∈ A := by
    obtain ⟨y, hy⟩ := exists_snd_of hfst neg_one_mem_cohenI
    have h2 : ((1 : ℍˣ), y ^ 2) ∈ A := by
      have := A.pow_mem hy 2
      simp only [Prod.pow_mk] at this
      rwa [show (-1 : ℍˣ) ^ 2 = 1 by simp] at this
    have h2' : (y ^ 2, (1 : ℍˣ)) ∈ A := hA _ h2
    rcases eq_one_or_neg_one_of_sq (hH _ h2') with rfl | rfl
    · exact absurd (hH _ hy) neg_one_ne_one_units
    · exact hy
  obtain ⟨R, hR1, hρ | hσ⟩ := exists_conj_of_cohenI hA hfst hH' hm
  · obtain ⟨-, hR2 | hR2⟩ := mem_cohenI_sq_of hA hfst hH' hR1 hρ
    · -- `R = ±1`: then `L ⊆ {±1}`
      exfalso
      have hRx : ∀ x, R * x * R⁻¹ = x := fun x => by
        rcases eq_one_or_neg_one_of_sq hR2 with rfl | rfl <;> simp
      have hle : Subgroup.closure {x | (x, x⁻¹) ∈ A} ≤ cyclicQ 2 := by
        rw [Subgroup.closure_le]
        intro x hx
        have h1 := hρ x (hmemI hx)
        rw [hRx] at h1
        have hxx : x⁻¹ = x := huniq hx h1
        refine mem_cyclicQ_two_iff.mpr (eq_one_or_neg_one_of_sq ?_)
        calc x ^ 2 = x * x⁻¹ := by rw [pow_two, hxx]
          _ = 1 := mul_inv_cancel x
      rcases mem_cyclicQ_two_iff.mp (hle (hgen σu_mem_cohenI)) with h | h
      · exact σu_ne_one.1 h
      · exact σu_ne_one.2 h
    · left
      exact isComplex_pairGroup_of_conj hfr hR2 hA fun p hp =>
        (huniq (show (p.1, p.2) ∈ A from hp) (hρ p.1 (hmemI hp))).symm ▸ rfl
  · obtain ⟨-, hinv | hneg⟩ := mem_galPairs_inv_of hA hfst hH' hR1 hσ
    · right
      have hmap : galPairs.map (conjPair 1 R) = A := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨⟨x', y'⟩, hp, hxy⟩
          rw [conjPair_apply, Prod.mk.injEq] at hxy
          obtain ⟨h1, h2⟩ := hxy
          simp only [one_mul, inv_one, mul_one] at h1
          subst h1 h2
          exact hσ _ hp
        · intro h
          obtain ⟨y', hy'⟩ := exists_mem_galPairs (hmemI h)
          refine ⟨(x, y'), hy', ?_⟩
          rw [conjPair_apply, huniq h (hσ _ hy')]
          simp
      exact conj_of_map_conjPair hfr hA swap_mem_galPairs hR1 hinv hmap
    · exact absurd hneg (not_mem_galPairs_neg_inv R)

include hfr in
/-- **Cohen's groups with `K = I`, `H = C₂`** [Coh80, Theorem 2.6, Table I]. If a group of pairs
`A` has first projection `I` and `H = {±1}`, then `G(A)` is conjugate to `G(I, C₂, 1)` or to
`G(I, C₂, α)`. -/
theorem conj_of_cohenI_C2 {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenI)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h = 1 ∨ h = -1) :
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (signedGraphK cohenI 1)
        (swap_mem_signedGraphK_one neg_one_mem_cohenI) ↔ g ∈ pairGroup J e₁ e₂ A hA) ∨
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ galPairsC2 swap_mem_galPairsC2 ↔
        g ∈ pairGroup J e₁ e₂ A hA := by
  have hH' : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1 := fun h hh => (hH h).mp hh
  have hmemI : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenI := fun h => hfst ▸ ⟨_, h, rfl⟩
  have hm1 : ((-1 : ℍˣ), (1 : ℍˣ)) ∈ A := (hH _).mpr (Or.inr rfl)
  have h1m : ((1 : ℍˣ), (-1 : ℍˣ)) ∈ A := hA _ hm1
  have hm : ((-1 : ℍˣ), (-1 : ℍˣ)) ∈ A := by simpa using A.mul_mem hm1 h1m
  have hsign : ∀ {x y : ℍˣ}, (x, y) ∈ A → (x, -y) ∈ A := fun h => by
    simpa using A.mul_mem h h1m
  obtain ⟨R, hR1, hρ | hσ⟩ := exists_conj_of_cohenI hA hfst hH' hm
  · obtain ⟨hRI, hR2⟩ := mem_cohenI_sq_of hA hfst hH' hR1 hρ
    left
    have hmap : (signedGraphK cohenI 1).map (conjPair 1 R) = A := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hxy⟩
        rw [conjPair_apply, Prod.mk.injEq] at hxy
        obtain ⟨h1, h2⟩ := hxy
        simp only [one_mul, inv_one, mul_one] at h1 hy'
        subst h1 h2
        rcases hy' with rfl | rfl
        · exact hρ _ hx'
        · have := hsign (hρ _ hx')
          simpa using this
      · intro h
        have hx := hmemI h
        rcases snd_eq_or_neg hA hH' (hρ x hx) h with hy | hy
        · refine ⟨(x, x), ⟨hx, Or.inl (by simp)⟩, ?_⟩
          rw [conjPair_apply, hy]; simp
        · refine ⟨(x, -x), ⟨hx, Or.inr (by simp)⟩, ?_⟩
          rw [conjPair_apply, hy]; simp
    have hu : (R, R⁻¹) ∈ signedGraphK cohenI 1 := by
      refine ⟨hRI, ?_⟩
      simp only [one_mul, inv_one, mul_one]
      rcases hR2 with h | h
      · left; exact inv_eq_of_mul_eq_one_right (by rw [← pow_two, h])
      · right; exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, h]; simp)
    exact conj_of_map_conjPair hfr hA _ hR1 hu hmap
  · obtain ⟨-, hinv⟩ := mem_galPairs_inv_of hA hfst hH' hR1 hσ
    right
    have hmap : galPairsC2.map (conjPair 1 R) = A := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨⟨x', y'⟩, hp, hxy⟩
        rw [conjPair_apply, Prod.mk.injEq] at hxy
        obtain ⟨h1, h2⟩ := hxy
        simp only [one_mul, inv_one, mul_one] at h1
        subst h1 h2
        rcases hp with hp | hp
        · exact hσ _ hp
        · have := hsign (hσ _ hp)
          simpa using this
      · intro h
        obtain ⟨v, hv⟩ := exists_mem_galPairs (hmemI h)
        rcases snd_eq_or_neg hA hH' (hσ _ hv) h with hy | hy
        · refine ⟨(x, v), Or.inl hv, ?_⟩
          rw [conjPair_apply, hy]; simp
        · refine ⟨(x, -v), Or.inr (by simpa using hv), ?_⟩
          rw [conjPair_apply, hy]; simp
    have hu : (R, R⁻¹) ∈ galPairsC2 := by
      rcases hinv with h | h
      · exact Or.inl h
      · exact Or.inr h
    exact conj_of_map_conjPair hfr hA _ hR1 hu hmap

end Cases

/-! ### Proper groups and the classification for `K = I` -/

section Proper

theorem iu_inv : iu⁻¹ = -iu :=
  inv_eq_of_mul_eq_one_right (Units.ext (by rw [Units.val_mul, Units.val_neg, val_iu]; ext <;> simp))

theorem iu_ne_one : iu ≠ 1 ∧ iu ≠ -1 := by
  constructor <;> intro h <;> have := congrArg (fun z : ℍˣ => (z : ℍ).re) h <;>
    simp [val_iu] at this

theorem iu_mem_galPairs : (iu, iu⁻¹) ∈ galPairs := by
  have := mem_galPairs_of (Subgroup.subset_closure (by simp) : iKu ∈ cohenIK)
  rwa [gU_iKu, ιU_neg, ιU_iKu, ← iu_inv] at this

theorem isOfFinOrder_of_fst {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K : Subgroup ℍˣ} [Finite K] (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) :
    ∀ p ∈ A, IsOfFinOrder p := by
  intro p hp
  have h1 : p.1 ∈ K := hfst ▸ ⟨p, hp, rfl⟩
  have h2 : p.2 ∈ K := hfst ▸ ⟨p.swap, hA p hp, rfl⟩
  have o1 := K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨p.1, h1⟩ : K))
  have o2 := K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨p.2, h2⟩ : K))
  obtain ⟨m, hm, hpm⟩ := isOfFinOrder_iff_pow_eq_one.mp o1
  obtain ⟨n, hn, hpn⟩ := isOfFinOrder_iff_pow_eq_one.mp o2
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m * n, Nat.mul_pos hm hn, Prod.ext ?_ ?_⟩
  · change p.1 ^ (m * n) = 1; rw [pow_mul, show p.1 ^ m = 1 from hpm, one_pow]
  · change p.2 ^ (m * n) = 1; rw [mul_comm, pow_mul, show p.2 ^ n = 1 from hpn, one_pow]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])

include hfr in
/-- **`G(I, 1, α)` is a proper symplectic reflection group.** It contains `(σ, α(σ))` with
`Re σ = ρ/2 ≠ (1 - ρ)/2 = Re α(σ)`. -/
theorem galPairs_proper [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ galPairs swap_mem_galPairs) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ galPairs swap_mem_galPairs :
      Set (V ≃ₗᵢ[ℂ] V))) := by
  refine ⟨isSymplecticReflectionGroup_pairGroup hfr _ map_fst_galPairs
    (cohenI_le_closure_of_mem swap_mem_galPairs map_fst_galPairs iu_mem_galPairs iu_ne_one.1
      iu_ne_one.2),
    not_isComplex_pairGroup_of_re_ne hfr _ (isOfFinOrder_of_fst swap_mem_galPairs map_fst_galPairs)
      σu_mem_galPairs ?_ ⟨_, iu_mem_galPairs⟩ (exists_mem_galPairs ju_mem_cohenI) adjoin_iu_ju⟩
  intro h
  have h1 := two_re_σu
  have h2 := two_re_galσ
  have h3 := gr_sq
  rw [h] at h1
  nlinarith

include hfr in
/-- **`G(I, C₂, 1)` is a proper symplectic reflection group.** -/
theorem signedGraphK_cohenI_proper [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ (signedGraphK cohenI 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenI)) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ (signedGraphK cohenI 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenI) : Set (V ≃ₗᵢ[ℂ] V))) :=
  ⟨isSymplecticReflectionGroup_pairGroup hfr _ (map_fst_signedGraphK _ _)
      (cohenI_le_closure_of_mem (swap_mem_signedGraphK_one neg_one_mem_cohenI)
        (map_fst_signedGraphK _ _)
        (⟨iu_mem_cohenI, Or.inr (by simp [iu_inv])⟩ : (iu, iu⁻¹) ∈ signedGraphK cohenI 1)
        iu_ne_one.1 iu_ne_one.2),
    not_isComplex_of_neg_one_mem hfr _ (map_fst_signedGraphK _ _) iu_mem_cohenI ju_mem_cohenI
      ⟨neg_one_mem_cohenI, Or.inr (by simp)⟩⟩

include hfr in
/-- **`G(I, C₂, α)` is a proper symplectic reflection group.** -/
theorem galPairsC2_proper [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ galPairsC2 swap_mem_galPairsC2) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ galPairsC2 swap_mem_galPairsC2 :
      Set (V ≃ₗᵢ[ℂ] V))) :=
  ⟨isSymplecticReflectionGroup_pairGroup hfr _ map_fst_galPairsC2
      (cohenI_le_closure_of_mem swap_mem_galPairsC2 map_fst_galPairsC2
        (galPairs_le_galPairsC2 iu_mem_galPairs) iu_ne_one.1 iu_ne_one.2),
    not_isComplex_of_neg_one_mem hfr _ map_fst_galPairsC2 iu_mem_cohenI ju_mem_cohenI
      (Or.inr (by simpa using neg_one_mem_galPairs))⟩

include hfr in
/-- `|G(I, I, 1)| = 2 · 120 · 120 = 28800`. -/
theorem card_khPairs_cohenI [FiniteDimensional ℂ V]
    {hn : ∀ t ∈ cohenI, ∀ h ∈ cohenI, t * h * t⁻¹ ∈ cohenI}
    {hc : ∀ x ∈ cohenI, ∀ y ∈ cohenI, x * y * x⁻¹ * y⁻¹ ∈ cohenI} :
    Nat.card (pairGroup J e₁ e₂ (khPairs cohenI cohenI hn hc) swap_mem_khPairs) = 28800 := by
  rw [(card_pairGroup hfr _ map_fst_khPairs (H := cohenI) fun h =>
    ⟨fun hh => ⟨hh, cohenI.one_mem, by simpa using hh⟩, fun hh => hh.1⟩).2, card_cohenI]

include hfr in
/-- **Classification for `K = I`** [Coh80, Theorem 2.6, Table I]. Let `A` be a group of pairs
with first projection `I` such that `L` generates `I`. Then `G(A)` is complex, or it is conjugate
to `G(I, 1, α)`, to `G(I, C₂, 1)` or to `G(I, C₂, α)`, or `A` is `(I, I, 1)`. -/
theorem classification_cohenI {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenI)
    (hgen : cohenI ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) ∨
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ galPairs swap_mem_galPairs ↔
        g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (signedGraphK cohenI 1)
        (swap_mem_signedGraphK_one neg_one_mem_cohenI) ↔ g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ galPairsC2 swap_mem_galPairsC2 ↔
        g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ hn hc, A = khPairs cohenI cohenI hn hc) := by
  have hmemI : ∀ {q : ℍˣ × ℍˣ}, q ∈ A → q.1 ∈ cohenI := fun {q} h => hfst ▸ ⟨q, h, rfl⟩
  let Hs : Subgroup ℍˣ :=
    { carrier := {h | (h, 1) ∈ A}
      one_mem' := A.one_mem
      mul_mem' := fun ha hb => by simpa using A.mul_mem ha hb
      inv_mem' := fun ha => by simpa using A.inv_mem ha }
  have hHI : Hs ≤ cohenI := fun h hh => hmemI hh
  have hHn : ∀ k ∈ cohenI, ∀ h ∈ Hs, k * h * k⁻¹ ∈ Hs := by
    intro k hk h hh
    rw [← hfst] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    have := A.mul_mem (A.mul_mem hq hh) (A.inv_mem hq)
    change (q.1 * h * q.1⁻¹, 1) ∈ A
    convert this using 1
    refine Prod.ext rfl ?_
    simp
  have hHs : ∀ h, (h, 1) ∈ A ↔ h ∈ Hs := fun h => Iff.rfl
  rcases normal_cohenI hHI hHn with h | h | h
  · rcases complex_or_conj_galPairs hfr hA hfst (fun x hx => by
      have : x ∈ Hs := hx
      rwa [h, Subgroup.mem_bot] at this) hgen with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rcases conj_of_cohenI_C2 hfr hA hfst (fun x => by rw [hHs, h, mem_cyclicQ_two_iff]) with
      h1 | h1
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · obtain ⟨hn, hc, he⟩ := classification_abelian_OI hA (Or.inr (Or.inr ⟨rfl, rfl⟩)) hfst
      (fun x => by rw [hHs, h]) hgen
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hn, hc, he⟩)))

end Proper

end SymplecticReflectionGroup
