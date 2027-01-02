/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.AbelianNormalInvariants
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MonomialMatrix

/-!
# Abelian normal subgroups of groups of monomial matrices

Let `G` be a group of monomial matrices of size at least two over a group `D`, and `N` an abelian
normal subgroup of `G`. If `G` contains, for every position, a diagonal matrix with entry `h` there
and `1` elsewhere, and `h² ≠ 1`, then `N` consists of diagonal matrices
(`MonomialMatrix.perm_eq_one_of_isAbelianNormal`). The proof compares an element of `N` with its
conjugate by such a diagonal matrix, as for the groups `G(m, p, n)` in
`ComplexReflectionGroup.le_diagonalPart_of_isAbelianNormal`.

The proofs are our own.
-/

@[expose] public section

open scoped Quaternion

namespace MonomialMatrix

variable {ι D : Type*} [Group D] {G : Subgroup (MonomialMatrix ι D)}

/-- An element `x` of an abelian normal subgroup commutes with the diagonal matrix
`t⁻¹ x⁻¹ t x`, for every diagonal matrix `t` of `G`. -/
theorem commute_diag_of_isAbelianNormal {N : Subgroup G} (hN : N.IsAbelianNormal) {x : G}
    (hx : x ∈ N) {t : ι → D} (ht : diag t ∈ G) :
    Commute (x : MonomialMatrix ι D)
      (diag fun i => x.1.entry i * t (x.1.perm i) * (x.1.entry i)⁻¹ * (t i)⁻¹) := by
  set d : G := ⟨diag t, ht⟩
  have h1 : Commute x (d⁻¹ * x⁻¹ * d * x) := by
    have h2 := hN.1.conj_mem _ (N.inv_mem hx) d⁻¹
    rw [inv_inv] at h2
    exact (hN.2 x hx _ h2).mul_right (Commute.refl x)
  have h3 := h1.map G.subtype
  have h4 : G.subtype (d⁻¹ * x⁻¹ * d * x) =
      diag fun i => x.1.entry i * t (x.1.perm i) * (x.1.entry i)⁻¹ * (t i)⁻¹ := by
    change (diag t)⁻¹ * x.1⁻¹ * diag t * x.1 = _
    refine ext' (by simp) fun i => ?_
    simp [mul_assoc]
  rw [h4] at h3
  exact h3

/-- The relation between the entries of `x ∈ N` and of a diagonal matrix `t`. -/
theorem relation_of_isAbelianNormal {N : Subgroup G} (hN : N.IsAbelianNormal) {x : G}
    (hx : x ∈ N) {t : ι → D} (ht : diag t ∈ G) (i : ι) :
    x.1.entry i * t (x.1.perm i) * (x.1.entry i)⁻¹ * (t i)⁻¹ * x.1.entry i =
      x.1.entry i * (x.1.entry (x.1.perm i) * t (x.1.perm (x.1.perm i)) *
        (x.1.entry (x.1.perm i))⁻¹ * (t (x.1.perm i))⁻¹) :=
  commute_diag_iff.mp (commute_diag_of_isAbelianNormal hN hx ht) i

variable [DecidableEq ι]

/-- If `diag (1, …, h, …, 1) ∈ G` with `h ≠ 1` at the position `i`, then the square of the
permutation of `x ∈ N` fixes `i`. -/
theorem perm_perm_of_isAbelianNormal {N : Subgroup G} (hN : N.IsAbelianNormal) {x : G}
    (hx : x ∈ N) {i : ι} {h : D} (hh : h ≠ 1) (ht : diag (Pi.mulSingle i h) ∈ G) :
    x.1.perm (x.1.perm i) = i := by
  by_contra hne
  have hi : x.1.perm i ≠ i := fun h0 => hne (by rw [h0, h0])
  have := relation_of_isAbelianNormal hN hx ht i
  rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_same] at this
  apply hh
  simpa using this

/-- **Abelian normal subgroups are diagonal.** Let `h² ≠ 1` and suppose that `G` contains the
diagonal matrices with entry `h` at one position and `1` elsewhere. Then an abelian normal subgroup
of `G` consists of diagonal matrices. -/
theorem perm_eq_one_of_isAbelianNormal {N : Subgroup G} (hN : N.IsAbelianNormal) {x : G}
    (hx : x ∈ N) {h : D} (hh : h ^ 2 ≠ 1) (ht : ∀ i, diag (Pi.mulSingle i h) ∈ G) :
    x.1.perm = 1 := by
  refine Equiv.ext fun i => ?_
  by_contra hi
  change x.1.perm i ≠ i at hi
  have hh1 : h ≠ 1 := fun h0 => hh (by rw [h0, one_pow])
  have h2 := perm_perm_of_isAbelianNormal hN hx hh1 (ht i)
  have h3 := relation_of_isAbelianNormal hN hx (ht (x.1.perm i)) i
  have h4 := relation_of_isAbelianNormal hN hx (ht i) i
  rw [h2, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hi.symm] at h3
  rw [h2, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hi] at h4
  -- `h3 : u h u⁻¹ u = u h⁻¹`
  apply hh
  have h5 : x.1.entry i * h = x.1.entry i * h⁻¹ := by simpa [mul_assoc] using h3
  rw [pow_two, ← eq_inv_iff_mul_eq_one]
  exact mul_left_cancel h5

omit [DecidableEq ι] in
/-- The entries at a position of the elements of a diagonal abelian normal subgroup commute with
their conjugates by the entries of diagonal matrices of `G`. -/
theorem commute_entry_conj {N : Subgroup G} (hN : N.IsAbelianNormal) {x : G} (hx : x ∈ N)
    (hx1 : x.1.perm = 1) {t : ι → D} (ht : diag t ∈ G) (i : ι) :
    Commute (x.1.entry i) (t i * x.1.entry i * (t i)⁻¹) := by
  have h1 := hN.1.conj_mem x hx ⟨diag t, ht⟩⁻¹
  have h2 := (hN.2 x hx _ h1).map G.subtype
  rw [commute_iff] at h2
  have h3 := h2.2 i
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, InvMemClass.coe_inv, inv_inv, mul_entry,
    inv_entry, diag_entry, diag_perm, mul_perm, inv_perm, hx1, inv_one, mul_one,
    Equiv.Perm.one_apply] at h3
  simpa [Commute, SemiconjBy, mul_assoc] using h3.symm

end MonomialMatrix

namespace SymplecticReflectionGroup

open Quaternion

/-- A quaternion commuting with a non-real quaternion `x` is a real linear combination of `1` and
`x`. -/
theorem exists_eq_add_mul_of_comm {x y : ℍ} (hx : ¬ (x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0))
    (h : x * y = y * x) : ∃ β : ℝ, y = ((y.re - β * x.re : ℝ) : ℍ) + (β : ℍ) * x := by
  have h1 := congrArg (fun q : ℍ => q.imI) h
  have h2 := congrArg (fun q : ℍ => q.imJ) h
  have h3 := congrArg (fun q : ℍ => q.imK) h
  simp only [imI_mul, imJ_mul, imK_mul] at h1 h2 h3
  have hn : x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 ≠ 0 := fun h0 => hx
    ⟨by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK],
      by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK],
      by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * (x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) =
      x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK :=
    ⟨_, div_mul_cancel₀ _ hn⟩
  refine ⟨β, ?_⟩
  ext
  · simp
  · simp only [imI_add, imI_coe, imI_mul, re_coe, imJ_coe, imK_coe]
    refine mul_right_cancel₀ hn ?_
    linear_combination (-x.imJ / 2) * h3 + (x.imK / 2) * h2 - x.imI * hβ
  · simp only [imJ_add, imJ_coe, imJ_mul, re_coe, imI_coe, imK_coe]
    refine mul_right_cancel₀ hn ?_
    linear_combination (x.imI / 2) * h3 + (-x.imK / 2) * h1 - x.imJ * hβ
  · simp only [imK_add, imK_coe, imK_mul, re_coe, imI_coe, imJ_coe]
    refine mul_right_cancel₀ hn ?_
    linear_combination (-x.imI / 2) * h2 + (x.imJ / 2) * h1 - x.imK * hβ

/-- Two quaternions commuting with a non-real quaternion commute. -/
theorem comm_of_comm {x y z : ℍ} (hx : ¬ (x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0))
    (hy : x * y = y * x) (hz : x * z = z * x) : y * z = z * y := by
  obtain ⟨β, h⟩ := exists_eq_add_mul_of_comm hx hy
  rw [h, add_mul, mul_add, mul_assoc, hz, Quaternion.coe_commutes, ← mul_assoc, ← mul_assoc,
    Quaternion.coe_commutes β z]

/-- A unit quaternion `x` which commutes with all its conjugates under `K` is `±1`, unless the
squares of the elements of `K` commute. -/
theorem eq_one_or_neg_one_of_commute_conj {K : Subgroup ℍˣ}
    (hK : ¬ ∀ a ∈ K, ∀ b ∈ K, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2) {x : ℍˣ} (hx1 : ‖(x : ℍ)‖ = 1)
    (hx : ∀ k ∈ K, Commute x (k * x * k⁻¹)) : x = 1 ∨ x = -1 := by
  by_cases h0 : (x : ℍ).imI = 0 ∧ (x : ℍ).imJ = 0 ∧ (x : ℍ).imK = 0
  · have hr : (x : ℍ).re ^ 2 = 1 := by
      have : Quaternion.normSq (x : ℍ) = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hx1, mul_one]
      rw [Quaternion.normSq_def'] at this
      simpa [h0.1, h0.2.1, h0.2.2] using this
    rw [pow_two, mul_self_eq_one_iff] at hr
    rcases eq_one_or_neg_of_re hx1 hr with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · refine absurd (fun a ha b hb => Units.ext ?_) hK
    have hsq : ∀ k ∈ K, (x : ℍ) * ((k ^ 2 : ℍˣ) : ℍ) = ((k ^ 2 : ℍˣ) : ℍ) * x := by
      intro k hk
      have hc := congrArg (fun q : ℍˣ => (q : ℍ)) (hx k hk).eq
      simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hc
      set y : ℍ := (k : ℍ) * x * (k : ℍ)⁻¹ with hy
      obtain ⟨β, hβ⟩ := exists_eq_add_mul_of_comm h0 hc
      have hre : y.re = (x : ℍ).re := re_conj _ _ k.ne_zero
      have hnorm : Quaternion.normSq y = Quaternion.normSq (x : ℍ) := by
        rw [hy, map_mul, map_mul, map_inv₀]
        have : Quaternion.normSq (k : ℍ) ≠ 0 := by simp
        field_simp
      have hkx : (k : ℍ) * x = y * k := by
        rw [hy, mul_assoc, inv_mul_cancel₀ k.ne_zero, mul_one]
      have hβ2 : β ^ 2 = 1 := by
        have e1 := congrArg (fun q : ℍ => q.imI) hβ
        have e2 := congrArg (fun q : ℍ => q.imJ) hβ
        have e3 := congrArg (fun q : ℍ => q.imK) hβ
        simp at e1 e2 e3
        rw [Quaternion.normSq_def', Quaternion.normSq_def', hre, e1, e2, e3] at hnorm
        have hn : (x : ℍ).imI ^ 2 + (x : ℍ).imJ ^ 2 + (x : ℍ).imK ^ 2 ≠ 0 := fun h0' => h0
          ⟨by nlinarith [sq_nonneg (x : ℍ).imI, sq_nonneg (x : ℍ).imJ, sq_nonneg (x : ℍ).imK],
            by nlinarith [sq_nonneg (x : ℍ).imI, sq_nonneg (x : ℍ).imJ, sq_nonneg (x : ℍ).imK],
            by nlinarith [sq_nonneg (x : ℍ).imI, sq_nonneg (x : ℍ).imJ, sq_nonneg (x : ℍ).imK]⟩
        exact mul_right_cancel₀ hn (by linear_combination hnorm)
      have hβ' : ((β : ℝ) : ℍ) * β = 1 := by
        rw [← Quaternion.coe_mul, ← pow_two, hβ2, Quaternion.coe_one]
      set c : ℝ := (x : ℍ).re - β * (x : ℍ).re
      have hc0 : ((c : ℝ) : ℍ) + (β : ℍ) * c = 0 := by
        rw [← Quaternion.coe_mul, ← Quaternion.coe_add,
          show c + β * c = 0 by simp only [c]; linear_combination -(x : ℍ).re * hβ2,
          Quaternion.coe_zero]
      rw [hre] at hβ
      clear_value y
      have hk2 : (k : ℍ) * y = x * k := by
        calc (k : ℍ) * y = k * ((c : ℍ) + (β : ℍ) * x) := by rw [← hβ]
          _ = (c : ℍ) * k + (β : ℍ) * (k * x) := by
              rw [mul_add, ← Quaternion.coe_commutes, ← mul_assoc, ← mul_assoc,
                ← Quaternion.coe_commutes β]
          _ = ((c : ℍ) + (β : ℍ) * y) * k := by rw [hkx, add_mul, mul_assoc]
          _ = (((c : ℍ) + (β : ℍ) * c) + ((β : ℍ) * β) * x) * k := by
              conv_lhs => rw [hβ]
              rw [mul_add, ← mul_assoc, add_assoc]
          _ = x * k := by rw [hc0, hβ', zero_add, one_mul]
      rw [Units.val_pow_eq_pow_val, pow_two, mul_assoc (k : ℍ) k x, hkx, ← mul_assoc (k : ℍ) y k,
        hk2, mul_assoc]
    exact comm_of_comm h0 (hsq a ha) (hsq b hb)

end SymplecticReflectionGroup
