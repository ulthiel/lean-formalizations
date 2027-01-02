/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.DicyclicFamilies

/-!
# Abelian normal subgroups of `G(A)` with polyhedral projection

Let `A` be a group of pairs of quaternions, closed under exchanging the two components, whose
projection is a binary polyhedral group. The group `G(A)` of rank two consists of the monomial
matrices with entries in `A`. Its abelian normal subgroups have at most four elements
(`MonomialMatrix.card_le_four_of_isAbelianNormal_ofPairs`), and none of them is self-centralizing
(`MonomialMatrix.not_isSelfCentralizing_ofPairs`). This applies to the six sporadic groups of rank
two.

The proofs are our own.
-/

@[expose] public section

open scoped Quaternion

open SymplecticReflectionGroup

namespace MonomialMatrix

/-! ### Structure -/

theorem card_le_four_of_forall_mem {Γ Δ : Type*} [Group Γ] {N : Subgroup Γ} {f : Γ → Δ}
    (hf : Function.Injective f) {p q r s : Δ}
    (h : ∀ y ∈ N, f y = p ∨ f y = q ∨ f y = r ∨ f y = s) : Nat.card N ≤ 4 := by
  classical
  let T : Finset Δ := {p, q, r, s}
  have hT : T.card ≤ 4 := Finset.card_le_four
  let g : N → T := fun y => ⟨f y.1, by
    have := h y.1 y.2; simp only [T, Finset.mem_insert, Finset.mem_singleton]; exact this⟩
  have hg : Function.Injective g := fun y z hyz =>
    Subtype.ext (hf (congrArg (fun t : T => (t : Δ)) hyz))
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_fintype_card (α := T), Fintype.card_coe] at this
  exact this.trans hT

section Pairs

variable {A : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A} {K : Subgroup ℍˣ} [Finite K]
  (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K)
  (hK : ¬ ∀ a ∈ K, ∀ b ∈ K, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2)

omit [Finite K] in
include hfst in
theorem entry_mem_of_mem_ofPairs (x : ofPairs A hA) (i : Fin 2) : x.1.entry i ∈ K := by
  rw [← hfst]
  fin_cases i
  · exact ⟨_, x.2, rfl⟩
  · exact ⟨_, hA _ x.2, rfl⟩

omit [Finite K] in
include hfst in
theorem exists_diag_mem_ofPairs {k : ℍˣ} (hk : k ∈ K) (i : Fin 2) :
    ∃ t : Fin 2 → ℍˣ, t i = k ∧ diag t ∈ ofPairs A hA := by
  rw [← hfst] at hk
  obtain ⟨p, hp, rfl⟩ := hk
  fin_cases i
  · exact ⟨![p.1, p.2], rfl, hp⟩
  · exact ⟨![p.2, p.1], rfl, hA _ hp⟩

theorem swap_mem_ofPairs : permMat (Equiv.swap 0 1) ∈ ofPairs A hA := A.one_mem

include hfst hK

/-- The entries of a diagonal element of an abelian normal subgroup of `G(A)` are `±1`. -/
theorem entry_eq_of_isAbelianNormal_ofPairs {N : Subgroup (ofPairs A hA)} (hN : N.IsAbelianNormal)
    {x : ofPairs A hA} (hx : x ∈ N) (hp : x.1.perm = 1) (i : Fin 2) :
    x.1.entry i = 1 ∨ x.1.entry i = -1 := by
  refine eq_one_or_neg_one_of_commute_conj hK
    (norm_eq_one_of_finite (entry_mem_of_mem_ofPairs hfst x i)) fun k hk => ?_
  obtain ⟨t, rfl, ht⟩ := exists_diag_mem_ofPairs (hA := hA) hfst hk i
  exact commute_entry_conj hN hx hp ht i

/-- If an abelian normal subgroup of `G(A)` contains an element `x` exchanging the two positions,
then `t₀ = ± x₀ t₁ x₀⁻¹` for all `(t₀, t₁) ∈ A`. -/
theorem eq_conj_of_isAbelianNormal_ofPairs {N : Subgroup (ofPairs A hA)} (hN : N.IsAbelianNormal)
    {x : ofPairs A hA} (hx : x ∈ N) (hp : x.1.perm ≠ 1) {t : Fin 2 → ℍˣ}
    (ht : diag t ∈ ofPairs A hA) :
    t 0 = x.1.entry 0 * t 1 * (x.1.entry 0)⁻¹ ∨ t 0 = -(x.1.entry 0 * t 1 * (x.1.entry 0)⁻¹) := by
  have h01 : x.1.perm 0 = 1 := by
    rcases fin_two_cases x.1.perm with ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact absurd h hp
    · exact h
  let d : ofPairs A hA := ⟨diag t, ht⟩
  have hmem : d⁻¹ * x⁻¹ * d * x ∈ N :=
    N.mul_mem (by simpa using hN.1.conj_mem _ (N.inv_mem hx) d⁻¹) hx
  have he : (d⁻¹ * x⁻¹ * d * x).1 =
      diag fun i => x.1.entry i * t (x.1.perm i) * (x.1.entry i)⁻¹ * (t i)⁻¹ := by
    change (diag t)⁻¹ * x.1⁻¹ * diag t * x.1 = _
    refine ext' (by simp) fun i => ?_
    simp [mul_assoc]
  have h := entry_eq_of_isAbelianNormal_ofPairs hfst hK hN hmem (by rw [he]; rfl) 0
  rw [he, diag_entry, h01] at h
  rcases h with h | h
  · left; exact (mul_inv_eq_one.mp h).symm
  · right; rw [mul_inv_eq_iff_eq_mul] at h; rw [h]; simp

/-- **Abelian normal subgroups of `G(A)` have at most four elements** if the first projection of
`A` is a binary polyhedral group. -/
theorem card_le_four_of_isAbelianNormal_ofPairs {N : Subgroup (ofPairs A hA)}
    (hN : N.IsAbelianNormal) : Nat.card N ≤ 4 := by
  by_cases hs : ∀ x ∈ N, x.1.perm = 1
  · refine card_le_four_of_forall_mem (f := fun x : ofPairs A hA => x.1) Subtype.val_injective
      (p := diag ![1, 1]) (q := diag ![1, -1]) (r := diag ![-1, 1]) (s := diag ![-1, -1])
      fun x hx => ?_
    have key : ∀ u v, x.1.entry 0 = u → x.1.entry 1 = v → x.1 = diag ![u, v] := fun u v hu hv =>
      ext' (hs x hx) fun i => by fin_cases i <;> assumption
    rcases entry_eq_of_isAbelianNormal_ofPairs hfst hK hN hx (hs x hx) 0 with h0 | h0 <;>
      rcases entry_eq_of_isAbelianNormal_ofPairs hfst hK hN hx (hs x hx) 1 with h1 | h1
    · exact Or.inl (key _ _ h0 h1)
    · exact Or.inr (Or.inl (key _ _ h0 h1))
    · exact Or.inr (Or.inr (Or.inl (key _ _ h0 h1)))
    · exact Or.inr (Or.inr (Or.inr (key _ _ h0 h1)))
  · push Not at hs
    obtain ⟨x, hx, hxp⟩ := hs
    have hx01 : x.1.perm 0 = 1 ∧ x.1.perm 1 = 0 := by
      rcases fin_two_cases x.1.perm with ⟨h, -, -⟩ | ⟨-, h⟩
      · exact absurd h hxp
      · exact h
    -- The diagonal elements of `N` are `±1`.
    have hdiag : ∀ y ∈ N, y.1.perm = 1 → y.1 = 1 ∨ y.1 = diag ![-1, -1] := by
      intro y hy hyp
      have h2 := (commute_iff.mp (congrArg Subtype.val (hN.2 x hx y hy).eq : Commute x.1 y.1)).2 0
      have h3 : y.1.entry 0 = y.1.entry 1 := by
        rw [hyp, hx01.1, Equiv.Perm.one_apply] at h2
        rcases entry_eq_of_isAbelianNormal_ofPairs hfst hK hN hy hyp 0 with h0 | h0 <;>
          rcases entry_eq_of_isAbelianNormal_ofPairs hfst hK hN hy hyp 1 with h1 | h1 <;>
          rw [h0, h1] at h2 ⊢
        · exact mul_left_cancel (a := x.1.entry 0) (by simpa using h2)
        · exact mul_left_cancel (a := x.1.entry 0) (by simpa using h2)
      rcases entry_eq_of_isAbelianNormal_ofPairs hfst hK hN hy hyp 0 with h0 | h0
      · left; exact ext' hyp fun i => by fin_cases i; exacts [h0, h3 ▸ h0]
      · right; exact ext' hyp fun i => by fin_cases i; exacts [h0, h3 ▸ h0]
    refine card_le_four_of_forall_mem (f := fun x : ofPairs A hA => x.1) Subtype.val_injective
      (p := 1) (q := diag ![-1, -1]) (r := x.1) (s := x.1 * diag ![-1, -1]) fun y hy => ?_
    by_cases hyp : y.1.perm = 1
    · rcases hdiag y hy hyp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hyp' : (x⁻¹ * y).1.perm = 1 := by
        have h1 : y.1.perm = x.1.perm := by
          refine Equiv.ext fun i => ?_
          rcases fin_two_cases y.1.perm with ⟨h, -, -⟩ | ⟨-, h, h'⟩
          · exact absurd h hyp
          · fin_cases i
            · exact h.trans hx01.1.symm
            · exact h'.trans hx01.2.symm
        change x.1.perm⁻¹ * y.1.perm = 1
        rw [h1, inv_mul_cancel]
      have h2 : y.1 = x.1 * (x⁻¹ * y).1 := by
        rw [← Subgroup.coe_mul, mul_inv_cancel_left]
      rcases hdiag _ (N.mul_mem (N.inv_mem hx) hy) hyp' with h | h <;> rw [h] at h2
      · exact Or.inr (Or.inr (Or.inl (by rw [h2, mul_one])))
      · exact Or.inr (Or.inr (Or.inr h2))

/-- `G(A)` has no self-centralizing abelian normal subgroup if the first projection of `A` is a
binary polyhedral group. -/
theorem not_isSelfCentralizing_ofPairs (B : Subgroup (ofPairs A hA)) : ¬ B.IsSelfCentralizing := by
  intro hB
  -- The square of a diagonal element commutes with `B`.
  have key : ∀ t : Fin 2 → ℍˣ, diag t ∈ ofPairs A hA → t 0 ^ 2 = 1 ∨ t 0 ^ 2 = -1 := by
    intro t ht
    let d : ofPairs A hA := ⟨diag t, ht⟩
    have hd : d ^ 2 ∈ B := hB.2 _ fun y hy => by
      have hd2 : (d ^ 2).1 = diag fun i => t i ^ 2 := by
        obtain ⟨h1, h2⟩ := pow_of_perm_eq_one (g := diag t) rfl 2
        exact ext' h1 h2
      refine Subtype.ext ?_
      change (d ^ 2).1 * y.1 = y.1 * (d ^ 2).1
      rw [hd2]
      refine (commute_diag_iff.mpr fun i => ?_).symm.eq
      by_cases hyp : y.1.perm = 1
      · rw [hyp, Equiv.Perm.one_apply]
        rcases entry_eq_of_isAbelianNormal_ofPairs hfst hK hB.1 hy hyp i with h | h <;> simp [h]
      · have h0 := eq_conj_of_isAbelianNormal_ofPairs hfst hK hB.1 hy hyp ht
        have h0' : t 0 ^ 2 = y.1.entry 0 * t 1 ^ 2 * (y.1.entry 0)⁻¹ := by
          rcases h0 with h | h
          · rw [h, pow_two, pow_two]; group
          · rw [h, neg_sq, pow_two, pow_two]; group
        have hsw : diag ![t 1, t 0] ∈ ofPairs A hA := hA _ ht
        have h1 := eq_conj_of_isAbelianNormal_ofPairs hfst hK hB.1 hy hyp hsw
        rcases fin_two_cases y.1.perm with ⟨h, -, -⟩ | ⟨-, h, h'⟩
        · exact absurd h hyp
        · fin_cases i
          · change t 0 ^ 2 * y.1.entry 0 = y.1.entry 0 * t (y.1.perm 0) ^ 2
            rw [h, h0']; group
          · change t 1 ^ 2 * y.1.entry 1 = y.1.entry 1 * t (y.1.perm 1) ^ 2
            rw [h']
            -- `y²` is diagonal in `B`, so `y₀ y₁ = ±1`.
            have hy2 : y * y ∈ B := B.mul_mem hy hy
            have hpy : (y * y).1.perm = 1 := by
              refine Equiv.ext fun j => ?_
              change y.1.perm (y.1.perm j) = j
              fin_cases j
              · exact (congrArg _ h).trans h'
              · exact (congrArg _ h').trans h
            have h3 := entry_eq_of_isAbelianNormal_ofPairs hfst hK hB.1 hy2 hpy 0
            have h4 : (y * y).1.entry 0 = y.1.entry 0 * y.1.entry 1 := by
              change y.1.entry 0 * y.1.entry (y.1.perm 0) = _
              rw [h]
            rw [h4] at h3
            have h5 : y.1.entry 1 = (y.1.entry 0)⁻¹ ∨ y.1.entry 1 = -(y.1.entry 0)⁻¹ := by
              rcases h3 with h3 | h3
              · left; exact (inv_eq_of_mul_eq_one_right h3).symm
              · right
                rw [← mul_right_inj (y.1.entry 0), h3]; simp
            rw [h0']
            rcases h5 with h5 | h5 <;> rw [h5] <;> simp [mul_assoc]
    have h1 := entry_eq_of_isAbelianNormal_ofPairs hfst hK hB.1 hd
      (pow_of_perm_eq_one (g := diag t) rfl 2).1 0
    have h2 : (d ^ 2).1.entry 0 = t 0 ^ 2 := (pow_of_perm_eq_one (g := diag t) rfl 2).2 0
    rwa [h2] at h1
  refine hK fun p hp q hq => ?_
  obtain ⟨t, rfl, ht⟩ := exists_diag_mem_ofPairs (hA := hA) hfst hp 0
  rcases key t ht with h | h <;> simp [h]

omit [Finite K] hfst hK in
/-- If `(-1, 1) ∈ A`, then `G(A)` has a non-central abelian normal subgroup of exponent `2`. -/
theorem exists_isAbelianNormal_not_le_center_ofPairs (h : ((-1 : ℍˣ), (1 : ℍˣ)) ∈ A) :
    ∃ N : Subgroup (ofPairs A hA), N.IsAbelianNormal ∧ (∀ x ∈ N, x ^ 2 = 1) ∧
      ¬ N ≤ Subgroup.center _ := by
  refine ⟨diagIn (ofPairs A hA) (cyclicQ 2), isAbelianNormal_diagIn (QGroup.comm_cyclicQ 2)
    fun g _ i c hc => ?_, fun x hx => ?_, fun hle => ?_⟩
  · rcases mem_cyclicQ_two_iff.mp hc with rfl | rfl
    · simp [one_mem]
    · simpa using hc
  · obtain ⟨h1, h2⟩ := pow_of_perm_eq_one hx.1 2
    refine Subtype.ext (ext' h1 fun i => (h2 i).trans ?_)
    rcases mem_cyclicQ_two_iff.mp (hx.2 i) with h | h <;> rw [h] <;> simp
  · have hmem : (⟨diag ![-1, 1], h⟩ : ofPairs A hA) ∈ diagIn (ofPairs A hA) (cyclicQ 2) :=
      ⟨rfl, fun i => by
        fin_cases i
        · exact mem_cyclicQ_two_iff.mpr (Or.inr rfl)
        · exact mem_cyclicQ_two_iff.mpr (Or.inl rfl)⟩
    have h1 := Subgroup.mem_center_iff.mp (hle hmem) ⟨permMat (Equiv.swap 0 1), swap_mem_ofPairs⟩
    have h2 : (-1 : ℍˣ) * 1 = 1 * 1 := commute_diag_iff.mp (congrArg Subtype.val h1 :
      Commute (permMat (Equiv.swap 0 1)) (diag (![-1, 1] : Fin 2 → ℍˣ))) 0
    rw [mul_one, mul_one] at h2
    exact one_ne_neg_one_units h2.symm

end Pairs

end MonomialMatrix
