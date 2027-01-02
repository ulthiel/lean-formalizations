/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.SporadicPairs

/-!
# Isomorphisms of the groups `G_n(K, H)` with binary polyhedral `K`

Let `K` be one of the groups `T`, `O`, `I`. The largest abelian normal subgroup of `G_n(K, H)`
consists of the diagonal matrices with entries `±1` and has order `2ⁿ`, so it determines `n`.
Together with the order of the group it determines `K` and `H`
(`SymplecticReflectionGroup.polyhedral_params_eq_of_mulEquiv`). The same numbers show that
these groups are not isomorphic to the sporadic groups of rank two
(`SymplecticReflectionGroup.not_mulEquiv_polyhedral_sporadicPairs`).

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open scoped Quaternion

namespace SymplecticReflectionGroup

open MonomialMatrix

/-- `K` is one of the groups `T`, `O`, `I`. -/
def QPair.IsPolyhedral : QPair → Prop
  | .tet _ => True
  | .oct _ => True
  | .ico => True
  | _ => False

namespace QPair

variable {κ : QPair}

theorem IsPolyhedral.valid (h : κ.IsPolyhedral) : κ.Valid := by
  cases κ <;> first | exact h.elim | trivial

theorem IsPolyhedral.nonCyc (h : κ.IsPolyhedral) : κ.NonCyc := by
  cases κ <;> first | exact h.elim | trivial

/-- The squares of the elements of a binary polyhedral group do not commute. -/
theorem IsPolyhedral.not_sq_comm (h : κ.IsPolyhedral) :
    ¬ ∀ a ∈ κ.K, ∀ b ∈ κ.K, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 := by
  cases κ with
  | cyc => exact h.elim
  | dic => exact h.elim
  | tet => exact cohenT_not_sq_comm
  | oct => exact cohenO_not_sq_comm
  | ico => exact cohenI_not_sq_comm

theorem IsPolyhedral.neg_one_mem (h : κ.IsPolyhedral) : (-1 : ℍˣ) ∈ κ.H := by
  have hT : (-1 : ℍˣ) ∈ cohenT := dicyclicQ_two_le_cohenT neg_one_mem_dicyclicQ_two
  cases κ with
  | cyc => exact h.elim
  | dic => exact h.elim
  | tet b => cases b; exacts [neg_one_mem_dicyclicQ_two, hT]
  | oct b => cases b; exacts [hT, cohenT_le_cohenO hT]
  | ico => exact neg_one_mem_cohenI

end QPair

variable {n : ℕ} {κ : QPair}

/-- The largest abelian normal subgroup of `G_n(K, H)` for binary polyhedral `K` has order
`2ⁿ`. -/
theorem exists_isLargestAbelianNormal_polyhedral (hκ : κ.IsPolyhedral) (hn : 1 ≤ n)
    (hfull : n = 1 → κ.IsFull) :
    ∃ B : Subgroup (ofPair (ι := Fin n) κ.K κ.H), B.IsLargestAbelianNormal ∧
      Nat.card B = 2 ^ n ∧ (∀ x ∈ B, x ^ 2 = 1) ∧ (2 ≤ n → ¬ B ≤ Subgroup.center _) ∧
      (n = 1 → B ≤ Subgroup.center _) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := QPair.finite_K hκ.valid
  have hHK := QPair.H_le_K hκ.valid
  have hKH := QPair.commutator_le_H hκ.valid
  have hnt : Nontrivial (Fin n) ∨ κ.H = κ.K := by
    by_cases h1 : n = 1
    · right; exact QPair.H_eq_K_of_isFull (hfull h1)
    · left; exact Fin.nontrivial_iff_two_le.mpr (by omega)
  have hle : cyclicQ 2 ≤ κ.H := fun x hx => by
    rcases mem_cyclicQ_two_iff.mp hx with rfl | rfl
    · exact one_mem _
    · exact hκ.neg_one_mem
  refine ⟨_, isLargestAbelianNormal_diagIn_pm hHK hKH hnt hκ.not_sq_comm, ?_, fun x hx => ?_,
    fun h2 hc => ?_, ?_⟩
  · have h := card_diagIn (ι := Fin n) hKH (hle.trans hHK) (QGroup.comm_cyclicQ 2)
    rwa [Subgroup.relIndex_eq_one.mpr hle, mul_one, card_cyclicQ, Fintype.card_fin] at h
  · obtain ⟨h1, h2⟩ := pow_of_perm_eq_one hx.1 2
    refine Subtype.ext (ext' h1 fun i => (h2 i).trans ?_)
    rcases mem_cyclicQ_two_iff.mp (hx.2 i) with h | h <;> rw [h] <;> simp
  · let i : Fin n := ⟨0, hn⟩
    let j : Fin n := ⟨1, h2⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hmem : (⟨diag (Pi.mulSingle i (-1)), diag_mulSingle_mem hHK hκ.neg_one_mem i⟩ :
        ofPair (ι := Fin n) κ.K κ.H) ∈ diagIn (ofPair (ι := Fin n) κ.K κ.H) (cyclicQ 2) := by
      refine ⟨rfl, fun l => mem_cyclicQ_two_iff.mpr ?_⟩
      change (Pi.mulSingle i (-1) : Fin n → ℍˣ) l = 1 ∨
        (Pi.mulSingle i (-1) : Fin n → ℍˣ) l = -1
      by_cases hl : l = i
      · right; rw [hl, Pi.mulSingle_eq_same]
      · left; rw [Pi.mulSingle_eq_of_ne hl]
    have h1 := Subgroup.mem_center_iff.mp (hc hmem)
      ⟨permMat (Equiv.swap i j), permMat_mem_ofPair _⟩
    have h2 := commute_diag_iff.mp (congrArg Subtype.val h1 : Commute (permMat (Equiv.swap i j))
      (diag (Pi.mulSingle i (-1 : ℍˣ)))) i
    rw [permMat_perm, permMat_entry, mul_one, one_mul, Equiv.swap_apply_left,
      Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij.symm] at h2
    exact one_ne_neg_one_units h2.symm
  · rintro rfl x ⟨hx, hx'⟩
    refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext (MonomialMatrix.commute_iff.mpr
      ⟨by rw [hx]; exact Commute.one_right _, fun i => ?_⟩)
    rw [Subsingleton.elim (x.1.perm i) i, Subsingleton.elim (g.1.perm i) i]
    rcases mem_cyclicQ_two_iff.mp (hx' i) with h | h <;> simp [h]

/-- The groups `G_n(K, H)` with binary polyhedral `K` have no self-centralizing abelian normal
subgroup. -/
theorem not_isSelfCentralizing_polyhedral (hκ : κ.IsPolyhedral) (hn : 1 ≤ n)
    (hfull : n = 1 → κ.IsFull) (B : Subgroup (ofPair (ι := Fin n) κ.K κ.H)) :
    ¬ B.IsSelfCentralizing := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := QPair.finite_K hκ.valid
  refine not_isSelfCentralizing_of_not_sq_comm (QPair.H_le_K hκ.valid)
    (QPair.commutator_le_H hκ.valid) ?_ hκ.not_sq_comm B
  by_cases h1 : n = 1
  · right; exact QPair.H_eq_K_of_isFull (hfull h1)
  · left; exact Fin.nontrivial_iff_two_le.mpr (by omega)

/-- The order of `G_n(K, H)` for binary polyhedral `K`. -/
theorem card_ofPair_polyhedral (hκ : κ.IsPolyhedral) (hn : 1 ≤ n) (hfull : n = 1 → κ.IsFull) :
    ∃ h k, Nat.card (ofPair (ι := Fin n) κ.K κ.H) = n.factorial * (h * k ^ (n - 1)) ∧
      ((κ = .tet false ∧ h = 8 ∧ k = 24 ∧ 2 ≤ n) ∨ (κ = .tet true ∧ h = 24 ∧ k = 24) ∨
        (κ = .oct false ∧ h = 24 ∧ k = 48 ∧ 2 ≤ n) ∨ (κ = .oct true ∧ h = 48 ∧ k = 48) ∨
        (κ = .ico ∧ h = 120 ∧ k = 120)) := by
  refine ⟨_, _, card_ofPair hn hκ.valid, ?_⟩
  have h2 : ¬ κ.IsFull → 2 ≤ n := fun h => by
    by_contra hc; exact h (hfull (by omega))
  cases κ with
  | cyc => exact hκ.elim
  | dic => exact hκ.elim
  | tet b =>
    cases b
    · exact Or.inl ⟨rfl, card_dicyclicQ_two, card_cohenT, h2 (by simp [QPair.IsFull])⟩
    · exact Or.inr (Or.inl ⟨rfl, card_cohenT, card_cohenT⟩)
  | oct b =>
    cases b
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, card_cohenT, card_cohenO, h2 (by simp [QPair.IsFull])⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, card_cohenO, card_cohenO⟩)))
  | ico => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, card_cohenI, card_cohenI⟩)))

/-- **Isomorphic groups `G_n(K, H)` with binary polyhedral `K` have the same parameters.** -/
theorem polyhedral_params_eq_of_mulEquiv {n' : ℕ} {κ' : QPair} (hκ : κ.IsPolyhedral)
    (hκ' : κ'.IsPolyhedral) (hn : 1 ≤ n) (hn' : 1 ≤ n') (hfull : n = 1 → κ.IsFull)
    (hfull' : n' = 1 → κ'.IsFull)
    (φ : ofPair (ι := Fin n) κ.K κ.H ≃* ofPair (ι := Fin n') κ'.K κ'.H) : n = n' ∧ κ = κ' := by
  obtain ⟨B, hB, hc, -⟩ := exists_isLargestAbelianNormal_polyhedral hκ hn hfull
  obtain ⟨B', hB', hc', -⟩ := exists_isLargestAbelianNormal_polyhedral hκ' hn' hfull'
  have h1 := Subgroup.card_eq_of_map_eq φ (hB.map_eq hB' φ)
  rw [hc, hc'] at h1
  obtain rfl : n = n' := Nat.pow_right_injective le_rfl h1
  refine ⟨rfl, ?_⟩
  obtain ⟨h, k, hG, hk⟩ := card_ofPair_polyhedral hκ hn hfull
  obtain ⟨h', k', hG', hk'⟩ := card_ofPair_polyhedral hκ' hn hfull'
  have h2 := Nat.card_congr φ.toEquiv
  rw [hG, hG'] at h2
  have h3 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) h2
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h3
  -- `8·24ˡ < 24·24ˡ < 24·48ˡ < 48·48ˡ < 120·120ˡ`
  have e1 : 0 < 24 ^ l := by positivity
  have e2 : 1 ≤ l → 24 ^ l < 48 ^ l := fun hl => Nat.pow_lt_pow_left (by norm_num) (by omega)
  have e2' : 24 ^ l ≤ 48 ^ l := Nat.pow_le_pow_left (by norm_num) l
  have e3 : 48 ^ l ≤ 120 ^ l := Nat.pow_le_pow_left (by norm_num) l
  rcases hk with ⟨rfl, rfl, rfl, hl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    rcases hk' with ⟨rfl, rfl, rfl, hl'⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hl'⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first
    | rfl
    | (exfalso; have := e2 (by omega); omega)

/-- **No group `G_n(K, H)` with binary polyhedral `K` is isomorphic to one of the six sporadic
groups of rank two.** -/
theorem not_mulEquiv_polyhedral_sporadicPairs (hκ : κ.IsPolyhedral) (hn : 1 ≤ n)
    (hfull : n = 1 → κ.IsFull) {i : Fin 6}
    (φ : ofPair (ι := Fin n) κ.K κ.H ≃*
      ofPairs (sporadicPairs i) (swap_mem_sporadicPairs i)) : False := by
  have := finite_sporadicProj i
  obtain ⟨B, hB, hc, -⟩ := exists_isLargestAbelianNormal_polyhedral hκ hn hfull
  have h1 := card_le_four_of_isAbelianNormal_ofPairs (map_fst_sporadicPairs i)
    (sporadicProj_not_sq_comm i) (hB.1.map_mulEquiv φ)
  rw [← Subgroup.card_eq_of_map_eq φ rfl, hc] at h1
  have h2 : n < 3 := by
    by_contra h3
    have := Nat.pow_le_pow_right two_pos (show 3 ≤ n by omega)
    omega
  obtain ⟨h, k, hG, hk⟩ := card_ofPair_polyhedral hκ hn hfull
  have h3 := Nat.card_congr φ.toEquiv
  rw [hG, card_ofPairs_sporadicPairs] at h3
  have hs : ∀ i, sporadicCard i ∈ ({96, 192, 768, 240, 480} : Finset ℕ) := by decide
  have h4 := hs i
  rw [← h3] at h4
  simp only [Finset.mem_insert, Finset.mem_singleton] at h4
  interval_cases n
  · norm_num [Nat.factorial] at h4
    rcases hk with ⟨-, rfl, rfl, hl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl, hl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ <;> omega
  · norm_num [Nat.factorial] at h4
    rcases hk with ⟨-, rfl, rfl, hl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl, hl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ <;> omega

end SymplecticReflectionGroup
