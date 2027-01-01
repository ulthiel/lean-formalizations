/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MonomialExceptions

/-!
# Isomorphisms between the infinite monomial families

Isomorphic groups `G_n(D_m, H)` have the same parameters
(`SymplecticReflectionGroup.dic_params_eq_of_mulEquiv`), and no such group is isomorphic to a group
`G(m', p, N)` (`SymplecticReflectionGroup.not_mulEquiv_dic_monomialGroup`). The exponent and the
order of the diagonal subgroup, together with the order of the group, decide this except in the
cases treated in `MonomialExceptions.lean`.

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open scoped Quaternion

namespace SymplecticReflectionGroup

open MonomialMatrix

/-! ### Data of the groups `G_n(D_m, H)` -/

/-- The index `[C_{2m} : C_{2m} ∩ H]` for the four subgroups `H` of `D_m`. -/
def DicSub.diagIndex : DicSub → ℕ
  | .cm => 2
  | .c2m => 1
  | .half => 2
  | .full => 1

/-- The index `[H : C_{2m} ∩ H]` for the four subgroups `H` of `D_m`. -/
def DicSub.noncycIndex : DicSub → ℕ
  | .cm => 1
  | .c2m => 1
  | .half => 2
  | .full => 2

/-- The two indices `[C_{2m} : C_{2m} ∩ H]` and `[H : C_{2m} ∩ H]` determine `H`. -/
theorem DicSub.eq_of_index_eq {d d' : DicSub} (h : d.diagIndex = d'.diagIndex)
    (h' : d.noncycIndex = d'.noncycIndex) : d = d' := by
  cases d <;> cases d' <;> simp_all [diagIndex, noncycIndex]

variable {m : ℕ}

theorem kD_notMem_cyclicQ (hm : 2 ≤ m) : kD ∉ cyclicQ (2 * m) := by
  intro h
  have h1 := QGroup.comm_cyclicQ (2 * m) _ h _ (ωD_mem_cyclicQ (by omega))
  have h2 := kD_mul_ωD_zpow (m := m) (by omega) 1
  rw [zpow_one, h1, zpow_neg, zpow_one] at h2
  have h3 := mul_right_cancel h2
  exact QGroup.ωD_sq_ne_one hm (by rw [pow_two]; nth_rw 2 [h3]; exact mul_inv_cancel _)

theorem dicyclicQ_half_inf (hm : 2 ≤ m) (he : Even m) :
    dicyclicQ (m / 2) ⊓ cyclicQ (2 * m) = cyclicQ m := by
  have h2 : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even he
  have hle : cyclicQ m ≤ cyclicQ (2 * m) := QPair.cyclicQ_le_of_dvd (dvd_mul_left m 2)
  refine le_antisymm ?_ (le_inf ?_ hle)
  · rintro x ⟨hx, hx'⟩
    rcases mem_dicyclicQ_cases hx with h | ⟨t, ht, rfl⟩
    · rwa [h2] at h
    · rw [h2] at ht
      exact absurd ((Subgroup.mul_mem_cancel_left _ (hle ht)).mp hx') (kD_notMem_cyclicQ hm)
  · have := cyclicQ_le_dicyclicQ (m / 2)
    rwa [h2] at this

/-- The cyclic group `C_m` has index two in `C_{2m}`. -/
theorem relIndex_cyclicQ (hm : 0 < m) : (cyclicQ m).relIndex (cyclicQ (2 * m)) = 2 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hle : cyclicQ m ≤ cyclicQ (2 * m) := QPair.cyclicQ_le_of_dvd (dvd_mul_left m 2)
  have h := Subgroup.card_mul_index ((cyclicQ m).subgroupOf (cyclicQ (2 * m)))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, card_cyclicQ, card_cyclicQ] at h
  exact Nat.eq_of_mul_eq_mul_left hm (h.trans (mul_comm _ _))

/-- The index of `C_{2m} ∩ H` in `C_{2m}`. -/
theorem relIndex_H {d : DicSub} (h : (QPair.dic m d).Valid) :
    (QPair.dic m d).H.relIndex (cyclicQ (2 * m)) = d.diagIndex := by
  obtain ⟨hm, he, -⟩ := h
  cases d with
  | cm => exact relIndex_cyclicQ (by omega)
  | c2m => exact Subgroup.relIndex_self _
  | half =>
    change (dicyclicQ (m / 2)).relIndex _ = 2
    rw [← Subgroup.inf_relIndex_right, dicyclicQ_half_inf hm (he rfl)]
    exact relIndex_cyclicQ (by omega)
  | full => exact Subgroup.relIndex_eq_one.mpr (cyclicQ_le_dicyclicQ m)

/-- The order of `H` in terms of the two indices. -/
theorem card_H_mul {d : DicSub} (h : (QPair.dic m d).Valid) :
    Nat.card (QPair.dic m d).H * d.diagIndex = 2 * m * d.noncycIndex := by
  obtain ⟨hm, he, -⟩ := h
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  cases d with
  | cm => change Nat.card (cyclicQ m) * 2 = 2 * m * 1; rw [card_cyclicQ]; ring
  | c2m => change Nat.card (cyclicQ (2 * m)) * 1 = 2 * m * 1; rw [card_cyclicQ]
  | half =>
    have := Nat.two_mul_div_two_of_even (he rfl)
    change Nat.card (dicyclicQ (m / 2)) * 2 = 2 * m * 2
    rw [card_dicyclicQ (by omega)]
    omega
  | full =>
    change Nat.card (dicyclicQ m) * 1 = 2 * m * 2
    rw [card_dicyclicQ (by omega)]; ring

/-- The order of `G_n(K, H)` in terms of monomial matrices [Coh80, Notation 2.8]. -/
theorem card_ofPair {n : ℕ} (hn : 1 ≤ n) {κ : QPair} (hκ : κ.Valid) :
    Nat.card (ofPair (ι := Fin n) κ.K κ.H) =
      n.factorial * (Nat.card κ.H * Nat.card κ.K ^ (n - 1)) := by
  have := QPair.finite_K hκ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Nat.card_congr (monomialGroupEquiv (isFrame_stdFrame n) κ.K κ.H).toEquiv,
    card_monomialGroup (isFrame_stdFrame n) (QPair.H_le_K hκ) (QPair.commutator_le_H hκ),
    Fintype.card_fin]

/-- The order of `G_n(D_m, H)` in terms of the order `c` of its diagonal subgroup. -/
theorem card_eq_of_diagIndex {n m f h q c : ℕ} (hn : 1 ≤ n) (hf : 0 < f)
    (h1 : h * f = 2 * m * q) (h2 : c * f = (2 * m) ^ n) :
    n.factorial * (h * (4 * m) ^ (n - 1)) = n.factorial * 2 ^ (n - 1) * q * c := by
  refine Nat.eq_of_mul_eq_mul_right hf ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  generalize (k + 1).factorial = N
  calc _ = N * (h * f) * (4 * m) ^ k := by ring
    _ = N * 2 ^ k * q * (2 * m) ^ (k + 1) := by
        rw [h1, show 4 * m = 2 * (2 * m) by ring, mul_pow 2]; ring
    _ = _ := by rw [← h2]; ring

theorem K_dic (m : ℕ) (d : DicSub) : (QPair.dic m d).K = dicyclicQ m := rfl

theorem H_dic_le {d : DicSub} (h : (QPair.dic m d).Valid) : (QPair.dic m d).H ≤ dicyclicQ m := by
  have := QPair.H_le_K h
  rwa [K_dic] at this

theorem commutator_le_H_dic {d : DicSub} (h : (QPair.dic m d).Valid) :
    ⁅dicyclicQ m, dicyclicQ m⁆ ≤ (QPair.dic m d).H := by
  have := QPair.commutator_le_H h
  rwa [K_dic] at this

/-- The order of `G_n(D_m, H)`. -/
theorem card_ofPair_dic {n : ℕ} (hn : 1 ≤ n) {d : DicSub} (h : (QPair.dic m d).Valid) :
    Nat.card (ofPair (ι := Fin n) (dicyclicQ m) (QPair.dic m d).H) =
      n.factorial * (Nat.card (QPair.dic m d).H * (4 * m) ^ (n - 1)) := by
  have hm : 2 ≤ m := h.1
  have := card_ofPair hn h
  rwa [K_dic, card_dicyclicQ (by omega)] at this

/-- The data of `G_n(D_m, H)`. -/
theorem hasSCData_dic {n : ℕ} (hn : 1 ≤ n) {d : DicSub} (h : (QPair.dic m d).Valid)
    (hfull : n = 1 → d = .full) :
    ∃ c, 0 < c ∧ HasSCData (ofPair (ι := Fin n) (dicyclicQ m) (QPair.dic m d).H) (2 * m) c ∧
      (3 ≤ m → HasLargestSCData (ofPair (ι := Fin n) (dicyclicQ m) (QPair.dic m d).H) (2 * m) c) ∧
      c * d.diagIndex = (2 * m) ^ n ∧
      Nat.card (ofPair (ι := Fin n) (dicyclicQ m) (QPair.dic m d).H) =
        n.factorial * 2 ^ (n - 1) * d.noncycIndex * c := by
  have hm : 2 ≤ m := h.1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : Nontrivial (Fin n) ∨ (QPair.dic m d).H = dicyclicQ m := by
    by_cases h1 : n = 1
    · right; rw [hfull h1]; rfl
    · left; exact Fin.nontrivial_iff_two_le.mpr (by omega)
  have hHK : (QPair.dic m d).H ≤ dicyclicQ m := H_dic_le h
  have hKH : ⁅dicyclicQ m, dicyclicQ m⁆ ≤ (QPair.dic m d).H := commutator_le_H_dic h
  have hrel := relIndex_H h
  have hcard := card_ofPair_dic hn h
  have hH := card_H_mul h
  generalize (QPair.dic m d).H = H at *
  obtain ⟨c, h1, h2, h3⟩ := hasSCData_ofPair (ι := Fin n) hm hHK hKH hn'
  rw [hrel, Fintype.card_fin] at h3
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at h3
    exact (pow_pos (by omega : 0 < 2 * m) n).ne h3
  have hd : 0 < d.diagIndex := by cases d <;> simp [DicSub.diagIndex]
  exact ⟨c, hc, h1, h2, h3, hcard.trans (card_eq_of_diagIndex hn hd hH h3)⟩

/-! ### Numerical comparison -/

/-- `n! 2ⁿ⁻¹ s` for `s ∈ {1, 2}` determines `n` and `s`, if `s = 2` for `n = 1`. -/
theorem quot_dic_injective {n n' s s' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (hs : s = 1 ∨ s = 2)
    (hs' : s' = 1 ∨ s' = 2) (h1 : n = 1 → s = 2) (h1' : n' = 1 → s' = 2)
    (h : n.factorial * 2 ^ (n - 1) * s = n'.factorial * 2 ^ (n' - 1) * s') :
    n = n' ∧ s = s' := by
  have key : ∀ {a b s s' : ℕ}, 1 ≤ a → a < b → s ≤ 2 → 1 ≤ s' → (a = 1 → b = 2 → True) →
      a.factorial * 2 ^ (a - 1) * s < b.factorial * 2 ^ (b - 1) * s' := by
    intro a b s s' ha hab hs hs' _
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have h1 : (k + 2).factorial * 2 ^ (k + 1) ≤ b.factorial * 2 ^ (b - 1) :=
      Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : (k + 1).factorial * 2 ^ k * 2 < (k + 2).factorial * 2 ^ (k + 1) := by
      rw [Nat.factorial_succ (k + 1), pow_succ]
      have : 0 < (k + 1).factorial * 2 ^ k := by positivity
      nlinarith
    calc _ ≤ (k + 1).factorial * 2 ^ k * 2 := Nat.mul_le_mul_left _ hs
      _ < _ := h2
      _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_right _ hs'
  rcases lt_trichotomy n n' with hlt | rfl | hlt
  · have := key hn hlt (s := s) (s' := s') (by omega) (by omega) fun _ _ => trivial
    omega
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · have := key hn' hlt (s := s') (s' := s) (by omega) (by omega) fun _ _ => trivial
    omega

/-- The solutions of `N! = n! 2ᵏ` with `k ∈ {n - 1, n}` and `N ≥ 2`. -/
theorem factorial_eq_factorial_mul_two_pow {N n s : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    (hs : s = 1 ∨ s = 2) (h1 : n = 1 → s = 2)
    (h : N.factorial = n.factorial * 2 ^ (n - 1) * s) :
    (N = 2 ∧ n = 1) ∨ (N = 4 ∧ n = 3 ∧ s = 1) := by
  obtain ⟨k, hk, hks⟩ : ∃ k, N.factorial = n.factorial * 2 ^ k ∧
      ((k = n ∧ s = 2) ∨ (k = n - 1 ∧ s = 1)) := by
    rcases hs with rfl | rfl
    · exact ⟨n - 1, by rw [h, mul_one], Or.inr ⟨rfl, rfl⟩⟩
    · refine ⟨n, ?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [h, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have hk0 : 0 < k := by omega
  have hlt : n < N := by
    by_contra hle
    have h2 := Nat.factorial_le (not_lt.mp hle)
    have h3 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    have := Nat.factorial_pos n
    nlinarith
  obtain ⟨j, rfl⟩ : ∃ j, N = n + 1 + j := ⟨N - n - 1, by omega⟩
  have hasc : (n + 1).ascFactorial (j + 1) = 2 ^ k := by
    have h2 := Nat.factorial_mul_ascFactorial n (j + 1)
    rw [show n + (j + 1) = n + 1 + j by ring, hk] at h2
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) h2
  have hdvd : ∀ i ≤ j, n + 1 + i ∣ 2 ^ k := fun i hi => by
    rw [← hasc, Nat.ascFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun i => n + 1 + i) (Finset.mem_range.mpr (by omega))
  have h2 : n + 1 ∣ 2 ^ k := hdvd 0 (Nat.zero_le _)
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- `n + 1 = 2ᵏ`
    simp only [zero_add, Nat.ascFactorial_succ, Nat.ascFactorial_zero, mul_one, add_zero] at hasc
    rcases hks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : k < 2 := by
        by_contra hc
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
        have := Nat.lt_two_pow_self (n := l)
        rw [pow_add] at hasc; omega
      left; omega
    · have : n < 4 := by
        by_contra hc
        obtain ⟨l, rfl⟩ : ∃ l, n = l + 4 := ⟨n - 4, by omega⟩
        have := Nat.lt_two_pow_self (n := l)
        rw [show l + 4 - 1 = l + 3 by omega, pow_add] at hasc; omega
      interval_cases n
      · exact absurd (h1 rfl) (by norm_num)
      · norm_num at hasc
      · exact Or.inr ⟨rfl, rfl, rfl⟩
  · -- two consecutive factors
    have h3 : n + 2 ∣ 2 ^ k := hdvd 1 hj
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h3
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp at ha; omega
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp at hb
    have e1 := dvd_pow_self 2 ha0.ne'
    have e2 := dvd_pow_self 2 hb0.ne'
    omega

/-- `n! 2ⁿ⁻¹ 4ⁿ w` for `w ∈ {1, 2, 4}` determines `n` and `w`. -/
theorem card_dic_two_injective {n n' w w' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (hw : 1 ≤ w ∧ w ≤ 4)
    (hw' : 1 ≤ w' ∧ w' ≤ 4)
    (h : n.factorial * 2 ^ (n - 1) * 4 ^ n * w = n'.factorial * 2 ^ (n' - 1) * 4 ^ n' * w') :
    n = n' ∧ w = w' := by
  have key : ∀ {a b s s' : ℕ}, 1 ≤ a → a < b → s ≤ 4 → 1 ≤ s' →
      a.factorial * 2 ^ (a - 1) * 4 ^ a * s < b.factorial * 2 ^ (b - 1) * 4 ^ b * s' := by
    intro a b s s' ha hab hs hs'
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have h1 : (k + 2).factorial * 2 ^ (k + 1) * 4 ^ (k + 2) ≤
        b.factorial * 2 ^ (b - 1) * 4 ^ b :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le (by omega))
        (Nat.pow_le_pow_right two_pos (by omega))) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : (k + 1).factorial * 2 ^ k * 4 ^ (k + 1) * 4 <
        (k + 2).factorial * 2 ^ (k + 1) * 4 ^ (k + 2) := by
      rw [Nat.factorial_succ (k + 1), pow_succ 2, pow_succ 4 (k + 1)]
      have : 0 < (k + 1).factorial * 2 ^ k * 4 ^ (k + 1) := by positivity
      nlinarith
    calc _ ≤ (k + 1).factorial * 2 ^ k * 4 ^ (k + 1) * 4 := Nat.mul_le_mul_left _ hs
      _ < _ := h2
      _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_right _ hs'
  rcases lt_trichotomy n n' with hlt | rfl | hlt
  · have := key hn hlt hw.2 hw'.1; omega
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · have := key hn' hlt hw'.2 hw.1; omega

/-! ### The groups `G_n(D_m, H)` -/

theorem DicSub.noncycIndex_eq (d : DicSub) : d.noncycIndex = 1 ∨ d.noncycIndex = 2 := by
  cases d <;> simp [noncycIndex]

/-- The order of `G_n(D_2, H)`. -/
theorem card_ofPair_dic_two {n : ℕ} (hn : 1 ≤ n) {d : DicSub} (h : (QPair.dic 2 d).Valid) :
    ∃ w, 2 * Nat.card (ofPair (ι := Fin n) (dicyclicQ 2) (QPair.dic 2 d).H) =
        n.factorial * 2 ^ (n - 1) * 4 ^ n * w ∧
      ((d = .cm ∧ w = 1) ∨ (d = .half ∧ w = 2) ∨ (d = .full ∧ w = 4)) := by
  have h1 := card_ofPair_dic hn h
  have h2 := card_H_mul h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1 ⊢
  have key : ∀ c, Nat.card (QPair.dic 2 d).H = 2 * c →
      2 * Nat.card (ofPair (ι := Fin (k + 1)) (dicyclicQ 2) (QPair.dic 2 d).H) =
        (k + 1).factorial * 2 ^ k * 4 ^ (k + 1) * c := fun c hc => by
    rw [h1, hc, show 4 * 2 = 2 * 4 by rfl, mul_pow, pow_succ 4]
    ring
  cases d with
  | cm => exact ⟨1, key 1 (by simp only [DicSub.diagIndex, DicSub.noncycIndex] at h2; omega),
      Or.inl ⟨rfl, rfl⟩⟩
  | c2m => exact absurd rfl (h.2.2 rfl)
  | half => exact ⟨2, key 2 (by simp only [DicSub.diagIndex, DicSub.noncycIndex] at h2; omega),
      Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | full => exact ⟨4, key 4 (by simp only [DicSub.diagIndex, DicSub.noncycIndex] at h2; omega),
      Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- **Isomorphic groups `G_n(D_m, H)` have the same parameters.** -/
theorem dic_params_eq_of_mulEquiv {n n' m m' : ℕ} {d d' : DicSub} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : (QPair.dic m d).Valid) (h' : (QPair.dic m' d').Valid) (hfull : n = 1 → d = .full)
    (hfull' : n' = 1 → d' = .full)
    (φ : ofPair (ι := Fin n) (dicyclicQ m) (QPair.dic m d).H ≃*
      ofPair (ι := Fin n') (dicyclicQ m') (QPair.dic m' d').H) :
    n = n' ∧ m = m' ∧ d = d' := by
  have hm : 2 ≤ m := h.1
  have hm' : 2 ≤ m' := h'.1
  have hG := Nat.card_congr φ.toEquiv
  by_cases h3 : 3 ≤ m ∨ 3 ≤ m'
  · obtain ⟨c, hc, h1, h2, hcf, hcard⟩ := hasSCData_dic hn h hfull
    obtain ⟨c', hc', h1', h2', hcf', hcard'⟩ := hasSCData_dic hn' h' hfull'
    obtain ⟨hmm, rfl⟩ : 2 * m = 2 * m' ∧ c = c' := by
      rcases h3 with h3 | h3
      · obtain ⟨e1, e2⟩ := h1'.eq_of_mulEquiv (h2 h3) φ.symm
        exact ⟨e1.symm, e2.symm⟩
      · exact h1.eq_of_mulEquiv (h2' h3) φ
    obtain rfl : m = m' := by omega
    rw [hcard, hcard'] at hG
    obtain ⟨rfl, hs⟩ := quot_dic_injective hn hn' d.noncycIndex_eq d'.noncycIndex_eq
      (fun h => by rw [hfull h]; rfl) (fun h => by rw [hfull' h]; rfl)
      (Nat.eq_of_mul_eq_mul_right hc hG)
    exact ⟨rfl, rfl, DicSub.eq_of_index_eq (Nat.eq_of_mul_eq_mul_left hc (hcf.trans hcf'.symm)) hs⟩
  · obtain rfl : m = 2 := by omega
    obtain rfl : m' = 2 := by omega
    obtain ⟨w, hw, hd⟩ := card_ofPair_dic_two hn h
    obtain ⟨w', hw', hd'⟩ := card_ofPair_dic_two hn' h'
    rw [hG, hw'] at hw
    obtain ⟨rfl, rfl⟩ := card_dic_two_injective hn' hn (by omega) (by omega) hw
    refine ⟨rfl, rfl, ?_⟩
    rcases hd with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hd' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> first | rfl | omega

/-! ### Comparison with the groups `G(m, p, n)` -/

section Complex

open ComplexReflectionGroup

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **No group `G_n(D_m, H)` is isomorphic to a group `G(m', p, N)`.** -/
theorem not_mulEquiv_dic_monomialGroup {n m : ℕ} {d : DicSub} (hn : 1 ≤ n)
    (h : (QPair.dic m d).Valid) (hfull : n = 1 → d = .full) {N m' p : ℕ}
    (b : OrthonormalBasis (Fin N) ℂ W) (hm' : 2 ≤ m') (hpm : p ∣ m') (hN : 2 ≤ N)
    (h222 : ¬ (N = 2 ∧ m' = 2 ∧ p = 2)) (h442 : ¬ (N = 2 ∧ m' = 4 ∧ p = 4))
    (φ : ofPair (ι := Fin n) (dicyclicQ m) (QPair.dic m d).H ≃*
      ComplexReflectionGroup.monomialGroup b m' p) : False := by
  have hm : 2 ≤ m := h.1
  have hG := Nat.card_congr φ.toEquiv
  -- In rank one, every involution is central.
  have hone : n ≠ 1 := by
    rintro rfl
    obtain ⟨x, hx, hxc⟩ := exists_sq_eq_one_notMem_center b hm' hpm (by simpa using hN)
      (by simpa using h222)
    refine hxc ?_
    have h1 := mem_center_of_sq_eq_one (x := φ.symm x) (by rw [← map_pow, hx, map_one])
    refine Subgroup.mem_center_iff.mpr fun g => φ.symm.injective ?_
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp h1 _
  obtain ⟨c, hc, h1, h2, hcf, hcard⟩ := hasSCData_dic hn h hfull
  obtain ⟨c', h1', h2', hcp, hcard'⟩ := hasSCData_monomialGroup b hm' hpm (by simpa using hN)
    (by simpa using h222) (by simpa using h442)
  rw [Fintype.card_fin] at h2' hcp hcard'
  by_cases h3 : 3 ≤ m ∨ ¬ IsExceptionalMonomial m' p N
  · obtain ⟨rfl, rfl⟩ : 2 * m = m' ∧ c = c' := by
      rcases h3 with h3 | h3
      · obtain ⟨e1, e2⟩ := h1'.eq_of_mulEquiv (h2 h3) φ.symm
        exact ⟨e1.symm, e2.symm⟩
      · exact h1.eq_of_mulEquiv (h2' h3) φ
    rw [hcard, hcard'] at hG
    rcases factorial_eq_factorial_mul_two_pow hN hn d.noncycIndex_eq
      (fun h => by rw [hfull h]; rfl) (Nat.eq_of_mul_eq_mul_right hc hG).symm with
      ⟨-, rfl⟩ | ⟨rfl, rfl, hs⟩
    · exact hone rfl
    · -- `G_3(D_m, H)` and `G(2m, p, 4)`
      obtain ⟨hp, hd⟩ : p = 2 * m ∧ d = .c2m := by
        have e : c * p = c * (2 * m * d.diagIndex) := by
          rw [hcp, pow_succ, ← hcf]; ring
        have e2 := Nat.eq_of_mul_eq_mul_left hc e
        have hle := Nat.le_of_dvd (by omega) hpm
        cases d with
        | cm => simp only [DicSub.diagIndex] at e2; omega
        | c2m => simp only [DicSub.diagIndex] at e2; exact ⟨by omega, rfl⟩
        | half => simp [DicSub.noncycIndex] at hs
        | full => simp [DicSub.noncycIndex] at hs
      subst hp hd
      have hneg : (-1 : ℍˣ) ∈ cyclicQ (2 * m) :=
        QPair.cyclicQ_le_of_dvd (dvd_mul_right 2 m) neg_one_mem_cyclicQ_two
      obtain ⟨x, hx, hx2, hxc, hxg⟩ := exists_sq_eq_one_of_card_eq_three
        (H_dic_le h) (H := (QPair.dic m .c2m).H) hneg
      have hsc := isSelfCentralizing_diagIn_cyclicQ (ι := Fin 3) (H_dic_le h)
        (commutator_le_H_dic h) (Or.inl inferInstance) hm
      have hE : ¬ IsExceptionalMonomial (2 * m) (2 * m) 4 := by
        unfold IsExceptionalMonomial; omega
      have hlarge : (diagonalPart b (2 * m) (2 * m)).IsLargestAbelianNormal :=
        ⟨isAbelianNormal_diagonalPart b, fun M hM =>
          le_diagonalPart_of_isAbelianNormal b hm' hpm (by simp) (by simp) (by simp)
            (by simpa using hE) hM⟩
      have hmap := hsc.map_eq hlarge φ
      have hyB : φ x ∈ diagonalPart b (2 * m) (2 * m) := by
        rw [← hmap]
        exact ⟨x, ⟨hx.1, fun i => QPair.cyclicQ_le_of_dvd (dvd_mul_right 2 m) (hx.2 i)⟩, rfl⟩
      have hcen : ∀ z, φ z ∈ Subgroup.center (ComplexReflectionGroup.monomialGroup b (2 * m)
          (2 * m)) → z ∈ Subgroup.center _ := fun z hz =>
        Subgroup.mem_center_iff.mpr fun g => φ.injective (by
          rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hz _)
      obtain ⟨g, hg1, hg2⟩ := exists_conj_mul_mem_center b (by omega) hyB
        (by rw [← map_pow, hx2, map_one]) fun hc => hxc (hcen x hc)
      obtain ⟨g, rfl⟩ := φ.surjective g
      rw [← map_inv, ← map_mul, ← map_mul] at hg1 hg2
      rw [← map_mul] at hg1
      exact hg2 (congrArg φ (hxg g (hcen _ hg1)))
  · -- `m = 2` and an exceptional group: the orders differ.
    push Not at h3
    obtain ⟨h3, hE⟩ := h3
    obtain rfl : m = 2 := by omega
    obtain ⟨w, hw, hd⟩ := card_ofPair_dic_two hn h
    rw [hG, hcard'] at hw
    have hc' : N.factorial * c' ≤ 384 ∧ N.factorial * c' ≠ 32 ∧ N.factorial * c' ≠ 64 ∧
        N.factorial * c' ≠ 128 := by
      rcases hE with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;> norm_num [Nat.factorial] at hcp ⊢ <;> omega
    by_cases hn2 : n = 2
    · subst hn2
      norm_num [Nat.factorial] at hw
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have h1 : 6 * 4 * 64 * 1 ≤ (k + 3).factorial * 2 ^ (k + 3 - 1) * 4 ^ (k + 3) * w := by
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) (by omega)
        · exact (Nat.factorial_le (show 3 ≤ k + 3 by omega)).trans' (by norm_num [Nat.factorial])
        · exact (Nat.pow_le_pow_right two_pos (show 2 ≤ k + 3 - 1 by omega)).trans' (by norm_num)
        · exact (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ k + 3 by omega)).trans'
            (by norm_num)
      omega

end Complex

end SymplecticReflectionGroup
