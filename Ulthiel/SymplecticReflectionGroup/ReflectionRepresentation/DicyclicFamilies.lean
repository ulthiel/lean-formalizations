/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MonomialFamilies

/-!
# Isomorphisms between the groups `G_m(a, b, r)` and the other monomial groups

Isomorphic groups `G_m(a, b, r)` [Wal25] have the same parameters
(`SymplecticReflectionGroup.dicPairs_params_eq_of_mulEquiv`), and they are isomorphic neither to the
groups `G_n(D_m, H)` nor to the groups `G(m, p, n)`
(`SymplecticReflectionGroup.not_mulEquiv_dic_dicPairs`,
`SymplecticReflectionGroup.not_mulEquiv_dicPairs_monomialGroup`). The exponent, the order and the
index of the diagonal subgroup determine `m` and `r`. To find `a` and `b`, we use the orders of the
diagonal elements which commute with a non-diagonal element.

The proofs are our own.

## References

* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849 (2025).
-/

@[expose] public section

open scoped Quaternion

namespace SymplecticReflectionGroup

open MonomialMatrix

/-- The parameters for which the diagonal subgroup of `G_m(a, b, r)` is not the largest abelian
normal subgroup. -/
def IsExceptionalDic (m a b r : ℕ) : Prop := a = 1 ∧ r = m ∧ (b = m ∨ m = 2 * b)

section Params

variable {m a b r m' a' b' r' : ℕ}

/-- The exceptional parameters have `m ≥ 3`. -/
theorem DicCanon.three_le_of_isExceptionalDic (h : DicCanon m a b r) (hab : ¬ (a = 1 ∧ b = 1))
    (hE : IsExceptionalDic m a b r) : 3 ≤ m := by
  obtain ⟨rfl, rfl, hb⟩ := hE
  obtain ⟨h1, -, -, -, -, -, h2, -⟩ := h
  by_contra hc
  obtain rfl : r = 2 := by omega
  rcases hb with rfl | hb
  · rcases h2 with h2 | ⟨-, h2⟩
    · omega
    · exact absurd h2 (by decide)
  · exact hab ⟨rfl, by omega⟩

/-- The exceptional parameters are determined by `m`. -/
theorem DicCanon.eq_of_isExceptionalDic (h : DicCanon m a b r) (h' : DicCanon m a' b' r')
    (hE : IsExceptionalDic m a b r) (hE' : IsExceptionalDic m a' b' r') :
    a = a' ∧ b = b' ∧ r = r' := by
  have key : ∀ {b : ℕ}, DicCanon m 1 b m → b = m → Odd m := fun {b} h hb => by
    subst hb
    obtain ⟨h1, -, -, -, -, -, h2 | ⟨-, h2⟩, -⟩ := h
    · omega
    · simpa using h2
  obtain ⟨rfl, rfl, hb⟩ := hE
  obtain ⟨rfl, rfl, hb'⟩ := hE'
  refine ⟨rfl, ?_, rfl⟩
  rcases hb with hb | hb <;> rcases hb' with hb' | hb'
  · omega
  · obtain ⟨k, hk⟩ := key h hb; omega
  · obtain ⟨k, hk⟩ := key h' hb'; omega
  · omega

/-- The product `a b` depends only on `m` and `r`. -/
theorem DicCanon.eq_of_mul_eq (h : DicCanon m a b r) (h' : DicCanon m a' b' r) :
    a * b = a' * b' := by
  rcases h.2.2.2.2.2.2.1 with h1 | ⟨h1, k, hk⟩ <;>
    rcases h'.2.2.2.2.2.2.1 with h2 | ⟨h2, k', hk'⟩ <;> omega

/-- The parameter `r` is at least three, unless `a = b = 1`. -/
theorem DicCanon.two_lt (h : DicCanon m a b r) (hab : ¬ (a = 1 ∧ b = 1)) : 2 < r := by
  obtain ⟨-, ha, hle, -, -, -, h2, -⟩ := h
  have h3 : 2 ≤ a * b := by
    have : 2 ≤ b := by by_contra hc; exact hab ⟨by omega, by omega⟩
    nlinarith
  rcases h2 with h2 | ⟨h2, k, hk⟩ <;> omega

variable (h : DicCanon m a b r) (hA : ∀ p ∈ dicPairs m a b r, p.swap ∈ dicPairs m a b r)

include h in
/-- The data of `G_m(a, b, r)`. -/
theorem hasSCData_dicPairs (hab : ¬ (a = 1 ∧ b = 1)) :
    ∃ c, 0 < c ∧ HasSCData (ofPairs (dicPairs m a b r) hA) (2 * m) c ∧
      (¬ IsExceptionalDic m a b r →
        HasLargestSCData (ofPairs (dicPairs m a b r) hA) (2 * m) c) ∧
      c * r = (2 * m) ^ 2 ∧ Nat.card (ofPairs (dicPairs m a b r) hA) = 4 * c := by
  obtain ⟨c, h1, h2, h3⟩ := hasSCData_ofPairs h hA
  have hm : 0 < m := by have := h.1; omega
  have hcr : c * r = (2 * m) ^ 2 := by
    have hfin := IsCohenRankTwoCanon.isOfFinOrder (Or.inl ⟨m, a, b, r, h, rfl⟩)
    have e1 := Nat.card_congr (pairGroupEquiv isFrame_stdFrame_two _ hA fun p hp =>
      (norm_eq_one_of_mem_pairs hfin hp).1).toEquiv
    have e2 := card_dicPairs_group isFrame_stdFrame_two hm h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    obtain ⟨k, hk⟩ := h.dvd_two_mul
    have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
    rw [Nat.div_eq_of_eq_mul_right hr hk, ← e1, h3] at e2
    have e3 : c = 2 * m * k := by linarith
    rw [e3, pow_two]
    nth_rw 3 [hk]
    ring
  refine ⟨c, Nat.pos_of_ne_zero fun h0 => ?_, h1, h2 hab, hcr, h3⟩
  rw [h0, zero_mul] at hcr
  exact (pow_pos (by omega : 0 < 2 * m) 2).ne hcr

end Params

section Comparison

variable {m a b r m' a' b' r' : ℕ}
  (h : DicCanon m a b r) (hA : ∀ p ∈ dicPairs m a b r, p.swap ∈ dicPairs m a b r)
  (hab : ¬ (a = 1 ∧ b = 1))
include h hab

omit hab in
/-- `a ∣ a'` or `b ∣ a'`, if an isomorphism `G_m(a, b, r) ≃ G_m(a', b', r')` maps the diagonal
subgroup onto the diagonal subgroup. -/
theorem dvd_of_map_diagIn_eq (h' : DicCanon m a' b' r')
    (hA' : ∀ p ∈ dicPairs m a' b' r', p.swap ∈ dicPairs m a' b' r')
    (φ : ofPairs (dicPairs m a b r) hA ≃* ofPairs (dicPairs m a' b' r') hA')
    (hφ : (diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))).map
      (φ : ofPairs (dicPairs m a b r) hA →* ofPairs (dicPairs m a' b' r') hA') =
        diagIn (ofPairs (dicPairs m a' b' r') hA') (cyclicQ (2 * m))) :
    a ∣ a' ∨ b ∣ a' := by
  have hm : 0 < m := by have := h.1; omega
  obtain ⟨y, hy, g, hg, hgy, hord⟩ := exists_commute_orderOf h' hA'
  have hmem := fun z => Subgroup.mem_iff_of_map_eq φ hφ z
  obtain ⟨x, rfl⟩ := φ.surjective y
  obtain ⟨g, rfl⟩ := φ.surjective g
  have hxg : Commute g x := φ.injective (by rw [map_mul, map_mul]; exact hgy)
  have key : ∀ c, 0 < c → c ∣ m → x ^ (2 * m / c) = 1 → c ∣ a' := by
    intro c hc hcm hx
    have h1 := hord _ (by rw [← map_pow, hx, map_one])
    have ha' : a' ∣ 2 * m := h'.2.2.2.1.mul_left 2
    have hc' : c ∣ 2 * m := hcm.mul_left 2
    obtain ⟨u, hu⟩ := hc'
    obtain ⟨v, hv⟩ := ha'
    have ha0 : 0 < a' := h'.2.1
    rw [Nat.div_eq_of_eq_mul_right hc hu, Nat.div_eq_of_eq_mul_right ha0 hv] at h1
    obtain ⟨w, rfl⟩ := h1
    have hv0 : 0 < v := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
    exact ⟨w, Nat.eq_of_mul_eq_mul_right hv0 (by rw [← hv, hu]; ring)⟩
  have hb : 0 < b := lt_of_lt_of_le h.2.1 h.2.2.1
  rcases pow_eq_one_of_commute h hA ((hmem x).mp hy) (fun hc => hg ((hmem g).mpr hc)) hxg with
    h1 | h1
  · exact Or.inl (key a h.2.1 h.2.2.2.1 h1)
  · exact Or.inr (key b hb h.2.2.2.2.1 h1)

/-- **Isomorphic groups `G_m(a, b, r)` have the same parameters.** -/
theorem dicPairs_params_eq_of_mulEquiv (h' : DicCanon m' a' b' r') (hab' : ¬ (a' = 1 ∧ b' = 1))
    (hA' : ∀ p ∈ dicPairs m' a' b' r', p.swap ∈ dicPairs m' a' b' r')
    (φ : ofPairs (dicPairs m a b r) hA ≃* ofPairs (dicPairs m' a' b' r') hA') :
    m = m' ∧ a = a' ∧ b = b' ∧ r = r' := by
  have hG := Nat.card_congr φ.toEquiv
  obtain ⟨c, hc, h1, h2, hcr, hcard⟩ := hasSCData_dicPairs h hA hab
  obtain ⟨c', hc', h1', h2', hcr', hcard'⟩ := hasSCData_dicPairs h' hA' hab'
  obtain rfl : c = c' := by omega
  by_cases hE : ¬ IsExceptionalDic m a b r ∨ ¬ IsExceptionalDic m' a' b' r'
  · have hmm : 2 * m = 2 * m' := by
      rcases hE with hE | hE
      · exact (h1'.eq_of_mulEquiv (h2 hE) φ.symm).1.symm
      · exact (h1.eq_of_mulEquiv (h2' hE) φ).1
    obtain rfl : m = m' := by omega
    obtain rfl : r = r' := Nat.eq_of_mul_eq_mul_left hc (hcr.trans hcr'.symm)
    have hφ : (diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))).map
        (φ : ofPairs (dicPairs m a b r) hA →* ofPairs (dicPairs m a' b' r) hA') =
          diagIn (ofPairs (dicPairs m a' b' r) hA') (cyclicQ (2 * m)) := by
      rcases hE with hE | hE
      · have := (isSelfCentralizing_diagIn_dicPairs h' hA').map_eq
          (isLargestAbelianNormal_diagIn_dicPairs h hA hab hE) φ.symm
        rw [← this]
        ext z
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          simpa using hw
        · intro hz
          exact ⟨φ.symm z, ⟨z, hz, rfl⟩, by simp⟩
      · exact (isSelfCentralizing_diagIn_dicPairs h hA).map_eq
          (isLargestAbelianNormal_diagIn_dicPairs h' hA' hab' hE) φ
    have hφ' : (diagIn (ofPairs (dicPairs m a' b' r) hA') (cyclicQ (2 * m))).map
        (φ.symm : ofPairs (dicPairs m a' b' r) hA' →* ofPairs (dicPairs m a b r) hA) =
          diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m)) := by
      rw [← hφ]
      ext z
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        simpa using hw
      · intro hz
        exact ⟨φ z, ⟨z, hz, rfl⟩, by simp⟩
    have e1 := dvd_of_map_diagIn_eq h hA h' hA' φ hφ
    have e2 := dvd_of_map_diagIn_eq h' hA' h hA φ.symm hφ'
    have ha := h.2.1
    have ha' := h'.2.1
    have hle := h.2.2.1
    have hle' := h'.2.2.1
    obtain rfl : a = a' := by
      refine le_antisymm ?_ ?_
      · rcases e1 with e | e <;> have := Nat.le_of_dvd ha' e <;> omega
      · rcases e2 with e | e <;> have := Nat.le_of_dvd ha e <;> omega
    exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left ha (h.eq_of_mul_eq h'), rfl⟩
  · push Not at hE
    obtain rfl : m = m' := by
      have e1 := hE.1.2.1
      have e2 := hE.2.2.1
      subst e1 e2
      have h0 : 0 < r := by have := h.1; omega
      have h0' : 0 < r' := by have := h'.1; omega
      have e3 : c = 4 * r := Nat.eq_of_mul_eq_mul_right h0 (by rw [hcr]; ring)
      have e4 : c = 4 * r' := Nat.eq_of_mul_eq_mul_right h0' (by rw [hcr']; ring)
      omega
    exact ⟨rfl, h.eq_of_isExceptionalDic h' hE.1 hE.2⟩

/-- **No group `G_m(a, b, r)` is isomorphic to a group `G_n(D_{m'}, H)`.** -/
theorem not_mulEquiv_dic_dicPairs {n : ℕ} {d : DicSub} (hn : 1 ≤ n)
    (hv : (QPair.dic m' d).Valid) (hfull : n = 1 → d = .full)
    (φ : ofPair (ι := Fin n) (dicyclicQ m') (QPair.dic m' d).H ≃*
      ofPairs (dicPairs m a b r) hA) : False := by
  have hm : 2 ≤ m := h.1
  have hm' : 2 ≤ m' := hv.1
  have hG := Nat.card_congr φ.toEquiv
  obtain ⟨c, hc, h1, h2, hcr, hcard⟩ := hasSCData_dicPairs h hA hab
  obtain ⟨c', hc', h1', h2', hcf', hcard'⟩ := hasSCData_dic hn hv hfull
  by_cases h3 : 3 ≤ m' ∨ ¬ IsExceptionalDic m a b r
  · obtain ⟨hmm, rfl⟩ : 2 * m' = 2 * m ∧ c' = c := by
      rcases h3 with h3 | h3
      · obtain ⟨e1, e2⟩ := h1.eq_of_mulEquiv (h2' h3) φ.symm
        exact ⟨e1.symm, e2.symm⟩
      · exact h1'.eq_of_mulEquiv (h2 h3) φ
    rw [hcard, hcard'] at hG
    obtain ⟨rfl, -⟩ := quot_dic_injective hn one_le_two d.noncycIndex_eq (Or.inl rfl)
      (fun h => by rw [hfull h]; rfl) (by norm_num)
      ((Nat.eq_of_mul_eq_mul_right hc hG).trans (by norm_num [Nat.factorial]))
    rw [hmm, ← hcr] at hcf'
    have e := Nat.eq_of_mul_eq_mul_left hc hcf'
    have h4 := h.two_lt hab
    have h5 : d.diagIndex ≤ 2 := by cases d <;> simp [DicSub.diagIndex]
    omega
  · push Not at h3
    obtain ⟨h3, hE⟩ := h3
    obtain rfl : m' = 2 := by omega
    have hm3 := h.three_le_of_isExceptionalDic hab hE
    by_cases h4 : 3 ≤ n ∨ ∃ x ∈ (QPair.dic 2 d).H, x ^ 2 ≠ 1
    · -- Abelian normal subgroups have exponent at most four.
      have hN := (isSelfCentralizing_diagIn_dicPairs h hA).1.map_mulEquiv φ.symm
      have hexp : 2 * m ∣ 4 := by
        rw [← exponent_diagIn_dicPairs h hA]
        refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => Subtype.ext ?_
        have h5 := pow_four_eq_one_of_isAbelianNormal (ι := Fin n) (H_dic_le hv)
          (commutator_le_H_dic hv) (by simpa using h4) hN ⟨x.1, x.2, rfl⟩
        exact φ.symm.injective (by
          rw [OneMemClass.coe_one, map_one, SubmonoidClass.coe_pow, map_pow]; exact h5)
      have := Nat.le_of_dvd (by norm_num) hexp
      omega
    · -- Only `n = 2` and `H = C_2` remain, with order `32`.
      push Not at h4
      obtain ⟨hn3, hH⟩ := h4
      have hkD : kD ^ 2 ≠ 1 := by
        rw [pow_two, kD_mul_kD (m := 2) two_pos, zpow_natCast, ne_eq,
          ωD_pow_eq_one_iff two_pos]
        norm_num
      have hd : d = .cm := by
        cases d with
        | cm => rfl
        | c2m => exact absurd rfl (hv.2.2 rfl)
        | half => exact absurd (hH kD (kD_mem _)) hkD
        | full => exact absurd (hH kD (kD_mem _)) hkD
      subst hd
      have hn2 : n = 2 := by
        by_contra hc
        obtain rfl : n = 1 := by omega
        cases hfull rfl
      subst hn2
      obtain ⟨w, hw, hd⟩ := card_ofPair_dic_two one_le_two hv
      obtain rfl : w = 1 := by simpa using hd
      norm_num [Nat.factorial] at hw
      rw [hG, hcard] at hw
      obtain ⟨-, rfl, -⟩ := hE
      have e : c = 4 * r := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (by rw [hcr]; ring)
      omega

/-- **No group `G_m(a, b, r)` is isomorphic to a group `G(m', p, N)`.** -/
theorem not_mulEquiv_dicPairs_monomialGroup {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {N p : ℕ} (e : OrthonormalBasis (Fin N) ℂ W) (hm' : 2 ≤ m')
    (hpm : p ∣ m') (hN : 2 ≤ N) (h222 : ¬ (N = 2 ∧ m' = 2 ∧ p = 2))
    (h442 : ¬ (N = 2 ∧ m' = 4 ∧ p = 4))
    (φ : ofPairs (dicPairs m a b r) hA ≃* ComplexReflectionGroup.monomialGroup e m' p) :
    False := by
  have hG := Nat.card_congr φ.toEquiv
  obtain ⟨c, hc, h1, h2, hcr, hcard⟩ := hasSCData_dicPairs h hA hab
  obtain ⟨c', h1', h2', hcp, hcard'⟩ := hasSCData_monomialGroup e hm' hpm (by simpa using hN)
    (by simpa using h222) (by simpa using h442)
  rw [Fintype.card_fin] at h2' hcp hcard'
  by_cases h3 : ¬ IsExceptionalDic m a b r ∨
      ¬ ComplexReflectionGroup.IsExceptionalMonomial m' p N
  · obtain rfl : c' = c := by
      rcases h3 with h3 | h3
      · exact (h1'.eq_of_mulEquiv (h2 h3) φ.symm).2
      · exact (h1.eq_of_mulEquiv (h2' h3) φ).2.symm
    rw [hcard, hcard'] at hG
    have h4 : 4 = N.factorial := Nat.eq_of_mul_eq_mul_right hc hG
    by_cases h5 : N = 2
    · subst h5; norm_num [Nat.factorial] at h4
    · have := Nat.factorial_le (show 3 ≤ N by omega)
      norm_num [Nat.factorial] at this
      omega
  · push Not at h3
    obtain ⟨hE, hE'⟩ := h3
    have hm3 := h.three_le_of_isExceptionalDic hab hE
    obtain ⟨rfl, rfl, -⟩ := hE
    have e1 : c = 4 * r := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (by rw [hcr]; ring)
    rw [hcard, hcard', e1] at hG
    -- An element of order `2m`.
    obtain ⟨x, -, -, -, -, hx⟩ := exists_commute_orderOf h hA
    rw [Nat.div_one] at hx
    have key : ∀ q, q ∣ 2 → ∀ e : OrthonormalBasis (Fin 4) ℂ W,
        (ofPairs (dicPairs r 1 b r) hA ≃* ComplexReflectionGroup.monomialGroup e 2 q) →
          r ≤ 4 := fun q _ e ψ => by
      rcases pow_eq_one_of_mem_monomialGroup_two_four e (ψ x) with h4 | h4 <;>
        rw [← map_pow] at h4 <;>
        have h5 := Nat.le_of_dvd (by norm_num) (hx _ (ψ.injective (h4.trans (map_one ψ).symm))) <;>
        omega
    rcases hE' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · norm_num [Nat.factorial] at hcp hG; omega
    · norm_num [Nat.factorial] at hcp hG; omega
    · norm_num [Nat.factorial] at hcp hG; omega
    · have := key _ (one_dvd _) e φ
      norm_num [Nat.factorial] at hcp hG; omega
    · have := key _ dvd_rfl e φ
      norm_num [Nat.factorial] at hcp hG; omega

end Comparison

end SymplecticReflectionGroup
