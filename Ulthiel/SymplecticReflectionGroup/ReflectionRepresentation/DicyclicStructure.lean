/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.FamilyModels

/-!
# The structure of the groups `G_m(a, b, r)`

The groups `G_m(a, b, r)` of rank two [Wal25] consist of the monomial matrices with entries in a
group `A` of pairs of elements of the binary dihedral group `D_m`. The diagonal matrices with
entries in `C_{2m}` form a self-centralizing abelian normal subgroup `B`
(`MonomialMatrix.isSelfCentralizing_diagIn_dicPairs`) of index four. It is the largest abelian
normal subgroup except for two series of parameters, `(m, 1, m, m)` with odd `m` and
`(2b, 1, b, 2b)` (`MonomialMatrix.isLargestAbelianNormal_diagIn_dicPairs`).

The proofs are our own.

## References

* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849 (2025).
-/

@[expose] public section

open scoped Quaternion

open SymplecticReflectionGroup

namespace MonomialMatrix

theorem fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    (σ = 1 ∧ σ 0 = 0 ∧ σ 1 = 1) ∨ (σ ≠ 1 ∧ σ 0 = 1 ∧ σ 1 = 0) := by
  revert σ; decide

variable {A : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}

theorem diag_mem_ofPairs {x y : ℍˣ} (h : (x, y) ∈ A) : diag ![x, y] ∈ ofPairs A hA := h

variable {m a b r : ℕ}

/-- The parameter `r` of `G_m(a, b, r)` divides `2m`. -/
theorem _root_.SymplecticReflectionGroup.DicCanon.dvd_two_mul (h : DicCanon m a b r)
    : r ∣ 2 * m := by
  obtain ⟨-, -, -, ham, hbm, hab, hr, -⟩ := h
  have := hab.mul_dvd_of_dvd_of_dvd ham hbm
  rcases hr with rfl | ⟨rfl, -⟩
  · exact mul_dvd_mul_left 2 this
  · exact this.mul_left 2

section Lattice

variable (h : DicCanon m a b r)
include h

/-- The pair `(ω^a, ω^{-a})` belongs to the group of pairs of `G_m(a, b, r)`. -/
theorem alpha_mem : (ωD m ^ (a : ℤ), ωD m ^ (-(a : ℤ))) ∈ dicPairs m a b r := by
  obtain ⟨hm, -, -, ham, hbm, hab, hr, -⟩ := h
  exact (alpha_dicPairs (by omega) ham hbm hab hr a).mpr dvd_rfl

/-- The pair `(ω^b, ω^b)` belongs to the group of pairs of `G_m(a, b, r)`. -/
theorem beta_mem : (ωD m ^ (b : ℤ), ωD m ^ (b : ℤ)) ∈ dicPairs m a b r := by
  obtain ⟨hm, -, -, ham, hbm, hab, hr, -⟩ := h
  exact (beta_dicPairs (by omega) hbm hab hr b).mpr dvd_rfl

omit h in
/-- The pair `(ω^r, 1)` belongs to the group of pairs of `G_m(a, b, r)`. -/
theorem rho_mem : (ωD m ^ (r : ℤ), ωD m ^ (0 : ℤ)) ∈ dicPairs m a b r := by
  rw [zpow_natCast, zpow_zero]
  exact Subgroup.subset_closure (by simp [dicGens])

/-- An element of the pairs of `G_m(a, b, r)` lies in `C_{2m} × C_{2m}` or in
`C_{2m} k × C_{2m} k`. -/
theorem dicPairs_cases {p : ℍˣ × ℍˣ} (hp : p ∈ dicPairs m a b r) :
    ∃ i j : ℤ, p = (ωD m ^ i, ωD m ^ j) ∨ p = (ωD m ^ i * kD, ωD m ^ j * kD) := by
  obtain ⟨hm, -, -, -, hbm, -⟩ := h
  obtain ⟨i, j, -, hp | hp⟩ := mem_dicPairs_cases (by omega) hbm hp
  · exact ⟨i, j, Or.inl hp⟩
  · exact ⟨i, _, Or.inr hp⟩

/-- `m` does not divide `a`. -/
theorem not_dvd_a : ¬ m ∣ a := by
  obtain ⟨hm, ha, hle, ham, hbm, hab, -⟩ := h
  intro hma
  have : a = m := Nat.dvd_antisymm ham hma
  subst this
  have h1 : b ∣ 1 := by
    have := Nat.dvd_gcd hbm dvd_rfl
    rwa [hab] at this
  have := Nat.le_of_dvd one_pos h1
  omega

/-- `m` does not divide `2a`, unless `a = b = 1`. -/
theorem not_dvd_two_mul_a (hab1 : ¬ (a = 1 ∧ b = 1)) : ¬ m ∣ 2 * a := by
  have hna := not_dvd_a h
  obtain ⟨hm, ha, hle, ham, hbm, hab, hr, h1, h2, h3⟩ := h
  intro hma
  obtain ⟨c, hc⟩ := ham
  obtain ⟨d, hd⟩ := hma
  have hcd : c * d = 2 := by
    have : a * (c * d) = a * 2 := by rw [← mul_assoc, ← hc, ← hd, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left ha this
  have hc2 : c = 1 ∨ c = 2 := by
    have : c ∣ 2 := ⟨d, hcd.symm⟩
    exact (Nat.dvd_prime Nat.prime_two).mp this
  rcases hc2 with rfl | rfl
  · exact hna ⟨1, by omega⟩
  · have hb2 : b ∣ 2 := (Nat.Coprime.symm hab).dvd_of_dvd_mul_left (hc ▸ hbm)
    have := Nat.le_of_dvd two_pos hb2
    have hb' : b = 1 ∨ b = 2 := (Nat.dvd_prime Nat.prime_two).mp hb2
    rcases hb' with rfl | rfl
    · exact hab1 ⟨by omega, rfl⟩
    · have : a = 1 := by
        rcases (show a = 1 ∨ a = 2 by omega) with h | h
        · exact h
        · subst h; norm_num at hab
      subst this
      rcases hr with rfl | ⟨rfl, ho⟩
      · exact h1 ⟨by omega, by omega⟩
      · exact absurd ho (by decide)

/-- If `m` divides `2 b` and `r`, then the parameters are `(m, 1, m, m)` or `(2b, 1, b, 2b)`. -/
theorem eq_of_dvd_two_mul_b (hmb : m ∣ 2 * b) (hmr : m ∣ r) :
    a = 1 ∧ r = m ∧ (b = m ∨ m = 2 * b) := by
  obtain ⟨hm, ha, hle, ham, hbm, hab, hr, h1, h2, h3⟩ := h
  have hb : 0 < b := by omega
  obtain ⟨c, hc⟩ := hbm
  obtain ⟨d, hd⟩ := hmb
  have hcd : c * d = 2 := by
    have : b * (c * d) = b * 2 := by rw [← mul_assoc, ← hc, ← hd, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hb this
  rcases (Nat.dvd_prime Nat.prime_two).mp ⟨d, hcd.symm⟩ with rfl | rfl
  · obtain rfl : m = b := by omega
    obtain rfl : a = 1 := by
      have := Nat.dvd_gcd dvd_rfl ham
      rw [hab] at this
      exact Nat.dvd_one.mp this
    rcases hr with rfl | ⟨rfl, -⟩
    · exact absurd ⟨rfl, by ring⟩ h1
    · exact ⟨rfl, one_mul _, Or.inl rfl⟩
  · have ha2 : a ∣ 2 := hab.dvd_of_dvd_mul_left (hc ▸ ham)
    rcases (Nat.dvd_prime Nat.prime_two).mp ha2 with rfl | rfl
    · rcases hr with rfl | ⟨rfl, -⟩
      · exact ⟨rfl, by omega, Or.inr (by omega)⟩
      · have := Nat.le_of_dvd (by omega) hmr
        omega
    · rcases hr with rfl | ⟨rfl, ho⟩
      · exact absurd ⟨rfl, by omega, by omega⟩ h3
      · exact absurd ho (by simp [Nat.odd_mul])

end Lattice

/-- `ω^i` and `ω^j k` commute exactly if `m ∣ i`. -/
theorem commute_ωD_kD_iff (hm : 0 < m) (i j : ℤ) :
    ωD m ^ i * (ωD m ^ j * kD) = ωD m ^ j * kD * ωD m ^ i ↔ (m : ℤ) ∣ i := by
  rw [mul_assoc (ωD m ^ j), kD_mul_ωD_zpow hm, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add,
    mul_left_inj, ωD_zpow_eq_iff hm, show i + j - (j + -i) = 2 * i by ring]
  exact mul_dvd_mul_iff_left two_ne_zero

section Structure

variable (h : DicCanon m a b r) (hA : ∀ p ∈ dicPairs m a b r, p.swap ∈ dicPairs m a b r)
include h

/-- The diagonal matrices of `G_m(a, b, r)` with entries in `C_{2m}` form an abelian normal
subgroup. -/
theorem isAbelianNormal_diagIn_dicPairs :
    (diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))).IsAbelianNormal := by
  have hm : 0 < m := by have := h.1; omega
  refine isAbelianNormal_diagIn (QGroup.comm_cyclicQ _) fun g hg i c hc => ?_
  refine conj_mem_cyclicQ_of_mem_dicyclicQ hm ?_ hc
  have key : ∀ p ∈ dicPairs m a b r, p.1 ∈ dicyclicQ m := fun p hp => by
    obtain ⟨i, j, rfl | rfl⟩ := dicPairs_cases h hp
    · exact zpow_mem (ωD_mem hm) _
    · exact mul_kD_mem (zpow_mem (ωD_mem_cyclicQ hm) _)
  fin_cases i
  · exact key _ hg
  · exact key _ (hA _ hg)

/-- **`B` is self-centralizing** in `G_m(a, b, r)`. -/
theorem isSelfCentralizing_diagIn_dicPairs :
    (diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))).IsSelfCentralizing := by
  have hm : 0 < m := by have := h.1; omega
  refine ⟨isAbelianNormal_diagIn_dicPairs h hA, fun x hx => ?_⟩
  have hC : ∀ i : ℤ, ωD m ^ i ∈ cyclicQ (2 * m) := fun i => zpow_mem (ωD_mem_cyclicQ hm) _
  have hcomm : ∀ i j : ℤ, (ωD m ^ i, ωD m ^ j) ∈ dicPairs m a b r → ∀ l,
      (![ωD m ^ i, ωD m ^ j] : Fin 2 → ℍˣ) l * x.1.entry l =
        x.1.entry l * (![ωD m ^ i, ωD m ^ j] : Fin 2 → ℍˣ) (x.1.perm l) := fun i j hij =>
    commute_diag_iff.mp ((hx ⟨_, diag_mem_ofPairs (hA := hA) hij⟩ ⟨rfl, fun l => by
      fin_cases l <;> simp [hC]⟩).map (Subgroup.subtype _))
  have hna := not_dvd_a h
  have hα := hcomm _ _ (alpha_mem h) 0
  have hβ := hcomm _ _ (beta_mem h) 0
  have hρ := hcomm _ _ (rho_mem (m := m) (a := a) (b := b) (r := r)) 0
  obtain ⟨i, j, hp⟩ := dicPairs_cases h x.2
  obtain ⟨hm2, ha, hle, ham, hbm, hab, hr, h1, h2, h3⟩ := h
  rcases fin_two_cases x.1.perm with ⟨hσ, h0, -⟩ | ⟨-, h0, -⟩
  · rcases hp with hp | hp
    · refine ⟨hσ, fun l => ?_⟩
      fin_cases l
      · have e : x.1.entry 0 = ωD m ^ i := congrArg Prod.fst hp
        change x.1.entry 0 ∈ _
        exact e ▸ hC i
      · have e : x.1.entry 1 = ωD m ^ j := congrArg Prod.snd hp
        change x.1.entry 1 ∈ _
        exact e ▸ hC j
    · exfalso
      have hx0 : x.1.entry 0 = ωD m ^ i * kD := congrArg Prod.fst hp
      rw [h0, hx0] at hα
      simp only [Matrix.cons_val_zero] at hα
      rw [commute_ωD_kD_iff hm] at hα
      exact hna (by exact_mod_cast hα)
  · exfalso
    rcases hp with hp | hp
    · have hx0 : x.1.entry 0 = ωD m ^ i := congrArg Prod.fst hp
      rw [h0, hx0] at hα
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hα
      rw [← zpow_add, ← zpow_add, ωD_zpow_eq_iff hm] at hα
      have : (2 * m : ℤ) ∣ 2 * a := by convert hα using 1; ring
      exact hna (by exact_mod_cast (mul_dvd_mul_iff_left two_ne_zero).mp this)
    · have hx0 : x.1.entry 0 = ωD m ^ i * kD := congrArg Prod.fst hp
      rw [h0, hx0] at hβ hρ
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hβ hρ
      rw [commute_ωD_kD_iff hm] at hβ
      have hbm' : b = m := Nat.dvd_antisymm hbm (by exact_mod_cast hβ)
      rw [mul_assoc, kD_mul_ωD_zpow hm, neg_zero, zpow_zero, one_mul] at hρ
      have hρ' : ωD m ^ (r : ℤ) = 1 := by
        exact mul_eq_right.mp hρ
      rw [ωD_zpow_eq_one_iff hm] at hρ'
      have hr2 : 2 * m ∣ r := by exact_mod_cast hρ'
      exact h1 ⟨hbm', Nat.dvd_antisymm (DicCanon.dvd_two_mul
        ⟨hm2, ha, hle, ham, hbm, hab, hr, h1, h2, h3⟩) hr2⟩

/-- **Abelian normal subgroups of `G_m(a, b, r)`.** Apart from the parameters `(m, 1, m, m)` with
odd `m` and `(2b, 1, b, 2b)`, the subgroup `B` is the largest abelian normal subgroup. -/
theorem isLargestAbelianNormal_diagIn_dicPairs (hab1 : ¬ (a = 1 ∧ b = 1))
    (hE : ¬ (a = 1 ∧ r = m ∧ (b = m ∨ m = 2 * b))) :
    (diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))).IsLargestAbelianNormal := by
  have hm : 0 < m := by have := h.1; omega
  refine ⟨isAbelianNormal_diagIn_dicPairs h hA, fun N hN x hx => ?_⟩
  have hC : ∀ i : ℤ, ωD m ^ i ∈ cyclicQ (2 * m) := fun i => zpow_mem (ωD_mem_cyclicQ hm) _
  have hna := not_dvd_two_mul_a h hab1
  -- Conjugation by the entries of `x`.
  have hc1 : ∀ i s : ℤ, ωD m ^ i * ωD m ^ s * (ωD m ^ i)⁻¹ = ωD m ^ s := fun i s => by
    rw [← zpow_add, ← zpow_neg, ← zpow_add]; congr 1; ring
  have hc2 : ∀ i s : ℤ, ωD m ^ i * kD * ωD m ^ s * (ωD m ^ i * kD)⁻¹ = ωD m ^ (-s) :=
    fun i s => by
      rw [mul_assoc (ωD m ^ i), kD_mul_ωD_zpow hm, ← mul_assoc, ← zpow_add,
        mul_inv_eq_iff_eq_mul, ← mul_assoc, ← zpow_add, add_comm]
  obtain ⟨i, j, hp⟩ := dicPairs_cases h x.2
  rcases fin_two_cases x.1.perm with ⟨hσ, h0, h1⟩ | ⟨-, h0, h1⟩
  · rcases hp with hp | hp
    · refine ⟨hσ, fun l => ?_⟩
      fin_cases l
      · have e : x.1.entry 0 = ωD m ^ i := congrArg Prod.fst hp
        change x.1.entry 0 ∈ _
        exact e ▸ hC i
      · have e : x.1.entry 1 = ωD m ^ j := congrArg Prod.snd hp
        change x.1.entry 1 ∈ _
        exact e ▸ hC j
    · exfalso
      have hx0 : x.1.entry 0 = ωD m ^ i * kD := congrArg Prod.fst hp
      have hα := relation_of_isAbelianNormal hN hx (diag_mem_ofPairs (hA := hA) (alpha_mem h)) 0
      simp only [h0, hx0, Matrix.cons_val_zero, hc2] at hα
      rw [← zpow_neg, ← zpow_add, commute_ωD_kD_iff hm] at hα
      apply hna
      have : (m : ℤ) ∣ 2 * a := by convert dvd_neg.mpr hα using 1; ring
      exact_mod_cast this
  · exfalso
    rcases hp with hp | hp
    · have hx0 : x.1.entry 0 = ωD m ^ i := congrArg Prod.fst hp
      have hx1 : x.1.entry 1 = ωD m ^ j := congrArg Prod.snd hp
      have hα := relation_of_isAbelianNormal hN hx (diag_mem_ofPairs (hA := hA) (alpha_mem h)) 0
      simp only [h0, h1, hx0, hx1, Matrix.cons_val_zero, Matrix.cons_val_one, hc1] at hα
      rw [← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add,
        ωD_zpow_eq_iff hm] at hα
      apply hna
      have : (2 * m : ℤ) ∣ 2 * (2 * a) := by convert dvd_neg.mpr hα using 1; ring
      exact_mod_cast (mul_dvd_mul_iff_left two_ne_zero).mp this
    · have hx0 : x.1.entry 0 = ωD m ^ i * kD := congrArg Prod.fst hp
      have hx1 : x.1.entry 1 = ωD m ^ j * kD := congrArg Prod.snd hp
      have hβ := relation_of_isAbelianNormal hN hx (diag_mem_ofPairs (hA := hA) (beta_mem h)) 0
      have hρ := relation_of_isAbelianNormal hN hx (diag_mem_ofPairs (hA := hA)
        (rho_mem (m := m) (a := a) (b := b) (r := r))) 0
      simp only [h0, h1, hx0, hx1, Matrix.cons_val_zero, Matrix.cons_val_one, hc2] at hβ hρ
      rw [← zpow_neg, ← zpow_add, commute_ωD_kD_iff hm] at hβ
      rw [← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add,
        show -(r : ℤ) + -0 = -0 + -r by ring, commute_ωD_kD_iff hm] at hρ
      refine hE (eq_of_dvd_two_mul_b h ?_ ?_)
      · have : (m : ℤ) ∣ 2 * b := by convert dvd_neg.mpr hβ using 1; ring
        exact_mod_cast this
      · have : (m : ℤ) ∣ r := by convert dvd_neg.mpr hρ using 1; ring
        exact_mod_cast this

/-- A diagonal element of `G_m(a, b, r)` outside `B` has its entries in `C_{2m} k`. -/
theorem exists_eq_of_notMem_diagIn {x : ofPairs (dicPairs m a b r) hA}
    (hx : x ∉ diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))) (hp : x.1.perm = 1) :
    ∃ i j : ℤ, x.1.entry 0 = ωD m ^ i * kD ∧ x.1.entry 1 = ωD m ^ j * kD := by
  have hm : 0 < m := by have := h.1; omega
  obtain ⟨i, j, hp' | hp'⟩ := dicPairs_cases h x.2
  · refine absurd ⟨hp, fun l => ?_⟩ hx
    have hC : ∀ i : ℤ, ωD m ^ i ∈ cyclicQ (2 * m) := fun i => zpow_mem (ωD_mem_cyclicQ hm) _
    have e0 : x.1.entry 0 = ωD m ^ i := congrArg Prod.fst hp'
    have e1 : x.1.entry 1 = ωD m ^ j := congrArg Prod.snd hp'
    fin_cases l
    · change x.1.entry 0 ∈ _; exact e0 ▸ hC i
    · change x.1.entry 1 ∈ _; exact e1 ▸ hC j
  · exact ⟨i, j, congrArg Prod.fst hp', congrArg Prod.snd hp'⟩

/-- The index of `B` in `G_m(a, b, r)` is four. -/
theorem index_diagIn_dicPairs :
    (diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))).index = 4 := by
  have hm : 0 < m := by have := h.1; omega
  have hC : ∀ i : ℤ, ωD m ^ i ∈ cyclicQ (2 * m) := fun i => zpow_mem (ωD_mem_cyclicQ hm) _
  have hkC : ∀ i : ℤ, ωD m ^ i * kD ∉ cyclicQ (2 * m) := fun i hi =>
    mul_kD_not_mem (n' := 2 * m) (by omega : 0 < 2 * m) (hC i) hi
  set G := ofPairs (dicPairs m a b r) hA with hG
  set φ : G →* Equiv.Perm (Fin 2) := permHom.comp G.subtype
  have hle : diagIn G (cyclicQ (2 * m)) ≤ φ.ker := fun x hx => hx.1
  have h2 : φ.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr, Subgroup.card_top, Nat.card_perm]
    · simp
    · exact fun σ => ⟨⟨permMat σ, one_mem (dicPairs m a b r)⟩, rfl⟩
  have h3 : (diagIn G (cyclicQ (2 * m))).relIndex φ.ker = 2 := by
    rw [Subgroup.relIndex_eq_two_iff]
    refine ⟨⟨diag ![kD, kD⁻¹], diag_mem_ofPairs dicGens_mem₂⟩, rfl, fun x hx => ?_⟩
    have hx1 : x.1.perm = 1 := hx
    by_cases hxB : x ∈ diagIn G (cyclicQ (2 * m))
    · refine Or.inr ⟨hxB, fun hc => ?_⟩
      have h4 := (Subgroup.mul_mem_cancel_left _ hxB).mp hc
      exact kD_not_mem _ (h4.2 0)
    · refine Or.inl ⟨⟨by simp [hx1], fun l => ?_⟩, hxB⟩
      obtain ⟨i, j, e0, e1⟩ := exists_eq_of_notMem_diagIn h hA hxB hx1
      have hkinv : (kD : ℍˣ)⁻¹ = ωD m ^ (m : ℤ) * kD := by
        have := inv_ωD_zpow_mul_kD (m := m) hm 0
        simpa using this
      have hk0 : (kD : ℍˣ) = ωD m ^ (0 : ℤ) * kD := by simp
      fin_cases l
      · change kD * x.1.entry 0 ∈ _
        rw [e0, hk0, ← mul_assoc, ← hk0, mul_assoc, ← mul_assoc]
        have := ωD_zpow_mul_kD_mul hm 0 i
        rw [← hk0] at this
        rw [mul_assoc, this]; exact hC _
      · change kD⁻¹ * x.1.entry 1 ∈ _
        rw [e1, hkinv, ωD_zpow_mul_kD_mul hm]; exact hC _
  rw [← Subgroup.relIndex_mul_index hle, h2, h3]

/-- An element of `B` commuting with an element outside `B` has order dividing `2m/a` or
`2m/b`. -/
theorem pow_eq_one_of_commute {x g : ofPairs (dicPairs m a b r) hA}
    (hx : x ∈ diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m)))
    (hg : g ∉ diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))) (hxg : Commute g x) :
    x ^ (2 * m / a) = 1 ∨ x ^ (2 * m / b) = 1 := by
  have hm : 0 < m := by have := h.1; omega
  have ha : 0 < a := h.2.1
  have ham : a ∣ m := h.2.2.2.1
  have hbm : b ∣ m := h.2.2.2.2.1
  have hab := h.2.2.2.2.2.1
  have hr := h.2.2.2.2.2.2.1
  -- the entries of `x`
  obtain ⟨i, j, hij⟩ : ∃ i j : ℤ, x.1.entry 0 = ωD m ^ i ∧ x.1.entry 1 = ωD m ^ j := by
    obtain ⟨i, hi⟩ := exists_pow_of_mem_cyclicQ hm (hx.2 0)
    obtain ⟨j, hj⟩ := exists_pow_of_mem_cyclicQ hm (hx.2 1)
    exact ⟨i, j, by simpa using hi, by simpa using hj⟩
  have hmem : (ωD m ^ i, ωD m ^ j) ∈ dicPairs m a b r := by
    have := x.2; rw [mem_ofPairs, hij.1, hij.2] at this; exact this
  have hpow : ∀ c : ℕ, 0 < c → c ∣ m → (c : ℤ) ∣ i → (c : ℤ) ∣ j → x ^ (2 * m / c) = 1 := by
    intro c hc hcm hci hcj
    obtain ⟨e1, e2'⟩ := pow_of_perm_eq_one hx.1 (2 * m / c)
    have e2 := e2' 0
    have e3 := e2' 1
    rw [hij.1] at e2
    rw [hij.2] at e3
    rw [Nat.mul_div_assoc _ hcm] at e1 e2 e3 ⊢
    rw [ωD_zpow_pow_eq_one hm hc hcm hci] at e2
    rw [ωD_zpow_pow_eq_one hm hc hcm hcj] at e3
    refine Subtype.ext (ext' e1 fun l => ?_)
    fin_cases l
    · exact e2
    · exact e3
  have hc := (commute_iff.mp (hxg.map (Subgroup.subtype _))).2 0
  simp only [Subgroup.coe_subtype, hx.1, Equiv.Perm.one_apply] at hc
  rcases fin_two_cases g.1.perm with ⟨hσ, h0, -⟩ | ⟨-, h0, -⟩
  · obtain ⟨s, t, hs, ht⟩ := exists_eq_of_notMem_diagIn h hA hg hσ
    have hc' := (commute_iff.mp (hxg.map (Subgroup.subtype _))).2 1
    simp only [Subgroup.coe_subtype, hx.1, hσ, Equiv.Perm.one_apply, hij.2, ht] at hc'
    rw [h0, hij.1, hs, commute_ωD_kD_iff hm] at hc
    rw [commute_ωD_kD_iff hm] at hc'
    have hai : (a : ℤ) ∣ m := by exact_mod_cast ham
    exact Or.inl (hpow a ha ham (hai.trans hc) (hai.trans hc'))
  · obtain ⟨s, t, hp | hp⟩ := dicPairs_cases h g.2
    · have hg0 : g.1.entry 0 = ωD m ^ s := congrArg Prod.fst hp
      rw [h0, hij.1, hij.2, hg0, ← zpow_add, ← zpow_add, add_comm s j, zpow_add, zpow_add,
        mul_left_inj] at hc
      rw [← hc] at hmem
      have hbi := (beta_dicPairs hm hbm hab hr i).mp hmem
      right
      have hb : 0 < b := by have := h.2.2.1; omega
      refine hpow b hb hbm hbi ?_
      rw [ωD_zpow_eq_iff hm] at hc
      have h2 : (b : ℤ) ∣ 2 * m := by exact_mod_cast hbm.mul_left 2
      have := dvd_sub hbi (h2.trans hc)
      simpa using this
    · have hg0 : g.1.entry 0 = ωD m ^ s * kD := congrArg Prod.fst hp
      rw [h0, hij.1, hij.2, hg0, mul_assoc, kD_mul_ωD_zpow hm, ← mul_assoc, ← mul_assoc,
        mul_left_inj, ← zpow_add, ← zpow_add, add_comm s, zpow_add, zpow_add, mul_left_inj] at hc
      have hc2 : ωD m ^ j = ωD m ^ (-i) := by rw [zpow_neg, hc, ← zpow_neg, neg_neg]
      rw [hc2] at hmem
      have hai := (alpha_dicPairs hm ham hbm hab hr i).mp hmem
      left
      refine hpow a ha ham hai ?_
      rw [ωD_zpow_eq_iff hm] at hc2
      have h2 : (a : ℤ) ∣ 2 * m := by exact_mod_cast ham.mul_left 2
      have := dvd_sub (h2.trans hc2) hai
      simpa using this

/-- There is an element of `B` of order `2m/a` commuting with an element outside `B`. -/
theorem exists_commute_orderOf :
    ∃ x ∈ diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m)),
      ∃ g ∉ diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m)), Commute g x ∧
        ∀ k : ℕ, x ^ k = 1 → 2 * m / a ∣ k := by
  have hm : 0 < m := by have := h.1; omega
  have ha : 0 < a := h.2.1
  have hC : ∀ i : ℤ, ωD m ^ i ∈ cyclicQ (2 * m) := fun i => zpow_mem (ωD_mem_cyclicQ hm) _
  let x : ofPairs (dicPairs m a b r) hA := ⟨_, diag_mem_ofPairs (alpha_mem h)⟩
  let g : ofPairs (dicPairs m a b r) hA := ⟨⟨Equiv.swap 0 1, ![kD, kD⁻¹]⟩, dicGens_mem₂⟩
  refine ⟨x, ⟨rfl, fun l => by fin_cases l <;> simp [x, hC, -zpow_natCast, -zpow_neg]⟩, g,
    fun hg => absurd hg.1 (by simp [g]), ?_, fun k hk => ?_⟩
  · refine Subtype.ext (commute_diag_iff.mpr fun l => ?_)
    have h1 := kD_mul_ωD_zpow hm (a : ℤ)
    have h2 := kD_mul_ωD_zpow hm (-(a : ℤ))
    rw [neg_neg] at h2
    fin_cases l
    · simpa [g, -zpow_natCast, -zpow_neg] using h2.symm
    · simp [g, -zpow_natCast, -zpow_neg]
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h2, mul_assoc, mul_inv_cancel, mul_one]
  · have h1 := (pow_of_perm_eq_one (g := x.1) rfl k).2 0
    rw [← Subgroup.coe_pow, hk] at h1
    simp only [Subgroup.coe_one, one_entry, x, diag_entry, Matrix.cons_val_zero, zpow_natCast,
      ← pow_mul] at h1
    have h2 := (ωD_pow_eq_one_iff hm _).mp h1.symm
    obtain ⟨c, rfl⟩ := h.2.2.2.1
    rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ ha]
    exact Nat.dvd_of_mul_dvd_mul_left ha (by rwa [Nat.mul_left_comm] at h2)

end Structure

end MonomialMatrix
