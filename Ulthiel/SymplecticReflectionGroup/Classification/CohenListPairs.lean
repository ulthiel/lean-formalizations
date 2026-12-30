/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionList

/-!
# The groups `G_n(K, H)` in rank one and two

For `n = 1` the monomial group `G_1(K, K)` is the rank-one group `Q(K)`, and for `n = 2` the
monomial group `G_2(K, H)` is the group `G(A)` of the pairs `(x, y) ∈ K × K` with `x y ∈ H`.
Waldron's groups `G_m(1, 1, r)` [Wal25, Theorems 5.1, 5.2] are the groups `G_2(D_m, C_{2m/r})`.

The case `n = 2` is the remark in [Coh80, Notation 2.8] that `G_2(K, H)` is one of the groups
`G(K, H, α)`. These identifications place the groups of rank one and two in the list
(`CohenList`). The arguments are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
-/

@[expose] public section

open Module Quaternion

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem abelImage_self (K : Subgroup ℍˣ) : abelImage K K = ⊤ := by
  rw [abelImage, Subgroup.subgroupOf_self, Subgroup.map_top, MonoidHom.range_eq_top]
  exact QuotientGroup.mk_surjective

/-- **`G_1(K, K) = Q(K)`.** -/
theorem monomialGroup_fin_one (e : Fin 1 → V) (K : Subgroup ℍˣ) :
    monomialGroup J e K K = quatGroup J (e 0) K := by
  ext g
  constructor
  · rintro ⟨hgJ, π, d, -, hd⟩
    refine ⟨hgJ, d 0, (d 0).2, ?_⟩
    have := hd 0
    rwa [Subsingleton.elim (π 0) 0] at this
  · rintro ⟨hgJ, q, hq, hgq⟩
    refine ⟨hgJ, 1, fun _ => ⟨q, hq⟩, by rw [abelImage_self]; trivial, fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    simpa using hgq

/-- **`G_2(K, H) = G(A)`** for the pairs `A = {(x, y) ∈ K × K : x y ∈ H}`. -/
theorem pairGroup_khPairs (e₁ e₂ : V) {K H : Subgroup ℍˣ} (hKH : ⁅K, K⁆ ≤ H)
    (hn : ∀ t ∈ K, ∀ h ∈ H, t * h * t⁻¹ ∈ H) (hc : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ H)
    (hB : ∀ p ∈ khPairs K H hn hc, p.swap ∈ khPairs K H hn hc) :
    pairGroup J e₁ e₂ (khPairs K H hn hc) hB = monomialGroup J ![e₁, e₂] K H := by
  have hof : ∀ (x y : K), Group.Abelianization.of x * Group.Abelianization.of y ∈ abelImage K H ↔
      (x : ℍˣ) * y ∈ H := fun x y => by
    rw [← map_mul, of_mem_abelImage_iff hKH]; rfl
  have hswap : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ H → y * x ∈ H := fun x hx y hy h => by
    have := hn y hy _ h
    simpa [mul_assoc] using this
  ext g
  constructor
  · rintro ⟨hgJ, p, ⟨h1, h2, h12⟩, ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩⟩
    · refine ⟨hgJ, 1, ![⟨p.1, h1⟩, ⟨p.2, h2⟩], ?_, fun i => ?_⟩
      · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact (hof _ _).mpr h12
      · fin_cases i
        · simpa using hg1
        · simpa using hg2
    · refine ⟨hgJ, Equiv.swap 0 1, ![⟨p.2, h2⟩, ⟨p.1, h1⟩], ?_, fun i => ?_⟩
      · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact (hof _ _).mpr (hswap _ h1 _ h2 h12)
      · fin_cases i
        · simpa using hg1
        · simpa using hg2
  · rintro ⟨hgJ, π, d, hd, hg⟩
    have hd' := (hof (d 0) (d 1)).mp (by simpa [Fin.prod_univ_two] using hd)
    have h0 := hg 0
    have h1 := hg 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with h | h
    · have hπ1 : π 1 = 1 := by
        have := π.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
        rw [h] at this
        rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h2 | h2
        · exact absurd h2.symm this
        · exact h2
      refine ⟨hgJ, ((d 0 : ℍˣ), (d 1 : ℍˣ)), ⟨(d 0).2, (d 1).2, hd'⟩, Or.inl ⟨?_, ?_⟩⟩
      · rw [h0, h]; rfl
      · rw [h1, hπ1]; rfl
    · have hπ1 : π 1 = 0 := by
        have := π.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
        rw [h] at this
        rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h2 | h2
        · exact h2
        · exact absurd h2.symm this
      refine ⟨hgJ, ((d 1 : ℍˣ), (d 0 : ℍˣ)), ⟨(d 1).2, (d 0).2, hswap _ (d 0).2 _ (d 1).2 hd'⟩,
        Or.inr ⟨?_, ?_⟩⟩
      · rw [h0, h]; rfl
      · rw [h1, hπ1]; rfl

theorem zpowers_ωD_sq {m : ℕ} (hm : 0 < m) : Subgroup.zpowers (ωD m ^ 2) = cyclicQ m := by
  have : NeZero m := ⟨hm.ne'⟩
  have : Finite (cyclicQ m) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ?_) ?_
  · exact ⟨ωc m ^ 2, by rw [← pow_mul, ωc_pow hm], by
      rw [Units.val_pow_eq_pow_val, val_ωD, pow_two, pow_two, coe_mul_coe]⟩
  · rw [card_cyclicQ, card_zpowers_ωD_pow hm two_pos (dvd_mul_right 2 m)]
    omega

theorem zpowers_ωD {m : ℕ} (hm : 0 < m) : Subgroup.zpowers (ωD m ^ 1) = cyclicQ (2 * m) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : Finite (cyclicQ (2 * m)) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ?_) ?_
  · rw [pow_one]; exact ωD_mem_cyclicQ hm
  · rw [card_cyclicQ, card_zpowers_ωD_pow hm one_pos (one_dvd _)]
    omega

theorem pairGroup_mono (e₁ e₂ : V) {A A' : Subgroup (ℍˣ × ℍˣ)} (h : A ≤ A')
    (hA : ∀ p ∈ A, p.swap ∈ A) (hA' : ∀ p ∈ A', p.swap ∈ A') :
    pairGroup J e₁ e₂ A hA ≤ pairGroup J e₁ e₂ A' hA' := by
  rintro g ⟨hgJ, p, hp, hg⟩
  exact ⟨hgJ, p, h hp, hg⟩

/-- **Waldron's groups `G_m(1, 1, r)`, `r = 1, 2`, are the groups `G_2(D_m, ⟨ω^r⟩)`.** -/
theorem pairGroup_dicPairs_one_one [FiniteDimensional ℂ V] {e₁ e₂ : V} (he : J.IsFrame ![e₁, e₂])
    {m r : ℕ} (hm : 0 < m) (hr : r = 1 ∨ r = 2) :
    pairGroup J e₁ e₂ (dicPairs m 1 1 r) (swap_mem_dicPairs m 1 1 r) =
      monomialGroup J ![e₁, e₂] (dicyclicQ m) (Subgroup.zpowers (ωD m ^ r)) := by
  have hrpos : 0 < r := by omega
  have hrm : r ∣ 2 * m := by rcases hr with rfl | rfl <;> simp
  have hHK : Subgroup.zpowers (ωD m ^ r) ≤ dicyclicQ m :=
    Subgroup.zpowers_le.mpr (pow_mem (ωD_mem hm) r)
  have hCm : cyclicQ m ≤ Subgroup.zpowers (ωD m ^ r) := by
    rw [← zpowers_ωD_sq hm]
    rcases hr with rfl | rfl
    · exact Subgroup.zpowers_le.mpr ⟨2, by simp [pow_one]⟩
    · exact le_rfl
  have hKH : ⁅dicyclicQ m, dicyclicQ m⁆ ≤ Subgroup.zpowers (ωD m ^ r) := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [commutatorElement_def]
    exact hCm (commutator_mem_cyclicQ hm hx hy)
  have hn := QPair.normal_of_commutator_le hHK hKH
  have hc : ∀ x ∈ dicyclicQ m, ∀ y ∈ dicyclicQ m,
      x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers (ωD m ^ r) := fun x hx y hy =>
    hKH (by rw [← commutatorElement_def]; exact Subgroup.commutator_mem_commutator hx hy)
  have hB : ∀ p ∈ khPairs _ _ hn hc, p.swap ∈ khPairs _ _ hn hc := fun p ⟨h1, h2, h12⟩ =>
    ⟨h2, h1, by have := hn _ h2 _ h12; simpa [mul_assoc] using this⟩
  have hle : dicPairs m 1 1 r ≤ khPairs _ _ hn hc := by
    rw [dicPairs, Subgroup.closure_le]
    have hω := ωD_mem hm (m := m)
    rintro p (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨pow_mem hω 1, inv_mem (pow_mem hω 1), by simp⟩
    · exact ⟨kD_mem m, inv_mem (kD_mem m), by simp⟩
    · exact ⟨mul_mem (pow_mem hω 1) (kD_mem m), inv_mem (mul_mem (pow_mem hω 1) (kD_mem m)),
        by simp⟩
    · exact ⟨pow_mem hω r, one_mem _, by simp⟩
    · exact ⟨one_mem _, pow_mem hω r, by simp⟩
  have := finite_dicyclicQ hm
  have : Finite (Subgroup.zpowers (ωD m ^ r)) :=
    Finite.of_injective _ (Subgroup.inclusion_injective hHK)
  have hfin : Finite (monomialGroup J ![e₁, e₂] (dicyclicQ m) (Subgroup.zpowers (ωD m ^ r))) :=
    (isSymplecticReflectionGroup_monomialGroup he hHK hKH).1
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [← pairGroup_khPairs e₁ e₂ hKH hn hc hB]
    exact pairGroup_mono e₁ e₂ hle _ _
  · have hr' : r = 2 * (1 * 1) ∨ (r = 1 * 1 ∧ Odd (1 * 1)) := by
      rcases hr with rfl | rfl
      · exact Or.inr ⟨rfl, odd_one⟩
      · exact Or.inl rfl
    rw [card_monomialGroup he hHK hKH, card_dicPairs_group he hm (one_dvd m) (one_dvd m)
      (Nat.coprime_one_left 1) hr', card_zpowers_ωD_pow hm hrpos hrm, card_dicyclicQ hm]
    simp only [Fintype.card_fin, Nat.factorial_two, Nat.add_one_sub_one, pow_one]
    ring_nf
    exact le_rfl

end SymplecticReflectionGroup
