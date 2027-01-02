/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.DicyclicStructure
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.PrimitiveIsomorphism

/-!
# Exponent and order of self-centralizing abelian normal subgroups

The groups `D_m`, `G(m, p, n)`, `G_n(D_m, H)` and `G_m(a, b, r)` have a self-centralizing abelian
normal subgroup `B`, formed by diagonal matrices. This file records the exponent and the order of
`B` for each of them (`HasSCData`), and whether `B` is the largest abelian normal subgroup
(`HasLargestSCData`). If `B` is the largest one in one of two isomorphic groups, then these numbers
agree (`HasSCData.eq_of_mulEquiv`).
-/

@[expose] public section

open scoped Quaternion

/-- `e` is the exponent of the subgroup `B` if `xᵏ = 1` for all `x ∈ B` exactly for `e ∣ k`. -/
theorem Subgroup.exponent_eq_of_forall {Γ : Type*} [Group Γ] {B : Subgroup Γ} {e : ℕ}
    (h : ∀ k : ℕ, (∀ x ∈ B, x ^ k = 1) ↔ e ∣ k) : Monoid.exponent B = e := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
      Subtype.ext ((h e).mpr dvd_rfl x.1 x.2)
  · exact (h _).mp fun x hx => congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨x, hx⟩ : B))

/-- `Γ` has a self-centralizing abelian normal subgroup of exponent `e` and order `c`. -/
def HasSCData (Γ : Type*) [Group Γ] (e c : ℕ) : Prop :=
  ∃ B : Subgroup Γ, B.IsSelfCentralizing ∧ Monoid.exponent B = e ∧ Nat.card B = c

/-- `Γ` has a self-centralizing abelian normal subgroup of exponent `e` and order `c` which
contains every abelian normal subgroup. -/
def HasLargestSCData (Γ : Type*) [Group Γ] (e c : ℕ) : Prop :=
  ∃ B : Subgroup Γ, B.IsSelfCentralizing ∧ B.IsLargestAbelianNormal ∧
    Monoid.exponent B = e ∧ Nat.card B = c

section Abstract

variable {Γ Δ : Type*} [Group Γ] [Group Δ] {e c e' c' : ℕ}

/-- If the largest abelian normal subgroup has the given data, so does a self-centralizing one. -/
theorem HasLargestSCData.hasSCData (h : HasLargestSCData Γ e c) : HasSCData Γ e c := by
  obtain ⟨B, h1, -, h2, h3⟩ := h
  exact ⟨B, h1, h2, h3⟩

/-- **Comparison.** If `B` is the largest abelian normal subgroup in one of two isomorphic groups,
the exponents and the orders of the two subgroups agree. -/
theorem HasSCData.eq_of_mulEquiv (h : HasSCData Γ e c) (h' : HasLargestSCData Δ e' c')
    (φ : Γ ≃* Δ) : e = e' ∧ c = c' := by
  obtain ⟨B, hB, rfl, rfl⟩ := h
  obtain ⟨B', -, hB', rfl, rfl⟩ := h'
  let ψ : B ≃* B' := (φ.subgroupMap B).trans (MulEquiv.subgroupCongr (hB.map_eq hB' φ))
  exact ⟨Monoid.exponent_eq_of_mulEquiv ψ, Nat.card_congr ψ.toEquiv⟩

/-- The data are invariant under isomorphisms. -/
theorem HasSCData.of_mulEquiv (h : HasSCData Γ e c) (φ : Γ ≃* Δ) : HasSCData Δ e c := by
  obtain ⟨B, hB, rfl, rfl⟩ := h
  exact ⟨_, hB.map_mulEquiv φ, (Monoid.exponent_eq_of_mulEquiv (φ.subgroupMap B)).symm,
    (Nat.card_congr (φ.subgroupMap B).toEquiv).symm⟩

/-- The data of the largest abelian normal subgroup are invariant under isomorphisms. -/
theorem HasLargestSCData.of_mulEquiv (h : HasLargestSCData Γ e c) (φ : Γ ≃* Δ) :
    HasLargestSCData Δ e c := by
  obtain ⟨B, hB, hB', rfl, rfl⟩ := h
  exact ⟨_, hB.map_mulEquiv φ, hB'.map_mulEquiv φ,
    (Monoid.exponent_eq_of_mulEquiv (φ.subgroupMap B)).symm,
    (Nat.card_congr (φ.subgroupMap B).toEquiv).symm⟩

end Abstract

namespace SymplecticReflectionGroup

open MonomialMatrix

/-! ### The groups `G_n(D_m, H)` -/

section Dihedral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {H : Subgroup ℍˣ}

/-- The diagonal matrices of `G_n(D_m, H)` with entries in `C_{2m}` form a group of exponent `2m`.
-/
theorem exponent_diagIn_cyclicQ [Nonempty ι] (hm : 0 < m) (hHK : H ≤ dicyclicQ m)
    (hn : Nontrivial ι ∨ H = dicyclicQ m) :
    Monoid.exponent (diagIn (ofPair (ι := ι) (dicyclicQ m) H) (cyclicQ (2 * m))) = 2 * m := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine Subgroup.exponent_eq_of_forall ?_
  intro k
  constructor
  · intro h
    obtain ⟨t, hti, htz, ht⟩ := MonomialMatrix.exists_diag_mem hHK hn (ωD_mem hm) i
    have h1 := h ⟨_, ht⟩ ⟨rfl, fun j => Subgroup.zpowers_le.mpr (ωD_mem_cyclicQ hm) (htz j)⟩
    have h2 := (pow_of_perm_eq_one (g := diag t) rfl k).2 i
    rw [diag_entry, hti] at h2
    have h3 : (diag t) ^ k = 1 := congrArg Subtype.val h1
    rw [h3] at h2
    exact (ωD_pow_eq_one_iff hm k).mp h2.symm
  · rintro ⟨c, rfl⟩ x hx
    obtain ⟨h1, h2⟩ := pow_of_perm_eq_one hx.1 (2 * m * c)
    refine Subtype.ext (ext' h1 fun j => ?_)
    obtain ⟨l, hl⟩ := exists_pow_of_mem_cyclicQ hm (hx.2 j)
    change (x.1 ^ (2 * m * c)).entry j = 1
    rw [h2, hl, ← pow_mul, ωD_pow_eq_one_iff hm]
    exact ⟨l * c, by ring⟩

/-- The data of `G_n(D_m, H)`: exponent `2m` and order `(2m)ⁿ / [C_{2m} : C_{2m} ∩ H]`. -/
theorem hasSCData_ofPair [Nonempty ι] (hm : 2 ≤ m) (hHK : H ≤ dicyclicQ m)
    (hKH : ⁅dicyclicQ m, dicyclicQ m⁆ ≤ H) (hn : Nontrivial ι ∨ H = dicyclicQ m) :
    ∃ c, HasSCData (ofPair (ι := ι) (dicyclicQ m) H) (2 * m) c ∧
      (3 ≤ m → HasLargestSCData (ofPair (ι := ι) (dicyclicQ m) H) (2 * m) c) ∧
      c * H.relIndex (cyclicQ (2 * m)) = (2 * m) ^ Fintype.card ι := by
  have hm0 : 0 < m := by omega
  have := finite_dicyclicQ hm0
  have : NeZero (2 * m) := ⟨by omega⟩
  have h1 := isSelfCentralizing_diagIn_cyclicQ (ι := ι) hHK hKH hn hm
  have h2 := exponent_diagIn_cyclicQ (ι := ι) hm0 hHK hn
  refine ⟨_, ⟨_, h1, h2, rfl⟩, fun h3 =>
    ⟨_, h1, isLargestAbelianNormal_diagIn_cyclicQ hHK hKH hn h3, h2, rfl⟩, ?_⟩
  rw [card_diagIn hKH (cyclicQ_le_dicyclicQ m) (QGroup.comm_cyclicQ _), card_cyclicQ]

end Dihedral

/-! ### The groups `G_m(a, b, r)` -/

section Dicyclic

variable {m a b r : ℕ} (h : DicCanon m a b r)
  (hA : ∀ p ∈ dicPairs m a b r, p.swap ∈ dicPairs m a b r)
include h

/-- The diagonal matrices of `G_m(a, b, r)` with entries in `C_{2m}` form a group of exponent `2m`.
-/
theorem exponent_diagIn_dicPairs :
    Monoid.exponent (diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))) = 2 * m := by
  refine Subgroup.exponent_eq_of_forall ?_
  have hm : 0 < m := by have := h.1; omega
  have hC : ∀ i : ℤ, ωD m ^ i ∈ cyclicQ (2 * m) := fun i => zpow_mem (ωD_mem_cyclicQ hm) _
  intro k
  constructor
  · intro h0
    have key : ∀ (c : ℕ) (j : ℤ), (ωD m ^ (c : ℤ), ωD m ^ j) ∈ dicPairs m a b r →
        2 * m ∣ c * k := by
      intro c j hc
      have h1 := h0 ⟨_, diag_mem_ofPairs hc⟩ ⟨rfl, fun l => by
        fin_cases l
        · exact hC _
        · exact hC _⟩
      have h2 := (pow_of_perm_eq_one (g := diag ![ωD m ^ (c : ℤ), ωD m ^ j]) rfl k).2 0
      have h3 : (diag ![ωD m ^ (c : ℤ), ωD m ^ j]) ^ k = 1 := congrArg Subtype.val h1
      rw [h3] at h2
      simp only [one_entry, diag_entry, Matrix.cons_val_zero, zpow_natCast, ← pow_mul] at h2
      exact (ωD_pow_eq_one_iff hm _).mp h2.symm
    have h1 := Nat.dvd_gcd (key a _ (alpha_mem h)) (key b _ (beta_mem h))
    rwa [Nat.gcd_mul_right, h.2.2.2.2.2.1, one_mul] at h1
  · rintro ⟨c, rfl⟩ x hx
    obtain ⟨h1, h2⟩ := pow_of_perm_eq_one hx.1 (2 * m * c)
    refine Subtype.ext (ext' h1 fun j => ?_)
    obtain ⟨l, hl⟩ := exists_pow_of_mem_cyclicQ hm (hx.2 j)
    change (x.1 ^ (2 * m * c)).entry j = 1
    rw [h2, hl, ← pow_mul, ωD_pow_eq_one_iff hm]
    exact ⟨l * c, by ring⟩

/-- The data of `G_m(a, b, r)`: exponent `2m` and index four. -/
theorem hasSCData_ofPairs :
    ∃ c, HasSCData (ofPairs (dicPairs m a b r) hA) (2 * m) c ∧
      (¬ (a = 1 ∧ b = 1) → ¬ (a = 1 ∧ r = m ∧ (b = m ∨ m = 2 * b)) →
        HasLargestSCData (ofPairs (dicPairs m a b r) hA) (2 * m) c) ∧
      Nat.card (ofPairs (dicPairs m a b r) hA) = 4 * c := by
  have h1 := isSelfCentralizing_diagIn_dicPairs h hA
  have h2 := exponent_diagIn_dicPairs h hA
  refine ⟨_, ⟨_, h1, h2, rfl⟩, fun h3 h4 =>
    ⟨_, h1, isLargestAbelianNormal_diagIn_dicPairs h hA h3 h4, h2, rfl⟩, ?_⟩
  rw [← Subgroup.card_mul_index (diagIn (ofPairs (dicPairs m a b r) hA) (cyclicQ (2 * m))),
    index_diagIn_dicPairs h hA, mul_comm]

end Dicyclic

/-! ### The groups `G(m, p, n)` -/

section Monomial

open ComplexReflectionGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] {m p : ℕ}

/-- The data of `G(m, p, n)`: exponent `m` and order `mⁿ / p`. -/
theorem hasSCData_monomialGroup (b : OrthonormalBasis ι ℂ W) (hm : 2 ≤ m) (hpm : p ∣ m)
    (hn : 2 ≤ Fintype.card ι) (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2))
    (h442 : ¬ (Fintype.card ι = 2 ∧ m = 4 ∧ p = 4)) :
    ∃ c, HasSCData (ComplexReflectionGroup.monomialGroup b m p) m c ∧
      (¬ IsExceptionalMonomial m p (Fintype.card ι) →
        HasLargestSCData (ComplexReflectionGroup.monomialGroup b m p) m c) ∧
      c * p = m ^ Fintype.card ι ∧
      Nat.card (ComplexReflectionGroup.monomialGroup b m p) = (Fintype.card ι).factorial * c := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hn
  have h1 : (diagonalPart b m p).IsSelfCentralizing :=
    ⟨isAbelianNormal_diagonalPart b, fun x hx => mem_diagonalPart_of_commute b hm hpm h222 hx⟩
  have h2 := exponent_diagonalPart b (m := m) (p := p) (by omega) hij
  have h3 := card_diagonalPart b (m := m) (p := p) (by omega) hpm
  refine ⟨_, ⟨_, h1, h2, h3⟩, fun hE => ⟨_, h1, ⟨h1.1, fun N hN =>
    le_diagonalPart_of_isAbelianNormal b hm hpm hn h222 h442 hE hN⟩, h2, h3⟩, ?_,
    ComplexReflectionGroup.card_monomialGroup b (by omega) hpm⟩
  exact Nat.div_mul_cancel (hpm.trans (dvd_pow_self m (by omega)))

end Monomial

end SymplecticReflectionGroup
