/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.CohenEStructure

/-!
# Isomorphisms of Cohen's groups `E(H)`

Isomorphic groups `E(H)` have the same parameters
(`SymplecticReflectionGroup.IsCohenEOf.params_eq_of_mulEquiv`). They are not isomorphic to the
groups `G_n(K, H')` with a binary polyhedral group `K`
(`SymplecticReflectionGroup.IsCohenEOf.not_mulEquiv_polyhedral`), nor to the six sporadic groups of
rank two (`SymplecticReflectionGroup.IsCohenEOf.not_mulEquiv_sporadicPairs`), because `E(H)` has
non-central abelian normal subgroups, but none of them has exponent two.

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open scoped Quaternion

namespace SymplecticReflectionGroup

open MonomialMatrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {t n : ℕ} {tw : Bool}

/-- **Isomorphic groups `E(H)`, `E(H')` have the same parameters.** -/
theorem IsCohenEOf.params_eq_of_mulEquiv (hG : IsCohenEOf J G t n tw)
    {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
    {J' : QuaternionicStructure V'} {G' : Subgroup (V' ≃ₗᵢ[ℂ] V')} {t' n' : ℕ} {tw' : Bool}
    (hG' : IsCohenEOf J' G' t' n' tw') (φ : G ≃* G') : t = t' ∧ n = n' ∧ tw = tw' := by
  obtain ⟨hpar, hpar'⟩ : IsCohenParam t n tw ∧ IsCohenParam t' n' tw' := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ := hG
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h', -⟩ := hG'
    exact ⟨h, h'⟩
  obtain ⟨Z, hZ, ⟨eZ⟩, -, -, -, hc, hsq⟩ := hG.exists_isLargestAbelianNormal
  obtain ⟨Z', hZ', ⟨eZ'⟩, -, -, -, hc', hsq'⟩ := hG'.exists_isLargestAbelianNormal
  have hmap := hZ.map_eq hZ' φ
  have hn := hpar.1
  have hn' := hpar'.1
  have : NeZero (2 * n) := ⟨by omega⟩
  have : NeZero (2 * n') := ⟨by omega⟩
  have h1 := Subgroup.card_eq_of_map_eq φ hmap
  rw [Nat.card_congr eZ.toEquiv, Nat.card_congr eZ'.toEquiv, Complex.card_rootsOfUnity,
    Complex.card_rootsOfUnity] at h1
  obtain rfl : n = n' := by omega
  have h2 := Nat.card_congr φ.toEquiv
  rw [hc, hc'] at h2
  obtain rfl : t = t' := typeCard_injective (type_of_isCohenParam hpar) (type_of_isCohenParam hpar')
    (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.eq_of_mul_eq_mul_left two_pos h2))
  refine ⟨rfl, rfl, ?_⟩
  by_cases hev : Even n
  · have hmem := Subgroup.mem_iff_of_map_eq φ hmap
    have h3 : tw = false ↔ tw' = false := by
      rw [← hsq hev, ← hsq' hev]
      constructor
      · intro h x hx hx2
        obtain ⟨x, rfl⟩ := φ.surjective x
        rw [← map_pow] at hx2
        obtain ⟨z, hz, e⟩ := h x (fun z hz => by
          have := (hx (φ z) ((hmem z).mpr hz)).map φ.symm
          simpa using this) ((hmem _).mp hx2)
        exact ⟨φ z, (hmem z).mpr hz, by rw [← map_pow, e, map_pow]⟩
      · intro h x hx hx2
        obtain ⟨z, hz, e⟩ := h (φ x) (fun z hz => by
          obtain ⟨z, rfl⟩ := φ.surjective z
          exact (hx z ((hmem z).mp hz)).map φ) (by rw [← map_pow]; exact (hmem _).mpr hx2)
        obtain ⟨z, rfl⟩ := φ.surjective z
        exact ⟨z, (hmem z).mp hz, φ.injective (by rw [map_pow, e, map_pow])⟩
    cases tw <;> cases tw' <;> simp_all
  · have key : ∀ {tw : Bool}, IsCohenParam t n tw → (tw = true ↔ t = 4) := fun {tw} h => by
      rcases h.2 with h | h | h | h
      · simp [h.1, h.2.2]
      · exact absurd (even_iff_two_dvd.mpr h.2.1) hev
      · simp [h.1, h.2.2]
      · simp [h.1, h.2.2]
    have h3 := (key hpar).trans (key hpar').symm
    cases tw <;> cases tw' <;> simp_all

/-- An abelian normal subgroup of exponent `2` of `E(H)` is central. -/
theorem IsCohenEOf.le_center_of_sq_eq_one (hG : IsCohenEOf J G t n tw) {N : Subgroup G}
    (hN : N.IsAbelianNormal) (h2 : ∀ x ∈ N, x ^ 2 = 1) : N ≤ Subgroup.center G := by
  obtain ⟨Z, hZ, -, hc, -⟩ := hG.exists_isLargestAbelianNormal
  exact fun x hx => (hc x (hZ.2 _ hN hx)).mpr (h2 x hx)

/-- `E(H)` has a non-central abelian normal subgroup. -/
theorem IsCohenEOf.exists_isAbelianNormal_not_le_center (hG : IsCohenEOf J G t n tw) :
    ∃ N : Subgroup G, N.IsAbelianNormal ∧ ¬ N ≤ Subgroup.center G := by
  obtain ⟨Z, hZ, -, -, h, -⟩ := hG.exists_isLargestAbelianNormal
  exact ⟨Z, hZ.1, h⟩

/-- `E(H)` has no self-centralizing abelian normal subgroup. -/
theorem IsCohenEOf.not_isSelfCentralizing (hG : IsCohenEOf J G t n tw) (B : Subgroup G) :
    ¬ B.IsSelfCentralizing := fun hB => by
  obtain ⟨Z, hZ, -, -, -, h, -⟩ := hG.exists_isLargestAbelianNormal
  exact h (hZ.isSelfCentralizing hB)

/-- **No group `E(H)` is isomorphic to a group `G_n(K, H')` with binary polyhedral `K`.** -/
theorem IsCohenEOf.not_mulEquiv_polyhedral (hG : IsCohenEOf J G t n tw) {m : ℕ} {κ : QPair}
    (hκ : κ.IsPolyhedral) (hm : 1 ≤ m) (hfull : m = 1 → κ.IsFull)
    (φ : ofPair (ι := Fin m) κ.K κ.H ≃* G) : False := by
  obtain ⟨B, hB, -, h2, -⟩ := exists_isLargestAbelianNormal_polyhedral hκ hm hfull
  obtain ⟨Z, hZ, -, hc, h, -⟩ := hG.exists_isLargestAbelianNormal
  have hmap := hB.map_eq hZ φ
  refine h (hG.le_center_of_sq_eq_one hZ.1 ?_)
  exact (Subgroup.pow_eq_one_iff_of_map_eq φ hmap 2).mp h2

/-- **No group `E(H)` is isomorphic to one of the six sporadic groups of rank two.** -/
theorem IsCohenEOf.not_mulEquiv_sporadicPairs (hG : IsCohenEOf J G t n tw) {i : Fin 6}
    (φ : ofPairs (sporadicPairs i) (swap_mem_sporadicPairs i) ≃* G) : False := by
  by_cases hi : i = 3
  · subst hi
    obtain ⟨N, hN, h⟩ := hG.exists_isAbelianNormal_not_le_center
    refine h fun x hx => ?_
    have h1 := le_center_of_isAbelianNormal_galPairs (hN.map_mulEquiv φ.symm)
      ((Subgroup.mem_map_mulEquiv φ.symm).mpr (by simpa using hx) : φ.symm x ∈ _)
    refine Subgroup.mem_center_iff.mpr fun g => φ.symm.injective ?_
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp h1 _
  · obtain ⟨N, hN, h2, h⟩ :=
      exists_isAbelianNormal_not_le_center_ofPairs (hA := swap_mem_sporadicPairs i)
        (neg_one_mem_sporadicPairs hi)
    refine h fun x hx => ?_
    have h1 := hG.le_center_of_sq_eq_one (hN.map_mulEquiv φ)
      ((Subgroup.pow_eq_one_iff_of_map_eq φ rfl 2).mp h2)
      ((Subgroup.mem_iff_of_map_eq φ rfl x).mpr hx)
    refine Subgroup.mem_center_iff.mpr fun g => φ.injective ?_
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp h1 _

end SymplecticReflectionGroup
