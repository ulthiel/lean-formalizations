/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.AbelianNormalData

/-!
# Monomial groups with the same abelian normal data

The exponent and the order of a self-centralizing abelian normal subgroup, together with the order
of the group, separate almost all of the groups `D_m`, `G(m, p, n)`, `G_n(D_m, H)` and
`G_m(a, b, r)`. This file treats the remaining pairs:

* `D_m` and `G(2m, 2m, 2)`, the binary dihedral and the dihedral group of order `4m`: every
  involution of `D_m` is central (`MonomialMatrix.mem_center_of_sq_eq_one`), but an exchange of
  coordinates in `G(m, p, n)` is not
  (`SymplecticReflectionGroup.exists_sq_eq_one_notMem_center`);
* `G_3(D_m, C_{2m})` and `G(2m, 2m, 4)`: they differ in the conjugates of the diagonal involutions
  (`MonomialMatrix.exists_sq_eq_one_of_card_eq_three`,
  `SymplecticReflectionGroup.exists_conj_mul_mem_center`);
* `G_n(D_2, H)`, whose largest abelian normal subgroups have exponent at most four
  (`MonomialMatrix.pow_four_eq_one_of_isAbelianNormal`).

The proofs are our own.
-/

@[expose] public section

open scoped Quaternion

open SymplecticReflectionGroup

namespace MonomialMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- In rank one, every involution of `G(K, H)` is central. -/
theorem mem_center_of_sq_eq_one [Subsingleton ι] {K H : Subgroup ℍˣ}
    {x : ofPair (ι := ι) K H} (hx : x ^ 2 = 1) : x ∈ Subgroup.center (ofPair (ι := ι) K H) := by
  have hp : ∀ g : ofPair (ι := ι) K H, g.1.perm = 1 := fun g => Subsingleton.elim _ _
  have h1 : ∀ i, x.1.entry i ^ 2 = 1 := fun i => by
    rw [← (pow_of_perm_eq_one (hp x) 2).2, ← Subgroup.coe_pow, hx]; rfl
  refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext (commute_iff.mpr ⟨by rw [hp, hp],
    fun i => ?_⟩)
  rw [hp, hp, Equiv.Perm.one_apply]
  rcases eq_one_or_neg_one_of_sq (h1 i) with h | h <;> simp [h]

section Quaternion

variable {H : Subgroup ℍˣ}

/-- The elements of `D_2` have order dividing four. -/
theorem pow_four_eq_one_of_mem_dicyclicQ_two {x : ℍˣ} (hx : x ∈ dicyclicQ 2) : x ^ 4 = 1 := by
  have h2 : (0 : ℕ) < 2 := two_pos
  rcases mem_dicyclicQ_cases hx with h | ⟨t, ht, rfl⟩
  · obtain ⟨i, rfl⟩ := exists_pow_of_mem_cyclicQ h2 h
    rw [← pow_mul, ωD_pow_eq_one_iff h2]
    exact ⟨i, by ring⟩
  · obtain ⟨i, rfl⟩ := exists_pow_of_mem_cyclicQ h2 ht
    have h := ωD_zpow_mul_kD_mul h2 i i
    rw [sub_self, zero_add, zpow_natCast] at h
    rw [show 4 = 2 * 2 by rfl, pow_mul, pow_two (ωD 2 ^ i * kD), h, ← zpow_natCast, ← zpow_mul,
      ωD_zpow_eq_one_iff h2]
    norm_num

/-- For no `u ∈ D_2` does conjugation by `u` invert every element of `D_2`. -/
theorem not_conj_eq_inv {u : ℍˣ} (hu : u ∈ dicyclicQ 2)
    (h : ∀ q ∈ dicyclicQ 2, u * q * u⁻¹ = q⁻¹) : False := by
  have h2 : (0 : ℕ) < 2 := two_pos
  have hω : ωD 2 ^ 2 ≠ 1 := QGroup.ωD_sq_ne_one le_rfl
  have h1 := h u hu
  rw [mul_inv_cancel_right, eq_inv_iff_mul_eq_one, ← pow_two] at h1
  have h3 := h _ (ωD_mem h2)
  have h4 : u * ωD 2 * u⁻¹ = ωD 2 := by
    rcases eq_one_or_neg_one_of_sq h1 with rfl | rfl <;> simp
  rw [h4, eq_inv_iff_mul_eq_one, ← pow_two] at h3
  exact hω h3

/-- **Abelian normal subgroups of `G_n(D_2, H)`** consist of elements of order dividing four, if
`n ≥ 3` or `H` contains an element `h` with `h² ≠ 1`. -/
theorem pow_four_eq_one_of_isAbelianNormal (hHK : H ≤ dicyclicQ 2)
    (hKH : ⁅dicyclicQ 2, dicyclicQ 2⁆ ≤ H)
    (hn : 3 ≤ Fintype.card ι ∨ ∃ h ∈ H, h ^ 2 ≠ 1)
    {N : Subgroup (ofPair (ι := ι) (dicyclicQ 2) H)} (hN : N.IsAbelianNormal)
    {x : ofPair (ι := ι) (dicyclicQ 2) H} (hx : x ∈ N) : x ^ 4 = 1 := by
  have h2 : (0 : ℕ) < 2 := two_pos
  have hent := fun i => entry_mem_of_mem_ofPair x.2 i
  suffices hp : x.1.perm = 1 by
    obtain ⟨h1, h3⟩ := pow_of_perm_eq_one hp 4
    refine Subtype.ext (ext' h1 fun i => ?_)
    change (x.1 ^ 4).entry i = 1
    rw [h3, pow_four_eq_one_of_mem_dicyclicQ_two (hent i)]
  rcases hn with hn | ⟨h, hh, hh2⟩
  swap
  · exact perm_eq_one_of_isAbelianNormal hN hx hh2 fun i => diag_mulSingle_mem hHK hh i
  refine Equiv.ext fun i => ?_
  by_contra hi
  change x.1.perm i ≠ i at hi
  have hωH : ωD 2 ^ 2 ∈ H := hKH (QPair.cyclicQ_le_commutator h2 (ωD_sq_mem_cyclicQ h2))
  have hii := perm_perm_of_isAbelianNormal hN hx (QGroup.ωD_sq_ne_one le_rfl)
    (diag_mulSingle_mem hHK hωH i)
  -- A third position.
  obtain ⟨l, hli, hlj⟩ : ∃ l, l ≠ i ∧ l ≠ x.1.perm i := by
    by_contra hc
    push Not at hc
    have : (Finset.univ : Finset ι) ⊆ {i, x.1.perm i} := fun l _ => by
      by_cases hl : l = i
      · simp [hl]
      · simp [hc l hl]
    have h5 := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at h5
    omega
  refine not_conj_eq_inv (mul_mem (hent i) (hent (x.1.perm i))) fun q hq => ?_
  have h6 := relation_of_isAbelianNormal hN hx (diag_pair_mem (H := H) hq hli.symm) i
  simp only [hii, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hi,
    Pi.mulSingle_eq_of_ne hli.symm, Pi.mulSingle_eq_of_ne hlj.symm, mul_one, inv_one] at h6
  rw [mul_inv_cancel, one_mul] at h6
  have h7 := congrArg (· * (x.1.entry i)⁻¹) h6
  simp only [mul_inv_cancel_right] at h7
  rw [h7, mul_inv_rev]
  simp only [mul_assoc]

end Quaternion

theorem neg_one_mem_cyclicQ_two : (-1 : ℍˣ) ∈ cyclicQ 2 := by
  refine ⟨-1, by norm_num, ?_⟩
  rw [Units.val_neg, Units.val_one]
  ext <;> simp

/-- `G(K, H)` for three positions contains a non-central involution `x`, namely
`diag(-1, 1, 1)`, such that the product of `x` with a conjugate of `x` is central only if the
conjugate is `x`. -/
theorem exists_sq_eq_one_of_card_eq_three {K H : Subgroup ℍˣ} (hHK : H ≤ K) (hH : -1 ∈ H) :
    ∃ x ∈ diagIn (ofPair (ι := Fin 3) K H) (cyclicQ 2), x ^ 2 = 1 ∧
      x ∉ Subgroup.center (ofPair (ι := Fin 3) K H) ∧
      ∀ g, x * (g⁻¹ * x * g) ∈ Subgroup.center (ofPair (ι := Fin 3) K H) → g⁻¹ * x * g = x := by
  let t : Fin 3 → ℍˣ := Pi.mulSingle 0 (-1)
  have ht0 : t 0 = -1 := Pi.mulSingle_eq_same _ _
  have ht1 : ∀ i, i ≠ 0 → t i = 1 := fun i hi => Pi.mulSingle_eq_of_ne hi _
  have ht : ∀ i, t i = 1 ∨ t i = -1 := fun i => by
    by_cases hi : i = 0
    · right; rw [hi, ht0]
    · left; exact ht1 i hi
  have hne : (-1 : ℍˣ) ≠ 1 := fun h => by
    have := congrArg (fun q : ℍˣ => (q : ℍ).re) h
    norm_num at this
  let x : ofPair (ι := Fin 3) K H := ⟨diag t, diag_mulSingle_mem hHK hH 0⟩
  -- A diagonal element with different entries is not central.
  have hcen : ∀ (s : Fin 3 → ℍˣ) (hs : diag s ∈ ofPair (ι := Fin 3) K H) (i j : Fin 3),
      s i ≠ s j → (⟨diag s, hs⟩ : ofPair (ι := Fin 3) K H) ∉ Subgroup.center _ := by
    intro s hs i j hij hc
    have h1 := Subgroup.mem_center_iff.mp hc ⟨permMat (Equiv.swap i j), permMat_mem_ofPair _⟩
    have h2 := commute_diag_iff.mp (congrArg Subtype.val h1 : Commute _ (diag s)) i
    simp only [permMat_perm, permMat_entry, mul_one, one_mul, Equiv.swap_apply_left] at h2
    exact hij h2
  refine ⟨x, ⟨rfl, fun i => ?_⟩, ?_, hcen t _ 0 1 ?_, fun g hg => ?_⟩
  · rcases ht i with h | h
    · change t i ∈ _; rw [h]; exact one_mem _
    · change t i ∈ _; rw [h]; exact neg_one_mem_cyclicQ_two
  · refine Subtype.ext (ext' rfl fun i => ?_)
    change (diag t ^ 2).entry i = 1
    rw [(pow_of_perm_eq_one (g := diag t) rfl 2).2, diag_entry]
    rcases ht i with h | h <;> simp [h]
  · rw [ht0, ht1 1 (by decide)]; exact hne
  · have hconj : (g⁻¹ * x * g).1 = diag fun i => t (g.1.perm i) := by
      change g.1⁻¹ * diag t * g.1 = _
      rw [conj_diag]
      congr 1
      funext i
      rcases ht (g.1.perm i) with h | h <;> simp [h]
    by_cases h0 : g.1.perm 0 = 0
    · refine Subtype.ext (hconj.trans ?_)
      change _ = diag t
      congr 1
      funext i
      by_cases hi : i = 0
      · rw [hi, h0]
      · rw [ht1 i hi, ht1 _ fun h => hi (g.1.perm.injective (h.trans h0.symm))]
    · exfalso
      have hprod : (x * (g⁻¹ * x * g)).1 = diag fun i => t i * t (g.1.perm i) := by
        change diag t * (g⁻¹ * x * g).1 = _
        rw [hconj]
        refine ext' rfl fun i => ?_
        change t (g.1.perm i) * t i = t i * t (g.1.perm i)
        rcases ht i with h | h <;> simp [h]
      -- a position different from `0` and from the one mapped to `0`
      obtain ⟨l, hl0, hl⟩ : ∃ l : Fin 3, l ≠ 0 ∧ g.1.perm l ≠ 0 := by
        by_contra hc
        push Not at hc
        have h1 := hc 1 (by decide)
        have h2 := hc 2 (by decide)
        exact absurd (g.1.perm.injective (h1.trans h2.symm)) (by decide)
      have hmem : diag (fun i => t i * t (g.1.perm i)) ∈ ofPair (ι := Fin 3) K H :=
        hprod ▸ (x * (g⁻¹ * x * g)).2
      refine hcen _ hmem 0 l ?_ ?_
      · simp only [ht0, ht1 _ h0, ht1 _ hl0, ht1 _ hl, mul_one]; exact hne
      · have : (⟨_, hmem⟩ : ofPair (ι := Fin 3) K H) = x * (g⁻¹ * x * g) := Subtype.ext hprod.symm
        rw [this]; exact hg

end MonomialMatrix

namespace SymplecticReflectionGroup

open ComplexReflectionGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] {m p : ℕ}

/-- `G(m, p, n)` contains an involution which is not central. -/
theorem exists_sq_eq_one_notMem_center (b : OrthonormalBasis ι ℂ W) (hm : 2 ≤ m) (hpm : p ∣ m)
    (hn : 2 ≤ Fintype.card ι) (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2)) :
    ∃ x : ComplexReflectionGroup.monomialGroup b m p, x ^ 2 = 1 ∧ x ∉ Subgroup.center _ := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hn
  let P : ComplexReflectionGroup.monomialGroup b m p :=
    ⟨permIsometry b (Equiv.swap i j), permIsometry_mem b _⟩
  have hsq : permIsometry b (Equiv.swap i j) * permIsometry b (Equiv.swap i j) = 1 := by
    refine ext_basis b fun k => ?_
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, permIsometry_apply, permIsometry_apply,
      Equiv.swap_apply_self]
    rfl
  refine ⟨P, ?_, fun hc => ?_⟩
  · rw [pow_two]; exact Subtype.ext hsq
  · have h1 : P ∈ diagonalPart b m p := mem_diagonalPart_of_commute b hm hpm h222 fun d _ =>
      ((Subgroup.mem_center_iff.mp hc d).symm : Commute _ d)
    rw [mem_diagonalPart_iff, permOf_permIsometry] at h1
    have h2 := Equiv.congr_fun h1 i
    rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h2
    exact hij h2.symm

/-- Four signs with product `1` which are not all equal can be permuted to their negatives. -/
theorem exists_perm_forall_eq_neg : ∀ ε : Fin 4 → ℤˣ, ∏ i, ε i = 1 → (∃ i, ε i ≠ ε 0) →
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, ε (σ i) = -ε i := by
  decide +kernel

/-- For every non-central diagonal involution `y` of `G(m, m, 4)`, the element `-y` is a conjugate
of `y`. -/
theorem exists_conj_mul_mem_center (b : OrthonormalBasis (Fin 4) ℂ W) (hm : 0 < m)
    {y : ComplexReflectionGroup.monomialGroup b m m} (hy : y ∈ diagonalPart b m m) (hy2 : y ^ 2 = 1)
    (hyc : y ∉ Subgroup.center (ComplexReflectionGroup.monomialGroup b m m)) :
    ∃ g, y * (g⁻¹ * y * g) ∈ Subgroup.center (ComplexReflectionGroup.monomialGroup b m m) ∧
      g⁻¹ * y * g ≠ y := by
  obtain ⟨θ, -, hprod, hθ⟩ := exists_of_mem_diagonalPart b hy
  rw [Nat.div_self hm, pow_one] at hprod
  have hb0 : ∀ i, b i ≠ 0 := fun i => b.orthonormal.ne_zero i
  have hθ2 : ∀ i, θ i ^ 2 = 1 := fun i => by
    have h1 := pow_apply_of_diag b hθ 2 i
    rw [← Subgroup.coe_pow, hy2] at h1
    change b i = _ at h1
    exact (smul_left_injective ℂ (hb0 i) (by simpa using h1)).symm
  have hθε : ∀ i, ∃ ε : ℤˣ, θ i = ((ε : ℤ) : ℂ) := fun i => by
    rcases mul_self_eq_one_iff.mp ((pow_two _).symm.trans (hθ2 i)) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose ε hε using hθε
  -- A scalar element is central.
  have hsc : ∀ (z : ComplexReflectionGroup.monomialGroup b m m) (c : ℂ),
      (∀ i, (z : W ≃ₗᵢ[ℂ] W) (b i) = c • b i) → z ∈ Subgroup.center _ := by
    intro z c hz
    have hz' : ∀ v, (z : W ≃ₗᵢ[ℂ] W) v = c • v := fun v => by
      rw [← b.sum_repr v, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hz, smul_comm]
    refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext (LinearIsometryEquiv.ext fun v => ?_)
    change g.1 (z.1 v) = z.1 (g.1 v)
    rw [hz', hz', map_smul]
  obtain ⟨σ, hσ⟩ := exists_perm_forall_eq_neg ε (by
      have h1 : ((∏ i, (ε i : ℤ) : ℤ) : ℂ) = 1 := by
        rw [Int.cast_prod, ← hprod]
        exact Finset.prod_congr rfl fun i _ => (hε i).symm
      refine Units.ext ?_
      rw [Units.coe_prod, Units.val_one]
      exact Int.cast_injective (α := ℂ) (h1.trans Int.cast_one.symm)) (by
      by_contra hc
      push Not at hc
      exact hyc (hsc y (θ 0) fun i => by rw [hθ, hε i, hc i, ← hε 0]))
  have hσθ : ∀ i, θ (σ i) = -θ i := fun i => by rw [hε, hε, hσ]; simp
  let P : ComplexReflectionGroup.monomialGroup b m m := ⟨permIsometry b σ, permIsometry_mem b σ⟩
  have hP : ∀ i, (P⁻¹ * y * P : ComplexReflectionGroup.monomialGroup b m m).1 (b i) =
      -θ i • b i := fun i => by
    change P.1⁻¹ (y.1 (P.1 (b i))) = _
    have h1 : P.1 (b i) = b (σ i) := permIsometry_apply b σ i
    rw [h1, hθ, map_smul, ← h1, hσθ]
    congr 1
    exact P.1.symm_apply_apply _
  refine ⟨P, hsc _ (-1) fun i => ?_, fun h => ?_⟩
  · change y.1 ((P⁻¹ * y * P : ComplexReflectionGroup.monomialGroup b m m).1 (b i)) = _
    rw [hP, map_smul, hθ, smul_smul]
    congr 1
    linear_combination -(hθ2 i)
  · have h1 := hP 0
    rw [h, hθ] at h1
    have h2 := smul_left_injective ℂ (hb0 0) h1
    have h3 := hθ2 0
    have h4 : θ 0 = 0 := by linear_combination h2 / 2
    rw [h4] at h3; norm_num at h3

/-- Every element of `G(2, p, 4)` has order dividing `8` or `6`. -/
theorem pow_eq_one_of_mem_monomialGroup_two_four (b : OrthonormalBasis (Fin 4) ℂ W)
    (x : ComplexReflectionGroup.monomialGroup b 2 p) : x ^ 8 = 1 ∨ x ^ 6 = 1 := by
  have hdec : ∀ σ : Equiv.Perm (Fin 4), σ ^ 4 = 1 ∨ σ ^ 3 = 1 := by decide +kernel
  have hexp := exponent_diagonalPart b (m := 2) (p := p) two_pos (show (0 : Fin 4) ≠ 1 by decide)
  have key : ∀ k, permHom b x ^ k = 1 → (x ^ k) ^ 2 = 1 := fun k hk => by
    have hmem : x ^ k ∈ diagonalPart b 2 p := by
      change permHom b (x ^ k) = 1
      rw [map_pow, hk]
    have := Monoid.pow_exponent_eq_one (⟨x ^ k, hmem⟩ : diagonalPart b 2 p)
    rw [hexp] at this
    exact congrArg Subtype.val this
  rcases hdec (permHom b x) with h | h
  · left; rw [show 8 = 4 * 2 by rfl, pow_mul]; exact key 4 h
  · right; rw [show 6 = 3 * 2 by rfl, pow_mul]; exact key 3 h

end SymplecticReflectionGroup
