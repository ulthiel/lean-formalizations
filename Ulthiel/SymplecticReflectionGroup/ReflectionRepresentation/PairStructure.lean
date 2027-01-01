/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MonomialAbelianNormal

/-!
# The structure of the groups `G(K, H)`

Let `K` be a finite group of quaternions, `H` a subgroup of `K` containing the commutators of `K`,
and `G = G(K, H)` in rank `n ≥ 2`, as a group of monomial matrices
(`MonomialMatrix.ofPair`). This file computes the order of the subgroup of the diagonal matrices of
`G` with entries in a commutative subgroup `C` of `K` (`MonomialMatrix.diagIn`,
`MonomialMatrix.card_diagIn`), and determines the abelian normal subgroups in two cases:

* If the squares of the elements of `K` do not commute, as for the binary polyhedral groups, the
  group of the diagonal matrices with entries `±1` is the largest abelian normal subgroup
  (`MonomialMatrix.isLargestAbelianNormal_diagIn_pm`).
* If `K` is the binary dihedral group `D_m`, the group of the diagonal matrices with entries in
  `C_{2m}` is a self-centralizing abelian normal subgroup
  (`MonomialMatrix.isSelfCentralizing_diagIn_cyclicQ`), and it is the largest one if `m ≥ 3`
  (`MonomialMatrix.isLargestAbelianNormal_diagIn_cyclicQ`).

The proofs are our own.
-/

@[expose] public section

open scoped Quaternion

open SymplecticReflectionGroup

namespace MonomialMatrix

section General

variable {ι D : Type*} [Group D]

/-- The diagonal matrices of `G` with entries in `C`. -/
def diagIn (G : Subgroup (MonomialMatrix ι D)) (C : Subgroup D) : Subgroup G where
  carrier := {g | g.1.perm = 1 ∧ ∀ i, g.1.entry i ∈ C}
  one_mem' := ⟨rfl, fun _ => C.one_mem⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨by simp [hg, hh], fun i => ?_⟩
    simpa [hh] using C.mul_mem (hh' i) (hg' i)
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨by simp [hg], fun i => ?_⟩
    simpa [hg] using C.inv_mem (hg' i)

theorem mem_diagIn {G : Subgroup (MonomialMatrix ι D)} {C : Subgroup D} {g : G} :
    g ∈ diagIn G C ↔ g.1.perm = 1 ∧ ∀ i, g.1.entry i ∈ C := Iff.rfl

omit [Group D] in
theorem eq_diag_of_perm {g : MonomialMatrix ι D} (hg : g.perm = 1) : g = diag g.entry :=
  ext' hg fun _ => rfl

/-- The powers of a diagonal matrix. -/
theorem pow_of_perm_eq_one {g : MonomialMatrix ι D} (hg : g.perm = 1) (k : ℕ) :
    (g ^ k).perm = 1 ∧ ∀ i, (g ^ k).entry i = g.entry i ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ⟨by simp [ih.1, hg], fun i => by simp [hg, ih.2, pow_succ']⟩

/-- If the entries of `G` normalize the commutative group `C`, then the diagonal matrices of `G`
with entries in `C` form an abelian normal subgroup. -/
theorem isAbelianNormal_diagIn {G : Subgroup (MonomialMatrix ι D)} {C : Subgroup D}
    (hC : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a)
    (hG : ∀ g ∈ G, ∀ i, ∀ c ∈ C, g.entry i * c * (g.entry i)⁻¹ ∈ C) :
    (diagIn G C).IsAbelianNormal := by
  constructor
  · constructor
    rintro x ⟨hx, hx'⟩ g
    have h := conj_diag (g⁻¹ : G).1 x.1.entry
    rw [← eq_diag_of_perm hx] at h
    have h' : (g * x * g⁻¹ : G).1 = (g⁻¹ : G).1⁻¹ * x.1 * (g⁻¹ : G).1 := by simp
    rw [mem_diagIn, h', h]
    exact ⟨rfl, fun i => hG _ (g⁻¹).2 i _ (hx' _)⟩
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    refine Subtype.ext (commute_iff.mpr ⟨by rw [hx, hy], fun i => ?_⟩)
    rw [hx, hy]
    exact hC _ (hy' i) _ (hx' i)

end General

section Pair

variable {ι : Type*} [Fintype ι] {K H : Subgroup ℍˣ}

/-- The entries of the elements of `G(K, H)` lie in `K`. -/
theorem entry_mem_of_mem_ofPair {g : MonomialMatrix ι ℍˣ} (hg : g ∈ ofPair K H) (i : ι) :
    g.entry i ∈ K := by
  obtain ⟨d, hd, -⟩ := hg
  rw [hd]; exact (d i).2

/-- The group `G(K, H)` contains the permutation matrices. -/
theorem permMat_mem_ofPair (σ : Equiv.Perm ι) : permMat σ ∈ ofPair (ι := ι) K H :=
  ⟨fun _ => 1, fun _ => rfl, by simp [one_mem]⟩

variable [DecidableEq ι]

/-- `diag (1, …, h, …, 1) ∈ G(K, H)` for `h ∈ H`. -/
theorem diag_mulSingle_mem (hHK : H ≤ K) {h : ℍˣ} (hh : h ∈ H) (i : ι) :
    diag (Pi.mulSingle i h) ∈ ofPair (ι := ι) K H := by
  refine ⟨Pi.mulSingle i ⟨h, hHK hh⟩, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  · rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one])
      (fun h => absurd (Finset.mem_univ _) h), Pi.mulSingle_eq_same]
    exact ⟨⟨h, hHK hh⟩, hh, rfl⟩

/-- `diag (1, …, k, …, k⁻¹, …, 1) ∈ G(K, H)` for `k ∈ K`. -/
theorem diag_pair_mem {k : ℍˣ} (hk : k ∈ K) {i j : ι} (hij : i ≠ j) :
    diag (Pi.mulSingle i k * Pi.mulSingle j k⁻¹) ∈ ofPair (ι := ι) K H := by
  refine ⟨Pi.mulSingle i ⟨k, hk⟩ * Pi.mulSingle j ⟨k, hk⟩⁻¹, fun l => ?_, ?_⟩
  · simp only [diag_entry, Pi.mul_apply, Subgroup.coe_mul]
    congr 1
    · by_cases hj : l = i
      · subst hj; simp
      · simp [Pi.mulSingle_eq_of_ne hj]
    · by_cases hj : l = j
      · subst hj; simp
      · simp [Pi.mulSingle_eq_of_ne hj]
  · simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one])
      (fun h => absurd (Finset.mem_univ _) h), Finset.prod_eq_single j
      (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one])
      (fun h => absurd (Finset.mem_univ _) h), Pi.mulSingle_eq_same, Pi.mulSingle_eq_same,
      map_inv, mul_inv_cancel]
    exact one_mem _

/-! ### Orders -/

omit [DecidableEq ι] in
/-- The product of the entries in a commutative quotient. -/
noncomputable def prodOf {A B : Type*} [Group A] [CommGroup B] (f : A →* B) : (ι → A) →* B where
  toFun d := ∏ i, f (d i)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

theorem prodOf_surjective [Nonempty ι] {A B : Type*} [Group A] [CommGroup B] {f : A →* B}
    (hf : Function.Surjective f) : Function.Surjective (prodOf (ι := ι) f) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro x
  obtain ⟨a, rfl⟩ := hf x
  refine ⟨Pi.mulSingle i₀ a, ?_⟩
  change ∏ i, f ((Pi.mulSingle i₀ a : ι → A) i) = _
  rw [Finset.prod_eq_single i₀ (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one])
    (fun h => absurd (Finset.mem_univ _) h), Pi.mulSingle_eq_same]

/-- The order of the group of the diagonal matrices of `G(K, H)` with entries in a commutative
subgroup `C` of `K`: `|B| [C : C ∩ H] = |C|ⁿ`. -/
theorem card_diagIn [Nonempty ι] [Finite K] (hKH : ⁅K, K⁆ ≤ H) {C : Subgroup ℍˣ} (hCK : C ≤ K)
    (hC : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a) :
    Nat.card (diagIn (ofPair (ι := ι) K H) C) * H.relIndex C = Nat.card C ^ Fintype.card ι := by
  let _ : CommGroup C := { (inferInstance : Group C) with
    mul_comm := fun a b => Subtype.ext (hC _ a.2 _ b.2) }
  set S : Subgroup (ι → C) := (H.subgroupOf C).comap (prodOf (MonoidHom.id C))
  have hidx : S.index = H.relIndex C := by
    rw [Subgroup.index_comap_of_surjective _ (prodOf_surjective Function.surjective_id)]
    rfl
  have key : ∀ t : ι → C, (∏ i, Group.Abelianization.of (⟨t i, hCK (t i).2⟩ : K)) =
      Group.Abelianization.of (⟨(∏ i, t i : C), hCK (∏ i, t i : C).2⟩ : K) := fun t =>
    (map_prod (Group.Abelianization.of.comp (Subgroup.inclusion hCK)) t _).symm
  have hiff : ∀ t : ι → C, (diag fun i => ((t i : C) : ℍˣ)) ∈ ofPair (ι := ι) K H ↔ t ∈ S := by
    intro t
    have h2 : t ∈ S ↔ ((∏ i, t i : C) : ℍˣ) ∈ H := Iff.rfl
    rw [h2, ← of_mem_abelImage_iff hKH ⟨(∏ i, t i : C), hCK (∏ i, t i : C).2⟩, ← key]
    constructor
    · rintro ⟨d, hd, hd'⟩
      have : (fun i => (⟨t i, hCK (t i).2⟩ : K)) = d := funext fun i => Subtype.ext (hd i)
      rw [← this] at hd'
      exact hd'
    · intro h
      exact ⟨_, fun _ => rfl, h⟩
  let F : diagIn (ofPair (ι := ι) K H) C ≃ S :=
    { toFun := fun g => ⟨fun i => ⟨g.1.1.entry i, g.2.2 i⟩, (hiff _).mp (by
        have := g.1.2
        rwa [eq_diag_of_perm g.2.1] at this)⟩
      invFun := fun t => ⟨⟨_, (hiff t.1).mpr t.2⟩, rfl, fun i => (t.1 i).2⟩
      left_inv := fun g => Subtype.ext (Subtype.ext (eq_diag_of_perm g.2.1).symm)
      right_inv := fun t => rfl }
  have : Finite C := Finite.of_injective _ (Subgroup.inclusion_injective hCK)
  have h1 := S.card_mul_index
  rw [hidx, Nat.card_pi, Finset.prod_const, Finset.card_univ] at h1
  rw [Nat.card_congr F, h1]

/-! ### Abelian normal subgroups -/

/-- Every `k ∈ K` is the entry at the position `i` of a diagonal matrix of `G(K, H)`, whose
entries are powers of `k`, if the rank is at least two or `H = K`. -/
theorem exists_diag_mem (hHK : H ≤ K) (hn : Nontrivial ι ∨ H = K) {k : ℍˣ} (hk : k ∈ K) (i : ι) :
    ∃ t : ι → ℍˣ, t i = k ∧ (∀ j, t j ∈ Subgroup.zpowers k) ∧ diag t ∈ ofPair (ι := ι) K H := by
  rcases hn with hn | rfl
  · obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨_, ?_, fun l => ?_, diag_pair_mem hk hj.symm⟩
    · simp [Pi.mulSingle_eq_of_ne hj.symm]
    · rw [Pi.mul_apply]
      refine mul_mem ?_ ?_
      · by_cases hl : l = i
        · subst hl; simp
        · rw [Pi.mulSingle_eq_of_ne hl]; exact one_mem _
      · by_cases hl : l = j
        · subst hl; simp
        · rw [Pi.mulSingle_eq_of_ne hl]; exact one_mem _
  · refine ⟨Pi.mulSingle i k, by simp, fun l => ?_, diag_mulSingle_mem hHK hk i⟩
    by_cases hl : l = i
    · subst hl; simp
    · rw [Pi.mulSingle_eq_of_ne hl]; exact one_mem _

section Polyhedral

variable [Finite K] (hHK : H ≤ K) (hKH : ⁅K, K⁆ ≤ H) (hn : Nontrivial ι ∨ H = K)
  (hK : ¬ ∀ a ∈ K, ∀ b ∈ K, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2)
include hHK hKH hn hK

/-- **Abelian normal subgroups of `G(K, H)` for binary polyhedral `K`.** If the squares of the
elements of `K` do not commute, the diagonal matrices of `G(K, H)` with entries `±1` form the
largest abelian normal subgroup. -/
theorem isLargestAbelianNormal_diagIn_pm :
    (diagIn (ofPair (ι := ι) K H) (cyclicQ 2)).IsLargestAbelianNormal := by
  refine ⟨isAbelianNormal_diagIn (QGroup.comm_cyclicQ 2) fun g _ i c hc => ?_, fun N hN x hx => ?_⟩
  · rcases mem_cyclicQ_two_iff.mp hc with rfl | rfl
    · simp [one_mem]
    · simpa using hc
  · obtain ⟨h, hh, hh2⟩ := IsConcreteLE.not_le_iff_exists.mp
      (QPair.not_commutator_le_cyclicQ_two hK)
    have h2 : h ^ 2 ≠ 1 := fun h0 => hh2 (mem_cyclicQ_two_iff.mpr (eq_one_or_neg_one_of_sq h0))
    have hp := perm_eq_one_of_isAbelianNormal hN hx h2 fun i => diag_mulSingle_mem hHK (hKH hh) i
    refine ⟨hp, fun i => mem_cyclicQ_two_iff.mpr ?_⟩
    refine eq_one_or_neg_one_of_commute_conj hK
      (norm_eq_one_of_finite (entry_mem_of_mem_ofPair x.2 i)) fun k hk => ?_
    obtain ⟨t, rfl, -, ht⟩ := exists_diag_mem (H := H) hHK hn hk i
    exact commute_entry_conj hN hx hp ht i

/-- `G(K, H)` has no self-centralizing abelian normal subgroup if the squares of the elements of
`K` do not commute. -/
theorem not_isSelfCentralizing_of_not_sq_comm [Nonempty ι]
    (B : Subgroup (ofPair (ι := ι) K H)) : ¬ B.IsSelfCentralizing := by
  intro hB
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hle := (isLargestAbelianNormal_diagIn_pm hHK hKH hn hK).2 B hB.1
  refine hK fun a ha b hb => ?_
  have hpm : ∀ k ∈ K, k ∈ cyclicQ 2 := fun k hk => by
    obtain ⟨t, hti, -, ht⟩ := exists_diag_mem (H := H) hHK hn hk i
    have : (⟨diag t, ht⟩ : ofPair (ι := ι) K H) ∈ B := hB.2 _ fun y hy => by
      obtain ⟨hy1, hy2⟩ := hle hy
      refine Subtype.ext (commute_iff.mpr ⟨by simp [hy1], fun j => ?_⟩)
      rcases mem_cyclicQ_two_iff.mp (hy2 j) with h | h <;> simp [hy1, h]
    exact hti ▸ (hle this).2 i
  exact QGroup.comm_cyclicQ 2 _ (pow_mem (hpm a ha) 2) _ (pow_mem (hpm b hb) 2)

end Polyhedral

section Dihedral

variable {m : ℕ}

/-- `D_m` normalizes `C_{2m}`. -/
theorem conj_mem_cyclicQ_of_mem_dicyclicQ (hm : 0 < m) {k c : ℍˣ} (hk : k ∈ dicyclicQ m)
    (hc : c ∈ cyclicQ (2 * m)) : k * c * k⁻¹ ∈ cyclicQ (2 * m) := by
  rcases mem_dicyclicQ_cases hk with hk | ⟨t, ht, rfl⟩
  · exact mul_mem (mul_mem hk hc) (inv_mem hk)
  · obtain ⟨i, rfl⟩ := exists_pow_of_mem_cyclicQ hm hc
    have h1 := kD_mul_ωD_zpow hm i
    rw [zpow_natCast] at h1
    have : t * kD * ωD m ^ i * (t * kD)⁻¹ = t * ωD m ^ (-(i : ℤ)) * t⁻¹ := by
      rw [mul_assoc t, h1]; group
    rw [this]
    exact mul_mem (mul_mem ht (zpow_mem (ωD_mem_cyclicQ hm) _)) (inv_mem ht)

omit [DecidableEq ι] in
/-- The diagonal matrices of `G(D_m, H)` with entries in `C_{2m}` form an abelian normal subgroup.
-/
theorem isAbelianNormal_diagIn_cyclicQ (hm : 0 < m) :
    (diagIn (ofPair (ι := ι) (dicyclicQ m) H) (cyclicQ (2 * m))).IsAbelianNormal :=
  isAbelianNormal_diagIn (QGroup.comm_cyclicQ _) fun _ hg i _ hc =>
    conj_mem_cyclicQ_of_mem_dicyclicQ hm (entry_mem_of_mem_ofPair hg i) hc

variable (hHK : H ≤ dicyclicQ m) (hKH : ⁅dicyclicQ m, dicyclicQ m⁆ ≤ H)
  (hn : Nontrivial ι ∨ H = dicyclicQ m)
include hHK hKH hn

/-- The diagonal matrices of `G(D_m, H)` with entries in `C_{2m}` form a self-centralizing abelian
normal subgroup for `m ≥ 2`. -/
theorem isSelfCentralizing_diagIn_cyclicQ (hm : 2 ≤ m) :
    (diagIn (ofPair (ι := ι) (dicyclicQ m) H) (cyclicQ (2 * m))).IsSelfCentralizing := by
  have hm0 : 0 < m := by omega
  refine ⟨isAbelianNormal_diagIn_cyclicQ hm0, fun x hx => ?_⟩
  have hωC : ωD m ∈ cyclicQ (2 * m) := ωD_mem_cyclicQ hm0
  have hωH : ωD m ^ 2 ∈ H := hKH (QPair.cyclicQ_le_commutator hm0 (ωD_sq_mem_cyclicQ hm0))
  have hω2 : ωD m ^ 2 ≠ 1 := QGroup.ωD_sq_ne_one hm
  have hcomm : ∀ (t : ι → ℍˣ) (_ : diag t ∈ ofPair (ι := ι) (dicyclicQ m) H),
      (∀ i, t i ∈ cyclicQ (2 * m)) → ∀ i, t i * x.1.entry i = x.1.entry i * t (x.1.perm i) :=
    fun t ht htC => commute_diag_iff.mp ((hx ⟨diag t, ht⟩ ⟨rfl, htC⟩).map (Subgroup.subtype _))
  have hp : x.1.perm = 1 := Equiv.ext fun i => by
    by_contra hi
    change x.1.perm i ≠ i at hi
    have := hcomm _ (diag_mulSingle_mem hHK hωH i) (fun j => by
      by_cases hj : j = i
      · subst hj; simpa using pow_mem hωC 2
      · rw [Pi.mulSingle_eq_of_ne hj]; exact one_mem _) i
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hi, mul_one] at this
    exact hω2 (mul_eq_right.mp this)
  refine ⟨hp, fun i => ?_⟩
  obtain ⟨t, hti, htz, ht⟩ := exists_diag_mem hHK hn (ωD_mem hm0) i
  have h1 := hcomm t ht (fun j => Subgroup.zpowers_le.mpr hωC (htz j)) i
  rw [hp, Equiv.Perm.one_apply, hti] at h1
  rcases mem_dicyclicQ_cases (entry_mem_of_mem_ofPair x.2 i) with h | ⟨c, hc, h⟩
  · exact h
  · exfalso
    obtain ⟨j, rfl⟩ := exists_pow_of_mem_cyclicQ hm0 hc
    rw [h] at h1
    have h2 := kD_mul_ωD_zpow (m := m) hm0 1
    rw [zpow_one, zpow_neg, zpow_one] at h2
    rw [mul_assoc, h2, ← mul_assoc, ← mul_assoc] at h1
    have h3 := mul_right_cancel h1
    apply hω2
    have h4 : ωD m * ωD m ^ j = (ωD m)⁻¹ * ωD m ^ j := by
      rw [h3]; exact ((Commute.refl (ωD m)).inv_right.pow_left j).eq
    rw [pow_two, ← eq_inv_iff_mul_eq_one]
    exact mul_right_cancel h4

/-- **Abelian normal subgroups of `G(D_m, H)`.** For `m ≥ 3` the diagonal matrices with entries in
`C_{2m}` form the largest abelian normal subgroup. -/
theorem isLargestAbelianNormal_diagIn_cyclicQ (hm : 3 ≤ m) :
    (diagIn (ofPair (ι := ι) (dicyclicQ m) H) (cyclicQ (2 * m))).IsLargestAbelianNormal := by
  have hm0 : 0 < m := by omega
  refine ⟨isAbelianNormal_diagIn_cyclicQ hm0, fun N hN x hx => ?_⟩
  have hωH : ωD m ^ 2 ∈ H := hKH (QPair.cyclicQ_le_commutator hm0 (ωD_sq_mem_cyclicQ hm0))
  have hω4 : (ωD m ^ 2) ^ 2 ≠ 1 := by
    rw [← pow_mul, Ne, ωD_pow_eq_one_iff hm0]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hp := perm_eq_one_of_isAbelianNormal hN hx hω4 fun i => diag_mulSingle_mem hHK hωH i
  refine ⟨hp, fun i => ?_⟩
  obtain ⟨t, hti, -, ht⟩ := exists_diag_mem hHK hn (ωD_mem hm0) i
  have h1 := commute_entry_conj hN hx hp ht i
  rw [hti] at h1
  rcases mem_dicyclicQ_cases (entry_mem_of_mem_ofPair x.2 i) with h | ⟨c, hc, h⟩
  · exact h
  · exfalso
    obtain ⟨j, rfl⟩ := exists_pow_of_mem_cyclicQ hm0 hc
    rw [h, ← zpow_natCast] at h1
    have h2 : ωD m * (ωD m ^ (j : ℤ) * kD) * (ωD m)⁻¹ = ωD m ^ ((j : ℤ) + 2) * kD := by
      have := kD_mul_ωD_zpow (m := m) hm0 (-1)
      rw [zpow_neg_one, neg_neg, zpow_one] at this
      rw [mul_assoc, mul_assoc, this]
      simp only [← mul_assoc]
      rw [← zpow_one_add, ← zpow_add_one]
      congr 2; ring
    rw [h2, Commute, SemiconjBy, ωD_zpow_mul_kD_mul hm0, ωD_zpow_mul_kD_mul hm0,
      ωD_zpow_eq_iff hm0] at h1
    have := Int.le_of_dvd (by norm_num) (by
      have h5 := dvd_neg.mpr h1
      convert h5 using 1
      ring : (2 * m : ℤ) ∣ 4)
    omega

end Dihedral

end Pair

end MonomialMatrix
