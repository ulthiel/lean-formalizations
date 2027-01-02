/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.SporadicPairStructure

/-!
# The six sporadic groups `G(A)` of rank two as abstract groups

Six groups of rank two in the list of irreducible symplectic reflection groups have the form `G(A)`
for a single group `A` of pairs of quaternions and belong to no family. We compute their orders and
show that no two of them are isomorphic (`SymplecticReflectionGroup.sporadicPairs_eq_of_mulEquiv`).
Two of them, for `A = {(x, ±x)}` and `A = {(x, ±α(x))}` with `x ∈ I` and the outer automorphism `α`
of `I`, have the same order. They are separated by the elements of order `20`, which only the first
one has (`SymplecticReflectionGroup.exists_order_twenty_signedGraphK`,
`SymplecticReflectionGroup.not_exists_order_twenty_galPairsC2`).

The proofs are our own.
-/

@[expose] public section

open scoped Quaternion

namespace SymplecticReflectionGroup

open MonomialMatrix

/-! ### Projections and orders -/

/-- The first projections of the six groups of pairs. -/
noncomputable def sporadicProj : Fin 6 → Subgroup ℍˣ :=
  ![cohenT, cohenO, cohenO, cohenI, cohenI, cohenI]

theorem map_fst_sporadicPairs (i : Fin 6) :
    (sporadicPairs i).map (MonoidHom.fst ℍˣ ℍˣ) = sporadicProj i := by
  fin_cases i
  · exact map_fst_signedGraph _
  · exact map_fst_signedGraphK _ _
  · change dPairs.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact hp.1
    · intro hx
      exact ⟨(x, x), ⟨hx, hx, by simp [one_mem]⟩, rfl⟩
  · exact map_fst_galPairs
  · exact map_fst_signedGraphK _ _
  · exact map_fst_galPairsC2

theorem finite_sporadicProj (i : Fin 6) : Finite (sporadicProj i) := by
  refine Nat.finite_of_card_ne_zero ?_
  fin_cases i
  · exact card_cohenT ▸ (by norm_num)
  · exact card_cohenO ▸ (by norm_num)
  · exact card_cohenO ▸ (by norm_num)
  · exact card_cohenI ▸ (by norm_num)
  · exact card_cohenI ▸ (by norm_num)
  · exact card_cohenI ▸ (by norm_num)

/-- The squares of the elements of each of these projections do not commute. -/
theorem sporadicProj_not_sq_comm (i : Fin 6) :
    ¬ ∀ a ∈ sporadicProj i, ∀ b ∈ sporadicProj i, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 := by
  fin_cases i
  · exact cohenT_not_sq_comm
  · exact cohenO_not_sq_comm
  · exact cohenO_not_sq_comm
  · exact cohenI_not_sq_comm
  · exact cohenI_not_sq_comm
  · exact cohenI_not_sq_comm

/-- Five of the six groups of pairs contain `(-1, 1)`. -/
theorem neg_one_mem_sporadicPairs {i : Fin 6} (hi : i ≠ 3) :
    ((-1 : ℍˣ), (1 : ℍˣ)) ∈ sporadicPairs i := by
  fin_cases i
  · exact (pm_signedGraph _).mpr (Or.inr rfl)
  · exact (pm_signedGraphK neg_one_mem_cohenO _).mpr (Or.inr rfl)
  · exact ⟨neg_one_mem_cohenO, one_mem _, by simpa using neg_one_mem_dicyclicQ_two⟩
  · exact absurd rfl hi
  · exact (pm_signedGraphK neg_one_mem_cohenI _).mpr (Or.inr rfl)
  · exact (pm_galPairsC2 _).mpr (Or.inr rfl)

/-- The orders of the six groups. -/
def sporadicCard : Fin 6 → ℕ := ![96, 192, 768, 240, 480, 480]

/-- The orders of the six sporadic groups of rank two. -/
theorem card_ofPairs_sporadicPairs (i : Fin 6) :
    Nat.card (ofPairs (sporadicPairs i) (swap_mem_sporadicPairs i)) = sporadicCard i := by
  have hfin := IsCohenRankTwoCanon.isOfFinOrder (isCohenRankTwoCanon_sporadicPairs i)
  have h := Nat.card_congr (pairGroupEquiv isFrame_stdFrame_two _ (swap_mem_sporadicPairs i)
    fun p hp => (norm_eq_one_of_mem_pairs hfin hp).1).toEquiv
  rw [h]
  fin_cases i
  · exact card_signedGraph_group isFrame_stdFrame_two
  · exact card_signedGraphK_cohenO_group isFrame_stdFrame_two
  · have := finite_sporadicProj 2
    have hc := (card_pairGroup isFrame_stdFrame_two (swap_mem_sporadicPairs 2)
      (map_fst_sporadicPairs 2) (H := dicyclicQ 2) fun h => ?_).2
    · refine hc.trans ?_
      rw [card_dicyclicQ_two]
      change 2 * (Nat.card cohenO * 8) = 768
      rw [card_cohenO]
    · constructor
      · intro hh
        exact ⟨cohenT_le_cohenO (dicyclicQ_two_le_cohenT hh), one_mem _, by simpa using inv_mem hh⟩
      · rintro ⟨-, -, h3⟩
        simpa using inv_mem h3
  · exact card_galPairs_group isFrame_stdFrame_two
  · exact card_signedGraphK_cohenI_group isFrame_stdFrame_two
  · exact card_galPairsC2_group isFrame_stdFrame_two

/-! ### The group `G(A)` for the pairs `(x, α(x))` -/

/-- The group `{(x, α(x))}` contains a pair with the doubled real parts `ρ` and `1 - ρ`. -/
theorem exists_golden_mem_galPairs :
    ∃ x y : ℍˣ, (x, y) ∈ galPairs ∧ 2 * (x : ℍ).re = gr ∧ 2 * (y : ℍ).re = 1 - gr := by
  have hσ : σu ∈ cohenIK.map ιU := map_cohenIK ▸ σu_mem_cohenI
  obtain ⟨x, hx, hxσ⟩ := hσ
  have h1 : 2 * (ιU x : ℍ).re = gr := by rw [hxσ]; exact two_re_σu
  exact ⟨_, _, mem_galPairs_of hx, h1, two_re_gal h1⟩

theorem gr_ne_half : gr ≠ 1 / 2 := by
  have := gr_pos; intro h; have := gr_sq; rw [h] at this; norm_num at this

/-- Every abelian normal subgroup of `G(A)`, `A = {(x, α(x))}`, is central. -/
theorem le_center_of_isAbelianNormal_galPairs {N : Subgroup (ofPairs galPairs swap_mem_galPairs)}
    (hN : N.IsAbelianNormal) : N ≤ Subgroup.center _ := by
  have : Finite cohenI := Nat.finite_of_card_ne_zero (card_cohenI ▸ (by norm_num))
  intro x hx
  have hp : x.1.perm = 1 := by
    by_contra hp
    obtain ⟨u, v, huv, hu, hv⟩ := exists_golden_mem_galPairs
    have h := eq_conj_of_isAbelianNormal_ofPairs map_fst_galPairs cohenI_not_sq_comm hN hx hp
      (t := ![u, v]) huv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hre : (((x.1.entry 0 * v * (x.1.entry 0)⁻¹ : ℍˣ)) : ℍ).re = (v : ℍ).re := by
      rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
      exact re_conj _ _ (x.1.entry 0).ne_zero
    rcases h with h | h
    · have h1 := congrArg (fun q : ℍˣ => (q : ℍ).re) h
      simp only [hre] at h1
      exact gr_ne_half (by linarith)
    · have h1 := congrArg (fun q : ℍˣ => (q : ℍ).re) h
      simp only [Units.val_neg, Quaternion.re_neg, hre] at h1
      linarith
  have h0 := entry_eq_of_isAbelianNormal_ofPairs map_fst_galPairs cohenI_not_sq_comm hN hx hp 0
  have h1 := entry_eq_of_isAbelianNormal_ofPairs map_fst_galPairs cohenI_not_sq_comm hN hx hp 1
  have h01 : x.1.entry 0 = x.1.entry 1 := by
    have hx2 : (x.1.entry 0, x.1.entry 1) ∈ galPairs := x.2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hx2 ⊢
    · exact absurd (eq_one_of_mem_galPairs (by simpa using swap_mem_galPairs _ hx2))
        one_ne_neg_one_units.symm
    · exact absurd (eq_one_of_mem_galPairs hx2) one_ne_neg_one_units.symm
  refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext (MonomialMatrix.commute_iff.mpr
    ⟨by rw [hp]; exact Commute.one_right _, fun i => ?_⟩)
  have hi : ∀ j, x.1.entry j = x.1.entry 0 := fun j => by fin_cases j; exacts [rfl, h01.symm]
  rw [hi i, hi (g.1.perm i), hp, Equiv.Perm.one_apply]
  rcases h0 with h | h <;> simp [h]

/-! ### Elements of order `20` -/

/-- The powers of a unit quaternion `w` with `2 Re w = t`. -/
theorem pow_five_eq_of_two_re {w : ℍˣ} (hw : ‖(w : ℍ)‖ = 1) {t : ℝ} (ht : 2 * (w : ℍ).re = t) :
    (w : ℍ) ^ 5 = (t ^ 4 - 3 * t ^ 2 + 1) • (w : ℍ) - (t ^ 3 - 2 * t) • (1 : ℍ) := by
  have h2 : (w : ℍ) * w = t • (w : ℍ) - (1 : ℝ) • (1 : ℍ) := by
    have hn : Quaternion.normSq (w : ℍ) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hw, mul_one]
    rw [Quaternion.normSq_def'] at hn
    rw [← ht]
    ext
    · simp; linear_combination -hn
    · simp; ring
    · simp; ring
    · simp; ring
  have step : ∀ a b : ℝ, (a • (w : ℍ) - b • (1 : ℍ)) * w =
      (a * t - b) • (w : ℍ) - a • (1 : ℍ) := fun a b => by
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, h2, one_mul, smul_sub, smul_smul, smul_smul,
      mul_one, sub_smul]
    abel
  have h1 : (w : ℍ) ^ 5 = ((w : ℍ) * w) * w * w * w := by noncomm_ring
  rw [h1, h2, step, step, step]
  congr 1 <;> congr 1 <;> ring

/-- A unit quaternion `x` with `2 Re x = ρ` satisfies `x⁵ = -1`. -/
theorem pow_five_eq_neg_one {x : ℍˣ} (hx : ‖(x : ℍ)‖ = 1) (h : 2 * (x : ℍ).re = gr) :
    x ^ 5 = -1 := by
  have h1 := pow_five_eq_of_two_re hx h
  have h2 := gr_sq
  rw [show gr ^ 4 - 3 * gr ^ 2 + 1 = 0 by linear_combination (gr ^ 2 + gr - 1) * h2,
    show gr ^ 3 - 2 * gr = 1 by linear_combination (gr + 1) * h2, zero_smul, one_smul,
    zero_sub] at h1
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, h1, Units.val_neg, Units.val_one]

/-- The even powers of an element of `G(A)` exchanging the two positions. -/
theorem pow_two_mul_eq_one_iff {A : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    {g : ofPairs A hA} (hg : g.1.perm 0 = 1) (hg' : g.1.perm 1 = 0) (k : ℕ) :
    g ^ (2 * k) = 1 ↔ (g.1.entry 0 * g.1.entry 1) ^ k = 1 := by
  have hp : (g ^ 2).1.perm = 1 := by
    rw [pow_two]
    refine Equiv.ext fun j => ?_
    change g.1.perm (g.1.perm j) = j
    fin_cases j
    · exact (congrArg _ hg).trans hg'
    · exact (congrArg _ hg').trans hg
  have h0 : (g ^ 2).1.entry 0 = g.1.entry 0 * g.1.entry 1 := by
    rw [pow_two]
    change g.1.entry 0 * g.1.entry (g.1.perm 0) = _
    rw [hg]
  have h1 : (g ^ 2).1.entry 1 = g.1.entry 1 * g.1.entry 0 := by
    rw [pow_two]
    change g.1.entry 1 * g.1.entry (g.1.perm 1) = _
    rw [hg']
  obtain ⟨e1, e2⟩ := pow_of_perm_eq_one hp k
  rw [pow_mul]
  constructor
  · intro h
    have h2 := e2 0
    rw [← Subgroup.coe_pow, h, h0] at h2
    exact h2.symm
  · intro h
    refine Subtype.ext (ext' e1 fun j => ?_)
    change ((g ^ 2).1 ^ k).entry j = 1
    rw [e2]
    fin_cases j
    · exact (congrArg (· ^ k) h0).trans h
    · refine (congrArg (· ^ k) h1).trans ?_
      have h3 : g.1.entry 1 * g.1.entry 0 =
          (g.1.entry 0)⁻¹ * (g.1.entry 0 * g.1.entry 1) * (g.1.entry 0)⁻¹⁻¹ := by group
      change (g.1.entry 1 * g.1.entry 0) ^ k = 1
      rw [h3, conj_pow, h, mul_one, mul_inv_cancel]

/-- `G(A)` for `A = {(x, ±x) : x ∈ I}` contains an element of order `20`. -/
theorem exists_order_twenty_signedGraphK :
    ∃ g : ofPairs (sporadicPairs 4) (swap_mem_sporadicPairs 4),
      g ^ 20 = 1 ∧ g ^ 10 ≠ 1 ∧ g ^ 4 ≠ 1 := by
  have : Finite cohenI := finite_sporadicProj 4
  have h5 := pow_five_eq_neg_one (norm_eq_one_of_finite σu_mem_cohenI) two_re_σu
  have hmem : (⟨Equiv.swap 0 1, ![σu, -σu]⟩ : MonomialMatrix (Fin 2) ℍˣ) ∈
      ofPairs (sporadicPairs 4) (swap_mem_sporadicPairs 4) :=
    ⟨σu_mem_cohenI, Or.inr (by simp)⟩
  have key := pow_two_mul_eq_one_iff (g := (⟨_, hmem⟩ : ofPairs (sporadicPairs 4) _))
    (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
  have hent : ∀ k, (σu * -σu) ^ k = (-(σu ^ 2)) ^ k := fun k => by rw [mul_neg, ← pow_two]
  refine ⟨⟨_, hmem⟩, (key 10).mpr ?_, fun h => ?_, fun h => ?_⟩
  · refine (hent 10).trans ?_
    rw [Even.neg_pow (by decide), ← pow_mul, show 2 * 10 = 5 * 4 by rfl, pow_mul, h5]
    exact Even.neg_one_pow (by decide)
  · have h1 := (hent 5).symm.trans ((key 5).mp h)
    rw [Odd.neg_pow (by decide), ← pow_mul, show 2 * 5 = 5 * 2 by rfl, pow_mul, h5] at h1
    exact one_ne_neg_one_units (by simpa using h1.symm)
  · have h1 := (hent 2).symm.trans ((key 2).mp h)
    rw [neg_sq, ← pow_mul] at h1
    have h2 : σu = -1 := by rw [← h5, pow_succ, show σu ^ 4 = 1 from h1, one_mul]
    have h3 := two_re_σu
    rw [h2] at h3
    have := gr_pos
    norm_num at h3
    linarith

/-- An element of `galPairsC2` has the form `(x, ±α(x))`. -/
theorem exists_of_mem_galPairsC2 {u v : ℍˣ} (h : (u, v) ∈ galPairsC2) :
    ∃ x ∈ cohenIK, u = ιU x ∧ (v = ιU (gU x) ∨ v = -ιU (gU x)) := by
  rcases h with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
  · simp only [graphI, MonoidHom.prod_apply, MonoidHom.comp_apply, Prod.mk.injEq] at h
    exact ⟨x, hx, h.1.symm, Or.inl h.2.symm⟩
  · simp only [graphI, MonoidHom.prod_apply, MonoidHom.comp_apply, Prod.mk.injEq] at h
    exact ⟨x, hx, h.1.symm, Or.inr (by rw [h.2, neg_neg])⟩

open scoped QuadraticAlgebra in
/-- The real part of `x α(x)` is rational. -/
theorem exists_rat_re_mul_gU (x : ℍ[GoldenField]ˣ) :
    ∃ r : ℚ, ((ιU x * ιU (gU x) : ℍˣ) : ℍ).re = r := by
  set z : GoldenField := ((x * gU x : ℍ[GoldenField]ˣ) : ℍ[GoldenField]).re with hz
  have h1 : ((ιU x * ιU (gU x) : ℍˣ) : ℍ).re = ιK z := by
    rw [← map_mul]; simp [ιU, hz]
  have h2 : star z = z := by
    have h3 : star z = ((gU (x * gU x) : ℍ[GoldenField]ˣ) : ℍ[GoldenField]).re := by
      simp [hz, gU, galTw]
      ring
    rw [h3, map_mul, gU_gU, hz, Units.val_mul, Units.val_mul, Quaternion.re_mul,
      Quaternion.re_mul]
    ring
  have h4 : z.im = 0 := by
    have h5 := congrArg QuadraticAlgebra.im h2
    rw [QuadraticAlgebra.im_star] at h5
    linarith
  exact ⟨z.re, by rw [h1, ιK_apply, h4]; simp⟩

/-- `G(A)` for `A = {(x, ±α(x)) : x ∈ I}` contains no element of order `20`. -/
theorem not_exists_order_twenty_galPairsC2 :
    ¬ ∃ g : ofPairs (sporadicPairs 5) (swap_mem_sporadicPairs 5),
      g ^ 20 = 1 ∧ g ^ 10 ≠ 1 ∧ g ^ 4 ≠ 1 := by
  have := finite_sporadicProj 5
  rintro ⟨g, h20, h10, h4⟩
  obtain ⟨x, hx, hu, hv⟩ := exists_of_mem_galPairsC2 (show (g.1.entry 0, g.1.entry 1) ∈ galPairsC2
    from g.2)
  rcases fin_two_cases g.1.perm with ⟨hp, -, -⟩ | ⟨-, hp0, hp1⟩
  · -- diagonal elements
    have key : ∀ e, Even e → (ιU x) ^ e = 1 → g ^ e = 1 := fun e he h => by
      have hxe : x ^ e = 1 := ιU_injective (by rw [map_pow, h, map_one])
      have hy : (ιU (gU x)) ^ e = 1 := by rw [← map_pow, ← map_pow, hxe, map_one, map_one]
      obtain ⟨h1, h2⟩ := pow_of_perm_eq_one hp e
      refine Subtype.ext (ext' h1 fun i => ?_)
      change (g.1 ^ e).entry i = 1
      rw [h2]
      fin_cases i
      · exact (congrArg (· ^ e) hu).trans h
      · rcases hv with hv | hv
        · exact (congrArg (· ^ e) hv).trans hy
        · exact (congrArg (· ^ e) hv).trans ((he.neg_pow _).trans hy)
    have hxI : ιU x ∈ cohenI := map_cohenIK ▸ ⟨x, hx, rfl⟩
    rcases pow_of_mem_cohenI hxI with h | h | h
    · exact h4 (key 4 (by decide) h)
    · have h6 := pow_gcd_eq_one.mpr ⟨key 6 (by decide) h, h20⟩
      rw [show Nat.gcd 6 20 = 2 by rfl] at h6
      exact h4 (by rw [show 4 = 2 * 2 by rfl, pow_mul, h6, one_pow])
    · exact h10 (key 10 (by decide) h)
  · -- elements exchanging the two positions
    have key := pow_two_mul_eq_one_iff hp0 hp1
    set w := g.1.entry 0 * g.1.entry 1 with hw
    have hw1 : ‖(w : ℍ)‖ = 1 := by
      have hn := fun i => norm_eq_one_of_finite
        (entry_mem_of_mem_ofPairs (map_fst_sporadicPairs 5) g i)
      rw [hw, Units.val_mul, norm_mul, hn, hn, one_mul]
    have hw5 : w ^ 5 = -1 := by
      have h1 : (w ^ 5) ^ 2 = 1 := by rw [← pow_mul]; exact (key 10).mp h20
      exact (eq_one_or_neg_one_of_sq h1).resolve_left fun h => h10 ((key 5).mpr h)
    have hw2 : w ^ 2 ≠ 1 := fun h => h4 ((key 2).mpr h)
    obtain ⟨r, hr⟩ : ∃ r : ℚ, 2 * (w : ℍ).re = r := by
      obtain ⟨r, hr⟩ := exists_rat_re_mul_gU x
      rcases hv with hv | hv
      · exact ⟨2 * r, by rw [hw, hu, hv, hr]; push_cast; ring⟩
      · exact ⟨-(2 * r), by
          rw [hw, hu, hv, mul_neg, Units.val_neg, Quaternion.re_neg, hr]; push_cast; ring⟩
    have h5 := pow_five_eq_of_two_re hw1 hr
    rw [← Units.val_pow_eq_pow_val, hw5, Units.val_neg, Units.val_one] at h5
    have hc : ((r : ℝ) ^ 4 - 3 * (r : ℝ) ^ 2 + 1) = 0 := by
      by_contra hc
      have hI := congrArg (fun q : ℍ => q.imI) h5
      have hJ := congrArg (fun q : ℍ => q.imJ) h5
      have hK := congrArg (fun q : ℍ => q.imK) h5
      simp [hc] at hI hJ hK
      have hn : Quaternion.normSq (w : ℍ) = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hw1, mul_one]
      rw [Quaternion.normSq_def', hI, hJ, hK] at hn
      refine hw2 (Units.ext ?_)
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      rcases eq_one_or_neg_of_re hw1 (mul_self_eq_one_iff.mp (by linarith)) with h | h <;>
        rw [h] <;> simp
    have hc' : r ^ 4 - 3 * r ^ 2 + 1 = 0 := by exact_mod_cast hc
    refine five_mul_sq_ne (x := (2 * r ^ 2 - 3) / 5) (n := 1) ?_ one_pos (by norm_num)
    push_cast
    linear_combination (4 / 5 : ℚ) * hc'

/-- **Isomorphic groups among the six sporadic groups are equal.** -/
theorem sporadicPairs_eq_of_mulEquiv {i j : Fin 6}
    (φ : ofPairs (sporadicPairs i) (swap_mem_sporadicPairs i) ≃*
      ofPairs (sporadicPairs j) (swap_mem_sporadicPairs j)) : i = j := by
  have h := Nat.card_congr φ.toEquiv
  rw [card_ofPairs_sporadicPairs, card_ofPairs_sporadicPairs] at h
  have hdec : ∀ i j : Fin 6, sporadicCard i = sporadicCard j →
      i = j ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by decide
  rcases hdec i j h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · obtain ⟨g, h1, h2, h3⟩ := exists_order_twenty_signedGraphK
    refine absurd ⟨φ g, ?_, ?_, ?_⟩ not_exists_order_twenty_galPairsC2
    · rw [← map_pow, h1, map_one]
    · rwa [← map_pow, ne_eq, map_eq_one_iff φ φ.injective]
    · rwa [← map_pow, ne_eq, map_eq_one_iff φ φ.injective]
  · obtain ⟨g, h1, h2, h3⟩ := exists_order_twenty_signedGraphK
    refine absurd ⟨φ.symm g, ?_, ?_, ?_⟩ not_exists_order_twenty_galPairsC2
    · rw [← map_pow, h1, map_one]
    · rwa [← map_pow, ne_eq, map_eq_one_iff φ.symm φ.symm.injective]
    · rwa [← map_pow, ne_eq, map_eq_one_iff φ.symm φ.symm.injective]

end SymplecticReflectionGroup
