/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyOrders
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyDicyclic

/-!
# Invariants of the sporadic groups of rank two

The five sporadic groups `G(T, C₂, c_{o₀})`, `G(O, C₂, 1)`, `G(I, 1, α)`, `G(I, C₂, 1)` and
`G(I, C₂, α)` have `H ⊆ {±1}`. Their orders are `96, 192, 240, 480, 480`, and the product of two
of their reflections has order dividing `4` or an element order of `T`, `O` or `I`.

These invariants serve the non-conjugacy of the groups of rank two
(`SymplecticReflectionGroup.isCohenPM_eq_of_conj`) in the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`). The arguments are our own.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

theorem one_ne_neg_one_units : (1 : ℍˣ) ≠ -1 := fun h => by
  have := congrArg (fun q : ℍˣ => (q : ℍ).re) h
  norm_num at this

theorem card_eq_two_of_pm {H : Subgroup ℍˣ} (hH : ∀ h, h ∈ H ↔ h = 1 ∨ h = -1) :
    Nat.card H = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨1, (hH 1).2 (Or.inl rfl)⟩, ⟨-1, (hH _).2 (Or.inr rfl)⟩,
    fun h => one_ne_neg_one_units (congrArg Subtype.val h), ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.mk.injEq]
  exact (hH x).1 hx

theorem pm_signedGraph (h : ℍˣ) : (h, 1) ∈ signedGraph o₀u ↔ h = 1 ∨ h = -1 := by
  rw [← mem_cyclicQ_two_iff_signedGraph, mem_cyclicQ_two_iff]

theorem pm_signedGraphK {K : Subgroup ℍˣ} (hK : (-1 : ℍˣ) ∈ K) (h : ℍˣ) :
    (h, 1) ∈ signedGraphK K 1 ↔ h = 1 ∨ h = -1 := by
  constructor
  · rintro ⟨-, hh | hh⟩
    · left; simpa using hh.symm
    · right
      have : (1 : ℍˣ) = -h := by simpa using hh
      rw [← neg_neg h, ← this]
  · rintro (rfl | rfl)
    · exact ⟨K.one_mem, Or.inl (by simp)⟩
    · exact ⟨hK, Or.inr (by simp)⟩

theorem pm_galPairs (h : ℍˣ) : (h, 1) ∈ galPairs ↔ h = 1 := by
  refine ⟨eq_one_of_mem_galPairs, ?_⟩
  rintro rfl
  exact galPairs.one_mem

theorem pm_galPairsC2 (h : ℍˣ) : (h, 1) ∈ galPairsC2 ↔ h = 1 ∨ h = -1 := by
  constructor
  · rintro (hh | hh)
    · exact Or.inl (eq_one_of_mem_galPairs hh)
    · right
      have := eq_one_of_mem_galPairs (by simpa using neg_mem_galPairs hh)
      rw [← neg_neg h, this]
  · rintro (rfl | rfl)
    · exact Or.inl galPairs.one_mem
    · exact Or.inr (by simpa using neg_one_mem_galPairs)

theorem cohenI_bound {x : ℍˣ} (hx : x ∈ cohenI) : ∃ e ∈ ({4, 6, 10} : Set ℕ), x ^ e = 1 := by
  rcases pow_of_mem_cohenI hx with h | h | h
  · exact ⟨4, by simp, h⟩
  · exact ⟨6, by simp, h⟩
  · exact ⟨10, by simp, h⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
include hfr

/-! ### Orders -/

section Orders

variable [FiniteDimensional ℂ V]

theorem card_pairGroup_pm {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K : Subgroup ℍˣ} [Finite K] (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K)
    (hH : ∀ h, (h, 1) ∈ A ↔ h = 1 ∨ h = -1) :
    Nat.card (pairGroup J e₁ e₂ A hA) = 4 * Nat.card K := by
  obtain ⟨-, hc⟩ := card_pairGroup hfr hA hfst (H := A.comap (MonoidHom.inl ℍˣ ℍˣ))
    (fun _ => Iff.rfl)
  rw [hc, card_eq_two_of_pm (H := A.comap (MonoidHom.inl ℍˣ ℍˣ)) hH]
  ring

theorem card_signedGraph_group :
    Nat.card (pairGroup J e₁ e₂ (signedGraph o₀u) (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq))
      = 96 := by
  rw [card_pairGroup_pm hfr _ (map_fst_signedGraph _) pm_signedGraph, card_cohenT]

theorem card_signedGraphK_cohenO_group :
    Nat.card (pairGroup J e₁ e₂ (signedGraphK cohenO 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenO)) = 192 := by
  rw [card_pairGroup_pm hfr _ (map_fst_signedGraphK _ _) (pm_signedGraphK neg_one_mem_cohenO),
    card_cohenO]

theorem card_signedGraphK_cohenI_group :
    Nat.card (pairGroup J e₁ e₂ (signedGraphK cohenI 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenI)) = 480 := by
  rw [card_pairGroup_pm hfr _ (map_fst_signedGraphK _ _) (pm_signedGraphK neg_one_mem_cohenI),
    card_cohenI]

theorem card_galPairsC2_group :
    Nat.card (pairGroup J e₁ e₂ galPairsC2 swap_mem_galPairsC2) = 480 := by
  rw [card_pairGroup_pm hfr _ map_fst_galPairsC2 pm_galPairsC2, card_cohenI]

theorem card_galPairs_group :
    Nat.card (pairGroup J e₁ e₂ galPairs swap_mem_galPairs) = 240 := by
  obtain ⟨-, hc⟩ := card_pairGroup hfr swap_mem_galPairs map_fst_galPairs (H := ⊥)
    (fun h => by rw [Subgroup.mem_bot, pm_galPairs])
  rw [hc, card_cohenI, Subgroup.card_bot]

end Orders

/-! ### Products of two reflections -/

section Bounds

variable [FiniteDimensional ℂ V]

theorem reflProdBound_of_fst {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K : Subgroup ℍˣ} (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) {E : Set ℕ} (h4 : 4 ∈ E)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1) (hK : ∀ x ∈ K, ∃ e ∈ E, x ^ e = 1) :
    ReflProdBound (pairGroup J e₁ e₂ A hA) E := by
  have hmem : ∀ p ∈ A, p.1 ∈ K := fun p hp => hfst ▸ ⟨p, hp, rfl⟩
  exact reflProdBound_pairGroup hfr hA h4 hH fun x₁ x₂ h₁ h₂ =>
    hK _ (K.mul_mem (K.inv_mem (hmem _ h₂)) (hmem _ h₁))

theorem reflProdBound_signedGraph :
    ReflProdBound (pairGroup J e₁ e₂ (signedGraph o₀u) (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq))
      {4, 6} :=
  reflProdBound_of_fst hfr _ (map_fst_signedGraph _) (by simp) (fun h => (pm_signedGraph h).1)
    fun x hx => (pow_of_mem_cohenT hx).elim (fun h => ⟨4, by simp, h⟩) (fun h => ⟨6, by simp, h⟩)

theorem reflProdBound_signedGraphK_cohenO :
    ReflProdBound (pairGroup J e₁ e₂ (signedGraphK cohenO 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenO)) {4, 6, 8} :=
  reflProdBound_of_fst hfr _ (map_fst_signedGraphK _ _) (by simp)
    (fun h => (pm_signedGraphK neg_one_mem_cohenO h).1) fun x hx => by
      rcases pow_of_mem_cohenO hx with h | h | h
      · exact ⟨4, by simp, h⟩
      · exact ⟨6, by simp, h⟩
      · exact ⟨8, by simp, h⟩

theorem reflProdBound_galPairs :
    ReflProdBound (pairGroup J e₁ e₂ galPairs swap_mem_galPairs) {4, 6, 10} :=
  reflProdBound_of_fst hfr _ map_fst_galPairs (by simp)
    (fun h hh => Or.inl ((pm_galPairs h).1 hh)) fun _ hx => cohenI_bound hx

theorem reflProdBound_signedGraphK_cohenI :
    ReflProdBound (pairGroup J e₁ e₂ (signedGraphK cohenI 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenI)) {4, 6, 10} :=
  reflProdBound_of_fst hfr _ (map_fst_signedGraphK _ _) (by simp)
    (fun h => (pm_signedGraphK neg_one_mem_cohenI h).1) fun _ hx => cohenI_bound hx

theorem reflProdBound_galPairsC2 :
    ReflProdBound (pairGroup J e₁ e₂ galPairsC2 swap_mem_galPairsC2) {4, 6, 10} :=
  reflProdBound_of_fst hfr _ map_fst_galPairsC2 (by simp) (fun h => (pm_galPairsC2 h).1)
    fun _ hx => cohenI_bound hx

end Bounds

/-! ### Elements of order `15` -/

section Fifteen

theorem pow_eq_one_of_apply_diag {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) {x : ℍˣ}
    (h1 : g e₁ = J.qsmul (x : ℍ) e₁) {n : ℕ} (hg : g ^ n = 1) : x ^ n = 1 := by
  have h := pow_apply_of_apply hgJ h1 n
  rw [hg] at h
  have : ((x : ℍ)) ^ n = 1 := hfr.qsmul_left_injective (i := 0) (by simpa [J.one_qsmul] using h.symm)
  exact Units.ext (by simpa using this)

/-- An element `(x, y)` of `A` with `x` of order `15` and `y¹⁵ = 1` gives an element of order `15`
of `G(A)`. -/
theorem hasOrderFifteen_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfin : ∀ p ∈ A, IsOfFinOrder p) {p : ℍˣ × ℍˣ} (hp : p ∈ A) (h15 : p.1 ^ 15 = 1)
    (h15' : p.2 ^ 15 = 1) (h5 : p.1 ^ 5 ≠ 1) (h3 : p.1 ^ 3 ≠ 1) :
    HasOrderFifteen (pairGroup J e₁ e₂ A hA) := by
  obtain ⟨g, hg, h1, h2⟩ := exists_diag_mem hfr hA hfin hp
  refine ⟨g, hg, pow_eq_one_of_diag hfr hg.1 h1 h2 (val_pow_eq_one h15) (val_pow_eq_one h15'),
    fun h => h5 (pow_eq_one_of_apply_diag hfr hg.1 h1 h),
    fun h => h3 (pow_eq_one_of_apply_diag hfr hg.1 h1 h)⟩

/-- `G_{15}(3, 5, 15)` contains the element `diag(ω⁸, ω²)` of order `15`. -/
theorem hasOrderFifteen_dicPairs [FiniteDimensional ℂ V] :
    HasOrderFifteen (pairGroup J e₁ e₂ (dicPairs 15 3 5 15) (swap_mem_dicPairs 15 3 5 15)) := by
  have hm : 0 < 15 := by norm_num
  have := finite_dicyclicQ hm
  have hF : (ωD 15 ^ 5, ωD 15 ^ 5) ∈ dicPairs 15 3 5 15 := by
    have := dicGens_mem_F (m := 15) (a := 3) (b := 5) (r := 15) hm (one_mem (cyclicQ (2 * 15)))
    rwa [one_mul] at this
  have hp := (dicPairs 15 3 5 15).mul_mem (dicGens_mem₁ (m := 15) (a := 3) (b := 5) (r := 15)
    (l := kD)) hF
  have he : ∀ n : ℕ, ωD 15 ^ n = 1 ↔ 30 ∣ n := fun n => ωD_pow_eq_one_iff hm n
  have h2 : (ωD 15 ^ 3)⁻¹ * ωD 15 ^ 5 = ωD 15 ^ 2 := by
    rw [show 5 = 3 + 2 by rfl, pow_add, inv_mul_cancel_left]
  refine hasOrderFifteen_pairGroup hfr _ (isOfFinOrder_of_fst (swap_mem_dicPairs 15 3 5 15)
    (map_fst_dicPairs hm (by norm_num))) hp ?_ ?_ ?_ ?_ <;>
    simp only [Prod.fst_mul, Prod.snd_mul, h2, ← pow_add, ← pow_mul, Ne, he] <;> norm_num

/-- If the second coordinate of every `(x, y) ∈ A` has the same order as the first, and all
first coordinates have order dividing `4`, `6` or `10`, then `G(A)` has no element of order
`15`. -/
theorem not_hasOrderFifteen_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hgraph : ∀ p ∈ A, ∀ n : ℕ, p.1 ^ n = 1 → p.2 ^ n = 1)
    (hK : ∀ p ∈ A, p.1 ^ 4 = 1 ∨ p.1 ^ 6 = 1 ∨ p.1 ^ 10 = 1) :
    ¬ HasOrderFifteen (pairGroup J e₁ e₂ A hA) := by
  rintro ⟨g, ⟨hgJ, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, h15, h5, h3⟩
  · have hx := pow_eq_one_of_apply_diag hfr hgJ h1 h15
    have key : p.1 ^ 3 = 1 ∨ p.1 ^ 5 = 1 := by
      rcases hK p hp with h | h | h
      · have := pow_gcd_eq_one.mpr ⟨hx, h⟩
        norm_num at this
        exact Or.inl (by rw [this, one_pow])
      · have := pow_gcd_eq_one.mpr ⟨hx, h⟩
        norm_num at this
        exact Or.inl this
      · have := pow_gcd_eq_one.mpr ⟨hx, h⟩
        norm_num at this
        exact Or.inr this
    rcases key with k | k
    · exact h3 (pow_eq_one_of_diag hfr hgJ h1 h2 (val_pow_eq_one k)
        (val_pow_eq_one (hgraph p hp 3 k)))
    · exact h5 (pow_eq_one_of_diag hfr hgJ h1 h2 (val_pow_eq_one k)
        (val_pow_eq_one (hgraph p hp 5 k)))
  · have k2 : (g ^ 2) e₁ = J.qsmul ((p.2 : ℍ) * p.1) e₁ := by
      rw [pow_two]; change g (g e₁) = _; rw [h1, J.map_qsmul g hgJ, h2, ← J.mul_qsmul]
    have k16 := pow_apply_of_apply (comm_pow hgJ 2) k2 8
    rw [← pow_mul, show 2 * 8 = 15 + 1 by rfl, pow_succ, h15, one_mul, h1] at k16
    have := (coeffs_eq hfr (u := 0) (v := (p.2 : ℍ)) (u' := ((p.2 : ℍ) * p.1) ^ 8) (v' := 0)
      (by simpa [J.zero_qsmul] using k16)).2
    exact p.2.ne_zero this

theorem not_hasOrderFifteen_galPairs :
    ¬ HasOrderFifteen (pairGroup J e₁ e₂ galPairs swap_mem_galPairs) := by
  refine not_hasOrderFifteen_pairGroup hfr _ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩ n hn
    simp only [graphI, MonoidHom.prod_apply, MonoidHom.comp_apply] at hn ⊢
    rw [← map_pow] at hn
    rw [← map_pow, ← map_pow]
    have : x ^ n = 1 := ιU_injective (by rw [hn, map_one])
    rw [this, map_one, map_one]
  · intro p hp
    exact pow_of_mem_cohenI (map_fst_galPairs ▸ ⟨p, hp, rfl⟩)

end Fifteen

/-! ### Elements with `g + g⁻¹ = ρ` -/

section ScalarSum

omit hfr in
theorem inv_apply_of_apply {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) {v w : V} {q : ℍˣ}
    (h : g v = J.qsmul (q : ℍ) w) : g⁻¹ w = J.qsmul ((q⁻¹ : ℍˣ) : ℍ) v := by
  have : g (J.qsmul ((q⁻¹ : ℍˣ) : ℍ) v) = w := by
    rw [J.map_qsmul g hgJ, h, ← J.mul_qsmul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      J.one_qsmul]
  rw [← this]
  exact g.symm_apply_apply _

omit hfr in
theorem val_add_val_inv (q : ℍˣ) (hq : ‖(q : ℍ)‖ = 1) :
    (q : ℍ) + ((q⁻¹ : ℍˣ) : ℍ) = ((2 * (q : ℍ).re : ℝ) : ℍ) := by
  have hinv : ((q⁻¹ : ℍˣ) : ℍ) = star (q : ℍ) := by
    rw [Units.val_inv_eq_inv_val, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hq]
    simp
  rw [hinv]
  ext <;> simp; ring

omit hfr in
theorem real_qsmul (c : ℝ) (v : V) : J.qsmul (c : ℍ) v = (c : ℂ) • v := by
  rw [show ((c : ℝ) : ℍ) = (((c : ℂ)) : ℍ) by ext <;> simp, J.coe_qsmul]

/-- A diagonal element `diag(x, y)` of `G(A)` with `2 Re x = 2 Re y = c` satisfies
`g + g⁻¹ = c`. -/
theorem hasScalarSum_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfin : ∀ p ∈ A, IsOfFinOrder p) {p : ℍˣ × ℍˣ} (hp : p ∈ A) (hn₁ : ‖(p.1 : ℍ)‖ = 1)
    (hn₂ : ‖(p.2 : ℍ)‖ = 1) {c : ℝ} (h₁ : 2 * (p.1 : ℍ).re = c) (h₂ : 2 * (p.2 : ℍ).re = c) :
    HasScalarSum (pairGroup J e₁ e₂ A hA) (c : ℂ) := by
  obtain ⟨g, hg, k1, k2⟩ := exists_diag_mem hfr hA hfin hp
  have hgJ := hg.1
  have hiJ : ∀ x, J (g⁻¹ x) = g⁻¹ (J x) := fun x => by
    change J (g.symm x) = g.symm (J x)
    apply g.injective
    rw [← hgJ, g.apply_symm_apply, g.apply_symm_apply]
  refine ⟨g, hg, fun v => ?_⟩
  let L : V →ₗ[ℂ] V := g.toLinearEquiv.toLinearMap + (g⁻¹ : V ≃ₗᵢ[ℂ] V).toLinearEquiv.toLinearMap
  let M : V →ₗ[ℂ] V := (c : ℂ) • LinearMap.id
  have hL : ∀ x, J (L x) = L (J x) := fun x => by
    simp only [L, LinearMap.add_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      J.map_add, hgJ, hiJ]
  have hM : ∀ x, J (M x) = M (J x) := fun x => by
    simp only [M, LinearMap.smul_apply, LinearMap.id_apply, J.map_smul, Complex.conj_ofReal]
  have hLM : ∀ i, L (![e₁, e₂] i) = M (![e₁, e₂] i) := fun i => by
    fin_cases i
    · simp only [L, M, LinearMap.add_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.smul_apply, LinearMap.id_apply]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [k1, inv_apply_of_apply hgJ k1, ← J.add_qsmul, val_add_val_inv _ hn₁, h₁, real_qsmul]
    · simp only [L, M, LinearMap.add_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.smul_apply, LinearMap.id_apply]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [k2, inv_apply_of_apply hgJ k2, ← J.add_qsmul, val_add_val_inv _ hn₂, h₂, real_qsmul]
  exact hfr.ext_of_comm hL hM hLM v

/-- **`G(I, C₂, 1)` contains `diag(σ, σ)` with `σ + σ⁻¹ = ρ`.** -/
theorem hasScalarSum_signedGraphK_cohenI [FiniteDimensional ℂ V] :
    HasScalarSum (pairGroup J e₁ e₂ (signedGraphK cohenI 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenI)) (gr : ℂ) := by
  have hσ : (σu, σu) ∈ signedGraphK cohenI 1 := ⟨σu_mem_cohenI, Or.inl (by simp)⟩
  exact hasScalarSum_pairGroup hfr _ (isOfFinOrder_of_fst (swap_mem_signedGraphK_one neg_one_mem_cohenI)
    (map_fst_signedGraphK _ _)) hσ
    (norm_eq_one_of_finite σu_mem_cohenI) (norm_eq_one_of_finite σu_mem_cohenI) two_re_σu
    two_re_σu

omit hfr in
open scoped QuadraticAlgebra in
/-- If `2 Re x = ρ` for `x ∈ I`, then `2 Re α(x) = 1 - ρ`. -/
theorem two_re_gal {x : ℍ[GoldenField]ˣ} (h : 2 * (ιU x : ℍ).re = gr) :
    2 * (ιU (gU x) : ℍ).re = 1 - gr := by
  set B : GoldenField := 2 * (x : ℍ[GoldenField]).re
  have hB : ιK B = gr := by rw [← h]; simp [B, ιU]
  have hB' : B = ⟨0, 1⟩ := ιK_injective (by rw [hB, ιK_apply]; simp)
  have : 2 * (ιU (gU x) : ℍ).re = ιK (star B) := by simp [B, ιU, gU, galTw]
  rw [this, hB', QuadraticAlgebra.star_mk, ιK_apply]
  simp [sub_eq_add_neg]

theorem not_hasScalarSum_galPairsC2 [FiniteDimensional ℂ V] :
    ¬ HasScalarSum (pairGroup J e₁ e₂ galPairsC2 swap_mem_galPairsC2) (gr : ℂ) := by
  rintro ⟨g, ⟨hgJ, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, hc⟩
  · -- diagonal: `2 Re x = 2 Re y = ρ`, but `y = ±α(x)`
    have hre : ∀ (q : ℍˣ) (i : Fin 2), q ∈ cohenI →
        g (![e₁, e₂] i) = J.qsmul (q : ℍ) (![e₁, e₂] i) → 2 * (q : ℍ).re = gr := by
      intro q i hq hv
      have hsum := hc (![e₁, e₂] i)
      rw [hv, inv_apply_of_apply hgJ hv, ← J.add_qsmul,
        val_add_val_inv _ (norm_eq_one_of_finite hq), ← real_qsmul (J := J) gr] at hsum
      have := hfr.qsmul_left_injective (i := i) hsum
      exact_mod_cast congrArg (fun q : ℍ => q.re) this
    have hp1 : p.1 ∈ cohenI := map_fst_galPairsC2 ▸ ⟨p, hp, rfl⟩
    have hp2 : p.2 ∈ cohenI := map_fst_galPairsC2 ▸ ⟨p.swap, swap_mem_galPairsC2 _ hp, rfl⟩
    have r1 := hre p.1 0 hp1 (by simpa using h1)
    have r2 := hre p.2 1 hp2 (by simpa using h2)
    have hgr : gr ≠ 1 / 2 := by have := gr_pos; nlinarith [gr_sq]
    rcases hp with ⟨x, -, hx⟩ | ⟨x, -, hx⟩
    · simp only [graphI, MonoidHom.prod_apply, MonoidHom.comp_apply, Prod.ext_iff] at hx
      rw [← hx.1] at r1
      rw [← hx.2, two_re_gal r1] at r2
      exact hgr (by linarith)
    · simp only [graphI, MonoidHom.prod_apply, MonoidHom.comp_apply, Prod.ext_iff] at hx
      rw [← hx.1] at r1
      have := two_re_gal r1
      rw [hx.2] at this
      simp at this
      linarith
  · -- antidiagonal: `g e₁ + g⁻¹ e₁` lies in `ℍ e₂`
    have k := hc e₁
    rw [h1, inv_apply_of_apply hgJ h2, ← J.add_qsmul] at k
    have := (coeffs_eq hfr (u := 0) (v := (p.2 : ℍ) + ((p.1⁻¹ : ℍˣ) : ℍ)) (u' := (gr : ℍ))
      (v' := 0) (by simpa [J.zero_qsmul, real_qsmul] using k)).1
    have := congrArg (fun q : ℍ => q.re) this
    simp at this
    exact gr_pos.ne this

end ScalarSum

end SymplecticReflectionGroup
