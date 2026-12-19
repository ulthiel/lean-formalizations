/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.RootGroups
public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionIcosahedral

/-!
# The symplectic reflection group of the system `T`

The reflections in the roots of the system `T` of [Coh80, Table II] with respect to an orthonormal
frame of four vectors spanning `V` generate a symplectic reflection group whose roots contain `T`
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_tSet`). The finite set behind this is the
set of vectors `u · rv h`, `u · pvec h`, `u · ivec h` with `u, h ∈ I'`, which is stable under the
reflections by the explicit formulas of `SymplecticReflectionGroup.refl_rv_rv` and its companions.

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the group of the
system `T` exists. The construction is our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure Submodule
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### The quaternions of `I'` -/

/-- A quaternion that is an element of `I'`. -/
def IsIco (x : ℍ) : Prop := ∃ u ∈ icoT, (u : ℍ) = x

instance : Finite icoT := Nat.finite_of_card_ne_zero (by rw [card_icoT]; norm_num)

theorem IsIco.mul {x y : ℍ} (hx : IsIco x) (hy : IsIco y) : IsIco (x * y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u * v, icoT.mul_mem hu hv, Units.val_mul _ _⟩

theorem IsIco.normSq {x : ℍ} (hx : IsIco x) : normSq x = 1 := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hfin : IsOfFinOrder u :=
    icoT.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, hu⟩ : icoT))
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have h1 : Quaternion.normSq (u : ℍ) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
  exact (pow_eq_one_iff_of_nonneg Quaternion.normSq_nonneg hn.ne').mp h1

theorem IsIco.star {x : ℍ} (hx : IsIco x) : IsIco (star x) := by
  have hn := hx.normSq
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨u⁻¹, icoT.inv_mem hu, by rw [Units.val_inv_eq_inv_val, inv_eq_star_of_normSq hn]⟩

theorem isIco_conj {h : ℍˣ} (hh : h ∈ cohenI) : IsIco (qsj * h * star qsj) :=
  ⟨_, Subgroup.mem_map_of_mem _ hh, val_conj_sju h⟩

theorem isIco_neg_one : IsIco (-1) := by
  have := isIco_conj (neg_one_mem_of iu_mem_cohenI)
  rwa [Units.val_neg, Units.val_one, mul_neg_one, neg_mul, mul_star_self_eq_one
    normSq_qsj] at this

theorem IsIco.neg {x : ℍ} (hx : IsIco x) : IsIco (-x) := by
  have := isIco_neg_one.mul hx; rwa [neg_one_mul] at this

theorem isIco_qbasis (μ : Fin 4) : IsIco (qbasis μ) := by
  have hi : IsIco qI := by
    have := (isIco_conj iu_mem_cohenI).neg
    rw [conj_qsj, val_iu] at this
    convert this using 1; ext <;> simp [qI]
  have hk : IsIco qK := by
    have := (isIco_conj ju_mem_cohenI).neg
    rw [conj_qsj, val_ju] at this
    convert this using 1; ext <;> simp [qK]
  have hj : IsIco qJ := by
    have := (isIco_conj (cohenI.mul_mem iu_mem_cohenI ju_mem_cohenI)).neg
    rw [conj_qsj, Units.val_mul, val_iu, val_ju] at this
    convert this using 1; ext <;> simp [qJ]
  fin_cases μ
  · exact ⟨1, icoT.one_mem, rfl⟩
  · exact hi
  · exact hj
  · exact hk

/-! ### A finite part of `T` -/

/-- The vectors `u · rv h`, `u · pvec h`, `u · ivec h` with `u, h ∈ I'`. -/
def tFin : Set (Fin 4 → ℍ) :=
  {w | ∃ u h : ℍ, IsIco u ∧ IsIco h ∧
    (w = lsmul u (rv h) ∨ w = lsmul u (pvec h) ∨ w = lsmul u (ivec h))}

theorem finite_tFin : tFin.Finite := by
  have hI : {x : ℍ | IsIco x}.Finite := by
    have : {x : ℍ | IsIco x} = Set.range (fun u : icoT => ((u : ℍˣ) : ℍ)) := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩
    rw [this]; exact Set.finite_range _
  have := ((hI.prod hI).prod (Set.finite_univ (α := Fin 3))).image
    (fun p : (ℍ × ℍ) × Fin 3 => lsmul p.1.1 (![rv, pvec, ivec] p.2 p.1.2))
  refine this.subset ?_
  rintro w ⟨u, h, hu, hh, hw | hw | hw⟩
  · exact ⟨((u, h), 0), ⟨⟨hu, hh⟩, trivial⟩, hw.symm⟩
  · exact ⟨((u, h), 1), ⟨⟨hu, hh⟩, trivial⟩, hw.symm⟩
  · exact ⟨((u, h), 2), ⟨⟨hu, hh⟩, trivial⟩, hw.symm⟩

theorem tFin_subset : tFin ⊆ tSet := by
  rintro w ⟨u, h, hu, ⟨g, hg, rfl⟩, hw⟩
  exact ⟨u, hu.normSq, g, hg, hw⟩

theorem exists_lsmul_mem_tFin {w : Fin 4 → ℍ} (hw : w ∈ tSet) :
    ∃ q : ℍ, normSq q = 1 ∧ lsmul q w ∈ tFin := by
  obtain ⟨q, hq, h, hh, hw⟩ := hw
  have h1 : star q * q = 1 := by rw [star_mul_self, hq, coe_one]
  have hI : IsIco (h : ℍ) := ⟨h, hh, rfl⟩
  have one : IsIco 1 := ⟨1, icoT.one_mem, rfl⟩
  refine ⟨star q, by rw [normSq_star, hq], 1, h, one, hI, ?_⟩
  rcases hw with rfl | rfl | rfl <;> simp [lsmul_lsmul, h1]

theorem crefl_mem_tFin {a b : Fin 4 → ℍ} (ha : a ∈ tFin) (hb : b ∈ tFin) : crefl a b ∈ tFin := by
  obtain ⟨u, h, hu, hh, ha⟩ := ha
  obtain ⟨u', h', hu', hh', hb⟩ := hb
  have hn := hh.normSq
  have key : ∀ A B : Fin 4 → ℍ, a = lsmul u A → b = lsmul u' B →
      crefl a b = lsmul u' (crefl A B) := by
    rintro A B rfl rfl; rw [crefl_lsmul_left hu.normSq, crefl_lsmul_right]
  have hrv : ∀ c g, IsIco c → IsIco g → lsmul u' (lsmul c (rv g)) ∈ tFin := fun c g hc hg =>
    ⟨u' * c, g, hu'.mul hc, hg, Or.inl (lsmul_lsmul _ _ _)⟩
  have hp : ∀ c g, IsIco c → IsIco g → lsmul u' (lsmul c (pvec g)) ∈ tFin := fun c g hc hg =>
    ⟨u' * c, g, hu'.mul hc, hg, Or.inr (Or.inl (lsmul_lsmul _ _ _))⟩
  have hi : ∀ c g, IsIco c → IsIco g → lsmul u' (lsmul c (ivec g)) ∈ tFin := fun c g hc hg =>
    ⟨u' * c, g, hu'.mul hc, hg, Or.inr (Or.inr (lsmul_lsmul _ _ _))⟩
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [key _ _ ha hb]
  · rw [refl_rv_rv hn]; exact hrv _ _ isIco_neg_one ((hh.mul hh'.star).mul hh)
  · rw [refl_rv_pvec hn]; exact hi _ _ hh.neg (hh.mul hh')
  · rw [refl_rv_ivec hn]; exact hp _ _ hh.star.neg (hh.star.mul hh')
  · rw [refl_pvec_rv hn]; exact hi _ _ hh.star (hh'.mul hh)
  · rw [refl_pvec_pvec, sub_qdot_eq hn, ← lsmul_one (pvec _)]
    exact hp _ _ ⟨1, icoT.one_mem, rfl⟩ ((hh.mul hh'.star).mul hh).neg
  · rw [refl_pvec_ivec hn]; exact hrv _ _ hh (hh'.mul hh.star)
  · rw [refl_ivec_rv hn]; exact hp _ _ hh.star (hh'.star.mul hh)
  · rw [refl_ivec_pvec hn]; exact hrv _ _ hh (hh.mul hh'.star)
  · rw [refl_ivec_ivec, sub_qdot_eq hn, ← lsmul_one (ivec _)]
    exact hi _ _ ⟨1, icoT.one_mem, rfl⟩ ((hh.mul hh'.star).mul hh).neg

/-! ### The group -/

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {k : ℕ} {f : Fin k → V}

theorem norm_fcomb_sq (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
    (w : Fin k → ℍ) : ‖fcomb J f w‖ ^ 2 = ∑ i, normSq (w i) := by
  have h := qinner_fcomb_fcomb hf w w
  have e : ∑ i, w i * star (w i) = (((∑ i, Quaternion.normSq (w i)) : ℝ) : ℍ) := by
    rw [← Quaternion.algebraMap_def, map_sum]; exact Finset.sum_congr rfl fun i _ => Quaternion.self_mul_star (w i)
  rw [qinner_self, cinner, e] at h
  exact Quaternion.coe_injective h

theorem norm_fcomb_of_mem_tSet {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) {w : Fin 4 → ℍ} (hw : w ∈ tSet) :
    ‖fcomb J f w‖ = 1 := by
  have h2 : ‖fcomb J f w‖ ^ 2 = 1 := by
    rw [norm_fcomb_sq hf]
    obtain ⟨q, hq, h, hh, hw⟩ := hw
    have hn : normSq (h : ℍ) = 1 := IsIco.normSq ⟨h, hh, rfl⟩
    rcases hw with rfl | rfl | rfl <;>
      simp only [sum_normSq_lsmul, sum_normSq_rv, sum_normSq_pvec, sum_normSq_ivec, hq, hn,
        mul_one]
  nlinarith [norm_nonneg (fcomb J f w)]

variable [FiniteDimensional ℂ V]

/-- **The group of `T`.** Let `f` be an orthonormal frame of four vectors spanning `V`. The
reflections in the vectors with coordinates in the system `T` of [Coh80, Table II] generate a
symplectic reflection group, and these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_tSet {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' tSet)) ∧
      fcomb J f '' tSet ⊆ roots2 J (reflClosure J (fcomb J f '' tSet)) := by
  refine isSymplecticReflectionGroup_reflClosure (X₀ := fcomb J f '' tFin)
    (finite_tFin.image _) ?_ ?_ ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩; exact norm_fcomb_of_mem_tSet hf hw
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq, hmem⟩ := exists_lsmul_mem_tFin hw
    exact ⟨q, hq, by rw [qsmul_fcomb]; exact ⟨_, hmem, rfl⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨crefl a b, crefl_mem_tFin ha hb, ?_⟩
    show fcomb J f (fun i => b i - 2 * cinner a b * a i) = _
    rw [fcomb_sub, ← qsmul_fcomb, ← qinner_fcomb_fcomb hf]
    rfl
  · have one : IsIco 1 := ⟨1, icoT.one_mem, rfl⟩
    have hfμ : ∀ μ, f μ ∈ span ℂ (fcomb J f '' tFin) := fun μ => by
      refine Submodule.subset_span ⟨rv (qbasis μ), ⟨1, qbasis μ, one, isIco_qbasis μ,
        Or.inl (lsmul_one _).symm⟩, ?_⟩
      rw [rv_qb, fcomb_cbasis]
    have hJμ : ∀ μ, J (f μ) ∈ span ℂ (fcomb J f '' tFin) := fun μ => by
      refine Submodule.subset_span ⟨lsmul (qbasis 2) (rv (qbasis μ)), ⟨qbasis 2, qbasis μ,
        isIco_qbasis 2, isIco_qbasis μ, Or.inl rfl⟩, ?_⟩
      rw [map_eq_qsmul, show lsmul (qbasis 2) (rv (qbasis μ)) =
        fun i => qbasis 2 * rv (qbasis μ) i from rfl, ← qsmul_fcomb, rv_qb, fcomb_cbasis]
      rfl
    refine eq_top_iff.mpr fun v _ => ?_
    rw [← hspan v, fproj, fcomb]
    refine Submodule.sum_mem _ fun μ _ => ?_
    rw [qsmul_def]
    exact add_mem (smul_mem _ _ (hfμ μ)) (smul_mem _ _ (hJμ μ))

/-- The vectors with coordinates in `T` generate a symplectically irreducible group. -/
theorem isSymplecticallyIrreducible_tSet {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    IsSymplecticallyIrreducible J
      (UnitaryGroup.linMaps (reflClosure J (fcomb J f '' tSet) : Set (V ≃ₗᵢ[ℂ] V))) := by
  have one : IsIco 1 := ⟨1, icoT.one_mem, rfl⟩
  refine isSymplecticallyIrreducible_reflClosure (fun a ⟨w, hw, h⟩ => h ▸
    norm_fcomb_of_mem_tSet hf hw) hspan (fun μ => ⟨rv (qbasis μ), tFin_subset ⟨1, qbasis μ, one,
      isIco_qbasis μ, Or.inl (lsmul_one _).symm⟩, by rw [rv_qb, fcomb_cbasis]⟩)
    (p := fcomb J f (pvec 1))
    ⟨pvec 1, tFin_subset ⟨1, 1, one, one, Or.inr (Or.inl (lsmul_one _).symm)⟩, rfl⟩ fun μ => ?_
  rw [qinner_fcomb hf, pvec, mul_one]
  refine mul_ne_zero (fun h => absurd (Quaternion.coe_injective h) (by norm_num)) ?_
  have := normSq_qb μ
  exact fun h => by rw [h, _root_.map_zero] at this; norm_num at this

omit [FiniteDimensional ℂ V] in
/-- The roots in a frame: if the coordinate vectors of `R` with respect to an orthonormal frame
spanning `V` form the set `X`, then `R` is the set of vectors with coordinates in `X`. -/
theorem eq_image_of_coords {k : ℕ} {f : Fin k → V}
    (hspan : ∀ v, fproj J f v = v) {R : Set V} {X : Set (Fin k → ℍ)}
    (h : {w | fcomb J f w ∈ R} = X) : R = fcomb J f '' X := by
  ext x
  refine ⟨fun hx => ⟨fun μ => J.qinner (f μ) x, ?_, hspan x⟩, ?_⟩
  · rw [← h]; show fcomb J f _ ∈ R; rw [show fcomb J f _ = x from hspan x]; exact hx
  · rintro ⟨w, hw, rfl⟩; rw [← h] at hw; exact hw

open End UnitaryGroup in
/-- **The golden primitive groups.** Let `G` be a symplectic reflection group acting primitively
on `V` with `dim_ℂ V > 4`, such that no two roots of reflections of order two have the squared
angle `1/2`. If two of these roots have the squared angle `(3 + √5)/8`, then `G` is generated by
the reflections in the vectors whose coordinates with respect to some orthonormal frame of four
vectors spanning `V` lie in the system `T` of [Coh80, Table II]. -/
theorem eq_reflClosure_tSet {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hno : ∀ a ∈ roots2 J G, ∀ b ∈ roots2 J G, Quaternion.normSq (J.qinner a b) ≠ 1 / 2)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : Quaternion.normSq (J.qinner a b) = (3 + Real.sqrt 5) / 8) :
    ∃ f : Fin 4 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J f v = v) ∧ G = reflClosure J (fcomb J f '' tSet) := by
  obtain ⟨f, hf, hspan, h⟩ := roots2_eq_tSet hG hprim hV hno ha hb hab
  refine ⟨f, hf, hspan, ?_⟩
  rw [← eq_image_of_coords hspan h]
  exact eq_closure_roots2 hG hprim hV

end Group

end SymplecticReflectionGroup
