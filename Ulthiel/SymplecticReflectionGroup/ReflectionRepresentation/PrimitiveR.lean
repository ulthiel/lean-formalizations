/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.PrimitiveOrders
import Mathlib.Tactic.NormNum.Prime

/-!
# The group of the system `R`

The group of the system `R` [Coh80, Table II] contains a conjugate of the group of the system `Q`,
so its order is divisible by that of `Q` (`SymplecticReflectionGroup.card_qSet_dvd_card_rSet`). Its
reflections of order two are all conjugate, and `-1` is both a square and the product of three of
them, so that it has no nontrivial homomorphism to `{±1}`
(`SymplecticReflectionGroup.IsCohenPrimitiveOf.hom_eq_one_of_six_one`). This separates it from the
primitive unitary reflection groups.

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-! ### `Q` is contained in `R` -/

/-- After multiplication by a complex unit, the vectors of `Q` belong to `R`. -/
theorem exists_rmul_qSet_mem_rSet :
    ∃ c : ℍ, normSq c = 1 ∧ ∀ w ∈ qSet, (fun i => w i * c) ∈ rSet := by
  obtain ⟨c, hc, hcx, hcy⟩ := exists_conj_qy (y := -qK * ry)
    (by rw [normSq.map_mul, normSq_ry]; simp [qK, normSq_def'])
    (by simp [qK, ry]) (by simp [qK, ry])
  have hcc : star c * c = 1 := by rw [star_mul_self, hc, Quaternion.coe_one]
  have hcomm : ∀ u ∈ phC4, c * u = u * c := fun u hu => by
    obtain ⟨hu2, hu3⟩ := isCx_of_mem_phC4 hu
    obtain ⟨hc2, hc3⟩ := hcx
    ext <;> simp [hu2, hu3, hc2, hc3] <;> ring
  have hsub : ∀ u ∈ phC4, u ∈ phQ8 := fun u hu => by
    rcases hu with rfl | rfl | rfl | rfl <;> simp [phQ8]
  have hq : ∀ {q : ℍ}, normSq q = 1 → normSq (q * c) = 1 := fun hq => by
    rw [normSq.map_mul, hq, hc, one_mul]
  have hstar : ∀ u ∈ phC4, star u * c = c * star u := fun u hu => by
    obtain ⟨hu2, hu3⟩ := isCx_of_mem_phC4 hu
    obtain ⟨hc2, hc3⟩ := hcx
    ext <;> simp [hu2, hu3, hc2, hc3] <;> ring
  refine ⟨c, hc, ?_⟩
  rintro w ⟨q, hq1, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨σ, u, hu, v, hv, rfl⟩⟩
  · refine Or.inl ⟨q * c, hq hq1, Or.inl ⟨i, funext fun j => ?_⟩⟩
    by_cases hj : j = i <;> simp [cbasis, hj]
  · refine Or.inl ⟨q * c, hq hq1, Or.inr (Or.inl ⟨l, m, u, hlm, hsub u hu, funext fun j => ?_⟩)⟩
    beta_reduce
    by_cases h1 : j = l
    · subst h1
      rw [pv_self hlm, mul_assoc, mul_assoc, isq, Quaternion.coe_commutes]
    by_cases h2 : j = m
    · subst h2
      have e : isq * u * c = c * (isq * u) := by
        rw [mul_assoc, ← hcomm u hu, ← mul_assoc, isq, Quaternion.coe_commutes, mul_assoc]
      rw [pv_right hlm, mul_assoc q, e, mul_assoc q]
    · simp [pv, cbasis, h1, h2]
  · refine Or.inl ⟨q * c, hq hq1, Or.inr (Or.inr ⟨σ, u, hsub u hu, v * -qK,
      isPhaseGroup_phQ8.mul_mem _ (hsub v hv) _ (by simp [phQ8]), funext fun j => ?_⟩)⟩
    have key : ∀ i : Fin 3, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * u, v * qy * star u] i * c =
        c * ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * u, v * -qK * ry * star u] i := by
      intro i
      fin_cases i
      · exact Quaternion.coe_commutes _ _
      · change ((1 / 2 : ℝ) : ℍ) * u * c = c * (((1 / 2 : ℝ) : ℍ) * u)
        rw [mul_assoc, ← hcomm u hu, ← mul_assoc, Quaternion.coe_commutes, mul_assoc]
      · change v * qy * star u * c = c * (v * -qK * ry * star u)
        rw [← hcy, mul_assoc _ (star u), hstar u hu]
        calc v * (c * (-qK * ry) * star c) * (c * star u)
            = v * c * (-qK * ry) * (star c * c) * star u := by noncomm_ring
          _ = c * (v * -qK * ry * star u) := by rw [hcc, mul_one, ← hcomm v hv]; noncomm_ring
    beta_reduce
    rw [mul_assoc q, key, mul_assoc q]

/-- The order of `Q` divides the order of `R`. -/
theorem card_qSet_dvd_card_rSet [FiniteDimensional ℂ V] {f : Fin 3 → V} (hf : IsSpanningFrame J f) :
    ∃ f' : Fin 3 → V, IsSpanningFrame J f' ∧
      Nat.card (reflClosure J (fcomb J f' '' qSet)) ∣
        Nat.card (reflClosure J (fcomb J f '' rSet)) := by
  obtain ⟨c, hc, hcQ⟩ := exists_rmul_qSet_mem_rSet
  obtain ⟨h1, h2, -⟩ := frame_rmul hf.1 hf.2 (d := fun _ => c) (fun _ => hc) ∅
  refine ⟨_, ⟨h1, h2⟩, Subgroup.card_dvd_of_le (Subgroup.closure_mono ?_)⟩
  rintro r ⟨_, ⟨w, hw, rfl⟩, hr⟩
  exact ⟨_, ⟨_, hcQ w hw, rfl⟩, by rw [← fcomb_rmul]; exact hr⟩

/-- The order of `R` is divisible by `120` and `7`. -/
theorem IsCohenPrimitiveOf.card_six_one [FiniteDimensional ℂ V] (h : IsCohenPrimitiveOf J G
    (.six 1)) :
    120 ∣ Nat.card G ∧ 7 ∣ Nat.card G := by
  have := h.finite
  constructor
  · obtain ⟨f, hf⟩ := h.exists_isRootFrame_six
    have hf : IsRootFrame J G f rSet 120 := hf
    have h0 : cbasis 0 ∈ rSet := Or.inl ⟨1, normSq.map_one, Or.inl ⟨0, by simp⟩⟩
    rw [hf.card_eq h0]
    exact (Dvd.intro _ rfl : 120 ∣ _).mul_left _
  · obtain ⟨f, hf, rfl⟩ := h
    obtain ⟨f', hf', hdvd⟩ := card_qSet_dvd_card_rSet hf
    have := (IsCohenPrimitiveOf.card_six_zero (J := J) ⟨f', hf', rfl⟩).1
    exact ((by norm_num : 7 ∣ 756).trans this).trans hdvd

/-! ### `R` has no subgroup of index two -/

/-- The reflection in the vector with coordinates `a`, in coordinates. -/
theorem apply_fcomb_of_refl {k : ℕ} {f : Fin k → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) {a : Fin k → ℍ}
    {r : V ≃ₗᵢ[ℂ] V} (hr : ∀ v, r v = v - (2 : ℂ) • qproj J (fcomb J f a) v) (w : Fin k → ℍ) :
    r (fcomb J f w) = fcomb J f fun l => w l - 2 * cinner a w * a l := by
  rw [hr, ← qrefl_eq_sub_qproj, qrefl, qinner_fcomb_fcomb hf, qsmul_fcomb, ← fcomb_sub]

theorem two_mul_isq_mul_isq (x : ℍ) : 2 * (x * isq) * isq = x := by
  rw [mul_assoc, mul_assoc, isq_mul_isq, ← mul_assoc, ← Quaternion.coe_commutes, ← mul_assoc]
  have : ((1 / 2 : ℝ) : ℍ) * 2 = 1 := by
    rw [mul_two, ← Quaternion.coe_add]; norm_num
  rw [this, one_mul]

/-- The reflection in `(eₗ + u eₘ)/√2`, in coordinates. -/
theorem sub_cinner_pv {k : ℕ} {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (hu : normSq u = 1)
    (w : Fin k → ℍ) (x : Fin k) : w x - 2 * cinner (pv l m u) w * pv l m u x =
      if x = l then -(w m * star u) else if x = m then -(w l * u) else w x := by
  have huu : star u * u = 1 := by rw [star_mul_self, hu, Quaternion.coe_one]
  rw [cinner_pv_left hlm]
  split_ifs with h1 h2
  · subst h1; rw [pv_self hlm, two_mul_isq_mul_isq]; abel
  · subst h2
    rw [pv_right hlm, ← mul_assoc, two_mul_isq_mul_isq, add_mul, mul_assoc, huu, mul_one]; abel
  · simp [pv, cbasis, h1, h2]

/-- The product of the reflections in `(eₗ + u eₘ)/√2` and `(eₗ + eₘ)/√2` is diagonal. -/
theorem apply_mul_fcomb_pv {k : ℕ} {f : Fin k → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) {l m : Fin k} (hlm : l ≠ m) {u : ℍ}
    (hu : normSq u = 1) {r r' : V ≃ₗᵢ[ℂ] V}
    (hr : ∀ v, r v = v - (2 : ℂ) • qproj J (fcomb J f (pv l m u)) v)
    (hr' : ∀ v, r' v = v - (2 : ℂ) • qproj J (fcomb J f (pv l m 1)) v) (w : Fin k → ℍ) :
    r (r' (fcomb J f w)) = fcomb J f fun x =>
      if x = l then w l * star u else if x = m then w m * u else w x := by
  rw [apply_fcomb_of_refl hf hr', apply_fcomb_of_refl hf hr]
  congr 1
  funext x
  simp only [sub_cinner_pv hlm normSq.map_one]
  rw [sub_cinner_pv hlm hu (fun x => if x = l then -(w m * star 1) else
    if x = m then -(w l * 1) else w x)]
  simp only [hlm.symm, ite_true, ite_false, star_one, mul_one, neg_mul, neg_neg]
  split_ifs <;> rfl

/-- All reflections of order two in the roots of a transitive root frame are conjugate. -/
theorem IsRootFrame.map_refl_eq {k : ℕ} {f : Fin k → V} {X : Set (Fin k → ℍ)} {κ : ℕ}
    (h : IsRootFrame J G f X κ) (χ : G →* ℤˣ) {w w' : Fin k → ℍ} (hw : w ∈ X) (hw' : w' ∈ X)
    {r r' : G} (hr : ∀ v, (r : V ≃ₗᵢ[ℂ] V) v = v - (2 : ℂ) • qproj J (fcomb J f w) v)
    (hr' : ∀ v, (r' : V ≃ₗᵢ[ℂ] V) v = v - (2 : ℂ) • qproj J (fcomb J f w') v) : χ r = χ r' := by
  obtain ⟨g, hg, hgJ, μ, hμ⟩ := h.orbit w hw w' hw'
  have n1 := ((h.mem_iff _).mpr hw).1
  have n2 := ((h.mem_iff _).mpr hw').1
  have hμn : normSq μ = 1 := by
    rw [hμ, norm_qsmul, LinearIsometryEquiv.norm_map, n1, mul_one] at n2
    rw [normSq_eq_norm_mul_self, n2, one_mul]
  have e : r' = ⟨g, hg⟩ * r * ⟨g, hg⟩⁻¹ := Subtype.ext (LinearIsometryEquiv.ext fun v => by
    have hgi : g (g⁻¹ v) = v := by show (g * g⁻¹) v = v; rw [mul_inv_cancel]; rfl
    change (r' : V ≃ₗᵢ[ℂ] V) v = g ((r : V ≃ₗᵢ[ℂ] V) (g⁻¹ v))
    rw [hr', hr, ← qrefl_eq_sub_qproj, hμ, qrefl_qsmul μ hμn, qrefl_eq_sub_qproj, _root_.map_sub,
      _root_.map_smul, qproj_map_iso hgJ, hgi])
  rw [e, map_mul, map_mul, map_inv, mul_comm (χ _), mul_assoc, mul_inv_cancel, mul_one]

/-- **Every homomorphism from `R` to `{±1}` is trivial.** -/
theorem IsCohenPrimitiveOf.hom_eq_one_of_six_one [FiniteDimensional ℂ V]
    (h : IsCohenPrimitiveOf J G (.six 1)) (χ : G →* ℤˣ) : χ = 1 := by
  obtain ⟨hG, hprim⟩ := isPrimitive_of_isCohenPrimitiveOf h
  obtain ⟨f, hf⟩ := h.exists_isRootFrame_six
  have hf : IsRootFrame J G f rSet 120 := hf
  have hb : ∀ i, cbasis i ∈ rSet := fun i => Or.inl ⟨1, normSq.map_one, Or.inl ⟨i, by simp⟩⟩
  have hp : ∀ l m u, l ≠ m → u ∈ phQ8 → pv l m u ∈ rSet := fun l m u hlm hu =>
    Or.inl ⟨1, normSq.map_one, Or.inr (Or.inl ⟨l, m, u, hlm, hu, by simp⟩)⟩
  have hr : ∀ w ∈ rSet, ∃ r : G, ∀ v,
      (r : V ≃ₗᵢ[ℂ] V) v = v - (2 : ℂ) • qproj J (fcomb J f w) v := fun w hw => by
    obtain ⟨-, r, hr, hrv⟩ := (hf.mem_iff _).mpr hw
    exact ⟨⟨r, hr⟩, hrv⟩
  -- the common value on the reflections
  obtain ⟨r0, hr0⟩ := hr _ (hb 0)
  have hε : ∀ w ∈ rSet, ∀ r : G, (∀ v, (r : V ≃ₗᵢ[ℂ] V) v = v - (2 : ℂ) • qproj J (fcomb J f w) v) →
      χ r = χ r0 := fun w hw r hrw => hf.map_refl_eq χ hw (hb 0) hrw hr0
  have ext : ∀ {g k : G}, (∀ w, (g : V ≃ₗᵢ[ℂ] V) (fcomb J f w) = (k : V ≃ₗᵢ[ℂ] V) (fcomb J f w)) →
      g = k := fun {g k} e => Subtype.ext (LinearIsometryEquiv.ext fun v => by
    rw [← fcomb_coords hf.frame.2 v]; exact e _)
  obtain ⟨r1, hr1⟩ := hr _ (hb 1)
  obtain ⟨r2, hr2⟩ := hr _ (hb 2)
  have nQ : ∀ u ∈ phQ8, normSq u = 1 := fun u hu => normSq_of_mem_phQ8 hu
  have h1 : (1 : ℍ) ∈ phQ8 := by simp [phQ8]
  have hI : qI ∈ phQ8 := by simp [phQ8]
  have hJ : qJ ∈ phQ8 := by simp [phQ8]
  obtain ⟨a1, ha1⟩ := hr _ (hp 0 1 qI (by decide) hI)
  obtain ⟨a2, ha2⟩ := hr _ (hp 0 1 1 (by decide) h1)
  obtain ⟨a3, ha3⟩ := hr _ (hp 0 2 qJ (by decide) hJ)
  obtain ⟨a4, ha4⟩ := hr _ (hp 0 2 1 (by decide) h1)
  have hx : (a1 * a2 * (a3 * a4)) * (a1 * a2 * (a3 * a4)) = r0 * r1 * r2 := by
    refine ext fun w => ?_
    have hA := apply_mul_fcomb_pv hf.frame.1 (show (0 : Fin 3) ≠ 1 by decide) (nQ _ hI) ha1 ha2
    have hB := apply_mul_fcomb_pv hf.frame.1 (show (0 : Fin 3) ≠ 2 by decide) (nQ _ hJ) ha3 ha4
    simp only [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hA, hB,
      apply_fcomb_of_refl hf.frame.1 hr0, apply_fcomb_of_refl hf.frame.1 hr1,
      apply_fcomb_of_refl hf.frame.1 hr2, cinner_cbasis_left]
    congr 1
    have e1 : ∀ x : ℍ, x * star qJ * star qI * star qJ * star qI = -x := fun x => by
      rw [show x * star qJ * star qI * star qJ * star qI = x *
          (star qJ * star qI * star qJ * star qI)
        by noncomm_ring, show star qJ * star qI * star qJ * star qI = -1 by
          ext <;> simp [qI, qJ], mul_neg, mul_one]
    have e2 : ∀ x : ℍ, x * qI * qI = -x := fun x => by
      rw [mul_assoc, show qI * qI = -1 by ext <;> simp [qI], mul_neg, mul_one]
    have e3 : ∀ x : ℍ, x * qJ * qJ = -x := fun x => by
      rw [mul_assoc, show qJ * qJ = -1 by ext <;> simp [qJ], mul_neg, mul_one]
    have e4 : ∀ x : ℍ, x - 2 * x = -x := fun x => by rw [two_mul]; abel
    funext l
    fin_cases l
    · simp [cbasis, e1, e4]
    · simp [cbasis, e2, e4]
    · simp [cbasis, e3, e4]
  have h0 : χ r0 = 1 := by
    have := congrArg χ hx
    simp only [map_mul, hε _ (hp 0 1 qI (by decide) hI) a1 ha1, hε _ (hp 0 1 1
        (by decide) h1) a2 ha2,
      hε _ (hp 0 2 qJ (by decide) hJ) a3 ha3, hε _ (hp 0 2 1 (by decide) h1) a4 ha4,
      hε _ (hb 1) r1 hr1, hε _ (hb 2) r2 hr2] at this
    rcases Int.units_eq_one_or (χ r0) with e | e
    · exact e
    · rw [e] at this; exact absurd this (by decide)
  have hV : 4 < finrank ℂ V := by
    have := h.finrank_eq; simp only [CohenPrimType.dim] at this; omega
  have hgen := eq_closure_roots2 hG hprim hV
  refine MonoidHom.ext fun g => ?_
  have key : ∀ g ∈ reflClosure J (roots2 J G), ∀ hg : g ∈ G, χ ⟨g, hg⟩ = 1 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem r hr =>
      intro hrG
      obtain ⟨a, ha, hra⟩ := hr
      have hw : (fun i => J.qinner (f i) a) ∈ rSet :=
        (hf.mem_iff _).mp (by rw [fcomb_coords hf.frame.2]; exact ha)
      rw [hε _ hw ⟨r, hrG⟩ fun v => ?_, h0]
      rw [fcomb_coords hf.frame.2, ← qrefl_eq_sub_qproj]; exact hra v
    | one => intro _; exact map_one χ
    | mul x y hx hy ihx ihy =>
      intro _
      have hx' : x ∈ G := hgen ▸ hx
      have hy' : y ∈ G := hgen ▸ hy
      have : χ (⟨x, hx'⟩ * ⟨y, hy'⟩) = 1 := by rw [map_mul, ihx hx', ihy hy', one_mul]
      exact this
    | inv x hx ih =>
      intro _
      have hx' : x ∈ G := hgen ▸ hx
      have : χ (⟨x, hx'⟩⁻¹) = 1 := by rw [map_inv, ih hx', inv_one]
      exact this
  exact key g (hgen ▸ g.2) g.2

end SymplecticReflectionGroup
