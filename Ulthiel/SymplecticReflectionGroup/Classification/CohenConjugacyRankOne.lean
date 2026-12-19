/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyMonomial

/-!
# Groups of rank one: complex or proper, and conjugacy

On a quaternionic line (`dim_ℂ V = 2`) a transformation commuting with `J` is determined by the
image `g u = q u` of a unit vector `u`, and `g ↦ q` is an anti-isomorphism of a group `G` onto a
subgroup `K_u(G)` of `ℍˣ`; then `G = quatGroup J u K_u(G)`. The group is complex if and only if
`K` is abelian, and `quatGroup J u K`, `quatGroup J u' K'` are conjugate by a transformation
commuting with `J` if and only if `K` and `K'` are conjugate in `ℍˣ`.

This is the case of rank one of the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`). The arguments are our own.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- The quaternions `q` with `g u = q u` for some `g ∈ G`. -/
def kOf (J : QuaternionicStructure V) (u : V) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) : Subgroup ℍˣ where
  carrier := {q | ∃ g ∈ G, g u = J.qsmul (q : ℍ) u}
  one_mem' := ⟨1, G.one_mem, by simp⟩
  mul_mem' := by
    rintro p q ⟨g, hg, hgu⟩ ⟨h, hh, hhu⟩
    refine ⟨h * g, G.mul_mem hh hg, ?_⟩
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hgu, J.map_qsmul h (hGJ h hh),
      hhu, Units.val_mul, J.mul_qsmul]
  inv_mem' := by
    rintro q ⟨g, hg, hgu⟩
    refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
    change g.symm u = _
    apply g.injective
    rw [g.apply_symm_apply, J.map_qsmul g (hGJ g hg), hgu, ← J.mul_qsmul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, J.one_qsmul]

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {u : V} (hu : ‖u‖ = 1)
include hV hu

/-- **A group on a quaternionic line is `quatGroup J u K_u(G)`.** -/
theorem eq_quatGroup_kOf {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) :
    G = quatGroup J u (kOf J u hGJ) := by
  ext g
  constructor
  · intro hg
    obtain ⟨r, -, hr⟩ := exists_unit_eq_qsmul hV hu (show ‖g u‖ = 1 by rw [g.norm_map, hu])
    exact ⟨hGJ g hg, r, ⟨g, hg, hr⟩, hr⟩
  · rintro ⟨hgJ, q, ⟨g', hg', hg'u⟩, hgu⟩
    rwa [eq_of_apply_eq hV hu hgJ (hGJ g' hg') (hgu.trans hg'u.symm)]

theorem finite_kOf {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) : Finite (kOf J u hGJ) := by
  choose F hF using fun q : kOf J u hGJ => q.2
  refine Finite.of_injective (fun q => (⟨F q, (hF q).1⟩ : G)) fun p q e => ?_
  have e' : F p = F q := congrArg Subtype.val e
  have := (hF p).2.symm.trans ((congrArg (fun g : V ≃ₗᵢ[ℂ] V => g u) e').trans (hF q).2)
  exact Subtype.ext (Units.ext (qsmul_injective hV hu this))

omit [FiniteDimensional ℂ V] hV hu in
/-- The unit vector `r u` in place of `u`: `quatGroup J (r u) K = quatGroup J u (r⁻¹ K r)`. -/
theorem quatGroup_qsmul (K : Subgroup ℍˣ) (r : ℍˣ) :
    quatGroup J (J.qsmul (r : ℍ) u) K = quatGroup J u (K.map (MulAut.conj r⁻¹).toMonoidHom) := by
  ext g
  constructor
  · rintro ⟨hgJ, q, hq, hgu⟩
    refine ⟨hgJ, r⁻¹ * q * r⁻¹⁻¹, ⟨q, hq, rfl⟩, ?_⟩
    have h1 : J.qsmul (r : ℍ) (g u) = J.qsmul ((q : ℍ) * r) u := by
      rw [← J.map_qsmul g hgJ, hgu, J.mul_qsmul]
    have h2 : g u = J.qsmul ((r : ℍ)⁻¹ * ((q : ℍ) * r)) u := by
      rw [J.mul_qsmul, ← h1, ← J.mul_qsmul, inv_mul_cancel₀ r.ne_zero, J.one_qsmul]
    rw [h2]
    congr 1
    simp [Units.val_inv_eq_inv_val, mul_assoc]
  · rintro ⟨hgJ, _, ⟨q, hq, rfl⟩, hgu⟩
    refine ⟨hgJ, q, hq, ?_⟩
    rw [J.map_qsmul g hgJ, hgu, ← J.mul_qsmul]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val]
    rw [J.mul_qsmul, J.mul_qsmul, J.mul_qsmul, ← J.mul_qsmul (r : ℍ),
      mul_inv_cancel₀ r.ne_zero, J.one_qsmul]

omit [FiniteDimensional ℂ V] hV hu in
/-- **Conjugation of groups of rank one.** `w (quatGroup J u K) w⁻¹ = quatGroup J u K'` for `w`
commuting with `J` and `w u = s u` if `K' = s⁻¹ K s`. -/
theorem map_conj_quatGroup (K : Subgroup ℍˣ) {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x))
    {s : ℍˣ} (hws : w u = J.qsmul (s : ℍ) u) :
    (quatGroup J u K).map (MulAut.conj w).toMonoidHom =
      quatGroup J u (K.map (MulAut.conj s⁻¹).toMonoidHom) := by
  have hwinv : w⁻¹ u = J.qsmul (s : ℍ)⁻¹ u := by
    change w.symm u = _
    apply w.injective
    rw [w.apply_symm_apply, J.map_qsmul w hwJ, hws, ← J.mul_qsmul, inv_mul_cancel₀ s.ne_zero,
      J.one_qsmul]
  have hconj : ∀ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) → ∀ q : ℍ, g u = J.qsmul q u →
      (w * g * w⁻¹) u = J.qsmul ((s : ℍ)⁻¹ * q * s) u := fun g hgJ q hgu => by
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hwinv, J.map_qsmul g hgJ, hgu,
      J.map_qsmul w hwJ, hws, J.mul_qsmul]
  have hcJ : ∀ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) → ∀ x, J ((w * g * w⁻¹) x) =
      (w * g * w⁻¹) (J x) := fun g hgJ => commJ_mul (commJ_mul hwJ hgJ) (commJ_inv hwJ)
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨k, ⟨hkJ, q, hq, hku⟩, rfl⟩
    refine ⟨hcJ k hkJ, s⁻¹ * q * s⁻¹⁻¹, ⟨q, hq, rfl⟩, ?_⟩
    rw [hconj k hkJ q hku]
    simp [Units.val_inv_eq_inv_val, mul_assoc]
  · rintro ⟨hgJ, _, ⟨q, hq, rfl⟩, hgu⟩
    refine ⟨w⁻¹ * g * w, ⟨commJ_mul (commJ_mul (commJ_inv hwJ) hgJ) hwJ, q, hq, ?_⟩, by group⟩
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hws, J.map_qsmul g hgJ, hgu,
      ← J.mul_qsmul, J.map_qsmul _ (commJ_inv hwJ), hwinv]
    congr 1
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ s.ne_zero, one_mul, mul_assoc,
      mul_inv_cancel₀ s.ne_zero, mul_one]

omit [FiniteDimensional ℂ V] hV hu in
/-- On a quaternionic line, `quatGroup J u K` is the monomial group `G_1(K, K)`. -/
theorem quatGroup_eq_monomialGroup (K : Subgroup ℍˣ) :
    quatGroup J u K = monomialGroup J (fun _ : Unit => u) K K := by
  ext g
  constructor
  · rintro ⟨hgJ, q, hq, hgu⟩
    refine ⟨hgJ, Equiv.refl _, fun _ => ⟨q, hq⟩, ?_, fun _ => hgu⟩
    simp only [Finset.univ_unique, Finset.prod_singleton]
    exact ⟨⟨q, hq⟩, Subgroup.mem_subgroupOf.mpr hq, rfl⟩
  · rintro ⟨hgJ, π, d, -, hg⟩
    exact ⟨hgJ, d (), (d ()).2, hg ()⟩

theorem quatGroup_injective {L L' : Subgroup ℍˣ} [Finite L] [Finite L']
    (h : quatGroup J u L = quatGroup J u L') : L = L' := by
  ext q
  constructor
  · intro hq
    have h1 := norm_eq_one_of_finite hq
    exact (mem_iff_rmul_mem hV hu h1).mpr (h ▸ (mem_iff_rmul_mem hV hu h1).mp hq)
  · intro hq
    have h1 := norm_eq_one_of_finite hq
    exact (mem_iff_rmul_mem hV hu h1).mpr (h ▸ (mem_iff_rmul_mem hV hu h1).mp hq)

/-- **A group of rank one is complex if and only if `K` is abelian.** -/
theorem isComplex_quatGroup_iff (K : Subgroup ℍˣ) [Finite K] :
    IsComplex J (linMaps (quatGroup J u K : Set (V ≃ₗᵢ[ℂ] V))) ↔
      ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
  constructor
  · rintro ⟨W, hinv, hinf, hsup⟩
    have hdim : finrank ℂ W = 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq W (J.mapSubmodule W)
      rw [hsup, hinf, finrank_top, finrank_bot, J.finrank_mapSubmodule, hV] at this
      omega
    obtain ⟨w, hw0, hW⟩ := finrank_eq_one_iff'.mp hdim
    set v : V := (‖(w : V)‖⁻¹ : ℂ) • (w : V)
    have hw0' : (w : V) ≠ 0 := fun h => hw0 (Subtype.ext h)
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0')]
    have hvW : v ∈ W := W.smul_mem _ w.2
    have hscal : ∀ g ∈ quatGroup J u K, ∃ c : ℂ, g v = c • v := fun g hg => by
      have hgv : g v ∈ W := hinv _ ⟨g, hg, rfl⟩ ⟨v, hvW, rfl⟩
      obtain ⟨c, hc⟩ := hW ⟨g v, hgv⟩
      refine ⟨c * ((‖(w : V)‖⁻¹ : ℂ))⁻¹, ?_⟩
      have := congrArg Subtype.val hc
      simp only [SetLike.val_smul] at this
      rw [← this, mul_smul, smul_smul ((‖(w : V)‖⁻¹ : ℂ))⁻¹, inv_mul_cancel₀ (by
        simpa using hw0'), one_smul]
    have hcomm : ∀ g ∈ quatGroup J u K, ∀ h ∈ quatGroup J u K, g * h = h * g := by
      intro g hg h hh
      obtain ⟨c, hc⟩ := hscal g hg
      obtain ⟨d, hd⟩ := hscal h hh
      refine eq_of_apply_eq hV hv (commJ_mul hg.1 hh.1) (commJ_mul hh.1 hg.1) ?_
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hc, hd, map_smul, smul_smul,
        mul_comm c d]
    intro a ha b hb
    have h1 := norm_eq_one_of_finite ha
    have h2 := norm_eq_one_of_finite hb
    have e := congrArg (fun g : V ≃ₗᵢ[ℂ] V => g u)
      (hcomm _ ((mem_iff_rmul_mem hV hu h1).mp ha) _ ((mem_iff_rmul_mem hV hu h2).mp hb))
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, rmul_apply_self] at e
    rw [rmul_apply, rmul_apply] at e
    exact Units.ext (qsmul_injective hV hu e).symm
  · intro hK
    obtain ⟨r, hr⟩ := exists_map_conj_le_cyclicQ hK
    rw [quatGroup_eq_monomialGroup]
    exact isComplex_monomialGroup (isFrame_single hV hu) hr

omit [FiniteDimensional ℂ V] hV hu in
theorem map_conj_map_conj (L : Subgroup ℍˣ) (a b : ℍˣ) :
    (L.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      L.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun x => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev,
    mul_assoc]

omit [FiniteDimensional ℂ V] hV hu in
theorem finite_map_conj (L : Subgroup ℍˣ) [Finite L] (a : ℍˣ) :
    Finite (L.map (MulAut.conj a).toMonoidHom) := by
  have e : ((L.map (MulAut.conj a).toMonoidHom : Subgroup ℍˣ) : Set ℍˣ) =
      (MulAut.conj a).toMonoidHom '' (L : Set ℍˣ) := Subgroup.coe_map _ _
  exact Set.Finite.to_subtype (e ▸ (Set.toFinite _).image _)

omit [FiniteDimensional ℂ V] hV hu in
/-- Conjugation by `r` and by `r / ‖r‖` agree. -/
theorem exists_map_conj_norm_one (L : Subgroup ℍˣ) (r : ℍˣ) :
    ∃ r' : ℍˣ, ‖(r' : ℍ)‖ = 1 ∧
      L.map (MulAut.conj r').toMonoidHom = L.map (MulAut.conj r).toMonoidHom := by
  have hr : ‖(r : ℍ)‖ ≠ 0 := norm_ne_zero_iff.mpr r.ne_zero
  set c : ℝ := ‖(r : ℍ)‖⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hr
  have hc : (c : ℍ) ≠ 0 := fun h => hc0 (Quaternion.coe_injective (by rw [h]; rfl))
  refine ⟨Units.mk0 _ (mul_ne_zero hc r.ne_zero), ?_, ?_⟩
  · rw [Units.val_mk0, norm_mul, Quaternion.norm_coe, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr r.ne_zero)), inv_mul_cancel₀ hr]
  · congr 1
    refine MonoidHom.ext fun x => Units.ext ?_
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.val_mul, Units.val_mk0,
      Units.val_inv_eq_inv_val]
    have hcomm : ∀ q : ℍ, (c : ℍ) * q = q * c := fun q => Quaternion.coe_commutes c q
    have hcomm' : ∀ q : ℍ, (c : ℍ)⁻¹ * q = q * (c : ℍ)⁻¹ := fun q => by
      rw [← Quaternion.coe_inv]; exact Quaternion.coe_commutes _ q
    rw [mul_inv_rev, show (c : ℍ) * r * x * ((r : ℍ)⁻¹ * (c : ℍ)⁻¹) =
        (c : ℍ) * ((r * x * (r : ℍ)⁻¹) * (c : ℍ)⁻¹) by simp only [mul_assoc],
      ← hcomm', ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- **Conjugacy of groups of rank one.** `quatGroup J u K` and `quatGroup J u' K'` (finite
`K`, `K'`) are conjugate by a unitary transformation commuting with `J` if and only if `K` and
`K'` are conjugate in `ℍˣ`. -/
theorem conj_quatGroup_iff {u' : V} (hu' : ‖u'‖ = 1) (K K' : Subgroup ℍˣ) [Finite K]
    [Finite K'] :
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧
      (quatGroup J u K).map (MulAut.conj w).toMonoidHom = quatGroup J u' K') ↔
    ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = K' := by
  obtain ⟨t, -, ht⟩ := exists_unit_eq_qsmul hV hu hu'
  constructor
  · rintro ⟨w, hwJ, e⟩
    obtain ⟨s, -, hs⟩ := exists_unit_eq_qsmul hV hu (show ‖w u‖ = 1 by rw [w.norm_map, hu])
    rw [ht, quatGroup_qsmul, map_conj_quatGroup K hwJ hs] at e
    have := finite_map_conj K s⁻¹
    have := finite_map_conj K' t⁻¹
    have e' := quatGroup_injective hV hu e
    refine ⟨t * s⁻¹, ?_⟩
    rw [← map_conj_map_conj, e', map_conj_map_conj, mul_inv_cancel]
    ext x; simp
  · rintro ⟨r, hr⟩
    obtain ⟨r', hr'1, hr'⟩ := exists_map_conj_norm_one K r
    have ht1 : ‖(t : ℍ)‖ = 1 := by
      have := congrArg norm ht
      rw [J.norm_qsmul, hu, mul_one, hu'] at this
      exact this.symm
    have hs : ‖((r'⁻¹ * t : ℍˣ) : ℍ)‖ = 1 := by
      rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hr'1, ht1]; norm_num
    refine ⟨rmul J hV hu _ hs, rmul_comm hV hu _ hs, ?_⟩
    rw [map_conj_quatGroup K (rmul_comm hV hu _ hs) (rmul_apply_self hV hu _ hs), ht,
      quatGroup_qsmul, ← hr, ← hr', map_conj_map_conj, mul_inv_rev, inv_inv]

end SymplecticReflectionGroup
