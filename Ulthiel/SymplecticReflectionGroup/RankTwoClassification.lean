module

public import Ulthiel.SymplecticReflectionGroup.RankTwo
public import Ulthiel.SymplecticReflectionGroup.QuaternionGroups

/-!
# Towards the classification of the imprimitive groups of rank two

Cohen's Theorem 2.6 lists the proper groups `G(K, H, α)` up to conjugacy [Coh80, Theorem 2.6].
By `SymplecticReflectionGroup.cohen_finite_subgroup` and
`SymplecticReflectionGroup.exists_conj_cohenGroup`, `K` may be taken from Cohen's list
`C_m, D_m, T, O, I`.

This file treats the cyclic case: for `K = C_m` the group `G(K, H, α)` is complex
(`SymplecticReflectionGroup.isComplex_cohenGroup_cyclicQ`), so it is not one of the proper groups
of Theorem 2.6. Moreover, `α` is the inversion if `L_α` generates `K`
(`SymplecticReflectionGroup.eq_inv_of_comm`, [Coh80, Remark 2.5]).

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- Being complex is invariant under conjugation by a transformation commuting with `J`. -/
theorem isComplex_of_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {g : V ≃ₗᵢ[ℂ] V}
    (hgJ : ∀ x, J (g x) = g (J x)) (hG : ∀ k, g * k * g⁻¹ ∈ G' ↔ k ∈ G)
    (hc : IsComplex J (linMaps (G' : Set (V ≃ₗᵢ[ℂ] V)))) :
    IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨W', hinv, hinf, hsup⟩ := hc
  set e : V ≃ₗ[ℂ] V := g.toLinearEquiv
  have hcomap : ∀ U : Submodule ℂ V, U.comap e.toLinearMap = U.map e.symm.toLinearMap :=
    fun U => (Submodule.map_equiv_eq_comap_symm e.symm U).symm
  have hJ : J.mapSubmodule (W'.comap e.toLinearMap) = (J.mapSubmodule W').comap e.toLinearMap := by
    ext x
    simp only [QuaternionicStructure.mem_mapSubmodule, Submodule.mem_comap]
    change g (J x) ∈ W' ↔ J (g x) ∈ W'
    rw [hgJ]
  refine ⟨W'.comap e.toLinearMap, ?_, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    change g (k v) ∈ W'
    have hm := hinv _ ⟨g * k * g⁻¹, (hG k).mpr hk, rfl⟩
    have : (g * k * g⁻¹) (g v) = g (k v) := by
      simp [LinearIsometryEquiv.coe_mul]
    rw [← this]
    exact hm ⟨g v, hv, rfl⟩
  · rw [hJ, ← Submodule.comap_inf, hinf]
    exact (Submodule.comap_bot _).trans (LinearMap.ker_eq_bot.mpr e.injective)
  · rw [hJ, hcomap, hcomap, ← Submodule.map_sup, hsup, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.symm.surjective

/-- Conjugation by a unit quaternion is conjugation by a quaternion of norm `1`. -/
theorem exists_norm_one_conj (r : ℍˣ) :
    ∃ r' : ℍˣ, ‖(r' : ℍ)‖ = 1 ∧ ∀ K : Subgroup ℍˣ,
      K.map (MulAut.conj r').toMonoidHom = K.map (MulAut.conj r).toMonoidHom := by
  have hr : 0 < ‖(r : ℍ)‖ := norm_pos_iff.mpr r.ne_zero
  have hc : ((‖(r : ℍ)‖⁻¹ : ℝ) : ℍ) ≠ 0 := by
    intro h
    have := congrArg (fun q : ℍ => q.re) h
    simp only [Quaternion.re_coe, Quaternion.re_zero] at this
    exact inv_ne_zero hr.ne' this
  set u : ℍˣ := Units.mk0 _ hc
  have hu : ∀ x : ℍˣ, u * x = x * u := fun x => Units.ext (Quaternion.coe_commutes _ _)
  refine ⟨u * r, ?_, fun K => ?_⟩
  · rw [Units.val_mul, norm_mul]
    simp only [u, Units.val_mk0, Quaternion.norm_coe, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hr.ne'
  · have h : ∀ x : ℍˣ, (u * r) * x * (u * r)⁻¹ = r * x * r⁻¹ := fun x => by
      calc (u * r) * x * (u * r)⁻¹ = u * (r * x * r⁻¹) * u⁻¹ := by group
        _ = (r * x * r⁻¹) * u * u⁻¹ := by rw [hu]
        _ = r * x * r⁻¹ := by group
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, h]

variable {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
include hfr

/-- **Cyclic `K`.** For `K = C_m`, the group `G(K, H, α)` is complex. -/
theorem isComplex_cohenGroup_cyclicQ {m : ℕ} {H : Subgroup ℍˣ}
    [(H.subgroupOf (cyclicQ m)).Normal]
    {α : cyclicQ m ⧸ H.subgroupOf (cyclicQ m) →* cyclicQ m ⧸ H.subgroupOf (cyclicQ m)}
    (hα : ∀ q, α (α q) = q) :
    IsComplex J (linMaps (cohenGroup J (cyclicQ m) H e₁ e₂ α hα : Set (V ≃ₗᵢ[ℂ] V))) := by
  refine isComplex_pairGroup hfr _ fun p hp => ?_
  obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩, -⟩ := hp
  exact ⟨a, b, ha, hb⟩

/-- **Groups `G(K, H, α)` with `K` conjugate to `C_m` are complex.** -/
theorem isComplex_cohenGroup_of_conj_cyclicQ {K H : Subgroup ℍˣ} [Finite K]
    [(H.subgroupOf K).Normal] {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K}
    (hα : ∀ q, α (α q) = q) {r : ℍˣ} {m : ℕ} (hK : K.map (MulAut.conj r).toMonoidHom = cyclicQ m) :
    IsComplex J (linMaps (cohenGroup J K H e₁ e₂ α hα : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨r', hr', hrr⟩ := exists_norm_one_conj r
  rw [← hrr] at hK
  obtain ⟨H', hN, α', hα', hpairs, w, hw, hwg⟩ := exists_conj_cohenGroup hfr hα hr'
  refine isComplex_of_conj hw hwg (isComplex_pairGroup hfr _ fun p hp => ?_)
  obtain ⟨hx, hy, -⟩ := hp
  rw [hK] at hx hy
  obtain ⟨a, -, ha⟩ := hx
  obtain ⟨b, -, hb⟩ := hy
  exact ⟨a, b, ha, hb⟩

end SymplecticReflectionGroup
