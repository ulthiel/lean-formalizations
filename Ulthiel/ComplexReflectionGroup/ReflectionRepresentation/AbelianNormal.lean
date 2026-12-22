/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.Primitive
public import Ulthiel.LinearAlgebra.Irreducible
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Abelian normal subgroups of primitive unitary groups

To decide whether two finite unitary reflection groups are isomorphic as abstract groups, we
compare their abelian normal subgroups. This file contains the abstract notion and its behaviour
under isomorphisms, and the basic fact for primitive groups: an abelian normal subgroup of a
primitive group of unitary transformations consists of scalars
(`UnitaryGroup.exists_eq_smul_of_isAbelianNormal`), so it is central
(`UnitaryGroup.le_center_of_isPrimitive`). A primitive group in dimension at least two is not
abelian (`UnitaryGroup.not_commute_of_isPrimitive`).

The reason is the following. Let `N` be an abelian normal subgroup and `E` an eigenspace of some
`s ∈ N`. For `g ∈ G`, `gE` is an eigenspace of `gsg⁻¹ ∈ N`, which commutes with `s`, so the
orthogonal projections onto `E` and `gE` commute. By `UnitaryGroup.eq_bot_or_eq_top_of_commute`,
`E = V`. This is a form of Clifford's theorem; we give our own proof along these lines.
-/

@[expose] public section

open Module End Submodule

/-- A subgroup is *abelian normal* if it is normal and its elements commute pairwise. -/
def Subgroup.IsAbelianNormal {Γ : Type*} [Group Γ] (N : Subgroup Γ) : Prop :=
  N.Normal ∧ ∀ x ∈ N, ∀ y ∈ N, Commute x y

namespace Subgroup.IsAbelianNormal

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-- The image of an abelian normal subgroup under an isomorphism is abelian normal. -/
theorem map_mulEquiv {N : Subgroup Γ} (hN : N.IsAbelianNormal) (e : Γ ≃* Δ) :
    (N.map e.toMonoidHom).IsAbelianNormal := by
  refine ⟨hN.1.map _ e.surjective, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hN.2 x hx y hy).map e

/-- The preimage of an abelian normal subgroup under an isomorphism is abelian normal. -/
theorem comap_mulEquiv {N : Subgroup Δ} (hN : N.IsAbelianNormal) (e : Γ ≃* Δ) :
    (N.comap e.toMonoidHom).IsAbelianNormal := by
  refine ⟨hN.1.comap _, fun x hx y hy => ?_⟩
  have := (hN.2 _ hx _ hy).map e.symm
  simpa using this

/-- The whole group is abelian normal if it is commutative. -/
theorem top (h : ∀ x y : Γ, Commute x y) : (⊤ : Subgroup Γ).IsAbelianNormal :=
  ⟨Subgroup.normal_of_characteristic _, fun x _ y _ => h x y⟩

end Subgroup.IsAbelianNormal

namespace UnitaryGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- `gE` is the eigenspace of `gsg⁻¹` for the eigenvalue of `s` on `E`. -/
theorem mem_map_eigenspace_iff (g s : V ≃ₗᵢ[ℂ] V) (c : ℂ) (x : V) :
    x ∈ ((linMap s).eigenspace c).map (linMap g) ↔ (g * s * g⁻¹) x = c • x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_eigenspace_iff] at hy
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, linMap_apply,
      LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
    simp only [linMap_apply] at hy
    rw [hy, map_smul]
  · intro h
    refine ⟨g⁻¹ x, ?_, by simp⟩
    rw [SetLike.mem_coe, mem_eigenspace_iff, linMap_apply]
    have := congrArg (fun y => g⁻¹ y) h
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at this
    simp only [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply,
      map_smul] at this ⊢
    exact this

omit [FiniteDimensional ℂ V] in
/-- A unitary transformation commuting with `s` maps an eigenspace of `s` into itself. -/
theorem apply_mem_eigenspace_of_commute {s t : V ≃ₗᵢ[ℂ] V} (hst : Commute s t) {c : ℂ} {x : V}
    (hx : x ∈ (linMap s).eigenspace c) : t x ∈ (linMap s).eigenspace c := by
  rw [mem_eigenspace_iff, linMap_apply] at hx ⊢
  have := congrArg (fun f : V ≃ₗᵢ[ℂ] V => f x) hst.eq
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at this
  rw [this, hx, map_smul]

/-- Let `N` be a group of unitary transformations whose elements commute pairwise and which is
normalized by a primitive group `G`. Then every element of `N` acts as a scalar. -/
theorem exists_eq_smul_of_isAbelianNormal [Nontrivial V] {G N : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hnorm : ∀ g ∈ G, ∀ s ∈ N, g * s * g⁻¹ ∈ N) (hcomm : ∀ s ∈ N, ∀ t ∈ N, Commute s t)
    {s : V ≃ₗᵢ[ℂ] V} (hs : s ∈ N) : ∃ c : ℂ, ∀ v, s v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (linMap s)
  set E := (linMap s).eigenspace c
  suffices h : E = ⊥ ∨ E = ⊤ by
    rcases h with h | h
    · exact absurd h (hasEigenvalue_iff.mp hc)
    · exact ⟨c, fun v => by
        have hv : v ∈ E := h ▸ Submodule.mem_top
        simpa using mem_eigenspace_iff.mp hv⟩
  refine eq_bot_or_eq_top_of_commute hG E fun g hg => ?_
  set t := g * s * g⁻¹
  have ht : t ∈ N := hnorm g hg s hs
  set F := E.map (linMap g)
  -- `t` preserves `E` and `Eᗮ`, hence commutes with the projection onto `E`.
  have htE : Commute (linMap t) (E.starProjection : End ℂ V) := by
    refine commute_starProjection (fun x hx => apply_mem_eigenspace_of_commute
      (hcomm s hs t ht) hx) fun x hx y hy => ?_
    have hy' : t⁻¹ y ∈ E := apply_mem_eigenspace_of_commute (hcomm s hs _ (N.inv_mem ht)) hy
    have := hx _ hy'
    rw [← LinearIsometryEquiv.inner_map_map t] at this
    simpa using this
  -- The projection onto `E` preserves `F`, the eigenspace of `t`, and `Fᗮ`.
  have hF : ∀ x ∈ F, (E.starProjection : End ℂ V) x ∈ F := by
    intro x hx
    rw [mem_map_eigenspace_iff] at hx ⊢
    have := congrArg (fun f : End ℂ V => f x) htE.eq
    simp only [mul_apply_eq_comp, linMap_apply] at this
    rw [this, hx, map_smul]
  exact commute_starProjection hF
    (mapsTo_orthogonal_of_isSymmetric (starProjection_isSymmetric E) hF)

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- **Abelian normal subgroups of primitive groups are central.** -/
theorem le_center_of_isPrimitive (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    {N : Subgroup G} (hN : N.IsAbelianNormal) : N ≤ Subgroup.center G := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subtype.ext (LinearIsometryEquiv.ext fun v => Subsingleton.elim _ _)
  have hnorm : ∀ g ∈ G, ∀ s ∈ N.map G.subtype, g * s * g⁻¹ ∈ N.map G.subtype := by
    rintro g hg _ ⟨y, hy, rfl⟩
    let gg : G := ⟨g, hg⟩
    have hmem : gg * y * gg⁻¹ ∈ N := hN.1.conj_mem y hy gg
    exact ⟨gg * y * gg⁻¹, hmem, rfl⟩
  have hcomm : ∀ s ∈ N.map G.subtype, ∀ t ∈ N.map G.subtype, Commute s t := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact (hN.2 y hy z hz).map G.subtype
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isAbelianNormal hG hnorm hcomm ⟨x, hx, rfl⟩
  refine Subtype.ext (LinearIsometryEquiv.ext fun v => ?_)
  have h1 := hc ((g : V ≃ₗᵢ[ℂ] V) v)
  have h2 := hc v
  simp only [Subgroup.coe_subtype] at h1 h2
  change (g : V ≃ₗᵢ[ℂ] V) ((x : V ≃ₗᵢ[ℂ] V) v) = (x : V ≃ₗᵢ[ℂ] V) ((g : V ≃ₗᵢ[ℂ] V) v)
  rw [h1, h2, map_smul]

/-- **A primitive group in dimension at least two is not abelian.** -/
theorem not_commute_of_isPrimitive (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 2 ≤ finrank ℂ V) : ¬ ∀ x y : G, Commute x y := by
  intro h
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hscal : ∀ g ∈ G, ∃ c : ℂ, ∀ w, g w = c • w := fun g hg =>
    exists_eq_smul_of_isAbelianNormal hG (N := G) (fun g hg s hs => G.mul_mem
      (G.mul_mem hg hs) (G.inv_mem hg)) (fun s hs t ht => by
        have := h ⟨s, hs⟩ ⟨t, ht⟩
        exact congrArg Subtype.val this.eq) hg
  refine hG (isImprimitive_of_map_eq (ℂ ∙ v) (by simpa using hv) ?_ ?_)
  · intro htop
    have := finrank_span_singleton (K := ℂ) hv
    rw [htop, finrank_top] at this
    omega
  · rintro g hg
    obtain ⟨c, hc⟩ := hscal g hg
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g.toLinearEquiv _)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [linMap_apply, hc, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

end UnitaryGroup
