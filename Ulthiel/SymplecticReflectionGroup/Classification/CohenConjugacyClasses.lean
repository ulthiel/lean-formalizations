/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyPrimitive

/-!
# Invariants separating the classes of Cohen's classification

Conjugation by a unitary map `w` carries a system of imprimitivity of `G` to one of `wGw⁻¹`; if
`w` commutes with `J`, it carries `J`-stable members to `J`-stable members. A complex group is
imprimitive, with the system `{W, JW}`.

These invariants separate the families of the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`). The arguments are our own.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem sSupIndep_image_orderIso {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (φ : α ≃o β) {s : Set α} (h : sSupIndep s) : sSupIndep (φ '' s) := by
  rintro _ ⟨a, ha, rfl⟩
  have e : φ '' s \ {φ a} = φ '' (s \ {a}) := by
    rw [Set.image_sdiff φ.injective, Set.image_singleton]
  rw [e, sSup_image, ← φ.map_sSup]
  exact (h ha).map_orderIso φ

/-- Conjugation of a subspace. -/
noncomputable def conjSub (w : V ≃ₗᵢ[ℂ] V) : Submodule ℂ V ≃o Submodule ℂ V :=
  Submodule.orderIsoMapComap w.toLinearEquiv

theorem mem_conjSub {w : V ≃ₗᵢ[ℂ] V} {U : Submodule ℂ V} {x : V} :
    x ∈ conjSub w U ↔ w.symm x ∈ U := by
  change x ∈ U.map (w.toLinearEquiv : V →ₗ[ℂ] V) ↔ _
  rw [Submodule.mem_map_equiv]; rfl

theorem conjSub_map (w k : V ≃ₗᵢ[ℂ] V) (U : Submodule ℂ V) :
    (conjSub w U).map (linMap (w * k * w⁻¹)) = conjSub w (U.map (linMap k)) := by
  ext x
  simp only [Submodule.mem_map, mem_conjSub, linMap_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨w.symm y, hy, by simp [LinearIsometryEquiv.coe_mul]⟩
  · rintro ⟨y, hy, e⟩
    refine ⟨w y, by simpa using hy, ?_⟩
    rw [← w.apply_symm_apply x, ← e]
    simp [LinearIsometryEquiv.coe_mul]

/-- **Conjugation carries systems of imprimitivity to systems of imprimitivity.** -/
theorem IsSystemOfImprimitivity.map_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {𝒲 : Set (Submodule ℂ V)}
    (h : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) (w : V ≃ₗᵢ[ℂ] V) :
    IsSystemOfImprimitivity
      (linMaps ((G.map (MulAut.conj w).toMonoidHom : Subgroup (V ≃ₗᵢ[ℂ] V)) : Set (V ≃ₗᵢ[ℂ] V)))
      (conjSub w '' 𝒲) where
  nontrivial := h.nontrivial.image (conjSub w).injective
  bot_notMem := by
    rintro ⟨U, hU, hφ⟩
    rw [← (conjSub w).map_bot] at hφ
    exact h.bot_notMem ((conjSub w).injective hφ ▸ hU)
  sSupIndep := sSupIndep_image_orderIso _ h.sSupIndep
  sSup_eq_top := by rw [sSup_image, ← (conjSub w).map_sSup, h.sSup_eq_top, (conjSub w).map_top]
  map_mem := by
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ _ ⟨U, hU, rfl⟩
    exact ⟨_, h.map_mem _ ⟨k, hk, rfl⟩ U hU, (conjSub_map w k U).symm⟩

theorem isImprimitive_map_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (h : IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (w : V ≃ₗᵢ[ℂ] V) :
    IsImprimitive
      (linMaps ((G.map (MulAut.conj w).toMonoidHom : Subgroup (V ≃ₗᵢ[ℂ] V)) : Set (V ≃ₗᵢ[ℂ] V))) :=
  let ⟨_, h𝒲⟩ := isImprimitive_iff.mp h
  isImprimitive_iff.mpr ⟨_, IsSystemOfImprimitivity.map_conj h𝒲 w⟩

/-- `G` has a system of imprimitivity of `J`-stable subspaces. -/
def HasJSystem (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∃ 𝒲, IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲 ∧ ∀ U ∈ 𝒲, J.IsStable U

theorem HasJSystem.map_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (h : HasJSystem J G) {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x)) : HasJSystem J (G.map (MulAut.conj w).toMonoidHom) := by
  obtain ⟨𝒲, h𝒲, hJ⟩ := h
  refine ⟨_, IsSystemOfImprimitivity.map_conj h𝒲 w, ?_⟩
  rintro _ ⟨U, hU, rfl⟩ x hx
  rw [mem_conjSub] at hx ⊢
  have e : w.symm (J x) = J (w.symm x) := by
    rw [← w.apply_symm_apply x, hwJ, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  rw [e]
  exact hJ U hU _ hx

/-- **A complex group is imprimitive**, with the system `{W, JW}`. -/
theorem isImprimitive_of_isComplex [FiniteDimensional ℂ V] [Nontrivial V]
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h : IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨W, hinv, hinf, hsup⟩ := h
  have hW0 : W ≠ ⊥ := fun h0 => by
    rw [h0, QuaternionicStructure.mapSubmodule, Submodule.map_bot, sup_bot_eq] at hsup
    exact bot_ne_top hsup
  have hJW0 : J.mapSubmodule W ≠ ⊥ := fun h0 => by
    rw [h0, sup_bot_eq] at hsup
    rw [hsup, top_inf_eq] at hinf
    have htop : J.mapSubmodule ⊤ = ⊤ :=
      eq_top_iff.mpr fun y _ => J.mem_mapSubmodule.mpr Submodule.mem_top
    rw [htop] at hinf
    exact top_ne_bot hinf
  have hne : W ≠ J.mapSubmodule W := fun e => by
    rw [← e, inf_idem] at hinf; exact hW0 hinf
  have heq : ∀ g ∈ G, W.map (linMap g) = W := fun g hg =>
    Submodule.eq_of_le_of_finrank_eq (hinv _ ⟨g, hg, rfl⟩)
      (LinearEquiv.finrank_map_eq g.toLinearEquiv W)
  refine ⟨{W, J.mapSubmodule W}, ⟨W, Or.inl rfl, _, Or.inr rfl, hne⟩, ?_,
    (sSupIndep_pair hne).mpr (disjoint_iff.mpr hinf), by rw [sSup_pair, hsup], ?_⟩
  · rintro (h0 | h0)
    · exact hW0 h0.symm
    · exact hJW0 h0.symm
  · rintro _ ⟨g, hg, rfl⟩ U (rfl | rfl)
    · exact Or.inl (heq g hg)
    · right
      ext x
      simp only [Submodule.mem_map, QuaternionicStructure.mem_mapSubmodule, linMap_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hGJ g hg]
        exact (heq g hg).le ⟨_, hy, rfl⟩
      · intro hx
        refine ⟨g⁻¹ x, ?_, by show (g * g⁻¹) x = x; rw [mul_inv_cancel]; rfl⟩
        rw [hGJ _ (G.inv_mem hg)]
        exact (heq _ (G.inv_mem hg)).le ⟨_, hx, rfl⟩

end SymplecticReflectionGroup
