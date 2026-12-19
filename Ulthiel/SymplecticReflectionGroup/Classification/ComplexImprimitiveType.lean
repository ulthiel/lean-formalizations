/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ComplexImprimitiveRankTwo
public import Ulthiel.LinearAlgebra.UnitaryGroup.PrimitiveRankTwo

/-!
# The group `H` of a group `E(H)`

Let `G` be a symplectic reflection group for `J` acting irreducibly on `V`, with a system of
imprimitivity `{W, J W}` over `ℂ` consisting of two planes, and primitive over the quaternions.
The elements of `G` mapping `W` into itself form a subgroup `G₁`, and their restrictions to `W`
form a finite group `H` of unitary transformations of `W` [Coh80, proof of Lemma 3.3]. This file
shows that `H` acts primitively on `W`, so that `H S` is one of the model groups of types `3`,
`4`, `5` (`UnitaryGroup.primitive_rankTwo`), where `S` is the group of scalars: the collineation
group of `H` is `A₄`, `S₄` or `A₅`. This serves the description of the groups `E(H)` in
`ComplexImprimitiveGroups`.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Wal26b] S. Waldron, *The quaternionic reflection groups with imprimitive complexifications
  and the finite subgroups of GL(C²)*, arXiv:2611.08691.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {W : Submodule ℂ V}

open ComplexReflectionGroup

/-- A unitary transformation mapping `W` into itself maps `W` onto itself. -/
theorem mem_stab_of_forall_mem {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x ∈ W, g x ∈ W) : g ∈ stab W :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr fun x hx => hg x hx)
    (LinearEquiv.finrank_map_eq g.toLinearEquiv W)

omit [FiniteDimensional ℂ V] in
theorem mem_restrictGroup {h : W ≃ₗᵢ[ℂ] W} :
    h ∈ restrictGroup G W ↔ ∃ g : stab W, g.1 ∈ G ∧ restrictHom W g = h := by
  simp only [restrictGroup, Subgroup.mem_map, Subgroup.mem_subgroupOf]

omit [FiniteDimensional ℂ V] in
/-- Images of subspaces of `W` under restrictions. -/
theorem map_restrictHom (g : stab W) (m : Submodule ℂ W) :
    (m.map (linMap (restrictHom W g))).map W.subtype = (m.map W.subtype).map (linMap g.1) := by
  ext v
  simp only [Submodule.mem_map, linMap_apply, Submodule.subtype_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨x, hx, rfl⟩, (coe_restrictHom W g x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, coe_restrictHom W g x⟩

instance [Finite G] : Finite (restrictGroup G W) := by
  have : Finite (G.subgroupOf (stab W)) :=
    Finite.of_injective (fun g : G.subgroupOf (stab W) => (⟨g.1.1, g.2⟩ : G))
      fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  change Finite ((restrictGroup G W : Set (W ≃ₗᵢ[ℂ] W)))
  rw [restrictGroup, Subgroup.coe_map]
  exact ((Set.toFinite _).image _).to_subtype

omit [FiniteDimensional ℂ V] in
/-- A line `m` of `W` is a line of `V`. -/
theorem finrank_map_subtype {m : Submodule ℂ W} (hm : finrank ℂ m = 1) :
    finrank ℂ (m.map W.subtype) = 1 := by
  rw [Submodule.finrank_map_subtype_eq, hm]

/-- **`H` is irreducible** [Coh80, proof of Lemma 3.3]. -/
theorem isIrreducible_restrictGroup (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) :
    IsIrreducible (linMaps (restrictGroup G W : Set (W ≃ₗᵢ[ℂ] W))) := by
  intro U hU
  by_contra hcon
  push Not at hcon
  obtain ⟨hU0, hU1⟩ := hcon
  have hUd : finrank ℂ U = 1 := by
    have h1 := Submodule.finrank_le U
    have h2 : finrank ℂ U ≠ 0 := fun h => hU0 (Submodule.finrank_eq_zero.mp h)
    have h3 : finrank ℂ U ≠ 2 := fun h =>
      hU1 (Submodule.eq_top_of_finrank_eq (by rw [h, hdim]))
    rw [hdim] at h1
    omega
  obtain ⟨g, hgG, hgW, hgℓ, -⟩ := exists_map_ne_of_finrank_eq_one hG hirr hprim h𝒲 hne hdim
    (Submodule.map_subtype_le W U) (finrank_map_subtype hUd)
  set g' : stab W := ⟨g, mem_stab_of_forall_mem hgW⟩
  have hle : (U.map W.subtype).map (linMap g) ≤ U.map W.subtype := by
    rw [← map_restrictHom g' U]
    exact Submodule.map_mono (hU _ ⟨restrictHom W g', mem_restrictGroup.mpr ⟨g', hgG, rfl⟩, rfl⟩)
  exact hgℓ (Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq g.toLinearEquiv _))

/-- **`H` is primitive** [Coh80, proof of Lemma 3.3]. -/
theorem isPrimitive_restrictGroup (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) :
    IsPrimitive (linMaps (restrictGroup G W : Set (W ≃ₗᵢ[ℂ] W))) := by
  rintro ⟨𝒰, hnt, hbot, hind, htop, hmap⟩
  have h𝒰 : IsSystemOfImprimitivity (linMaps (restrictGroup G W : Set (W ≃ₗᵢ[ℂ] W))) 𝒰 :=
    ⟨hnt, hbot, hind, htop, hmap⟩
  have hirrH := isIrreducible_restrictGroup hG hirr hprim h𝒲 hne hdim
  obtain ⟨m, hm, m', hm', hmm'⟩ := hnt
  have hdis : Disjoint m m' :=
    (hind hm).mono_right (le_sSup (show m' ∈ 𝒰 \ {m} from
      ⟨hm', fun h => hmm' (Set.mem_singleton_iff.mp h).symm⟩))
  have hm1 : finrank ℂ m = 1 := by
    have h1 := Submodule.finrank_le m
    have h2 : finrank ℂ m ≠ 0 := fun h => hbot (Submodule.finrank_eq_zero.mp h ▸ hm)
    have h3 : finrank ℂ m ≠ 2 := fun h => by
      have : m = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h, hdim])
      rw [this] at hdis
      exact hbot (disjoint_top.mp hdis.symm ▸ hm')
    rw [hdim] at h1
    omega
  set ℓ := m.map W.subtype
  obtain ⟨g, hgG, hgW, hgℓ, hgℓ'⟩ := exists_map_ne_of_finrank_eq_one hG hirr hprim h𝒲 hne hdim
    (Submodule.map_subtype_le W m) (finrank_map_subtype hm1)
  set g' : stab W := ⟨g, mem_stab_of_forall_mem hgW⟩
  set h := restrictHom W g'
  have hh : h ∈ restrictGroup G W := mem_restrictGroup.mpr ⟨g', hgG, rfl⟩
  have hm₂ : m.map (linMap h) ∈ 𝒰 := hmap _ ⟨h, hh, rfl⟩ m hm
  have hℓg : ℓ.map (linMap g) = (m.map (linMap h)).map W.subtype := (map_restrictHom g' m).symm
  have hne₂ : m ≠ m.map (linMap h) := fun e => hgℓ (by rw [hℓg, ← e])
  have hortho := isOrtho_of_isIrreducible hirrH h𝒰 hm hm₂ hne₂
  refine hgℓ' (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
  · rw [hℓg]
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.mem_inf.mpr ⟨y.2, ?_⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.isOrtho_iff_inner_eq.mp hortho x hx y hy)
  · rw [LinearEquiv.finrank_map_eq g.toLinearEquiv, finrank_map_subtype hm1,
      finrank_inf_orthogonal (Submodule.map_subtype_le W m) hdim (finrank_map_subtype hm1)]

/-- **The type of `H`** ([Coh80, proof of Lemma 3.3]; [Wal26b, §2]). Let `G` be primitive over
the quaternions, with a system of imprimitivity `{W, J W}` over `ℂ` of two planes. Then there are
an orthonormal basis `e₁, e₂` of `W` and `t ∈ {3, 4, 5}` such that `H S` is the model group of
type `t`, where `S` is the group of scalars of `W`. Hence the collineation group of `H` is `A₄`,
`S₄` or `A₅`. -/
theorem exists_modelGroup (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) :
    ∃ e₁ e₂ : W, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℂ = 0 ∧ ∃ t : ℕ, (t = 3 ∨ t = 4 ∨ t = 5) ∧
      restrictGroup G W ⊔ scalars = modelGroup e₁ e₂ t := by
  have : Finite G := hG.1
  exact primitive_rankTwo hdim (isPrimitive_restrictGroup hG hirr hprim h𝒲 hne hdim)

end SymplecticReflectionGroup
