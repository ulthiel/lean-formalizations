/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Basic
public import Ulthiel.LinearAlgebra.Irreducible
public import Ulthiel.ComplexReflectionGroup.Classification.Decomposition

/-!
# Complex and proper symplectic groups

Let `V` be a finite-dimensional complex inner product space with a quaternionic structure `J`.
The `J`-stable subspaces of `V` are its quaternionic subspaces. A set `S` of linear maps commuting
with `J` is *symplectically irreducible* if `0` and `V` are the only `J`-stable subspaces invariant
under `S`; this is irreducibility of the corresponding quaternionic group [Coh80, §1]. Following
[Coh80, §1], `S` is *complex* if there is an `S`-invariant complex subspace `W` with
`V = W ⊕ J W`, and *proper* otherwise.

A symplectically irreducible proper set acts irreducibly on `V` [Coh80, Proposition 1.2 (i)],
whereas a complex set on `V ≠ 0` does not (`SymplecticReflectionGroup.isIrreducible_iff`).

A symplectically irreducible complex set of unitary transformations even has an invariant
subspace `W` with `J W = Wᗮ`, that is, a Lagrangian subspace for `ω_J`
(`SymplecticReflectionGroup.exists_lagrangian`). For a symplectically irreducible complex
symplectic reflection group `G`, the restriction to `W` is injective on `G`, and its image is an
irreducible unitary reflection group (`SymplecticReflectionGroup.restrictGroup_of_lagrangian`).
So the complex groups come from the Shephard–Todd classification.

Used for the complex groups in the classification (`SymplecticReflectionGroup.classification`). The
Lagrangian refinement is our own; [Coh80, §1] only asks for `V = W ⊕ J W`.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule
open scoped InnerProductSpace

namespace QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : QuaternionicStructure V)

/-- The image `J W` of a complex subspace `W`. -/
noncomputable def mapSubmodule (W : Submodule ℂ V) : Submodule ℂ V := W.map J.toLinearMap

theorem mem_mapSubmodule {W : Submodule ℂ V} {x : V} : x ∈ J.mapSubmodule W ↔ J x ∈ W := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [J.map_map]
    exact W.neg_mem hy
  · intro h
    refine ⟨-J x, W.neg_mem h, ?_⟩
    rw [J.map_neg, J.map_map, neg_neg]

theorem map_mem_mapSubmodule {W : Submodule ℂ V} {x : V} (hx : x ∈ W) : J x ∈ J.mapSubmodule W :=
  ⟨x, hx, rfl⟩

@[simp] theorem mapSubmodule_mapSubmodule (W : Submodule ℂ V) :
    J.mapSubmodule (J.mapSubmodule W) = W := by
  ext x
  rw [mem_mapSubmodule, mem_mapSubmodule, J.map_map]
  exact ⟨fun h => by simpa using W.neg_mem h, W.neg_mem⟩

theorem mapSubmodule_mono {W W' : Submodule ℂ V} (h : W ≤ W') :
    J.mapSubmodule W ≤ J.mapSubmodule W' := fun _ hx => h ((J.mem_mapSubmodule).mp hx) |>
  (J.mem_mapSubmodule).mpr

theorem mapSubmodule_inf (W W' : Submodule ℂ V) :
    J.mapSubmodule (W ⊓ W') = J.mapSubmodule W ⊓ J.mapSubmodule W' := by
  ext x
  simp only [mem_mapSubmodule, Submodule.mem_inf]

theorem mapSubmodule_sup (W W' : Submodule ℂ V) :
    J.mapSubmodule (W ⊔ W') = J.mapSubmodule W ⊔ J.mapSubmodule W' :=
  Submodule.map_sup W W' J.toLinearMap

@[simp] theorem mapSubmodule_top : J.mapSubmodule ⊤ = ⊤ := by
  ext x
  simp [mem_mapSubmodule]

@[simp] theorem mapSubmodule_bot : J.mapSubmodule ⊥ = ⊥ := by
  ext x
  rw [mem_mapSubmodule, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun h => by simpa using congrArg J h, fun h => by rw [h, J.map_zero]⟩

/-- `J` preserves dimensions. -/
theorem finrank_mapSubmodule (W : Submodule ℂ V) :
    finrank ℂ (J.mapSubmodule W) = finrank ℂ W := by
  have hinj : Function.Injective J.toLinearMap := fun x y h => by
    have := congrArg J h
    simpa using this
  let e : W ≃+ J.mapSubmodule W :=
    { toFun := fun x => ⟨J x, J.map_mem_mapSubmodule x.2⟩
      invFun := fun y => ⟨-J y, W.neg_mem ((J.mem_mapSubmodule).mp y.2)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have := rank_eq_of_equiv_equiv (starRingEnd ℂ) e ⟨star_injective, fun z => ⟨star z, star_star z⟩⟩
    (fun c x => Subtype.ext (by simp [e]))
  simp only [finrank, this]

/-- A subspace is `J`-stable if `J` maps it into itself; these are the quaternionic subspaces. -/
def IsStable (W : Submodule ℂ V) : Prop := ∀ x ∈ W, J x ∈ W

theorem isStable_iff (W : Submodule ℂ V) : J.IsStable W ↔ J.mapSubmodule W ≤ W := by
  refine ⟨fun h x hx => ?_, fun h x hx => h (J.map_mem_mapSubmodule hx)⟩
  have := h _ ((J.mem_mapSubmodule).mp hx)
  simpa using W.neg_mem this

theorem isStable_inf (W : Submodule ℂ V) : J.IsStable (W ⊓ J.mapSubmodule W) := by
  rintro x ⟨hx, hx'⟩
  exact ⟨(J.mem_mapSubmodule).mp hx', J.map_mem_mapSubmodule hx⟩

theorem isStable_sup (W : Submodule ℂ V) : J.IsStable (W ⊔ J.mapSubmodule W) := by
  rw [isStable_iff, mapSubmodule_sup, mapSubmodule_mapSubmodule, sup_comm]

end QuaternionicStructure

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : QuaternionicStructure V)

/-- A set `S` of linear maps is *symplectically irreducible* if `0` and `V` are the only
`J`-stable subspaces invariant under every element of `S`. For maps commuting with `J`, this is
irreducibility of the corresponding quaternionic group [Coh80, §1]. -/
def IsSymplecticallyIrreducible (S : Set (End ℂ V)) : Prop :=
  ∀ E : Submodule ℂ V, J.IsStable E → (∀ g ∈ S, E.map g ≤ E) → E = ⊥ ∨ E = ⊤

/-- A set `S` of linear maps is *complex* if there is a subspace `W` invariant under every element
of `S` with `V = W ⊕ J W` [Coh80, §1]. Otherwise it is *proper*. -/
def IsComplex (S : Set (End ℂ V)) : Prop :=
  ∃ W : Submodule ℂ V, (∀ g ∈ S, W.map g ≤ W) ∧ W ⊓ J.mapSubmodule W = ⊥ ∧
    W ⊔ J.mapSubmodule W = ⊤

variable {J}

/-- The image under `J` of an invariant subspace is invariant. -/
theorem map_mapSubmodule_le {S : Set (End ℂ V)} (hS : ∀ g ∈ S, ∀ x, J (g x) = g (J x))
    {W : Submodule ℂ V} (hW : ∀ g ∈ S, W.map g ≤ W) :
    ∀ g ∈ S, (J.mapSubmodule W).map g ≤ J.mapSubmodule W := by
  rintro g hg _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  change g (J y) ∈ J.mapSubmodule W
  rw [← hS g hg]
  exact J.map_mem_mapSubmodule (hW g hg ⟨y, hy, rfl⟩)

/-- **Proper groups are irreducible** [Coh80, Proposition 1.2 (i)]. A symplectically irreducible
set of linear maps commuting with `J` acts irreducibly on `V` unless it is complex.

[Coh80] states this for finite groups and argues with an invariant subspace of minimal
dimension; neither is needed. -/
theorem isIrreducible_of_not_isComplex {S : Set (End ℂ V)} (hS : ∀ g ∈ S, ∀ x, J (g x) = g (J x))
    (hirr : IsSymplecticallyIrreducible J S) (hc : ¬ IsComplex J S) : IsIrreducible S := by
  intro W hW
  have hJW := map_mapSubmodule_le hS hW
  have hinf : ∀ g ∈ S, (W ⊓ J.mapSubmodule W).map g ≤ W ⊓ J.mapSubmodule W := fun g hg =>
    (Submodule.map_inf_le g).trans (inf_le_inf (hW g hg) (hJW g hg))
  have hsup : ∀ g ∈ S, (W ⊔ J.mapSubmodule W).map g ≤ W ⊔ J.mapSubmodule W := fun g hg => by
    rw [Submodule.map_sup]
    exact sup_le_sup (hW g hg) (hJW g hg)
  rcases hirr _ (J.isStable_sup W) hsup with h | h
  · left
    exact eq_bot_iff.mpr (h ▸ le_sup_left)
  rcases hirr _ (J.isStable_inf W) hinf with h' | h'
  · exact absurd ⟨W, hW, h', h⟩ hc
  · right
    exact eq_top_iff.mpr (h' ▸ inf_le_left)

/-- A complex set of linear maps on `V ≠ 0` does not act irreducibly. -/
theorem not_isIrreducible_of_isComplex [Nontrivial V] {S : Set (End ℂ V)} (hc : IsComplex J S) :
    ¬ IsIrreducible S := by
  obtain ⟨W, hW, hinf, hsup⟩ := hc
  intro hirr
  rcases hirr W hW with h | h
  · rw [h, J.mapSubmodule_bot, sup_bot_eq] at hsup
    exact bot_ne_top hsup
  · rw [h, J.mapSubmodule_top, inf_top_eq] at hinf
    exact top_ne_bot hinf

/-- For a symplectically irreducible set of linear maps commuting with `J` on `V ≠ 0`,
irreducibility on `V` is the same as being proper [Coh80, Proposition 1.2 (i)]. -/
theorem isIrreducible_iff [Nontrivial V] {S : Set (End ℂ V)}
    (hS : ∀ g ∈ S, ∀ x, J (g x) = g (J x)) (hirr : IsSymplecticallyIrreducible J S) :
    IsIrreducible S ↔ ¬ IsComplex J S :=
  ⟨fun h hc => not_isIrreducible_of_isComplex hc h, isIrreducible_of_not_isComplex hS hirr⟩


/-! ### Invariant Lagrangian subspaces -/

open UnitaryGroup

variable [FiniteDimensional ℂ V]

/-- A unitary transformation which maps `W` into itself commutes with the orthogonal projection
onto `W`. -/
theorem starProjection_comm {W : Submodule ℂ V} {g : V ≃ₗᵢ[ℂ] V} (hg : W.map (linMap g) ≤ W)
    (x : V) : W.starProjection (g x) = g (W.starProjection x) := by
  have heq : W.map (linMap g) = W :=
    Submodule.eq_of_le_of_finrank_eq hg (LinearEquiv.finrank_map_eq g.toLinearEquiv W)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hg ⟨_, W.starProjection_apply_mem x, rfl⟩) fun w hw => ?_
  rw [← heq] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  rw [linMap_apply, ← map_sub, LinearIsometryEquiv.inner_map_map]
  exact W.starProjection_inner_eq_zero x w' hw'

/-- **Complex groups have an invariant Lagrangian subspace.** Let `S` be a symplectically
irreducible complex set of unitary transformations commuting with `J`. Then there is an
`S`-invariant subspace `W` with `J W = Wᗮ`; equivalently, `V = W ⊕ J W` and `ω_J` vanishes on `W`.

[Coh80, §1] only asks for an invariant `W` with `V = W ⊕ J W`. The proof modifies such a `W`,
which is irreducible, by the graph of `x ↦ c J P J x`, where `P` is the orthogonal projection onto
`W`, `(P J)² = μ` on `W` by Schur's lemma, and `1 - 2c - μ c² = 0`. -/
theorem exists_lagrangian {S : Set (V ≃ₗᵢ[ℂ] V)} (hS : ∀ g ∈ S, ∀ x, J (g x) = g (J x))
    (hirr : IsSymplecticallyIrreducible J (linMaps S)) (hc : IsComplex J (linMaps S)) :
    ∃ W : Submodule ℂ V, (∀ g ∈ S, W.map (linMap g) ≤ W) ∧ J.mapSubmodule W = Wᗮ := by
  have hS' : ∀ g ∈ linMaps S, ∀ x, J (g x) = g (J x) := by
    rintro _ ⟨g, hg, rfl⟩ x
    exact hS g hg x
  obtain ⟨W₀, hW₀', hinf, hsup⟩ := hc
  have hW₀ : ∀ g ∈ S, W₀.map (linMap g) ≤ W₀ := fun g hg => hW₀' _ ⟨g, hg, rfl⟩
  -- Dimensions: `finrank V = 2 n` with `n = finrank W₀`.
  have hdim : finrank ℂ V = 2 * finrank ℂ W₀ := by
    have := Submodule.finrank_sup_add_finrank_inf_eq W₀ (J.mapSubmodule W₀)
    rw [hsup, hinf, finrank_bot, finrank_top, J.finrank_mapSubmodule] at this
    omega
  -- `W₀` is irreducible.
  have hW₀irr : ∀ E ≤ W₀, (∀ g ∈ S, E.map (linMap g) ≤ E) → E = ⊥ ∨ E = W₀ := by
    intro E hE hEinv
    have hEinv' : ∀ g ∈ linMaps S, E.map g ≤ E := by
      rintro _ ⟨g, hg, rfl⟩; exact hEinv g hg
    have hsupE : ∀ g ∈ linMaps S, (E ⊔ J.mapSubmodule E).map g ≤ E ⊔ J.mapSubmodule E :=
      fun g hg => by
        rw [Submodule.map_sup]
        exact sup_le_sup (hEinv' g hg) (map_mapSubmodule_le hS' hEinv' g hg)
    rcases hirr _ (J.isStable_sup E) hsupE with h | h
    · left; exact eq_bot_iff.mpr (h ▸ le_sup_left)
    · right
      refine Submodule.eq_of_le_of_finrank_le hE ?_
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq E (J.mapSubmodule E)
      rw [h, finrank_top, J.finrank_mapSubmodule] at h1
      omega
  -- The projection `P` onto `W₀` and `K = P J`.
  set P := W₀.starProjection with hPdef
  have hPmem : ∀ x, P x ∈ W₀ := fun x => by
    rw [hPdef, Submodule.starProjection_apply]; exact Submodule.coe_mem _
  have hPself : ∀ x ∈ W₀, P x = x := fun x hx => Submodule.starProjection_eq_self_iff.mpr hx
  have hPsymm : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
    Submodule.inner_starProjection_left_eq_right W₀
  have hgP : ∀ g ∈ S, ∀ x, P (g x) = g (P x) := fun g hg x => starProjection_comm (hW₀ g hg) x
  have hKW : ∀ x y, y ∈ W₀ → ⟪J x, y⟫_ℂ = ⟪P (J x), y⟫_ℂ := by
    intro x y hy
    rw [hPsymm, hPself y hy]
  have halt : ∀ x y, ⟪J y, x⟫_ℂ = -⟪J x, y⟫_ℂ := by
    intro x y
    have := LinearMap.IsAlt.neg J.symplecticForm_isAlt x y
    simp only [QuaternionicStructure.symplecticForm_apply] at this
    linear_combination -this
  -- Schur: `(P J)² = μ` on `W₀`.
  have hmaps : ∀ g ∈ S, ∀ x ∈ W₀, linMap g x ∈ W₀ := fun g hg x hx => hW₀ g hg ⟨x, hx, rfl⟩
  have hK2 : ∃ μ : ℂ, ∀ x ∈ W₀, P (J (P (J x))) = μ • x := by
    rcases subsingleton_or_nontrivial W₀ with hsub | hnt
    · refine ⟨0, fun x hx => ?_⟩
      have : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W₀) 0)
      simp [this]
    let K2 : V →ₗ[ℂ] V := P.toLinearMap.comp (J.toLinearMap.comp
      (P.toLinearMap.comp J.toLinearMap))
    have hK2mem : ∀ x ∈ W₀, K2 x ∈ W₀ := fun x _ => hPmem _
    let Sr : Set (End ℂ W₀) := {f | ∃ g, ∃ hg : g ∈ S, f = (linMap g).restrict (hmaps g hg)}
    have hSr : IsIrreducible Sr := by
      intro E hE
      have hEinv : ∀ g ∈ S, (E.map W₀.subtype).map (linMap g) ≤ E.map W₀.subtype := by
        rintro g hg _ ⟨_, ⟨⟨y, hy⟩, hyE, rfl⟩, rfl⟩
        have := hE _ ⟨g, hg, rfl⟩ ⟨⟨y, hy⟩, hyE, rfl⟩
        exact ⟨_, this, rfl⟩
      rcases hW₀irr _ (Submodule.map_subtype_le W₀ E) hEinv with h | h
      · left
        exact Submodule.map_injective_of_injective W₀.injective_subtype
          (h.trans (Submodule.map_bot _).symm)
      · right
        rw [eq_top_iff]
        rintro ⟨y, hy⟩ -
        rw [← h] at hy
        obtain ⟨z, hz, hzy⟩ := hy
        rwa [show z = ⟨y, _⟩ from Subtype.ext hzy] at hz
    obtain ⟨μ, hμ⟩ := exists_eq_smul_of_isIrreducible hSr (f := K2.restrict hK2mem) (by
      rintro _ ⟨g, hg, rfl⟩
      refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
      change P (J (P (J (g x)))) = g (P (J (P (J x))))
      rw [hS g hg, hgP g hg, hS g hg, hgP g hg])
    exact ⟨μ, fun x hx => congrArg Subtype.val (hμ ⟨x, hx⟩)⟩
  obtain ⟨μ, hμ⟩ := hK2
  -- A root `c` of `1 - 2 c - μ c² = 0`.
  obtain ⟨c, hcroot⟩ : ∃ c : ℂ, 1 - 2 * c - μ * c ^ 2 = 0 := by
    by_cases hμ0 : μ = 0
    · exact ⟨1 / 2, by rw [hμ0]; ring⟩
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (-μ) (-2) 1) two_pos
      obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (neg_ne_zero.mpr hμ0) ⟨s, by rw [← hs]; ring⟩
      exact ⟨x, by linear_combination hx⟩
  -- The graph `W = {x + c J P J x}`.
  let M : V →ₗ[ℂ] V := LinearMap.id + c • J.toLinearMap.comp (P.toLinearMap.comp J.toLinearMap)
  have hM : ∀ x, M x = x + c • J (P (J x)) := fun x => rfl
  let L : W₀ →ₗ[ℂ] V := M.comp W₀.subtype
  set W := LinearMap.range L with hWdef
  have hmemW : ∀ v ∈ W, ∃ x ∈ W₀, v = x + c • J (P (J x)) := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h
    have h' : x = -(c • J (P (J x))) := eq_neg_of_add_eq_zero_left h
    have hxJ : x ∈ J.mapSubmodule W₀ := by
      rw [h']
      refine (J.mapSubmodule W₀).neg_mem ((J.mapSubmodule W₀).smul_mem _ ?_)
      exact J.map_mem_mapSubmodule (hPmem _)
    have : x ∈ W₀ ⊓ J.mapSubmodule W₀ := ⟨hx, hxJ⟩
    rw [hinf, Submodule.mem_bot] at this
    exact Subtype.ext this
  have hfinW : finrank ℂ W = finrank ℂ W₀ := LinearMap.finrank_range_of_inj hLinj
  refine ⟨W, ?_, ?_⟩
  · -- Invariance.
    rintro g hg _ ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    refine ⟨⟨g x, hmaps g hg x hx⟩, ?_⟩
    change g x + c • J (P (J (g x))) = g (x + c • J (P (J x)))
    rw [hS g hg, hgP g hg, hS g hg, map_add, map_smul]
  · -- `J W ⊆ Wᗮ`, and both have dimension `n`.
    have hiso : ∀ u ∈ W, ∀ v ∈ W, ⟪J u, v⟫_ℂ = 0 := by
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := hmemW u hu
      obtain ⟨y, hy, rfl⟩ := hmemW v hv
      have hkW : ∀ z, P (J z) ∈ W₀ := fun z => hPmem _
      have hA : ∀ u v, ⟪u, J v⟫_ℂ = -⟪v, J u⟫_ℂ := by
        intro u v
        have := J.inner_map_map (J v) u
        rw [J.map_map, inner_neg_left] at this
        exact this.symm
      have e1 : ⟪J x, y⟫_ℂ = ⟪P (J x), y⟫_ℂ := hKW x y hy
      have h7 : ⟪P (J y), x⟫_ℂ = -⟪P (J x), y⟫_ℂ := by rw [← hKW y x hx, halt, e1]
      have e2 : ⟪J x, J (P (J y))⟫_ℂ = -⟪P (J x), y⟫_ℂ := by rw [J.inner_map_map, h7]
      have e3 : ⟪J (J (P (J x))), y⟫_ℂ = -⟪P (J x), y⟫_ℂ := by
        rw [J.map_map, inner_neg_left]
      have e4 : ⟪J (J (P (J x))), J (P (J y))⟫_ℂ = -μ * ⟪P (J x), y⟫_ℂ := by
        have h6 : ⟪J (P (J x)), P (J y)⟫_ℂ = ⟪P (J (P (J x))), P (J y)⟫_ℂ := hKW _ _ (hkW y)
        calc ⟪J (J (P (J x))), J (P (J y))⟫_ℂ = -⟪P (J x), J (P (J y))⟫_ℂ := by
              rw [J.map_map, inner_neg_left]
          _ = ⟪P (J y), J (P (J x))⟫_ℂ := by rw [hA]; ring
          _ = starRingEnd ℂ ⟪P (J (P (J x))), P (J y)⟫_ℂ := by rw [← h6, inner_conj_symm]
          _ = starRingEnd ℂ (starRingEnd ℂ μ * starRingEnd ℂ ⟪P (J y), x⟫_ℂ) := by
              rw [hμ x hx, inner_smul_left, ← inner_conj_symm x (P (J y))]
          _ = -μ * ⟪P (J x), y⟫_ℂ := by
              rw [h7]; simp only [map_mul, map_neg, starRingEnd_self_apply]; ring
      simp only [QuaternionicStructure.map_add, QuaternionicStructure.map_smul, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, starRingEnd_self_apply]
      rw [e1, e2, e3, e4]
      linear_combination (⟪P (J x), y⟫_ℂ) * hcroot
    have hle : J.mapSubmodule W ≤ Wᗮ := by
      rintro z hz
      rw [Submodule.mem_orthogonal]
      intro v hv
      have := hiso _ ((J.mem_mapSubmodule).mp hz) v hv
      rw [J.map_map, inner_neg_left, neg_eq_zero] at this
      rw [← inner_conj_symm, this, map_zero]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have := Submodule.finrank_add_finrank_orthogonal W
    rw [J.finrank_mapSubmodule, hfinW]
    omega


/-! ### Complex groups and unitary reflection groups -/

open ComplexReflectionGroup

/-- The restriction to `W` of the elements of `G` mapping `W` onto itself. -/
noncomputable def restrictGroup (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (W : Submodule ℂ V) :
    Subgroup (W ≃ₗᵢ[ℂ] W) :=
  (G.subgroupOf (stab W)).map (restrictHom W)

/-- For a unitary transformation `r` commuting with `J` and mapping `W` onto itself, where
`V = W ⊕ J W`, the rank of `1 - r` is twice the rank of `1 - r|_W`. -/
theorem finrank_range_restrict {W : Submodule ℂ V} (hinf : W ⊓ J.mapSubmodule W = ⊥)
    (hsup : W ⊔ J.mapSubmodule W = ⊤) (r : stab W) (hr : ∀ x, J (r.1 x) = r.1 (J x)) :
    finrank ℂ (LinearMap.range (1 - linMap r.1)) =
      2 * finrank ℂ (LinearMap.range (1 - linMap (restrictHom W r))) := by
  set f := 1 - linMap r.1
  have hf : ∀ x, f x = x - r.1 x := fun x => rfl
  have hfJ : ∀ x, J (f x) = f (J x) := fun x => by rw [hf, hf, J.toLinearMap.map_sub, hr]
  have hfW : W.map f ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hf]
    have h : r.1 x ∈ W.map (linMap r.1) := ⟨x, hx, rfl⟩
    rw [mem_stab.mp r.2] at h
    exact W.sub_mem hx h
  have hJ : (J.mapSubmodule W).map f = J.mapSubmodule (W.map f) := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, hfJ y⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨J y, ⟨y, hy, rfl⟩, (hfJ y).symm⟩
  have hrange : LinearMap.range f = W.map f ⊔ J.mapSubmodule (W.map f) := by
    rw [LinearMap.range_eq_map, ← hsup, Submodule.map_sup, hJ]
  have hinf' : W.map f ⊓ J.mapSubmodule (W.map f) = ⊥ :=
    eq_bot_iff.mpr (hinf ▸ inf_le_inf hfW (J.mapSubmodule_mono hfW))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W.map f) (J.mapSubmodule (W.map f))
  rw [← hrange, hinf', finrank_bot, J.finrank_mapSubmodule] at h1
  have h2 : (LinearMap.range (1 - linMap (restrictHom W r))).map W.subtype = W.map f := by
    ext z
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, u.2, by simp [f]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, by simp [f]⟩
  rw [← h2, Submodule.finrank_map_subtype_eq] at h1
  omega

/-- **Complex symplectic reflection groups are unitary reflection groups** [Coh80, §1]. Let `G` be
a symplectically irreducible symplectic reflection group and `W` a `G`-invariant subspace with
`J W = Wᗮ` (`SymplecticReflectionGroup.exists_lagrangian`). Then an element of `G` is determined
by its restriction to `W`, and the restriction of `G` to `W` is an irreducible unitary reflection
group. -/
theorem restrictGroup_of_lagrangian {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G) (hirr : IsSymplecticallyIrreducible J (linMaps G))
    {W : Submodule ℂ V} (hW : ∀ g ∈ G, W.map (linMap g) ≤ W) (hL : J.mapSubmodule W = Wᗮ) :
    (∀ g ∈ G, (∀ w ∈ W, g w = w) → g = 1) ∧ IsUnitaryReflectionGroup (restrictGroup G W) ∧
      IsIrreducible (linMaps (restrictGroup G W : Set (W ≃ₗᵢ[ℂ] W))) := by
  have hinf : W ⊓ J.mapSubmodule W = ⊥ := hL ▸ Submodule.inf_orthogonal_eq_bot W
  have hsup : W ⊔ J.mapSubmodule W = ⊤ := hL ▸ Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hJG := hG.2.1
  have hstab : ∀ g ∈ G, g ∈ stab W := fun g hg =>
    Submodule.eq_of_le_of_finrank_eq (hW g hg) (LinearEquiv.finrank_map_eq g.toLinearEquiv W)
  have hdim : finrank ℂ V = 2 * finrank ℂ W := by
    have := Submodule.finrank_sup_add_finrank_inf_eq W (J.mapSubmodule W)
    rw [hsup, hinf, finrank_bot, finrank_top, J.finrank_mapSubmodule] at this
    omega
  refine ⟨fun g hg hfix => ?_, ⟨?_, ?_⟩, ?_⟩
  · -- Injectivity.
    ext v
    have hv : v ∈ W ⊔ J.mapSubmodule W := hsup ▸ Submodule.mem_top
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    have hz' : g z = z := by
      have h1 := hfix _ ((J.mem_mapSubmodule).mp hz)
      have e : z = -J (J z) := by simp
      rw [e, _root_.map_neg, ← hJG g hg, h1]
    simp [map_add, hfix w hw, hz']
  · -- Finiteness.
    have : Finite G := hG.1
    have : Finite (G.subgroupOf (stab W)) :=
      Finite.of_injective (fun g : G.subgroupOf (stab W) => (⟨g.1.1, g.2⟩ : G))
        fun a b e => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val e))
    exact Finite.of_surjective _ ((restrictHom W).subgroupMap_surjective _)
  · -- Generation by reflections.
    set R' : Set (stab W) := {r | r.1 ∈ G ∧ IsSymplecticReflection (linMap r.1)}
    have hsub : G.subgroupOf (stab W) = Subgroup.closure R' := by
      have hinj : Function.Injective (stab W).subtype := Subgroup.subtype_injective _
      have hmap : (Subgroup.closure R').map (stab W).subtype = G := by
        rw [MonoidHom.map_closure]
        conv_rhs => rw [← hG.2.2]
        congr 1
        ext g
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hg; exact ⟨⟨g, hstab g hg.1⟩, hg, rfl⟩
      rw [Subgroup.subgroupOf, ← hmap, Subgroup.comap_map_eq_self_of_injective hinj]
    have hH : restrictGroup G W = Subgroup.closure (restrictHom W '' R') := by
      rw [restrictGroup, hsub, MonoidHom.map_closure]
    refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_
    conv_lhs => rw [hH]
    rw [Subgroup.closure_le]
    rintro _ ⟨r, hr, rfl⟩
    refine Subgroup.subset_closure ⟨hH ▸ Subgroup.subset_closure ⟨r, hr, rfl⟩, ?_⟩
    have hfin : IsOfFinOrder r := by
      have : IsOfFinOrder r.1 := (isOfFinOrder_linMap_iff _).mp hr.2.1
      rw [← orderOf_pos_iff, ← Subgroup.orderOf_coe]
      exact orderOf_pos_iff.mpr this
    refine ⟨(isOfFinOrder_linMap_iff _).mpr ((restrictHom W).isOfFinOrder hfin), ?_⟩
    have := finrank_range_restrict hinf hsup r (hJG r.1 hr.1)
    rw [hr.2.2] at this
    omega
  · -- Irreducibility.
    intro E hE
    set E' := E.map W.subtype
    have hE' : ∀ g ∈ G, E'.map (linMap g) ≤ E' := by
      rintro g hg _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have := hE _ ⟨restrictHom W ⟨g, hstab g hg⟩, ⟨⟨g, hstab g hg⟩, hg, rfl⟩, rfl⟩
        ⟨u, hu, rfl⟩
      exact ⟨_, this, by simp⟩
    have hE'' : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), E'.map g ≤ E' := by
      rintro _ ⟨g, hg, rfl⟩; exact hE' g hg
    have hS' : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), ∀ x, J (g x) = g (J x) := by
      rintro _ ⟨g, hg, rfl⟩ x; exact hJG g hg x
    have hsupE : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)),
        (E' ⊔ J.mapSubmodule E').map g ≤ E' ⊔ J.mapSubmodule E' := fun g hg => by
      rw [Submodule.map_sup]
      exact sup_le_sup (hE'' g hg) (map_mapSubmodule_le hS' hE'' g hg)
    rcases hirr _ (J.isStable_sup E') hsupE with h | h
    · left
      have : E' = ⊥ := eq_bot_iff.mpr (h ▸ le_sup_left)
      exact Submodule.map_injective_of_injective W.injective_subtype
        (this.trans (Submodule.map_bot _).symm)
    · right
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq E' (J.mapSubmodule E')
      rw [h, finrank_top, J.finrank_mapSubmodule, Submodule.finrank_map_subtype_eq] at h1
      exact Submodule.eq_top_of_finrank_eq (by
        have := Submodule.finrank_le E
        omega)

end SymplecticReflectionGroup
