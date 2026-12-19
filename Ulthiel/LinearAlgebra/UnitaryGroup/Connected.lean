/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.Primitive

/-!
# Connectedness of invariant sets of a primitive group

Let `G` be a group of unitary maps acting primitively on `V` and `R` a nonempty `G`-stable set
of nonzero vectors. Join two vectors of `R` if they are not orthogonal. Then any two vectors of
`R` are connected by a path (`UnitaryGroup.reflTransGen_of_isPrimitive`): otherwise the spans of
the connected components are mutually orthogonal and permuted by `G`, or `R` spans a proper
invariant subspace. The argument is our own.

The Cohen classification applies this to the roots of the reflections of order three
(`SymplecticReflectionGroup.OrderThree.exists_pair_inner_ne`).
-/

@[expose] public section

open Module End Submodule
open scoped InnerProductSpace

namespace UnitaryGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Two vectors of `R` that are not orthogonal. -/
def Adj (R : Set V) (x y : V) : Prop := x ∈ R ∧ y ∈ R ∧ ⟪x, y⟫_ℂ ≠ 0

theorem Adj.symm {R : Set V} {x y : V} (h : Adj R x y) : Adj R y x :=
  ⟨h.2.1, h.1, fun h' => h.2.2 (by rw [← inner_conj_symm, h', map_zero])⟩

/-- **Connectedness.** Let `G` act primitively on `V` and let `R` be a `G`-stable set of nonzero
vectors. Then any two vectors of `R` are joined by a path of pairwise non-orthogonal
vectors of `R`. -/
theorem reflTransGen_of_isPrimitive [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {R : Set V} (hR0 : ∀ a ∈ R, a ≠ 0)
    (hRG : ∀ g ∈ G, ∀ a ∈ R, g a ∈ R) {a b : V} (ha : a ∈ R) (hb : b ∈ R) :
    Relation.ReflTransGen (Adj R) a b := by
  by_contra hab
  apply hG
  have hsymm : ∀ g ∈ G, ∀ a ∈ R, g.symm a ∈ R := fun g hg a ha => by
    rw [← LinearIsometryEquiv.coe_inv]
    exact hRG _ (G.inv_mem hg) a ha
  by_cases hspan : span ℂ R = ⊤
  swap
  · refine isImprimitive_of_map_eq (span ℂ R) ?_ hspan fun g hg => ?_
    · exact fun h => hR0 a ha ((span_eq_bot.mp h) a ha)
    · rw [Submodule.map_span]
      congr 1
      ext v
      refine ⟨?_, fun hv => ⟨g.symm v, hsymm g hg v hv, g.apply_symm_apply v⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hRG g hg w hw
  set rel := Relation.ReflTransGen (Adj R) with hrel
  have hsy : ∀ x y, rel x y → rel y x := fun x y h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hyz ih => exact Relation.ReflTransGen.head hyz.symm ih
  have hrelg : ∀ g ∈ G, ∀ x y, rel x y → rel (g x) (g y) := fun g hg x y h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hyz ih =>
      refine ih.tail ⟨hRG g hg _ hyz.1, hRG g hg _ hyz.2.1, ?_⟩
      rw [LinearIsometryEquiv.inner_map_map]
      exact hyz.2.2
  set cls : V → Submodule ℂ V := fun x => span ℂ {v | v ∈ R ∧ rel x v} with hcls
  have hmem : ∀ x ∈ R, x ∈ cls x := fun x hx => subset_span ⟨hx, Relation.ReflTransGen.refl⟩
  have horth : ∀ x y, ¬ rel x y → cls x ≤ (cls y)ᗮ := fun x y hn => by
    refine Submodule.isOrtho_span.mpr ?_
    rintro u ⟨hu, hxu⟩ v ⟨hv, hyv⟩
    by_contra h
    exact hn (hxu.trans ((Relation.ReflTransGen.single ⟨hu, hv, h⟩).trans (hsy _ _ hyv)))
  have hcls_eq : ∀ x y, rel x y → cls x = cls y := fun x y h => by
    simp only [hcls]
    congr 1
    ext v
    exact ⟨fun ⟨hv, h'⟩ => ⟨hv, (hsy _ _ h).trans h'⟩, fun ⟨hv, h'⟩ => ⟨hv, h.trans h'⟩⟩
  have hcls_map : ∀ g ∈ G, ∀ x, (cls x).map (linMap g) = cls (g x) := fun g hg x => by
    simp only [hcls, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨w, ⟨hw, hxw⟩, rfl⟩
      exact ⟨hRG g hg w hw, hrelg g hg x w hxw⟩
    · rintro ⟨hv, hxv⟩
      refine ⟨g.symm v, ⟨hsymm g hg v hv, ?_⟩, g.apply_symm_apply v⟩
      have := hrelg _ (G.inv_mem hg) _ _ hxv
      rwa [LinearIsometryEquiv.coe_inv, g.symm_apply_apply] at this
  refine ⟨{U | ∃ x ∈ R, cls x = U}, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨cls a, ⟨a, ha, rfl⟩, cls b, ⟨b, hb, rfl⟩, fun h => ?_⟩
    have h1 := horth a b hab (hmem a ha)
    rw [← h, Submodule.mem_orthogonal'] at h1
    exact hR0 a ha (inner_self_eq_zero.mp (h1 a (hmem a ha)))
  · rintro ⟨x, hx, h⟩
    exact hR0 x hx ((Submodule.mem_bot ℂ).mp (h ▸ hmem x hx))
  · rintro _ ⟨x, hx, rfl⟩
    refine Disjoint.mono_right ?_ (cls x).orthogonal_disjoint
    refine sSup_le ?_
    rintro _ ⟨⟨y, hy, rfl⟩, hyx⟩
    exact horth y x fun h => hyx (hcls_eq y x h)
  · rw [eq_top_iff, ← hspan, span_le]
    intro x hx
    exact (le_sSup (s := {U | ∃ x ∈ R, cls x = U}) ⟨x, hx, rfl⟩) (hmem x hx)
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨g x, hRG g hg x hx, (hcls_map g hg x).symm⟩

end UnitaryGroup
