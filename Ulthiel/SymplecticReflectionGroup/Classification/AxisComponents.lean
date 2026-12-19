/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Logic.Relation

/-!
# Components of a set of unit vectors under an irreducible group

Let `E` be a real inner product space of dimension `5`, `Y ⊆ E` a set of unit vectors and `T` a
set of linear isometries mapping `Y` into `Y` whose only invariant subspaces are `0` and `E`.
Call `y, y' ∈ Y` *connected* if they are joined by a chain in `Y` of consecutive non-orthogonal
vectors. Then either `Y` is connected, or any two vectors of `Y` are orthogonal or equal up to sign
(`connected_or_orthogonal`).

The proof uses the subspaces `W_k` spanned by the vectors whose component spans a subspace of
dimension at least `k`. They are invariant, since an isometry maps a component into a component.
Distinct components span orthogonal subspaces, so there is at most one component of dimension at
least `3`, and at most two of dimension `2`.

It serves the description of the axes of the reflections of order two
(`SymplecticReflectionGroup.OrderThree.IsQFrame.axisSet_cases`) in the classification of the
primitive groups of rank two (`SymplecticReflectionGroup.OrderThree.classification_four`). The
arguments are our own.
-/

@[expose] public section

open Module Submodule

namespace SymplecticReflectionGroup

namespace Components

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The step relation: two non-orthogonal vectors of `Y`. -/
def Step (Y : Set E) (u v : E) : Prop := u ∈ Y ∧ v ∈ Y ∧ inner ℝ u v ≠ 0

/-- The component of `z` in `Y`. -/
def comp (Y : Set E) (z : E) : Set E := {y | y ∈ Y ∧ Relation.ReflTransGen (Step Y) z y}

variable {Y : Set E}

theorem step_symm {u v : E} (h : Step Y u v) : Step Y v u :=
  ⟨h.2.1, h.1, by rw [real_inner_comm]; exact h.2.2⟩

theorem rtg_symm {u v : E} (h : Relation.ReflTransGen (Step Y) u v) :
    Relation.ReflTransGen (Step Y) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (step_symm hs) ih

theorem self_mem_comp {z : E} (hz : z ∈ Y) : z ∈ comp Y z := ⟨hz, Relation.ReflTransGen.refl⟩

theorem comp_subset (z : E) : comp Y z ⊆ Y := fun _ h => h.1

/-- Components are equal as soon as they share a vector. -/
theorem comp_eq_of_mem {z y : E} (hy : y ∈ comp Y z) : comp Y y = comp Y z := by
  ext x
  refine ⟨fun hx => ⟨hx.1, hy.2.trans hx.2⟩, fun hx => ⟨hx.1, (rtg_symm hy.2).trans hx.2⟩⟩

/-- A vector of `Y` not orthogonal to a member of a component lies in it. -/
theorem mem_comp_of_inner {z y y' : E} (hy : y ∈ comp Y z) (hy' : y' ∈ Y)
    (h : inner ℝ y y' ≠ 0) : y' ∈ comp Y z :=
  ⟨hy', hy.2.tail ⟨hy.1, hy', h⟩⟩

/-- Members of different components are orthogonal. -/
theorem inner_eq_zero_of_not_mem {z y y' : E} (hy : y ∈ comp Y z) (hy' : y' ∈ Y)
    (h : y' ∉ comp Y z) : inner ℝ y y' = 0 := by
  by_contra hne
  exact h (mem_comp_of_inner hy hy' hne)

/-- Two components are equal or span orthogonal subspaces. -/
theorem comp_eq_or_isOrtho (z z' : E) (hz' : z' ∈ Y) :
    comp Y z' = comp Y z ∨ span ℝ (comp Y z) ⟂ span ℝ (comp Y z') := by
  by_cases h : z' ∈ comp Y z
  · exact Or.inl (comp_eq_of_mem h)
  · right
    rw [isOrtho_span]
    intro u hu v hv
    exact inner_eq_zero_of_not_mem hu hv.1 fun hv' => h ⟨hz', hv'.2.trans (rtg_symm hv.2)⟩

/-- An isometry preserving `Y` maps a component into a component. -/
theorem map_comp {T : E →ₗᵢ[ℝ] E} (hT : ∀ y ∈ Y, T y ∈ Y) {z y : E} (hy : y ∈ comp Y z) :
    T y ∈ comp Y (T z) := by
  refine ⟨hT y hy.1, hy.2.lift (fun x => T x) fun u v h => ⟨hT u h.1, hT v h.2.1, ?_⟩⟩
  rw [LinearIsometry.inner_map_map]; exact h.2.2

variable [FiniteDimensional ℝ E]

theorem finrank_map_comp {T : E →ₗᵢ[ℝ] E} (hT : ∀ y ∈ Y, T y ∈ Y) {z : E} :
    finrank ℝ (span ℝ (comp Y z)) ≤ finrank ℝ (span ℝ (comp Y (T z))) := by
  have hle : (span ℝ (comp Y z)).map T.toLinearMap ≤ span ℝ (comp Y (T z)) := by
    rw [Submodule.map_span, span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact subset_span (map_comp hT hy)
  have := Submodule.finrank_mono hle
  rwa [← (Submodule.equivMapOfInjective _ T.injective _).finrank_eq] at this

theorem finrank_sup_of_isOrtho {U U' : Submodule ℝ E} (h : U ⟂ U') :
    finrank ℝ U + finrank ℝ U' = finrank ℝ ↥(U ⊔ U') := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq U U'
  rw [h.disjoint.eq_bot, finrank_bot, add_zero] at e
  exact e.symm

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem ne_zero_of_mem (hunit : ∀ y ∈ Y, ‖y‖ = 1) {y : E} (hy : y ∈ Y) : y ≠ 0 := fun h => by
  have := hunit y hy; rw [h, norm_zero] at this; exact zero_ne_one this

variable {T : Set (E →ₗᵢ[ℝ] E)}

/-- The subspace spanned by the vectors whose component has dimension at least `k`. -/
theorem W_eq (hT : ∀ t ∈ T, ∀ y ∈ Y, t y ∈ Y)
    (hirr : ∀ U : Submodule ℝ E, (∀ t ∈ T, ∀ u ∈ U, t u ∈ U) → U = ⊥ ∨ U = ⊤) (k : ℕ) :
    span ℝ {y | y ∈ Y ∧ k ≤ finrank ℝ (span ℝ (comp Y y))} = ⊥ ∨
      span ℝ {y | y ∈ Y ∧ k ≤ finrank ℝ (span ℝ (comp Y y))} = ⊤ := by
  refine hirr _ fun t ht u hu => ?_
  refine span_induction (p := fun u _ => t u ∈ span ℝ _) ?_ ?_ ?_ ?_ hu
  · rintro y ⟨hy, hk⟩
    exact subset_span ⟨hT t ht y hy, hk.trans (finrank_map_comp (hT t ht))⟩
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x _ hx; rw [map_smul]; exact smul_mem _ _ hx

omit [FiniteDimensional ℝ E] in
theorem mem_W_iff_bot (hunit : ∀ y ∈ Y, ‖y‖ = 1) {k : ℕ}
    (h : span ℝ {y | y ∈ Y ∧ k ≤ finrank ℝ (span ℝ (comp Y y))} = ⊥) {y : E} (hy : y ∈ Y) :
    finrank ℝ (span ℝ (comp Y y)) < k := by
  by_contra hk
  push Not at hk
  have : y ∈ span ℝ {y | y ∈ Y ∧ k ≤ finrank ℝ (span ℝ (comp Y y))} := subset_span ⟨hy, hk⟩
  rw [h, mem_bot] at this
  exact ne_zero_of_mem hunit hy this

omit [FiniteDimensional ℝ E] in
/-- A component that spans `E` is all of `Y`. -/
theorem comp_eq_of_span (hunit : ∀ y ∈ Y, ‖y‖ = 1) {z : E} (h : span ℝ (comp Y z) = ⊤) :
    comp Y z = Y := by
  refine subset_antisymm (comp_subset z) fun y hy => ?_
  by_contra hyc
  have hperp : ∀ u ∈ span ℝ (comp Y z), inner ℝ u y = 0 := by
    intro u hu
    refine span_induction (p := fun u _ => inner ℝ u y = 0) ?_ ?_ ?_ ?_ hu
    · intro x hx; exact inner_eq_zero_of_not_mem hx hy hyc
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [real_inner_smul_left, ha, mul_zero]
  have := hperp y (h ▸ mem_top)
  exact ne_zero_of_mem hunit hy (inner_self_eq_zero.mp this)

/-- **Connected or orthogonal.** -/
theorem connected_or_orthogonal (hE : finrank ℝ E = 5) (hT : ∀ t ∈ T, ∀ y ∈ Y, t y ∈ Y)
    (hirr : ∀ U : Submodule ℝ E, (∀ t ∈ T, ∀ u ∈ U, t u ∈ U) → U = ⊥ ∨ U = ⊤)
    (hunit : ∀ y ∈ Y, ‖y‖ = 1) :
    (∀ y ∈ Y, ∀ y' ∈ Y, inner ℝ y y' = 0 ∨ inner ℝ y y' ^ 2 = 1) ∨
      ∃ z ∈ Y, comp Y z = Y := by
  have hle5 : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 5 := fun U => hE ▸ Submodule.finrank_le U
  -- distinct components span orthogonal subspaces
  have hortho : ∀ y ∈ Y, ∀ y' ∈ Y, y' ∉ comp Y y → span ℝ (comp Y y) ⟂ span ℝ (comp Y y') :=
    fun y _ y' hy' hn => (comp_eq_or_isOrtho y y' hy').resolve_left fun he =>
      hn (he ▸ self_mem_comp hy')
  have hsum : ∀ y ∈ Y, ∀ y' ∈ Y, y' ∉ comp Y y → finrank ℝ (span ℝ (comp Y y)) + 
      finrank ℝ (span ℝ (comp Y y')) ≤ 5 := fun y hy y' hy' hn => by
    rw [finrank_sup_of_isOrtho (hortho y hy y' hy' hn)]; exact hle5 _
  by_cases hall : ∀ y ∈ Y, finrank ℝ (span ℝ (comp Y y)) ≤ 1
  · left
    intro y hy y' hy'
    by_cases h0 : inner ℝ y y' = 0
    · exact Or.inl h0
    right
    have hy'c := mem_comp_of_inner (self_mem_comp hy) hy' h0
    have hsp : span ℝ {y} = span ℝ (comp Y y) := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · rw [span_le, Set.singleton_subset_iff]; exact subset_span (self_mem_comp hy)
      · rw [finrank_span_singleton (ne_zero_of_mem hunit hy)]; exact hall y hy
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (hsp ▸ subset_span hy'c : y' ∈ span ℝ {y})
    have hn := hunit y' hy'
    rw [← hc, norm_smul, hunit y hy, mul_one, Real.norm_eq_abs] at hn
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit y hy]
    rw [one_pow, mul_one, ← sq_abs, hn, one_pow]
  push Not at hall
  obtain ⟨y1, hy1, hd1⟩ := hall
  right
  have hW := fun k => W_eq hT hirr k
  rcases hW 3 with h3 | h3
  · exfalso
    have hlt3 := fun y (hy : y ∈ Y) => mem_W_iff_bot hunit h3 hy
    rcases hW 2 with h2 | h2
    · exact absurd (mem_W_iff_bot hunit h2 hy1) (by omega)
    by_cases hS : ∀ y ∈ Y, 2 ≤ finrank ℝ (span ℝ (comp Y y)) → y ∈ comp Y y1
    · have hle : span ℝ {y | y ∈ Y ∧ 2 ≤ finrank ℝ (span ℝ (comp Y y))} ≤ span ℝ (comp Y y1) :=
        span_le.mpr fun y hy => subset_span (hS y hy.1 hy.2)
      rw [h2] at hle
      have := Submodule.finrank_mono hle
      rw [finrank_top, hE] at this
      have := hlt3 y1 hy1
      omega
    push Not at hS
    obtain ⟨y2, hy2, hd2, hn2⟩ := hS
    have hS2 : ∀ y ∈ Y, 2 ≤ finrank ℝ (span ℝ (comp Y y)) → y ∈ comp Y y1 ∨ y ∈ comp Y y2 := by
      intro y hy hdy
      by_contra hc
      push Not at hc
      have o1 := hortho y1 hy1 y hy hc.1
      have o2 := hortho y2 hy2 y hy hc.2
      have o : span ℝ (comp Y y1) ⊔ span ℝ (comp Y y2) ⟂ span ℝ (comp Y y) :=
        isOrtho_sup_left.mpr ⟨o1, o2⟩
      have e1 := finrank_sup_of_isOrtho o
      rw [← finrank_sup_of_isOrtho (hortho y1 hy1 y2 hy2 hn2)] at e1
      have := hle5 (span ℝ (comp Y y1) ⊔ span ℝ (comp Y y2) ⊔ span ℝ (comp Y y))
      omega
    have hle : span ℝ {y | y ∈ Y ∧ 2 ≤ finrank ℝ (span ℝ (comp Y y))} ≤
        span ℝ (comp Y y1) ⊔ span ℝ (comp Y y2) := by
      refine span_le.mpr fun y hy => ?_
      rcases hS2 y hy.1 hy.2 with h | h
      · exact mem_sup_left (subset_span h)
      · exact mem_sup_right (subset_span h)
    rw [h2] at hle
    have := Submodule.finrank_mono hle
    rw [finrank_top, hE, ← finrank_sup_of_isOrtho (hortho y1 hy1 y2 hy2 hn2)] at this
    have := hlt3 y1 hy1
    have := hlt3 y2 hy2
    omega
  · obtain ⟨y3, hy3, hd3⟩ : ∃ y ∈ Y, 3 ≤ finrank ℝ (span ℝ (comp Y y)) := by
      by_contra hc
      push Not at hc
      have : {y | y ∈ Y ∧ 3 ≤ finrank ℝ (span ℝ (comp Y y))} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => absurd hy.2 (by have := hc y hy.1; omega)
      rw [this, span_empty] at h3
      have := finrank_top ℝ E
      rw [← h3, finrank_bot, hE] at this
      omega
    have hS3 : ∀ y ∈ Y, 3 ≤ finrank ℝ (span ℝ (comp Y y)) → y ∈ comp Y y3 := by
      intro y hy hdy
      by_contra hc
      have := hsum y3 hy3 y hy hc
      omega
    have hle : span ℝ {y | y ∈ Y ∧ 3 ≤ finrank ℝ (span ℝ (comp Y y))} ≤ span ℝ (comp Y y3) :=
      span_le.mpr fun y hy => subset_span (hS3 y hy.1 hy.2)
    rw [h3, top_le_iff] at hle
    exact ⟨y3, hy3, comp_eq_of_span hunit hle⟩

end Components

end SymplecticReflectionGroup
