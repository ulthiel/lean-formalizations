/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.PrimitiveRankThree

/-!
# Decomposition into irreducible reflection groups

Let `G` be a finite unitary reflection group in `V`. Call two root lines of `G` adjacent if they
are not orthogonal, and let `U₁, …, U_k` be the spans of the connected components of the root
lines. Then [LT, Theorem 1.27]:

* the `Uᵢ` are pairwise orthogonal and invariant under `G`, and `G` fixes the orthogonal complement
  of `U₁ + ⋯ + U_k` pointwise;
* the reflections of `G` with root in `Uᵢ` generate a subgroup `Gᵢ` which fixes `Uᵢᗮ` pointwise,
  and `G = G₁ ⋯ G_k` with `Gᵢ` and `Gⱼ` commuting for `i ≠ j`;
* the restriction of `Gᵢ` to `Uᵢ` is a unitary reflection group acting irreducibly on `Uᵢ`, and an
  element of `Gᵢ` is determined by its restriction to `Uᵢ`.

The proof uses two facts about a unitary reflection `r` with root line `ℓ`: the fixed space of `r`
is `ℓᗮ`, and a subspace `W` with `rW ⊆ W` contains `ℓ` or is orthogonal to `ℓ`. Reflections with
orthogonal roots commute, and a reflection of `G` permutes the root lines and preserves
adjacency, so it maps each component to itself.

This reduces the classification of Shephard and Todd to irreducible groups
(`ComplexReflectionGroup.shephardTodd_of_isUnitaryReflectionGroup`). [LT] obtain the subspaces
`Uᵢ` from Maschke's theorem; here they are the spans of the components of the root lines.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Reflections

/-- The fixed vectors of a unitary transformation are orthogonal to the image of `1 - r`. -/
theorem inner_sub_eq_zero_of_fixed (r : V ≃ₗᵢ[ℂ] V) {v : V} (hv : r v = v) (w : V) :
    inner ℂ v (w - r w) = 0 := by
  rw [inner_sub_right]
  conv_lhs => rw [show inner ℂ v (r w) = inner ℂ (r v) (r w) by rw [hv]]
  rw [LinearIsometryEquiv.inner_map_map, sub_self]

/-- A vector orthogonal to the image of `1 - r` is fixed by the unitary transformation `r`. -/
theorem fixed_of_isOrtho (r : V ≃ₗᵢ[ℂ] V) {v : V}
    (hv : ∀ w, inner ℂ (w - r w) v = 0) : r v = v := by
  -- `‖v - r v‖² = (v - r v, v) - (v - r v, r v)`, and `(v - r v, r v) = (r⁻¹ v - v, v)`.
  have h1 := hv v
  have h2 := hv (r.symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at h2
  have h3 : inner ℂ (v - r v) (r v) = 0 := by
    rw [← LinearIsometryEquiv.inner_map_map r.symm, map_sub, LinearIsometryEquiv.symm_apply_apply]
    exact h2
  have : inner ℂ (v - r v) (v - r v) = 0 := by
    rw [inner_sub_right, h1, h3, sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp this)).symm

/-- A unitary transformation fixes a vector iff it is orthogonal to the image of `1 - r`. -/
theorem fixed_iff_isOrtho (r : V ≃ₗᵢ[ℂ] V) (v : V) :
    r v = v ↔ ∀ w ∈ LinearMap.range (1 - linMap r), inner ℂ w v = 0 := by
  constructor
  · rintro hv _ ⟨w, rfl⟩
    rw [← inner_conj_symm]
    simp [inner_sub_eq_zero_of_fixed r hv w]
  · intro h
    exact fixed_of_isOrtho r fun w => h _ ⟨w, by simp⟩

/-- A subspace which is mapped into itself by a unitary reflection contains the root line or is
orthogonal to it. -/
theorem le_or_isOrtho_of_map_le [FiniteDimensional ℂ V] {r : V ≃ₗᵢ[ℂ] V}
    (hr : IsReflection (linMap r)) {W : Submodule ℂ V} (hW : W.map (linMap r) ≤ W) :
    LinearMap.range (1 - linMap r) ≤ W ∨ LinearMap.range (1 - linMap r) ⟂ W := by
  set ℓ := LinearMap.range (1 - linMap r)
  by_cases hfix : ∀ w ∈ W, r w = w
  · right
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx w hw
    exact (fixed_iff_isOrtho r w).mp (hfix w hw) x hx
  · left
    push Not at hfix
    obtain ⟨w, hw, hrw⟩ := hfix
    have hmemW : w - r w ∈ W := W.sub_mem hw (hW ⟨w, hw, rfl⟩)
    have hmemℓ : w - r w ∈ ℓ := ⟨w, by simp⟩
    have hne : w - r w ≠ 0 := sub_ne_zero.mpr (Ne.symm hrw)
    -- `ℓ` is a line, so it is spanned by `w - r w`.
    have hℓ : ℓ = ℂ ∙ (w - r w) := by
      refine (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ ℓ).mpr hmemℓ) ?_).symm
      rw [finrank_span_singleton hne, hr.2]
    rw [hℓ, span_singleton_le_iff_mem]
    exact hmemW

end Reflections

section Restriction

variable [FiniteDimensional ℂ V]

/-- The unitary transformations mapping the subspace `U` onto itself. -/
def stab (U : Submodule ℂ V) : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | U.map (linMap g) = U}
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq] at *
    rw [map_linMap_mul, hh, hg]
  one_mem' := Submodule.map_id U
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg]
    rw [← map_linMap_mul, inv_mul_cancel]
    exact Submodule.map_id U

omit [FiniteDimensional ℂ V] in
theorem mem_stab {U : Submodule ℂ V} {g : V ≃ₗᵢ[ℂ] V} : g ∈ stab U ↔ U.map (linMap g) = U :=
  Iff.rfl

/-- The restriction to `U` of a unitary transformation mapping `U` onto itself. -/
noncomputable def restrictIso (U : Submodule ℂ V) (g : stab U) : U ≃ₗᵢ[ℂ] U :=
  { g.1.toLinearEquiv.ofSubmodules U U (show U.map (linMap g.1) = U from g.2) with
    norm_map' := fun u => by
      change ‖((g.1.toLinearEquiv.ofSubmodules U U
        (show U.map (linMap g.1) = U from g.2) u : U) : V)‖ = ‖(u : V)‖
      rw [LinearEquiv.ofSubmodules_apply]
      exact g.1.norm_map u }

omit [FiniteDimensional ℂ V] in
@[simp]
theorem coe_restrictIso (U : Submodule ℂ V) (g : stab U) (u : U) :
    ((restrictIso U g u : U) : V) = g.1 u :=
  LinearEquiv.ofSubmodules_apply (h := (show U.map (linMap g.1) = U from g.2)) _ _

/-- Restriction to `U` as a homomorphism. -/
noncomputable def restrictHom (U : Submodule ℂ V) : stab U →* (U ≃ₗᵢ[ℂ] U) where
  toFun := restrictIso U
  map_one' := LinearIsometryEquiv.ext fun u => Subtype.ext (by simp)
  map_mul' g h := LinearIsometryEquiv.ext fun u => Subtype.ext (by simp)

omit [FiniteDimensional ℂ V] in
@[simp]
theorem coe_restrictHom (U : Submodule ℂ V) (g : stab U) (u : U) :
    ((restrictHom U g u : U) : V) = g.1 u :=
  coe_restrictIso U g u

/-- A unitary transformation whose `1 - r` has image in `U` maps `U` onto itself. -/
theorem mem_stab_of_range_le {r : V ≃ₗᵢ[ℂ] V} {U : Submodule ℂ V}
    (h : LinearMap.range (1 - linMap r) ≤ U) : r ∈ stab U := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq r.toLinearEquiv U)
  rintro _ ⟨u, hu, rfl⟩
  have : u - r u ∈ U := h ⟨u, by simp⟩
  have := U.sub_mem hu this
  simpa using this

variable (G : Subgroup (V ≃ₗᵢ[ℂ] V))

/-- The reflections of `G` with root in `U`, as elements of the stabilizer of `U`. -/
def reflGens (U : Submodule ℂ V) : Set (stab U) :=
  {r | r.1 ∈ G ∧ IsReflection (linMap r.1) ∧ LinearMap.range (1 - linMap r.1) ≤ U}

/-- The subgroup generated by the reflections of `G` with root in `U`, inside the stabilizer. -/
def reflSub (U : Submodule ℂ V) : Subgroup (stab U) := Subgroup.closure (reflGens G U)

/-- The subgroup `G_U` of `G` generated by the reflections with root in `U`. -/
def compGroup (U : Submodule ℂ V) : Subgroup (V ≃ₗᵢ[ℂ] V) := (reflSub G U).map (stab U).subtype

/-- The restriction of `G_U` to `U`. -/
noncomputable def resGroup (U : Submodule ℂ V) : Subgroup (U ≃ₗᵢ[ℂ] U) :=
  (reflSub G U).map (restrictHom U)

variable {G}

omit [FiniteDimensional ℂ V] in
theorem compGroup_le (U : Submodule ℂ V) : compGroup G U ≤ G := by
  rw [compGroup, Subgroup.map_le_iff_le_comap, reflSub, Subgroup.closure_le]
  rintro r ⟨hr, -⟩
  exact hr

theorem mem_compGroup_of {U : Submodule ℂ V} {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsReflection (linMap r)) (hU : LinearMap.range (1 - linMap r) ≤ U) :
    r ∈ compGroup G U :=
  ⟨⟨r, mem_stab_of_range_le hU⟩, Subgroup.subset_closure ⟨hrG, hr, hU⟩, rfl⟩

omit [FiniteDimensional ℂ V] in
/-- `G_U` fixes `Uᗮ` pointwise. -/
theorem compGroup_fix {U : Submodule ℂ V} {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ compGroup G U) {v : V}
    (hv : v ∈ Uᗮ) : g v = v := by
  obtain ⟨g, hg, rfl⟩ := hg
  induction hg using Subgroup.closure_induction with
  | mem r hr =>
    exact (fixed_iff_isOrtho r.1 v).mpr fun w hw =>
      Submodule.inner_right_of_mem_orthogonal (hr.2.2 hw) hv
  | one => rfl
  | mul g h _ _ ihg ihh =>
    simp only [Subgroup.coe_subtype] at ihg ihh
    change g.1 (h.1 v) = v
    rw [ihh, ihg]
  | inv g _ ih =>
    simp only [Subgroup.coe_subtype] at ih
    change g.1.symm v = v
    conv_lhs => rw [← ih]
    exact g.1.symm_apply_apply v

/-- Two unitary transformations, each preserving one of two orthogonal subspaces and fixing its
orthogonal complement pointwise, commute. -/
theorem commute_of_fix {U U' : Submodule ℂ V} (hUU' : U ⟂ U') {g h : V ≃ₗᵢ[ℂ] V}
    (hgU : U.map (linMap g) = U) (hgf : ∀ v ∈ Uᗮ, g v = v)
    (hhf : ∀ v ∈ U'ᗮ, h v = v) : Commute g h := by
  have hUle : U ≤ U'ᗮ := hUU'
  -- `h` fixes `U` pointwise, hence maps `Uᗮ` into `Uᗮ`.
  have hhfU : ∀ u ∈ U, h u = u := fun u hu => hhf u (hUle hu)
  have hhorth : ∀ q ∈ Uᗮ, h q ∈ Uᗮ := by
    intro q hq u hu
    rw [← hhfU u hu, LinearIsometryEquiv.inner_map_map]
    exact hq u hu
  have hgUu : ∀ u ∈ U, g u ∈ U := fun u hu => by rw [← hgU]; exact ⟨u, hu, rfl⟩
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨p, hp, q, hq, rfl⟩ := U.exists_add_mem_mem_orthogonal v
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, map_add]
  rw [hhfU p hp, hgf q hq, hgf _ (hhorth q hq), hhfU _ (hgUu p hp)]

/-- An element of `G_U` which fixes `U` pointwise is the identity. -/
theorem eq_one_of_compGroup {U : Submodule ℂ V} {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ compGroup G U)
    (hU : ∀ u ∈ U, g u = u) : g = 1 := by
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨p, hp, q, hq, rfl⟩ := U.exists_add_mem_mem_orthogonal v
  simp [map_add, hU p hp, compGroup_fix hg hq]

end Restriction

section Components

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- The connected component of `ℓ` among the root lines of `G`, for the relation of not being
orthogonal. -/
def rootComp (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (ℓ : Submodule ℂ V) : Set (Submodule ℂ V) :=
  {m | Relation.ReflTransGen (IsAdj (rootLines G)) ℓ m}

/-- The span of the component of `ℓ`. -/
def compSpan (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (ℓ : Submodule ℂ V) : Submodule ℂ V :=
  sSup (rootComp G ℓ)

omit [FiniteDimensional ℂ V] in
theorem reflTransGen_isAdj_symm {T : Set (Submodule ℂ V)} {m m' : Submodule ℂ V}
    (h : Relation.ReflTransGen (IsAdj T) m m') : Relation.ReflTransGen (IsAdj T) m' m := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (isAdj_symm hab) ih

omit [FiniteDimensional ℂ V] in
theorem mem_rootLines_of_rootComp {ℓ m : Submodule ℂ V} (hℓ : ℓ ∈ rootLines G)
    (hm : m ∈ rootComp G ℓ) : m ∈ rootLines G := by
  induction hm with
  | refl => exact hℓ
  | tail _ h _ => exact h.2.1

omit [FiniteDimensional ℂ V] in
theorem le_compSpan {ℓ m : Submodule ℂ V} (hm : m ∈ rootComp G ℓ) : m ≤ compSpan G ℓ :=
  le_sSup hm

omit [FiniteDimensional ℂ V] in
/-- `G` permutes its root lines. -/
theorem map_mem_rootLines {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) {m : Submodule ℂ V}
    (hm : m ∈ rootLines G) : m.map (linMap g) ∈ rootLines G := by
  obtain ⟨s, hs, hsr, rfl⟩ := hm
  exact ⟨g * s * g⁻¹, G.mul_mem (G.mul_mem hg hs) (G.inv_mem hg), isReflection_conj g hsr,
    range_one_sub_conj g s⟩

/-- A reflection of `G` maps the span of every component onto itself. -/
theorem map_compSpan_of_reflection {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsReflection (linMap r))
    {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ rootLines G) :
    (compSpan G ℓ).map (linMap r) = compSpan G ℓ := by
  set ℓr := LinearMap.range (1 - linMap r)
  have hℓr : ℓr ∈ rootLines G := ⟨r, hrG, hr, rfl⟩
  have hfr : finrank ℂ ((compSpan G ℓ).map (linMap r)) = finrank ℂ (compSpan G ℓ) :=
    LinearEquiv.finrank_map_eq r.toLinearEquiv _
  by_cases hin : ℓr ∈ rootComp G ℓ
  · -- `r` maps the component to itself.
    have hrℓr : ℓr.map (linMap r) = ℓr := (mem_stab_of_range_le le_rfl : r ∈ stab ℓr)
    have hchain : ∀ m, m ∈ rootComp G ℓr → m.map (linMap r) ∈ rootComp G ℓr := by
      intro m hm
      have : Relation.ReflTransGen (IsAdj (rootLines G)) (ℓr.map (linMap r))
          (m.map (linMap r)) := by
        induction hm with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h ih =>
          exact ih.tail ⟨map_mem_rootLines hrG h.1, map_mem_rootLines hrG h.2.1,
            fun e => h.2.2 ((isOrtho_map_iff r).mp e)⟩
      rwa [hrℓr] at this
    have hcomp : ∀ m, m ∈ rootComp G ℓ ↔ m ∈ rootComp G ℓr := fun m =>
      ⟨fun hm => (reflTransGen_isAdj_symm hin).trans hm, fun hm => hin.trans hm⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ hfr
    rw [Submodule.map_le_iff_le_comap, compSpan, sSup_le_iff]
    intro m hm
    rw [← Submodule.map_le_iff_le_comap]
    exact le_compSpan ((hcomp _).mpr (hchain m ((hcomp m).mp hm)))
  · -- `r` fixes the component pointwise.
    have horth : ∀ m ∈ rootComp G ℓ, ℓr ⟂ m := by
      intro m hm
      by_contra hno
      exact hin (hm.tail ⟨mem_rootLines_of_rootComp hℓ hm, hℓr, fun e => hno e.symm⟩)
    have hfix : ∀ v ∈ compSpan G ℓ, r v = v := by
      intro v hv
      refine (fixed_iff_isOrtho r v).mpr fun w hw => ?_
      have : ℓr ⟂ compSpan G ℓ := Submodule.isOrtho_sSup_right.mpr horth
      exact Submodule.isOrtho_iff_inner_eq.mp this w hw v hv
    refine Submodule.eq_of_le_of_finrank_eq ?_ hfr
    rintro _ ⟨v, hv, rfl⟩
    rw [linMap_apply, hfix v hv]
    exact hv

/-- **The spans of the components are invariant** under a unitary reflection group. -/
theorem map_compSpan (hG : IsUnitaryReflectionGroup G) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ rootLines G) :
    (compSpan G ℓ).map (linMap g) = compSpan G ℓ := by
  rw [← hG.2] at hg
  induction hg using Subgroup.closure_induction with
  | mem r hr => exact map_compSpan_of_reflection hr.1 hr.2 hℓ
  | one => exact Submodule.map_id _
  | mul g h _ _ ihg ihh => rw [map_linMap_mul, ihh, ihg]
  | inv g _ ih =>
    conv_lhs => rw [← ih]
    rw [← map_linMap_mul, inv_mul_cancel]
    exact Submodule.map_id _

omit [FiniteDimensional ℂ V] in
/-- **Different components are orthogonal.** -/
theorem compSpan_eq_or_isOrtho {ℓ ℓ' : Submodule ℂ V} (hℓ : ℓ ∈ rootLines G)
    (hℓ' : ℓ' ∈ rootLines G) :
    compSpan G ℓ = compSpan G ℓ' ∨ compSpan G ℓ ⟂ compSpan G ℓ' := by
  by_cases hin : ℓ' ∈ rootComp G ℓ
  · left
    have hcomp : rootComp G ℓ = rootComp G ℓ' := by
      ext m
      exact ⟨fun hm => (reflTransGen_isAdj_symm hin).trans hm, fun hm => hin.trans hm⟩
    rw [compSpan, compSpan, hcomp]
  · right
    refine Submodule.isOrtho_sSup_left.mpr fun m hm => Submodule.isOrtho_sSup_right.mpr
      fun m' hm' => ?_
    by_contra hno
    have hm'R : m' ∈ rootLines G := mem_rootLines_of_rootComp hℓ' hm'
    have : m' ∈ rootComp G ℓ := hm.tail ⟨mem_rootLines_of_rootComp hℓ hm, hm'R, hno⟩
    exact hin (this.trans (reflTransGen_isAdj_symm hm'))

end Components

section Main

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- The restriction to `U` of a reflection with root in `U` is a reflection. -/
theorem isReflection_restrict {U : Submodule ℂ V} {r : stab U} (hr : IsReflection (linMap r.1))
    (hU : LinearMap.range (1 - linMap r.1) ≤ U) (hfin : IsOfFinOrder r) :
    IsReflection (linMap (restrictHom U r)) := by
  refine ⟨(isOfFinOrder_linMap_iff _).mpr ((restrictHom U).isOfFinOrder hfin), ?_⟩
  set ℓ := LinearMap.range (1 - linMap r.1)
  set f := 1 - linMap (restrictHom U r)
  have himg : (LinearMap.range f).map U.subtype ≤ ℓ := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, by simp [f]⟩
  have : Nontrivial ℓ := Module.nontrivial_of_finrank_eq_succ hr.2
  obtain ⟨⟨a, haℓ⟩, ha⟩ := exists_ne (0 : ℓ)
  have ha0 : a ≠ 0 := fun h => ha (Subtype.ext h)
  have hra : r.1 a ≠ a := by
    intro h
    have := (fixed_iff_isOrtho r.1 a).mp h a haℓ
    exact ha0 (inner_self_eq_zero.mp this)
  have hne : (LinearMap.range f).map U.subtype ≠ ⊥ := by
    intro h
    have hmem : a - r.1 a ∈ (LinearMap.range f).map U.subtype :=
      ⟨f ⟨a, hU haℓ⟩, ⟨_, rfl⟩, by simp [f]⟩
    rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hra hmem.symm
  have h1 : finrank ℂ ((LinearMap.range f).map U.subtype) ≤ 1 :=
    hr.2 ▸ Submodule.finrank_mono himg
  have h2 : 0 < finrank ℂ ((LinearMap.range f).map U.subtype) :=
    Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.mp h)
  rw [Submodule.finrank_map_subtype_eq] at h1 h2
  omega

omit [FiniteDimensional ℂ V] in
/-- The root lines of a finite group form a finite set. -/
theorem finite_rootLines [Finite G] : (rootLines G).Finite := by
  refine ((Set.toFinite (G : Set (V ≃ₗᵢ[ℂ] V))).image
    fun r => LinearMap.range (1 - linMap r)).subset ?_
  rintro _ ⟨r, hr, -, rfl⟩
  exact ⟨r, hr, rfl⟩

omit [FiniteDimensional ℂ V] in
/-- `G_U` is finite. -/
theorem finite_reflSub [Finite G] (U : Submodule ℂ V) : Finite (reflSub G U) := by
  have : Finite (compGroup G U) := Finite.of_injective (Subgroup.inclusion (compGroup_le U))
    (Subgroup.inclusion_injective _)
  exact Finite.of_injective (fun g : reflSub G U => (⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩ : compGroup G U))
    fun g h e => Subtype.ext (Subtype.ext (congrArg (fun x : compGroup G U => x.1) e))

/-- The restriction of `G_U` to `U` is a unitary reflection group. -/
theorem isUnitaryReflectionGroup_resGroup [Finite G] (U : Submodule ℂ V) :
    IsUnitaryReflectionGroup (resGroup G U) := by
  have : Finite (reflSub G U) := finite_reflSub U
  refine ⟨Finite.of_surjective _ ((restrictHom U).subgroupMap_surjective (reflSub G U)), ?_⟩
  have hres : resGroup G U = Subgroup.closure (restrictHom U '' reflGens G U) := by
    rw [resGroup, reflSub, MonoidHom.map_closure]
  refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_
  conv_lhs => rw [hres]
  rw [Subgroup.closure_le]
  rintro _ ⟨r, hr, rfl⟩
  refine Subgroup.subset_closure ⟨hres ▸ Subgroup.subset_closure ⟨r, hr, rfl⟩, ?_⟩
  have hfin : IsOfFinOrder r := by
    have : IsOfFinOrder (⟨r, Subgroup.subset_closure hr⟩ : reflSub G U) :=
      isOfFinOrder_of_finite _
    exact (reflSub G U).subtype.isOfFinOrder this
  exact isReflection_restrict hr.2.1 hr.2.2 hfin

/-- **The restriction of `G_U` to the span `U` of a component is irreducible.** -/
theorem isIrreducible_resGroup {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ rootLines G) :
    IsIrreducible (linMaps (resGroup G (compSpan G ℓ) :
      Set (compSpan G ℓ ≃ₗᵢ[ℂ] compSpan G ℓ))) := by
  set U := compSpan G ℓ
  intro W hW
  set W' := W.map U.subtype
  -- Every root line in the component lies in `W'` or is orthogonal to it.
  have hdich : ∀ m ∈ rootComp G ℓ, m ≤ W' ∨ m ⟂ W' := by
    intro m hm
    obtain ⟨s, hsG, hs, rfl⟩ := mem_rootLines_of_rootComp hℓ hm
    have hsU : LinearMap.range (1 - linMap s) ≤ U := le_compSpan hm
    set s' : stab U := ⟨s, mem_stab_of_range_le hsU⟩
    have hres : restrictHom U s' ∈ resGroup G U :=
      Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨hsG, hs, hsU⟩)
    have hWs := hW _ ⟨_, hres, rfl⟩
    refine le_or_isOrtho_of_map_le hs ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨restrictHom U s' w, hWs ⟨w, hw, rfl⟩, ?_⟩
    simp [s']
  have hadj : ∀ m m', IsAdj (rootLines G) m m' → m ∈ rootComp G ℓ → m' ∈ rootComp G ℓ →
      (m ≤ W' ↔ m' ≤ W') := by
    intro m m' h hm hm'
    constructor
    · intro hmW
      rcases hdich m' hm' with h' | h'
      · exact h'
      · exact absurd (h'.symm.mono_left hmW) h.2.2
    · intro hmW'
      rcases hdich m hm with h' | h'
      · exact h'
      · exact absurd (h'.symm.mono_left hmW').symm h.2.2
  have hall : ∀ m ∈ rootComp G ℓ, (m ≤ W' ↔ ℓ ≤ W') := by
    intro m hm
    induction hm with
    | refl => exact Iff.rfl
    | @tail b c hb h ih => exact (hadj b c h hb (hb.tail h)).symm.trans ih
  have hW'U : W' ≤ U := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  rcases hdich ℓ Relation.ReflTransGen.refl with hℓW | hℓW
  · right
    have hUW : U ≤ W' := sSup_le fun m hm => (hall m hm).mpr hℓW
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_subtype_top]
    exact le_antisymm hW'U hUW
  · left
    have horth : ∀ m ∈ rootComp G ℓ, m ⟂ W' := by
      intro m hm
      rcases hdich m hm with h | h
      · have := (hall m hm).mp h
        -- `ℓ ≤ W'` and `ℓ ⟂ W'` force `ℓ = 0`
        have hℓ0 : ℓ = ⊥ := Submodule.isOrtho_self.mp (hℓW.symm.mono_left this)
        obtain ⟨r, -, hr, hrℓ⟩ := hℓ
        have := hr.2
        rw [hrℓ, hℓ0, finrank_bot] at this
        exact absurd this zero_ne_one
      · exact h
    have hUorth : U ⟂ W' := Submodule.isOrtho_sSup_left.mpr horth
    have : W' = ⊥ := Submodule.isOrtho_self.mp (hUorth.mono_left hW'U)
    apply Submodule.map_injective_of_injective U.injective_subtype
    change W' = _
    rw [this, Submodule.map_bot]

/-- **Decomposition into irreducible reflection groups** [LT, Theorem 1.27]. Let `G` be a finite
unitary reflection group, and let `𝒰` be the set of spans of the components of the root lines.
Then `𝒰` is a finite set of nonzero, pairwise orthogonal, `G`-invariant subspaces, and `G` fixes
the orthogonal complement of their sum pointwise. `G` is generated by the subgroups `G_U`
(`U ∈ 𝒰`), which commute pairwise. Each `G_U` fixes `Uᗮ` pointwise, is determined by its
restriction to `U`, and this restriction is an irreducible unitary reflection group on `U`. -/
theorem decomposition (hG : IsUnitaryReflectionGroup G) :
    (compSpan G '' rootLines G).Finite ∧
    (∀ U ∈ compSpan G '' rootLines G, ∀ U' ∈ compSpan G '' rootLines G, U ≠ U' → U ⟂ U') ∧
    (∀ U ∈ compSpan G '' rootLines G, U ≠ ⊥ ∧ ∀ g ∈ G, U.map (linMap g) = U) ∧
    (∀ g ∈ G, ∀ v ∈ (sSup (compSpan G '' rootLines G))ᗮ, g v = v) ∧
    G = ⨆ U ∈ compSpan G '' rootLines G, compGroup G U ∧
    (∀ U ∈ compSpan G '' rootLines G, ∀ U' ∈ compSpan G '' rootLines G, U ≠ U' →
      ∀ g ∈ compGroup G U, ∀ h ∈ compGroup G U', Commute g h) ∧
    (∀ U ∈ compSpan G '' rootLines G, (∀ g ∈ compGroup G U, ∀ v ∈ Uᗮ, g v = v) ∧
      (∀ g ∈ compGroup G U, (∀ u ∈ U, g u = u) → g = 1) ∧
      IsUnitaryReflectionGroup (resGroup G U) ∧
      IsIrreducible (linMaps (resGroup G U : Set (U ≃ₗᵢ[ℂ] U)))) := by
  have : Finite G := hG.1
  have hroot : ∀ r ∈ G, IsReflection (linMap r) →
      LinearMap.range (1 - linMap r) ≤ compSpan G (LinearMap.range (1 - linMap r)) :=
    fun r _ _ => le_compSpan Relation.ReflTransGen.refl
  refine ⟨(finite_rootLines).image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ℓ, hℓ, rfl⟩ _ ⟨ℓ', hℓ', rfl⟩ hne
    exact (compSpan_eq_or_isOrtho hℓ hℓ').resolve_left hne
  · rintro _ ⟨ℓ, hℓ, rfl⟩
    refine ⟨fun h => ?_, fun g hg => map_compSpan hG hg hℓ⟩
    have hle : ℓ ≤ compSpan G ℓ := le_compSpan Relation.ReflTransGen.refl
    rw [h, le_bot_iff] at hle
    obtain ⟨r, -, hr, hrℓ⟩ := hℓ
    have := hr.2
    rw [hrℓ, hle, finrank_bot] at this
    exact zero_ne_one this
  · intro g hg v hv
    rw [← hG.2] at hg
    induction hg using Subgroup.closure_induction with
    | mem r hr =>
      refine (fixed_iff_isOrtho r v).mpr fun w hw => ?_
      have hle : LinearMap.range (1 - linMap r) ≤ sSup (compSpan G '' rootLines G) :=
        (hroot r hr.1 hr.2).trans (le_sSup ⟨_, ⟨r, hr.1, hr.2, rfl⟩, rfl⟩)
      exact Submodule.inner_right_of_mem_orthogonal (hle hw) hv
    | one => rfl
    | mul g h _ _ ihg ihh =>
      change g (h v) = v
      rw [ihh, ihg]
    | inv g _ ih =>
      change g.symm v = v
      conv_lhs => rw [← ih]
      exact g.symm_apply_apply v
  · refine le_antisymm ?_ (iSup₂_le fun U _ => compGroup_le U)
    conv_lhs => rw [← hG.2]
    rw [Subgroup.closure_le]
    rintro r ⟨hrG, hr⟩
    have hmem := mem_compGroup_of hrG hr (hroot r hrG hr)
    have hU : compSpan G (LinearMap.range (1 - linMap r)) ∈ compSpan G '' rootLines G :=
      ⟨_, ⟨r, hrG, hr, rfl⟩, rfl⟩
    exact (le_biSup (fun U => compGroup G U) hU) hmem
  · rintro _ ⟨ℓ, hℓ, rfl⟩ _ ⟨ℓ', hℓ', rfl⟩ hne g hg h hh
    have horth := (compSpan_eq_or_isOrtho hℓ hℓ').resolve_left hne
    obtain ⟨g', hg', rfl⟩ := hg
    exact commute_of_fix horth g'.2 (fun v hv => compGroup_fix ⟨g', hg', rfl⟩ hv)
      (fun v hv => compGroup_fix hh hv)
  · rintro _ ⟨ℓ, hℓ, rfl⟩
    exact ⟨fun g hg v hv => compGroup_fix hg hv, fun g hg hU => eq_one_of_compGroup hg hU,
      isUnitaryReflectionGroup_resGroup _, isIrreducible_resGroup hℓ⟩

end Main

end ComplexReflectionGroup
