/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Complex

/-!
# Decomposition into symplectically irreducible groups

Let `G` be a symplectic reflection group for a quaternionic structure `J` on `V`. For a symplectic
reflection `r` of `G`, the image of `1 - r` is a `J`-stable plane, the *root plane* of `r`. Call
two root planes adjacent if they are not orthogonal, and let `U₁, …, U_k` be the spans of the
connected components of the root planes. Then, as for unitary reflection groups [LT, Theorem 1.27]:

* the `Uᵢ` are pairwise orthogonal, `J`-stable and invariant under `G`, and `G` fixes the
  orthogonal complement of `U₁ + ⋯ + U_k` pointwise;
* the symplectic reflections of `G` with root plane in `Uᵢ` generate a subgroup `Gᵢ` which fixes
  `Uᵢᗮ` pointwise, and `G = G₁ ⋯ G_k` with `Gᵢ` and `Gⱼ` commuting for `i ≠ j`;
* the restriction of `Gᵢ` to `Uᵢ` is a symplectic reflection group for the restriction of `J`,
  acting symplectically irreducibly on `Uᵢ`, and an element of `Gᵢ` is determined by its
  restriction to `Uᵢ`.

This is [Coh80, Proposition 1.6 (iii)]. The proof is that of `ComplexReflectionGroup.decomposition`
with root planes instead of root lines. The one new point is that a `J`-stable subspace `W` with
`r W ⊆ W` contains the root plane of `r` or is orthogonal to it: otherwise `W` meets the root plane
in a nonzero `J`-stable subspace, and a nonzero `J`-stable subspace has dimension at least `2`.

The decomposition reduces the classification to symplectically irreducible groups.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace

namespace QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : QuaternionicStructure V)

/-- The restriction of a quaternionic structure to a `J`-stable subspace. -/
noncomputable def restrict (U : Submodule ℂ V) (hU : J.IsStable U) : QuaternionicStructure U where
  toLinearMap :=
    { toFun := fun x => ⟨J x, hU x x.2⟩
      map_add' := fun x y => Subtype.ext (J.map_add x y)
      map_smul' := fun c x => Subtype.ext (J.map_smul c x) }
  inner_map_map' := fun x y => J.inner_map_map x y
  map_map' := fun x => Subtype.ext (J.map_map x)

@[simp] theorem coe_restrict_apply (U : Submodule ℂ V) (hU : J.IsStable U) (x : U) :
    ((J.restrict U hU x : U) : V) = J x := rfl

/-- A nonzero vector and its image under `J` are linearly independent, so a nonzero `J`-stable
subspace has dimension at least `2`. -/
theorem two_le_finrank [FiniteDimensional ℂ V] {W : Submodule ℂ V} (hW : J.IsStable W)
    (hne : W ≠ ⊥) : 2 ≤ finrank ℂ W := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hind : LinearIndependent ℂ ![v, J v] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    by_contra hne'
    have hb : b ≠ 0 := by
      rintro rfl
      have ha : a ≠ 0 := fun h => hne' ⟨h, rfl⟩
      rw [zero_smul, add_zero, smul_eq_zero] at hab
      exact hv0 (hab.resolve_left ha)
    -- `J v = c v` with `c = -a / b`, so `-v = J (J v) = |c|² v`.
    have hJv : J v = (-a / b) • v := by
      have e1 : J v = b⁻¹ • (b • J v) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      rw [e1, eq_neg_of_add_eq_zero_right hab, smul_neg, smul_smul, ← neg_smul]
      congr 1
      field_simp
    have h1 := J.map_map v
    rw [hJv, J.map_smul, hJv, smul_smul] at h1
    have h2 : (starRingEnd ℂ (-a / b) * (-a / b) + 1) • v = 0 := by
      rw [add_smul, one_smul, h1, neg_add_cancel]
    have h3 := (smul_eq_zero.mp h2).resolve_right hv0
    rw [mul_comm, Complex.mul_conj] at h3
    have h4 := congrArg Complex.re h3
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at h4
    nlinarith [Complex.normSq_nonneg (-a / b)]
  have hsub : Set.range ![v, J v] ⊆ W := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hv
    · exact hW v hv
  have h2 : finrank ℂ (span ℂ (Set.range ![v, J v])) = 2 := finrank_span_eq_card hind
  rw [← h2]
  exact Submodule.finrank_mono (Submodule.span_le.mpr hsub)

theorem isStable_sSup {𝒲 : Set (Submodule ℂ V)} (h : ∀ W ∈ 𝒲, J.IsStable W) :
    J.IsStable (sSup 𝒲) := by
  rw [isStable_iff, mapSubmodule, Submodule.map_le_iff_le_comap, sSup_le_iff]
  intro W hW
  rw [← Submodule.map_le_iff_le_comap]
  exact ((J.isStable_iff W).mp (h W hW)).trans (le_sSup hW)

end QuaternionicStructure

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

section RootPlanes

/-- The *root planes* of `G`: the images of `1 - r` for the symplectic reflections `r` of `G`. -/
def rootPlanes (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Set (Submodule ℂ V) :=
  {P | ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧ LinearMap.range (1 - linMap r) = P}

/-- The root plane of a unitary transformation commuting with `J` is `J`-stable. -/
theorem isStable_range {r : V ≃ₗᵢ[ℂ] V} (hr : ∀ x, J (r x) = r (J x)) :
    J.IsStable (LinearMap.range (1 - linMap r)) := by
  rintro _ ⟨w, rfl⟩
  refine ⟨J w, ?_⟩
  simp [J.toLinearMap.map_sub, hr]

/-- A conjugate of a symplectic reflection by a unitary transformation is a symplectic
reflection. -/
theorem isSymplecticReflection_conj (g : V ≃ₗᵢ[ℂ] V) {r : V ≃ₗᵢ[ℂ] V}
    (hr : IsSymplecticReflection (linMap r)) : IsSymplecticReflection (linMap (g * r * g⁻¹)) := by
  refine ⟨(ComplexReflectionGroup.isOfFinOrder_linMap_iff _).mpr ?_, ?_⟩
  · have := (ComplexReflectionGroup.isOfFinOrder_linMap_iff r).mp hr.1
    exact (isConj_iff.mpr ⟨g, rfl⟩ : IsConj r (g * r * g⁻¹)).isOfFinOrder this
  · rw [ComplexReflectionGroup.range_one_sub_conj,
      show linMap g = (g.toLinearEquiv : V →ₗ[ℂ] V) from rfl, LinearEquiv.finrank_map_eq, hr.2]

variable [FiniteDimensional ℂ V]

/-- **Dichotomy.** A `J`-stable subspace which is mapped into itself by a symplectic reflection
commuting with `J` contains the root plane or is orthogonal to it. -/
theorem le_or_isOrtho_of_map_le {r : V ≃ₗᵢ[ℂ] V} (hr : IsSymplecticReflection (linMap r))
    (hrJ : ∀ x, J (r x) = r (J x)) {W : Submodule ℂ V} (hWJ : J.IsStable W)
    (hW : W.map (linMap r) ≤ W) :
    LinearMap.range (1 - linMap r) ≤ W ∨ LinearMap.range (1 - linMap r) ⟂ W := by
  set R := LinearMap.range (1 - linMap r)
  by_cases hfix : ∀ w ∈ W, r w = w
  · right
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx w hw
    exact (ComplexReflectionGroup.fixed_iff_isOrtho r w).mp (hfix w hw) x hx
  · left
    push Not at hfix
    obtain ⟨w, hw, hrw⟩ := hfix
    have hmem : w - r w ∈ R ⊓ W :=
      ⟨⟨w, by simp⟩, W.sub_mem hw (hW ⟨w, hw, rfl⟩)⟩
    have hne : R ⊓ W ≠ ⊥ := fun h => by
      rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hrw hmem.symm
    have hstab : J.IsStable (R ⊓ W) := fun x hx => ⟨isStable_range hrJ x hx.1, hWJ x hx.2⟩
    have h2 := J.two_le_finrank hstab hne
    have : R ⊓ W = R := Submodule.eq_of_le_of_finrank_le inf_le_left (hr.2 ▸ h2)
    rw [← this]
    exact inf_le_right

end RootPlanes

section Groups

variable [FiniteDimensional ℂ V]

open ComplexReflectionGroup in
/-- The symplectic reflections of `G` with root plane in `U`, as elements of the stabilizer of
`U`. -/
def reflGens (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (U : Submodule ℂ V) : Set (stab U) :=
  {r | r.1 ∈ G ∧ IsSymplecticReflection (linMap r.1) ∧ LinearMap.range (1 - linMap r.1) ≤ U}

open ComplexReflectionGroup in
/-- The subgroup generated by the symplectic reflections of `G` with root plane in `U`, inside
the stabilizer. -/
def reflSub (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (U : Submodule ℂ V) : Subgroup (stab U) :=
  Subgroup.closure (reflGens G U)

open ComplexReflectionGroup in
/-- The subgroup `G_U` of `G` generated by the symplectic reflections with root plane in `U`. -/
def compGroup (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (U : Submodule ℂ V) : Subgroup (V ≃ₗᵢ[ℂ] V) :=
  (reflSub G U).map (stab U).subtype

open ComplexReflectionGroup in
/-- The restriction of `G_U` to `U`. -/
noncomputable def resGroup (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (U : Submodule ℂ V) :
    Subgroup (U ≃ₗᵢ[ℂ] U) :=
  (reflSub G U).map (restrictHom U)

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

omit [FiniteDimensional ℂ V] in
theorem compGroup_le (U : Submodule ℂ V) : compGroup G U ≤ G := by
  rw [compGroup, Subgroup.map_le_iff_le_comap, reflSub, Subgroup.closure_le]
  rintro r ⟨hr, -⟩
  exact hr

theorem mem_compGroup_of {U : Submodule ℂ V} {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsSymplecticReflection (linMap r)) (hU : LinearMap.range (1 - linMap r) ≤ U) :
    r ∈ compGroup G U :=
  ⟨⟨r, ComplexReflectionGroup.mem_stab_of_range_le hU⟩, Subgroup.subset_closure ⟨hrG, hr, hU⟩,
    rfl⟩

omit [FiniteDimensional ℂ V] in
/-- `G_U` fixes `Uᗮ` pointwise. -/
theorem compGroup_fix {U : Submodule ℂ V} {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ compGroup G U) {v : V}
    (hv : v ∈ Uᗮ) : g v = v := by
  obtain ⟨g, hg, rfl⟩ := hg
  induction hg using Subgroup.closure_induction with
  | mem r hr =>
    exact (ComplexReflectionGroup.fixed_iff_isOrtho r.1 v).mpr fun w hw =>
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

/-- An element of `G_U` which fixes `U` pointwise is the identity. -/
theorem eq_one_of_compGroup {U : Submodule ℂ V} {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ compGroup G U)
    (hU : ∀ u ∈ U, g u = u) : g = 1 := by
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨p, hp, q, hq, rfl⟩ := U.exists_add_mem_mem_orthogonal v
  simp [map_add, hU p hp, compGroup_fix hg hq]

end Groups

section Components

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

open ComplexReflectionGroup

/-- The connected component of `P` among the root planes of `G`, for the relation of not being
orthogonal. -/
def planeComp (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (P : Submodule ℂ V) : Set (Submodule ℂ V) :=
  {m | Relation.ReflTransGen (IsAdj (rootPlanes G)) P m}

/-- The span of the component of `P`. -/
def compSpan (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (P : Submodule ℂ V) : Submodule ℂ V :=
  sSup (planeComp G P)

theorem mem_rootPlanes_of_planeComp {P m : Submodule ℂ V} (hP : P ∈ rootPlanes G)
    (hm : m ∈ planeComp G P) : m ∈ rootPlanes G := by
  induction hm with
  | refl => exact hP
  | tail _ h _ => exact h.2.1

theorem le_compSpan {P m : Submodule ℂ V} (hm : m ∈ planeComp G P) : m ≤ compSpan G P :=
  le_sSup hm

/-- `G` permutes its root planes. -/
theorem map_mem_rootPlanes {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) {m : Submodule ℂ V}
    (hm : m ∈ rootPlanes G) : m.map (linMap g) ∈ rootPlanes G := by
  obtain ⟨s, hs, hsr, rfl⟩ := hm
  exact ⟨g * s * g⁻¹, G.mul_mem (G.mul_mem hg hs) (G.inv_mem hg),
    isSymplecticReflection_conj g hsr, range_one_sub_conj g s⟩

/-- The span of a component is `J`-stable. -/
theorem isStable_compSpan (hG : IsSymplecticReflectionGroup J G) {P : Submodule ℂ V}
    (hP : P ∈ rootPlanes G) : J.IsStable (compSpan G P) := by
  refine J.isStable_sSup fun m hm => ?_
  obtain ⟨r, hrG, -, rfl⟩ := mem_rootPlanes_of_planeComp hP hm
  exact isStable_range (hG.2.1 r hrG)

/-- Different components are orthogonal. -/
theorem compSpan_eq_or_isOrtho {P P' : Submodule ℂ V} (hP : P ∈ rootPlanes G)
    (hP' : P' ∈ rootPlanes G) :
    compSpan G P = compSpan G P' ∨ compSpan G P ⟂ compSpan G P' := by
  by_cases hin : P' ∈ planeComp G P
  · left
    have hcomp : planeComp G P = planeComp G P' := by
      ext m
      exact ⟨fun hm => (reflTransGen_isAdj_symm hin).trans hm, fun hm => hin.trans hm⟩
    rw [compSpan, compSpan, hcomp]
  · right
    refine Submodule.isOrtho_sSup_left.mpr fun m hm => Submodule.isOrtho_sSup_right.mpr
      fun m' hm' => ?_
    by_contra hno
    have hm'R : m' ∈ rootPlanes G := mem_rootPlanes_of_planeComp hP' hm'
    have : m' ∈ planeComp G P := hm.tail ⟨mem_rootPlanes_of_planeComp hP hm, hm'R, hno⟩
    exact hin (this.trans (reflTransGen_isAdj_symm hm'))

variable [FiniteDimensional ℂ V]

/-- A symplectic reflection of `G` maps the span of every component onto itself. -/
theorem map_compSpan_of_reflection {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsSymplecticReflection (linMap r)) {P : Submodule ℂ V} (hP : P ∈ rootPlanes G) :
    (compSpan G P).map (linMap r) = compSpan G P := by
  set Pr := LinearMap.range (1 - linMap r)
  have hPr : Pr ∈ rootPlanes G := ⟨r, hrG, hr, rfl⟩
  have hfr : finrank ℂ ((compSpan G P).map (linMap r)) = finrank ℂ (compSpan G P) :=
    LinearEquiv.finrank_map_eq r.toLinearEquiv _
  by_cases hin : Pr ∈ planeComp G P
  · have hrPr : Pr.map (linMap r) = Pr := (mem_stab_of_range_le le_rfl : r ∈ stab Pr)
    have hchain : ∀ m, m ∈ planeComp G Pr → m.map (linMap r) ∈ planeComp G Pr := by
      intro m hm
      have : Relation.ReflTransGen (IsAdj (rootPlanes G)) (Pr.map (linMap r))
          (m.map (linMap r)) := by
        induction hm with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h ih =>
          exact ih.tail ⟨map_mem_rootPlanes hrG h.1, map_mem_rootPlanes hrG h.2.1,
            fun e => h.2.2 ((isOrtho_map_iff r).mp e)⟩
      rwa [hrPr] at this
    have hcomp : ∀ m, m ∈ planeComp G P ↔ m ∈ planeComp G Pr := fun m =>
      ⟨fun hm => (reflTransGen_isAdj_symm hin).trans hm, fun hm => hin.trans hm⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ hfr
    rw [Submodule.map_le_iff_le_comap, compSpan, sSup_le_iff]
    intro m hm
    rw [← Submodule.map_le_iff_le_comap]
    exact le_compSpan ((hcomp _).mpr (hchain m ((hcomp m).mp hm)))
  · have horth : ∀ m ∈ planeComp G P, Pr ⟂ m := by
      intro m hm
      by_contra hno
      exact hin (hm.tail ⟨mem_rootPlanes_of_planeComp hP hm, hPr, fun e => hno e.symm⟩)
    have hfix : ∀ v ∈ compSpan G P, r v = v := by
      intro v hv
      refine (fixed_iff_isOrtho r v).mpr fun w hw => ?_
      have : Pr ⟂ compSpan G P := Submodule.isOrtho_sSup_right.mpr horth
      exact Submodule.isOrtho_iff_inner_eq.mp this w hw v hv
    refine Submodule.eq_of_le_of_finrank_eq ?_ hfr
    rintro _ ⟨v, hv, rfl⟩
    rw [linMap_apply, hfix v hv]
    exact hv

/-- The spans of the components are invariant under a symplectic reflection group. -/
theorem map_compSpan (hG : IsSymplecticReflectionGroup J G) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    {P : Submodule ℂ V} (hP : P ∈ rootPlanes G) :
    (compSpan G P).map (linMap g) = compSpan G P := by
  rw [← hG.2.2] at hg
  induction hg using Subgroup.closure_induction with
  | mem r hr => exact map_compSpan_of_reflection hr.1 hr.2 hP
  | one => exact Submodule.map_id _
  | mul g h _ _ ihg ihh => rw [map_linMap_mul, ihh, ihg]
  | inv g _ ih =>
    conv_lhs => rw [← ih]
    rw [← map_linMap_mul, inv_mul_cancel]
    exact Submodule.map_id _

end Components

section Main

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

open ComplexReflectionGroup

/-- The restriction to `U` of a symplectic reflection with root plane in `U` is a symplectic
reflection. -/
theorem isSymplecticReflection_restrict {U : Submodule ℂ V} {r : stab U}
    (hr : IsSymplecticReflection (linMap r.1)) (hU : LinearMap.range (1 - linMap r.1) ≤ U)
    (hfin : IsOfFinOrder r) : IsSymplecticReflection (linMap (restrictHom U r)) := by
  refine ⟨(isOfFinOrder_linMap_iff _).mpr ((restrictHom U).isOfFinOrder hfin), ?_⟩
  set f := 1 - linMap (restrictHom U r)
  have himg : (LinearMap.range f).map U.subtype = LinearMap.range (1 - linMap r.1) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, by simp [f]⟩
    · rintro _ ⟨w, rfl⟩
      -- `w = p + q` with `p ∈ U` and `q ∈ Uᗮ`, which `r` fixes.
      obtain ⟨p, hp, q, hq, rfl⟩ := U.exists_add_mem_mem_orthogonal w
      have hq' : r.1 q = q := (fixed_iff_isOrtho r.1 q).mpr fun x hx =>
        Submodule.inner_right_of_mem_orthogonal (hU hx) hq
      refine ⟨f ⟨p, hp⟩, ⟨_, rfl⟩, ?_⟩
      simp [f, hq']
  rw [← hr.2, ← himg, Submodule.finrank_map_subtype_eq]

omit [FiniteDimensional ℂ V] in
/-- `G_U` is finite. -/
theorem finite_reflSub [Finite G] (U : Submodule ℂ V) : Finite (reflSub G U) := by
  have : Finite (compGroup G U) := Finite.of_injective (Subgroup.inclusion (compGroup_le U))
    (Subgroup.inclusion_injective _)
  exact Finite.of_injective (fun g : reflSub G U => (⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩ : compGroup G U))
    fun g h e => Subtype.ext (Subtype.ext (congrArg (fun x : compGroup G U => x.1) e))

/-- The restriction of `G_U` to a `J`-stable subspace `U` is a symplectic reflection group for
the restriction of `J`. -/
theorem isSymplecticReflectionGroup_resGroup (hG : IsSymplecticReflectionGroup J G)
    {U : Submodule ℂ V} (hUJ : J.IsStable U) :
    IsSymplecticReflectionGroup (J.restrict U hUJ) (resGroup G U) := by
  have : Finite G := hG.1
  have : Finite (reflSub G U) := finite_reflSub U
  refine ⟨Finite.of_surjective _ ((restrictHom U).subgroupMap_surjective (reflSub G U)), ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ x
    refine Subtype.ext ?_
    simp only [QuaternionicStructure.coe_restrict_apply, coe_restrictHom]
    exact hG.2.1 g.1 (compGroup_le U ⟨g, hg, rfl⟩) x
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
  exact isSymplecticReflection_restrict hr.2.1 hr.2.2 hfin

/-- The restriction of `G_U` to the span `U` of a component is symplectically irreducible. -/
theorem isSymplecticallyIrreducible_resGroup (hG : IsSymplecticReflectionGroup J G)
    {P : Submodule ℂ V} (hP : P ∈ rootPlanes G) :
    IsSymplecticallyIrreducible (J.restrict _ (isStable_compSpan hG hP))
      (linMaps (resGroup G (compSpan G P) : Set (compSpan G P ≃ₗᵢ[ℂ] compSpan G P))) := by
  set U := compSpan G P
  intro W hWJ hW
  set W' := W.map U.subtype
  have hW'J : J.IsStable W' := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hWJ w hw, rfl⟩
  -- Every root plane in the component lies in `W'` or is orthogonal to it.
  have hdich : ∀ m ∈ planeComp G P, m ≤ W' ∨ m ⟂ W' := by
    intro m hm
    obtain ⟨s, hsG, hs, rfl⟩ := mem_rootPlanes_of_planeComp hP hm
    have hsU : LinearMap.range (1 - linMap s) ≤ U := le_compSpan hm
    set s' : stab U := ⟨s, mem_stab_of_range_le hsU⟩
    have hres : restrictHom U s' ∈ resGroup G U :=
      Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨hsG, hs, hsU⟩)
    have hWs := hW _ ⟨_, hres, rfl⟩
    refine le_or_isOrtho_of_map_le hs (hG.2.1 s hsG) hW'J ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨restrictHom U s' w, hWs ⟨w, hw, rfl⟩, ?_⟩
    simp [s']
  have hadj : ∀ m m', IsAdj (rootPlanes G) m m' → m ∈ planeComp G P → m' ∈ planeComp G P →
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
  have hall : ∀ m ∈ planeComp G P, (m ≤ W' ↔ P ≤ W') := by
    intro m hm
    induction hm with
    | refl => exact Iff.rfl
    | @tail b c hb h ih => exact (hadj b c h hb (hb.tail h)).symm.trans ih
  have hW'U : W' ≤ U := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hPne : P ≠ ⊥ := by
    obtain ⟨r, -, hr, hrP⟩ := hP
    intro h
    have := hr.2
    rw [hrP, h, finrank_bot] at this
    exact absurd this (by norm_num)
  rcases hdich P Relation.ReflTransGen.refl with hPW | hPW
  · right
    have hUW : U ≤ W' := sSup_le fun m hm => (hall m hm).mpr hPW
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_subtype_top]
    exact le_antisymm hW'U hUW
  · left
    have horth : ∀ m ∈ planeComp G P, m ⟂ W' := by
      intro m hm
      rcases hdich m hm with h | h
      · exact absurd (Submodule.isOrtho_self.mp (hPW.symm.mono_left ((hall m hm).mp h))) hPne
      · exact h
    have hUorth : U ⟂ W' := Submodule.isOrtho_sSup_left.mpr horth
    have : W' = ⊥ := Submodule.isOrtho_self.mp (hUorth.mono_left hW'U)
    apply Submodule.map_injective_of_injective U.injective_subtype
    change W' = _
    rw [this, Submodule.map_bot]

/-- **Decomposition into symplectically irreducible groups** [Coh80, Proposition 1.6 (iii)].
Let `G` be a symplectic reflection group, and let `𝒰` be the set of spans of the components of
the root planes. Then `𝒰` is a finite set of nonzero, pairwise orthogonal, `J`-stable,
`G`-invariant subspaces, and `G` fixes the orthogonal complement of their sum pointwise. `G` is
generated by the subgroups `G_U` (`U ∈ 𝒰`), which commute pairwise. Each `G_U` fixes `Uᗮ`
pointwise and is determined by its restriction to `U`, and this restriction is a symplectically
irreducible symplectic reflection group for the restriction of `J` to `U`. -/
theorem decomposition (hG : IsSymplecticReflectionGroup J G) :
    (compSpan G '' rootPlanes G).Finite ∧
    (∀ U ∈ compSpan G '' rootPlanes G, ∀ U' ∈ compSpan G '' rootPlanes G, U ≠ U' → U ⟂ U') ∧
    (∀ U ∈ compSpan G '' rootPlanes G, U ≠ ⊥ ∧ J.IsStable U ∧
      ∀ g ∈ G, U.map (linMap g) = U) ∧
    (∀ g ∈ G, ∀ v ∈ (sSup (compSpan G '' rootPlanes G))ᗮ, g v = v) ∧
    G = ⨆ U ∈ compSpan G '' rootPlanes G, compGroup G U ∧
    (∀ U ∈ compSpan G '' rootPlanes G, ∀ U' ∈ compSpan G '' rootPlanes G, U ≠ U' →
      ∀ g ∈ compGroup G U, ∀ h ∈ compGroup G U', Commute g h) ∧
    (∀ U ∈ compSpan G '' rootPlanes G, ∃ hU : J.IsStable U,
      (∀ g ∈ compGroup G U, ∀ v ∈ Uᗮ, g v = v) ∧
      (∀ g ∈ compGroup G U, (∀ u ∈ U, g u = u) → g = 1) ∧
      IsSymplecticReflectionGroup (J.restrict U hU) (resGroup G U) ∧
      IsSymplecticallyIrreducible (J.restrict U hU)
        (linMaps (resGroup G U : Set (U ≃ₗᵢ[ℂ] U)))) := by
  have : Finite G := hG.1
  have hroot : ∀ r ∈ G, IsSymplecticReflection (linMap r) →
      LinearMap.range (1 - linMap r) ≤ compSpan G (LinearMap.range (1 - linMap r)) :=
    fun r _ _ => le_compSpan Relation.ReflTransGen.refl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((Set.toFinite (G : Set (V ≃ₗᵢ[ℂ] V))).image
      fun r => LinearMap.range (1 - linMap r)).subset ?_).image _
    rintro _ ⟨r, hr, -, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩ hne
    exact (compSpan_eq_or_isOrtho hP hP').resolve_left hne
  · rintro _ ⟨P, hP, rfl⟩
    refine ⟨fun h => ?_, isStable_compSpan hG hP, fun g hg => map_compSpan hG hg hP⟩
    have hle : P ≤ compSpan G P := le_compSpan Relation.ReflTransGen.refl
    rw [h, le_bot_iff] at hle
    obtain ⟨r, -, hr, hrP⟩ := hP
    have := hr.2
    rw [hrP, hle, finrank_bot] at this
    exact absurd this (by norm_num)
  · intro g hg v hv
    rw [← hG.2.2] at hg
    induction hg using Subgroup.closure_induction with
    | mem r hr =>
      refine (fixed_iff_isOrtho r v).mpr fun w hw => ?_
      have hle : LinearMap.range (1 - linMap r) ≤ sSup (compSpan G '' rootPlanes G) :=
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
    conv_lhs => rw [← hG.2.2]
    rw [Subgroup.closure_le]
    rintro r ⟨hrG, hr⟩
    have hmem := mem_compGroup_of hrG hr (hroot r hrG hr)
    have hU : compSpan G (LinearMap.range (1 - linMap r)) ∈ compSpan G '' rootPlanes G :=
      ⟨_, ⟨r, hrG, hr, rfl⟩, rfl⟩
    exact (le_biSup (fun U => compGroup G U) hU) hmem
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩ hne g hg h hh
    have horth := (compSpan_eq_or_isOrtho hP hP').resolve_left hne
    obtain ⟨g', hg', rfl⟩ := hg
    exact commute_of_fix horth g'.2 (fun v hv => compGroup_fix ⟨g', hg', rfl⟩ hv)
      (fun v hv => compGroup_fix hh hv)
  · rintro _ ⟨P, hP, rfl⟩
    exact ⟨isStable_compSpan hG hP, fun g hg v hv => compGroup_fix hg hv,
      fun g hg hU => eq_one_of_compGroup hg hU,
      isSymplecticReflectionGroup_resGroup hG _, isSymplecticallyIrreducible_resGroup hG hP⟩

end Main

end SymplecticReflectionGroup
