/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.Primitive
public import Ulthiel.LinearAlgebra.UnitaryGroup.PoleCount
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.GroupTheory.Index

/-!
# Finite unitary groups of rank two

Let `V` be a complex inner product space of dimension `2`. The unitary group of `V` acts on the
set of lines of `V`, the projective line, and the scalars act trivially. This is the action of
`SO(3)` on the sphere: a line `ℓ` corresponds to the point `2 P_ℓ - 1` of the sphere of traceless
Hermitian operators of square `1`, and `ℓᗮ` to its antipode. A unitary transformation which is not
a scalar has exactly two invariant lines, its eigenlines `ℓ` and `ℓᗮ`: the rotation axis.

For a finite group `G` of unitary transformations, the *poles* are the eigenlines of the elements
of `G` which are not scalars. Counting them (`MulAction.sum_pole_orbits`, `pole_numeric`) gives the
classification of the finite rotation groups. If `G` acts primitively, every orbit of poles has at
least three elements, and `G` modulo scalars has order `12`, `24` or `60`
(`UnitaryGroup.poleType`). This is the first step of the classification of the finite primitive
unitary groups of rank two (`UnitaryGroup.primitive_rankTwo`).

The count of poles follows the proof of [LT, Theorem 5.12], where unit quaternions act on the
sphere of pure unit quaternions instead of the projective line; the other arguments are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module Submodule

namespace UnitaryGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Scalars

/-- The unitary transformations which are scalars. -/
def scalars : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | ∃ c : ℂ, ∀ v, g v = c • v}
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun v => by
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hd, hc, smul_smul]⟩
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, fun v => ?_⟩
    by_cases h0 : c = 0
    · have hv : v = 0 := by
        have := hc (g.symm v)
        simpa [h0] using this
      simp [hv]
    · apply g.injective
      change g (g.symm v) = g (c⁻¹ • v)
      rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hc, smul_smul, inv_mul_cancel₀ h0,
        one_smul]

theorem mem_scalars {g : V ≃ₗᵢ[ℂ] V} : g ∈ scalars ↔ ∃ c : ℂ, ∀ v, g v = c • v := Iff.rfl

instance scalars_normal : (scalars : Subgroup (V ≃ₗᵢ[ℂ] V)).Normal where
  conj_mem := by
    rintro s ⟨c, hc⟩ g
    refine ⟨c, fun v => ?_⟩
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hc, map_smul]
    congr 1
    exact g.apply_symm_apply v

/-- A scalar maps every subspace to itself. -/
theorem map_eq_of_mem_scalars [Nontrivial V] {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ scalars)
    (W : Submodule ℂ V) : W.map (linMap g) = W := by
  obtain ⟨c, hc⟩ := hg
  have hc0 : c ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    intro h0
    apply hv
    apply g.injective
    rw [hc, h0, zero_smul, map_zero]
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [hc] using W.smul_mem c hw
  · intro hv
    exact ⟨c⁻¹ • v, W.smul_mem _ hv, by simp [hc, smul_smul, inv_mul_cancel₀ hc0]⟩

/-- Multiplication by a complex number of absolute value `1`. -/
noncomputable def scalarIso (c : ℂ) (hc : ‖c‖ = 1) : V ≃ₗᵢ[ℂ] V :=
  { LinearEquiv.smulOfNeZero ℂ V c (by rintro rfl; simp at hc) with
    norm_map' := fun v => by simp [norm_smul, hc] }

@[simp]
theorem scalarIso_apply (c : ℂ) (hc : ‖c‖ = 1) (v : V) : scalarIso c hc v = c • v := rfl

theorem scalarIso_mem (c : ℂ) (hc : ‖c‖ = 1) : (scalarIso c hc : V ≃ₗᵢ[ℂ] V) ∈ scalars :=
  ⟨c, fun _ => rfl⟩

end Scalars

variable [FiniteDimensional ℂ V]

section Eigen

variable (hV : finrank ℂ V = 2)
include hV

/-- An orthonormal pair is an orthonormal basis of a space of dimension `2`. -/
noncomputable def pairBasis {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℂ u w = 0) :
    OrthonormalBasis (Fin 2) ℂ V :=
  have hon : Orthonormal ℂ ![u, w] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_self_eq_norm_sq_to_K, hu, hw, huw, inner_eq_zero_symm.mp huw]
  OrthonormalBasis.mk hon (by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hV])])

theorem pairBasis_apply {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℂ u w = 0)
    (i : Fin 2) : pairBasis hV hu hw huw i = ![u, w] i := by
  simp [pairBasis]

/-- Expansion in an orthonormal pair, in dimension `2`. -/
theorem expand_pair {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℂ u w = 0) (v : V) :
    v = inner ℂ u v • u + inner ℂ w v • w := by
  have := (pairBasis hV hu hw huw).sum_repr' v
  simp only [Fin.sum_univ_two, pairBasis_apply] at this
  simpa using this.symm

/-- Every unitary transformation of a space of dimension `2` has an orthonormal basis of
eigenvectors. -/
theorem exists_eigenbasis (g : V ≃ₗᵢ[ℂ] V) :
    ∃ u w : V, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℂ u w = 0 ∧ ∃ α β : ℂ, g u = α • u ∧ g w = β • w := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue (linMap g)
  obtain ⟨u₀, hu₀⟩ := hα.exists_hasEigenvector
  have hu₀0 : u₀ ≠ 0 := hu₀.2
  set u : V := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hu₀0]
  have hgu : g u = α • u := by
    have := Module.End.mem_eigenspace_iff.mp hu₀.1
    simp only [linMap_apply] at this
    simp only [u, map_smul, this, smul_comm α]
  have : Fact (finrank ℂ V = 1 + 1) := ⟨by omega⟩
  have hu0 : u ≠ 0 := by rintro h; simp [h] at hu
  have hfin : finrank ℂ (ℂ ∙ u)ᗮ = 1 := finrank_orthogonal_span_singleton hu0
  have : Nontrivial (ℂ ∙ u)ᗮ := Module.nontrivial_of_finrank_eq_succ hfin
  obtain ⟨⟨w₀, hw₀mem⟩, hw₀⟩ := exists_ne (0 : (ℂ ∙ u)ᗮ)
  have hw₀0 : w₀ ≠ 0 := fun h => hw₀ (Subtype.ext h)
  set w : V := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hw₀0]
  have huw : inner ℂ u w = 0 := by
    have := mem_orthogonal_singleton_iff_inner_right.mp hw₀mem
    rw [inner_smul_right, this, mul_zero]
  -- `g` maps `w` to a multiple of `w`, since `(u, g w) = (g⁻¹ u, w) = 0`.
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hu0
    apply g.injective
    rw [hgu, zero_smul, map_zero]
  have hsymm : g.symm u = α⁻¹ • u := by
    apply g.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hgu, smul_smul, inv_mul_cancel₀ hα0,
      one_smul]
  have hugw : inner ℂ u (g w) = 0 := by
    rw [← LinearIsometryEquiv.apply_symm_apply g u, LinearIsometryEquiv.inner_map_map, hsymm,
      inner_smul_left, huw, mul_zero]
  refine ⟨u, w, hu, hw, huw, α, inner ℂ w (g w), hgu, ?_⟩
  have := expand_pair hV hu hw huw (g w)
  rw [hugw, zero_smul, zero_add] at this
  exact this

/-- In an orthonormal eigenbasis, a unitary transformation which is not a scalar has two different
eigenvalues. -/
theorem ne_of_not_mem_scalars {g : V ≃ₗᵢ[ℂ] V} (hg : g ∉ scalars) {u w : V} (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) (huw : inner ℂ u w = 0) {α β : ℂ} (hgu : g u = α • u) (hgw : g w = β • w) :
    α ≠ β := by
  rintro rfl
  refine hg ⟨α, fun v => ?_⟩
  conv_lhs => rw [expand_pair hV hu hw huw v]
  conv_rhs => rw [expand_pair hV hu hw huw v]
  simp only [map_add, map_smul, hgu, hgw, smul_add, smul_comm α]

/-- The invariant lines of a unitary transformation with two different eigenvalues are its
eigenlines. -/
theorem eq_of_map_eq {g : V ≃ₗᵢ[ℂ] V} {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : inner ℂ u w = 0) {α β : ℂ} (hgu : g u = α • u) (hgw : g w = β • w) (hαβ : α ≠ β)
    {ℓ : Submodule ℂ V} (hℓ : finrank ℂ ℓ = 1) (hg : ℓ.map (linMap g) = ℓ) :
    ℓ = ℂ ∙ u ∨ ℓ = ℂ ∙ w := by
  have : Nontrivial ℓ := Module.nontrivial_of_finrank_eq_succ hℓ
  obtain ⟨⟨v, hvℓ⟩, hv⟩ := exists_ne (0 : ℓ)
  have hv0 : v ≠ 0 := fun h => hv (Subtype.ext h)
  have hℓv : ℓ = ℂ ∙ v := by
    refine (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem v ℓ).mpr hvℓ) ?_).symm
    rw [hℓ, finrank_span_singleton hv0]
  have hgv : g v ∈ ℓ := by
    rw [← hg]
    exact ⟨v, hvℓ, rfl⟩
  rw [hℓv, mem_span_singleton] at hgv
  obtain ⟨γ, hγ⟩ := hgv
  have hexp := expand_pair hV hu hw huw v
  set x := inner ℂ u v
  set y := inner ℂ w v
  have hgv' : g v = (x * α) • u + (y * β) • w := by
    conv_lhs => rw [hexp]
    simp only [map_add, map_smul, hgu, hgw, smul_smul]
  have hcoef : ∀ a b c d : ℂ, a • u + b • w = c • u + d • w → a = c ∧ b = d := by
    intro a b c d h
    have h1 := congrArg (inner ℂ u) h
    have h2 := congrArg (inner ℂ w) h
    simp only [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, hw, huw,
      inner_eq_zero_symm.mp huw] at h1 h2
    simp at h1 h2
    exact ⟨h1, h2⟩
  have hγv : γ • v = (γ * x) • u + (γ * y) • w := by
    conv_lhs => rw [hexp]
    simp only [smul_add, smul_smul]
  obtain ⟨h1, h2⟩ := hcoef _ _ _ _ (hgv'.symm.trans (hγ.symm.trans hγv))
  rw [hℓv]
  by_cases hx : x = 0
  · right
    have hy : y ≠ 0 := by
      rintro hy
      apply hv0
      rw [hexp, hx, hy, zero_smul, zero_smul, add_zero]
    rw [hexp, hx, zero_smul, zero_add, span_singleton_smul_eq (IsUnit.mk0 _ hy)]
  · left
    have hy : y = 0 := by
      by_contra hy
      apply hαβ
      have ha : α = γ := mul_left_cancel₀ hx (by rw [h1, mul_comm])
      have hb : β = γ := mul_left_cancel₀ hy (by rw [h2, mul_comm])
      rw [ha, hb]
    rw [hexp, hy, zero_smul, add_zero, span_singleton_smul_eq (IsUnit.mk0 _ hx)]

end Eigen

omit [FiniteDimensional ℂ V] in
/-- The eigenlines of a unitary transformation are invariant. -/
theorem map_span_eigen {g : V ≃ₗᵢ[ℂ] V} {u : V} {α : ℂ} (hu : u ≠ 0) (hgu : g u = α • u) :
    (ℂ ∙ u).map (linMap g) = ℂ ∙ u := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hu
    apply g.injective
    rw [hgu, zero_smul, map_zero]
  rw [Submodule.map_span, Set.image_singleton, linMap_apply, hgu,
    span_singleton_smul_eq (IsUnit.mk0 _ hα0)]

section Primitive

/-- A group of unitary transformations which permutes `{E, Eᗮ}` for a nontrivial proper subspace
`E` is imprimitive. -/
theorem isImprimitive_of_pair {G : Set (V ≃ₗᵢ[ℂ] V)} (E : Submodule ℂ V) (hbot : E ≠ ⊥)
    (htop : E ≠ ⊤) (hE : ∀ g ∈ G, E.map (linMap g) = E ∨ E.map (linMap g) = Eᗮ) :
    Module.End.IsImprimitive (linMaps G) := by
  have hbot' : Eᗮ ≠ ⊥ := fun h => htop (orthogonal_eq_bot_iff.mp h)
  have hne : E ≠ Eᗮ := by
    intro h
    apply hbot
    have := E.inf_orthogonal_eq_bot
    rwa [← h, inf_idem] at this
  refine ⟨{E, Eᗮ}, ⟨E, by simp, Eᗮ, by simp, hne⟩, ?_, (sSupIndep_pair hne).mpr
    E.orthogonal_disjoint, by rw [sSup_pair, sup_orthogonal_of_hasOrthogonalProjection], ?_⟩
  · rintro (h | h)
    · exact hbot h.symm
    · exact hbot' h.symm
  · rintro _ ⟨g, hg, rfl⟩ W (rfl | rfl)
    · rcases hE g hg with h | h
      · simp [h]
      · simp [h]
    · have hmap : Eᗮ.map (linMap g) = (E.map (linMap g))ᗮ :=
        Submodule.map_orthogonal_equiv E g
      rcases hE g hg with h | h
      · simp [hmap, h]
      · simp [hmap, h, orthogonal_orthogonal]

/-- If `G` acts primitively and `ℓ` is a nontrivial proper subspace, some element of `G` maps `ℓ`
neither to `ℓ` nor to `ℓᗮ`. -/
theorem exists_map_ne {G : Set (V ≃ₗᵢ[ℂ] V)} (hG : Module.End.IsPrimitive (linMaps G))
    (ℓ : Submodule ℂ V) (hbot : ℓ ≠ ⊥) (htop : ℓ ≠ ⊤) :
    ∃ g ∈ G, ℓ.map (linMap g) ≠ ℓ ∧ ℓ.map (linMap g) ≠ ℓᗮ := by
  by_contra h
  push Not at h
  exact hG (isImprimitive_of_pair ℓ hbot htop fun g hg => by
    by_cases h1 : ℓ.map (linMap g) = ℓ
    · exact Or.inl h1
    · exact Or.inr (h g hg h1))

end Primitive

section Poles

/-- The *poles* of a group `G` of unitary transformations: the lines which are invariant under some
element of `G` which is not a scalar. -/
def poles (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Set (Submodule ℂ V) :=
  {ℓ | finrank ℂ ℓ = 1 ∧ ∃ g ∈ G, g ∉ scalars ∧ ℓ.map (linMap g) = ℓ}

omit [FiniteDimensional ℂ V] in
theorem map_linMap_one (ℓ : Submodule ℂ V) : ℓ.map (linMap 1) = ℓ :=
  Submodule.map_id ℓ

omit [FiniteDimensional ℂ V] in
/-- `G` permutes its poles. -/
theorem map_mem_poles {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ poles G)
    {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) : ℓ.map (linMap g) ∈ poles G := by
  obtain ⟨h1, h, hh, hns, hmap⟩ := hℓ
  refine ⟨by rw [LinearEquiv.finrank_map_eq g.toLinearEquiv ℓ, h1], g * h * g⁻¹,
    G.mul_mem (G.mul_mem hg hh) (G.inv_mem hg), fun hs => hns ?_, ?_⟩
  · have := scalars_normal.conj_mem _ hs g⁻¹
    simpa [mul_assoc] using this
  · rw [← map_linMap_mul, show g * h * g⁻¹ * g = g * h by group, map_linMap_mul, hmap]

/-- The action of `G` on its poles. -/
instance polesAction (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : MulAction G (poles G) where
  smul g ℓ := ⟨ℓ.1.map (linMap g.1), map_mem_poles ℓ.2 g.2⟩
  one_smul ℓ := Subtype.ext (map_linMap_one ℓ.1)
  mul_smul g h ℓ := Subtype.ext (map_linMap_mul ℓ.1 g.1 h.1)

omit [FiniteDimensional ℂ V] in
theorem coe_smul_poles {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (g : G) (ℓ : poles G) :
    ((g • ℓ : poles G) : Submodule ℂ V) = (ℓ : Submodule ℂ V).map (linMap g.1) := rfl

variable (hV : finrank ℂ V = 2)
include hV

/-- In dimension `2`, the orthogonal complement of the line through a unit vector `u` is the line
through any unit vector orthogonal to `u`. -/
theorem orthogonal_span_eq {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℂ u w = 0) :
    (ℂ ∙ u)ᗮ = ℂ ∙ w := by
  have : Fact (finrank ℂ V = 1 + 1) := ⟨by omega⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [span_singleton_le_iff_mem]
    exact mem_orthogonal_singleton_iff_inner_right.mpr huw
  · rw [finrank_span_singleton hw0, finrank_orthogonal_span_singleton (n := 1) hu0]

/-- A unitary transformation which is not a scalar and fixes two different lines `ℓ` and `m` has
`m = ℓᗮ`. -/
theorem eq_orthogonal_of_fixed {g : V ≃ₗᵢ[ℂ] V} (hg : g ∉ scalars) {ℓ m : Submodule ℂ V}
    (hℓ : finrank ℂ ℓ = 1) (hm : finrank ℂ m = 1) (hgℓ : ℓ.map (linMap g) = ℓ)
    (hgm : m.map (linMap g) = m) (hne : ℓ ≠ m) : m = ℓᗮ := by
  obtain ⟨u, w, hu, hw, huw, α, β, hgu, hgw⟩ := exists_eigenbasis hV g
  have hαβ := ne_of_not_mem_scalars hV hg hu hw huw hgu hgw
  have hwu : inner ℂ w u = 0 := inner_eq_zero_symm.mp huw
  rcases eq_of_map_eq hV hu hw huw hgu hgw hαβ hℓ hgℓ with rfl | rfl <;>
    rcases eq_of_map_eq hV hu hw huw hgu hgw hαβ hm hgm with rfl | rfl
  · exact absurd rfl hne
  · exact (orthogonal_span_eq hV hu hw huw).symm
  · exact (orthogonal_span_eq hV hw hu hwu).symm
  · exact absurd rfl hne

/-- The poles fixed by an element which is not a scalar are its two eigenlines. -/
theorem ncard_fixed_poles {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {g : G} (hg : g.1 ∉ scalars) :
    (MulAction.fixedBy (poles G) g).ncard = 2 := by
  obtain ⟨u, w, hu, hw, huw, α, β, hgu, hgw⟩ := exists_eigenbasis hV g.1
  have hαβ := ne_of_not_mem_scalars hV hg hu hw huw hgu hgw
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hpu : (ℂ ∙ u) ∈ poles G := ⟨finrank_span_singleton hu0, g.1, g.2, hg, map_span_eigen hu0 hgu⟩
  have hpw : (ℂ ∙ w) ∈ poles G := ⟨finrank_span_singleton hw0, g.1, g.2, hg, map_span_eigen hw0 hgw⟩
  have hne : (⟨ℂ ∙ u, hpu⟩ : poles G) ≠ ⟨ℂ ∙ w, hpw⟩ := by
    intro h
    have h' : (ℂ ∙ u) = ℂ ∙ w := congrArg Subtype.val h
    have hwmem : w ∈ ℂ ∙ u := h' ▸ mem_span_singleton_self w
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hwmem
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at huw
    norm_num at huw
    simp [huw] at hw
  have : MulAction.fixedBy (poles G) g = {⟨ℂ ∙ u, hpu⟩, ⟨ℂ ∙ w, hpw⟩} := by
    ext ℓ
    simp only [MulAction.mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : (ℓ : Submodule ℂ V).map (linMap g.1) = ℓ := congrArg Subtype.val h
      rcases eq_of_map_eq hV hu hw huw hgu hgw hαβ ℓ.2.1 h' with h1 | h1
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h1)
    · rintro (rfl | rfl)
      · exact Subtype.ext (map_span_eigen hu0 hgu)
      · exact Subtype.ext (map_span_eigen hw0 hgw)
  rw [this, Set.ncard_pair hne]

/-- A finite group has finitely many poles. -/
theorem poles_finite (G : Subgroup (V ≃ₗᵢ[ℂ] V)) [Finite G] : (poles G).Finite := by
  have hGf : (G : Set (V ≃ₗᵢ[ℂ] V)).Finite := Set.toFinite _
  refine Set.Finite.subset (hGf.biUnion fun g _ =>
    (show {ℓ : Submodule ℂ V | finrank ℂ ℓ = 1 ∧ g ∉ scalars ∧ ℓ.map (linMap g) = ℓ}.Finite
      from ?_))
    ?_
  · by_cases hg : g ∈ scalars
    · exact Set.Finite.subset Set.finite_empty fun ℓ hℓ => hℓ.2.1 hg
    obtain ⟨u, w, hu, hw, huw, α, β, hgu, hgw⟩ := exists_eigenbasis hV g
    have hαβ := ne_of_not_mem_scalars hV hg hu hw huw hgu hgw
    refine (Set.toFinite ({ℂ ∙ u, ℂ ∙ w} : Set (Submodule ℂ V))).subset fun ℓ hℓ => ?_
    rcases eq_of_map_eq hV hu hw huw hgu hgw hαβ hℓ.1 hℓ.2.2 with h | h <;> simp [h]
  · rintro ℓ ⟨h1, g, hg, hns, hmap⟩
    exact Set.mem_biUnion hg ⟨h1, hns, hmap⟩

end Poles

section PoleType

variable (hV : finrank ℂ V = 2)
include hV

omit [FiniteDimensional ℂ V] in
/-- Scalars fix every pole. -/
theorem scalars_le_stabilizer (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (ℓ : poles G) :
    scalars.subgroupOf G ≤ MulAction.stabilizer G ℓ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  intro g hg
  exact Subtype.ext (map_eq_of_mem_scalars hg _)

/-- A primitive group contains an element which is not a scalar. -/
theorem exists_not_mem_scalars {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) : ∃ g ∈ G, g ∉ scalars := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hfin : finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv
  obtain ⟨g, hg, hne, -⟩ := exists_map_ne hG (ℂ ∙ v)
    (fun h => by rw [h, finrank_bot] at hfin; exact zero_ne_one hfin)
    (fun h => by rw [h, finrank_top, hV] at hfin; exact absurd hfin (by norm_num))
  exact ⟨g, hg, fun hs => hne (map_eq_of_mem_scalars hs _)⟩

/-- If `G` acts primitively, every orbit of poles has at least three elements. -/
theorem three_le_ncard_orbit {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) [Finite G] (ℓ : poles G) :
    3 ≤ (MulAction.orbit G ℓ).ncard := by
  have hfin := ℓ.2.1
  obtain ⟨g, hg, hne1, hne2⟩ := exists_map_ne hG (ℓ : Submodule ℂ V)
    (fun h => by rw [h, finrank_bot] at hfin; exact zero_ne_one hfin)
    (fun h => by rw [h, finrank_top, hV] at hfin; exact absurd hfin (by norm_num))
  set m : poles G := (⟨g, hg⟩ : G) • ℓ
  obtain ⟨-, h, hh, hns, hmap⟩ := m.2
  have hm1 : m ≠ ℓ := fun h => hne1 (congrArg Subtype.val h)
  have hhm : (⟨h, hh⟩ : G) • m = m := Subtype.ext hmap
  have h1 : (⟨h, hh⟩ : G) • ℓ ≠ ℓ := by
    intro h1
    have hmℓ : (m : Submodule ℂ V) = (ℓ : Submodule ℂ V)ᗮ :=
      eq_orthogonal_of_fixed hV hns ℓ.2.1 m.2.1 (congrArg Subtype.val h1) hmap
        (fun h => hm1 (Subtype.ext h).symm)
    exact hne2 hmℓ
  have h2 : (⟨h, hh⟩ : G) • ℓ ≠ m := by
    intro h2
    rw [← hhm] at h2
    exact hm1 (smul_left_cancel _ h2).symm
  have hsub : ({ℓ, m, (⟨h, hh⟩ : G) • ℓ} : Set (poles G)) ⊆ MulAction.orbit G ℓ := by
    rintro x (rfl | rfl | rfl)
    · exact MulAction.mem_orbit_self _
    · exact MulAction.mem_orbit _ _
    · exact MulAction.mem_orbit _ _
  have : Finite (poles G) := (poles_finite hV G).to_subtype
  calc 3 = ({ℓ, m, (⟨h, hh⟩ : G) • ℓ} : Set (poles G)).ncard :=
        (Set.ncard_eq_three.mpr ⟨ℓ, m, _, hm1.symm, h1.symm, h2.symm, rfl⟩).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

omit hV [FiniteDimensional ℂ V] in
/-- Poles in the same orbit have stabilizers of the same order. -/
theorem card_stabilizer_out {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (ℓ : poles G) :
    Nat.card (MulAction.stabilizer G
        (Quotient.mk (MulAction.orbitRel G (poles G)) ℓ).out) =
      Nat.card (MulAction.stabilizer G ℓ) := by
  have := Quotient.mk_out (s := MulAction.orbitRel G (poles G)) ℓ
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp this
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

/-- **The orbits of poles of a primitive finite unitary group of rank two.** Let `G` be a finite
group of unitary transformations of a space of dimension `2` acting primitively, and let `Z` be
the group of scalars in `G`. Then there is `t ∈ {3, 4, 5}` such that `|G| = N |Z|` with
`N = 12, 24, 60`, and there are exactly three orbits of poles, with stabilizers of orders `2 |Z|`,
`3 |Z|` and `t |Z|`. This is the count of poles in the proof of [LT, Theorem 5.12], applied to
the action on the projective line. -/
theorem poleOrbits {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ t : ℕ, (t = 3 ∨ t = 4 ∨ t = 5) ∧
      Nat.card G = (if t = 3 then 12 else if t = 4 then 24 else 60) *
        Nat.card (scalars.subgroupOf G) ∧
      ∃ p₂ p₃ pₜ : poles G,
        Nat.card (MulAction.stabilizer G p₂) = 2 * Nat.card (scalars.subgroupOf G) ∧
        Nat.card (MulAction.stabilizer G p₃) = 3 * Nat.card (scalars.subgroupOf G) ∧
        Nat.card (MulAction.stabilizer G pₜ) = t * Nat.card (scalars.subgroupOf G) ∧
        (∀ ℓ : poles G, ℓ ∈ MulAction.orbit G p₂ ∨ ℓ ∈ MulAction.orbit G p₃ ∨
          ℓ ∈ MulAction.orbit G pₜ) ∧
        pₜ ∉ MulAction.orbit G p₃ := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  set Z := scalars.subgroupOf G with hZdef
  have : Finite (poles G) := (poles_finite hV G).to_subtype
  have : Fintype G := Fintype.ofFinite _
  have : Fintype (poles G) := Fintype.ofFinite _
  have hZ : ∀ g ∈ Z, ∀ ℓ : poles G, g • ℓ = ℓ := fun g hg ℓ =>
    scalars_le_stabilizer hV G ℓ hg
  have h2 : ∀ g ∉ Z, Fintype.card (MulAction.fixedBy (poles G) g) = 2 := by
    intro g hg
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ncard_fixed_poles hV hg
  have hsum := MulAction.sum_pole_orbits Z hZ h2
  simp only [← Nat.card_eq_fintype_card] at hsum
  -- Numbers.
  set z := Nat.card Z
  have hz : 0 < z := Nat.card_pos
  have hzG : z ∣ Nat.card G := Subgroup.card_subgroup_dvd_card Z
  have hzS : ∀ ℓ : poles G, z ∣ Nat.card (MulAction.stabilizer G ℓ) := fun ℓ =>
    Subgroup.card_dvd_of_le (scalars_le_stabilizer hV G ℓ)
  set N := Nat.card G / z
  have hGN : Nat.card G = N * z := (Nat.div_mul_cancel hzG).symm
  set Ω := Quotient (MulAction.orbitRel G (poles G))
  set n : Ω → ℕ := fun ω => Nat.card (MulAction.stabilizer G ω.out) / z
  have hSn : ∀ ω : Ω, Nat.card (MulAction.stabilizer G ω.out) = n ω * z := fun ω =>
    (Nat.div_mul_cancel (hzS ω.out)).symm
  have hzQ : (0 : ℚ) < z := by exact_mod_cast hz
  -- `n ω ≥ 2`: the stabilizer contains an element which is not a scalar.
  have hn : ∀ ω : Ω, 2 ≤ n ω := by
    intro ω
    obtain ⟨-, h, hh, hns, hmap⟩ := ω.out.2
    have hlt : (Z : Set G) ⊂ MulAction.stabilizer G ω.out := by
      refine ⟨scalars_le_stabilizer hV G _, fun hle => hns ?_⟩
      exact hle (show (⟨h, hh⟩ : G) ∈ MulAction.stabilizer G ω.out from Subtype.ext hmap)
    have hcard : z < Nat.card (MulAction.stabilizer G ω.out) := by
      change Nat.card Z < _
      rw [← SetLike.coe_sort_coe, ← SetLike.coe_sort_coe (MulAction.stabilizer _ _),
        Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard hlt (Set.toFinite _)
    rw [hSn] at hcard
    have : 1 < n ω := by
      by_contra h1
      push Not at h1
      have := Nat.mul_le_mul_right z h1
      omega
    omega
  -- `3 n ω ≤ N`: every orbit has at least three elements.
  have hbig : ∀ ω : Ω, 3 * n ω ≤ N := by
    intro ω
    have h3 := three_le_ncard_orbit hV hG ω.out
    have hidx := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
    rw [MulAction.index_stabilizer, hSn, hGN] at hidx
    have : n ω * 3 ≤ N := by
      have h' : n ω * (MulAction.orbit G ω.out).ncard = N := by
        have := hidx
        rw [mul_assoc, mul_comm z, ← mul_assoc] at this
        exact Nat.eq_of_mul_eq_mul_right hz this
      calc n ω * 3 ≤ n ω * (MulAction.orbit G ω.out).ncard := Nat.mul_le_mul_left _ h3
        _ = N := h'
    omega
  -- `N ≥ 2`.
  have hN : 2 ≤ N := by
    obtain ⟨g, hg, hns⟩ := exists_not_mem_scalars hV hG
    obtain ⟨u, w, hu, hw, huw, α, β, hgu, hgw⟩ := exists_eigenbasis hV g
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    let ℓ : poles G := ⟨ℂ ∙ u, finrank_span_singleton hu0, g, hg, hns, map_span_eigen hu0 hgu⟩
    have := hbig (Quotient.mk _ ℓ)
    have := hn (Quotient.mk _ ℓ)
    omega
  -- The equation `∑ (1 - 1 / n) = 2 - 2 / N`.
  have heq : ∑ ω : Ω, (1 - 1 / (n ω : ℚ)) = 2 - 2 / N := by
    have hNQ : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [show (2 : ℚ) - 2 / N = 2 - 2 * (z : ℚ) / Nat.card G by
      rw [hGN]; push_cast; field_simp, ← hsum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hSn]
    have : (0 : ℚ) < n ω := by exact_mod_cast (by have := hn ω; omega : 0 < n ω)
    push_cast
    field_simp
  -- Translate the numerical classification.
  have hstab : ∀ ℓ : poles G,
      Nat.card (MulAction.stabilizer G ℓ) = n (Quotient.mk _ ℓ) * z := fun ℓ => by
    rw [← hSn, card_stabilizer_out]
  obtain ⟨t, ht, hNt, a, b, c, -, -, hbc, hmem, ha, hb, hc⟩ := pole_numeric n N hN hn hbig heq
  have horb : ∀ (ω : Ω) (ℓ : poles G), Quotient.mk _ ℓ = ω → ℓ ∈ MulAction.orbit G ω.out := by
    intro ω ℓ h
    rw [← h]
    exact MulAction.mem_orbit_symm.mp
      (MulAction.orbitRel_apply.mp (Quotient.mk_out (s := MulAction.orbitRel G (poles G)) ℓ))
  refine ⟨t, ht, by rw [hGN, hNt], a.out, b.out, c.out, by rw [hSn, ha], by rw [hSn, hb],
    by rw [hSn, hc], fun ℓ => ?_, fun h => hbc ?_⟩
  · rcases hmem (Quotient.mk _ ℓ) with h | h | h
    · exact Or.inl (horb a ℓ h)
    · exact Or.inr (Or.inl (horb b ℓ h))
    · exact Or.inr (Or.inr (horb c ℓ h))
  · have h' : (Quotient.mk _ c.out : Ω) = Quotient.mk _ b.out :=
      Quotient.sound (MulAction.orbitRel_apply.mpr h)
    rw [Quotient.out_eq, Quotient.out_eq] at h'
    exact h'.symm

omit hV [FiniteDimensional ℂ V] in
/-- Poles in the same orbit have stabilizers of the same order. -/
theorem card_stabilizer_of_mem_orbit {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {ℓ m : poles G}
    (h : m ∈ MulAction.orbit G ℓ) :
    Nat.card (MulAction.stabilizer G m) = Nat.card (MulAction.stabilizer G ℓ) := by
  obtain ⟨g, rfl⟩ := h
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

/-- **The type of a primitive finite unitary group of rank two.** Let `G` be a finite group of
unitary transformations of a space of dimension `2` acting primitively, and let `Z` be the group of
scalars in `G`. Then there is `t ∈ {3, 4, 5}` such that `|G| = N |Z|` with `N = 12, 24, 60`, the
stabilizer of every pole has order `k |Z|` with `k ∈ {2, 3, t}`, and some pole has stabilizer of
order `t |Z|`. -/
theorem poleType {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ t : ℕ, (t = 3 ∨ t = 4 ∨ t = 5) ∧
      Nat.card G = (if t = 3 then 12 else if t = 4 then 24 else 60) *
        Nat.card (scalars.subgroupOf G) ∧
      (∀ ℓ : poles G, ∃ k, (k = 2 ∨ k = 3 ∨ k = t) ∧
        Nat.card (MulAction.stabilizer G ℓ) = k * Nat.card (scalars.subgroupOf G)) ∧
      ∃ ℓ : poles G, Nat.card (MulAction.stabilizer G ℓ) = t * Nat.card (scalars.subgroupOf G) := by
  obtain ⟨t, ht, hcard, p₂, p₃, pₜ, h₂, h₃, hₜ, hall, -⟩ := poleOrbits hV hG
  refine ⟨t, ht, hcard, fun ℓ => ?_, pₜ, hₜ⟩
  rcases hall ℓ with h | h | h
  · exact ⟨2, Or.inl rfl, by rw [card_stabilizer_of_mem_orbit h, h₂]⟩
  · exact ⟨3, Or.inr (Or.inl rfl), by rw [card_stabilizer_of_mem_orbit h, h₃]⟩
  · exact ⟨t, Or.inr (Or.inr rfl), by rw [card_stabilizer_of_mem_orbit h, hₜ]⟩

end PoleType

section Orders

variable (hV : finrank ℂ V = 2)
include hV

omit [FiniteDimensional ℂ V] in
/-- If the stabilizer of a pole has order `k |Z|`, the `k`-th power of each of its elements is a
scalar. -/
theorem pow_mem_scalars_of_mem_stabilizer {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] (ℓ : poles G)
    {k : ℕ} (hk : Nat.card (MulAction.stabilizer G ℓ) = k * Nat.card (scalars.subgroupOf G))
    {g : G} (hg : g ∈ MulAction.stabilizer G ℓ) : g.1 ^ k ∈ scalars := by
  set H := MulAction.stabilizer G ℓ
  set Z := scalars.subgroupOf G
  have hZH : Z ≤ H := scalars_le_stabilizer hV G ℓ
  have hZn : Z.Normal := scalars_normal.subgroupOf G
  set Z' := Z.subgroupOf H
  have hZ'n : Z'.Normal := hZn.subgroupOf H
  have hcardZ' : Nat.card Z' = Nat.card Z :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZH).toEquiv
  have hq : Nat.card (H ⧸ Z') * Nat.card Z = Nat.card H := by
    rw [← hcardZ']; exact (Subgroup.card_eq_card_quotient_mul_card_subgroup Z').symm
  have hz : 0 < Nat.card Z := Nat.card_pos
  have hqk : Nat.card (H ⧸ Z') = k := by
    rw [hk] at hq; exact Nat.eq_of_mul_eq_mul_right hz hq
  have h1 : ((⟨g, hg⟩ : H) : H ⧸ Z') ^ k = 1 := by rw [← hqk]; exact pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
  simpa [Z', Z, Subgroup.mem_subgroupOf] using h1

/-- **Orders modulo scalars.** If the stabilizers of the poles of `G` have orders `k |Z|` with
`k ∈ {2, 3, t}`, then for every `g ∈ G` one of `g, g², g³, gᵗ` is a scalar. -/
theorem pow_mem_scalars_of_type {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] {t : ℕ}
    (ht : ∀ ℓ : poles G, ∃ k, (k = 2 ∨ k = 3 ∨ k = t) ∧
      Nat.card (MulAction.stabilizer G ℓ) = k * Nat.card (scalars.subgroupOf G))
    {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) :
    g ∈ scalars ∨ g ^ 2 ∈ scalars ∨ g ^ 3 ∈ scalars ∨ g ^ t ∈ scalars := by
  by_cases hs : g ∈ scalars
  · exact Or.inl hs
  obtain ⟨u, w, hu, hw, huw, α, β, hgu, hgw⟩ := exists_eigenbasis hV g
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  let ℓ : poles G := ⟨ℂ ∙ u, finrank_span_singleton hu0, g, hg, hs, map_span_eigen hu0 hgu⟩
  have hmem : (⟨g, hg⟩ : G) ∈ MulAction.stabilizer G ℓ := Subtype.ext (map_span_eigen hu0 hgu)
  obtain ⟨k, hk, hcard⟩ := ht ℓ
  have := pow_mem_scalars_of_mem_stabilizer hV ℓ hcard hmem
  rcases hk with rfl | rfl | rfl
  · exact Or.inr (Or.inl this)
  · exact Or.inr (Or.inr (Or.inl this))
  · exact Or.inr (Or.inr (Or.inr this))

/-- **Rotations about a pole.** Let `ℓ = ℂ e₁` be a pole whose stabilizer has order `t |Z|`, and
let `e₂ ⟂ e₁` be a unit vector. For every `t`-th root of unity `ζ` there is `g ∈ G` with
`g e₁ = ζ β e₁` and `g e₂ = β e₂` for some `|β| = 1`. Indeed `g ↦ (e₁, g e₁) / (e₂, g e₂)` maps the
stabilizer onto a group of order `t` of roots of unity, which is the group of all `t`-th roots of
unity. -/
theorem exists_ratio {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] (ℓ : poles G) {e₁ e₂ : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0)
    (hℓ : (ℓ : Submodule ℂ V) = ℂ ∙ e₁) {t : ℕ} [NeZero t]
    (hk : Nat.card (MulAction.stabilizer G ℓ) = t * Nat.card (scalars.subgroupOf G))
    {ζ : ℂ} (hζ : ζ ^ t = 1) :
    ∃ g ∈ G, ∃ β : ℂ, ‖β‖ = 1 ∧ g e₁ = (ζ * β) • e₁ ∧ g e₂ = β • e₂ := by
  set H := MulAction.stabilizer G ℓ
  set Z := scalars.subgroupOf G
  -- Elements of the stabilizer are diagonal in `e₁, e₂`.
  have hdiag : ∀ g : H, (g.1.1 e₁ = inner ℂ e₁ (g.1.1 e₁) • e₁) ∧
      (g.1.1 e₂ = inner ℂ e₂ (g.1.1 e₂) • e₂) := by
    intro g
    have hfix : (ℂ ∙ e₁).map (linMap g.1.1) = ℂ ∙ e₁ := by
      have := congrArg Subtype.val g.2
      rw [← hℓ]; exact this
    have hmem : g.1.1 e₁ ∈ ℂ ∙ e₁ := by rw [← hfix]; exact ⟨e₁, mem_span_singleton_self _, rfl⟩
    obtain ⟨a, ha⟩ := mem_span_singleton.mp hmem
    have h1 : g.1.1 e₁ = inner ℂ e₁ (g.1.1 e₁) • e₁ := by
      rw [← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁]; simp
    refine ⟨h1, ?_⟩
    have ha0 : inner ℂ e₁ (g.1.1 e₁) ≠ 0 := by
      intro h0
      have : g.1.1 e₁ = 0 := by rw [h1, h0, zero_smul]
      have h' : ‖g.1.1 e₁‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he₁]
      rw [this, norm_zero] at h'
      exact zero_ne_one h'
    have horth : inner ℂ e₁ (g.1.1 e₂) = 0 := by
      have := g.1.1.inner_map_map e₁ e₂
      rw [h₁₂, h1, inner_smul_left] at this
      refine (mul_eq_zero.mp this).resolve_left fun h => ha0 ?_
      simpa using congrArg (starRingEnd ℂ) h
    have := expand_pair hV he₁ he₂ h₁₂ (g.1.1 e₂)
    rw [horth, zero_smul, zero_add] at this
    exact this
  have hnorm : ∀ g : H, ‖inner ℂ e₁ (g.1.1 e₁)‖ = 1 ∧ ‖inner ℂ e₂ (g.1.1 e₂)‖ = 1 := by
    intro g
    obtain ⟨h1, h2⟩ := hdiag g
    have n1 : ‖g.1.1 e₁‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he₁]
    have n2 : ‖g.1.1 e₂‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he₂]
    rw [h1, norm_smul, he₁, mul_one] at n1
    rw [h2, norm_smul, he₂, mul_one] at n2
    exact ⟨n1, n2⟩
  have hne : ∀ g : H, inner ℂ e₂ (g.1.1 e₂) ≠ 0 := fun g h0 => by
    have := (hnorm g).2; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hne1 : ∀ g : H, inner ℂ e₁ (g.1.1 e₁) ≠ 0 := fun g h0 => by
    have := (hnorm g).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hmul1 : ∀ g h : H, inner ℂ e₁ ((g * h).1.1 e₁) =
      inner ℂ e₁ (g.1.1 e₁) * inner ℂ e₁ (h.1.1 e₁) := by
    intro g h
    change inner ℂ e₁ (g.1.1 (h.1.1 e₁)) = _
    conv_lhs => rw [(hdiag h).1]
    rw [map_smul, inner_smul_right, mul_comm]
  have hmul2 : ∀ g h : H, inner ℂ e₂ ((g * h).1.1 e₂) =
      inner ℂ e₂ (g.1.1 e₂) * inner ℂ e₂ (h.1.1 e₂) := by
    intro g h
    change inner ℂ e₂ (g.1.1 (h.1.1 e₂)) = _
    conv_lhs => rw [(hdiag h).2]
    rw [map_smul, inner_smul_right, mul_comm]
  -- The ratio homomorphism.
  let ρ : H →* ℂˣ :=
    { toFun := fun g => Units.mk0 (inner ℂ e₁ (g.1.1 e₁) / inner ℂ e₂ (g.1.1 e₂))
        (div_ne_zero (hne1 g) (hne g))
      map_one' := by
        ext
        simp [inner_self_eq_norm_sq_to_K, he₁, he₂]
      map_mul' := fun g h => by
        ext
        simp only [Units.val_mk0, Units.val_mul, hmul1, hmul2]
        field_simp [hne g, hne h] }
  have hker : ρ.ker = Z.subgroupOf H := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Z]
    constructor
    · intro h1
      have : inner ℂ e₁ (g.1.1 e₁) = inner ℂ e₂ (g.1.1 e₂) := by
        have := congrArg Units.val h1
        simp only [Units.val_mk0, Units.val_one, ρ, MonoidHom.coe_mk, OneHom.coe_mk] at this
        exact (div_eq_one_iff_eq (hne g)).mp this
      obtain ⟨d1, d2⟩ := hdiag g
      set a := inner ℂ e₁ (g.1.1 e₁)
      rw [← this] at d2
      refine ⟨a, fun v => ?_⟩
      have hv := expand_pair hV he₁ he₂ h₁₂ v
      calc g.1.1 v = g.1.1 (inner ℂ e₁ v • e₁ + inner ℂ e₂ v • e₂) := by rw [← hv]
        _ = inner ℂ e₁ v • g.1.1 e₁ + inner ℂ e₂ v • g.1.1 e₂ := by
          rw [map_add, map_smul, map_smul]
        _ = a • (inner ℂ e₁ v • e₁ + inner ℂ e₂ v • e₂) := by
          rw [d1, d2, smul_add, smul_comm a, smul_comm a]
        _ = a • v := by rw [← hv]
    · rintro ⟨c, hc⟩
      have h1 : inner ℂ e₁ (g.1.1 e₁) = c := by
        rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁]; simp
      have h2 : inner ℂ e₂ (g.1.1 e₂) = c := by
        rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, he₂]; simp
      ext
      simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one]
      rw [h1, h2]
      exact div_self (h2 ▸ hne g)
  -- The image has order `t`.
  have hZH : Z ≤ H := scalars_le_stabilizer hV G ℓ
  have hcardZ' : Nat.card (Z.subgroupOf H) = Nat.card Z :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZH).toEquiv
  have hrange : Nat.card ρ.range = t := by
    have := Subgroup.card_ker_mul_card_range ρ
    rw [hker, hcardZ', hk, mul_comm t] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
  have hle : ρ.range ≤ rootsOfUnity t ℂ := by
    rintro x hx
    rw [mem_rootsOfUnity, ← hrange]
    have := pow_card_eq_one' (x := (⟨x, hx⟩ : ρ.range))
    exact congrArg Subtype.val this
  have heq : ρ.range = rootsOfUnity t ℂ :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hrange, Complex.card_rootsOfUnity])
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne t)] at hζ
    exact zero_ne_one hζ
  have hζmem : Units.mk0 ζ hζ0 ∈ ρ.range := by
    rw [heq, mem_rootsOfUnity]
    ext
    simp [hζ]
  obtain ⟨g, hg⟩ := hζmem
  have hgval : inner ℂ e₁ (g.1.1 e₁) / inner ℂ e₂ (g.1.1 e₂) = ζ := congrArg Units.val hg
  refine ⟨g.1.1, g.1.2, inner ℂ e₂ (g.1.1 e₂), (hnorm g).2, ?_, (hdiag g).2⟩
  rw [(hdiag g).1, ← hgval, div_mul_cancel₀ _ (hne g)]

end Orders

end UnitaryGroup
