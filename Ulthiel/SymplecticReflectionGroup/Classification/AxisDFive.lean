/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisKernel

/-!
# The axes of the reflections of order two do not form `D₅`

Suppose that the lines of the axes of the reflections of order two in `G` form `D₅`, given by an
orthonormal basis `g₀, …, g₄` of `ℂ⁵`. Take axes `y₁, y₂, y₃, y₄` on the lines of `g₁ ∓ g₂` and
`g₃ ∓ g₄`, and a unit vector `z` orthogonal to them. The product `h` of the four reflections acts
on `ℝ⁵` as `-1` on the `yᵢ` and as `1` on `z`, that is, as `ρ` of the reflection `s_c` with axis
`z`. Since the kernel of `ρ` is `±1`, `h = ±s_c`. Now `-s_c` is the reflection in the quaternionic
line orthogonal to `c`, whose axis is `-z`, so `z` or `-z` is an axis of a reflection of `G`. But
the line `ℂ z` is orthogonal to `g₁, …, g₄`, so it is the line of `g₀`, which is not a line of
`D₅` (`IsQFrame.not_dFive`).

This is a step in the description of the axes (`IsQFrame.axisSet_cases'`) in the classification
of the primitive groups of rank two (`SymplecticReflectionGroup.OrderThree.classification_four`).
The argument is our own.
-/

@[expose] public section

open Module Submodule ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

/-- Five orthonormal vectors of `ℝ⁵` span it. -/
theorem span_eq_top_of_dot {v : Fin 5 → Fin 5 → ℝ}
    (hv : ∀ i j, dot (v i) (v j) = if i = j then 1 else 0) : span ℝ (Set.range v) = ⊤ := by
  have ho : Orthonormal ℝ (fun i => toR5.symm (v i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_eq_dot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hv]
  have hli : LinearIndependent ℝ v := by
    have := ho.linearIndependent.map' toR5.toLinearMap (LinearEquiv.ker _)
    convert this using 1
    funext i; simp
  exact hli.span_eq_top_of_card_eq_finrank (by simp)

/-- Four vectors of `ℝ⁵` have a common orthogonal unit vector. -/
theorem exists_unit_orth (y : Fin 4 → Fin 5 → ℝ) :
    ∃ z : Fin 5 → ℝ, dot z z = 1 ∧ ∀ i, dot (y i) z = 0 := by
  set W : Submodule ℝ E5 := span ℝ (Set.range fun i => toR5.symm (y i))
  have hW : finrank ℝ W ≤ 4 := by
    have := finrank_range_le_card (R := ℝ) fun i => toR5.symm (y i)
    rw [Fintype.card_fin] at this; exact this
  have hne : Wᗮ ≠ ⊥ := by
    intro h0
    have := W.finrank_add_finrank_orthogonal
    rw [h0, finrank_bot, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨toR5 (‖x‖⁻¹ • x), ?_, fun i => ?_⟩
  · rw [← inner_eq_dot, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    norm_num
  · have := Submodule.inner_right_of_mem_orthogonal
      (subset_span (Set.mem_range_self i) : toR5.symm (y i) ∈ W) hx
    rw [← LinearEquiv.apply_symm_apply toR5 (y i), ← inner_eq_dot, inner_smul_right, this,
      mul_zero]

/-- A vector spanning the same complex line as `cplx y` is a multiple of it. -/
theorem eq_smul_of_span_eq {v : C5} {y : Fin 5 → ℝ} (h : ℂ ∙ cplx y = ℂ ∙ v) :
    ∃ μ : ℂ, v = μ • cplx y := by
  obtain ⟨μ, hμ⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self v : v ∈ ℂ ∙ cplx y)
  exact ⟨μ, hμ.symm⟩

theorem negRefl_self {z : Fin 5 → ℝ} (h : dot z z = 1) : negRefl z z = z := by
  rw [negRefl_apply, h]; funext k; simp; ring

theorem negRefl_orth {z x : Fin 5 → ℝ} (h : dot z x = 0) : negRefl z x = -x := by
  rw [negRefl_apply, h]; simp

theorem dot_comm (y y' : Fin 5 → ℝ) : dot y y' = dot y' y := by
  simp only [dot, mul_comm]

theorem dot_neg_right (y y' : Fin 5 → ℝ) : dot y (-y') = -dot y y' := by
  simp [dot]

namespace OrderThree

open QuaternionicStructure
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

omit [FiniteDimensional ℂ V] in
theorem isQRoot_of_eq_qrefl {g : V → V} {c : V} (hc : ‖c‖ = 1) (h : ∀ v, g v = qrefl J c v) :
    IsQRoot J g c (-1) := by
  refine ⟨hc, by simp, fun v => ?_⟩
  rw [h, qrefl_eq_sub_qproj, qproj_apply]
  simp only [_root_.map_neg, map_one]
  module

variable {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

/-- The reflection in the quaternionic line orthogonal to `c` is `-s_c`; its axis is `-axis c`. -/
theorem IsQFrame.exists_compl {c : V} (hc : ‖c‖ = 1) :
    ∃ c' : V, ‖c'‖ = 1 ∧ (∀ v, qrefl J c' v = -qrefl J c v) ∧
      axis (qcrd J a f c') = -axis (qcrd J a f c) := by
  set S : Submodule ℂ V := span ℂ (Set.range ![c, J c])
  have hS : finrank ℂ S ≤ 2 := by
    have := finrank_range_le_card (R := ℂ) ![c, J c]
    rw [Fintype.card_fin] at this; exact this
  have hne : Sᗮ ≠ ⊥ := by
    intro h0
    have := S.finrank_add_finrank_orthogonal
    rw [h0, finrank_bot, hV] at this
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set c' : V := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hc' : ‖c'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have o1 : ⟪c, c'⟫_ℂ = 0 := by
    rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal
      (subset_span (Set.mem_range_self 0) : c ∈ S) hx,
      mul_zero]
  have o2 : ⟪J c, c'⟫_ℂ = 0 := by
    rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal
      (subset_span (Set.mem_range_self 1) : J c ∈ S) hx,
      mul_zero]
  have hfr : IsQFrame J c c' := ⟨hc, hc', o1, o2⟩
  refine ⟨c', hc', fun v => ?_, ?_⟩
  · have e := hfr.fcomb_qcrd hV v
    simp only [fcomb, Fin.sum_univ_two, qcrd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at e
    rw [← qproj_eq_qsmul, ← qproj_eq_qsmul] at e
    rw [qrefl_eq_sub_qproj, qrefl_eq_sub_qproj]
    have : qproj J c' v = v - qproj J c v := by rw [eq_sub_iff_add_eq, add_comm]; exact e
    rw [this]; module
  · have hd := h.dot_axis_unit hV hc' hc
    have hq : qangle J c' c = 0 := by
      rw [qangle_comm, qangle, o1]
      rw [show ⟪J c, c'⟫_ℂ = 0 from o2]; simp
    rw [hq] at hd
    have hu := h.dot_axis_unit hV hc hc
    have hu' := h.dot_axis_unit hV hc' hc'
    have h1 : qangle J c c = 1 := by
      rw [qangle, inner_self_of_norm hc, inner_map_self]; simp
    have h1' : qangle J c' c' = 1 := by
      rw [qangle, inner_self_of_norm hc', inner_map_self]; simp
    rw [h1] at hu; rw [h1'] at hu'
    have := IsAxisSystem.eq_or_eq_neg (by rw [hu']; norm_num) (by rw [hu]; norm_num)
      (by rw [hd]; norm_num)
    rw [this, hd]; funext k; simp

/-- **`D₅` does not occur.** -/
theorem IsQFrame.not_dFive {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {g : Fin 5 → C5} (hg : Orthonormal ℂ g)
    (hL : axLines (axisSet J a f G) = dLines g 2) : False := by
  set Y := axisSet J a f G
  have hY := h.isAxisSystem hV hprim hGJ
  have hgi : ∀ k i : Fin 5, ⟪g k, g i⟫_ℂ = if k = i then 1 else 0 := orthonormal_iff_ite.mp hg
  -- axes on the lines `g₁ ∓ g₂`, `g₃ ∓ g₄`
  have get : ∀ i j : Fin 5, i ≠ j → ∀ ζ : ℂ, ζ ^ 2 = 1 →
      ∃ y ∈ Y, ℂ ∙ cplx y = ℂ ∙ (g i - ζ • g j) := by
    intro i j hij ζ hζ
    have : ℂ ∙ (g i - ζ • g j) ∈ axLines Y := hL ▸ ⟨i, j, hij, ζ, hζ, rfl⟩
    obtain ⟨y, hy, e⟩ := this
    exact ⟨y, hy, e⟩
  obtain ⟨y1, hy1, l1⟩ := get 1 2 (by decide) 1 (by norm_num)
  obtain ⟨y2, hy2, l2⟩ := get 1 2 (by decide) (-1) (by norm_num)
  obtain ⟨y3, hy3, l3⟩ := get 3 4 (by decide) 1 (by norm_num)
  obtain ⟨y4, hy4, l4⟩ := get 3 4 (by decide) (-1) (by norm_num)
  have rev : ∀ {y : Fin 5 → ℝ} {v : C5}, ℂ ∙ cplx y = ℂ ∙ v → ∃ μ : ℂ, cplx y = μ • v :=
    fun e => by
      obtain ⟨μ, hμ⟩ := mem_span_singleton.mp (e ▸ mem_span_singleton_self _ : cplx _ ∈ ℂ ∙ _)
      exact ⟨μ, hμ.symm⟩
  obtain ⟨μ1, e1⟩ := rev l1
  obtain ⟨μ2, e2⟩ := rev l2
  obtain ⟨μ3, e3⟩ := rev l3
  obtain ⟨μ4, e4⟩ := rev l4
  have dz : ∀ {y y' : Fin 5 → ℝ} {μ μ' : ℂ} {v v' : C5}, cplx y = μ • v → cplx y' = μ' • v' →
      ⟪v, v'⟫_ℂ = 0 → dot y y' = 0 := by
    intro y y' μ μ' v v' e e' h0
    have := inner_cplx y y'
    rw [e, e', inner_smul_left, inner_smul_right, h0, mul_zero, mul_zero] at this
    exact_mod_cast this.symm
  have iv : ∀ (i j k l : Fin 5) (ζ ζ' : ℂ), ⟪g i - ζ • g j, g k - ζ' • g l⟫_ℂ =
      (if i = k then 1 else 0) - ζ' * (if i = l then 1 else 0) -
        starRingEnd ℂ ζ * (if j = k then 1 else 0) +
        starRingEnd ℂ ζ * ζ' * (if j = l then 1 else 0) := fun i j k l ζ ζ' => by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hgi]; ring
  have d12 : dot y1 y2 = 0 := dz e1 e2 (by rw [iv]; norm_num)
  have d13 : dot y1 y3 = 0 := dz e1 e3 (by rw [iv]; norm_num)
  have d14 : dot y1 y4 = 0 := dz e1 e4 (by rw [iv]; norm_num)
  have d23 : dot y2 y3 = 0 := dz e2 e3 (by rw [iv]; norm_num)
  have d24 : dot y2 y4 = 0 := dz e2 e4 (by rw [iv]; norm_num)
  have d34 : dot y3 y4 = 0 := dz e3 e4 (by rw [iv]; norm_num)
  have u1 := hY.unit y1 hy1
  have u2 := hY.unit y2 hy2
  have u3 := hY.unit y3 hy3
  have u4 := hY.unit y4 hy4
  -- a unit vector `z` orthogonal to them, and the basis `z, y₁, …, y₄`
  obtain ⟨z, hz, hzy⟩ := exists_unit_orth ![y1, y2, y3, y4]
  have z1 : dot y1 z = 0 := hzy 0
  have z2 : dot y2 z = 0 := hzy 1
  have z3 : dot y3 z = 0 := hzy 2
  have z4 : dot y4 z = 0 := hzy 3
  set B : Fin 5 → Fin 5 → ℝ := ![z, y1, y2, y3, y4]
  have hB : ∀ i j, dot (B i) (B j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B, hz, u1, u2, u3, u4, d12, d13, d14, d23, d24, d34, z1, z2, z3, z4,
        dot_comm z, dot_comm y2 y1, dot_comm y3 y1, dot_comm y4 y1, dot_comm y3 y2,
        dot_comm y4 y2, dot_comm y4 y3]
  have hspan := span_eq_top_of_dot hB
  -- the reflections
  have root : ∀ y ∈ Y, ∃ q ∈ G, ∃ b : V, ∃ hb : ‖b‖ = 1,
      axis (qcrd J a f b) = y ∧ ⇑q = ⇑(qreflIso J hb) := by
    rintro _ ⟨b, ⟨q, hq, hqb⟩, rfl⟩
    refine ⟨q, hq, b, hqb.1, rfl, funext fun v => ?_⟩
    rw [apply_of_isQRoot_neg_one hqb, qreflIso_apply, qrefl_eq_sub_qproj]
  have hrho : ∀ {q : V ≃ₗᵢ[ℂ] V} {b : V} (hb : ‖b‖ = 1), ⇑q = ⇑(qreflIso J hb) →
      rho (qmat J a f q) = negRefl (axis (qcrd J a f b)) := fun hb e => by
    rw [e, h.rho_qreflIso hV hb]
  obtain ⟨q1, hq1, b1, hb1, ax1, eq1⟩ := root y1 hy1
  obtain ⟨q2, hq2, b2, hb2, ax2, eq2⟩ := root y2 hy2
  obtain ⟨q3, hq3, b3, hb3, ax3, eq3⟩ := root y3 hy3
  obtain ⟨q4, hq4, b4, hb4, ax4, eq4⟩ := root y4 hy4
  obtain ⟨c, hc, hcz⟩ := h.exists_unit_axis hV hz
  set s := qreflIso J hc
  have hs := hrho hc rfl
  rw [hcz] at hs
  have r1 := hrho hb1 eq1; rw [ax1] at r1
  have r2 := hrho hb2 eq2; rw [ax2] at r2
  have r3 := hrho hb3 eq3; rw [ax3] at r3
  have r4 := hrho hb4 eq4; rw [ax4] at r4
  set hh := q1 * (q2 * (q3 * q4))
  have hhG : hh ∈ G := G.mul_mem hq1 (G.mul_mem hq2 (G.mul_mem hq3 hq4))
  have J34 := hGJ _ (G.mul_mem hq3 hq4)
  have J234 := hGJ _ (G.mul_mem hq2 (G.mul_mem hq3 hq4))
  have hsJ : ∀ x, J (s x) = s (J x) := qreflIso_comm hc
  have hkJ : ∀ x, J ((hh * s) x) = (hh * s) (J x) := fun x => by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, Function.comp_apply, hGJ hh hhG, hsJ]
  -- `ρ(h s) = 1`
  have hk : ∀ y, rho (qmat J a f (hh * s)) y = y := by
    have e : rho (qmat J a f (hh * s)) = LinearMap.id := by
      refine LinearMap.ext_on_range hspan fun i => ?_
      have c1 : ⇑(hh * s) = ⇑hh ∘ ⇑s := rfl
      have c2 : ⇑hh = ⇑q1 ∘ ⇑(q2 * (q3 * q4)) := rfl
      have c3 : ⇑(q2 * (q3 * q4)) = ⇑q2 ∘ ⇑(q3 * q4) := rfl
      have c4 : ⇑(q3 * q4) = ⇑q3 ∘ ⇑q4 := rfl
      rw [c1, h.rho_comp hV (hGJ hh hhG) hsJ, c2, h.rho_comp hV (hGJ q1 hq1) J234, c3,
        h.rho_comp hV (hGJ q2 hq2) J34, c4, h.rho_comp hV (hGJ q3 hq3) (hGJ q4 hq4), hs, r1, r2,
        r3, r4]
      fin_cases i <;>
        simp [B, negRefl_self, negRefl_orth, hz, u1, u2, u3, u4, d12, d13, d14, d23, d24, d34,
          z1, z2, z3, z4, dot_comm z, dot_comm y2 y1, dot_comm y3 y1, dot_comm y4 y1,
          dot_comm y3 y2, dot_comm y4 y2, dot_comm y4 y3, dot_neg_right]
    intro y; rw [e]; rfl
  -- hence `h = ±s`, and `z` or `-z` is an axis
  have hss : ∀ v, s (s v) = v := fun v => by
    simp only [s, qreflIso_apply]; exact qrefl_qrefl hc v
  obtain ⟨z', hz'Y, hz'⟩ : ∃ z' ∈ Y, z' = z ∨ z' = -z := by
    rcases h.eq_or_eq_neg_of_rho hV hkJ hk with e | e
    · refine ⟨z, ⟨c, ⟨hh, hhG, isQRoot_of_eq_qrefl hc fun v => ?_⟩, hcz⟩, Or.inl rfl⟩
      have := e (s v)
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hss] at this
      rw [this, qreflIso_apply]
    · obtain ⟨c', hc', hneg, hax⟩ := h.exists_compl hV hc
      refine ⟨-z, ⟨c', ⟨hh, hhG, isQRoot_of_eq_qrefl hc' fun v => ?_⟩, by show axis _ = _; rw [hax, hcz]⟩,
        Or.inr rfl⟩
      have := e (s v)
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hss] at this
      rw [this, hneg, qreflIso_apply]
  have zy : ∀ y, dot y z = 0 → dot y z' = 0 := fun y hy => by
    rcases hz' with rfl | rfl
    · exact hy
    · rw [dot_neg_right, hy, neg_zero]
  -- the line of `z'` is orthogonal to `g₁, …, g₄`
  have ort : ∀ {y : Fin 5 → ℝ} {v : C5}, ℂ ∙ cplx y = ℂ ∙ v → dot y z' = 0 →
      ⟪v, cplx z'⟫_ℂ = 0 := fun l hd => by
    obtain ⟨μ, hμ⟩ := eq_smul_of_span_eq l
    rw [hμ, inner_smul_left, inner_cplx, hd]; simp
  have o1 := ort l1 (zy y1 z1)
  have o2 := ort l2 (zy y2 z2)
  have o3 := ort l3 (zy y3 z3)
  have o4 := ort l4 (zy y4 z4)
  simp only [inner_sub_left, one_smul, neg_one_smul, sub_neg_eq_add, inner_add_left]
    at o1 o2 o3 o4
  have g1 : ⟪g 1, cplx z'⟫_ℂ = 0 := by linear_combination (o1 + o2) / 2
  have g2 : ⟪g 2, cplx z'⟫_ℂ = 0 := by linear_combination (o2 - o1) / 2
  have g3 : ⟪g 3, cplx z'⟫_ℂ = 0 := by linear_combination (o3 + o4) / 2
  have g4 : ⟪g 4, cplx z'⟫_ℂ = 0 := by linear_combination (o4 - o3) / 2
  have hk0 : ∀ k : Fin 5, k ≠ 0 → ⟪g k, cplx z'⟫_ℂ = 0 := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · exact g1
    · exact g2
    · exact g3
    · exact g4
  obtain ⟨i, j, hij, ζ, hζ, hl⟩ : ℂ ∙ cplx z' ∈ dLines g 2 := hL ▸ ⟨z', hz'Y, rfl⟩
  obtain ⟨lam, hlam⟩ := eq_smul_of_span_eq hl
  have key : ∀ k : Fin 5, k ≠ 0 →
      (if k = i then (1 : ℂ) else 0) - ζ * (if k = j then 1 else 0) = 0 := by
    intro k hk
    have := congrArg (fun v => ⟪g k, v⟫_ℂ) hlam
    simp only [inner_sub_right, inner_smul_right, hgi, hk0 k hk, mul_zero] at this
    exact this
  by_cases hi : i = 0
  · subst hi
    have := key j (Ne.symm hij)
    simp only [Ne.symm hij, ↓reduceIte, zero_sub, mul_one, neg_eq_zero] at this
    have hζ0 : ζ = 0 := this
    rw [hζ0] at hζ; norm_num at hζ
  · have := key i hi
    simp [hij] at this

/-- **The axes of the reflections of order two.** For a finite primitive group `G` in dimension
four commuting with `J`, the axes of its reflections of order two are empty, pairwise orthogonal
or parallel, or their lines form `A₅` or `B₅`. -/
theorem IsQFrame.axisSet_cases' {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) :
    axisSet J a f G = ∅ ∨
      (∀ y ∈ axisSet J a f G, ∀ y' ∈ axisSet J a f G, dot y y' = 0 ∨ dot y y' ^ 2 = 1) ∨
      (∃ b : Fin 6 → C5, IsSimplex b ∧ axLines (axisSet J a f G) = dLines b 1) ∨
      ∃ g : Fin 5 → C5, Orthonormal ℂ g ∧ axLines (axisSet J a f G) = bLines g 2 := by
  rcases h.axisSet_cases hV hprim hGJ with e | e | e | ⟨g, hg, e | e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact (h.not_dFive hV hprim hGJ hg e).elim
  · exact Or.inr (Or.inr (Or.inr ⟨g, hg, e⟩))

end OrderThree

end SymplecticReflectionGroup
