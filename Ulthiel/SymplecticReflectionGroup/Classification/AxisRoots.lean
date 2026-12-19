/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisLines
public import Ulthiel.SymplecticReflectionGroup.Classification.AxisComponents
public import Ulthiel.SymplecticReflectionGroup.Classification.RootGroups
public import Ulthiel.SymplecticReflectionGroup.Classification.ComplexPrimitive

/-!
# The axes of the reflections of order two in quaternionic dimension two

Let `G` act primitively on `V` with `dim_ℂ V = 4`, commuting with the quaternionic structure `J`,
and fix a quaternionic frame `a, f`. The axes `axis (qcrd b) ∈ ℝ⁵` of the roots `b` of the
reflections of order `2` in `G` form a set `Y` that satisfies the standing hypotheses of
`AxisLines`: the values of `(y, y') = 2 |⟨b, b'⟩|² - 1` come from `qangle_mem_weak`, `Y` is closed
under `y' ↦ 2 (y, y') y - y'` because the axis of `r_b b'` is this vector (`axis_qrefl`), and `Y`
is finite because two roots of the same reflection have the same axis.

The group `G` acts on `ℝ⁵` through `ρ` and permutes `Y`. Since it acts irreducibly
(`IsQFrame.eq_bot_or_eq_top`), `Y` is empty or spans `ℝ⁵`, and `Y` is connected or consists of
pairwise orthogonal lines (`Components.connected_or_orthogonal`). In the connected case the lines
`ℂ y` form `A₅`, `D₅` or `B₅` (`axLines_classification`). This is `IsQFrame.axisSet_cases`.

It is a step in the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are our own.
-/

@[expose] public section

open Module Submodule ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

namespace OrderThree

open QuaternionicStructure
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem apply_of_isQRoot_neg_one {q : V → V} {b : V} (hq : IsQRoot J q b (-1)) (v : V) :
    q v = v - (2 : ℂ) • qproj J b v := by
  rw [hq.2.2 v, qproj_apply]
  simp only [_root_.map_neg, map_one]
  module

/-- Two roots of the same reflection of order two span the same quaternionic line. -/
theorem qangle_of_isQRoot_neg_one {q : V → V} {b b' : V} (hq : IsQRoot J q b (-1))
    (hq' : IsQRoot J q b' (-1)) : qangle J b b' = 1 := by
  have h2 := apply_of_isQRoot_neg_one hq b'
  rw [hq'.apply_root] at h2
  have e := congrArg (fun v => ⟪b', v⟫_ℂ) h2
  simp only [inner_smul_right, inner_sub_right, qproj_apply, inner_add_right,
    inner_self_of_norm hq'.1] at e
  rw [← inner_conj_symm b' b, ← inner_conj_symm b' (J b), Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at e
  have r := congrArg Complex.re e
  simp only [Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, Complex.neg_im,
    Complex.one_im, Complex.add_im] at r
  rw [qangle]
  linarith

/-- The admissible values of `2 x - 1` for the angles `x` of `qangle_mem_weak`. -/
theorem angleOk_of_qangle {x : ℝ}
    (hx : x = 0 ∨ x = 1 / 4 ∨ x = 1 / 2 ∨ x = 3 / 4 ∨ x = 1 ∨ 16 * x ^ 2 - 12 * x + 1 = 0 ∨
      16 * x ^ 2 - 20 * x + 5 = 0 ∨ 8 * x ^ 2 - 8 * x + 1 = 0) :
    AngleOk (2 * x - 1) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases hx with rfl | rfl | rfl | rfl | rfl | h | h | h
  · right; right; right; right; right; norm_num
  · right; left; norm_num
  · left; norm_num
  · right; left; norm_num
  · right; right; right; right; right; norm_num
  · -- `(4 t + 1)² = 5` with `t = 2 x - 1`
    have hs : (4 * (2 * x - 1) + 1 - √5) * (4 * (2 * x - 1) + 1 + √5) = 0 := by
      linear_combination 4 * h - h5
    rcases mul_eq_zero.mp hs with hs | hs
    · right; right; right; right; left
      have : 2 * x - 1 = (√5 - 1) / 4 := by linarith
      rw [this]; linear_combination h5 / 16
    · right; right; right; left
      have : 2 * x - 1 = (-√5 - 1) / 4 := by linarith
      rw [this]; linear_combination h5 / 16
  · have hs : (4 * (2 * x - 1) - 1 - √5) * (4 * (2 * x - 1) - 1 + √5) = 0 := by
      linear_combination 4 * h - h5
    rcases mul_eq_zero.mp hs with hs | hs
    · right; right; right; left
      have : 2 * x - 1 = (√5 + 1) / 4 := by linarith
      rw [this]; linear_combination h5 / 16
    · right; right; right; right; left
      have : 2 * x - 1 = (1 - √5) / 4 := by linarith
      rw [this]; linear_combination h5 / 16
  · right; right; left; linear_combination h / 2

section Frame

variable {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
include h hV

variable (J a f G) in
/-- The axes of the roots of the reflections of order two in `G`. -/
noncomputable def axisSet : Set (Fin 5 → ℝ) := (fun b => axis (qcrd J a f b)) '' roots J G (-1)

theorem IsQFrame.dot_axis_unit {b b' : V} (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) :
    dot (axis (qcrd J a f b)) (axis (qcrd J a f b')) = 2 * qangle J b b' - 1 := by
  rw [h.dot_axis hV, normSq_qinner, hb, hb']
  simp [qangle]

theorem IsQFrame.isAxisSystem [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) : IsAxisSystem (axisSet J a f G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- two roots of the same reflection have the same axis
    have hsub : axisSet J a f G ⊆ ⋃ q ∈ (G : Set (V ≃ₗᵢ[ℂ] V)),
        {y | ∃ b, IsQRoot J q b (-1) ∧ y = axis (qcrd J a f b)} := by
      rintro _ ⟨b, ⟨q, hq, hqb⟩, rfl⟩
      exact Set.mem_biUnion hq ⟨b, hqb, rfl⟩
    refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun q _ => ?_) hsub
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    have hd := h.dot_axis_unit hV hb.1 hb'.1
    rw [qangle_of_isQRoot_neg_one hb hb'] at hd
    have hu := h.dot_axis_unit hV hb.1 hb.1
    have hu' := h.dot_axis_unit hV hb'.1 hb'.1
    rw [qangle_of_isQRoot_neg_one hb hb] at hu
    rw [qangle_of_isQRoot_neg_one hb' hb'] at hu'
    have := IsAxisSystem.eq_or_eq_neg (by rw [hu]; norm_num) (by rw [hu']; norm_num)
      (by rw [hd]; norm_num)
    rw [this, hd]; norm_num
  · rintro _ ⟨b, ⟨q, -, hq⟩, rfl⟩
    rw [h.dot_axis_unit hV hq.1 hq.1, qangle_of_isQRoot_neg_one hq hq]; norm_num
  · rintro _ ⟨b, ⟨q, hqG, hq⟩, rfl⟩ _ ⟨b', hb', rfl⟩
    refine ⟨q b', map_mem_roots hGJ hqG hb', ?_⟩
    have e : (q : V → V) b' = qrefl J b b' := by
      rw [apply_of_isQRoot_neg_one hq, qrefl_eq_sub_qproj]
    dsimp only
    rw [e, h.axis_qrefl hV hq.1]
  · rintro _ ⟨b, ⟨p, hpG, hp⟩, rfl⟩ _ ⟨b', ⟨q, hqG, hq⟩, rfl⟩
    have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
    rw [h.dot_axis_unit hV hp.1 hq.1]
    exact angleOk_of_qangle (qangle_mem_weak hprim hpG hqG (hGJ p hpG) (hGJ q hqG) hp.1 hq.1
      (apply_of_isQRoot_neg_one hp) (apply_of_isQRoot_neg_one hq))

theorem IsQFrame.rho_mem_axisSet {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {y : Fin 5 → ℝ} (hy : y ∈ axisSet J a f G) :
    rho (qmat J a f g) y ∈ axisSet J a f G := by
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨g b, map_mem_roots hGJ hg hb, h.axis_map hV (hGJ g hg) b⟩

/-- A nonempty `axisSet` spans `ℝ⁵`. -/
theorem IsQFrame.span_axisSet [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) (hne : axisSet J a f G ≠ ∅) :
    span ℝ (axisSet J a f G) = ⊤ := by
  set Y := axisSet J a f G
  have hY := h.isAxisSystem hV hprim hGJ
  rcases h.eq_bot_or_eq_top hV hprim hGJ (span ℝ Y) (fun g hg u hu => by
    refine span_induction (p := fun u _ => rho (qmat J a f g) u ∈ span ℝ Y) ?_ ?_ ?_ ?_ hu
    · intro y hy; exact subset_span (h.rho_mem_axisSet hV hg hGJ hy)
    · simp
    · intro x y _ _ hx hy; rw [_root_.map_add]; exact add_mem hx hy
    · intro c x _ hx; rw [_root_.map_smul]; exact smul_mem _ _ hx) with h0 | h0
  · exfalso
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have : y ∈ span ℝ Y := subset_span hy
    rw [h0, mem_bot] at this
    have := hY.unit y hy; rw [‹y = 0›] at this; simp [dot] at this
  · exact h0

/-- **The axes of the reflections of order two.** Let `G` be finite and primitive on `V`,
`dim_ℂ V = 4`, commuting with `J`. Then the set `Y` of axes of the roots of reflections of order
two in `G` is empty, or consists of pairwise orthogonal or equal lines, or the lines `ℂ y`,
`y ∈ Y`, form `A₅`, `D₅` or `B₅`. -/
theorem IsQFrame.axisSet_cases [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) :
    axisSet J a f G = ∅ ∨
      (∀ y ∈ axisSet J a f G, ∀ y' ∈ axisSet J a f G, dot y y' = 0 ∨ dot y y' ^ 2 = 1) ∨
      (∃ b : Fin 6 → C5, IsSimplex b ∧ axLines (axisSet J a f G) = dLines b 1) ∨
      ∃ g : Fin 5 → C5, Orthonormal ℂ g ∧
        (axLines (axisSet J a f G) = dLines g 2 ∨ axLines (axisSet J a f G) = bLines g 2) := by
  set Y := axisSet J a f G with hYdef
  have hY := h.isAxisSystem hV hprim hGJ
  by_cases hne : Y = ∅
  · exact Or.inl hne
  right
  have hY0 : ∀ y ∈ Y, y ≠ 0 := fun y hy h0 => by
    have := hY.unit y hy; rw [h0] at this; simp [dot] at this
  have hspan : span ℝ Y = ⊤ := h.span_axisSet hV hprim hGJ hne
  -- the transport to `E5`
  set Y5 : Set E5 := toR5.symm '' Y
  set T : Set (E5 →ₗᵢ[ℝ] E5) :=
    {t | ∃ g ∈ G, ∀ x, toR5 (t x) = rho (qmat J a f g) (toR5 x)}
  have hdotE : ∀ y y' : Fin 5 → ℝ, ⟪toR5.symm y, toR5.symm y'⟫_ℝ = dot y y' := fun y y' => by
    rw [inner_eq_dot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hT : ∀ t ∈ T, ∀ w ∈ Y5, t w ∈ Y5 := by
    rintro t ⟨g, hg, ht⟩ _ ⟨y, hy, rfl⟩
    refine ⟨rho (qmat J a f g) y, h.rho_mem_axisSet hV hg hGJ hy, ?_⟩
    apply toR5.injective
    rw [ht, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hirr : ∀ U : Submodule ℝ E5, (∀ t ∈ T, ∀ u ∈ U, t u ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    -- every `g ∈ G` gives an element of `T`
    have hTg : ∀ g ∈ G, ∃ t ∈ T, ∀ x, toR5 (t x) = rho (qmat J a f g) (toR5 x) := by
      intro g hg
      set R : E5 →ₗ[ℝ] E5 := toR5.symm.toLinearMap ∘ₗ rho (qmat J a f g) ∘ₗ toR5.toLinearMap
      have hR : ∀ x, toR5 (R x) = rho (qmat J a f g) (toR5 x) := fun x => by simp [R]
      have hRi : ∀ x y, ⟪R x, R y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
        rw [inner_eq_dot, inner_eq_dot, hR, hR, h.dot_rho hV (hGJ g hg)]
      exact ⟨R.isometryOfInner hRi, ⟨g, hg, hR⟩, hR⟩
    rcases h.eq_bot_or_eq_top hV hprim hGJ (U.map toR5.toLinearMap) (fun g hg y hy => by
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨t, ht, htg⟩ := hTg g hg
      exact ⟨t u, hU t ht u hu, htg u⟩) with h0 | h0
    · left
      rw [eq_bot_iff]
      intro x hx
      have : toR5 x ∈ U.map toR5.toLinearMap := ⟨x, hx, rfl⟩
      rw [h0, mem_bot] at this
      rw [mem_bot]
      exact toR5.injective (by rw [this, _root_.map_zero])
    · right
      rw [eq_top_iff]
      intro x _
      have : toR5 x ∈ U.map toR5.toLinearMap := h0 ▸ mem_top
      obtain ⟨u, hu, hux⟩ := this
      rwa [← toR5.injective hux]
  have hunit : ∀ w ∈ Y5, ‖w‖ = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖toR5.symm y‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hdotE, hY.unit y hy]
    nlinarith [norm_nonneg (toR5.symm y)]
  rcases Components.connected_or_orthogonal finrank_euclideanSpace_fin hT hirr hunit with
    horth | ⟨z, hz, hcomp⟩
  · left
    intro y hy y' hy'
    have := horth _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rwa [hdotE] at this
  right
  refine axLines_classification hY hspan ?_
  -- `Y` is connected, so the lines are indecomposable
  rintro ⟨A, B, hAB, hdis, ⟨ℓA, hℓA⟩, ⟨ℓB, hℓB⟩, horth⟩
  have hline : ∀ w ∈ Y5, ℂ ∙ cplx (toR5 w) ∈ A ∪ B := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hAB, LinearEquiv.apply_symm_apply]; exact ⟨y, hy, rfl⟩
  have hinner : ∀ w ∈ Y5, ∀ w' ∈ Y5, ℂ ∙ cplx (toR5 w) ∈ A → ℂ ∙ cplx (toR5 w') ∈ B →
      ⟪w, w'⟫_ℝ = 0 := by
    intro w _ w' _ hA hB
    have := isOrtho_span.mp (horth _ hA _ hB) (Set.mem_singleton _) (Set.mem_singleton _)
    rw [inner_cplx, Complex.ofReal_eq_zero, ← inner_eq_dot] at this
    exact this
  have hconst : ∀ w ∈ Components.comp Y5 z, (ℂ ∙ cplx (toR5 w) ∈ A ↔ ℂ ∙ cplx (toR5 z) ∈ A) := by
    rintro w ⟨hw, hzw⟩
    induction hzw with
    | refl => exact Iff.rfl
    | @tail u v _ hs ih =>
      rw [← ih hs.1]
      constructor
      · intro hv
        by_contra hu
        have hu' : ℂ ∙ cplx (toR5 u) ∈ B := (hline u hs.1).resolve_left hu
        exact hs.2.2 (by rw [real_inner_comm]; exact hinner v hs.2.1 u hs.1 hv hu')
      · intro hu
        by_contra hv
        have hv' : ℂ ∙ cplx (toR5 v) ∈ B := (hline v hs.2.1).resolve_left hv
        exact hs.2.2 (hinner u hs.1 v hs.2.1 hu hv')
  have hP : ∀ ℓ ∈ A ∪ B, ℓ ∈ A ↔ ℂ ∙ cplx (toR5 z) ∈ A := by
    intro ℓ hℓ
    rw [hAB] at hℓ
    obtain ⟨y, hy, rfl⟩ := hℓ
    have hw : toR5.symm y ∈ Components.comp Y5 z := by rw [hcomp]; exact ⟨y, hy, rfl⟩
    have := hconst _ hw
    rwa [LinearEquiv.apply_symm_apply] at this
  have hzA := (hP ℓA (Or.inl hℓA)).mp hℓA
  exact Set.disjoint_left.mp hdis ((hP ℓB (Or.inr hℓB)).mpr hzA) hℓB

end Frame

end OrderThree

end SymplecticReflectionGroup
