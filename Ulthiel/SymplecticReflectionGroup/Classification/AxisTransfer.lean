/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisNormal

/-!
# Moving the axes into a standard position

Every orthogonal map `T` of `ℝ⁵` is, up to sign, of the form `ρ(g)` for a unitary map `g` of `V`
commuting with `J` (`IsQFrame.exists_rho_eq`): by the Cartan–Dieudonné theorem `T` is a product
of reflections, and minus the reflection in a unit vector `z` is `ρ` of the reflection of order
two whose axis is `z`. Replacing the frame `(a, f)` by `(g⁻¹ a, g⁻¹ f)` replaces the axes by their
images under `ρ(g)`. Hence the axes can be moved into any position related to the normal forms of
`IsQFrame.axisSet_normal` by an orthogonal map (`IsQFrame.exists_frame_axisSet`).

This is a step in the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are our own.
-/

@[expose] public section

open Module Submodule ComplexReflectionGroup UnitaryGroup QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

section Gram

/-- `dot` as a bilinear map. -/
noncomputable def dotB : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dot dot_add_left (fun c y z => dot_smul_left c y z)
    (fun z y y' => dot_add_right y y' z) (fun c z y => dot_smul_right c y z)

theorem dotB_apply (y z : Fin 5 → ℝ) : dotB y z = dot y z := rfl

/-- Two linearly independent families with the same Gram matrix are related by an isometry. -/
theorem exists_isometry_of_gram {x x' : Fin 5 → Fin 5 → ℝ} (hx : LinearIndependent ℝ x)
    (hg : ∀ k l, dot (x' k) (x' l) = dot (x k) (x l)) :
    ∃ T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ), (∀ y y', dot (T y) (T y') = dot y y') ∧
      ∀ k, T (x k) = x' k := by
  let B := basisOfLinearIndependentOfCardEqFinrank hx (by simp)
  have hB : ∀ k, B k = x k := fun k => by simp [B]
  have hT : ∀ k, B.constr ℝ x' (x k) = x' k := fun k => by
    rw [← hB, B.constr_basis]
  refine ⟨B.constr ℝ x', fun y y' => ?_, hT⟩
  have e : dotB.compl₁₂ (B.constr ℝ x') (B.constr ℝ x') = dotB :=
    LinearMap.ext_basis B B fun i j => by
      simp only [LinearMap.compl₁₂_apply, hB, hT, dotB_apply, hg]
  exact congrArg (fun F : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) →ₗ[ℝ] ℝ => F y y') e

theorem linearIndependent_of_orthonormal {x : Fin 5 → Fin 5 → ℝ}
    (hx : ∀ k l, dot (x k) (x l) = if k = l then 1 else 0) : LinearIndependent ℝ x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have := congrArg (dot (x l)) hc
  simp only [dot_sum_right, hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at this
  simpa [dot] using this

theorem linearIndependent_of_gramA {v : Fin 5 → Fin 5 → ℝ}
    (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have e : ∀ l, c l / 2 + (∑ k, c k) / 2 = 0 := fun l => by
    have := congrArg (dot (v l)) hc
    rw [dot_sum_right] at this
    simp only [hv, mul_ite, mul_one] at this
    have hs : ∑ k, (if l = k then c k else c k * (1 / 2)) =
        c l / 2 + (∑ k, c k) / 2 := by
      rw [Finset.sum_div]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      rw [ite_eq_left rfl]
      rw [Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      ring_nf
    rw [hs] at this
    simpa [dot] using this
  have hall : ∀ l, c l = c 0 := fun l => by linarith [e l, e 0]
  have hs : ∑ k, c k = 5 * c 0 := by simp [hall]
  intro l
  have := e 0
  rw [hs] at this
  rw [hall l]; linarith

end Gram

section Models

variable (T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))

theorem image_a1Set (x : Fin 5 → Fin 5 → ℝ) : T '' a1Set x = a1Set (fun k => T (x k)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, s, hs, rfl⟩, rfl⟩; exact ⟨k, s, hs, by rw [_root_.map_smul]⟩
  · rintro ⟨k, s, hs, rfl⟩; exact ⟨_, ⟨k, s, hs, rfl⟩, by rw [_root_.map_smul]⟩

theorem image_b5Set (x : Fin 5 → Fin 5 → ℝ) : T '' b5Set x = b5Set (fun k => T (x k)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, s, hs, rfl⟩ | ⟨i, j, hij, s, t, hs, ht, rfl⟩, rfl⟩
    · exact Or.inl ⟨k, s, hs, by rw [_root_.map_smul]⟩
    · exact Or.inr ⟨i, j, hij, s, t, hs, ht, by rw [_root_.map_add, _root_.map_smul, _root_.map_smul]⟩
  · rintro (⟨k, s, hs, rfl⟩ | ⟨i, j, hij, s, t, hs, ht, rfl⟩)
    · exact ⟨_, Or.inl ⟨k, s, hs, rfl⟩, by rw [_root_.map_smul]⟩
    · exact ⟨_, Or.inr ⟨i, j, hij, s, t, hs, ht, rfl⟩, by rw [_root_.map_add, _root_.map_smul, _root_.map_smul]⟩

theorem image_a5Set (v : Fin 5 → Fin 5 → ℝ) : T '' a5Set v = a5Set (fun k => T (v k)) := by
  have hc : ∀ i, T ((Fin.cons 0 v : Fin 6 → Fin 5 → ℝ) i) =
      (Fin.cons 0 (fun k => T (v k)) : Fin 6 → Fin 5 → ℝ) i := fun i => by
    cases i using Fin.cases with
    | zero => simp
    | succ k => simp
  ext y
  constructor
  · rintro ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩; exact ⟨i, j, hij, by rw [_root_.map_sub, hc, hc]⟩
  · rintro ⟨i, j, hij, rfl⟩; exact ⟨_, ⟨i, j, hij, rfl⟩, by rw [_root_.map_sub, hc, hc]⟩

theorem neg_mem_a1Set {x : Fin 5 → Fin 5 → ℝ} {y : Fin 5 → ℝ} (hy : y ∈ a1Set x) :
    -y ∈ a1Set x := by
  obtain ⟨k, s, hs, rfl⟩ := hy
  exact ⟨k, -s, by rw [neg_sq, hs], by rw [neg_smul]⟩

theorem neg_mem_b5Set {x : Fin 5 → Fin 5 → ℝ} {y : Fin 5 → ℝ} (hy : y ∈ b5Set x) :
    -y ∈ b5Set x := by
  rcases hy with ⟨k, s, hs, rfl⟩ | ⟨i, j, hij, s, t, hs, ht, rfl⟩
  · exact Or.inl ⟨k, -s, by rw [neg_sq, hs], by rw [neg_smul]⟩
  · exact Or.inr ⟨i, j, hij, -s, -t, by rw [neg_sq, hs], by rw [neg_sq, ht], by
      rw [neg_smul, neg_smul, neg_add]⟩

theorem neg_mem_a5Set {v : Fin 5 → Fin 5 → ℝ} {y : Fin 5 → ℝ} (hy : y ∈ a5Set v) :
    -y ∈ a5Set v := by
  obtain ⟨i, j, hij, rfl⟩ := hy
  exact ⟨j, i, Ne.symm hij, by rw [neg_sub]⟩

/-- `-ρ` of a reflection has determinant one: `det(2zzᵀ - 1) = 1` for a unit vector `z`. -/
theorem det_negRefl {z : Fin 5 → ℝ} (hz : dot z z = 1) : LinearMap.det (negRefl z) = 1 := by
  have e : LinearMap.toMatrix' (negRefl z) =
      -(1 + Matrix.replicateCol Unit ((-2 : ℝ) • z) * Matrix.replicateRow Unit z) := by
    ext i j
    have hd : dot z (Pi.single j 1) = z j := by simp [dot, Pi.single_apply]
    simp only [LinearMap.toMatrix'_apply, negRefl_apply, hd, Matrix.neg_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply]; ring
    · simp [Matrix.one_apply, hij, Pi.single_apply, Ne.symm hij]; ring
  rw [← LinearMap.det_toMatrix', e, Matrix.det_neg, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have : z ⬝ᵥ ((-2 : ℝ) • z) = -2 * dot z z := by
    simp [dotProduct, dot, Finset.mul_sum]; ring_nf
  rw [this, hz]; norm_num

end Models

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {a f : V}

variable (h : IsQFrame J a f)
include h

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.map_symm {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) :
    IsQFrame J (g.symm a) (g.symm f) :=
  ⟨by rw [LinearIsometryEquiv.norm_map, h.norm_a], by rw [LinearIsometryEquiv.norm_map, h.norm_f],
    by rw [LinearIsometryEquiv.inner_map_map, h.inner_af],
    by rw [symm_comm hg, LinearIsometryEquiv.inner_map_map, h.inner_Jaf]⟩

omit h [FiniteDimensional ℂ V] in
theorem qcrd_symm {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (x : V) :
    qcrd J (g.symm a) (g.symm f) x = qcrd J a f (g x) := by
  funext k
  fin_cases k <;> simp [qcrd, ← qinner_map J hg (g.symm _) x]

variable (hV : finrank ℂ V = 4)
include hV

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.rho_refl : rho (qmat J a f (LinearIsometryEquiv.refl ℂ V)) = LinearMap.id := by
  refine ext_axis fun w => ?_
  have e := h.axis_map hV (g := LinearIsometryEquiv.refl ℂ V) (fun x => rfl) (fcomb J ![a, f] w)
  simp only [LinearIsometryEquiv.coe_refl, id, h.qcrd_fcomb] at e
  rw [LinearIsometryEquiv.coe_refl, ← e]; rfl

theorem IsQFrame.exists_rho_reflection (v : E5) :
    ∃ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) ∧ LinearMap.det (rho (qmat J a f g)) = 1 ∧
      ∃ ε : ℝ, ε ^ 2 = 1 ∧
      ∀ w : E5, toR5 (reflection (ℝ ∙ v)ᗮ w) = ε • rho (qmat J a f g) (toR5 w) := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨LinearIsometryEquiv.refl ℂ V, fun _ => rfl, by rw [h.rho_refl hV, LinearMap.det_id],
      1, by norm_num, fun w => ?_⟩
    rw [h.rho_refl hV, reflection_mem_subspace_eq_self
      (by simp)]
    simp
  set z := toR5 (‖v‖⁻¹ • v)
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hz : dot z z = 1 := by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hv0]
    norm_num
  obtain ⟨c, hc, hcz⟩ := h.exists_unit_axis hV hz
  refine ⟨qreflIso J hc, qreflIso_comm hc, by rw [h.rho_qreflIso hV hc, hcz, det_negRefl hz], -1,
    by norm_num, fun w => ?_⟩
  rw [h.rho_qreflIso hV hc, hcz, negRefl_apply, reflection_orthogonal_apply,
    reflection_singleton_apply]
  have hd : dot z (toR5 w) = ‖v‖⁻¹ * ⟪v, w⟫_ℝ := by
    rw [← LinearEquiv.apply_symm_apply toR5 (toR5 w), ← inner_eq_dot]
    simp [real_inner_smul_left]
  rw [hd]
  funext k
  simp [z]
  field_simp

theorem IsQFrame.exists_rho_list (l : List E5) :
    ∃ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) ∧ LinearMap.det (rho (qmat J a f g)) = 1 ∧
      ∃ ε : ℝ, ε ^ 2 = 1 ∧
      ∀ w : E5, toR5 ((l.map fun v => reflection (ℝ ∙ v)ᗮ).prod w) =
        ε • rho (qmat J a f g) (toR5 w) := by
  induction l with
  | nil =>
    refine ⟨LinearIsometryEquiv.refl ℂ V, fun _ => rfl, by rw [h.rho_refl hV, LinearMap.det_id],
      1, by norm_num, fun w => ?_⟩
    rw [h.rho_refl hV]; simp
  | cons v l ih =>
    obtain ⟨g1, hg1, hd1, ε1, hε1, e1⟩ := h.exists_rho_reflection hV v
    obtain ⟨g2, hg2, hd2, ε2, hε2, e2⟩ := ih
    have hc : rho (qmat J a f (g1 * g2)) = rho (qmat J a f g1) ∘ₗ rho (qmat J a f g2) :=
      LinearMap.ext fun y => h.rho_comp hV hg1 hg2 y
    refine ⟨g1 * g2, fun x => by simp [hg1, hg2], by rw [hc, LinearMap.det_comp, hd1, hd2, one_mul],
      ε1 * ε2, by rw [mul_pow, hε1, hε2, one_mul], fun w => ?_⟩
    rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply, e1, e2,
      _root_.map_smul, LinearIsometryEquiv.coe_mul, h.rho_comp hV hg1 hg2, smul_smul]

/-- **Every orthogonal map of `ℝ⁵` is `±ρ(g)`.** -/
theorem IsQFrame.exists_rho_eq (T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
    (hT : ∀ y y', dot (T y) (T y') = dot y y') :
    ∃ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) ∧ LinearMap.det (rho (qmat J a f g)) = 1 ∧
      ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ y, T y = ε • rho (qmat J a f g) y := by
  set T5 : E5 →ₗ[ℝ] E5 := toR5.symm.toLinearMap ∘ₗ T ∘ₗ toR5.toLinearMap
  have hT5 : ∀ x, toR5 (T5 x) = T (toR5 x) := fun x => by simp [T5]
  have hi : ∀ x y, ⟪T5 x, T5 y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [inner_eq_dot, inner_eq_dot, hT5, hT5, hT]
  set φ : E5 ≃ₗᵢ[ℝ] E5 := (T5.isometryOfInner hi).toLinearIsometryEquiv rfl
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  obtain ⟨g, hg, hd, ε, hε, e⟩ := h.exists_rho_list hV l
  refine ⟨g, hg, hd, ε, hε, fun y => ?_⟩
  have := e (toR5.symm y)
  rw [← hl, LinearEquiv.apply_symm_apply] at this
  rw [← this]
  show T y = toR5 (T5 (toR5.symm y))
  rw [hT5, LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℂ V] in
/-- Changing the frame by `g⁻¹` moves the axes by `ρ(g)`. -/
theorem IsQFrame.axisSet_symm {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {g : V ≃ₗᵢ[ℂ] V}
    (hg : ∀ x, J (g x) = g (J x)) :
    axisSet J (g.symm a) (g.symm f) G = rho (qmat J a f g) '' axisSet J a f G := by
  simp only [axisSet, Set.image_image]
  refine Set.image_congr fun b _ => ?_
  rw [qcrd_symm hg, h.axis_map hV hg]

/-- **The axes can be moved by any orthogonal map.** -/
theorem IsQFrame.exists_frame_image {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) (hT : ∀ y y', dot (T y) (T y') = dot y y')
    (hneg : ∀ y ∈ axisSet J a f G, -y ∈ axisSet J a f G) :
    ∃ a' f' : V, IsQFrame J a' f' ∧ axisSet J a' f' G = T '' axisSet J a f G := by
  obtain ⟨g, hg, -, ε, hε, e⟩ := h.exists_rho_eq hV T hT
  refine ⟨g.symm a, g.symm f, h.map_symm hg, ?_⟩
  rw [h.axisSet_symm hV hg]
  have hε' : ε = 1 ∨ ε = -1 := by
    have : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  have hr : ∀ y, rho (qmat J a f g) y = T (ε • y) := fun y => by
    rw [_root_.map_smul, e, smul_smul, ← sq, hε, one_smul]
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨ε • y, ?_, (hr y).symm⟩
    rcases hε' with rfl | rfl
    · rwa [one_smul]
    · rw [neg_one_smul]; exact hneg y hy
  · rintro ⟨y, hy, rfl⟩
    refine ⟨ε • y, ?_, ?_⟩
    · rcases hε' with rfl | rfl
      · rwa [one_smul]
      · rw [neg_one_smul]; exact hneg y hy
    · rw [hr, smul_smul, ← sq, hε, one_smul]

/-- The standard basis of `ℝ⁵`. -/
def _root_.SymplecticReflectionGroup.e5 (k : Fin 5) : Fin 5 → ℝ := Pi.single k 1

omit h hV in
theorem _root_.SymplecticReflectionGroup.dot_e5 (k l : Fin 5) :
    dot (e5 k) (e5 l) = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl; simp [dot, e5, Pi.single_apply]
  · simp [dot, e5, Pi.single_apply, hkl]
    exact fun h1 => hkl h1.symm

/-- **Standard position of the axes.** Let `v₀` be any family with `(v₀ᵢ, v₀ⱼ) = (1 + δᵢⱼ)/2`.
After a change of frame, the axes of the reflections of order two are empty, `A₁⁵` or `B₅` in the
standard basis, or `A₅` in `v₀`. -/
theorem IsQFrame.exists_frame_axisSet {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {v₀ : Fin 5 → Fin 5 → ℝ}
    (hv₀ : ∀ k l, dot (v₀ k) (v₀ l) = if k = l then 1 else 1 / 2) :
    ∃ a' f' : V, IsQFrame J a' f' ∧
      (axisSet J a' f' G = ∅ ∨ axisSet J a' f' G = a1Set e5 ∨ axisSet J a' f' G = a5Set v₀ ∨
        axisSet J a' f' G = b5Set e5) := by
  rcases h.axisSet_normal hV hprim hGJ with e | ⟨x, hx, e⟩ | ⟨v, hv, e⟩ | ⟨x, hx, e⟩
  · exact ⟨a, f, h, Or.inl e⟩
  · obtain ⟨T, hT, hTx⟩ := exists_isometry_of_gram (linearIndependent_of_orthonormal hx)
      (x' := e5) fun k l => by rw [dot_e5, hx]
    obtain ⟨a', f', h', e'⟩ := h.exists_frame_image hV T hT (fun y hy => by
      rw [e] at hy ⊢; exact neg_mem_a1Set hy)
    refine ⟨a', f', h', Or.inr (Or.inl ?_)⟩
    rw [e', e, image_a1Set]; simp only [hTx]
  · obtain ⟨T, hT, hTx⟩ := exists_isometry_of_gram (linearIndependent_of_gramA hv)
      (x' := v₀) fun k l => by rw [hv₀, hv]
    obtain ⟨a', f', h', e'⟩ := h.exists_frame_image hV T hT (fun y hy => by
      rw [e] at hy ⊢; exact neg_mem_a5Set hy)
    refine ⟨a', f', h', Or.inr (Or.inr (Or.inl ?_))⟩
    rw [e', e, image_a5Set]; simp only [hTx]
  · obtain ⟨T, hT, hTx⟩ := exists_isometry_of_gram (linearIndependent_of_orthonormal hx)
      (x' := e5) fun k l => by rw [dot_e5, hx]
    obtain ⟨a', f', h', e'⟩ := h.exists_frame_image hV T hT (fun y hy => by
      rw [e] at hy ⊢; exact neg_mem_b5Set hy)
    refine ⟨a', f', h', Or.inr (Or.inr (Or.inr ?_))⟩
    rw [e', e, image_b5Set]; simp only [hTx]

omit h hV in
theorem _root_.SymplecticReflectionGroup.negRefl_negRefl {z : Fin 5 → ℝ} (hz : dot z z = 1)
    (y : Fin 5 → ℝ) : negRefl z (negRefl z y) = y := by
  rw [negRefl_apply, negRefl_apply, dot_sub_right, dot_smul_right, hz]
  module

/-- **The reflections of order two are determined by their axes.** A unit vector `b` is a root
of a reflection of order two in `G` if and only if its axis is an axis of such a reflection. -/
theorem IsQFrame.mem_roots_iff {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    {b : V} : b ∈ roots J G (-1) ↔ ‖b‖ = 1 ∧ axis (qcrd J a f b) ∈ axisSet J a f G := by
  constructor
  · rintro ⟨q, hq, hqb⟩
    exact ⟨hqb.1, b, ⟨q, hq, hqb⟩, rfl⟩
  rintro ⟨hb, b', ⟨q, hq, hqb⟩, hax⟩
  have hb' := hqb.1
  replace hax : axis (qcrd J a f b') = axis (qcrd J a f b) := hax
  have hqs : ∀ v, q v = qreflIso J hb' v := fun v => by
    rw [apply_of_isQRoot_neg_one hqb, qreflIso_apply, qrefl_eq_sub_qproj]
  set z := axis (qcrd J a f b)
  have hz : dot z z = 1 := by
    rw [h.dot_axis_unit hV hb hb]
    have : qangle J b b = 1 := by
      rw [qangle, inner_self_of_norm hb, inner_map_self]; simp
    rw [this]; norm_num
  set s := qreflIso J hb
  have hsJ : ∀ x, J (s x) = s (J x) := qreflIso_comm hb
  have hqJ := hGJ q hq
  have hk : ∀ y, rho (qmat J a f (q * s)) y = y := fun y => by
    have c1 : ⇑(q * s) = ⇑q ∘ ⇑s := rfl
    have hq' : rho (qmat J a f q) = negRefl z := by
      rw [show (⇑q : V → V) = ⇑(qreflIso J hb') from funext hqs, h.rho_qreflIso hV hb', hax]
    rw [c1, h.rho_comp hV hqJ hsJ, hq', h.rho_qreflIso hV hb, negRefl_negRefl hz]
  have hkJ : ∀ x, J ((q * s) x) = (q * s) (J x) := fun x => by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, Function.comp_apply, hqJ, hsJ]
  have hss : ∀ v, s (s v) = v := fun v => by simp only [s, qreflIso_apply]; exact qrefl_qrefl hb v
  have hsb : s b = -b := by
    rw [qreflIso_apply, qrefl_eq_sub_qproj, qproj_apply, inner_self_of_norm hb, inner_map_self]
    simp; module
  rcases h.eq_or_eq_neg_of_rho hV hkJ hk with e | e
  · refine ⟨q, hq, isQRoot_of_eq_qrefl hb fun v => ?_⟩
    have := e (s v)
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hss] at this
    rw [this, qreflIso_apply]
  · exfalso
    have e1 := e b
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hsb, _root_.map_neg,
      neg_inj, apply_of_isQRoot_neg_one hqb, sub_eq_self, smul_eq_zero] at e1
    have hp : qproj J b' b = 0 := e1.resolve_left (by norm_num)
    have i1 : ⟪b', b⟫_ℂ = 0 := by
      have := congrArg (inner ℂ b') hp
      rw [qproj_apply, inner_add_right, inner_smul_right, inner_smul_right,
        inner_self_of_norm hb', inner_self_map_eq_zero, inner_zero_right] at this
      simpa using this
    have i2 : ⟪J b', b⟫_ℂ = 0 := by
      have := congrArg (inner ℂ (J b')) hp
      rw [qproj_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_map_self,
        inner_self_of_norm (norm_map_of_norm hb'), inner_zero_right] at this
      simpa using this
    have hd := h.dot_axis_unit hV hb' hb
    rw [hax, hz, qangle, i1, i2] at hd
    norm_num at hd

end OrderThree

end SymplecticReflectionGroup
