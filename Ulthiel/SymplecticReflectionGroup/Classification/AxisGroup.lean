/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisMap
public import Ulthiel.SymplecticReflectionGroup.Classification.OrderThreeFour

/-!
# Axes of roots in dimension four

Let `dim_ℂ V = 4` and let `a, f` be a quaternionic frame of `V`. Every `v ∈ V` is
`⟨a, v⟩ a + ⟨f, v⟩ f` with quaternionic coordinates `qcrd v = (⟨a, v⟩, ⟨f, v⟩) ∈ ℍ²`, and
`⟨x, y⟩ = ⟨qcrd x, qcrd y⟩` (`SymplecticReflectionGroup.OrderThree.IsQFrame.qinner_eq_cinner`). A unitary
map `g` commuting with `J` acts on coordinates by a matrix `M_g` with `M_g M_gᴴ = M_gᴴ M_g = 1`
(`SymplecticReflectionGroup.OrderThree.IsQFrame.qcrd_map`). So the axis `axis (qcrd v) ∈ ℝ⁵` of a vector
transforms under `g` by the orthogonal map `ρ(M_g)` (`SymplecticReflectionGroup.OrderThree.IsQFrame.axis_map`),
and under the reflection of order two in a unit vector `b` by `y ↦ 2 ⟨axis b, y⟩ axis b - y`
(`SymplecticReflectionGroup.OrderThree.IsQFrame.axis_qrefl`).

These facts carry the axis map of `AxisMap` over to symplectic reflection groups, for the
classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are our own.
-/

@[expose] public section

open Module Matrix Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

open QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : QuaternionicStructure V)

/-- The quaternionic coordinates `(⟨a, v⟩, ⟨f, v⟩)`. -/
noncomputable def qcrd (a f v : V) : Fin 2 → ℍ := ![J.qinner a v, J.qinner f v]

/-- The matrix `(⟨eⱼ, g eᵢ⟩)` of `g` in the frame `e = (a, f)`. -/
noncomputable def qmat (a f : V) (g : V → V) : Matrix (Fin 2) (Fin 2) ℍ :=
  of fun i j => J.qinner (![a, f] j) (g (![a, f] i))

variable {J} {a f : V} (h : IsQFrame J a f)
include h

theorem IsQFrame.qinner_frame (i j : Fin 2) :
    J.qinner (![a, f] i) (![a, f] j) = if i = j then 1 else 0 := by
  have haf : J.qinner a f = 0 := ext_fst_snd (by rw [fst_qinner, h.inner_af]; rfl)
    (by rw [snd_qinner, h.inner_Jaf]; rfl)
  fin_cases i <;> fin_cases j
  · simpa using qinner_self_of_norm (J := J) h.norm_a
  · simpa using haf
  · show J.qinner f a = 0
    rw [qinner_comm, haf, star_zero]
  · simpa using qinner_self_of_norm (J := J) h.norm_f

omit h in
theorem qcrd_apply (v : V) (k : Fin 2) : qcrd J a f v k = J.qinner (![a, f] k) v := by
  fin_cases k <;> rfl

theorem IsQFrame.qcrd_frame (i : Fin 2) :
    qcrd J a f (![a, f] i) = fun k => if k = i then 1 else 0 := by
  funext k; rw [qcrd_apply, h.qinner_frame]

theorem IsQFrame.qcrd_a : qcrd J a f a = ![1, 0] := by
  have := h.qinner_frame
  funext i; fin_cases i
  · simpa [qcrd] using this 0 0
  · simpa [qcrd] using this 1 0

theorem IsQFrame.qcrd_f : qcrd J a f f = ![0, 1] := by
  have := h.qinner_frame
  funext i; fin_cases i
  · simpa [qcrd] using this 0 1
  · simpa [qcrd] using this 1 1

variable (hV : finrank ℂ V = 4)
include hV

theorem IsQFrame.fcomb_qcrd (v : V) : fcomb J ![a, f] (qcrd J a f v) = v := by
  rw [fcomb, Fin.sum_univ_two]
  conv_rhs => rw [h.eq_sum hV v]
  simp only [qcrd, qsmul_def, Matrix.cons_val_zero, Matrix.cons_val_one, fst_qinner, snd_qinner,
    crd, qframe]
  simp [add_assoc]

theorem IsQFrame.qinner_eq_cinner (x y : V) :
    J.qinner x y = cinner (qcrd J a f x) (qcrd J a f y) := by
  conv_lhs => rw [← h.fcomb_qcrd hV x, ← h.fcomb_qcrd hV y]
  exact qinner_fcomb_fcomb h.qinner_frame _ _

theorem IsQFrame.normSq_qcrd (x : V) :
    normSq (qcrd J a f x 0) + normSq (qcrd J a f x 1) = ‖x‖ ^ 2 := by
  have e := congrArg (fun q : ℍ => q.re) (h.qinner_eq_cinner hV x x)
  rw [qinner_self, re_coe] at e
  rw [e]
  simp [cinner, Fin.sum_univ_two]
  rw [normSq_def', normSq_def']
  ring

/-- **Coordinates of `g v`.** -/
theorem IsQFrame.qcrd_map {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (v : V) :
    qcrd J a f (g v) = qcrd J a f v ᵥ* qmat J a f g := by
  have hv : g v = ∑ i, J.qsmul (qcrd J a f v i) (g (![a, f] i)) := by
    conv_lhs => rw [← h.fcomb_qcrd hV v]
    rw [fcomb, map_sum]
    simp only [J.map_qsmul g hg]
  funext j
  rw [hv, vecMul, dotProduct]
  fin_cases j <;> simp [qcrd, qmat, Fin.sum_univ_two, qinner_add_right, qinner_qsmul_right]

theorem IsQFrame.qmat_mul_conjTranspose {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) :
    qmat J a f g * (qmat J a f g)ᴴ = 1 := by
  refine Matrix.ext fun k l => ?_
  have e := h.qinner_eq_cinner hV (g (![a, f] l)) (g (![a, f] k))
  rw [J.qinner_map hg, h.qinner_frame] at e
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert e.symm using 1
  · simp [cinner, qcrd, qmat, Fin.sum_univ_two]
  · by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]

theorem IsQFrame.qmat_mul_qmat {g g' : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x))
    (hg' : ∀ x, J (g' x) = g' (J x)) : qmat J a f g' * qmat J a f g = qmat J a f (g ∘ g') := by
  refine Matrix.ext fun i j => ?_
  have e := congrFun (h.qcrd_map hV hg (g' (![a, f] i))) j
  rw [h.qcrd_map hV hg'] at e
  rw [h.qcrd_frame] at e
  simp only [vecMul, dotProduct, Fin.sum_univ_two] at e
  fin_cases i <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [qmat, qcrd] at e ⊢
    fin_cases j <;> simpa [vecMul, dotProduct, Fin.sum_univ_two, qmat] using e.symm

theorem IsQFrame.conjTranspose_mul_qmat {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) :
    (qmat J a f g)ᴴ * qmat J a f g = 1 := by
  have hgi : ∀ x, J (g.symm x) = g.symm (J x) := fun x => by
    apply g.injective; rw [← hg]; simp
  have h1 := h.qmat_mul_qmat hV hg hgi
  have h2 := h.qmat_mul_qmat hV hgi hg
  have hid : qmat J a f (g ∘ g.symm) = 1 := by
    have : (g ∘ g.symm : V → V) = id := by funext x; simp
    rw [this]
    refine Matrix.ext fun i j => ?_
    simpa [qmat, Matrix.one_apply, eq_comm] using h.qinner_frame j i
  have hid' : qmat J a f (g.symm ∘ g) = 1 := by
    have : (g.symm ∘ g : V → V) = id := by funext x; simp
    rw [this]
    refine Matrix.ext fun i j => ?_
    simpa [qmat, Matrix.one_apply, eq_comm] using h.qinner_frame j i
  rw [hid] at h1
  rw [hid'] at h2
  have hu := h.qmat_mul_conjTranspose hV hg
  calc (qmat J a f g)ᴴ * qmat J a f g
      = (qmat J a f g.symm * qmat J a f g) * (qmat J a f g)ᴴ * qmat J a f g := by rw [h1, one_mul]
    _ = qmat J a f g.symm * (qmat J a f g * (qmat J a f g)ᴴ) * qmat J a f g := by
        simp only [mul_assoc]
    _ = 1 := by rw [hu, mul_one, h1]

/-- **The axis of `g v`.** -/
theorem IsQFrame.axis_map {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (v : V) :
    axis (qcrd J a f (g v)) = rho (qmat J a f g) (axis (qcrd J a f v)) := by
  rw [h.qcrd_map hV hg, axis_vecMul _ (h.conjTranspose_mul_qmat hV hg)]

theorem IsQFrame.dot_rho {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (y y' : Fin 5 → ℝ) :
    dot (rho (qmat J a f g) y) (rho (qmat J a f g) y') = dot y y' :=
  SymplecticReflectionGroup.dot_rho y y' (h.qmat_mul_conjTranspose hV hg)
    (h.conjTranspose_mul_qmat hV hg)

theorem IsQFrame.dot_axis (x y : V) :
    dot (axis (qcrd J a f x)) (axis (qcrd J a f y)) =
      2 * normSq (J.qinner x y) - ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [SymplecticReflectionGroup.dot_axis, h.normSq_qcrd hV, h.normSq_qcrd hV,
    h.qinner_eq_cinner hV]

theorem IsQFrame.qcrd_qrefl (b v : V) :
    qcrd J a f (qrefl J b v) =
      fun i => qcrd J a f v i - 2 * cinner (qcrd J a f b) (qcrd J a f v) * qcrd J a f b i := by
  funext i
  fin_cases i <;>
  · simp only [qcrd, qrefl, qinner_sub_right, qinner_qsmul_right, h.qinner_eq_cinner hV b v]
    rfl

/-- **The axis of a reflected vector.** -/
theorem IsQFrame.axis_qrefl {b : V} (hb : ‖b‖ = 1) (v : V) :
    axis (qcrd J a f (qrefl J b v)) =
      fun k => 2 * dot (axis (qcrd J a f b)) (axis (qcrd J a f v)) * axis (qcrd J a f b) k -
        axis (qcrd J a f v) k := by
  rw [h.qcrd_qrefl hV]
  exact axis_refl _ _ (by rw [h.normSq_qcrd hV, hb, one_pow])

end OrderThree

end SymplecticReflectionGroup
