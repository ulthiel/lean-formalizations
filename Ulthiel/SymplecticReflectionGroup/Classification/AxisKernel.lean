/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisRoots

/-!
# The kernel of `ρ` and the action of a reflection on `ℝ⁵`

Let `V` have a quaternionic frame `(a, f)`, `dim_ℂ V = 4`. On the unitary maps commuting with `J`,
the kernel of `ρ` is `±1` (`IsQFrame.eq_or_eq_neg_of_rho`). Every unit vector of `ℝ⁵` is an axis
(`exists_axis_eq`), and the reflection of order two in a unit vector `b` acts on `ℝ⁵` by
`y ↦ 2 (z, y) z - y`, where `z` is the axis of `b` (`IsQFrame.rho_qreflIso`).

These facts serve the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are our own.
-/

@[expose] public section

open Module Matrix Quaternion

namespace SymplecticReflectionGroup

theorem rho_mul {M : Matrix (Fin 2) (Fin 2) ℍ} (N : Matrix (Fin 2) (Fin 2) ℍ) (hM : M * Mᴴ = 1)
    (y : Fin 5 → ℝ) : rho (M * N) y = rho N (rho M y) := by
  rw [rho_apply, rho_apply, hatL_rho y hM, conjTranspose_mul]
  simp only [mul_assoc]

theorem eq_one_or_neg_of_rho {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1)
    (h : ∀ y, rho M y = y) : M = 1 ∨ M = -1 := by
  have hc : ∀ y, M * hatL y = hatL y * M := fun y => by
    have e := hatL_rho y hM
    rw [h] at e
    calc M * hatL y = M * (Mᴴ * hatL y * M) := by rw [← e]
      _ = hatL y * M := by rw [← mul_assoc, ← mul_assoc, hM, one_mul]
  have e0 := congrArg (fun A => A 0 1) (hc ![1, 0, 0, 0, 0])
  have e0' := congrArg (fun A => A 1 0) (hc ![1, 0, 0, 0, 0])
  have e1 := congrArg (fun A => A 0 1) (hc ![0, 1, 0, 0, 0])
  have e2 := congrArg (fun A => A 0 1) (hc ![0, 0, 1, 0, 0])
  have e3 := congrArg (fun A => A 0 1) (hc ![0, 0, 0, 1, 0])
  have e4 := congrArg (fun A => A 0 1) (hc ![0, 0, 0, 0, 1])
  simp [Matrix.mul_apply, Fin.sum_univ_two, hatL] at e0 e0' e1 e2 e3 e4
  have comps : ∀ {x y : ℍ}, x = y → x.re = y.re ∧ x.imI = y.imI ∧ x.imJ = y.imJ ∧ x.imK = y.imK :=
    fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a0, b0, c0, d0⟩ := comps e0
  obtain ⟨a0', b0', c0', d0'⟩ := comps e0'
  obtain ⟨a1, b1, c1, d1⟩ := comps e1
  obtain ⟨a2, b2, c2, d2⟩ := comps e2
  obtain ⟨a3, b3, c3, d3⟩ := comps e3
  qexpand at a0 b0 c0 d0 a0' b0' c0' d0' a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3
  simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    mul_zero, zero_mul, mul_one, one_mul] at a0 b0 c0 d0 a0' b0' c0' d0' a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3
  have hu := congrArg (fun A => (A 0 0).re) hM
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply_eq] at hu
  qexpand at hu
  have hr : M 0 1 = 0 := by ext <;> simp <;> linarith
  have ht : M 1 0 = 0 := by ext <;> simp <;> linarith
  have hp : (M 0 0).imI = 0 ∧ (M 0 0).imJ = 0 ∧ (M 0 0).imK = 0 := by
    refine ⟨by linarith, by linarith, by linarith⟩
  have hs : M 1 1 = M 0 0 := by ext <;> linarith
  rw [hr] at hu
  simp only [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero] at hu
  have hre : (M 0 0).re = 1 ∨ (M 0 0).re = -1 := by
    have : ((M 0 0).re - 1) * ((M 0 0).re + 1) = 0 := by
      rw [hp.1, hp.2.1, hp.2.2, QuaternionAlgebra.re_one] at hu; linear_combination hu
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hre with h1 | h1
  · left
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hr, ht, hs] <;> ext <;> simp [h1, hp.1, hp.2.1, hp.2.2]
  · right
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hr, ht, hs] <;> ext <;> simp [h1, hp.1, hp.2.1, hp.2.2]

/-- The map `y ↦ 2 (z, y) z - y`, minus the reflection in `z`. -/
def negRefl (z : Fin 5 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun y := (2 * dot z y) • z - y
  map_add' y y' := by
    funext k; simp only [dot, Fin.sum_univ_five, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  map_smul' c y := by
    funext k; simp only [dot, Fin.sum_univ_five, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      RingHom.id_apply]; ring

theorem negRefl_apply (z y : Fin 5 → ℝ) : negRefl z y = (2 * dot z y) • z - y := rfl

/-- Linear maps that agree on all axes are equal. -/
theorem ext_axis {T T' : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} (h : ∀ w, T (axis w) = T' (axis w)) :
    T = T' := by
  refine LinearMap.pi_ext fun i x => ?_
  have key : ∀ w : Fin 2 → ℍ, ∀ c : ℝ, Pi.single i x = c • axis w → T (Pi.single i x) =
      T' (Pi.single i x) := fun w c e => by rw [e, map_smul, map_smul, h]
  fin_cases i
  · exact key ![1, 0] x (by funext k; fin_cases k <;> simp [axis])
  · exact key ![1, 1] (x / 2) (by funext k; fin_cases k <;> simp [axis])
  · exact key ![1, ⟨0, 1, 0, 0⟩] (x / 2)
      (by funext k; fin_cases k <;> simp [axis, normSq_def'])
  · exact key ![1, ⟨0, 0, 1, 0⟩] (x / 2)
      (by funext k; fin_cases k <;> simp [axis, normSq_def'])
  · exact key ![1, ⟨0, 0, 0, 1⟩] (x / 2)
      (by funext k; fin_cases k <;> simp [axis, normSq_def'])

/-- Every unit vector of `ℝ⁵` is the axis of a unit vector of `ℍ²`. -/
theorem exists_axis_eq {y : Fin 5 → ℝ} (hy : dot y y = 1) :
    ∃ w : Fin 2 → ℍ, normSq (w 0) + normSq (w 1) = 1 ∧ axis w = y := by
  simp only [dot, Fin.sum_univ_five] at hy
  by_cases h0 : y 0 = -1
  · have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]
    have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]
    have h3 : y 3 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]
    have h4 : y 4 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4)]
    refine ⟨![0, 1], by simp, ?_⟩
    funext k; fin_cases k <;> simp [axis, h0, h1, h2, h3, h4]
  · have hpos : 0 < 1 + y 0 := by
      have : y 0 ≥ -1 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3), sq_nonneg (y 4), sq_nonneg (y 0 + 1)]
      rcases this.lt_or_eq with h | h
      · linarith
      · exact absurd h.symm h0
    set c := √((1 + y 0) / 2) with hc
    have hc2 : c ^ 2 = (1 + y 0) / 2 := Real.sq_sqrt (by linarith)
    have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith)
    set d : ℝ := 1 / (2 * c)
    have hd : 2 * c * d = 1 := by simp only [d]; field_simp
    refine ⟨![(c : ℍ), ⟨d * y 1, d * y 2, d * y 3, d * y 4⟩], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        normSq_def']
      simp only [Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe]
      have : d ^ 2 * (4 * c ^ 2) = 1 := by nlinarith [hd]
      nlinarith [this, hc2]
    · have : d ^ 2 * (4 * c ^ 2) = 1 := by nlinarith [hd]
      funext k
      fin_cases k
      · simp only [axis, normSq_def']
        simp
        nlinarith [this, hc2]
      all_goals simp [axis]; nlinarith [hd]

namespace OrderThree

open QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

theorem qreflIso_comm {b : V} (hb : ‖b‖ = 1) (x : V) :
    J (qreflIso J hb x) = qreflIso J hb (J x) := by
  rw [qreflIso_apply, qreflIso_apply, qrefl_map]

variable {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.exists_unit_axis {y : Fin 5 → ℝ} (hy : dot y y = 1) :
    ∃ c : V, ‖c‖ = 1 ∧ axis (qcrd J a f c) = y := by
  obtain ⟨w, hw, hwy⟩ := exists_axis_eq hy
  refine ⟨fcomb J ![a, f] w, ?_, by rw [h.qcrd_fcomb, hwy]⟩
  have e := h.normSq_qcrd hV (fcomb J ![a, f] w)
  rw [h.qcrd_fcomb, hw] at e
  nlinarith [norm_nonneg (fcomb J ![a, f] w)]

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.rho_comp {g g' : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x))
    (hg' : ∀ x, J (g' x) = g' (J x)) (y : Fin 5 → ℝ) :
    rho (qmat J a f (g ∘ g')) y = rho (qmat J a f g) (rho (qmat J a f g') y) := by
  rw [← h.qmat_mul_qmat hV hg hg', rho_mul _ (h.qmat_mul_conjTranspose hV hg')]

/-- **`ρ` of a reflection of order two.** -/
theorem IsQFrame.rho_qreflIso {b : V} (hb : ‖b‖ = 1) :
    rho (qmat J a f (qreflIso J hb)) = negRefl (axis (qcrd J a f b)) := by
  refine ext_axis fun w => ?_
  have e := h.axis_map hV (qreflIso_comm hb) (fcomb J ![a, f] w)
  rw [h.qcrd_fcomb] at e
  rw [← e, qreflIso_apply, h.axis_qrefl hV hb, h.qcrd_fcomb, negRefl_apply]
  funext k; simp

omit [FiniteDimensional ℂ V] in
/-- **The kernel of `ρ`.** -/
theorem IsQFrame.eq_or_eq_neg_of_rho {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x))
    (h1 : ∀ y, rho (qmat J a f g) y = y) : (∀ v, g v = v) ∨ ∀ v, g v = -v := by
  have hq : ∀ v, qcrd J a f (-v) = -qcrd J a f v := fun v => by
    funext k; fin_cases k <;> simp [qcrd, qinner_neg_right]
  rcases eq_one_or_neg_of_rho (h.qmat_mul_conjTranspose hV hg) h1 with e | e
  · left; intro v
    rw [← h.fcomb_qcrd hV (g v), h.qcrd_map hV hg, e, vecMul_one, h.fcomb_qcrd hV]
  · right; intro v
    rw [← h.fcomb_qcrd hV (g v), h.qcrd_map hV hg, e, vecMul_neg, vecMul_one, ← hq,
      h.fcomb_qcrd hV]

end OrderThree

end SymplecticReflectionGroup
