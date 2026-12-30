/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic

/-!
# Special unitary matrices

`SU n` is the set of special unitary matrices. A skew-Hermitian matrix of trace zero has a special unitary
exponential (`exp_mem_SU`), and every special unitary matrix is of this form (`exists_exp_of_mem_SU`). These
standard facts are used in the proof of [Thi26, Theorem 1.2] in `Ulthiel.TensorCategory.BraidingUniversality`.

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open NormedSpace Matrix Unitary
open scoped Matrix.Norms.L2Operator Pointwise

namespace UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Special unitary matrices, as a set. -/
def SU (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℂ) :=
  {U | U ∈ unitary (Matrix n n ℂ) ∧ U.det = 1}

theorem conj_diagonal_exp (V : unitary (Matrix n n ℂ)) (d : n → ℂ) :
    exp ((V : Matrix n n ℂ) * diagonal d * star (V : Matrix n n ℂ)) =
      (V : Matrix n n ℂ) * diagonal (fun i => Complex.exp (d i)) * star (V : Matrix n n ℂ) := by
  let U : (Matrix n n ℂ)ˣ := ⟨V, star (V : Matrix n n ℂ), Unitary.mul_star_self_of_mem V.2,
    Unitary.star_mul_self_of_mem V.2⟩
  have h := Matrix.exp_units_conj U (diagonal d)
  have hd : exp (diagonal d) = diagonal (fun i => Complex.exp (d i)) := by
    rw [Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Complex.exp_eq_exp_ℂ, Pi.coe_exp]
  rw [hd] at h
  exact h

theorem det_conj (V : unitary (Matrix n n ℂ)) (D : Matrix n n ℂ) :
    ((V : Matrix n n ℂ) * D * star (V : Matrix n n ℂ)).det = D.det := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, Unitary.mul_star_self_of_mem V.2, det_one, one_mul]

theorem trace_conj (V : unitary (Matrix n n ℂ)) (D : Matrix n n ℂ) :
    ((V : Matrix n n ℂ) * D * star (V : Matrix n n ℂ)).trace = D.trace := by
  rw [trace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem V.2, one_mul]

/-- A skew-Hermitian matrix can be diagonalized. -/
theorem exists_diagonal_of_skew {Z : Matrix n n ℂ} (hZ : star Z = -Z) :
    ∃ (V : unitary (Matrix n n ℂ)) (θ : n → ℝ),
      Z = (V : Matrix n n ℂ) * diagonal (fun i => Complex.I * θ i) * star (V : Matrix n n ℂ) := by
  have hH : (-Complex.I • Z).IsHermitian := by
    rw [IsHermitian, ← star_eq_conjTranspose, star_smul, hZ]
    simp
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_⟩
  have h := hH.spectral_theorem
  rw [conjStarAlgAut_apply] at h
  have h2 : Z = Complex.I • (-Complex.I • Z) := by
    rw [smul_smul]; simp
  calc Z = Complex.I • (-Complex.I • Z) := h2
    _ = Complex.I • _ := congrArg (Complex.I • ·) h
    _ = _ := by
      rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
      rfl

theorem det_exp_of_skew {Z : Matrix n n ℂ} (hZ : star Z = -Z) :
    (exp Z).det = Complex.exp Z.trace := by
  obtain ⟨V, θ, rfl⟩ := exists_diagonal_of_skew hZ
  rw [conj_diagonal_exp, det_conj, trace_conj, det_diagonal, trace_diagonal, Complex.exp_sum]

theorem exp_mem_unitary {Z : Matrix n n ℂ} (hZ : star Z = -Z) : exp Z ∈ unitary (Matrix n n ℂ) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  rw [Unitary.mem_iff, star_exp, hZ]
  constructor
  · rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]

theorem exp_mem_SU {Z : Matrix n n ℂ} (hZ : star Z = -Z) (ht : Z.trace = 0) : exp Z ∈ SU n :=
  ⟨exp_mem_unitary hZ, by rw [det_exp_of_skew hZ, ht, Complex.exp_zero]⟩

/-- A unitary matrix can be diagonalized. -/
theorem exists_diagonal_of_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    ∃ (V : unitary (Matrix n n ℂ)) (θ : n → ℝ),
      U = (V : Matrix n n ℂ) * diagonal (fun i => Complex.exp (Complex.I * θ i)) *
        star (V : Matrix n n ℂ) := by
  -- there is a number on the unit circle which is not an eigenvalue
  have hfin : (spectrum ℂ U).Finite := Matrix.finite_spectrum U
  obtain ⟨α, hα⟩ : ∃ α : ℝ, Complex.exp (Complex.I * α) ∉ spectrum ℂ U := by
    by_contra! h
    have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
    refine Set.infinite_of_injOn_mapsTo (f := fun x : ℝ => Complex.exp (Complex.I * x))
      (s := Set.Icc (0 : ℝ) 1) (t := spectrum ℂ U) ?_ (fun x _ => h x) hinf hfin
    intro x hx y hy hxy
    have key : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 → (Complex.exp (Complex.I * z)).arg = z := by
      intro z hz
      have := Circle.arg_exp (x := z) (by linarith [hz.1, Real.pi_pos]) (by linarith [hz.2, Real.two_le_pi])
      rwa [Circle.coe_exp, mul_comm] at this
    rw [← key x hx, ← key y hy]
    exact congrArg Complex.arg hxy
  -- rotate so that `-1` is not an eigenvalue
  let w : ℂ := -Complex.exp (-(Complex.I * α))
  have hw : w * Complex.exp (Complex.I * α) = -1 := by
    simp only [w, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hw0 : w ≠ 0 := by
    intro h; rw [h, zero_mul] at hw; norm_num at hw
  have hwstar : star w * w = 1 := by
    simp only [w, star_neg, neg_mul_neg, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  have hu : w • U ∈ unitary (Matrix n n ℂ) := by
    rw [Unitary.mem_iff, star_smul, smul_mul_smul_comm, smul_mul_smul_comm, hwstar,
      mul_comm w, hwstar, Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU, one_smul]
    exact ⟨rfl, rfl⟩
  have hnorm : ‖w • U - 1‖ < 2 := by
    rw [Unitary.norm_sub_one_lt_two_iff hu]
    intro hmem
    apply hα
    have h1 : spectrum ℂ (w • U) = w • spectrum ℂ U :=
      spectrum.unit_smul_eq_smul U (Units.mk0 w hw0)
    rw [h1] at hmem
    obtain ⟨z, hz, hzw⟩ := hmem
    have hz' : z = Complex.exp (Complex.I * α) := by
      have : w * z = w * Complex.exp (Complex.I * α) := by rw [hw]; exact hzw
      exact mul_left_cancel₀ hw0 this
    rwa [← hz']
  have hx := expUnitary_argSelfAdjoint (u := ⟨w • U, hu⟩) hnorm
  set x := Unitary.argSelfAdjoint (⟨w • U, hu⟩ : unitary (Matrix n n ℂ))
  have hx' : exp (Complex.I • (x : Matrix n n ℂ)) = w • U := by
    have := congrArg Subtype.val hx
    simpa using this
  have hskew : star (Complex.I • (x : Matrix n n ℂ)) = -(Complex.I • (x : Matrix n n ℂ)) := by
    rw [star_smul, x.2.star_eq]; simp
  obtain ⟨V, θ, hθ⟩ := exists_diagonal_of_skew hskew
  refine ⟨V, fun i => θ i - (Real.pi - α), ?_⟩
  have hU' : U = w⁻¹ • (w • U) := by rw [smul_smul, inv_mul_cancel₀ hw0, one_smul]
  rw [hU', ← hx', hθ, conj_diagonal_exp, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  congr 3
  funext i
  have hwi : w⁻¹ = Complex.exp (-(Complex.I * (Real.pi - α))) := by
    rw [inv_eq_of_mul_eq_one_left]
    simp only [w, mul_neg, ← Complex.exp_add]
    have : -(Complex.I * (Real.pi - α)) + -(Complex.I * α) = -(Real.pi * Complex.I) := by ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hwi, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every special unitary matrix is the exponential of a skew-Hermitian matrix of trace zero. -/
theorem exists_exp_of_mem_SU [Nonempty n] {U : Matrix n n ℂ} (hU : U ∈ SU n) :
    ∃ Z : Matrix n n ℂ, star Z = -Z ∧ Z.trace = 0 ∧ exp Z = U := by
  obtain ⟨V, θ, hθ⟩ := exists_diagonal_of_unitary hU.1
  have hdet : Complex.exp (Complex.I * ∑ i, (θ i : ℂ)) = 1 := by
    have h := hU.2
    rw [hθ, det_conj, det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum] at h
    exact h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdet
  have hk' : ∑ i, (θ i : ℂ) = k * (2 * Real.pi) := by
    have : Complex.I * ∑ i, (θ i : ℂ) = Complex.I * (k * (2 * Real.pi)) := by rw [hk]; ring
    exact mul_left_cancel₀ Complex.I_ne_zero this
  let i₀ : n := Classical.arbitrary n
  let φ : n → ℝ := fun i => θ i - if i = i₀ then k * (2 * Real.pi) else 0
  refine ⟨(V : Matrix n n ℂ) * diagonal (fun i => Complex.I * φ i) * star (V : Matrix n n ℂ),
    ?_, ?_, ?_⟩
  · rw [star_mul, star_mul, star_star]
    have : star (diagonal fun i => Complex.I * (φ i : ℂ)) =
        -diagonal (fun i => Complex.I * (φ i : ℂ)) := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_neg]
      congr 1
      funext i
      simp
    rw [this]
    noncomm_ring
  · rw [trace_conj, trace_diagonal, ← Finset.mul_sum]
    have : ∑ i, (φ i : ℂ) = 0 := by
      simp only [φ, Complex.ofReal_sub, Finset.sum_sub_distrib, hk']
      simp [apply_ite]
    rw [this, mul_zero]
  · rw [conj_diagonal_exp, hθ]
    congr 3
    funext i
    simp only [φ]
    split_ifs with h
    · rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-k, by push_cast; ring⟩
    · simp

end UnitaryGroup
