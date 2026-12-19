/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Perron vector of a positive symmetric matrix

Let `M` be a real square matrix with strictly positive entries. By the Frobenius–Perron theorem
[EGNO, Theorem 3.2.1(2), (3)], `M` has a positive eigenvalue `r` with an eigenvector with strictly
positive entries, every real eigenvector for `r` is a multiple of it, and a nonnegative
eigenvector of `M` has eigenvalue `r`. We prove these statements for symmetric `M`, which suffices
for the Frobenius–Perron dimension of fusion rings (`MultifusionRing.fpdim`).

The proof of existence differs from EGNO, who use the Brouwer fixed point theorem. Since `M` is
symmetric, a maximum `x` of `⟨M x, x⟩` on the unit sphere is an eigenvector. The vector `|x|` of
absolute values is again a maximum, because `M` has nonnegative entries, and its eigenvalue
forces it to be strictly positive.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public section

open Finset

namespace Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem toEuclideanLin_apply' (M : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    toEuclideanLin M x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := rfl

/-- A real symmetric matrix with strictly positive entries has a positive eigenvalue with an
eigenvector with strictly positive entries. This is part of [EGNO, Theorem 3.2.1(2)], restricted to
symmetric `M`; the proof differs. -/
theorem exists_pos_eigenvector_of_isSymm [Nonempty I] (M : Matrix I I ℝ) (hM : M.IsSymm)
    (hpos : ∀ i j, 0 < M i j) : ∃ (r : ℝ) (v : I → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ M *ᵥ v = r • v := by
  have hH : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hM
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let T' := hT.toSelfAdjoint
  have := FiniteDimensional.proper_rclike ℝ (EuclideanSpace ℝ I)
  -- The quadratic form of `M`.
  have hq (x : EuclideanSpace ℝ I) :
      T'.val.reApplyInnerSelf x = ∑ i, ∑ j, M i j * x j * x i := by
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    change inner ℝ (toEuclideanLin M x) x = _
    rw [toEuclideanLin_apply', EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, mulVec, mul_sum, mul_comm, mul_left_comm]
  -- A maximum of the quadratic form on the unit sphere.
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 fun _ => 1
  have hx : x ≠ 0 := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ I => z (Classical.arbitrary I)) h
    simp [x] at this
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ I) ‖x‖).exists_isMaxOn
    ⟨x, by simp⟩ T'.val.reApplyInnerSelf_continuous.continuousOn
  -- Its absolute value is again a maximum.
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 fun i => |x₀ i|
  have hy : ‖y‖ = ‖x₀‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [y]
  have hx₀n : ‖x₀‖ = ‖x‖ := by simpa using hx₀
  have hy0 : y ≠ 0 := by
    rw [← norm_ne_zero_iff, hy, hx₀n, norm_ne_zero_iff]
    exact hx
  have hle : T'.val.reApplyInnerSelf x₀ ≤ T'.val.reApplyInnerSelf y := by
    rw [hq, hq]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have := (hpos i j).le
    calc M i j * x₀ j * x₀ i ≤ |M i j * x₀ j * x₀ i| := le_abs_self _
      _ = M i j * |x₀ j| * |x₀ i| := by rw [abs_mul, abs_mul, abs_of_nonneg this]
  have hmaxy : IsMaxOn T'.val.reApplyInnerSelf (Metric.sphere 0 ‖y‖) y := by
    intro z hz
    have hz' : z ∈ Metric.sphere (0 : EuclideanSpace ℝ I) ‖x‖ := by
      simpa [hy, hx₀n] using hz
    exact (hmax hz').trans hle
  have hev := T'.prop.hasEigenvector_of_isMaxOn hy0 hmaxy
  set r := ⨆ z : { z : EuclideanSpace ℝ I // z ≠ 0 }, T'.val.rayleighQuotient z
  have hMy : M *ᵥ (fun i => |x₀ i|) = r • fun i => |x₀ i| := by
    have h := Module.End.mem_eigenspace_iff.mp hev.1
    have h' : toEuclideanLin M y = r • y := by
      rw [← hT.coe_toSelfAdjoint]
      simpa using h
    rw [toEuclideanLin_apply'] at h'
    exact congrArg WithLp.ofLp h'
  -- Positivity.
  obtain ⟨k, hk⟩ : ∃ k, x₀ k ≠ 0 := by
    by_contra h
    push Not at h
    apply hy0
    ext i
    simp [y, h i]
  have hMpos (i : I) : 0 < (M *ᵥ fun i => |x₀ i|) i := by
    rw [mulVec, dotProduct]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j => M i j * |x₀ j|)
      (fun j _ => mul_nonneg (hpos i j).le (abs_nonneg _)) (mem_univ k))
    exact mul_pos (hpos i k) (abs_pos.mpr hk)
  have hr : 0 < r := by
    have := hMpos k
    rw [hMy, Pi.smul_apply, smul_eq_mul] at this
    exact pos_of_mul_pos_left this (abs_nonneg _)
  refine ⟨r, fun i => |x₀ i|, hr, fun i => ?_, hMy⟩
  have := hMpos i
  rw [hMy, Pi.smul_apply, smul_eq_mul] at this
  exact pos_of_mul_pos_right this hr.le

omit [DecidableEq I] in
/-- Let `M` have strictly positive entries and let `v` be an eigenvector with strictly positive
entries and eigenvalue `r`. Then every real eigenvector for `r` is a multiple of `v`
[EGNO, Theorem 3.2.1(2)]. -/
theorem eq_smul_of_mulVec_eq (M : Matrix I I ℝ) (hpos : ∀ i j, 0 < M i j) {r : ℝ}
    {v w : I → ℝ} (hv : ∀ i, 0 < v i) (hMv : M *ᵥ v = r • v) (hMw : M *ᵥ w = r • w) :
    ∃ c : ℝ, w = c • v := by
  by_cases hI : IsEmpty I
  · exact ⟨0, funext fun i => hI.elim i⟩
  rw [not_isEmpty_iff] at hI
  -- The smallest ratio `w i / v i`.
  obtain ⟨k, -, hk⟩ := exists_min_image univ (fun i => w i / v i) univ_nonempty
  set c := w k / v k
  refine ⟨c, ?_⟩
  -- The vector `u = w - c v` is a nonnegative eigenvector with `u k = 0`.
  set u := w - c • v
  have hu : ∀ i, 0 ≤ u i := fun i => by
    have := hk i (mem_univ i)
    rw [div_le_div_iff₀ (hv k) (hv i)] at this
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, sub_nonneg]
    rw [div_mul_eq_mul_div, div_le_iff₀ (hv k)]
    linarith
  have huk : u k = 0 := by
    simp [u, c, div_mul_cancel₀ _ (hv k).ne']
  have hMu : M *ᵥ u = r • u := by
    simp [u, mulVec_sub, mulVec_smul, hMv, hMw, smul_sub, smul_comm r c]
  by_contra hne
  have hne' : u ≠ 0 := fun h => hne (by rw [← sub_eq_zero]; exact h)
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne' (funext h)
  have : 0 < (M *ᵥ u) k := by
    rw [mulVec, dotProduct]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => M k i * u i)
      (fun i _ => mul_nonneg (hpos k i).le (hu i)) (mem_univ j))
    exact mul_pos (hpos k j) (lt_of_le_of_ne (hu j) (Ne.symm hj))
  rw [hMu, Pi.smul_apply, huk, smul_zero] at this
  exact lt_irrefl _ this

omit [DecidableEq I] in
/-- For a symmetric matrix `M` with an eigenvector `v` with strictly positive entries and
eigenvalue `r`, every nonzero eigenvector with nonnegative entries has eigenvalue `r`. This is a
variant of [EGNO, Theorem 3.2.1(3)], which concerns eigenvectors with strictly positive entries. -/
theorem eigenvalue_eq_of_nonneg (M : Matrix I I ℝ) (hM : M.IsSymm) {r s : ℝ} {v c : I → ℝ}
    (hv : ∀ i, 0 < v i) (hMv : M *ᵥ v = r • v) (hc : ∀ i, 0 ≤ c i) (hc0 : c ≠ 0)
    (hMc : M *ᵥ c = s • c) : s = r := by
  have hvc : 0 < v ⬝ᵥ c := by
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h
      push Not at h
      exact hc0 (funext h)
    rw [dotProduct]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => v i * c i)
      (fun i _ => mul_nonneg (hv i).le (hc i)) (mem_univ j))
    exact mul_pos (hv j) (lt_of_le_of_ne (hc j) (Ne.symm hj))
  have h : v ⬝ᵥ (M *ᵥ c) = (M *ᵥ v) ⬝ᵥ c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  rw [hMc, hMv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  exact mul_right_cancel₀ hvc.ne' h

end Matrix
