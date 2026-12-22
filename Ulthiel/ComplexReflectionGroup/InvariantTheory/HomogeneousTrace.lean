/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.InvariantTheory.Basic
public import Ulthiel.ComplexReflectionGroup.InvariantTheory.Diagonalize
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The trace of a linear substitution on the polynomials of degree `k`

A matrix `A` acts on the space `S_k` of homogeneous polynomials of degree `k` by `subst A`. If
`A` has finite order, then
`det(1 - tA) · ∑_k tr(A | S_k) tᵏ = 1` as formal power series
(`InvariantTheory.charpolyRev_mul_traceSeries`). For diagonal `A` this is the product of the
geometric series `∏ᵢ (1 - aᵢ t)⁻¹`, whose coefficient of `tᵏ` is the trace of `A` on the monomials
of degree `k`; the general case follows by diagonalization. This is the main step in Molien's
formula [LT, Lemma 3.27].

## References

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Cambridge University Press,
  2009, Lemma 3.27.
-/

@[expose] public section

open MvPolynomial Matrix

namespace InvariantTheory

variable {n : ℕ}

instance (k : ℕ) : Module.Finite ℂ (homogeneousSubmodule (Fin n) ℂ k) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ k)

/-- The substitution `subst A` restricted to the polynomials of degree `k`. -/
noncomputable def substDeg (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    homogeneousSubmodule (Fin n) ℂ k →ₗ[ℂ] homogeneousSubmodule (Fin n) ℂ k :=
  (subst A).toLinearMap.restrict fun _ hP => isHomogeneous_subst A hP

theorem substDeg_mul (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    substDeg (B * A) k = substDeg A k ∘ₗ substDeg B k := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  change subst (B * A) (P : MvPolynomial (Fin n) ℂ) = subst A (subst B P)
  rw [← subst_comp]
  rfl

theorem substDeg_one (k : ℕ) : substDeg (1 : Matrix (Fin n) (Fin n) ℂ) k = LinearMap.id := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  change subst 1 (P : MvPolynomial (Fin n) ℂ) = P
  rw [subst_one]
  rfl

/-- The trace on `S_k` is invariant under conjugation. -/
theorem trace_substDeg_conj (A P Q : Matrix (Fin n) (Fin n) ℂ) (hPQ : P * Q = 1) (k : ℕ) :
    LinearMap.trace ℂ _ (substDeg (P * A * Q) k) = LinearMap.trace ℂ _ (substDeg A k) := by
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  rw [Matrix.mul_assoc, substDeg_mul, substDeg_mul]
  change LinearMap.trace ℂ _ ((substDeg Q k * substDeg A k) * substDeg P k) = _
  rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
  change LinearMap.trace ℂ _ (substDeg A k * (substDeg P k ∘ₗ substDeg Q k)) = _
  rw [← substDeg_mul, hQP, substDeg_one, Module.End.mul_eq_comp, LinearMap.comp_id]

/-! ### Monomials of degree `k` -/

theorem homogeneousSubmodule_eq_span (k : ℕ) :
    homogeneousSubmodule (Fin n) ℂ k = Submodule.span ℂ
      ((fun d => monomial d (1 : ℂ)) '' ↑((Finset.univ : Finset (Fin n)).finsuppAntidiag k)) := by
  apply le_antisymm
  · intro P hP
    rw [mem_homogeneousSubmodule] at hP
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [← mul_one (P.coeff d), ← smul_eq_mul, ← smul_monomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, ?_, rfl⟩)
    have := hP (mem_support_iff.mp hd)
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact this
  · rw [Submodule.span_le]
    rintro _ ⟨d, hd, rfl⟩
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag] at hd
    exact isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum]; exact hd.1)

theorem linearIndependent_monomial (s : Finset (Fin n →₀ ℕ)) :
    LinearIndependent ℂ fun d : s => monomial (d : Fin n →₀ ℕ) (1 : ℂ) := by
  have h := (basisMonomials (Fin n) ℂ).linearIndependent.comp (Subtype.val : s → _)
    Subtype.val_injective
  rw [coe_basisMonomials] at h
  exact h

/-- The basis of `S_k` consisting of the monomials of degree `k`. -/
noncomputable def monomialBasis (k : ℕ) :
    Module.Basis ((Finset.univ : Finset (Fin n)).finsuppAntidiag k) ℂ
      (homogeneousSubmodule (Fin n) ℂ k) :=
  (Module.Basis.span (linearIndependent_monomial _)).map
    (LinearEquiv.ofEq _ _ (by rw [homogeneousSubmodule_eq_span, Set.image_eq_range]; rfl))

theorem coe_monomialBasis (k : ℕ) (d) :
    (monomialBasis (n := n) k d : MvPolynomial (Fin n) ℂ) = monomial (d : Fin n →₀ ℕ) 1 := by
  simp [monomialBasis, Module.Basis.span_apply]

/-- The trace of an endomorphism that is diagonal in a basis. -/
theorem trace_eq_sum_of_basis {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℂ M] (b : Module.Basis ι ℂ M) (f : M →ₗ[ℂ] M) (c : ι → ℂ)
    (h : ∀ i, f (b i) = c i • b i) : LinearMap.trace ℂ M f = ∑ i, c i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, map_smul, b.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

theorem subst_diagonal_monomial (ν : Fin n → ℂ) (d : Fin n →₀ ℕ) :
    subst (diagonal ν) (monomial d 1) = (∏ i, ν i ^ d i) • monomial d 1 := by
  rw [subst, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  have hX : ∀ i, (∑ j, diagonal ν i j • X j : MvPolynomial (Fin n) ℂ) = C (ν i) * X i := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ (Ne.symm hj), zero_smul])
      (by simp), diagonal_apply_eq, smul_eq_C_mul]
  simp_rw [hX, mul_pow, Finset.prod_mul_distrib, smul_eq_C_mul, map_prod, map_pow]

theorem trace_substDeg_diagonal (ν : Fin n → ℂ) (k : ℕ) :
    LinearMap.trace ℂ _ (substDeg (diagonal ν) k) =
      ∑ d ∈ Finset.univ.finsuppAntidiag k, ∏ i, ν i ^ d i := by
  classical
  rw [trace_eq_sum_of_basis (monomialBasis k) _ fun d => ∏ i, ν i ^ (d : Fin n →₀ ℕ) i]
  · exact Finset.sum_coe_sort _ (fun d : Fin n →₀ ℕ => ∏ i, ν i ^ d i)
  · intro d
    apply Subtype.ext
    rw [Submodule.coe_smul, coe_monomialBasis]
    change subst (diagonal ν) (monomialBasis k d : MvPolynomial (Fin n) ℂ) = _
    rw [coe_monomialBasis, subst_diagonal_monomial]

/-! ### Generating functions -/

/-- The generating function of the traces of `subst A` on the spaces `S_k`. -/
noncomputable def traceSeries (A : Matrix (Fin n) (Fin n) ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => LinearMap.trace ℂ _ (substDeg A k)

theorem geom_mul (a : ℂ) :
    (1 - PowerSeries.C (R := ℂ) a * PowerSeries.X) * PowerSeries.mk (fun j => a ^ j) = 1 := by
  ext j
  rcases j with _ | j
  · simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp [pow_succ']

theorem charpolyRev_diagonal (ν : Fin n → ℂ) :
    charpolyRev (diagonal ν) = ∏ i, (1 - Polynomial.C (ν i) * Polynomial.X) := by
  rw [charpolyRev, diagonal_map (map_zero _)]
  have : (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) - (Polynomial.X : Polynomial ℂ) •
      diagonal (fun m => Polynomial.C (ν m)) = diagonal fun i => 1 - Polynomial.C (ν i) * Polynomial.X := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
        diagonal_apply_eq]
      ring
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  rw [this, det_diagonal]

theorem charpolyRev_conj (A P Q : Matrix (Fin n) (Fin n) ℂ) (hPQ : P * Q = 1) :
    charpolyRev (P * A * Q) = charpolyRev A := by
  set f := (Polynomial.C : ℂ →+* Polynomial ℂ).mapMatrix (m := Fin n)
  have h1 : f P * f Q = 1 := by rw [← map_mul, hPQ, map_one]
  have key : (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) - (Polynomial.X : Polynomial ℂ) • f (P * A * Q) =
      f P * (1 - (Polynomial.X : Polynomial ℂ) • f A) * f Q := by
    rw [map_mul, map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1, Matrix.mul_smul,
      Matrix.smul_mul]
  change det (1 - (Polynomial.X : Polynomial ℂ) • f (P * A * Q)) = det (1 - (Polynomial.X : Polynomial ℂ) • f A)
  rw [key, det_mul, det_mul, mul_right_comm, ← det_mul, h1, det_one, one_mul]

/-- **Trace formula.** For a matrix `A` of finite order,
`det(1 - tA) · ∑_k tr(A | S_k) tᵏ = 1`. -/
theorem charpolyRev_mul_traceSeries (A : GL (Fin n) ℂ) {m : ℕ} (hm : 0 < m) (hA : A ^ m = 1) :
    (charpolyRev (A : Matrix (Fin n) (Fin n) ℂ) : PowerSeries ℂ) *
      traceSeries (A : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  classical
  obtain ⟨P, ν, hP⟩ := exists_conj_eq_diagonal A hm hA
  have hA' : (A : Matrix (Fin n) (Fin n) ℂ) = (P : Matrix (Fin n) (Fin n) ℂ) * diagonal ν *
      ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    have h : A = P * (P⁻¹ * A * P) * P⁻¹ := by group
    conv_lhs => rw [h]
    rw [Units.val_mul, Units.val_mul, hP]
  have hPP : (P : Matrix (Fin n) (Fin n) ℂ) * ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have htr : traceSeries (A : Matrix (Fin n) (Fin n) ℂ) = ∏ i, PowerSeries.mk (fun j => ν i ^ j) := by
    ext k
    rw [traceSeries, PowerSeries.coeff_mk, hA', trace_substDeg_conj _ _ _ hPP,
      trace_substDeg_diagonal, PowerSeries.coeff_prod]
    simp
  rw [htr, hA', charpolyRev_conj _ _ _ hPP, charpolyRev_diagonal,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply]
  simpa using geom_mul (ν i)

end InvariantTheory
