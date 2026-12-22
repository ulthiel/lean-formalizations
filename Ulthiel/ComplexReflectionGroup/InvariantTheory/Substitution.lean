/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.InvariantTheory.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Substituting homogeneous polynomials

Let `f₁, …, fᵣ` be homogeneous polynomials of degrees `d₁, …, dᵣ`. Substituting them into a
polynomial `H(Y₁, …, Yᵣ)` which is homogeneous for the weights `dᵢ` gives a homogeneous
polynomial (`InvariantTheory.isHomogeneous_aeval`), and the homogeneous components of `H(f)` are
the values of the weighted homogeneous components of `H`
(`InvariantTheory.homogeneousComponent_aeval`). We also prove the chain rule for substitutions
(`InvariantTheory.derivation_aeval`) and that partial derivatives lower the weighted degree. These
are standard facts used in Chevalley's proof [LT, Theorem 3.20].

## References

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Cambridge University Press,
  2009, proof of Theorem 3.20.
-/

@[expose] public section

open MvPolynomial

namespace InvariantTheory

variable {n r : ℕ}

/-- **Chain rule.** For a derivation `D`, `D(H(f)) = ∑ₖ (∂H/∂Yₖ)(f) D(fₖ)`. -/
theorem derivation_aeval (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (f : Fin r → MvPolynomial (Fin n) ℂ) (H : MvPolynomial (Fin r) ℂ) :
    D (aeval f H) = ∑ k, aeval f (pderiv k H) * D (f k) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h1 : ∀ k, aeval f (pderiv k (p * X i)) =
        aeval f (pderiv k p) * f i + aeval f p * (if k = i then 1 else 0) := by
      intro k
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs with h h' h'
      · simp
      · exact absurd h.symm h'
      · exact absurd h'.symm h
      · simp
    simp_rw [h1, add_mul, Finset.sum_add_distrib]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

variable {d : Fin r → ℕ} {f : Fin r → MvPolynomial (Fin n) ℂ}

theorem isHomogeneous_aeval_monomial (hf : ∀ k, (f k).IsHomogeneous (d k)) (m : Fin r →₀ ℕ)
    (c : ℂ) : (aeval f (monomial m c)).IsHomogeneous (Finsupp.weight d m) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  exact (IsHomogeneous.prod _ _ (fun k => m k • d k) fun k _ => by
    rw [smul_eq_mul, mul_comm]; exact (hf k).pow (m k)).C_mul c

/-- Substituting homogeneous polynomials into a weighted homogeneous polynomial. -/
theorem isHomogeneous_aeval (hf : ∀ k, (f k).IsHomogeneous (d k)) {H : MvPolynomial (Fin r) ℂ}
    {h : ℕ} (hH : H.IsWeightedHomogeneous d h) : (aeval f H).IsHomogeneous h := by
  rw [H.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have := hH (mem_support_iff.mp hm)
  rw [← this]
  exact isHomogeneous_aeval_monomial hf m _

/-- The homogeneous components of `H(f)` are the values of the weighted components of `H`. -/
theorem homogeneousComponent_aeval (hf : ∀ k, (f k).IsHomogeneous (d k))
    (H : MvPolynomial (Fin r) ℂ) (h : ℕ) :
    homogeneousComponent h (aeval f H) = aeval f (weightedHomogeneousComponent d h H) := by
  classical
  conv_lhs => rw [H.as_sum]
  rw [weightedHomogeneousComponent_apply, map_sum, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [homogeneousComponent_of_mem (isHomogeneous_aeval_monomial hf m _)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- A partial derivative of a weighted homogeneous polynomial is weighted homogeneous. -/
theorem isWeightedHomogeneous_pderiv {H : MvPolynomial (Fin r) ℂ} {h : ℕ}
    (hH : H.IsWeightedHomogeneous d h) (k : Fin r) :
    (pderiv k H).IsWeightedHomogeneous d (h - d k) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have := hH (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single] at this
  simp at this
  omega

/-- A weighted homogeneous polynomial of positive degree has a nonzero partial derivative. -/
theorem exists_pderiv_ne_zero {H : MvPolynomial (Fin r) ℂ} {h : ℕ} (hH : H.IsWeightedHomogeneous d h)
    (hh : 0 < h) (hH0 : H ≠ 0) : ∃ k, pderiv k H ≠ 0 := by
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hH0
  have hw := hH hm
  obtain ⟨k, hk⟩ : ∃ k, m k ≠ 0 := by
    by_contra hc
    push Not at hc
    have : m = 0 := Finsupp.ext hc
    rw [this, map_zero] at hw
    omega
  refine ⟨k, fun h0 => ?_⟩
  have := congrArg (fun P => P.coeff (m - Finsupp.single k 1)) h0
  simp only [coeff_pderiv] at this
  rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk))] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hm h1
  · norm_cast at h1

end InvariantTheory
