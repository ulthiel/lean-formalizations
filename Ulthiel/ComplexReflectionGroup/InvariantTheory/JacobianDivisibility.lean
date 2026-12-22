/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.InvariantTheory.Jacobian
public import Ulthiel.ComplexReflectionGroup.InvariantTheory.ChevalleyLemma
public import Ulthiel.ComplexReflectionGroup.InvariantTheory.HomogeneousTrace
public import Mathlib.Algebra.MvPolynomial.Division

/-!
# The Jacobian is divisible by the linear forms of the reflecting hyperplanes

Let `r` be a reflection of order `e` with fixed hyperplane `ker ψ`. If `I₁, …, Iₙ` are invariant
under `r`, then `ψ^{e-1}` divides their Jacobian (`InvariantTheory.linForm_pow_dvd_jacobian`). This is
[LT, Lemma 9.7] for a single reflection. In coordinates in which `r⁻¹ = diag(ν, 1, …, 1)` with `ν` of
order `e`, an `r`-invariant polynomial involves the first variable only through its `e`-th powers, so
its derivative in that variable is divisible by the `(e-1)`-th power of the variable. Instead of the
orthonormal basis of [LT] we diagonalize `r`.

## References

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Cambridge University Press,
  2009, Lemma 9.7.
-/

@[expose] public section

open MvPolynomial Matrix

namespace InvariantTheory

variable {n : ℕ}

/-! ### Linear algebra -/

/-- The space of vectors fixed by `g`. -/
def fixSpace (g : GL (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (toLin' (g : Matrix (Fin n) (Fin n) ℂ) - LinearMap.id)

theorem mem_fixSpace {g : GL (Fin n) ℂ} {x : Fin n → ℂ} :
    x ∈ fixSpace g ↔ (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x = x := by
  simp [fixSpace, sub_eq_zero]

/-- Two linear forms with the same kernel are proportional. -/
theorem exists_eq_smul_of_ker_eq {φ ψ : Fin n → ℂ} {w : Fin n → ℂ} (hw : φ ⬝ᵥ w ≠ 0)
    (h : ∀ x, φ ⬝ᵥ x = 0 ↔ ψ ⬝ᵥ x = 0) : ψ = (ψ ⬝ᵥ w / φ ⬝ᵥ w) • φ := by
  funext j
  have hx := (h (Pi.single j 1 - (φ ⬝ᵥ Pi.single j 1 / φ ⬝ᵥ w) • w)).mp (by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self])
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at hx
  simp only [dotProduct_single, mul_one] at hx
  rw [Pi.smul_apply, smul_eq_mul, hx]
  field_simp

theorem linForm_smul (c : ℂ) (φ : Fin n → ℂ) : linForm (c • φ) = C c * linForm φ := by
  simp [linForm, Finset.mul_sum, smul_eq_C_mul, mul_assoc]

/-- A diagonalized reflection has exactly one eigenvalue different from `1`. -/
theorem exists_ne_one_of_isReflectionWith {g : GL (Fin n) ℂ} {a φ : Fin n → ℂ}
    (hg : IsReflectionWith g a φ) (P : GL (Fin n) ℂ) (ν : Fin n → ℂ)
    (hP : ((P⁻¹ * g⁻¹ * P : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = diagonal ν) :
    ∃ k, ν k ≠ 1 ∧ ∀ j, j ≠ k → ν j = 1 := by
  classical
  have hD1 : diagonal ν = 1 + vecMulVec
      (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ a)
      (φ ᵥ* (P : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← hP, Units.val_mul, Units.val_mul, ← vecMulVec_mul, ← mul_vecMulVec, hg.1, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.mul_assoc]
  have hoff : ∀ i j, i ≠ j → ν i ≠ 1 → ν j ≠ 1 → False := by
    intro i j hij hi hj
    have ei := congrFun (congrFun hD1 i) i
    have ej := congrFun (congrFun hD1 j) j
    have eij := congrFun (congrFun hD1 i) j
    simp only [diagonal_apply_eq, diagonal_apply_ne _ hij, Matrix.add_apply, one_apply_eq,
      one_apply_ne hij, vecMulVec_apply, zero_add] at ei ej eij
    have h1 : (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ a) i ≠ 0 := fun h0 => by
      rw [h0, zero_mul, add_zero] at ei; exact hi ei
    have h2 : (φ ᵥ* (P : Matrix (Fin n) (Fin n) ℂ)) j ≠ 0 := fun h0 => by
      rw [h0, mul_zero, add_zero] at ej; exact hj ej
    exact mul_ne_zero h1 h2 eij.symm
  have hex : ∃ k, ν k ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hg.2
    have hν : ν = 1 := funext hall
    rw [← _root_.inv_inj, inv_one]
    have : P⁻¹ * g⁻¹ * P = 1 := Units.ext (by rw [hP, hν, Pi.one_def, diagonal_one, Units.val_one])
    calc g⁻¹ = P * (P⁻¹ * g⁻¹ * P) * P⁻¹ := by group
      _ = 1 := by rw [this, mul_one, mul_inv_cancel]
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, fun j hj => by
    by_contra h
    exact hoff j k hj h hk⟩

/-! ### Polynomials -/

theorem X_pow_dvd_of_le {p : MvPolynomial (Fin n) ℂ} {k : Fin n} {j : ℕ}
    (h : ∀ m ∈ p.support, j ≤ m k) : X k ^ j ∣ p := by
  classical
  rw [X_pow_eq_monomial, monomial_one_dvd_iff_modMonomial_eq_zero]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [show (0 : MvPolynomial (Fin n) ℂ).coeff m = 0 from rfl]
  by_cases hm : Finsupp.single k j ≤ m
  · rw [coeff_modMonomial_of_le _ hm]
  · rw [coeff_modMonomial_of_not_le _ hm]
    by_contra hc
    exact hm (Finsupp.single_le_iff.mpr (h m (mem_support_iff.mpr hc)))

theorem coeff_subst_diagonal (ν : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (subst (diagonal ν) p).coeff m = (∏ i, ν i ^ m i) * p.coeff m := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum, Finset.sum_eq_single m]
  · rw [← mul_one (p.coeff m), ← smul_eq_mul, ← smul_monomial, map_smul,
      subst_diagonal_monomial, smul_smul, coeff_smul, coeff_monomial]
    simp [mul_comm]
  · intro m' _ hm'
    rw [← mul_one (p.coeff m'), ← smul_eq_mul, ← smul_monomial, map_smul,
      subst_diagonal_monomial, smul_smul, coeff_smul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hm', smul_zero]
  · intro hm
    rw [notMem_support_iff.mp hm, ← mul_one (0 : ℂ), ← smul_eq_mul, ← smul_monomial, map_smul,
      zero_smul, zero_smul]
    rfl

theorem dvd_det_of_dvd_col {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (k : Fin n)
    {c : R} (h : ∀ i, c ∣ M i k) : c ∣ M.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right ((h (σ k)).trans
    (Finset.dvd_prod_of_mem (fun i => M (σ i) i) (Finset.mem_univ k))) _

theorem jacobian_subst (P : Matrix (Fin n) (Fin n) ℂ) (I : Fin n → MvPolynomial (Fin n) ℂ) :
    jacobian (fun i => subst P (I i)) = subst P (jacobian I) * C (det P) := by
  have hJ : jacobianMatrix (fun i => ∑ j, P i j • (X j : MvPolynomial (Fin n) ℂ)) =
      (C : ℂ →+* MvPolynomial (Fin n) ℂ).mapMatrix P := by
    refine Matrix.ext fun i j => ?_
    simp [jacobianMatrix_apply, pderiv_X, Pi.single_apply, smul_eq_C_mul]
  unfold subst
  rw [jacobian_aeval]
  congr 1
  rw [jacobian, hJ, ← RingHom.map_det]

/-- **Divisibility of the Jacobian** [LT, Lemma 9.7]. If `I₁, …, Iₙ` are invariant under a
reflection `r` of order `e` whose fixed hyperplane is the kernel of `ψ`, then `ψ^{e-1}` divides
their Jacobian. -/
theorem linForm_pow_dvd_jacobian {r : GL (Fin n) ℂ} {a φ : Fin n → ℂ} (hr : IsReflectionWith r a φ)
    (hfin : 0 < orderOf r) (I : Fin n → MvPolynomial (Fin n) ℂ) (hI : ∀ i, act r (I i) = I i)
    (ψ : Fin n → ℂ) (hψ : ∀ x, ψ ⬝ᵥ x = 0 ↔ x ∈ fixSpace r) :
    linForm ψ ^ (orderOf r - 1) ∣ jacobian I := by
  classical
  set e := orderOf r
  -- Diagonalize `r⁻¹ = P D P⁻¹`.
  have hri : r⁻¹ ^ e = 1 := by rw [inv_pow, pow_orderOf_eq_one, inv_one]
  obtain ⟨P, ν, hP⟩ := exists_conj_eq_diagonal r⁻¹ hfin hri
  obtain ⟨k, hk, hj⟩ := exists_ne_one_of_isReflectionWith hr P ν hP
  set Pm : Matrix (Fin n) (Fin n) ℂ := (P : Matrix (Fin n) (Fin n) ℂ)
  set Qm : Matrix (Fin n) (Fin n) ℂ := ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hPQ : Pm * Qm = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hQP : Qm * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hrinv : ((r⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = Pm * diagonal ν * Qm := by
    have h : r⁻¹ = P * (P⁻¹ * r⁻¹ * P) * P⁻¹ := by group
    conv_lhs => rw [h]
    rw [Units.val_mul, Units.val_mul, hP]
  -- `ν k ^ m = 1` forces `e ∣ m`.
  have hνdvd : ∀ m, ν k ^ m = 1 → e ∣ m := fun m hm => by
    apply orderOf_dvd_of_pow_eq_one
    rw [← inv_eq_one, ← inv_pow]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hrinv, Units.val_one]
    have hD : diagonal ν ^ m = 1 := by
      rw [diagonal_pow, ← diagonal_one]
      congr 1
      funext j
      by_cases hjk : j = k
      · rw [hjk, Pi.pow_apply, hm]
      · rw [Pi.pow_apply, hj j hjk, one_pow]
    have : ∀ l, (Pm * diagonal ν * Qm) ^ l = Pm * diagonal ν ^ l * Qm := by
      intro l
      induction l with
      | zero => simp [hPQ]
      | succ l ih =>
        rw [pow_succ, ih, pow_succ]
        calc Pm * diagonal ν ^ l * Qm * (Pm * diagonal ν * Qm)
            = Pm * diagonal ν ^ l * (Qm * Pm) * diagonal ν * Qm := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, hD, Matrix.mul_one, hPQ]
  -- The transformed polynomials are invariant under `diag ν`.
  have hinvD : ∀ i, subst (diagonal ν) (subst Pm (I i)) = subst Pm (I i) := fun i => by
    have h1 : subst (diagonal ν) (subst Pm (I i)) = subst (Pm * diagonal ν) (I i) := by
      rw [← AlgHom.comp_apply, subst_comp]
    have h2 : subst Pm (I i) = subst (Pm * diagonal ν) (I i) := by
      conv_lhs => rw [← hI i, act_apply, hrinv]
      rw [← AlgHom.comp_apply, subst_comp, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    rw [h1, h2]
  -- Their derivatives in the `k`-th variable are divisible by `X k ^ (e - 1)`.
  have hcol : ∀ i, X k ^ (e - 1) ∣ pderiv k (subst Pm (I i)) := fun i => by
    apply X_pow_dvd_of_le
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hc : (subst Pm (I i)).coeff (m + Finsupp.single k 1) ≠ 0 := left_ne_zero_of_mul hm
    have hcoef := congrArg (fun p => p.coeff (m + Finsupp.single k 1)) (hinvD i)
    simp only [coeff_subst_diagonal] at hcoef
    have hprod : ∏ j, ν j ^ (m + Finsupp.single k 1 : Fin n →₀ ℕ) j = 1 := by
      have := mul_right_cancel₀ hc (hcoef.trans (one_mul _).symm)
      exact this
    have hνk : ν k ^ (m k + 1) = 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Finset.prod_eq_one fun j hj' => by
        rw [hj j (Finset.ne_of_mem_erase hj'), one_pow], mul_one] at hprod
      simpa using hprod
    have := Nat.le_of_dvd (Nat.succ_pos _) (hνdvd _ hνk)
    omega
  -- Hence `X k ^ (e - 1)` divides the transformed Jacobian.
  have hJ : X k ^ (e - 1) ∣ subst Pm (jacobian I) := by
    have h1 : X k ^ (e - 1) ∣ jacobian (fun i => subst Pm (I i)) :=
      dvd_det_of_dvd_col _ k fun i => hcol i
    rw [jacobian_subst] at h1
    have hdet : det Pm ≠ 0 := by
      have := congrArg det hPQ
      rw [det_mul, det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have := dvd_mul_of_dvd_left h1 (C (det Pm)⁻¹)
    rwa [mul_assoc, ← C_mul, mul_inv_cancel₀ hdet, C_1, mul_one] at this
  -- Transform back.
  have hback := map_dvd (subst Qm) hJ
  rw [map_pow, subst_X, ← AlgHom.comp_apply, subst_comp, hPQ, subst_one, AlgHom.id_apply] at hback
  -- The linear form `x ↦ (P⁻¹ x)_k` has kernel the fixed space of `r`.
  set ψ' : Fin n → ℂ := fun j => Qm k j
  have hlin : (∑ j, Qm k j • X j : MvPolynomial (Fin n) ℂ) = linForm ψ' := rfl
  rw [hlin] at hback
  have hker : ∀ x, ψ' ⬝ᵥ x = 0 ↔ x ∈ fixSpace r := by
    intro x
    have hdot : ψ' ⬝ᵥ x = (Qm *ᵥ x) k := rfl
    rw [hdot, mem_fixSpace]
    constructor
    · intro h0
      have hfix : ((r⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x = x := by
        rw [hrinv, ← mulVec_mulVec, ← mulVec_mulVec]
        have : diagonal ν *ᵥ (Qm *ᵥ x) = Qm *ᵥ x := by
          funext j
          rw [mulVec_diagonal]
          by_cases hjk : j = k
          · rw [hjk, h0, mul_zero]
          · rw [hj j hjk, one_mul]
        rw [this, mulVec_mulVec, hPQ, one_mulVec]
      calc (r : Matrix (Fin n) (Fin n) ℂ) *ᵥ x
          = (r : Matrix (Fin n) (Fin n) ℂ) *ᵥ
              (((r⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) := by rw [hfix]
        _ = x := by rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    · intro hx
      have hfix : ((r⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x = x := by
        conv_lhs => rw [← hx]
        rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      have h1 : diagonal ν *ᵥ (Qm *ᵥ x) = Qm *ᵥ x := by
        have := congrArg (Qm *ᵥ ·) hfix
        simp only [hrinv, mulVec_mulVec] at this
        rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, ← mulVec_mulVec] at this
      have h2 := congrFun h1 k
      rw [mulVec_diagonal] at h2
      have : (ν k - 1) * (Qm *ᵥ x) k = 0 := by rw [sub_mul, h2, one_mul, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hk)
  -- `ψ` is proportional to `ψ'`.
  have hw : ∃ w, ψ' ⬝ᵥ w ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hr.2
    apply Units.ext
    ext i j
    have := (hker (Pi.single j 1)).mp (hall _)
    rw [mem_fixSpace] at this
    have := congrFun this i
    simpa [mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  obtain ⟨w, hw⟩ := hw
  have hprop := exists_eq_smul_of_ker_eq hw fun x => (hker x).trans (hψ x).symm
  have hc : ψ ⬝ᵥ w / ψ' ⬝ᵥ w ≠ 0 :=
    div_ne_zero (fun h0 => hw (((hker w).mpr ((hψ w).mp h0)))) hw
  rw [hprop, linForm_smul, mul_pow, ← map_pow]
  exact ((Ne.isUnit (pow_ne_zero _ hc)).map C).mul_left_dvd.mpr hback

end InvariantTheory
