/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.LinearAlgebra.QuaternionAlgebraSplitting
public import Ulthiel.RingTheory.MatrixAlgebraCancel
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Composition

/-!
# Realization of matrix algebras over quaternion algebras

Let `K` be a subfield of `ℂ` and `D = (α, β)` a quaternion algebra over `K` with `α, β ≠ 0`. Let the
algebra `Mₙ(D)` of `n × n` matrices over `D` act on a complex vector space `V` of dimension `2n`, by
a homomorphism `Φ : Mₙ(D) → End V` of `K`-algebras. We ask for which fields `E` with `K ⊆ E ⊆ ℂ` the
space `V` has a basis in which the image of `Φ` consists of matrices over `E`. We show:

* there is such a basis if and only if `D` splits over `E`
  (`QuaternionicRealization.exists_basis_iff_isSplit`);
* the trace of `Φ M` is twice the sum of the real parts of the diagonal entries of `M`
  (`QuaternionicRealization.trace_apply`);
* if the image of `Φ` is contained in the image of `Mₙ(D')` for a quaternion algebra `D'` over `E`,
  then `D'` is the extension of `D` to `E`
  (`QuaternionicRealization.nonempty_algEquiv_of_subset_range`).

These are standard facts on splitting fields of central simple algebras. The proof extends `Φ`
to `Mₙ(D ⊗ E)`; the extension is injective and has dimension `(2n)²` over `E`, as does `M₂ₙ(E)`. For
the splitting of `D ⊗ E` the matrix algebras are cancelled (`MatrixAlgebraCancel.lean`).
-/

@[expose] public noncomputable section

open Module Quaternion Matrix

namespace QuaternionicRealization

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

section Units

variable {R : Type*} [Ring R] {n : ℕ}

theorem sum_single_one : ∑ k : Fin n, single k k (1 : R) = 1 :=
  Matrix.ext fun i j => by
    by_cases h : i = j
    · subst h; simp [Matrix.sum_apply, single_apply]
    · rw [Matrix.sum_apply, Matrix.one_apply_ne h]
      exact Finset.sum_eq_zero fun k _ => by
        rw [single_apply, ite_eq_right]; rintro ⟨rfl, rfl⟩; exact h rfl

theorem scalar_mul_single_one (q : R) (k l : Fin n) :
    Matrix.scalar (Fin n) q * single k l 1 = single k l q :=
  Matrix.ext fun i j => by
    rw [Matrix.scalar_apply, diagonal_mul, single_apply, single_apply]; split_ifs <;> simp

theorem single_one_mul_scalar (q : R) (k l : Fin n) :
    single k l 1 * Matrix.scalar (Fin n) q = single k l q :=
  Matrix.ext fun i j => by
    rw [Matrix.scalar_apply, mul_diagonal, single_apply, single_apply]; split_ifs <;> simp

end Units

section Extension

variable {n : ℕ} {K E : Subfield ℂ}

theorem algebraMap_apply' (c : K) (v : V) : algebraMap K (End ℂ V) c v = (c : ℂ) • v := rfl

variable {α β : K} (Φ : Matrix (Fin n) (Fin n) ℍ[K,α,β] →ₐ[K] End ℂ V)

/-- The image of the matrix unit `e_{kl}`. -/
def unit (k l : Fin n) : End ℂ V := Φ (single k l 1)

/-- The image of the scalar matrix `q`. -/
def scalar (q : ℍ[K,α,β]) : End ℂ V := Φ (Matrix.scalar (Fin n) q)

theorem unit_mul_unit (i j k l : Fin n) :
    unit Φ i j * unit Φ k l = if j = k then unit Φ i l else 0 := by
  rw [unit, unit, ← map_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, mul_one]; rfl
  · rw [single_mul_single_of_ne _ _ _ _ h, map_zero]

theorem sum_unit : ∑ k, unit Φ k k = 1 := by
  simp only [unit]
  rw [← map_sum, sum_single_one, map_one]

theorem scalar_mul_unit (q : ℍ[K,α,β]) (k l : Fin n) :
    scalar Φ q * unit Φ k l = Φ (single k l q) := by
  rw [scalar, unit, ← map_mul, scalar_mul_single_one]

theorem unit_mul_scalar (q : ℍ[K,α,β]) (k l : Fin n) :
    unit Φ k l * scalar Φ q = Φ (single k l q) := by
  rw [scalar, unit, ← map_mul, single_one_mul_scalar]

theorem apply_eq_sum (M : Matrix (Fin n) (Fin n) ℍ[K,α,β]) :
    Φ M = ∑ k, ∑ l, scalar Φ (M k l) * unit Φ k l := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, scalar_mul_unit]

theorem scalar_mul (p q : ℍ[K,α,β]) : scalar Φ (p * q) = scalar Φ p * scalar Φ q := by
  rw [scalar, map_mul, map_mul]; rfl

theorem scalar_algebraMap (c : K) :
    scalar Φ (algebraMap K _ c) = algebraMap K (End ℂ V) c := by
  rw [scalar, ← Φ.commutes]; rfl

/-- The quaternionic basis of `End V` over `E ⊇ K` given by `Φ`. -/
def extBasis (h : K ≤ E) : QuaternionAlgebra.Basis (End ℂ V) (Subfield.inclusion h α) 0
    (Subfield.inclusion h β) where
  i := scalar Φ ⟨0, 1, 0, 0⟩
  j := scalar Φ ⟨0, 0, 1, 0⟩
  k := scalar Φ ⟨0, 0, 0, 1⟩
  i_mul_i := by
    rw [← scalar_mul, show (⟨0, 1, 0, 0⟩ * ⟨0, 1, 0, 0⟩ : ℍ[K,α,β]) = algebraMap K _ α by
      rw [QuaternionAlgebra.algebraMap_eq_mk]; ext <;> simp, scalar_algebraMap, zero_smul, add_zero]
    rfl
  j_mul_j := by
    rw [← scalar_mul, show (⟨0, 0, 1, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ[K,α,β]) = algebraMap K _ β by
      rw [QuaternionAlgebra.algebraMap_eq_mk]; ext <;> simp, scalar_algebraMap]
    rfl
  i_mul_j := by
    rw [← scalar_mul]; congr 1; ext <;> simp
  j_mul_i := by
    rw [← scalar_mul, zero_smul, zero_sub, scalar, scalar, ← map_neg, ← map_neg]
    congr 2; ext <;> simp

theorem extBasis_commute (h : K ≤ E) (q : ℍ[E,Subfield.inclusion h α,Subfield.inclusion h β])
    (k l : Fin n) : Commute ((extBasis Φ h).liftHom q) (unit Φ k l) := by
  have hc : ∀ p : ℍ[K,α,β], Commute (scalar Φ p) (unit Φ k l) := fun p => by
    rw [Commute, SemiconjBy, scalar_mul_unit, unit_mul_scalar]
  change Commute ((extBasis Φ h).lift q) _
  rw [QuaternionAlgebra.Basis.lift]
  have h0 : Commute (algebraMap E (End ℂ V) q.re) (unit Φ k l) := Algebra.commutes _ _
  exact ((h0.add_left ((hc _).smul_left _)).add_left
    ((hc _).smul_left _)).add_left ((hc _).smul_left _)

/-- **Extension of scalars.** The homomorphism of `E`-algebras from the algebra of matrices over
`(α, β)`, now as a quaternion algebra over `E ⊇ K`, to `End V` which extends `Φ`. -/
def extHom (h : K ≤ E) :
    Matrix (Fin n) (Fin n) ℍ[E,Subfield.inclusion h α,Subfield.inclusion h β] →ₐ[E] End ℂ V :=
  AlgHom.ofLinearMap
    { toFun := fun M => ∑ k, ∑ l, (extBasis Φ h).liftHom (M k l) * unit Φ k l
      map_add' := fun M N => by
        simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum,
          RingHom.id_apply] }
    (by
      change ∑ k, ∑ l, (extBasis Φ h).liftHom ((1 : Matrix _ _ _) k l) * unit Φ k l = 1
      rw [← sum_unit Φ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [one_apply_eq, map_one, one_mul]
      · intro l _ hl; rw [one_apply_ne (Ne.symm hl), map_zero, zero_mul]
      · simp)
    (fun M N => by
      change ∑ k, ∑ l, (extBasis Φ h).liftHom ((M * N) k l) * unit Φ k l =
        (∑ k, ∑ l, (extBasis Φ h).liftHom (M k l) * unit Φ k l) *
          ∑ k, ∑ l, (extBasis Φ h).liftHom (N k l) * unit Φ k l
      have key : ∀ k p q l, (extBasis Φ h).liftHom (M k p) * unit Φ k p *
          ((extBasis Φ h).liftHom (N q l) * unit Φ q l) = if p = q then
            (extBasis Φ h).liftHom (M k p) * (extBasis Φ h).liftHom (N p l) * unit Φ k l
          else 0 := fun k p q l => by
        rw [mul_assoc, ← mul_assoc (unit Φ k p), ← (extBasis_commute Φ h (N q l) k p).eq,
          mul_assoc _ (unit Φ k p), unit_mul_unit]
        split_ifs with hpq
        · subst hpq; rw [mul_assoc]
        · rw [mul_zero, mul_zero]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc _ = ∑ l, ∑ p, (extBasis Φ h).liftHom (M k p) * (extBasis Φ h).liftHom (N p l) *
            unit Φ k l := Finset.sum_congr rfl fun l _ => by
              rw [Matrix.mul_apply, map_sum, Finset.sum_mul]; simp only [map_mul]
        _ = ∑ p, ∑ l, (extBasis Φ h).liftHom (M k p) * (extBasis Φ h).liftHom (N p l) *
            unit Φ k l := Finset.sum_comm
        _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          symm
          rw [Finset.mul_sum, Finset.sum_eq_single p]
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by rw [key, ite_eq_left rfl]
          · intro q _ hq
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun l _ => by rw [key, ite_eq_right (Ne.symm hq)]
          · simp)

theorem extHom_apply (h : K ≤ E)
    (M : Matrix (Fin n) (Fin n) ℍ[E,Subfield.inclusion h α,Subfield.inclusion h β]) :
    extHom Φ h M = ∑ k, ∑ l, (extBasis Φ h).liftHom (M k l) * unit Φ k l := rfl

/-- The inclusion of the quaternion algebra over `K` into the one over `E`. -/
def incl (h : K ≤ E) (q : ℍ[K,α,β]) : ℍ[E,Subfield.inclusion h α,Subfield.inclusion h β] :=
  ⟨Subfield.inclusion h q.re, Subfield.inclusion h q.imI, Subfield.inclusion h q.imJ,
    Subfield.inclusion h q.imK⟩

theorem liftHom_incl (h : K ≤ E) (q : ℍ[K,α,β]) :
    (extBasis Φ h).liftHom (incl h q) = scalar Φ q := by
  have hq : q = algebraMap K _ q.re + q.imI • (⟨0, 1, 0, 0⟩ : ℍ[K,α,β]) +
      q.imJ • (⟨0, 0, 1, 0⟩ : ℍ[K,α,β]) + q.imK • (⟨0, 0, 0, 1⟩ : ℍ[K,α,β]) := by
    rw [QuaternionAlgebra.algebraMap_eq_mk]; ext <;> simp
  have hadd : ∀ p q : ℍ[K,α,β], scalar Φ (p + q) = scalar Φ p + scalar Φ q := fun p q => by
    rw [scalar, map_add, map_add]; rfl
  have hsmul : ∀ (c : K) (q : ℍ[K,α,β]), scalar Φ (c • q) = c • scalar Φ q := fun c q => by
    rw [Algebra.smul_def, scalar_mul, scalar_algebraMap, Algebra.smul_def]
  conv_rhs => rw [hq, hadd, hadd, hadd, hsmul, hsmul, hsmul, scalar_algebraMap]
  rfl

theorem extHom_map (h : K ≤ E) (M : Matrix (Fin n) (Fin n) ℍ[K,α,β]) :
    extHom Φ h (M.map (incl h)) = Φ M := by
  rw [extHom_apply, apply_eq_sum]
  simp only [Matrix.map_apply, liftHom_incl]

/-- The image of the extension to `E` is the `E`-algebra generated by the image. -/
theorem range_extHom (h : K ≤ E) {S : Set (End ℂ V)} (hS : Algebra.adjoin K S = Φ.range) :
    (extHom Φ h).range = Algebra.adjoin E S := by
  have hle : ∀ x ∈ Φ.range, x ∈ Algebra.adjoin E S := by
    rw [← hS]
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap c =>
      exact Subalgebra.algebraMap_mem (Algebra.adjoin E S) (Subfield.inclusion h c)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine le_antisymm ?_ (Algebra.adjoin_le fun x hx => ?_)
  · rintro _ ⟨M, rfl⟩
    change extHom Φ h M ∈ _
    rw [extHom_apply]
    refine sum_mem fun k _ => sum_mem fun l _ => mul_mem ?_ (hle _ ⟨_, rfl⟩)
    change (extBasis Φ h).lift _ ∈ _
    rw [QuaternionAlgebra.Basis.lift]
    exact add_mem (add_mem (add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (hle _ ⟨_, rfl⟩) _)) (Subalgebra.smul_mem _ (hle _ ⟨_, rfl⟩) _))
      (Subalgebra.smul_mem _ (hle _ ⟨_, rfl⟩) _)
  · have h1 : x ∈ Φ.range := hS ▸ Algebra.subset_adjoin hx
    obtain ⟨M, rfl⟩ := h1
    exact ⟨_, extHom_map Φ h M⟩

/-! ### Traces -/

theorem trace_mul_unit_of_ne (q : ℍ[K,α,β]) {k l : Fin n} (hkl : k ≠ l) :
    LinearMap.trace ℂ V (scalar Φ q * unit Φ k l) = 0 := by
  have h1 : unit Φ k l = unit Φ k k * unit Φ k l := by rw [unit_mul_unit, ite_eq_left rfl]
  rw [h1, ← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, unit_mul_scalar, ← scalar_mul_unit,
    mul_assoc, unit_mul_unit, ite_eq_right (Ne.symm hkl), mul_zero, map_zero]

theorem trace_mul_unit_eq_zero {p q : ℍ[K,α,β]} {c : K} (hc : c ≠ 0)
    (hp : p * p = algebraMap K _ c) (hpq : p * q * p = -(algebraMap K _ c * q)) (k : Fin n) :
    LinearMap.trace ℂ V (scalar Φ q * unit Φ k k) = 0 := by
  have h1 : LinearMap.trace ℂ V (scalar Φ (p * q * p) * unit Φ k k) =
      LinearMap.trace ℂ V (scalar Φ (algebraMap K _ c * q) * unit Φ k k) := by
    rw [mul_assoc, scalar_mul, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, unit_mul_scalar,
      ← scalar_mul_unit, ← mul_assoc, ← scalar_mul, mul_assoc, hp, ← Algebra.commutes]
  have h2 : ∀ q : ℍ[K,α,β], scalar Φ (-q) = -scalar Φ q := fun q => by
    rw [scalar, map_neg, map_neg]; rfl
  rw [hpq, h2, neg_mul, map_neg, neg_eq_self, scalar_mul, scalar_algebraMap, mul_assoc,
    ← Algebra.smul_def] at h1
  have h3 : ∀ f : End ℂ V, LinearMap.trace ℂ V (c • f) = (c : ℂ) * LinearMap.trace ℂ V f :=
    fun f => (LinearMap.trace ℂ V).map_smul (c : ℂ) f
  rw [h3] at h1
  exact (mul_eq_zero.mp h1).resolve_left fun h => hc (Subtype.ext h)

/-- **Traces.** If `dim V = 2n`, the trace of the endomorphism `Φ M` of `V` is twice the sum of the
real parts of the diagonal entries of the matrix `M`. -/
theorem trace_apply [FiniteDimensional ℂ V] (hα : α ≠ 0) (hβ : β ≠ 0)
    (hn : finrank ℂ V = 2 * n) (M : Matrix (Fin n) (Fin n) ℍ[K,α,β]) :
    LinearMap.trace ℂ V (Φ M) = 2 * ∑ k, ((M k k).re : ℂ) := by
  have hone : ∀ k l, LinearMap.trace ℂ V (unit Φ k k) = LinearMap.trace ℂ V (unit Φ l l) :=
    fun k l => by
      have h1 : unit Φ k k = unit Φ k l * unit Φ l k := by rw [unit_mul_unit, ite_eq_left rfl]
      rw [h1, LinearMap.trace_mul_comm, unit_mul_unit, ite_eq_left rfl]
  have htwo : ∀ k, LinearMap.trace ℂ V (unit Φ k k) = 2 := fun k => by
    have h1 : LinearMap.trace ℂ V (∑ l, unit Φ l l) = 2 * n := by
      rw [sum_unit, LinearMap.trace_one, hn]; push_cast; ring
    rw [map_sum, Finset.sum_congr rfl fun l _ => hone l k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm (2 : ℂ)] at h1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fin.pos k).ne') h1
  have hpure : ∀ (q : ℍ[K,α,β]) k, LinearMap.trace ℂ V (scalar Φ q * unit Φ k k) =
      2 * (q.re : ℂ) := fun q k => by
    have hq : q = algebraMap K _ q.re + ((⟨0, q.imI, 0, 0⟩ : ℍ[K,α,β]) + ⟨0, 0, q.imJ, q.imK⟩) := by
      rw [QuaternionAlgebra.algebraMap_eq_mk]; ext <;> simp
    have hadd : ∀ p q : ℍ[K,α,β], scalar Φ (p + q) = scalar Φ p + scalar Φ q := fun p q => by
      rw [scalar, map_add, map_add]; rfl
    conv_lhs => rw [hq, hadd, hadd, add_mul, add_mul, map_add, map_add, scalar_algebraMap]
    rw [trace_mul_unit_eq_zero Φ (p := ⟨0, 0, 1, 0⟩) (c := β) hβ
        (by rw [QuaternionAlgebra.algebraMap_eq_mk]; ext <;> simp)
        (by rw [QuaternionAlgebra.algebraMap_eq_mk]; ext <;> simp),
      trace_mul_unit_eq_zero Φ (p := ⟨0, 1, 0, 0⟩) (c := α) hα
        (by rw [QuaternionAlgebra.algebraMap_eq_mk]; ext <;> simp)
        (by rw [QuaternionAlgebra.algebraMap_eq_mk]; ext <;> simp), add_zero, add_zero,
      ← Algebra.smul_def]
    have h3 : LinearMap.trace ℂ V (q.re • unit Φ k k) = (q.re : ℂ) * _ :=
      (LinearMap.trace ℂ V).map_smul (q.re : ℂ) _
    rw [h3, htwo, mul_comm]
  rw [apply_eq_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, Finset.sum_eq_single k, hpure]
  · intro l _ hl; exact trace_mul_unit_of_ne Φ _ (Ne.symm hl)
  · simp

end Extension

/-! ### Realization over a subfield -/

section Realization

variable {N : ℕ} {E : Subfield ℂ}

/-- The matrices over `E` as endomorphisms of `V`, with respect to a basis of `V`. -/
def matHom (E : Subfield ℂ) (b : Basis (Fin N) ℂ V) :
    Matrix (Fin N) (Fin N) E →ₐ[E] End ℂ V :=
  ((LinearMap.toMatrixAlgEquiv b).symm.toAlgHom.restrictScalars E).comp
    (Algebra.ofId E ℂ).mapMatrix

theorem toMatrix_matHom (b : Basis (Fin N) ℂ V) (M : Matrix (Fin N) (Fin N) E) (i j : Fin N) :
    LinearMap.toMatrix b b (matHom E b M) i j = (M i j : ℂ) := by
  have : LinearMap.toMatrixAlgEquiv b (matHom E b M) = (Algebra.ofId E ℂ).mapMatrix M :=
    AlgEquiv.apply_symm_apply _ _
  exact congrFun (congrFun this i) j

theorem injective_matHom (b : Basis (Fin N) ℂ V) : Function.Injective (matHom E b) :=
  fun M M' h => Matrix.ext fun i j => Subtype.ext (by
    rw [← toMatrix_matHom b M, ← toMatrix_matHom b M', h])

theorem mem_range_matHom {b : Basis (Fin N) ℂ V} {f : End ℂ V} :
    f ∈ (matHom E b).range ↔ ∀ i j, LinearMap.toMatrix b b f i j ∈ E := by
  constructor
  · rintro ⟨M, rfl⟩ i j
    exact toMatrix_matHom b M i j ▸ (M i j).2
  · intro h
    refine ⟨Matrix.of fun i j => ⟨_, h i j⟩, (LinearMap.toMatrix b b).injective ?_⟩
    exact Matrix.ext fun i j => toMatrix_matHom b _ i j

/-- **Matrix units give a basis.** Let the algebra of `N × N` matrices over `E` act on a complex
vector space `V` of dimension `N`. Then `V` has a basis in which all elements of the image have
their matrix entries in `E`. -/
theorem exists_basis_of_algHom [FiniteDimensional ℂ V] [NeZero N] (hN : finrank ℂ V = N)
    (Ψ : Matrix (Fin N) (Fin N) E →ₐ[E] End ℂ V) :
    ∃ b : Basis (Fin N) ℂ V, Ψ.range ≤ (matHom E b).range := by
  have hV : Nontrivial V := finrank_pos_iff.mp (by rw [hN]; exact NeZero.pos N)
  let u : Fin N → Fin N → End ℂ V := fun k l => Ψ (single k l 1)
  have hu : ∀ i j k l, u i j * u k l = if j = k then u i l else 0 := fun i j k l => by
    change Ψ _ * Ψ _ = _
    rw [← map_mul]
    split_ifs with h
    · subst h; rw [single_mul_single_same, mul_one]
    · rw [single_mul_single_of_ne _ _ _ _ h, map_zero]
  have hsum : ∑ k, u k k = 1 := by
    change ∑ k, Ψ _ = 1
    rw [← map_sum, sum_single_one, map_one]
  have h0 : u 0 0 ≠ 0 := fun h => by
    have h1 : ∀ k, u k k = 0 := fun k => by
      have h2 : u k k = u k 0 * u 0 0 * u 0 k := by simp [hu]
      rw [h2, h, mul_zero, zero_mul]
    exact one_ne_zero (hsum.symm.trans (Finset.sum_eq_zero fun k _ => h1 k))
  obtain ⟨w, hw⟩ : ∃ w, u 0 0 w ≠ 0 := by
    by_contra! h; exact h0 (LinearMap.ext h)
  let v : Fin N → V := fun k => u k 0 w
  have huv : ∀ i j k, u i j (v k) = if j = k then v i else 0 := fun i j k => by
    change (u i j * u k 0) w = _
    rw [hu]; split_ifs <;> rfl
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (u 0 i) hc
    simp only [map_sum, map_smul, huv, smul_ite, smul_zero, map_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at h1
    exact (smul_eq_zero.mp h1).resolve_right hw
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hN])
  have hb : ∀ k, b k = v k := fun k => by simp [b]
  refine ⟨b, ?_⟩
  rintro _ ⟨M, rfl⟩
  rw [mem_range_matHom]
  intro i j
  have h1 : Ψ M = ∑ k, ∑ l, M k l • u k l := by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    change _ = M k l • Ψ _
    rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  have h2 : Ψ M (b j) = ∑ k, (M k j : ℂ) • b k := by
    rw [h1, hb]
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j]
    · change (M k j : ℂ) • u k j (v j) = _
      rw [huv, ite_eq_left rfl, hb]
    · intro l _ hl
      change (M k l : ℂ) • u k l (v j) = _
      rw [huv, ite_eq_right hl, smul_zero]
    · simp
  rw [LinearMap.toMatrix_apply]
  change b.repr (Ψ M (b j)) i ∈ E
  rw [h2, b.repr_sum_self]
  exact (M i j).2

end Realization

/-! ### The main results -/

section Main

variable {n : ℕ} {K E : Subfield ℂ} {α β : K}

theorem finrank_matrix_quaternion (a b : E) :
    finrank E (Matrix (Fin n) (Fin n) ℍ[E,a,b]) = (2 * n) ^ 2 := by
  rw [finrank_matrix, QuaternionAlgebra.finrank_eq_four, Fintype.card_fin]; ring

theorem injective_of_ne_zero [NeZero n] [Nontrivial V] {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (Ψ : Matrix (Fin n) (Fin n) ℍ[E,a,b] →ₐ[E] End ℂ V) : Function.Injective Ψ := by
  have := QuaternionAlgebra.isSimpleRing (two_ne_zero' E) ha hb
  exact Ψ.toRingHom.injective

/-- **Fields of realization are splitting fields.** Let `Φ : Mₙ((α, β)) → End V` be a homomorphism
of `K`-algebras, where `α, β ≠ 0` and `dim V = 2n`, `n ≥ 1`, and let `S` be a set of endomorphisms
which generates the image of `Φ` as a `K`-algebra. For a field `E` with `K ⊆ E ⊆ ℂ`, there is a
basis of `V` in which the elements of `S` have their matrix entries in `E` if and only if the
quaternion algebra `(α, β)` splits over `E`. -/
theorem exists_basis_iff_isSplit [FiniteDimensional ℂ V] [NeZero n] (hα : α ≠ 0) (hβ : β ≠ 0)
    (hn : finrank ℂ V = 2 * n) (Φ : Matrix (Fin n) (Fin n) ℍ[K,α,β] →ₐ[K] End ℂ V)
    {S : Set (End ℂ V)} (hS : Algebra.adjoin K S = Φ.range) (h : K ≤ E) :
    (∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ f ∈ S, ∀ i j, LinearMap.toMatrix b b f i j ∈ E) ↔
      QuaternionAlgebra.IsSplit E (Subfield.inclusion h α) (Subfield.inclusion h β) := by
  have hN : 0 < finrank ℂ V := by rw [hn]; exact Nat.mul_pos two_pos (NeZero.pos n)
  have : Nontrivial V := finrank_pos_iff.mp hN
  have : NeZero (finrank ℂ V) := ⟨hN.ne'⟩
  have hα' : Subfield.inclusion h α ≠ 0 := by simpa using hα
  have hβ' : Subfield.inclusion h β ≠ 0 := by simpa using hβ
  have hsimp := QuaternionAlgebra.isSimpleRing (two_ne_zero' E) hα' hβ'
  have hinj := injective_of_ne_zero hα' hβ' (extHom Φ h)
  have hrange := range_extHom Φ h hS
  let e₁ := AlgEquiv.ofInjective _ hinj
  -- `2 × 2` blocks.
  let c : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) E) ≃ₐ[E]
      Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) E :=
    (Matrix.compAlgEquiv (Fin n) (Fin 2) E E).trans
      (Matrix.reindexAlgEquiv E E (finProdFinEquiv.trans (finCongr (by rw [hn, mul_comm]))))
  constructor
  · rintro ⟨b, hb⟩
    have hle : (extHom Φ h).range ≤ (matHom E b).range := by
      rw [hrange]
      exact Algebra.adjoin_le fun f hf => mem_range_matHom.mpr (hb f hf)
    let e₂ := AlgEquiv.ofInjective _ (injective_matHom (E := E) b)
    have hf₂ : Module.Finite E (matHom E b).range := Module.Finite.equiv e₂.toLinearEquiv
    have heq : (extHom Φ h).range = (matHom E b).range := by
      refine Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le
        (S₂ := Subalgebra.toSubmodule (matHom E b).range) hle (le_of_eq ?_))
      change finrank E (matHom E b).range = finrank E (extHom Φ h).range
      rw [← e₂.toLinearEquiv.finrank_eq, ← e₁.toLinearEquiv.finrank_eq,
        finrank_matrix_quaternion, finrank_matrix, Fintype.card_fin, finrank_self, hn]
      ring
    exact Matrix.nonempty_algEquiv_of_algEquiv_matrix
      (((e₁.trans (Subalgebra.equivOfEq _ _ heq)).trans e₂.symm).trans c.symm)
  · rintro ⟨φ⟩
    obtain ⟨b, hb⟩ := exists_basis_of_algHom (N := finrank ℂ V) rfl
      ((extHom Φ h).comp ((c.symm.trans φ.mapMatrix.symm).toAlgHom))
    refine ⟨b, fun f hf => mem_range_matHom.mp (hb ?_)⟩
    have h1 : f ∈ (extHom Φ h).range := hrange ▸ Algebra.subset_adjoin hf
    obtain ⟨M, rfl⟩ := h1
    exact ⟨(c.symm.trans φ.mapMatrix.symm).symm M, by
      change extHom Φ h ((c.symm.trans φ.mapMatrix.symm) _) = _
      rw [AlgEquiv.apply_symm_apply]; rfl⟩

/-- The traces of the elements of the image of `Φ : Mₙ((α, β)) → End V` lie in `K`. -/
theorem trace_mem [FiniteDimensional ℂ V] (hα : α ≠ 0) (hβ : β ≠ 0)
    (hn : finrank ℂ V = 2 * n) (Φ : Matrix (Fin n) (Fin n) ℍ[K,α,β] →ₐ[K] End ℂ V)
    {f : End ℂ V} (hf : f ∈ Φ.range) : LinearMap.trace ℂ V f ∈ K := by
  obtain ⟨M, rfl⟩ := hf
  change LinearMap.trace ℂ V (Φ M) ∈ K
  rw [trace_apply Φ hα hβ hn]
  exact K.mul_mem (ofNat_mem K 2) (K.sum_mem fun k _ => (M k k).re.2)

/-- **Uniqueness of the quaternion algebra.** Let `Φ : Mₙ((α, β)) → End V` be as in
`exists_basis_iff_isSplit`, with image generated by `S`. If `S` is contained in the image of a
homomorphism of `E`-algebras `Mₙ((γ, δ)) → End V` for a quaternion algebra `(γ, δ)` over a field
`E ⊇ K`, then `(γ, δ)` is isomorphic to the quaternion algebra `(α, β)` over `E`. -/
theorem nonempty_algEquiv_of_subset_range [FiniteDimensional ℂ V] [NeZero n]
    (hα : α ≠ 0) (hβ : β ≠ 0) (hn : finrank ℂ V = 2 * n)
    (Φ : Matrix (Fin n) (Fin n) ℍ[K,α,β] →ₐ[K] End ℂ V) {S : Set (End ℂ V)}
    (hS : Algebra.adjoin K S = Φ.range) (h : K ≤ E) {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (Ψ : Matrix (Fin n) (Fin n) ℍ[E,γ,δ] →ₐ[E] End ℂ V) (hSΨ : S ⊆ Ψ.range) :
    Nonempty (ℍ[E,γ,δ] ≃ₐ[E] ℍ[E,Subfield.inclusion h α,Subfield.inclusion h β]) := by
  have hN : 0 < finrank ℂ V := by rw [hn]; exact Nat.mul_pos two_pos (NeZero.pos n)
  have : Nontrivial V := finrank_pos_iff.mp hN
  have hα' : Subfield.inclusion h α ≠ 0 := by simpa using hα
  have hβ' : Subfield.inclusion h β ≠ 0 := by simpa using hβ
  have := QuaternionAlgebra.isSimpleRing (two_ne_zero' E) hα' hβ'
  have := QuaternionAlgebra.isSimpleRing (two_ne_zero' E) hγ hδ
  let e₁ := AlgEquiv.ofInjective _ (injective_of_ne_zero hα' hβ' (extHom Φ h))
  let e₂ := AlgEquiv.ofInjective _ (injective_of_ne_zero hγ hδ Ψ)
  have hf₂ : Module.Finite E Ψ.range := Module.Finite.equiv e₂.toLinearEquiv
  have heq : (extHom Φ h).range = Ψ.range := by
    refine Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le
      (S₂ := Subalgebra.toSubmodule Ψ.range) ?_ (le_of_eq ?_))
    · rw [range_extHom Φ h hS]
      exact Algebra.adjoin_le hSΨ
    · change finrank E Ψ.range = finrank E (extHom Φ h).range
      rw [← e₂.toLinearEquiv.finrank_eq, ← e₁.toLinearEquiv.finrank_eq,
        finrank_matrix_quaternion, finrank_matrix_quaternion]
  exact Matrix.nonempty_algEquiv_of_algEquiv_matrix
    ((e₂.trans (Subalgebra.equivOfEq _ _ heq.symm)).trans e₁.symm)

end Main

end QuaternionicRealization
