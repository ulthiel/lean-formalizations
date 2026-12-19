/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Frame
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Ulthiel.LinearAlgebra.UnitaryGroup.Matrix

/-!
# The standard quaternionic space

The space `ℂ²ⁿ = EuclideanSpace ℂ (Fin n ⊕ Fin n)` with the standard hermitian inner product
carries the quaternionic structure `stdJ n`, `(x, y) ↦ (-ȳ, x̄)` in blocks. Its symplectic form
`ω(x, y) = ⟪stdJ x, y⟫ = xᵀ Ω y` has the Gram matrix `Ω = [[0, 1], [-1, 0]] = -J`, where `J` is the
matrix of Mathlib's `Matrix.symplecticGroup`. The standard basis vectors `e_i = (δ_i, 0)` form a
quaternionic frame with `stdJ e_i = (0, δ_i)`.

A unitary transformation commutes with `stdJ` if and only if its matrix lies in the symplectic
group. Hence the groups of unitary transformations commuting with `stdJ` are the subgroups of
`U(2n) ∩ Sp(2n, ℂ)`, the compact symplectic group.

Cohen identifies `U(2n) ∩ Sp(2n, ℂ)` with the quaternionic unitary group `U_n(ℍ)` by
complexification [Coh80, §1]. The standard space carries the models of the groups of the list
(`Ulthiel.SymplecticReflectionGroup.Classification.CohenList`). The material is elementary linear
algebra.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Matrix UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

/-- The standard space `ℂ²ⁿ`, indexed by `Fin n ⊕ Fin n`. -/
abbrev QSpace (n : ℕ) := EuclideanSpace ℂ (Fin n ⊕ Fin n)

/-- The swap `(x, y) ↦ (-ȳ, x̄)` underlying the standard quaternionic structure. -/
def stdJFun {n : ℕ} (x : Fin n ⊕ Fin n → ℂ) : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i => -conj (x (Sum.inr i))) (fun i => conj (x (Sum.inl i)))

/-- **The standard quaternionic structure** on `ℂ²ⁿ`. -/
noncomputable def stdJ (n : ℕ) : QuaternionicStructure (QSpace n) where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 (stdJFun (fun k => x k))
      map_add' := fun x y => by
        ext k; rcases k with i | i <;> simp [stdJFun, add_comm]
      map_smul' := fun c x => by
        ext k; rcases k with i | i <;> simp [stdJFun] }
  inner_map_map' := fun x y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fintype.sum_sum_type]
    simp [stdJFun, mul_comm, add_comm]
  map_map' := fun x => by
    ext k; rcases k with i | i <;> simp [stdJFun]

@[simp] theorem stdJ_apply_inl {n : ℕ} (x : QSpace n) (i : Fin n) :
    stdJ n x (Sum.inl i) = -conj (x (Sum.inr i)) := rfl

@[simp] theorem stdJ_apply_inr {n : ℕ} (x : QSpace n) (i : Fin n) :
    stdJ n x (Sum.inr i) = conj (x (Sum.inl i)) := rfl

/-- The standard frame `e_i = (δ_i, 0)`. -/
noncomputable def stdFrame (n : ℕ) (i : Fin n) : QSpace n := EuclideanSpace.single (Sum.inl i) 1

theorem stdJ_stdFrame {n : ℕ} (i : Fin n) :
    stdJ n (stdFrame n i) = EuclideanSpace.single (Sum.inr i) 1 := by
  ext k; rcases k with j | j <;> by_cases h : i = j <;> simp [stdFrame, h, eq_comm]

theorem frameVec_stdFrame (n : ℕ) :
    (stdJ n).frameVec (stdFrame n) = fun k => EuclideanSpace.single k 1 := by
  funext k; rcases k with i | i
  · rfl
  · exact stdJ_stdFrame i

/-- The standard frame is a quaternionic frame. -/
theorem isFrame_stdFrame (n : ℕ) : (stdJ n).IsFrame (stdFrame n) := by
  refine ⟨?_, ?_⟩
  · rw [frameVec_stdFrame]
    exact EuclideanSpace.orthonormal_single
  · rw [frameVec_stdFrame]
    have := (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℂ).toBasis.span_eq
    simp only [OrthonormalBasis.coe_toBasis] at this
    rw [show (fun k => EuclideanSpace.single k (1 : ℂ)) =
      ⇑(EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℂ) from funext fun k => by simp, this]

/-! ### Matrices -/

variable {n : ℕ}

/-- The symplectic form of `stdJ n` in coordinates: `ω(x, y) = xᵀ (-J) y`. -/
theorem inner_stdJ (x y : QSpace n) :
    ⟪stdJ n x, y⟫_ℂ = (fun k => x k) ⬝ᵥ ((-Matrix.J (Fin n) ℂ) *ᵥ (fun k => y k)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.J, dotProduct, Fintype.sum_sum_type,
    Matrix.neg_mulVec, Pi.neg_apply, Matrix.fromBlocks_mulVec]
  simp [Finset.sum_neg_distrib, mul_comm]
  ring

theorem matrix_eq_of_dotProduct {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (h : ∀ x y : Fin n ⊕ Fin n → ℂ, x ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (N *ᵥ y)) : M = N := by
  ext k l
  simpa [Matrix.mulVec_single, dotProduct_single, single_dotProduct] using
    h (Pi.single k 1) (Pi.single l 1)

/-- **A unitary transformation commutes with `stdJ` if and only if its matrix is symplectic.** -/
theorem comm_stdJ_iff (g : QSpace n ≃ₗᵢ[ℂ] QSpace n) :
    (∀ x, stdJ n (g x) = g (stdJ n x)) ↔ eucMatrix g ∈ symplecticGroup (Fin n) ℂ := by
  rw [← (stdJ n).symplecticForm_map_map_iff, SymplecticGroup.mem_iff']
  simp only [QuaternionicStructure.symplecticForm_apply, inner_stdJ, apply_eq_mulVec]
  set A := eucMatrix g
  have key : ∀ x y : Fin n ⊕ Fin n → ℂ, (A *ᵥ x) ⬝ᵥ (-J (Fin n) ℂ *ᵥ (A *ᵥ y)) =
      x ⬝ᵥ ((-(Aᵀ * J (Fin n) ℂ * A)) *ᵥ y) := fun x y => by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    congr 2
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  constructor
  · intro h
    have := matrix_eq_of_dotProduct (M := -(Aᵀ * J (Fin n) ℂ * A)) (N := -J (Fin n) ℂ)
      fun x y => by
        have := h (WithLp.toLp 2 x) (WithLp.toLp 2 y)
        rw [key] at this
        exact this
    exact neg_inj.mp this
  · intro h x y
    rw [key, h]

end SymplecticReflectionGroup
