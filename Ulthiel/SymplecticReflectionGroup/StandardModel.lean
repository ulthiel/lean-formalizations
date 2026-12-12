module

public import Ulthiel.SymplecticReflectionGroup.Frame
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.CStarAlgebra.Matrix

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
-/

@[expose] public section

open Module Matrix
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

/-- The matrix of a linear map of `ℂ²ⁿ` in the standard basis. -/
noncomputable def stdMatrix (g : QSpace n ≃ₗᵢ[ℂ] QSpace n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  (Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℂ)).symm (g : QSpace n →L[ℂ] QSpace n)

theorem apply_eq_mulVec (g : QSpace n ≃ₗᵢ[ℂ] QSpace n) (x : QSpace n) :
    g x = WithLp.toLp 2 (stdMatrix g *ᵥ (fun k => x k)) := by
  have : (g : QSpace n →L[ℂ] QSpace n) =
      Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℂ) (stdMatrix g) := by
    simp [stdMatrix]
  rw [show g x = (g : QSpace n →L[ℂ] QSpace n) x from rfl, this]
  rfl

theorem stdMatrix_apply (g : QSpace n ≃ₗᵢ[ℂ] QSpace n) (k l : Fin n ⊕ Fin n) :
    stdMatrix g k l = g (EuclideanSpace.single l 1) k := by
  rw [apply_eq_mulVec]
  simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]

theorem stdMatrix_mem_unitaryGroup (g : QSpace n ≃ₗᵢ[ℂ] QSpace n) :
    stdMatrix g ∈ unitaryGroup (Fin n ⊕ Fin n) ℂ :=
  Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℂ)).symm
    (Unitary.linearIsometryEquiv.symm g).2

/-- **Unitary transformations as unitary matrices**: the isomorphism `g ↦ stdMatrix g` from the
unitary group of `ℂ²ⁿ` to the group `U(2n)` of unitary matrices. -/
noncomputable def toUnitaryMatrix :
    (QSpace n ≃ₗᵢ[ℂ] QSpace n) ≃* unitaryGroup (Fin n ⊕ Fin n) ℂ where
  toFun g := ⟨stdMatrix g, stdMatrix_mem_unitaryGroup g⟩
  invFun A := Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℂ) (A : Matrix _ _ ℂ), Unitary.map_mem _ A.2⟩
  left_inv g := by
    ext x : 1
    change (Matrix.toEuclideanCLM (n := Fin n ⊕ Fin n) (𝕜 := ℂ) (stdMatrix g)) x = g x
    simp [stdMatrix]
  right_inv A := by
    ext : 1
    simp [stdMatrix]
  map_mul' g h := by
    ext : 1
    simp [stdMatrix]

@[simp] theorem coe_toUnitaryMatrix (g : QSpace n ≃ₗᵢ[ℂ] QSpace n) :
    (toUnitaryMatrix g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = stdMatrix g := rfl

theorem stdMatrix_mul (g h : QSpace n ≃ₗᵢ[ℂ] QSpace n) :
    stdMatrix (g * h) = stdMatrix g * stdMatrix h := by
  have := congrArg Subtype.val (map_mul (toUnitaryMatrix (n := n)) g h)
  simpa only [MulMemClass.coe_mul, coe_toUnitaryMatrix] using this

theorem stdMatrix_injective : Function.Injective (stdMatrix (n := n)) := fun g h e =>
  toUnitaryMatrix.injective (Subtype.ext (by simpa using e))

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
    (∀ x, stdJ n (g x) = g (stdJ n x)) ↔ stdMatrix g ∈ symplecticGroup (Fin n) ℂ := by
  rw [← (stdJ n).symplecticForm_map_map_iff, SymplecticGroup.mem_iff']
  simp only [QuaternionicStructure.symplecticForm_apply, inner_stdJ, apply_eq_mulVec]
  set A := stdMatrix g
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
