module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary transformations of `ℂ^ι` as unitary matrices

A unitary transformation `g` of the coordinate space `ℂ^ι = EuclideanSpace ℂ ι` has a matrix
`eucMatrix g` in the standard basis, with `g x = eucMatrix g · x`. The map `g ↦ eucMatrix g` is an
isomorphism onto the group `U(ι)` of unitary matrices (`toUnitary`). Subgroups of the unitary
group of `ℂ^ι` are therefore given by sets of unitary matrices.
-/

@[expose] public section

open Matrix

namespace UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a unitary transformation of `ℂ^ι` in the standard basis. -/
noncomputable def eucMatrix (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (g : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)

theorem apply_eq_mulVec (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x : EuclideanSpace ℂ ι) :
    g x = WithLp.toLp 2 (eucMatrix g *ᵥ (fun k => x k)) := by
  have : (g : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (eucMatrix g) := by
    simp [eucMatrix]
  rw [show g x = (g : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) x from rfl, this]
  rfl

/-- The columns of `eucMatrix g` are the images of the standard basis vectors. -/
theorem eucMatrix_apply (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (k l : ι) :
    eucMatrix g k l = g (EuclideanSpace.single l 1) k := by
  rw [apply_eq_mulVec]
  simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]

theorem eucMatrix_mem_unitaryGroup (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    eucMatrix g ∈ unitaryGroup ι ℂ :=
  Unitary.map_mem (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
    (Unitary.linearIsometryEquiv.symm g).2

/-- **Unitary transformations as unitary matrices**: the isomorphism `g ↦ eucMatrix g` from the
unitary group of `ℂ^ι` to the group `U(ι)` of unitary matrices. -/
noncomputable def toUnitary :
    (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) ≃* unitaryGroup ι ℂ where
  toFun g := ⟨eucMatrix g, eucMatrix_mem_unitaryGroup g⟩
  invFun A := Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A : Matrix _ _ ℂ), Unitary.map_mem _ A.2⟩
  left_inv g := by
    ext x : 1
    change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (eucMatrix g)) x = g x
    simp [eucMatrix]
  right_inv A := by
    ext : 1
    simp [eucMatrix]
  map_mul' g h := by
    ext : 1
    simp [eucMatrix]

@[simp] theorem coe_toUnitary (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    (toUnitary g : Matrix ι ι ℂ) = eucMatrix g := rfl

theorem eucMatrix_mul (g h : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    eucMatrix (g * h) = eucMatrix g * eucMatrix h := by
  have := congrArg Subtype.val (map_mul (toUnitary (ι := ι)) g h)
  simpa only [MulMemClass.coe_mul, coe_toUnitary] using this

theorem eucMatrix_injective : Function.Injective (eucMatrix (ι := ι)) := fun g h e =>
  toUnitary.injective (Subtype.ext (by simpa using e))

theorem eucMatrix_one : eucMatrix (1 : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) = 1 := by
  have := congrArg Subtype.val (map_one (toUnitary (ι := ι)))
  simpa only [coe_toUnitary, OneMemClass.coe_one] using this

theorem eucMatrix_inv (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    eucMatrix g⁻¹ = (eucMatrix g)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← eucMatrix_mul, inv_mul_cancel, eucMatrix_one])).symm

theorem eucMatrix_pow (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (n : ℕ) :
    eucMatrix (g ^ n) = eucMatrix g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, eucMatrix_one]
  | succ n ih => rw [pow_succ, pow_succ, eucMatrix_mul, ih]

/-- The unitary transformations whose matrices lie in the image of `S` are those of `S`. -/
theorem setOf_eucMatrix_mem_image (S : Set (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)) :
    {g | eucMatrix g ∈ eucMatrix '' S} = S :=
  Set.preimage_image_eq S eucMatrix_injective

/-- Every unitary matrix is the matrix of a unitary transformation. -/
theorem exists_eucMatrix_eq {A : Matrix ι ι ℂ} (hA : A ∈ unitaryGroup ι ℂ) :
    ∃ g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι, eucMatrix g = A :=
  ⟨toUnitary.symm ⟨A, hA⟩, by
    rw [← coe_toUnitary, MulEquiv.apply_symm_apply]⟩

section Basis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E)

/-- The matrix of a unitary transformation of `E` in an orthonormal basis `b`: the matrix of its
transport to `ℂ^ι` by the coordinate map of `b`. -/
noncomputable def basisMatrix (g : E ≃ₗᵢ[ℂ] E) : Matrix ι ι ℂ :=
  eucMatrix (b.repr.symm.trans (g.trans b.repr))

theorem basisMatrix_apply (g : E ≃ₗᵢ[ℂ] E) (i j : ι) : basisMatrix b g i j = b.repr (g (b j)) i := by
  rw [basisMatrix, eucMatrix_apply]
  simp

theorem basisMatrix_mul (g h : E ≃ₗᵢ[ℂ] E) :
    basisMatrix b (g * h) = basisMatrix b g * basisMatrix b h := by
  rw [basisMatrix, basisMatrix, basisMatrix, ← eucMatrix_mul]
  congr 1
  ext x : 1
  simp

theorem basisMatrix_injective : Function.Injective (basisMatrix b) := fun g h e => by
  have := eucMatrix_injective e
  ext x : 1
  simpa using congrArg (fun f => b.repr.symm (f (b.repr x))) this

end Basis

end UnitaryGroup
