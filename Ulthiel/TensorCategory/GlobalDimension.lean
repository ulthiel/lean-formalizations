/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Induction
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The dimension of a fusion category in characteristic zero

Let `C` be a pivotal fusion category over a field `k` of characteristic zero. Then
`dim(C) = ∑ dim(X_i) dim(X_i*)` is nonzero (`globalDim_ne_zero`), so the results on the center
apply without further assumptions (`isWeakFusion_center_of_charZero`).

The proof is the one of [EGNO, Theorem 7.21.12] in the pivotal case. The vector `d` of dimensions
of the simple objects is an eigenvector of the fusion matrix `N_X` with eigenvalue `dim(X)`, and
`N_{X*}` is the transpose of `N_X`. The dimensions are algebraic integers, so they lie in the
algebraic closure of `ℚ` in `k`, which embeds into `ℂ`. There `d ≠ 0` is an eigenvector of the
positive semidefinite matrix `N_X N_Xᵗ` with eigenvalue `dim(X) dim(X*)`, which is therefore a
positive real number (`squaredNorm_pos`). Hence `dim(C)` is a sum of positive real numbers under
every embedding into `ℂ`.

## Comparison with the literature

[EGNO, Theorem 7.21.12] is stated for an algebraically closed field of characteristic zero and all
fusion categories; it reduces to the pivotal case via the pivotalization. Here `C` is pivotal and
split, and `k` is any field of characteristic zero. Unlike EGNO, we do not need to realize `C` over
a subfield of `ℂ`: it suffices to embed the dimensions, which are algebraic.

## References

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Module

universe w v u

namespace TensorCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFusion k C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The fusion matrix of `X`: the multiplicity of `X_l` in `X ⊗ X_j`. -/
noncomputable def fusionMatrix (X : C) : Matrix (SimpleClass C) (SimpleClass C) ℕ :=
  fun j l => mult k (X ⊗ j.rep) l

/-- The vector of dimensions is an eigenvector of each fusion matrix. -/
theorem fusionMatrix_eigen (X : C) (j : SimpleClass C) :
    ∑ l, (fusionMatrix k X j l : k) * dim k C l.rep = dim k C X * dim k C j.rep := by
  rw [← dim_tensor, dim_eq_sum]
  rfl

omit [PivotalCategory C] in
/-- The fusion matrix of the dual is the transpose. -/
theorem fusionMatrix_dual (X : C) (j l : SimpleClass C) :
    fusionMatrix k Xᘁ j l = fusionMatrix k X l j := by
  simp only [fusionMatrix, mult]
  rw [finrank_hom_comm, (tensorLeftHomLinearEquiv k j.rep X Xᘁ l.rep).finrank_eq]

section LinearAlgebra

open Matrix ComplexOrder

/-- If `v ≠ 0` is an eigenvector of a matrix `A` with natural entries for `a` and of `Aᵗ` for `b`,
then `a * b` is a non-negative real number, as in the proof of [EGNO, Theorem 7.21.12]. -/
theorem nonneg_of_eigen {ι : Type*} [Fintype ι] (A : Matrix ι ι ℕ) {v : ι → ℂ} (hv : v ≠ 0)
    {a b : ℂ} (ha : A.map (Nat.cast : ℕ → ℂ) *ᵥ v = a • v)
    (hb : (A.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ v = b • v) : 0 ≤ a * b := by
  set B := A.map (Nat.cast : ℕ → ℂ)
  have hBH : Bᴴ = Bᵀ := by
    ext i j
    simp [B, conjTranspose_apply]
  have hM : (B * Bᴴ) *ᵥ v = (a * b) • v := by
    rw [← mulVec_mulVec, hBH, hb, mulVec_smul, ha, smul_smul, mul_comm b]
  have h0 := (posSemidef_self_mul_conjTranspose B).dotProduct_mulVec_nonneg v
  rw [hM, dotProduct_smul, smul_eq_mul] at h0
  have hr : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hv
  generalize a * b = z at h0 ⊢
  generalize star v ⬝ᵥ v = r at h0 hr
  obtain ⟨hre, him⟩ := Complex.le_def.1 h0
  obtain ⟨hre', him'⟩ := Complex.lt_def.1 hr
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im] at hre him hre' him'
  rw [← him'] at hre him
  simp only [mul_zero, sub_zero, zero_add] at hre him
  refine Complex.le_def.2 ⟨?_, ?_⟩
  · exact nonneg_of_mul_nonneg_left hre hre'
  · rcases mul_eq_zero.1 him.symm with h | h
    · exact h.symm
    · exact absurd h hre'.ne'

end LinearAlgebra

section CharZero

open Matrix ComplexOrder

variable [CharZero k]

/-- The dimension of an object as an element of the algebraic closure of `ℚ` in `k`. -/
noncomputable def dimAlg (X : C) : algebraicClosure ℚ k :=
  ⟨dim k C X, mem_algebraicClosure_iff'.2 (isIntegral_dim k X).tower_top⟩

@[simp] theorem coe_dimAlg (X : C) : (dimAlg k X : k) = dim k C X := rfl

/-- The eigenvector equation for the dimensions in the algebraic closure of `ℚ` in `k`. -/
theorem dimAlg_eigen (X : C) (j : SimpleClass C) :
    ∑ l, (fusionMatrix k X j l : algebraicClosure ℚ k) * dimAlg k l.rep = dimAlg k X * dimAlg k j.rep := by
  apply Subtype.ext
  push_cast
  exact fusionMatrix_eigen k X j

/-- Under every embedding into `ℂ`, the squared norm `dim(X) dim(X*)` of a simple object is a
positive real number [EGNO, Theorem 7.21.12]. -/
theorem squaredNorm_pos (σ : algebraicClosure ℚ k →+* ℂ) (X : C) [Simple X] :
    0 < σ (dimAlg k X * dimAlg k Xᘁ) := by
  have : Simple (𝟙_ C) := IsWeakFusion.simple_unit (k := k)
  let v : SimpleClass C → ℂ := fun j => σ (dimAlg k j.rep)
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrFun h (SimpleClass.mk (𝟙_ C))
    have h2 : dimAlg k (SimpleClass.mk (𝟙_ C)).rep = 1 :=
      Subtype.ext (by
        rw [coe_dimAlg, dim_of_iso k (SimpleClass.repIso (𝟙_ C)), dim_unit]; rfl)
    simp only [v, h2, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have heig (Y : C) : (fusionMatrix k Y).map (Nat.cast : ℕ → ℂ) *ᵥ v = σ (dimAlg k Y) • v := by
    funext j
    have := congrArg σ (dimAlg_eigen k Y j)
    simp only [map_sum, map_mul, map_natCast] at this
    simpa [mulVec, dotProduct, v] using this
  have ha := heig X
  have hb : ((fusionMatrix k X).map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ v = σ (dimAlg k Xᘁ) • v := by
    rw [← heig Xᘁ]
    congr 1
    ext j l
    simp [fusionMatrix_dual]
  have h0 := nonneg_of_eigen (fusionMatrix k X) hv ha hb
  rw [map_mul]
  refine lt_of_le_of_ne h0 (Ne.symm ?_)
  rw [← map_mul]
  refine (map_ne_zero σ).2 (mul_ne_zero ?_ ?_)
  · exact fun h => dim_ne_zero k X (congrArg Subtype.val h)
  · exact fun h => dim_ne_zero k Xᘁ (congrArg Subtype.val h)

/-- In characteristic zero, the dimension of a pivotal fusion category is nonzero
[EGNO, Theorem 7.21.12], [MT, Section 2.5]. -/
theorem globalDim_ne_zero : Center.globalDim (k := k) (C := C) ≠ 0 := by
  have : Simple (𝟙_ C) := IsWeakFusion.simple_unit (k := k)
  let σ : algebraicClosure ℚ k →+* ℂ := (IsAlgClosed.lift : algebraicClosure ℚ k →ₐ[ℚ] ℂ)
  intro h
  have h1 : ∑ i : SimpleClass C, dimAlg k i.rep * dimAlg k i.repᘁ = 0 := by
    apply Subtype.ext
    push_cast
    exact h
  have h2 := congrArg σ h1
  rw [map_sum, map_zero] at h2
  have h3 : 0 < ∑ i : SimpleClass C, σ (dimAlg k i.rep * dimAlg k i.repᘁ) :=
    Finset.sum_pos (fun i _ => squaredNorm_pos k σ i.rep) ⟨SimpleClass.mk (𝟙_ C), Finset.mem_univ _⟩
  exact h3.ne' h2

/-- In characteristic zero, the center of a pivotal fusion category is a weak fusion category. -/
theorem isWeakFusion_center_of_charZero : IsWeakFusion k (CategoryTheory.Center C) :=
  Induction.isWeakFusion_center k (globalDim_ne_zero k)

end CharZero

end TensorCategory
