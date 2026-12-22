/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Diagonalizing matrices of finite order

A complex matrix `g` with `g ^ m = 1` is a root of the squarefree polynomial `X ^ m - 1`, hence
semisimple, hence diagonalizable: `P⁻¹ g P` is diagonal for some invertible `P`
(`InvariantTheory.exists_conj_eq_diagonal`). Molien's formula uses this to compute the trace of
`g` on the polynomials of a given degree.
-/

@[expose] public section

open Matrix Module

namespace InvariantTheory

variable {n : ℕ}

/-- A complex matrix of finite order is conjugate to a diagonal matrix. -/
theorem exists_conj_eq_diagonal (g : GL (Fin n) ℂ) {m : ℕ} (hm : 0 < m) (hg : g ^ m = 1) :
    ∃ P : GL (Fin n) ℂ, ∃ μ : Fin n → ℂ,
      ((P⁻¹ * g * P : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = diagonal μ := by
  classical
  set f : End ℂ (Fin n → ℂ) := toLin' (g : Matrix (Fin n) (Fin n) ℂ)
  have hf : f.IsSemisimple := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ m - Polynomial.C 1)
      (Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast hm.ne') one_ne_zero).squarefree ?_
    have hfm : f ^ m = 1 := by
      simp only [f, ← toLin'_pow, ← Units.val_pow_eq_pow_val, hg, Units.val_one, toLin'_one]
      rfl
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, hfm, sub_self]
  have hint : DirectSum.IsInternal fun μ : ℂ => f.eigenspace μ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨f.eigenspaces_iSupIndep, hf.iSup_eigenspace_eq_top⟩
  let bb := hint.collectedBasis fun μ => Free.chooseBasis ℂ (f.eigenspace μ)
  have : Finite (Σ μ : ℂ, Free.ChooseBasisIndex ℂ (f.eigenspace μ)) := Module.Finite.finite_basis bb
  let _ : Fintype (Σ μ : ℂ, Free.ChooseBasisIndex ℂ (f.eigenspace μ)) := Fintype.ofFinite _
  have hcard : Fintype.card (Σ μ : ℂ, Free.ChooseBasisIndex ℂ (f.eigenspace μ)) = n := by
    rw [← finrank_eq_card_basis bb, finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  let b := bb.reindex e
  set μ : Fin n → ℂ := fun j => (e.symm j).1
  have hb : ∀ j, f (b j) = μ j • b j := fun j => by
    have := hint.collectedBasis_mem (fun μ => Free.chooseBasis ℂ (f.eigenspace μ)) (e.symm j)
    rw [End.mem_eigenspace_iff] at this
    simpa [b, bb, μ, hint.collectedBasis_coe] using this
  set std := Pi.basisFun ℂ (Fin n)
  let P : GL (Fin n) ℂ := ⟨std.toMatrix b, b.toMatrix std, std.toMatrix_mul_toMatrix_flip b,
    b.toMatrix_mul_toMatrix_flip std⟩
  refine ⟨P, μ, ?_⟩
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := b) (b' := std) (c := b)
    (c' := std) f
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at h
  simp only [Units.val_mul, P, Units.inv_mk]
  rw [h]
  ext i j
  rw [LinearMap.toMatrix_apply, hb, map_smul, b.repr_self, diagonal_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · rw [h1, mul_one]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

end InvariantTheory
