/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Linear maps of finite order

Over an algebraically closed field of characteristic zero, a linear map of finite order on a
finite-dimensional space is diagonalizable. We record two consequences: such a map with a single
eigenvalue `c` is multiplication by `c` (`Module.End.apply_eq_smul_of_isOfFinOrder`), and the trace
of its `k`-th power is the sum of the `k`-th powers of its eigenvalues, counted with multiplicity,
which are roots of unity (`Module.End.exists_trace_pow_eq_sum`). Both are standard facts of linear
algebra.

The first is used for unitary transformations (`UnitaryGroup.eq_one_of_hasEigenvalue`) and in the
proof of Blichfeldt's theorem (`UnitaryGroup.blichfeldt`), the second for the Galois conjugates of
traces (`Module.End.norm_conj_trace_le`).
-/

@[expose] public section

open Module End Submodule Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear map of finite order on a finite-dimensional space over an algebraically closed field
of characteristic zero whose only eigenvalue is `c` is multiplication by `c`. -/
theorem apply_eq_smul_of_isOfFinOrder [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    {g : End K V} (hg : IsOfFinOrder g) {c : K} (h : ∀ μ, g.HasEigenvalue μ → μ = c) (v : V) :
    g v = c • v := by
  obtain ⟨m, hm, hgm⟩ := hg.exists_pow_eq_one
  have hss : g.IsSemisimple := by
    refine isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ m - C 1) ?_ (by simp [hgm])
    exact (separable_X_pow_sub_C (1 : K) (by exact_mod_cast hm.ne') one_ne_zero).squarefree
  have hle : ∀ μ, g.eigenspace μ ≤ g.eigenspace c := by
    intro μ
    by_cases hμ : g.HasEigenvalue μ
    · rw [h μ hμ]
    · rw [hasEigenvalue_iff, not_not] at hμ
      simp [hμ]
  have hv : v ∈ ⨆ μ, g.eigenspace μ := hss.iSup_eigenspace_eq_top ▸ mem_top
  exact mem_eigenspace_iff.mp (iSup_le hle hv)

theorem pow_apply_of_mem_eigenspace {g : End K V} {μ : K} {v : V} (hv : v ∈ g.eigenspace μ)
    (k : ℕ) : (g ^ k) v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, mem_eigenspace_iff.mp hv, smul_smul,
      pow_succ]

/-- **Traces of powers.** Let `g` be a linear map with `g ^ m = 1`, `m > 0`, on a
finite-dimensional space over an algebraically closed field of characteristic zero. There are
finitely many `m`-th roots of unity `μ` with multiplicities `n μ` such that
`trace (g ^ k) = ∑ n μ μ ^ k` for every `k`. -/
theorem exists_trace_pow_eq_sum [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    {g : End K V} {m : ℕ} (hm : 0 < m) (hg : g ^ m = 1) :
    ∃ (S : Finset K) (n : K → ℕ), (∀ μ ∈ S, μ ^ m = 1) ∧
      ∀ k : ℕ, LinearMap.trace K V (g ^ k) = ∑ μ ∈ S, (n μ : K) * μ ^ k := by
  classical
  have hss : g.IsSemisimple := by
    refine isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ m - C 1) ?_ (by simp [hg])
    exact (separable_X_pow_sub_C (1 : K) (by exact_mod_cast hm.ne') one_ne_zero).squarefree
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    g.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  have hfin : {μ | g.eigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep g.eigenspaces_iSupIndep
  refine ⟨hfin.toFinset, fun μ => finrank K (g.eigenspace μ), fun μ hμ => ?_, fun k => ?_⟩
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have h1 := pow_apply_of_mem_eigenspace hv m
    rw [hg, one_apply_eq_self] at h1
    by_contra h
    exact hv0 (by
      have : (1 - μ ^ m) • v = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr h1
      exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm h)))
  · have hmaps : ∀ μ, Set.MapsTo (g ^ k) (g.eigenspace μ) (g.eigenspace μ) := fun μ =>
      fun v hv => by
        simp only [SetLike.mem_coe] at hv ⊢
        rw [pow_apply_of_mem_eigenspace hv]; exact smul_mem _ _ hv
    rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin hmaps]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : (g ^ k).restrict (hmaps μ) = (μ ^ k) • LinearMap.id := by
      ext ⟨v, hv⟩
      simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        SetLike.val_smul]
      exact pow_apply_of_mem_eigenspace hv k
    rw [this, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

end Module.End
