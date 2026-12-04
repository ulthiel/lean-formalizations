module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Linear maps of finite order

Over an algebraically closed field of characteristic zero, a linear map of finite order on a
finite-dimensional space is diagonalizable. We record the consequence that such a map with a
single eigenvalue `c` is multiplication by `c`.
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

end Module.End
