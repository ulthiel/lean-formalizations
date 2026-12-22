/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.InvariantTheory.Basic
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Invariants determine the group

Invariant polynomials separate the orbits of a finite group. Consequently, if `K₀ ≤ K` are finite
subgroups of `GL_n(ℂ)` and every `K₀`-invariant polynomial is `K`-invariant, then `K = K₀`
(`InvariantTheory.le_of_invariants_le`). In [LT, proof of Theorem 9.44] this is deduced from
[LT, Theorem 4.19]; we give the direct argument: for `k ∈ K \ K₀` and a point `x` with
`k⁻¹ x ∉ K₀ x`, a product `∏_{h ∈ K₀} h P` with a suitable linear `P` is `K₀`-invariant but takes
different values at `x` and `k⁻¹ x`.

## References

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Cambridge University Press,
  2009, Theorem 3.5, proof of Theorem 9.44.
-/

@[expose] public section

open MvPolynomial Matrix

namespace InvariantTheory

variable {n : ℕ}

theorem eval_subst (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    eval x (subst A P) = eval (A *ᵥ x) P := by
  change aeval x (subst A P) = aeval (A *ᵥ x) P
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  simp [subst_X, mulVec, dotProduct]

theorem eval_act (g : GL (Fin n) ℂ) (x : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    eval x (act g P) = eval ((g⁻¹ : GL (Fin n) ℂ) *ᵥ x) P :=
  eval_subst _ _ _

/-- The linear functional `φ ↦ φ ⬝ᵥ u`. -/
def dotL (u : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := φ ⬝ᵥ u
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

/-- A finite family of proper subspaces of `ℂⁿ` does not cover `ℂⁿ`. -/
theorem exists_notMem_of_ne_top {ι : Type*} [Fintype ι] (W : ι → Submodule ℂ (Fin n → ℂ))
    (hW : ∀ i, W i ≠ ⊤) : ∃ x, ∀ i, x ∉ W i := by
  classical
  have h := Subspace.biUnion_ne_univ_of_top_notMem (s := Finset.univ.image W) (by simpa using hW)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp h
  refine ⟨x, fun i hi => hx ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iUnion]
  exact ⟨W i, ⟨i, rfl⟩, hi⟩

/-- **Invariants determine the group.** If `K₀ ≤ K` are finite groups such that every
`K₀`-invariant polynomial is `K`-invariant, then `K ≤ K₀`. -/
theorem le_of_invariants_le {K K₀ : Subgroup (GL (Fin n) ℂ)} [Fintype K₀]
    (hle : invariants K₀ ≤ invariants K) : K ≤ K₀ := by
  classical
  intro k hk
  by_contra hk0
  -- A point `x` with `k⁻¹ x ≠ h⁻¹ x` for all `h ∈ K₀`.
  let kinv : Matrix (Fin n) (Fin n) ℂ := ((k⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  let hinv : K₀ → Matrix (Fin n) (Fin n) ℂ := fun h =>
    (((h : GL (Fin n) ℂ))⁻¹ : GL (Fin n) ℂ)
  have hne : ∀ h : K₀, kinv - hinv h ≠ 0 := by
    intro h h0
    apply hk0
    have : k⁻¹ = (h : GL (Fin n) ℂ)⁻¹ := Units.ext (sub_eq_zero.mp h0)
    rw [inv_inj.mp this]
    exact h.2
  obtain ⟨x, hx⟩ := exists_notMem_of_ne_top (fun h => LinearMap.ker (toLin' (kinv - hinv h)))
    (fun h htop => hne h (toLin'.map_eq_zero_iff.mp (LinearMap.ker_eq_top.mp htop)))
  set z := kinv *ᵥ x
  have hz : ∀ h : K₀, hinv h *ᵥ x - z ≠ 0 := fun h h0 => by
    apply hx h
    rw [LinearMap.mem_ker, toLin'_apply, sub_mulVec, sub_eq_zero]
    exact (sub_eq_zero.mp h0).symm
  -- A linear form `φ` separating `z` from the points `h⁻¹ x`.
  obtain ⟨φ, hφ⟩ := exists_notMem_of_ne_top (fun h => LinearMap.ker (dotL (hinv h *ᵥ x - z)))
    (fun h htop => by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (hz h)
      have : Pi.single i 1 ∈ LinearMap.ker (dotL (hinv h *ᵥ x - z)) := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at this
      exact hi (by simpa [dotL, single_dotProduct] using this))
  -- The `K₀`-invariant polynomial `F = ∏_h h P` with `P = φ - φ(z)`.
  set P : MvPolynomial (Fin n) ℂ := ∑ j, φ j • X j - C (φ ⬝ᵥ z)
  have hPeval : ∀ y, eval y P = φ ⬝ᵥ y - φ ⬝ᵥ z := fun y => by
    simp [P, dotProduct]
  set F : MvPolynomial (Fin n) ℂ := ∏ h : K₀, act (h : GL (Fin n) ℂ) P
  have hF : F ∈ invariants K₀ := fun g hg => by
    simp only [F, map_prod, ← AlgEquiv.mul_apply, ← map_mul]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, hg⟩ : K₀)) _ _ fun h => rfl
  have hFk := hle hF k hk
  have h1 : eval x F ≠ 0 := by
    simp only [F, map_prod, eval_act, hPeval]
    refine Finset.prod_ne_zero_iff.mpr fun h _ => ?_
    rw [sub_ne_zero, ← sub_ne_zero, ← dotProduct_sub]
    exact hφ h
  have h2 : eval x (act k F) = 0 := by
    simp only [F, map_prod, eval_act, hPeval]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    simp [z, kinv]
  exact h1 (hFk ▸ h2)

end InvariantTheory
