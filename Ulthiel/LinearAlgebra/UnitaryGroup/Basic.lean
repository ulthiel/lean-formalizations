/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.FiniteOrder
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Unitary transformations

Let `V` be a complex inner product space. A unitary transformation of `V` is an element of
`V ≃ₗᵢ[ℂ] V`; these form the unitary group `U(V)` of [LT]. We set up the passage to the
underlying linear maps and record basic facts about the eigenvalues of unitary transformations.
These facts are standard.

The Shephard–Todd classification (`ComplexReflectionGroup.shephardTodd_classification`) and the
Cohen classification (`SymplecticReflectionGroup.cohen_compact`) are stated for subgroups of
`V ≃ₗᵢ[ℂ] V`.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule

namespace UnitaryGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The linear map underlying a unitary transformation. -/
abbrev linMap (g : V ≃ₗᵢ[ℂ] V) : End ℂ V := g.toLinearEquiv.toLinearMap

/-- The linear maps underlying a set of unitary transformations. -/
def linMaps (G : Set (V ≃ₗᵢ[ℂ] V)) : Set (End ℂ V) := linMap '' G

@[simp] theorem linMap_apply (g : V ≃ₗᵢ[ℂ] V) (v : V) : linMap g v = g v := rfl

/-- `linMap` as a monoid homomorphism. -/
def linMapHom : (V ≃ₗᵢ[ℂ] V) →* End ℂ V where
  toFun := linMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `linMap` is multiplicative. -/
theorem linMap_mul (g h : V ≃ₗᵢ[ℂ] V) : linMap (g * h) = linMap g ∘ₗ linMap h := rfl

/-- The image of a subspace under a product. -/
theorem map_linMap_mul (U : Submodule ℂ V) (g h : V ≃ₗᵢ[ℂ] V) :
    U.map (linMap (g * h)) = (U.map (linMap h)).map (linMap g) := by
  rw [linMap_mul, Submodule.map_comp]

/-- Conjugate linear maps have the same eigenvalues. -/
theorem hasEigenvalue_conj (g s : V ≃ₗᵢ[ℂ] V) {μ : ℂ} (h : (linMap s).HasEigenvalue μ) :
    (linMap (g * s * g⁻¹)).HasEigenvalue μ := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  refine hasEigenvalue_of_hasEigenvector (x := g v) ⟨?_, by simpa using hv.2⟩
  have := mem_eigenspace_iff.mp hv.1
  rw [mem_eigenspace_iff]
  simp only [linMap_apply] at this ⊢
  simp [LinearIsometryEquiv.coe_inv, this]

theorem hasEigenvalue_conj_iff (g s : V ≃ₗᵢ[ℂ] V) {μ : ℂ} :
    (linMap (g * s * g⁻¹)).HasEigenvalue μ ↔ (linMap s).HasEigenvalue μ := by
  refine ⟨fun h => ?_, hasEigenvalue_conj g s⟩
  have := hasEigenvalue_conj g⁻¹ _ h
  simpa [mul_assoc] using this

/-- An eigenvalue of a unitary transformation has absolute value `1`. -/
theorem norm_eq_one_of_hasEigenvalue (s : V ≃ₗᵢ[ℂ] V) {μ : ℂ} (h : (linMap s).HasEigenvalue μ) :
    ‖μ‖ = 1 := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have e := congrArg norm (mem_eigenspace_iff.mp hv.1)
  simp only [linMap_apply, LinearIsometryEquiv.norm_map, norm_smul] at e
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.2
  field_simp at e
  linarith

/-- If `u x = c x` for all `x`, then `c` is the only eigenvalue of `u`. -/
theorem eq_of_hasEigenvalue_of_apply_eq_smul {u : V ≃ₗᵢ[ℂ] V} {c ν : ℂ} (hu : ∀ x, u x = c • x)
    (hν : (linMap u).HasEigenvalue ν) : ν = c := by
  obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
  have e := mem_eigenspace_iff.mp hx.1
  rw [linMap_apply, hu] at e
  have : (c - ν) • x = 0 := by rw [sub_smul, e, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hx.2)).symm

/-- A unitary transformation of finite order whose only eigenvalue is `1` is the identity. -/
theorem eq_one_of_hasEigenvalue [FiniteDimensional ℂ V] {u : V ≃ₗᵢ[ℂ] V} (hu : IsOfFinOrder u)
    (h : ∀ ν, (linMap u).HasEigenvalue ν → ν = 1) : u = 1 := by
  ext x
  have := apply_eq_smul_of_isOfFinOrder (g := linMap u) (linMapHom.isOfFinOrder hu) h x
  simpa using this

/-- The eigenvalues of `u ^ j`, `j > 0`, are the `j`-th powers of the eigenvalues of `u`. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_pow [FiniteDimensional ℂ V] (u : V ≃ₗᵢ[ℂ] V) {j : ℕ} (hj : 0 < j) {ν : ℂ}
    (hν : (linMap (u ^ j)).HasEigenvalue ν) : ∃ ρ, (linMap u).HasEigenvalue ρ ∧ ρ ^ j = ν := by
  rw [show linMap (u ^ j) = linMap u ^ j from map_pow linMapHom u j,
    hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_pos _ hj] at hν
  obtain ⟨ρ, hρ, rfl⟩ := hν
  exact ⟨ρ, hasEigenvalue_iff_mem_spectrum.mpr hρ, rfl⟩

/-- Every eigenvalue `ρ` of `u` satisfies `ρ ^ orderOf u = 1`. -/
theorem pow_orderOf_eq_one_of_hasEigenvalue (u : V ≃ₗᵢ[ℂ] V) {ρ : ℂ}
    (hρ : (linMap u).HasEigenvalue ρ) : ρ ^ orderOf u = 1 := by
  have := hρ.pow (orderOf u)
  rw [← show linMap (u ^ orderOf u) = linMap u ^ orderOf u from map_pow linMapHom u _,
    pow_orderOf_eq_one] at this
  exact eq_of_hasEigenvalue_of_apply_eq_smul (fun x => by simp) this

end UnitaryGroup
