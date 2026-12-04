module

public import Ulthiel.LinearAlgebra.UnitaryGroup.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The groups `G(m, p, n)`

Let `V` be a complex inner product space with orthonormal basis `b = (bᵢ)_{i ∈ ι}`, and let
`p ∣ m`. The group `G(m, p, n)`, `n = |ι|`, consists of the unitary transformations `g` with
`g bᵢ = θᵢ b_{σ i}` for a permutation `σ` of `ι` and `m`-th roots of unity `θᵢ` with
`(∏ θᵢ)^{m/p} = 1` [LT, Definition 2.6]. It is the semidirect product of the group
`A(m, p, n)` of diagonal matrices with these entries by the symmetric group `Sym(n)`, in its
standard monomial representation with respect to `b`.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι]

/-- If a unitary transformation maps `b i` to `θ • w`, then `θ ≠ 0`. -/
theorem ne_zero_of_apply_basis_eq (b : OrthonormalBasis ι ℂ V) {g : V ≃ₗᵢ[ℂ] V} {i : ι}
    {θ : ℂ} {w : V} (h : g (b i) = θ • w) : θ ≠ 0 := by
  rintro rfl
  rw [zero_smul, LinearIsometryEquiv.map_eq_zero_iff] at h
  exact b.orthonormal.ne_zero i h

/-- The group `G(m, p, n)` with respect to the orthonormal basis `b` [LT, Definition 2.6]: the
unitary transformations `g` such that `g (b i) = θ i • b (σ i)` for a permutation `σ` and
`m`-th roots of unity `θ i` with `(∏ θ i) ^ (m / p) = 1`. -/
def monomialGroup (b : OrthonormalBasis ι ℂ V) (m p : ℕ) : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | ∃ σ : Equiv.Perm ι, ∃ θ : ι → ℂ, (∀ i, θ i ^ m = 1) ∧
    (∏ i, θ i) ^ (m / p) = 1 ∧ ∀ i, g (b i) = θ i • b (σ i)}
  one_mem' := ⟨1, fun _ => 1, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro g h ⟨σ, θ, hθ, hprod, hg⟩ ⟨τ, φ, hφ, hprod', hh⟩
    refine ⟨σ * τ, fun i => φ i * θ (τ i), fun i => by rw [mul_pow, hφ, hθ, one_mul], ?_,
      fun i => ?_⟩
    · rw [Finset.prod_mul_distrib, Equiv.prod_comp τ θ, mul_pow, hprod, hprod', one_mul]
    · rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, map_smul, hg, smul_smul]
      rfl
  inv_mem' := by
    rintro g ⟨σ, θ, hθ, hprod, hg⟩
    refine ⟨σ⁻¹, fun i => (θ (σ⁻¹ i))⁻¹, fun i => by rw [inv_pow, hθ, inv_one], ?_, fun i => ?_⟩
    · rw [Finset.prod_inv_distrib, Equiv.prod_comp σ⁻¹ θ, inv_pow, hprod, inv_one]
    · have h := hg (σ⁻¹ i)
      have h0 := ne_zero_of_apply_basis_eq b h
      rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h
      have := congrArg g.symm h
      rw [LinearIsometryEquiv.symm_apply_apply, map_smul] at this
      rw [LinearIsometryEquiv.coe_inv, this, smul_smul, inv_mul_cancel₀ h0, one_smul]

theorem mem_monomialGroup {b : OrthonormalBasis ι ℂ V} {m p : ℕ} {g : V ≃ₗᵢ[ℂ] V} :
    g ∈ monomialGroup b m p ↔ ∃ σ : Equiv.Perm ι, ∃ θ : ι → ℂ, (∀ i, θ i ^ m = 1) ∧
      (∏ i, θ i) ^ (m / p) = 1 ∧ ∀ i, g (b i) = θ i • b (σ i) :=
  Iff.rfl

/-- `G(m, p, n)` does not depend on the indexing of the basis. -/
theorem monomialGroup_reindex {ι' : Type*} [Fintype ι'] (b : OrthonormalBasis ι ℂ V)
    (e : ι ≃ ι') (m p : ℕ) : monomialGroup (b.reindex e) m p = monomialGroup b m p := by
  ext g
  simp only [mem_monomialGroup, OrthonormalBasis.reindex_apply]
  constructor
  · rintro ⟨σ, θ, hθ, hprod, hg⟩
    refine ⟨e.permCongr.symm σ, θ ∘ e, fun i => hθ _, ?_, fun i => ?_⟩
    · rwa [Function.comp_def, Equiv.prod_comp e θ]
    · have := hg (e i)
      simp only [Equiv.symm_apply_apply] at this
      rw [this]
      simp
  · rintro ⟨σ, θ, hθ, hprod, hg⟩
    refine ⟨e.permCongr σ, θ ∘ e.symm, fun i => hθ _, ?_, fun i => ?_⟩
    · rwa [Function.comp_def, Equiv.prod_comp e.symm θ]
    · rw [hg]
      simp [Equiv.permCongr_apply]

end ComplexReflectionGroup
