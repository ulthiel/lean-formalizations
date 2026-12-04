module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Irreducible sets of linear maps

A set `S` of linear maps of a vector space `V` acts *irreducibly* if `0` and `V` are the only
subspaces invariant under every element of `S` [LT, §1.4]. Over an algebraically closed field,
a linear map of a nonzero finite-dimensional space commuting with an irreducible set is a scalar
(Schur's lemma, [LT, Theorem 1.25]).

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A set `S` of linear maps acts *irreducibly* on `V` if `0` and `V` are the only subspaces
invariant under every element of `S` [LT, §1.4]. -/
def IsIrreducible (S : Set (End K V)) : Prop :=
  ∀ E : Submodule K V, (∀ g ∈ S, E.map g ≤ E) → E = ⊥ ∨ E = ⊤

/-- **Schur's lemma** [LT, Theorem 1.25]. A linear map of a nonzero finite-dimensional space
over an algebraically closed field which commutes with an irreducible set of linear maps is a
scalar. -/
theorem exists_eq_smul_of_isIrreducible [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    {S : Set (End K V)} (hS : IsIrreducible S) {f : End K V} (hf : ∀ g ∈ S, Commute f g) :
    ∃ c : K, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  have hinv : ∀ g ∈ S, (f.eigenspace c).map g ≤ f.eigenspace c := by
    rintro g hg _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_eigenspace_iff] at hx
    rw [mem_eigenspace_iff, ← mul_apply_eq_comp, (hf g hg).eq, mul_apply_eq_comp, hx,
      map_smul]
  refine ⟨c, fun v => ?_⟩
  rcases hS (f.eigenspace c) hinv with h | h
  · exact absurd h (hasEigenvalue_iff.mp hc)
  · exact mem_eigenspace_iff.mp (h ▸ Submodule.mem_top : v ∈ f.eigenspace c)

end Module.End
