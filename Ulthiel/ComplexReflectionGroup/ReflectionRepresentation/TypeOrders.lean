/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.LineGroupOrder

/-!
# The orders of the primitive reflection groups

We compute the orders of the groups of the primitive types of the Shephard–Todd classification.

## The groups of type `A`

Let `b₀, …, bₙ` be a simplex. The group `W(A_n)` permutes the vectors `bᵢ`
(`ComplexReflectionGroup.exists_apply_eq_of_mem_aGroup`), and this gives an isomorphism of
`W(A_n)` with the symmetric group `S_{n+1}`: an element is determined by its action on the span of
the simplex and fixes its orthogonal complement, and the reflection in `b_i - b_j` acts as the
transposition of `i` and `j`. Hence `|W(A_n)| = (n + 1)!` (`ComplexReflectionGroup.card_aGroup`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Type `A` -/

section A

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → V}

omit [Fintype ι] [DecidableEq ι] in
/-- `W(A_n)` fixes the orthogonal complement of the span of the simplex. -/
theorem apply_eq_self_of_mem_aGroup {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ lineReflectionGroup (dLines b 1))
    {x : V} (hx : x ∈ (span ℂ (Set.range b))ᗮ) : g x = x := by
  have hgen : ∀ ℓ ∈ dLines b 1, lineReflection ℓ x = x := by
    rintro ℓ ⟨i, j, -, ζ, hζ, rfl⟩
    have hle : ℂ ∙ (b i - ζ • b j) ≤ span ℂ (Set.range b) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact sub_mem (subset_span ⟨i, rfl⟩) (smul_mem _ _ (subset_span ⟨j, rfl⟩))
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.orthogonal_le hle hx)
  induction hg using Subgroup.closure_induction'' with
  | mem g hg => obtain ⟨ℓ, hℓ, rfl⟩ := hg; exact hgen ℓ hℓ
  | inv_mem g hg => obtain ⟨ℓ, hℓ, rfl⟩ := hg; rw [lineReflection_inv]; exact hgen ℓ hℓ
  | one => rfl
  | mul g h _ _ hg hh => rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, hg]

omit [FiniteDimensional ℂ V] in
theorem IsSimplex.injective [Nontrivial ι] (hb : IsSimplex b) : Function.Injective b := by
  intro i j h
  by_contra hij
  have := hb.inner_self_sub hij
  rw [h, sub_self, inner_zero_left] at this
  norm_num at this

/-- **The order of `W(A_n)`** is `(n + 1)!`. -/
theorem card_aGroup [Nontrivial ι] (hb : IsSimplex b) :
    Nat.card (lineReflectionGroup (dLines b 1)) = (Fintype.card ι).factorial := by
  set W := lineReflectionGroup (dLines b 1)
  have hinj := hb.injective
  -- Each element of `W` permutes the simplex.
  have hex := fun g : W => exists_apply_eq_of_mem_aGroup hb g.2
  choose f hf using hex
  have huniq : ∀ (g : W) (σ : Equiv.Perm ι), (∀ k, (g : V ≃ₗᵢ[ℂ] V) (b k) = b (σ k)) →
      ∀ k, f g k = σ k := fun g σ h k => hinj ((hf g k).symm.trans (h k))
  have hbij : ∀ g : W, Function.Bijective (f g) := fun g =>
    Finite.injective_iff_bijective.mp fun i j h =>
      hinj ((g : V ≃ₗᵢ[ℂ] V).injective (by rw [hf, hf, h]))
  let φ : W →* Equiv.Perm ι :=
    { toFun := fun g => Equiv.ofBijective (f g) (hbij g)
      map_one' := Equiv.ext fun k => huniq 1 1 (fun k => rfl) k
      map_mul' := fun g h => Equiv.ext fun k => huniq (g * h) (Equiv.ofBijective (f g) (hbij g) *
        Equiv.ofBijective (f h) (hbij h)) (fun k => by
          change (g : V ≃ₗᵢ[ℂ] V) ((h : V ≃ₗᵢ[ℂ] V) (b k)) = _
          rw [hf h k, hf g]; rfl) k }
  have hφ : ∀ (g : W) k, (g : V ≃ₗᵢ[ℂ] V) (b k) = b (φ g k) := fun g k => hf g k
  -- `φ` is injective.
  have hφinj : Function.Injective φ := by
    intro g h hgh
    apply Subtype.ext
    set K := span ℂ (Set.range b)
    have hK : ∀ x ∈ K, (g : V ≃ₗᵢ[ℂ] V) x = (h : V ≃ₗᵢ[ℂ] V) x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; rw [hφ, hφ, hgh]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, map_smul, hx]
    ext x
    have hdec : x = K.starProjection x + (x - K.starProjection x) := by abel
    rw [hdec, map_add, map_add, hK _ (K.starProjection_apply_mem x),
      apply_eq_self_of_mem_aGroup g.2 (K.sub_starProjection_mem_orthogonal x),
      apply_eq_self_of_mem_aGroup h.2 (K.sub_starProjection_mem_orthogonal x)]
  -- `φ` is surjective: its image contains the transpositions.
  have hφsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro σ ⟨i, j, hij, rfl⟩
    have hmem : lineReflection (ℂ ∙ (b i - b j)) ∈ W :=
      Subgroup.subset_closure ⟨_, ⟨i, j, hij, 1, one_pow _, by rw [one_smul]⟩, rfl⟩
    refine ⟨⟨_, hmem⟩, Equiv.ext fun k => ?_⟩
    exact huniq ⟨_, hmem⟩ (Equiv.swap i j) (fun k => hb.lineReflection_apply hij k) k
  rw [Nat.card_congr (MulEquiv.ofBijective φ ⟨hφinj, hφsurj⟩).toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card]

end A

end ComplexReflectionGroup
