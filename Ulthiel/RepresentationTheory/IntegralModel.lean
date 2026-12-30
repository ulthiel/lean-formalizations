/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic

/-!
# Integral models over principal ideal domains

Let `ρ` be a representation of a monoid `G` on a finite-dimensional vector space `V` over a
field `L`, and let `O` be a subring of `L` which is a principal ideal domain. If `V` has a basis
in which the matrix entries of all `ρ g` have a common denominator over `O`, then `V` has a basis
in which they all lie in `O`.

The new basis is a basis over `O` of the `O`-span of the vectors `ρ g bᵢ`. This span is invariant
under `G` and lies in the free `O`-module spanned by the vectors `d⁻¹ bᵢ`, so it is free, of rank
`dim V`, over the principal ideal domain `O`. [LT, proof of Theorem 8.31] uses this argument for
the span of a root system.
-/

@[expose] public section

open Module

namespace Representation

variable {L G V : Type*} [Field L] [Monoid G] [AddCommGroup V] [Module L V]

/-- **A representation over a principal ideal domain.** Let `O` be a subring of the field `L`
which is a principal ideal domain, and let `ρ` be a representation of a monoid `G` on a
finite-dimensional `L`-vector space `V`. If `V` has a basis `B` and there is `d ≠ 0` such that
`d` times every matrix entry of every `ρ g` in `B` lies in `O`, then `V` has a basis in which
every `ρ g` has its matrix entries in `O`. The idea of the proof is that of
[LT, proof of Theorem 8.31]. -/
theorem exists_basis_toMatrix_mem_of_isPrincipalIdealRing (O : Subring L)
    [IsPrincipalIdealRing O] (ρ : Representation L G V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Basis ι L V) {d : L} (hd : d ≠ 0)
    (hB : ∀ g i j, d * LinearMap.toMatrix B B (ρ g) i j ∈ O) :
    ∃ C : Basis (Fin (finrank L V)) L V, ∀ g i j, LinearMap.toMatrix C C (ρ g) i j ∈ O := by
  -- The free `O`-module spanned by the vectors `d⁻¹ bᵢ`.
  have hli : LinearIndependent O (fun i => d⁻¹ • B i) :=
    ((B.linearIndependent.units_smul fun _ => (Units.mk0 d⁻¹ (inv_ne_zero hd))).restrict_scalars'
      O)
  let Λ := Submodule.span O (Set.range fun i => d⁻¹ • B i)
  let bΛ : Basis ι O Λ := Basis.span hli
  -- The `O`-span of the vectors `ρ g bᵢ`.
  let N := Submodule.span O {x | ∃ g i, x = ρ g (B i)}
  have hρB : ∀ g j, ρ g (B j) = ∑ i, (d * LinearMap.toMatrix B B (ρ g) i j) • (d⁻¹ • B i) := by
    intro g j
    conv_lhs => rw [← B.sum_repr (ρ g (B j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, LinearMap.toMatrix_apply]
    congr 1
    field_simp
  have hNΛ : N ≤ Λ := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨g, j, rfl⟩
    rw [hρB]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_of_tower_mem _ (⟨_, hB g i j⟩ : O)
      (Submodule.subset_span ⟨i, rfl⟩)
  -- `N` is free over the principal ideal domain `O`, of rank at most `card ι`.
  obtain ⟨n, c⟩ := Submodule.basisOfPidOfLE hNΛ bΛ
  have : Module.Finite O Λ := Module.Finite.of_basis bΛ
  have hnι : n ≤ Fintype.card ι := by
    have h := Submodule.finrank_mono hNΛ
    rwa [finrank_eq_card_basis c, finrank_eq_card_basis bΛ, Fintype.card_fin] at h
  let v : Fin n → V := fun k => c k
  have hNv : ∀ x : N, (x : V) = ∑ k, ((c.repr x k : O) : L) • v k := by
    intro x
    conv_lhs => rw [← c.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, v]
    rfl
  have hspan : ⊤ ≤ Submodule.span L (Set.range v) := by
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hBN : B i ∈ N := Submodule.subset_span ⟨1, i, by simp⟩
    rw [show B i = ((⟨B i, hBN⟩ : N) : V) from rfl, hNv]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hn : n = finrank L V := by
    refine le_antisymm (by rwa [← finrank_eq_card_basis B] at hnι) ?_
    have h := finrank_range_le_card (R := L) v
    rwa [Set.finrank, top_le_iff.mp hspan, finrank_top, Fintype.card_fin] at h
  subst hn
  let C := basisOfTopLeSpanOfCardEqFinrank v hspan (Fintype.card_fin _)
  have hCv : ∀ k, C k = v k := fun k => by
    simp [C, coe_basisOfTopLeSpanOfCardEqFinrank]
  -- `N` is invariant under `G`.
  have hNg : ∀ g, ∀ x ∈ N, ρ g x ∈ N := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, i, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * h, i, by rw [map_mul]; rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact N.smul_mem a hx
  refine ⟨C, fun g i j => ?_⟩
  let y : N := ⟨ρ g (v j), hNg g _ (c j).2⟩
  have hy : C.repr (ρ g (C j)) = fun k => ((c.repr y k : O) : L) := by
    rw [hCv, show ρ g (v j) = (y : V) from rfl, hNv]
    simp_rw [← hCv]
    exact C.repr_sum_self _
  rw [LinearMap.toMatrix_apply, hy]
  exact (c.repr y i).2

end Representation
