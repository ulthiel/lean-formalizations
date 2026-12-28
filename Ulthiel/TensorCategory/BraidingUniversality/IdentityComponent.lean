/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.BraidingUniversality.Closure
public import Ulthiel.LinearAlgebra.UnitaryGroup.IdentityComponent

/-!
# The identity component

For every simple object `T` we consider the space `V(T, n) = Hom(T, X^{⊗ n})`. An endomorphism of `X^{⊗ n}` acts
on `V(T, n)` by composition. `SUnitary P` is the set of unitary endomorphisms of `P` which act with determinant
one on all spaces `Hom(T, P)`, for simple `T`; in a basis given by representatives of the simple objects it is the
product of the special unitary groups `SU(V(T, n))` (`SUnitary_eq`). We show that the identity component of
`braidClosure X n` can be computed in coordinates (`connectedComponentIn_braidClosure_eq_specialUnitary`), as
needed for [Thi26, Theorem 1.2].

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCategory

universe v u

namespace TensorCategory.BraidingUniversality

open UnitaryGroup

set_option linter.unusedSectionVars false

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]

/-- The unitary endomorphisms of `P` which act with determinant one on the spaces `Hom(T, P)` for all
simple objects `T`. -/
def SUnitary [Dagger C] (P : C) : Set (P ⟶ P) :=
  {u | u ≫ dag u = 𝟙 P ∧ dag u ≫ u = 𝟙 P ∧
    ∀ T : C, Simple T → LinearMap.det (Linear.rightComp ℂ T u) = 1}

theorem det_rightComp_of_iso {S T P : C} (e : S ≅ T) (u : P ⟶ P) :
    LinearMap.det (Linear.rightComp ℂ S u) = LinearMap.det (Linear.rightComp ℂ T u) := by
  let E : (S ⟶ P) ≃ₗ[ℂ] (T ⟶ P) :=
    { toFun := fun f => e.inv ≫ f
      map_add' := by simp
      map_smul' := by simp
      invFun := fun f => e.hom ≫ f
      left_inv := fun f => by simp
      right_inv := fun f => by simp }
  rw [← LinearMap.det_conj (Linear.rightComp ℂ S u) E]
  congr 1
  ext f
  change e.inv ≫ ((e.hom ≫ f) ≫ u) = f ≫ u
  simp

theorem SUnitary_eq [Dagger C] {ι : Type} (𝒮 : SimpleFamily C ι) (P : C) :
    SUnitary P = specialUnitary 𝒮 P := by
  ext u
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h T => h _ (𝒮.simple T), fun h T hT => ?_⟩)
  obtain ⟨R, ⟨e⟩⟩ := 𝒮.exhaust T hT
  rw [det_rightComp_of_iso e]
  exact h R

/-- A split category with finitely many simple objects has a finite family of representatives. -/
theorem exists_simpleFamily [IsSplit ℂ C] [HasFinitelyManySimples C] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Nonempty (SimpleFamily C ι) := by
  classical
  obtain ⟨n, S, hS⟩ := HasFinitelyManySimples.exists_simples (C := C)
  let ι := {i : Fin n // Simple (S i) ∧ ∀ j, j < i → IsEmpty (S j ≅ S i)}
  refine ⟨ι, inferInstance, inferInstance, ⟨{
    S := fun i => S i.1
    simple := fun i => i.2.1
    scalar := fun i => by
      have := i.2.1
      exact IsSplit.isScalar (S i.1)
    disjoint := fun i j hij f => by
      have := i.2.1
      have := j.2.1
      by_contra hf
      have := isIso_of_hom_simple hf
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact (j.2.2 _ h).false (asIso f)
      · exact hij (Subtype.ext h)
      · exact (i.2.2 _ h).false (asIso f).symm
    exhaust := fun Y hY => by
      have hex : ∃ i, Nonempty (Y ≅ S i) := hS Y hY
      let p : Fin n → Prop := fun i => Nonempty (Y ≅ S i)
      obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {i | p i} hex
      obtain ⟨e⟩ := hi
      refine ⟨⟨i, ?_, fun j hj => ⟨fun f => hmin j ⟨e ≪≫ f.symm⟩ hj⟩⟩, ⟨e⟩⟩
      exact Simple.of_iso e.symm }⟩⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] [Dagger C] [UnitaryMonoidal C] [UnitaryBraided C]

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝒮 : SimpleFamily C ι} {X : C} {k : ι → Type}
  [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)] (g : Branching 𝒮 X) (B : ONB 𝒮 (rp X (𝟙_ C) 4) k)

/-- The identity component can be determined in coordinates. -/
theorem connectedComponentIn_braidClosure_eq_specialUnitary (n : ℕ)
    (h : connectedComponentIn ((tower g B).G n).carrier 1 = SUFam (Paths (Adj 𝒮 X) k n)) :
    connectedComponentIn (braidClosure X n) (𝟙 _) = specialUnitary 𝒮 (rp X (𝟙_ C) (n + 4)) := by
  let Φ : (rp X (𝟙_ C) (n + 4) ⟶ rp X (𝟙_ C) (n + 4)) ≃ₜ Fam (Paths (Adj 𝒮 X) k n) :=
    { toEquiv := (pathONB g B n).matEquiv.toEquiv
      continuous_toFun := continuous_mat _
      continuous_invFun := continuous_ofMat _ }
  have hΦ1 : Φ (𝟙 _) = 1 := (pathONB g B n).mat_id
  have hΦG : Φ '' braidClosure X n = ((tower g B).G n).carrier := by
    ext M
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_braidClosure_iff g B n u).mp hu
    · intro hM
      refine ⟨Φ.symm M, ?_, Φ.apply_symm_apply M⟩
      rw [mem_braidClosure_iff g B n]
      have : (pathONB g B n).mat (Φ.symm M) = M := Φ.apply_symm_apply M
      rwa [this]
  have hΦS : Φ '' specialUnitary 𝒮 (rp X (𝟙_ C) (n + 4)) = SUFam (Paths (Adj 𝒮 X) k n) := by
    ext M
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_specialUnitary_iff (pathONB g B n) u).mp hu
    · intro hM
      refine ⟨Φ.symm M, ?_, Φ.apply_symm_apply M⟩
      rw [mem_specialUnitary_iff (pathONB g B n)]
      have : (pathONB g B n).mat (Φ.symm M) = M := Φ.apply_symm_apply M
      rwa [this]
  have hid : 𝟙 (rp X (𝟙_ C) (n + 4)) ∈ braidClosure X n := subset_closure IsBraid.id
  apply Φ.injective.image_injective
  rw [Φ.image_connectedComponentIn hid, hΦG, hΦ1, hΦS, h]

end

end TensorCategory.BraidingUniversality
