/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Fusion
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Unitary categories

A unitary category over the complex numbers has conjugate-linear maps `dag` from `P ⟶ Q` to `Q ⟶ P`, compatible with
composition and the tensor product, such that `f† f` is positive, and such that the constraints are unitary. These
are the hypotheses of `Ulthiel.TensorCategory.UnitaryRibbon` and `Ulthiel.TensorCategory.UnitaryCenter`.

## Comparison with the literature

Usually one requires that the endomorphism algebras are `C*`-algebras and that `f† f` is a positive element, which is
nonzero if `f ≠ 0`. For a morphism `f ≠ 0` from a simple object `T` with scalar endomorphisms this means that `f† f` is
a positive multiple of the identity of `T`. We only require this condition. In a semisimple split category with
finite-dimensional morphism spaces both are equivalent: the spaces `T ⟶ P` are Hermitian spaces, the endomorphism
algebra of `P` is the product of their endomorphism algebras, and `dag` corresponds to the adjoint. The equivalence is
not formalized.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TensorCategory

/-- A dagger structure on a `ℂ`-linear category. -/
class Dagger (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] where
  dag {P Q : C} : (P ⟶ Q) → (Q ⟶ P)
  dag_dag {P Q : C} (f : P ⟶ Q) : dag (dag f) = f
  dag_comp {P Q R : C} (f : P ⟶ Q) (g : Q ⟶ R) : dag (f ≫ g) = dag g ≫ dag f
  dag_add {P Q : C} (f g : P ⟶ Q) : dag (f + g) = dag f + dag g
  dag_smul {P Q : C} (c : ℂ) (f : P ⟶ Q) : dag (c • f) = star c • dag f
  /-- `f† f` is positive, for morphisms from simple objects. -/
  pos {T P : C} [Simple T] (f : T ⟶ P) (hf : f ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ f ≫ dag f = (c : ℂ) • 𝟙 T

export Dagger (dag)

/-- A unitary monoidal category. -/
class UnitaryMonoidal (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [Dagger C] : Prop where
  dag_whiskerLeft (P : C) {Q R : C} (f : Q ⟶ R) : dag (P ◁ f) = P ◁ dag f
  dag_whiskerRight {Q R : C} (f : Q ⟶ R) (P : C) : dag (f ▷ P) = dag f ▷ P
  dag_associator (P Q R : C) : dag (α_ P Q R).hom = (α_ P Q R).inv
  dag_leftUnitor (P : C) : dag (λ_ P).hom = (λ_ P).inv
  dag_rightUnitor (P : C) : dag (ρ_ P).hom = (ρ_ P).inv

/-- A unitary braided category. -/
class UnitaryBraided (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [Dagger C] : Prop where
  dag_braiding (P Q : C) : dag (β_ P Q).hom = (β_ P Q).inv

section Dagger

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [Dagger C]

theorem dag_id (P : C) : dag (𝟙 P) = 𝟙 P := by
  have h : dag (𝟙 P) ≫ 𝟙 P = 𝟙 P := by
    have := Dagger.dag_comp (dag (𝟙 P)) (𝟙 P)
    rw [Category.comp_id, Dagger.dag_dag, Category.comp_id] at this
    rw [Category.comp_id]
    exact this.symm
  rwa [Category.comp_id] at h

theorem dag_zero (P Q : C) : dag (0 : P ⟶ Q) = 0 := by
  have := Dagger.dag_smul (0 : ℂ) (0 : P ⟶ Q)
  simpa using this

/-- `dag` as an additive map. -/
def dagHom (P Q : C) : (P ⟶ Q) →+ (Q ⟶ P) where
  toFun := dag
  map_zero' := dag_zero P Q
  map_add' := Dagger.dag_add

theorem dag_sum {P Q : C} {κ : Type*} (s : Finset κ) (f : κ → (P ⟶ Q)) :
    dag (∑ i ∈ s, f i) = ∑ i ∈ s, dag (f i) := map_sum (dagHom P Q) f s

theorem dag_iso_inv {P Q : C} (e : P ≅ Q) (h : dag e.hom = e.inv) : dag e.inv = e.hom := by
  rw [← h, Dagger.dag_dag]

end Dagger

end TensorCategory
