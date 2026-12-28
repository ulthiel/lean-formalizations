/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Fusion

/-!
# The rigidity argument

Let `X` be a self-dual object, given by an exact pairing of `X` with itself, and let `U` be an object
such that every simple object is a retract of `U`. Then every endomorphism of `U ⊗ X ⊗ X` is a sum of
endomorphisms of the form `(a ⊗ X) E (a' ⊗ X)`, where `a` and `a'` are endomorphisms of `U ⊗ X` and `E` is
the composition of the evaluation and the coevaluation on the last two factors (`exists_eq_sum_capCup`). This
is the step from `n` to `n + 1` strands in the proof of [Thi26, Lemma 2.1].

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCategory

universe v u

namespace TensorCategory.BraidingUniversality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (U X : C) [ExactPairing X X]

/-- Evaluation and coevaluation on the last two factors. -/
def capCup : (U ⊗ X) ⊗ X ⟶ (U ⊗ X) ⊗ X :=
  (α_ U X X).hom ≫ U ◁ (ExactPairing.evaluation X X ≫ ExactPairing.coevaluation X X) ≫
    (α_ U X X).inv

/-- An endomorphism which factors through `U`. -/
theorem exists_of_factor (g : (U ⊗ X) ⊗ X ⟶ U) (f : U ⟶ (U ⊗ X) ⊗ X) :
    ∃ a a' : U ⊗ X ⟶ U ⊗ X, g ≫ f = a' ▷ X ≫ capCup U X ≫ a ▷ X := by
  obtain ⟨a, ha⟩ := (tensorRightHomEquiv U X X (U ⊗ X)).surjective f
  obtain ⟨a', ha'⟩ := (tensorRightHomEquiv (U ⊗ X) X X U).symm.surjective g
  refine ⟨a, a', ?_⟩
  rw [← ha, ← ha']
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, capCup]
  simp

end

variable [Preadditive C]

/-- If the identity of `U ⊗ X ⊗ X` is a sum of morphisms which factor through `U`, then every endomorphism
is of the desired form. -/
theorem exists_sum (U X : C) [ExactPairing X X] {κ : Type*} (s : Finset κ)
    (g : κ → ((U ⊗ X) ⊗ X ⟶ U)) (f : κ → (U ⟶ (U ⊗ X) ⊗ X)) (h : ∑ i ∈ s, g i ≫ f i = 𝟙 _)
    (φ : (U ⊗ X) ⊗ X ⟶ (U ⊗ X) ⊗ X) :
    ∃ a a' : κ → (U ⊗ X ⟶ U ⊗ X), φ = ∑ i ∈ s, a' i ▷ X ≫ capCup U X ≫ a i ▷ X := by
  choose a a' haa using fun i => exists_of_factor U X (g i) (f i ≫ φ)
  refine ⟨a, a', ?_⟩
  calc φ = (∑ i ∈ s, g i ≫ f i) ≫ φ := by rw [h, Category.id_comp]
    _ = ∑ i ∈ s, g i ≫ (f i ≫ φ) := by rw [Preadditive.sum_comp]; simp only [Category.assoc]
    _ = _ := Finset.sum_congr rfl fun i _ => haa i

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In a semisimple category, if every simple object is a retract of `U`, then the identity of every object is a
sum of morphisms which factor through `U`. -/
theorem exists_factorization {D : Type u} [Category.{v} D] [Abelian D]
    [TensorCategory.IsSemisimple D] (U : D) (hU : ∀ S : D, Simple S → Nonempty (Retract S U)) (Y : D) :
    ∃ (n : ℕ) (g : Fin n → (Y ⟶ U)) (f : Fin n → (U ⟶ Y)), ∑ i, g i ≫ f i = 𝟙 Y := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := TensorCategory.IsSemisimple.exists_iso_biproduct Y
  let r' := fun i => Classical.choice (hU (S i) (hS i))
  refine ⟨n, fun i => e.hom ≫ biproduct.π S i ≫ (r' i).i, fun i => (r' i).r ≫ biproduct.ι S i ≫ e.inv, ?_⟩
  have : ∀ i, (e.hom ≫ biproduct.π S i ≫ (r' i).i) ≫ (r' i).r ≫ biproduct.ι S i ≫ e.inv =
      e.hom ≫ (biproduct.π S i ≫ biproduct.ι S i) ≫ e.inv := by
    intro i
    simp
  rw [Finset.sum_congr rfl fun i _ => this i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    biproduct.total, Category.id_comp, e.hom_inv_id]

/-- **The rigidity argument.** Every endomorphism `φ` of `U ⊗ X ⊗ X` is a sum of endomorphisms
`(a ⊗ X) E (a' ⊗ X)`, where `E` is `capCup U X`. -/
theorem exists_eq_sum_capCup {D : Type u} [Category.{v} D] [MonoidalCategory D] [Abelian D]
    [TensorCategory.IsSemisimple D] (U X : D) [ExactPairing X X]
    (hU : ∀ S : D, Simple S → Nonempty (Retract S U)) (φ : (U ⊗ X) ⊗ X ⟶ (U ⊗ X) ⊗ X) :
    ∃ (n : ℕ) (a a' : Fin n → (U ⊗ X ⟶ U ⊗ X)), φ = ∑ i, a' i ▷ X ≫ capCup U X ≫ a i ▷ X := by
  obtain ⟨n, g, f, h⟩ := exists_factorization U hU ((U ⊗ X) ⊗ X)
  obtain ⟨a, a', ha⟩ := exists_sum U X Finset.univ g f h φ
  exact ⟨n, a, a', ha⟩

end TensorCategory.BraidingUniversality
