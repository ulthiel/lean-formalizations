/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Induction

/-!
# Correctness of the algorithms computing the center

Let `C` be a fusion category over `k` with simple objects `X_i`, `F : Z(C) ⥤ C` the forgetful functor
and `I` the induction functor. Every simple object of `Z(C)` is a subobject of some `I(X_i)`
[MT, Lemma 4.2]. Mäurer and Thiel compute the simple objects of `Z(C)` by decomposing the objects
`I(X_i)` [MT, Algorithms 1 and 2], and Hom-spaces of `Z(C)` through the objects `I(X_i)`
[MT, Algorithm 3]. TensorCategories.jl implements these algorithms; we prove that they are correct.

The algorithms use subroutines that are not part of the formalization: the decomposition of
`I(X_i)` into simple subobjects, and bases of Hom-spaces. Their results are inputs of our theorems:
for the decomposition, a list of pairwise non-isomorphic simple subobjects of `I(X_i)` that
contains every simple subobject up to isomorphism; for the Hom-spaces, spanning sets.

* Algorithm 1 runs through all `X_i` and keeps a simple subobject of `I(X_i)` unless it is
  isomorphic to one kept before. Its output is a list of pairwise non-isomorphic simple objects
  that contains every simple object of `Z(C)` up to isomorphism (`algorithm1_correct`).
* A list `S_1, …, S_l` of objects is center-generating if every simple object of `Z(C)` is a
  subobject of some `I(S_i)` [MT, Definition 4.3]. Algorithm 2 runs through a center-generating
  list and keeps a simple subobject `Z` of `I(S_i)` if `Hom_C(F(Z), S_t) = 0` for all `t < i`. Its
  output has the same property (`algorithm2_correct`). The test is correct since a simple `Z` is a
  subobject of `I(V)` if and only if `Hom_C(F(Z), V) ≠ 0` (`exists_mono_induced_iff`), by the
  adjunction `F ⊣ I`.
* If `J` is invertible, then `I(V) ≅ I(J ⊗ V ⊗ J*)` [MT, Lemma 4.4] (`inducedIsoOfConj`). Hence
  representatives of the simple objects of `C` up to conjugation by invertible objects are
  center-generating (`isCenterGenerating_of_conj`). The proof differs from that of [MT]: by the
  adjunction `F ⊣ I` and the Yoneda lemma it suffices to give bijections
  `Hom_C(F(Z), V) ≅ Hom_C(F(Z), J ⊗ V ⊗ J*)` natural in `Z ∈ Z(C)`; they come from the isomorphism
  `F(Z) ≅ J ⊗ F(Z) ⊗ J*` given by the half-braiding (`conjMap`) and from `J ⊗ - ⊗ J*` being
  bijective on morphisms.
* If `Z(C)` is semisimple, for example if `C` is pivotal with `dim(C) ≠ 0`, and `S` is
  center-generating, then `Hom_{Z(C)}(X, Y)` is spanned by the composites `X ⟶ I(S_j) ⟶ Y`
  (`algorithm3_correct`).

Algorithms 1 and 2 need neither a pivotal structure nor the semisimplicity of `Z(C)`.

## References

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys
  and Monographs 205, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TensorCategory.CenterAlgorithm

open Induction

attribute [local instance] Classical.propDecidable

/-! ### Keeping one object of each isomorphism class -/

section Dedup

variable {D : Type*} [Category D]

/-- Add `Y` to `acc` unless it is isomorphic to an object of `acc` [MT, Algorithm 1, Steps 6–7]. -/
def addNew (acc : List D) (Y : D) : List D :=
  if ∃ Z ∈ acc, Nonempty (Y ≅ Z) then acc else acc ++ [Y]

/-- Run through `l` and keep each object unless it is isomorphic to one kept before. -/
def dedup (l : List D) : List D := l.foldl addNew []

theorem addNew_spec (acc : List D) (Y : D) (h : acc.Pairwise fun a b => IsEmpty (a ≅ b)) :
    (addNew acc Y).Pairwise (fun a b => IsEmpty (a ≅ b)) ∧
      (∀ X ∈ acc ++ [Y], ∃ Z ∈ addNew acc Y, Nonempty (X ≅ Z)) ∧
      (∀ Z ∈ addNew acc Y, Z ∈ acc ∨ Z = Y) := by
  unfold addNew
  split_ifs with hY
  · refine ⟨h, fun X hX => ?_, fun Z hZ => Or.inl hZ⟩
    rcases List.mem_append.1 hX with hX | hX
    · exact ⟨X, hX, ⟨Iso.refl _⟩⟩
    · rw [List.mem_singleton.1 hX]; exact hY
  · refine ⟨List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
      fun X hX => ⟨X, hX, ⟨Iso.refl _⟩⟩, fun Z hZ => ?_⟩
    · rw [List.mem_singleton.1 hb]
      exact ⟨fun e => hY ⟨a, ha, ⟨e.symm⟩⟩⟩
    · rcases List.mem_append.1 hZ with hZ | hZ
      · exact Or.inl hZ
      · exact Or.inr (List.mem_singleton.1 hZ)

theorem foldl_addNew_spec (l : List D) : ∀ acc : List D,
    acc.Pairwise (fun a b => IsEmpty (a ≅ b)) →
      (l.foldl addNew acc).Pairwise (fun a b => IsEmpty (a ≅ b)) ∧
      (∀ Y ∈ acc ++ l, ∃ Z ∈ l.foldl addNew acc, Nonempty (Y ≅ Z)) ∧
      (∀ Z ∈ l.foldl addNew acc, Z ∈ acc ∨ Z ∈ l) := by
  induction l with
  | nil =>
    intro acc h
    exact ⟨h, fun Y hY => ⟨Y, by simpa using hY, ⟨Iso.refl _⟩⟩, fun Z hZ => Or.inl hZ⟩
  | cons Y l ih =>
    intro acc h
    have hs := addNew_spec acc Y h
    obtain ⟨h1, h2, h3⟩ := ih (addNew acc Y) hs.1
    rw [List.foldl_cons]
    refine ⟨h1, fun X hX => ?_, fun Z hZ => ?_⟩
    · have hX' : X ∈ (acc ++ [Y]) ∨ X ∈ l := by
        rcases List.mem_append.1 hX with hX | hX
        · exact Or.inl (List.mem_append_left _ hX)
        · rcases List.mem_cons.1 hX with hX | hX
          · exact Or.inl (by simp [hX])
          · exact Or.inr hX
      rcases hX' with hX | hX
      · obtain ⟨Z, hZ, ⟨e⟩⟩ := hs.2.1 X hX
        obtain ⟨W, hW, ⟨e'⟩⟩ := h2 Z (List.mem_append_left _ hZ)
        exact ⟨W, hW, ⟨e ≪≫ e'⟩⟩
      · exact h2 X (List.mem_append_right _ hX)
    · rcases h3 Z hZ with hZ | hZ
      · rcases hs.2.2 Z hZ with hZ | hZ
        · exact Or.inl hZ
        · exact Or.inr (by simp [hZ])
      · exact Or.inr (List.mem_cons_of_mem _ hZ)

/-- `dedup l` consists of pairwise non-isomorphic objects of `l`, and every object of `l` is
isomorphic to one of them. -/
theorem dedup_spec (l : List D) :
    (dedup l).Pairwise (fun a b => IsEmpty (a ≅ b)) ∧
      (∀ Y ∈ l, ∃ Z ∈ dedup l, Nonempty (Y ≅ Z)) ∧ (∀ Z ∈ dedup l, Z ∈ l) := by
  obtain ⟨h1, h2, h3⟩ := foldl_addNew_spec l [] List.Pairwise.nil
  exact ⟨h1, fun Y hY => h2 Y (by simpa using hY), fun Z hZ => by simpa using h3 Z hZ⟩

end Dedup

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C]

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-! ### Algorithm 1 -/

/-- [MT, Algorithm 1]: given for each simple object `X_i` a list `L i` of simple subobjects of
`I(X_i)`, keep each of them unless it is isomorphic to one kept before. -/
def algorithm1 (L : SimpleClass C → List (CategoryTheory.Center C)) :
    List (CategoryTheory.Center C) :=
  dedup ((Finset.univ : Finset (SimpleClass C)).toList.flatMap L)

variable (k) in
/-- Correctness of [MT, Algorithm 1]: if `L i` consists of simple objects and contains every simple
subobject of `I(X_i)` up to isomorphism, then the output consists of pairwise non-isomorphic simple
objects and contains every simple object of `Z(C)` up to isomorphism. -/
theorem algorithm1_correct (L : SimpleClass C → List (CategoryTheory.Center C))
    (hsimple : ∀ i, ∀ Y ∈ L i, Simple Y)
    (hcomplete : ∀ i (Z : CategoryTheory.Center C), Simple Z →
      (∃ f : Z ⟶ Induction.induced k i.rep, Mono f) → ∃ Y ∈ L i, Nonempty (Z ≅ Y)) :
    (∀ Y ∈ algorithm1 L, Simple Y) ∧
      (algorithm1 L).Pairwise (fun a b => IsEmpty (a ≅ b)) ∧
      ∀ Z : CategoryTheory.Center C, Simple Z → ∃ Y ∈ algorithm1 L, Nonempty (Z ≅ Y) := by
  obtain ⟨h1, h2, h3⟩ := dedup_spec ((Finset.univ : Finset (SimpleClass C)).toList.flatMap L)
  refine ⟨fun Y hY => ?_, h1, fun Z hZ => ?_⟩
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 (h3 Y hY)
    exact hsimple i Y hi
  · obtain ⟨i, f, hf⟩ := exists_mono_induced k Z
    obtain ⟨Y, hY, ⟨e⟩⟩ := hcomplete i Z hZ ⟨f, hf⟩
    obtain ⟨W, hW, ⟨e'⟩⟩ := h2 Y (List.mem_flatMap.2 ⟨i, by simp, hY⟩)
    exact ⟨W, hW, ⟨e ≪≫ e'⟩⟩

/-! ### Algorithm 2 -/

section Algorithm2

variable [Simple (𝟙_ C)]

variable (k) in
/-- A simple object `Z` of `Z(C)` is a subobject of `I(V)` if and only if `Hom_C(F(Z), V) ≠ 0`. -/
theorem exists_mono_induced_iff (V : C) (Z : CategoryTheory.Center C) [Simple Z] :
    (∃ f : Z ⟶ Induction.induced k V, Mono f) ↔ ∃ g : Z.1 ⟶ V, g ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨adjLinearEquiv (k := k) V Z f, fun h0 => ?_⟩
    rw [LinearEquiv.map_eq_zero_iff] at h0
    subst h0
    exact id_ne_zero Z ((cancel_mono (0 : Z ⟶ Induction.induced k V)).1 (by simp))
  · rintro ⟨g, hg⟩
    refine ⟨(adjLinearEquiv (k := k) V Z).symm g, mono_of_ne_zero_from_simple fun h0 => hg ?_⟩
    rw [LinearEquiv.symm_apply_eq] at h0
    rw [h0, map_zero]

variable (k) in
/-- `S_1, …, S_l` is center-generating if every simple object of `Z(C)` is a subobject of some
`I(S_i)` [MT, Definition 4.3]. -/
def IsCenterGenerating {l : ℕ} (S : Fin l → C) : Prop :=
  ∀ Z : CategoryTheory.Center C, Simple Z → ∃ i, ∃ f : Z ⟶ Induction.induced k (S i), Mono f

/-- [MT, Algorithm 2]: given objects `S_1, …, S_l` and for each `i` a list `L i` of simple
subobjects of `I(S_i)`, keep `Z ∈ L i` if `Hom_C(F(Z), S_t) = 0` for all `t < i`. -/
def algorithm2 {l : ℕ} (S : Fin l → C) (L : Fin l → List (CategoryTheory.Center C)) :
    List (CategoryTheory.Center C) :=
  (List.finRange l).flatMap fun i =>
    (L i).filter fun Z => decide (∀ t < i, ∀ g : Z.1 ⟶ S t, g = 0)

variable (k) in
/-- Correctness of [MT, Algorithm 2]: if `S` is center-generating and `L i` is a list of pairwise
non-isomorphic simple subobjects of `I(S_i)` that contains every simple subobject of `I(S_i)` up to
isomorphism, then the output consists of pairwise non-isomorphic simple objects and contains every
simple object of `Z(C)` up to isomorphism. -/
theorem algorithm2_correct {l : ℕ} (S : Fin l → C) (hS : IsCenterGenerating k S)
    (L : Fin l → List (CategoryTheory.Center C))
    (hsub : ∀ i, ∀ Y ∈ L i, Simple Y ∧ ∃ f : Y ⟶ Induction.induced k (S i), Mono f)
    (hpw : ∀ i, (L i).Pairwise fun a b => IsEmpty (a ≅ b))
    (hcomplete : ∀ i (Z : CategoryTheory.Center C), Simple Z →
      (∃ f : Z ⟶ Induction.induced k (S i), Mono f) → ∃ Y ∈ L i, Nonempty (Z ≅ Y)) :
    (∀ Y ∈ algorithm2 S L, Simple Y) ∧
      (algorithm2 S L).Pairwise (fun a b => IsEmpty (a ≅ b)) ∧
      ∀ Z : CategoryTheory.Center C, Simple Z → ∃ Y ∈ algorithm2 S L, Nonempty (Z ≅ Y) := by
  refine ⟨fun Y hY => ?_, ?_, fun Z hZ => ?_⟩
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hY
    exact (hsub i Y (List.mem_filter.1 hi).1).1
  · refine List.pairwise_flatMap.2 ⟨fun i _ => (hpw i).sublist List.filter_sublist, ?_⟩
    refine (List.pairwise_lt_finRange l).imp fun {a b} hab x hx y hy => ⟨fun e => ?_⟩
    obtain ⟨hxs, f, hf⟩ := hsub a x (List.mem_filter.1 hx).1
    have hy' := List.mem_filter.1 hy
    have hys := (hsub b y hy'.1).1
    have h0 : ∀ g : y.1 ⟶ S a, g = 0 := (of_decide_eq_true hy'.2) a hab
    obtain ⟨g, hg⟩ := (exists_mono_induced_iff k (S a) y).1 ⟨e.inv ≫ f, inferInstance⟩
    exact hg (h0 g)
  · obtain ⟨i₀, hi₀⟩ := hS Z hZ
    set s := (Finset.univ : Finset (Fin l)).filter fun i => ∃ f : Z ⟶ Induction.induced k (S i), Mono f
    have hne : s.Nonempty := ⟨i₀, by simp [s, hi₀]⟩
    set i := s.min' hne
    have hi : ∃ f : Z ⟶ Induction.induced k (S i), Mono f := by
      have := s.min'_mem hne
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    obtain ⟨Y, hY, ⟨e⟩⟩ := hcomplete i Z hZ hi
    have hYs := (hsub i Y hY).1
    refine ⟨Y, List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_filter.2 ⟨hY, ?_⟩⟩, ⟨e⟩⟩
    refine decide_eq_true fun t ht g => ?_
    by_contra hg
    obtain ⟨f, hf⟩ := (exists_mono_induced_iff k (S t) Y).2 ⟨g, hg⟩
    have hts : t ∈ s := by simp [s]; exact ⟨e.hom ≫ f, inferInstance⟩
    exact absurd (s.min'_le t hts) (not_le.2 ht)

end Algorithm2

/-! ### Invertible objects and Lemma 4.4 -/

section Invertible

local postfix:max "ᵛ" => HasRightDual.rightDual

variable (J : C)

/-- An object `J` is invertible if its evaluation and coevaluation are isomorphisms
[EGNO, Definition 2.11.1]. -/
class IsInvertible : Prop where
  isIso_coevaluation : IsIso (η_ J Jᵛ)
  isIso_evaluation : IsIso (ε_ J Jᵛ)

attribute [instance] IsInvertible.isIso_coevaluation IsInvertible.isIso_evaluation

variable [IsIso (ε_ J Jᵛ)]

omit [IsFusion k C] [HasFinitelyManySimples C] in
theorem whiskerLeft_inv_evaluation :
    J ◁ inv (ε_ J Jᵛ) = (ρ_ J).hom ≫ (λ_ J).inv ≫ η_ J Jᵛ ▷ J ≫ (α_ J Jᵛ J).hom := by
  rw [← cancel_mono (J ◁ ε_ J Jᵛ), ← MonoidalCategory.whiskerLeft_comp, IsIso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]
  simp [ExactPairing.evaluation_coevaluation]

omit [IsFusion k C] [HasFinitelyManySimples C] in
theorem inv_evaluation_whiskerRight :
    inv (ε_ J Jᵛ) ▷ Jᵛ = (λ_ Jᵛ).hom ≫ (ρ_ Jᵛ).inv ≫ Jᵛ ◁ η_ J Jᵛ ≫ (α_ Jᵛ J Jᵛ).inv := by
  rw [← cancel_mono (ε_ J Jᵛ ▷ Jᵛ), ← comp_whiskerRight, IsIso.inv_hom_id, id_whiskerRight]
  simp [ExactPairing.coevaluation_evaluation]

/-- If the evaluation of `J` is an isomorphism, `J ⊗ -` is bijective on morphisms. -/
def whiskerLeftEquiv (A B : C) : (A ⟶ B) ≃ (J ⊗ A ⟶ J ⊗ B) where
  toFun f := J ◁ f
  invFun h := (λ_ A).inv ≫ inv (ε_ J Jᵛ) ▷ A ≫ (α_ Jᵛ J A).hom ≫ Jᵛ ◁ h ≫ (α_ Jᵛ J B).inv ≫
    ε_ J Jᵛ ▷ B ≫ (λ_ B).hom
  left_inv f := by
    dsimp only
    calc _ = 𝟙 _ ⊗≫ (inv (ε_ J Jᵛ) ▷ A ≫ (Jᵛ ⊗ J) ◁ f ≫ ε_ J Jᵛ ▷ B) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((inv (ε_ J Jᵛ) ≫ ε_ J Jᵛ) ▷ A ≫ 𝟙_ C ◁ f) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, comp_whiskerRight_assoc]
      _ = f := by rw [IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]; monoidal
  right_inv h := by
    dsimp only
    calc _ = 𝟙 _ ⊗≫ (J ◁ inv (ε_ J Jᵛ)) ▷ A ⊗≫ J ◁ Jᵛ ◁ h ⊗≫ J ◁ ε_ J Jᵛ ▷ B ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (η_ J Jᵛ ▷ (J ⊗ A) ≫ (J ⊗ Jᵛ) ◁ h) ⊗≫ J ◁ ε_ J Jᵛ ▷ B ⊗≫ 𝟙 _ := by
          rw [whiskerLeft_inv_evaluation]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ h ≫ η_ J Jᵛ ▷ (J ⊗ B)) ⊗≫ J ◁ ε_ J Jᵛ ▷ B ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ h ⊗≫ (η_ J Jᵛ ▷ J ⊗≫ J ◁ ε_ J Jᵛ) ▷ B ⊗≫ 𝟙 _ := by monoidal
      _ = h := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- If the evaluation of `J` is an isomorphism, `- ⊗ J*` is bijective on morphisms. -/
def whiskerRightEquiv (A B : C) : (A ⟶ B) ≃ (A ⊗ Jᵛ ⟶ B ⊗ Jᵛ) where
  toFun f := f ▷ Jᵛ
  invFun h := (ρ_ A).inv ≫ A ◁ inv (ε_ J Jᵛ) ≫ (α_ A Jᵛ J).inv ≫ h ▷ J ≫ (α_ B Jᵛ J).hom ≫
    B ◁ ε_ J Jᵛ ≫ (ρ_ B).hom
  left_inv f := by
    dsimp only
    calc _ = 𝟙 _ ⊗≫ (A ◁ inv (ε_ J Jᵛ) ≫ f ▷ (Jᵛ ⊗ J) ≫ B ◁ ε_ J Jᵛ) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ B ◁ (inv (ε_ J Jᵛ) ≫ ε_ J Jᵛ)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp]
      _ = f := by rw [IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]; monoidal
  right_inv h := by
    dsimp only
    calc _ = 𝟙 _ ⊗≫ A ◁ (inv (ε_ J Jᵛ) ▷ Jᵛ) ⊗≫ h ▷ J ▷ Jᵛ ⊗≫ B ◁ (ε_ J Jᵛ ▷ Jᵛ) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ Jᵛ) ◁ η_ J Jᵛ ≫ h ▷ (J ⊗ Jᵛ)) ⊗≫ B ◁ (ε_ J Jᵛ ▷ Jᵛ) ⊗≫ 𝟙 _ := by
          rw [inv_evaluation_whiskerRight]; monoidal
      _ = 𝟙 _ ⊗≫ (h ▷ 𝟙_ C ≫ (B ⊗ Jᵛ) ◁ η_ J Jᵛ) ⊗≫ B ◁ (ε_ J Jᵛ ▷ Jᵛ) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ h ⊗≫ B ◁ (Jᵛ ◁ η_ J Jᵛ ⊗≫ ε_ J Jᵛ ▷ Jᵛ) ⊗≫ 𝟙 _ := by monoidal
      _ = h := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Invertible

section Lemma44

local postfix:max "ᵛ" => HasRightDual.rightDual

variable (J : C)

/-- For a central object `(Z, γ)`, the morphism `Z ⟶ (J ⊗ Z) ⊗ J*` given by the coevaluation of `J`
followed by `γ(J)`. -/
def conjMap (Zc : CategoryTheory.Center C) : Zc.1 ⟶ (J ⊗ Zc.1) ⊗ Jᵛ :=
  (ρ_ _).inv ≫ Zc.1 ◁ η_ J Jᵛ ≫ (α_ _ _ _).inv ≫ (Zc.2.β J).hom ▷ Jᵛ

instance [IsIso (η_ J Jᵛ)] (Zc : CategoryTheory.Center C) : IsIso (conjMap J Zc) := by
  unfold conjMap; infer_instance

omit [IsFusion k C] [HasFinitelyManySimples C] in
/-- `conjMap` is natural in the central object. -/
theorem conjMap_natural {Z Z' : CategoryTheory.Center C} (g : Z' ⟶ Z) :
    g.f ≫ conjMap J Z = conjMap J Z' ≫ (J ◁ g.f) ▷ Jᵛ := by
  unfold conjMap
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, g.comm, comp_whiskerRight]
  simp only [Category.assoc]

variable [Simple (𝟙_ C)]

theorem adjEquiv_comp (V : C) {Z Z' : CategoryTheory.Center C} (g : Z' ⟶ Z)
    (φ : Z ⟶ Induction.induced k V) :
    adjEquiv V Z' (g ≫ φ) = g.f ≫ adjEquiv V Z φ := by
  change (g ≫ φ).f ≫ _ = g.f ≫ φ.f ≫ _
  rw [CategoryTheory.Center.comp_f, Category.assoc]

theorem adjEquiv_symm_comp (V : C) {Z Z' : CategoryTheory.Center C} (g : Z' ⟶ Z) (p : Z.1 ⟶ V) :
    (adjEquiv (k := k) V Z').symm (g.f ≫ p) = g ≫ (adjEquiv V Z).symm p := by
  apply (adjEquiv V Z').injective
  rw [Equiv.apply_symm_apply, adjEquiv_comp, Equiv.apply_symm_apply]

variable [IsInvertible J]

variable (k) in
/-- The bijection `Hom_{Z(C)}(Z, I(V)) ≅ Hom_{Z(C)}(Z, I(W))` for `W ≅ (J ⊗ V) ⊗ J*`, through
`Hom_C(F(Z), V) ≅ Hom_C((J ⊗ F(Z)) ⊗ J*, (J ⊗ V) ⊗ J*) ≅ Hom_C(F(Z), W)`. -/
def conjHomEquiv {V W : C} (e : W ≅ (J ⊗ V) ⊗ Jᵛ) (Z : CategoryTheory.Center C) :
    (Z ⟶ Induction.induced k V) ≃ (Z ⟶ Induction.induced k W) :=
  (adjEquiv V Z).trans <| (whiskerLeftEquiv J Z.1 V).trans <|
    (whiskerRightEquiv J (J ⊗ Z.1) (J ⊗ V)).trans <|
      ((asIso (conjMap J Z)).symm.homCongr e.symm).trans (adjEquiv W Z).symm

theorem conjHomEquiv_apply {V W : C} (e : W ≅ (J ⊗ V) ⊗ Jᵛ) (Z : CategoryTheory.Center C)
    (φ : Z ⟶ Induction.induced k V) :
    conjHomEquiv k J e Z φ =
      (adjEquiv W Z).symm (conjMap J Z ≫ (J ◁ adjEquiv V Z φ) ▷ Jᵛ ≫ e.inv) := by
  simp [conjHomEquiv, whiskerLeftEquiv, whiskerRightEquiv, Iso.homCongr_apply]

/-- `conjHomEquiv` is natural in the central object. -/
theorem conjHomEquiv_comp {V W : C} (e : W ≅ (J ⊗ V) ⊗ Jᵛ) {Z Z' : CategoryTheory.Center C}
    (g : Z' ⟶ Z) (φ : Z ⟶ Induction.induced k V) :
    conjHomEquiv k J e Z' (g ≫ φ) = g ≫ conjHomEquiv k J e Z φ := by
  rw [conjHomEquiv_apply, conjHomEquiv_apply, adjEquiv_comp, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  erw [← reassoc_of% (conjMap_natural J g)]
  rw [adjEquiv_symm_comp]

variable (k) in
/-- [MT, Lemma 4.4], with a different proof: if `J` is invertible and `W ≅ J ⊗ V ⊗ J*`, then
`I(V) ≅ I(W)`. -/
def inducedIsoOfConj {V W : C} (e : W ≅ (J ⊗ V) ⊗ Jᵛ) :
    Induction.induced k V ≅ Induction.induced k W :=
  Yoneda.ext (Induction.induced k V) (Induction.induced k W)
    (fun {Z} φ => conjHomEquiv k J e Z φ) (fun {Z} ψ => (conjHomEquiv k J e Z).symm ψ)
    (fun {Z} φ => (conjHomEquiv k J e Z).symm_apply_apply φ)
    (fun {Z} ψ => (conjHomEquiv k J e Z).apply_symm_apply ψ)
    (fun {_ _} g φ => conjHomEquiv_comp J e g φ)

end Lemma44

section CenterGenerating

local postfix:max "ᵛ" => HasRightDual.rightDual

variable [Simple (𝟙_ C)]

variable (k) in
/-- If every simple object of `C` is isomorphic to `J ⊗ S_t ⊗ J*` for some invertible `J` and some
`t`, then `S` is center-generating [MT, Section 4.2]. In particular, representatives of the orbits
of the invertible objects acting on the simple objects by conjugation are center-generating. -/
theorem isCenterGenerating_of_conj {l : ℕ} (S : Fin l → C)
    (h : ∀ i : SimpleClass C, ∃ (t : Fin l) (J : C), IsInvertible J ∧
      Nonempty (i.rep ≅ (J ⊗ S t) ⊗ Jᵛ)) :
    IsCenterGenerating k S := by
  intro Z hZ
  obtain ⟨i, f, hf⟩ := exists_mono_induced k Z
  obtain ⟨t, J, hJ, ⟨e⟩⟩ := h i
  exact ⟨t, f ≫ (inducedIsoOfConj k J e).inv, inferInstance⟩

end CenterGenerating

/-! ### Algorithm 3 -/

section Algorithm3

attribute [local instance] Abelian.hasFiniteBiproducts

variable [Simple (𝟙_ C)] [PivotalCategory C]

variable (k) in
/-- If `Z(C)` is semisimple and `S` is center-generating, every morphism `X ⟶ Y` in `Z(C)` is a sum
of morphisms `X ⟶ I(S_j) ⟶ Y`. -/
theorem mem_span_comp (hD : Center.globalDim (k := k) (C := C) ≠ 0) {l : ℕ} (S : Fin l → C)
    (hS : IsCenterGenerating k S) {X Y : CategoryTheory.Center C} (f : X ⟶ Y) :
    f ∈ Submodule.span k {g : X ⟶ Y | ∃ (j : Fin l) (a : X ⟶ Induction.induced k (S j))
      (b : Induction.induced k (S j) ⟶ Y), g = a ≫ b} := by
  have := Center.isSemisimple_center k hD
  obtain ⟨n, T, hT, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  have hf : f = ∑ q, (e.hom ≫ biproduct.π T q) ≫ (biproduct.ι T q ≫ e.inv ≫ f) := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total]
    simp
  rw [hf]
  refine Submodule.sum_mem _ fun q _ => Submodule.subset_span ?_
  have := hT q
  obtain ⟨j, m, hm⟩ := hS (T q) (hT q)
  have hm0 : m ≠ 0 := fun h0 => id_ne_zero (T q) ((cancel_mono m).1 (by rw [h0]; simp))
  obtain ⟨r, hr⟩ := exists_comp_eq_id m hm0
  exact ⟨j, e.hom ≫ biproduct.π T q ≫ m, r ≫ biproduct.ι T q ≫ e.inv ≫ f, by
    simp only [Category.assoc, reassoc_of% hr]⟩

variable (k) in
/-- Correctness of [MT, Algorithm 3]: if `Z(C)` is semisimple, `S` is center-generating, and for
each `j` the sets `A j` and `B j` span `Hom_{Z(C)}(X, I(S_j))` and `Hom_{Z(C)}(I(S_j), Y)`, then the
composites `a ≫ b` with `a ∈ A j` and `b ∈ B j` span `Hom_{Z(C)}(X, Y)`. -/
theorem algorithm3_correct (hD : Center.globalDim (k := k) (C := C) ≠ 0) {l : ℕ} (S : Fin l → C)
    (hS : IsCenterGenerating k S) {X Y : CategoryTheory.Center C}
    (A : ∀ j, Set (X ⟶ Induction.induced k (S j))) (hA : ∀ j, Submodule.span k (A j) = ⊤)
    (B : ∀ j, Set (Induction.induced k (S j) ⟶ Y)) (hB : ∀ j, Submodule.span k (B j) = ⊤) :
    Submodule.span k {g : X ⟶ Y | ∃ (j : Fin l), ∃ a ∈ A j, ∃ b ∈ B j, g = a ≫ b} = ⊤ := by
  set M := Submodule.span k {g : X ⟶ Y | ∃ (j : Fin l), ∃ a ∈ A j, ∃ b ∈ B j, g = a ≫ b}
  have hcomp : ∀ j (a : X ⟶ Induction.induced k (S j)) (b : Induction.induced k (S j) ⟶ Y),
      a ≫ b ∈ M := by
    intro j a b
    have ha : a ∈ Submodule.span k (A j) := by rw [hA j]; trivial
    have hb : b ∈ Submodule.span k (B j) := by rw [hB j]; trivial
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb => exact Submodule.subset_span ⟨j, a, ha, b, hb, rfl⟩
      | zero => rw [Limits.comp_zero]; exact M.zero_mem
      | add b b' _ _ h h' => rw [Preadditive.comp_add]; exact M.add_mem h h'
      | smul c b _ h => rw [Linear.comp_smul]; exact M.smul_mem c h
    | zero => rw [Limits.zero_comp]; exact M.zero_mem
    | add a a' _ _ h h' => rw [Preadditive.add_comp]; exact M.add_mem h h'
    | smul c a _ h => rw [Linear.smul_comp]; exact M.smul_mem c h
  refine eq_top_iff.2 fun f _ => ?_
  refine Submodule.span_le.2 ?_ (mem_span_comp k hD S hS f)
  rintro g ⟨j, a, b, rfl⟩
  exact hcomp j a b

end Algorithm3

end TensorCategory.CenterAlgorithm
