/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Fusion categories

We define (weak) fusion and (weak) multifusion categories over an arbitrary field `k`, with the
terminology of TensorCategories.jl. For (weak) fusion categories it is due to [MT, Section 2.1].

The structure is the one provided by Mathlib: a `k`-linear abelian category with a monoidal
structure such that the tensor product is `k`-bilinear on morphisms and such that every object has
a left and a right dual. Being (weak, multi-) fusion is a property of this structure.

## Comparison with the literature

* [EGNO, Definition 4.1.1] assumes that `k` is algebraically closed. Over such a field, weak fusion
  and fusion are the same, see `isWeakFusion_iff_isFusion`, and both agree with EGNO.
* Over an arbitrary field, [EGNO, Section 4.16] keeps the wording of Definition 4.1.1. Then a fusion
  category satisfies `End(𝟙) = k` but need not be split. This is our weak fusion category; for us a
  fusion category is split. The real representations of a cyclic group of order three form a
  category that is weak fusion but not fusion.
* [MT, Section 2.1] and [San25, Definition 2.9] only require that `𝟙` is simple. Then `End(𝟙)` is a
  division algebra, by Eckmann–Hilton a field, which may be larger than `k`. We require
  `End(𝟙) = k`, as EGNO and [BV, Section 1G] do. [MT, Section 5.3] use `End(𝟙) = k` for weak fusion categories in (5.3). Sanford's choice
  admits examples such as the category of `(ℂ, ℂ)`-bimodules over `ℝ` [San25, Example 2.13], but
  then scalar extension and Deligne products of fusion categories are in general only multifusion.
* Splitness of a multifusion category is a condition on simple objects. In general, `𝟙` is not
  simple and not scalar in a multifusion category.
* Over an imperfect field some authors require in addition that the category is separable, see
  [San25, Definition 2.9]. We do not.
* Duals are chosen as part of `RigidCategory`. In EGNO they are only required to exist. This is no
  restriction, since duals are unique up to unique isomorphism.
* Unit constraints are arbitrary. TensorCategories.jl works with categories in which
  `𝟙 ⊗ X = X = X ⊗ 𝟙` and the unit constraints are identities. Every monoidal category is
  monoidally equivalent to one of this kind.
* EGNO says left dual for what Mathlib calls right dual, see `Ulthiel.TensorCategory.Duals`.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
* [San25] S. Sanford, *Fusion categories over non-algebraically closed fields*, J. Algebra 663
  (2025), 316–351.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts

section Abelian

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Every object is a finite direct sum of simple objects [EGNO, Definition 1.5.1]. -/
class IsSemisimple : Prop where
  exists_iso_biproduct (X : C) : ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧
    Nonempty (X ≅ ⨁ S)

/-- There are only finitely many simple objects up to isomorphism. -/
class HasFinitelyManySimples : Prop where
  exists_simples : ∃ (n : ℕ) (S : Fin n → C), ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)

end Abelian

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An object `X` is scalar if the canonical map `k → End(X)` is bijective [MT, Section 2.1]. -/
def IsScalar (X : C) : Prop := Function.Bijective fun a : k => a • 𝟙 X

variable {k} in
/-- Being scalar is invariant under isomorphism. -/
theorem IsScalar.of_iso {X Y : C} (e : X ≅ Y) (h : IsScalar k X) : IsScalar k Y := by
  have key (a : k) : a • 𝟙 Y = e.inv ≫ (a • 𝟙 X) ≫ e.hom := by simp
  refine ⟨fun a b hab => h.1 ?_, fun f => ?_⟩
  · have : e.inv ≫ (a • 𝟙 X) ≫ e.hom = e.inv ≫ (b • 𝟙 X) ≫ e.hom := by
      rw [← key, ← key]; exact hab
    simpa only [cancel_epi, cancel_mono] using this
  · obtain ⟨a, ha⟩ := h.2 (e.hom ≫ f ≫ e.inv)
    refine ⟨a, ?_⟩
    change a • 𝟙 Y = f
    change a • 𝟙 X = _ at ha
    rw [key, ha]
    simp

end Scalar

section Split

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

variable (C)

/-- A category is split if every simple object is scalar [MT, Section 2.1]. -/
class IsSplit : Prop where
  isScalar (X : C) [Simple X] : IsScalar k X

variable {C} in
/-- In a semisimple category, an object with scalar endomorphisms is simple. -/
theorem IsScalar.simple [IsSemisimple C] {X : C} (h : IsScalar k X) : Simple X := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  have hne : (𝟙 X : X ⟶ X) ≠ 0 := fun h0 => one_ne_zero (α := k) (h.1 (by simp [h0]))
  -- The idempotent of `X` belonging to the summand `S i`.
  let p (i : Fin n) : X ⟶ X := e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv
  have hp (i : Fin n) : p i ≠ 0 := by
    intro h0
    have := hS i
    apply id_ne_zero (S i)
    calc 𝟙 (S i) = biproduct.ι S i ≫ e.inv ≫ p i ≫ e.hom ≫ biproduct.π S i := by simp [p]
      _ = 0 := by simp [h0]
  have hpq {i j : Fin n} (hij : i ≠ j) : p i ≫ p j = 0 := by
    simp [p, biproduct.ι_π_ne_assoc S hij]
  have hle (i j : Fin n) : i = j := by
    by_contra hij
    obtain ⟨a, ha⟩ := h.2 (p i)
    obtain ⟨b, hb⟩ := h.2 (p j)
    have h0 := hpq hij
    simp only [← ha, ← hb, Linear.comp_smul, Category.comp_id, smul_smul] at h0
    have hab : b * a = 0 := h.1 (by simpa using h0)
    rcases mul_eq_zero.mp hab with h1 | h1
    · exact hp j (by rw [← hb, h1]; simp)
    · exact hp i (by rw [← ha, h1]; simp)
  have hn : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    apply hne
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, ← biproduct.total]
    simp
  obtain ⟨i⟩ := hn
  have : Unique (Fin n) := ⟨⟨i⟩, fun j => hle j i⟩
  have := hS (default : Fin n)
  exact Simple.of_iso (e ≪≫ biproductUniqueIso S)

/-- Over an algebraically closed field every simple object of a category with finite-dimensional
morphism spaces is scalar, by Schur's lemma. -/
theorem isSplit_of_isAlgClosed [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] :
    IsSplit k C where
  isScalar X _ := by
    refine ⟨fun a b hab => ?_, fun f => endomorphism_simple_eq_smul_id k f⟩
    have h0 : (a - b) • 𝟙 X = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (id_ne_zero X))

end Split

/-- A weak multifusion category over `k`. The structure consists of the instance arguments; they are
listed in the header because Lean would otherwise drop the ones not used in the fields. -/
class IsWeakMultifusion (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop
    extends IsSemisimple C, HasFinitelyManySimples C where
  finiteDimensional_hom (X Y : C) : FiniteDimensional k (X ⟶ Y)

/-- A weak fusion category over `k` is a weak multifusion category whose unit is scalar, that is,
`End(𝟙) = k` [MT, Section 2.1], [EGNO, Definition 4.1.1, Section 4.16]. -/
class IsWeakFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop
    extends IsWeakMultifusion k C where
  isScalar_unit : IsScalar k (𝟙_ C)
  /-- The unit is simple. This follows from `isScalar_unit` by `IsScalar.simple` and is filled in
  automatically; it is a field so that it is available as an instance. -/
  simple_unit : Simple (𝟙_ C) := isScalar_unit.simple k

/-- A multifusion category over `k` is a split weak multifusion category. Over an algebraically
closed field this is [EGNO, Definition 4.1.1]. -/
class IsMultifusion (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop
    extends IsWeakMultifusion k C, IsSplit k C

/-- A fusion category over `k` is a split weak fusion category [MT, Section 2.1]. Over an
algebraically closed field this is [EGNO, Definition 4.1.1]. -/
class IsFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop
    extends IsWeakFusion k C, IsSplit k C

attribute [instance] IsWeakMultifusion.finiteDimensional_hom IsWeakFusion.simple_unit

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

instance (priority := 100) [IsFusion k C] : IsMultifusion k C where

/-- A multifusion category is fusion if and only if the unit is scalar. -/
theorem isFusion_iff : IsFusion k C ↔ IsMultifusion k C ∧ IsScalar k (𝟙_ C) := by
  constructor
  · intro h
    exact ⟨inferInstance, IsWeakFusion.isScalar_unit⟩
  · rintro ⟨h, h1⟩
    exact { isScalar_unit := h1, simple_unit := h1.simple k }

/-- Over an algebraically closed field weak fusion and fusion are the same [MT, Section 2.1]. -/
theorem isWeakFusion_iff_isFusion [IsAlgClosed k] : IsWeakFusion k C ↔ IsFusion k C :=
  ⟨fun _ => { toIsSplit := isSplit_of_isAlgClosed k C }, fun _ => inferInstance⟩

end TensorCategory
