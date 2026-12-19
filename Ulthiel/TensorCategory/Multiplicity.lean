/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Fusion
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Multiplicities of simple objects

Let `C` be a `k`-linear abelian category with finite-dimensional morphism spaces. We consider the
set `SimpleClass C` of isomorphism classes of simple objects, and for an object `X` and a class `i`
with representative `X i` the number

  `mult k X i = dim_k Hom(X i, X)`.

If `C` is semisimple and split, this is the multiplicity of `X i` in `X`, that is, the
multiplicity `[X : X i]` in a composition series used in [EGNO, Section 1.5]. Without splitness
one would have to divide by `dim_k End(X i)`; we do not consider this case. The multiplicities are
the fusion rules of a multifusion category (`Ulthiel.TensorCategory.GrothendieckRing`) and are used
to count dimensions of morphism spaces in the files on the center. The proofs are our own.

## Main results

* `TensorCategory.finrank_hom_simple`: in a split category, `Hom(S, T)` for simple `S, T` has
  dimension `1` if `S ≅ T` and `0` otherwise.
* `TensorCategory.eq_sum_mult`: a function on objects which is additive on direct sums of simple
  objects is determined by the multiplicities.
* `TensorCategory.finrank_hom_eq_sum`: `dim Hom(X, Y) = ∑ i, [X : X i] [Y : X i]`.
* `TensorCategory.exists_comp_eq_id`: a nonzero morphism from a simple object to any object has a
  left inverse, in a semisimple category.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Module Finset

universe w v u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts

section Biproduct

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] (R : C)

/-- The morphisms to a biproduct. -/
def homBiproduct {n : ℕ} (S : Fin n → C) : (R ⟶ ⨁ S) ≃ₗ[k] (∀ i, R ⟶ S i) where
  toFun f i := f ≫ biproduct.π S i
  invFun f := biproduct.lift f
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp
  left_inv f := by apply biproduct.hom_ext; simp
  right_inv f := by ext i; simp

/-- The morphisms from a biproduct. -/
def biproductHom {n : ℕ} (S : Fin n → C) : (⨁ S ⟶ R) ≃ₗ[k] (∀ i, S i ⟶ R) where
  toFun f i := biproduct.ι S i ≫ f
  invFun f := biproduct.desc f
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp
  left_inv f := by apply biproduct.hom_ext'; simp
  right_inv f := by ext i; simp

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

theorem finrank_biproduct {n : ℕ} (S : Fin n → C) :
    finrank k (R ⟶ ⨁ S) = ∑ i, finrank k (R ⟶ S i) := by
  rw [(homBiproduct k R S).finrank_eq, Module.finrank_pi_fintype]

theorem finrank_biproduct_left {n : ℕ} (S : Fin n → C) :
    finrank k (⨁ S ⟶ R) = ∑ i, finrank k (S i ⟶ R) := by
  rw [(biproductHom k R S).finrank_eq, Module.finrank_pi_fintype]

end Biproduct

section Simple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

open Classical in
/-- In a split category, the morphisms between two simple objects form a space of dimension `1`
if they are isomorphic and `0` otherwise. -/
theorem finrank_hom_simple [IsSplit k C] (S T : C) [Simple S] [Simple T] :
    finrank k (S ⟶ T) = if Nonempty (S ≅ T) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e⟩ := h
    rw [← (Linear.homCongr k (Iso.refl S) e).finrank_eq]
    have hS : IsScalar k S := IsSplit.isScalar S
    let φ : k ≃ₗ[k] (S ⟶ S) :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (S ⟶ S) (𝟙 S)) hS
    rw [← φ.finrank_eq, Module.finrank_self]
  · have : Subsingleton (S ⟶ T) := ⟨fun f g => by
      have hf : f = 0 := by
        by_contra hf
        exact h ⟨@asIso _ _ _ _ f (isIso_of_hom_simple hf)⟩
      have hg : g = 0 := by
        by_contra hg
        exact h ⟨@asIso _ _ _ _ g (isIso_of_hom_simple hg)⟩
      rw [hf, hg]⟩
    exact Module.finrank_zero_of_subsingleton

variable {k} in
/-- In a semisimple category, a nonzero morphism from a simple object has a left inverse. -/
theorem exists_comp_eq_id [IsSemisimple C] {S A : C} [Simple S] (v : S ⟶ A) (hv : v ≠ 0) :
    ∃ a : A ⟶ S, v ≫ a = 𝟙 S := by
  obtain ⟨n, T, hT, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct A
  obtain ⟨q, hq⟩ : ∃ q, v ≫ e.hom ≫ biproduct.π T q ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    rw [← cancel_mono e.hom, zero_comp]
    exact biproduct.hom_ext _ _ fun q => by simpa using h q
  have := hT q
  let φ := v ≫ e.hom ≫ biproduct.π T q
  have : IsIso φ := isIso_of_hom_simple hq
  refine ⟨e.hom ≫ biproduct.π T q ≫ inv φ, ?_⟩
  calc v ≫ e.hom ≫ biproduct.π T q ≫ inv φ = φ ≫ inv φ := by simp only [φ, Category.assoc]
    _ = 𝟙 S := IsIso.hom_inv_id φ

end Simple

section SimpleClass

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The isomorphism classes of simple objects. -/
def SimpleClass : Type _ :=
  Quotient ((isIsomorphicSetoid C).comap (Subtype.val : {X : C // Simple X} → C))

namespace SimpleClass

variable {C}

/-- The class of a simple object. -/
def mk (X : C) [Simple X] : SimpleClass C := Quotient.mk _ ⟨X, inferInstance⟩

/-- The chosen representative of a class. -/
def rep (i : SimpleClass C) : C := (Quotient.out i).1

instance (i : SimpleClass C) : Simple i.rep := (Quotient.out i).2

theorem mk_eq_mk_iff {X Y : C} [Simple X] [Simple Y] : mk X = mk Y ↔ Nonempty (X ≅ Y) :=
  Quotient.eq

@[simp]
theorem mk_rep (i : SimpleClass C) : mk i.rep = i := Quotient.out_eq i

/-- The representative of the class of `X` is isomorphic to `X`. -/
def repIso (X : C) [Simple X] : (mk X).rep ≅ X :=
  (mk_eq_mk_iff.mp (mk_rep (mk X))).some

theorem eq_mk_iff (i : SimpleClass C) (X : C) [Simple X] : i = mk X ↔ Nonempty (i.rep ≅ X) := by
  conv_lhs => rw [← mk_rep i]
  exact mk_eq_mk_iff

theorem eq_iff (i j : SimpleClass C) : i = j ↔ Nonempty (i.rep ≅ j.rep) := by
  conv_lhs => rw [← mk_rep j]
  exact eq_mk_iff i j.rep

instance [HasFinitelyManySimples C] : Finite (SimpleClass C) := by
  obtain ⟨n, S, hS⟩ := HasFinitelyManySimples.exists_simples (C := C)
  choose f hf using fun i : SimpleClass C => hS i.rep inferInstance
  refine Finite.of_injective f fun i j h => ?_
  obtain ⟨ei⟩ := hf i
  obtain ⟨ej⟩ := hf j
  rw [h] at ei
  exact (eq_iff i j).mpr ⟨ei ≪≫ ej.symm⟩

instance [HasFinitelyManySimples C] : Fintype (SimpleClass C) := Fintype.ofFinite _

instance : DecidableEq (SimpleClass C) := Classical.decEq _

end SimpleClass

end SimpleClass

section Mult

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

open SimpleClass

/-- The multiplicity `dim_k Hom(X i, X)` of the simple object `X i` in `X`. -/
def mult (X : C) (i : SimpleClass C) : ℕ := finrank k (i.rep ⟶ X)

variable {k}

theorem mult_of_iso {X Y : C} (e : X ≅ Y) (i : SimpleClass C) : mult k X i = mult k Y i :=
  (Linear.homCongr k (Iso.refl _) e).finrank_eq

variable [IsSplit k C]

theorem mult_simple (X : C) [Simple X] (i : SimpleClass C) :
    mult k X i = if i = mk X then 1 else 0 := by
  rw [mult, finrank_hom_simple k]
  by_cases h : i = mk X
  · have h' := (eq_mk_iff i X).mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  · have h' := mt (eq_mk_iff i X).mpr h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

theorem mult_rep (i j : SimpleClass C) : mult k j.rep i = if i = j then 1 else 0 := by
  rw [mult_simple, mk_rep]

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

omit [IsSplit k C] in
theorem mult_biproduct {n : ℕ} (S : Fin n → C) (i : SimpleClass C) :
    mult k (⨁ S) i = ∑ q, mult k (S q) i :=
  finrank_biproduct k _ S

variable [IsSemisimple C] [HasFinitelyManySimples C]

/-- A function on objects which is invariant under isomorphism and additive on direct sums of
simple objects is determined by its values on simple objects and the multiplicities. -/
theorem eq_sum_mult {M : Type*} [AddCommMonoid M] (F : C → M)
    (hiso : ∀ {X Y : C}, (X ≅ Y) → F X = F Y)
    (hsum : ∀ {n : ℕ} (S : Fin n → C), (∀ q, Simple (S q)) → F (⨁ S) = ∑ q, F (S q)) (X : C) :
    F X = ∑ i, mult k X i • F i.rep := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  rw [hiso e, hsum S hS]
  simp_rw [mult_of_iso e, mult_biproduct, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have := hS q
  simp_rw [mult_simple (S q), ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq']
  simp [hiso (repIso (S q))]

/-- The dimension of a morphism space in terms of multiplicities. -/
theorem finrank_hom_eq_sum (X Y : C) : finrank k (X ⟶ Y) = ∑ i, mult k X i * mult k Y i := by
  have := eq_sum_mult (k := k) (fun A => finrank k (A ⟶ Y))
    (fun e => (Linear.homCongr k e (Iso.refl Y)).finrank_eq)
    (fun S _ => finrank_biproduct_left k Y S) X
  simpa [mult] using this

theorem finrank_hom_comm (X Y : C) : finrank k (X ⟶ Y) = finrank k (Y ⟶ X) := by
  simp_rw [finrank_hom_eq_sum, mul_comm]

end Mult

end TensorCategory
