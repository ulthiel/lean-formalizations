/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.FPdim
public import Ulthiel.TensorCategory.GrothendieckRing

/-!
# Frobenius–Perron dimensions in fusion categories

Let `C` be a fusion category over a field `k`. The Frobenius–Perron dimension of an object `X`
is the Frobenius–Perron dimension of its class `[X]` in the Grothendieck ring of `C`
[EGNO, Section 4.5].

## Main results

* `TensorCategory.fpdim_tensor`, `TensorCategory.fpdim_unit`: `FPdim` is multiplicative.
* `TensorCategory.fpdim_eq_sum`: `FPdim(X) = ∑ i, [X : X i] FPdim(X i)`.
* `TensorCategory.one_le_fpdim`: `FPdim(X) ≥ 1` for simple `X`.
* `TensorCategory.fpdim_dual`: `FPdim(X*) = FPdim(X)` for simple `X`.
* `TensorCategory.isIntegral_fpdim`: `FPdim(X)` is an algebraic integer.

## Comparison with the literature

* EGNO define `FPdim` for every ring category with left duals and finitely many simple objects.
  We only consider fusion categories, but over an arbitrary field, see
  `Ulthiel.TensorCategory.GrothendieckRing`.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Finset

universe w v u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusion k C]

open SimpleClass MultifusionRing

/-- The Frobenius–Perron dimension of an object of a fusion category [EGNO, Section 4.5]. -/
def fpdim (X : C) : ℝ := fpdimHom (isUnital_grothendieckRing k C) (toElem (k := k) X)

variable (C) in
/-- The Frobenius–Perron dimension `∑ i, FPdim(X i)²` of a fusion category
[EGNO, Definition 3.3.12]. -/
def fpdimCat : ℝ := ∑ i : SimpleClass C, fpdim k i.rep ^ 2

theorem fpdim_of_iso {X Y : C} (e : X ≅ Y) : fpdim k X = fpdim k Y := by
  rw [fpdim, fpdim, toElem_of_iso k e]

theorem fpdim_tensor (X Y : C) : fpdim k (X ⊗ Y) = fpdim k X * fpdim k Y := by
  rw [fpdim, toElem_tensor, map_mul]
  rfl

variable (C) in
theorem fpdim_unit : fpdim k (𝟙_ C) = 1 := by
  rw [fpdim, toElem_unit, map_one]

theorem fpdim_rep (i : SimpleClass C) :
    fpdim k i.rep = MultifusionRing.fpdim (isUnital_grothendieckRing k C) i := by
  rw [fpdim, toElem_rep, fpdimHom_basis]

theorem fpdim_eq_sum (X : C) : fpdim k X = ∑ i, (mult k X i : ℝ) * fpdim k i.rep := by
  rw [fpdim, fpdimHom_apply]
  simp_rw [coeff_toElem, fpdim_rep]
  simp

theorem fpdim_simple (X : C) [Simple X] :
    fpdim k X = MultifusionRing.fpdim (isUnital_grothendieckRing k C) (mk X) := by
  rw [← fpdim_rep, fpdim_of_iso k (repIso X)]

/-- The Frobenius–Perron dimension of a simple object is at least `1`
[EGNO, Proposition 3.3.4(2)]. -/
theorem one_le_fpdim (X : C) [Simple X] : 1 ≤ fpdim k X := by
  rw [fpdim_simple]
  exact MultifusionRing.one_le_fpdim _ _

/-- The Frobenius–Perron dimension of a simple object is an algebraic integer
[EGNO, Proposition 3.3.4(1)]. -/
theorem isIntegral_fpdim (X : C) [Simple X] : IsIntegral ℤ (fpdim k X) := by
  rw [fpdim_simple]
  exact MultifusionRing.isIntegral_fpdim _ _

/-- `FPdim(X*) = FPdim(X)` for simple `X` [EGNO, Proposition 3.3.9]. -/
theorem fpdim_dual (X : C) [Simple X] : fpdim k Xᘁ = fpdim k X := by
  rw [fpdim_of_iso k (repIso X).symm, fpdim_of_iso k (dualIso (repIso X).symm), fpdim_rep,
    ← MultifusionRing.fpdim_dual (isUnital_grothendieckRing k C) (mk X), fpdim_simple]
  rfl

end TensorCategory
