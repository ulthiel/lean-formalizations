/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.BraidingUniversality.OrthonormalBasis
public import Ulthiel.TensorCategory.BraidingUniversality.Tower
public import Ulthiel.TensorCategory.BraidingUniversality.Rigidity
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Branching and braid generators

Let `X` be an object of a unitary category such that every simple object occurs at most once in `S ⊗ X`, for all
simple `S`. A `Branching` consists of isometries `S T ⟶ S S ⊗ X` for all `S T` which occur; with it, an
orthonormal basis of `P` extends to one of `P ⊗ X` (`extend`), indexed by the pairs of a summand `S` and a basis
element for `S`. In these bases, `h ▷ X` acts by the block diagonal matrices of `h` (`mat_whiskerRight`).

For a braided category, `rp X P n` is `P ⊗ X ⊗ ⋯ ⊗ X` with `n` factors `X`, bracketed to the left, and
`gen X P n i` is the braiding of the factors `i + 1` and `i + 2` of `X`; these generators satisfy the braid
relations (`braid_gen`) and are unitary in a unitary braided category (`dag_gen`). The tensor powers start with an
arbitrary object `P`, since the induction in the proof of [Thi26, Theorem 1.2] adds one factor at a time. For
`P = 𝟙` they give the action of the braid group on `X^{⊗ n}` (compare `TensorCategory.braidAction`, which uses
tensor powers starting with `X`).

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCategory Matrix

universe v u

namespace TensorCategory.BraidingUniversality

open UnitaryGroup

set_option linter.unusedSectionVars false

section Branching

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Dagger C] [UnitaryMonoidal C] {ι : Type} [Fintype ι]
  [DecidableEq ι] (𝒮 : SimpleFamily C ι) (X : C)

/-- `S T` occurs in `S S ⊗ X`. -/
def Adj (S T : ι) : Prop := Module.finrank ℂ (𝒮.S T ⟶ 𝒮.S S ⊗ X) ≠ 0

instance (S T : ι) : Decidable (Adj 𝒮 X S T) := inferInstanceAs (Decidable (_ ≠ _))

/-- Isometries `S T ⟶ S S ⊗ X`, for all `S T` which occur, with complete images. -/
structure Branching where
  g : ∀ S T, Adj 𝒮 X S T → (𝒮.S T ⟶ 𝒮.S S ⊗ X)
  isometry : ∀ S T h, g S T h ≫ dag (g S T h) = 𝟙 _
  complete : ∀ S, ∑ T, (if h : Adj 𝒮 X S T then dag (g S T h) ≫ g S T h else 0) = 𝟙 (𝒮.S S ⊗ X)

theorem exists_branching [TensorCategory.IsSemisimple C]
    (hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (hN : ∀ S T, Module.finrank ℂ (𝒮.S T ⟶ 𝒮.S S ⊗ X) ≤ 1) : Nonempty (Branching 𝒮 X) := by
  let B := fun S => (exists_onb 𝒮 hfin (𝒮.S S ⊗ X)).some
  refine ⟨⟨fun S T h => (B S).f T ⟨0, Nat.pos_of_ne_zero h⟩, fun S T h => ?_, fun S => ?_⟩⟩
  · rw [(B S).ortho, ite_eq_left rfl]
  · rw [← (B S).complete]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨0, Nat.pos_of_ne_zero h⟩ : Fin _)]
      · intro b _ hb
        exact absurd (Fin.ext (by have := b.2; have := hN S T; simp; omega)) hb
      · simp
    · have h0 : Module.finrank ℂ (𝒮.S T ⟶ 𝒮.S S ⊗ X) = 0 := not_not.mp h
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      exact absurd b.2 (by omega)

variable {𝒮 X}

section Extend

variable {P : C} {k : ι → Type} [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)]

theorem whisker_disjoint (B : ONB 𝒮 P k) {S R : ι} (h : S ≠ R) (a : k S) (b : k R) (x : P ⟶ P) :
    (B.f S a ▷ X) ≫ (x ▷ X) ≫ (dag (B.f R b) ▷ X) = 0 := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, 𝒮.disjoint S R h (B.f S a ≫ x ≫ dag (B.f R b)),
    MonoidalPreadditive.zero_whiskerRight]

/-- The extended basis. -/
def extend (g : Branching 𝒮 X) (B : ONB 𝒮 P k) : ONB 𝒮 (P ⊗ X) (Blocks (Adj 𝒮 X) k) where
  f T x := g.g x.1.1 T x.1.2 ≫ (B.f x.1.1 x.2 ▷ X)
  ortho := by
    rintro T ⟨⟨S, hS⟩, a⟩ ⟨⟨R, hR⟩, b⟩
    have e : (g.g S T hS ≫ B.f S a ▷ X) ≫ dag (g.g R T hR ≫ B.f R b ▷ X) =
        g.g S T hS ≫ ((B.f S a ≫ dag (B.f R b)) ▷ X) ≫ dag (g.g R T hR) := by
      rw [Dagger.dag_comp, UnitaryMonoidal.dag_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
    change (g.g S T hS ≫ B.f S a ▷ X) ≫ dag (g.g R T hR ≫ B.f R b ▷ X) = _
    rw [e]
    by_cases h : S = R
    · subst h
      rw [B.ortho]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, ite_eq_left rfl, id_whiskerRight, Category.id_comp, g.isometry]
      · rw [ite_eq_right hab, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero,
          ite_eq_right]
        intro h'
        exact hab (eq_of_heq (Sigma.mk.inj h').2)
    · rw [B.ortho' S R h, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, ite_eq_right]
      intro h'
      exact h (congrArg Subtype.val (Sigma.mk.inj h').1)
  complete := by
    let F : ι → ι → (P ⊗ X ⟶ P ⊗ X) := fun T S => ∑ a, (dag (B.f S a) ▷ X) ≫
      (if h : Adj 𝒮 X S T then dag (g.g S T h) ≫ g.g S T h else 0) ≫ (B.f S a ▷ X)
    have h1 : ∀ T, (∑ x : Blocks (Adj 𝒮 X) k T, dag (g.g x.1.1 T x.1.2 ≫ (B.f x.1.1 x.2 ▷ X)) ≫
        g.g x.1.1 T x.1.2 ≫ (B.f x.1.1 x.2 ▷ X)) = ∑ S, F T S := by
      intro T
      rw [Fintype.sum_sigma]
      have h2 : ∀ S : {S // Adj 𝒮 X S T}, (∑ a : k S.1, dag (g.g S.1 T S.2 ≫ (B.f S.1 a ▷ X)) ≫
          g.g S.1 T S.2 ≫ (B.f S.1 a ▷ X)) = F T S.1 := by
        intro S
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [dite_eq_left S.2, Dagger.dag_comp, UnitaryMonoidal.dag_whiskerRight]
        simp only [Category.assoc]
      rw [Finset.sum_congr rfl fun S _ => h2 S,
        ← Finset.sum_subtype (Finset.univ.filter fun S => Adj 𝒮 X S T) (by simp) (F T),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs with h
      · rfl
      · symm
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [dite_eq_right h, zero_comp, comp_zero]
    rw [Finset.sum_congr rfl fun T _ => h1 T, Finset.sum_comm]
    have h3 : ∀ S, ∑ T, F T S = ∑ a, (dag (B.f S a) ≫ B.f S a) ▷ X := by
      intro S
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, g.complete, Category.id_comp,
        comp_whiskerRight]
    rw [Finset.sum_congr rfl fun S _ => h3 S]
    simp only [← sum_whiskerRight]
    rw [B.complete, id_whiskerRight]

theorem extend_f (g : Branching 𝒮 X) (B : ONB 𝒮 P k) (T : ι) (x : Blocks (Adj 𝒮 X) k T) :
    (extend g B).f T x = g.g x.1.1 T x.1.2 ≫ (B.f x.1.1 x.2 ▷ X) := rfl

/-- An endomorphism of `P` acts by block diagonal matrices. -/
theorem mat_whiskerRight (g : Branching 𝒮 X) (B : ONB 𝒮 P k) (h : P ⟶ P) :
    (extend g B).mat (h ▷ X) = blockMap (Adj 𝒮 X) k (B.mat h) := by
  funext T
  ext x y
  obtain ⟨⟨S, hS⟩, a⟩ := x
  obtain ⟨⟨R, hR⟩, b⟩ := y
  rw [ONB.mat_apply, blockMap_apply, blockDiagonal'_apply, extend_f, extend_f]
  have e : (g.g R T hR ≫ B.f R b ▷ X) ≫ h ▷ X ≫ dag (g.g S T hS ≫ B.f S a ▷ X) =
      g.g R T hR ≫ ((B.f R b ≫ h ≫ dag (B.f S a)) ▷ X) ≫ dag (g.g S T hS) := by
    rw [Dagger.dag_comp, UnitaryMonoidal.dag_whiskerRight, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
  rw [e]
  by_cases hSR : S = R
  · subst hSR
    rw [dite_eq_left rfl]
    have e2 : B.f S b ≫ h ≫ dag (B.f S a) = B.mat h S a b • 𝟙 _ := (scal_smul_id 𝒮 S _).symm
    rw [e2, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, g.isometry, map_smul, scal_id, smul_eq_mul, mul_one]
    rfl
  · rw [dite_eq_right (by simpa using hSR), 𝒮.disjoint R S (Ne.symm hSR) (B.f R b ≫ h ≫ dag (B.f S a)),
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, map_zero]

end Extend

end Branching

/-! ### Tensor powers and braids -/

section Braids

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `P ⊗ X ⊗ ... ⊗ X`. -/
@[reducible] def rp (X P : C) : ℕ → C
  | 0 => P
  | n + 1 => rp X P n ⊗ X

variable [BraidedCategory C] (X : C)

/-- The braiding of the last two factors. -/
def last (P : C) : (P ⊗ X) ⊗ X ⟶ (P ⊗ X) ⊗ X :=
  (α_ P X X).hom ≫ P ◁ (β_ X X).hom ≫ (α_ P X X).inv

/-- The inverse braiding of the last two factors. -/
def lastInv (P : C) : (P ⊗ X) ⊗ X ⟶ (P ⊗ X) ⊗ X :=
  (α_ P X X).hom ≫ P ◁ (β_ X X).inv ≫ (α_ P X X).inv

/-- The braid generators on `rp X P (n + 2)`. -/
def gen (P : C) : ∀ n : ℕ, Fin (n + 1) → (rp X P (n + 2) ⟶ rp X P (n + 2))
  | 0, _ => last X P
  | n + 1, i => Fin.lastCases (motive := fun _ => rp X P (n + 3) ⟶ rp X P (n + 3))
      (last X (rp X P (n + 1))) (fun j => gen P n j ▷ X) i

/-- The inverse braid generators. -/
def genInv (P : C) : ∀ n : ℕ, Fin (n + 1) → (rp X P (n + 2) ⟶ rp X P (n + 2))
  | 0, _ => lastInv X P
  | n + 1, i => Fin.lastCases (motive := fun _ => rp X P (n + 3) ⟶ rp X P (n + 3))
      (lastInv X (rp X P (n + 1))) (fun j => genInv P n j ▷ X) i

theorem gen_last (P : C) (n : ℕ) : gen X P (n + 1) (Fin.last (n + 1)) = last X (rp X P (n + 1)) :=
  Fin.lastCases_last

theorem gen_castSucc (P : C) (n : ℕ) (i : Fin (n + 1)) : gen X P (n + 1) i.castSucc = gen X P n i ▷ X :=
  Fin.lastCases_castSucc _

theorem genInv_last (P : C) (n : ℕ) :
    genInv X P (n + 1) (Fin.last (n + 1)) = lastInv X (rp X P (n + 1)) :=
  Fin.lastCases_last

theorem genInv_castSucc (P : C) (n : ℕ) (i : Fin (n + 1)) :
    genInv X P (n + 1) i.castSucc = genInv X P n i ▷ X :=
  Fin.lastCases_castSucc _

theorem last_comp_lastInv (P : C) : last X P ≫ lastInv X P = 𝟙 _ := by simp [last, lastInv, ← whiskerLeft_comp_assoc]

theorem lastInv_comp_last (P : C) : lastInv X P ≫ last X P = 𝟙 _ := by simp [last, lastInv, ← whiskerLeft_comp_assoc]

theorem gen_comp_genInv (P : C) : ∀ (n : ℕ) (i : Fin (n + 1)), gen X P n i ≫ genInv X P n i = 𝟙 _
  | 0, _ => last_comp_lastInv X P
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [gen_last, genInv_last]; exact last_comp_lastInv X _
    · rw [gen_castSucc, genInv_castSucc, ← comp_whiskerRight, gen_comp_genInv P n j, id_whiskerRight]

theorem genInv_comp_gen (P : C) : ∀ (n : ℕ) (i : Fin (n + 1)), genInv X P n i ≫ gen X P n i = 𝟙 _
  | 0, _ => lastInv_comp_last X P
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [gen_last, genInv_last]; exact lastInv_comp_last X _
    · rw [gen_castSucc, genInv_castSucc, ← comp_whiskerRight, genInv_comp_gen P n j, id_whiskerRight]

theorem braid_last (P : C) : (last X P ▷ X) ≫ last X (P ⊗ X) ≫ (last X P ▷ X) =
    last X (P ⊗ X) ≫ (last X P ▷ X) ≫ last X (P ⊗ X) := by
  have h1 : (last X P ▷ X) ≫ last X (P ⊗ X) ≫ (last X P ▷ X) =
      𝟙 _ ⊗≫ P ◁ ((β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ⊗≫ 𝟙 _ := by
    simp only [last]
    monoidal
  have h2 : last X (P ⊗ X) ≫ (last X P ▷ X) ≫ last X (P ⊗ X) =
      𝟙 _ ⊗≫ P ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom) ⊗≫ 𝟙 _ := by
    simp only [last]
    monoidal
  rw [h1, h2, BraidedCategory.yang_baxter']
  monoidal

theorem braid_gen (P : C) : ∀ (n : ℕ) (i : Fin (n + 1)),
    gen X P (n + 1) i.castSucc ≫ gen X P (n + 1) i.succ ≫ gen X P (n + 1) i.castSucc =
      gen X P (n + 1) i.succ ≫ gen X P (n + 1) i.castSucc ≫ gen X P (n + 1) i.succ
  | 0, i => by
    have hi : i = Fin.last 0 := Fin.ext (by have := i.2; simp)
    subst hi
    rw [Fin.succ_last, gen_last, gen_castSucc]
    exact braid_last X P
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, gen_last, gen_castSucc, gen_last]
      exact braid_last X (rp X P (n + 1))
    · rw [← Fin.castSucc_succ, gen_castSucc X P (n + 1) j.castSucc, gen_castSucc X P (n + 1) j.succ,
        ← comp_whiskerRight, ← comp_whiskerRight,
        ← comp_whiskerRight, ← comp_whiskerRight, braid_gen P n j]

end Braids

section Dagger

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [Dagger C] [UnitaryMonoidal C] [UnitaryBraided C] (X : C)

theorem dag_last (P : C) : dag (last X P) = lastInv X P := by
  have h := dag_iso_inv (α_ P X X) (UnitaryMonoidal.dag_associator P X X)
  rw [last, Dagger.dag_comp, Dagger.dag_comp, h, UnitaryMonoidal.dag_whiskerLeft,
    UnitaryBraided.dag_braiding, UnitaryMonoidal.dag_associator, lastInv, Category.assoc]

theorem dag_gen (P : C) : ∀ (n : ℕ) (i : Fin (n + 1)), dag (gen X P n i) = genInv X P n i
  | 0, _ => dag_last X P
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [gen_last, genInv_last]; exact dag_last X _
    · rw [gen_castSucc, genInv_castSucc, UnitaryMonoidal.dag_whiskerRight, dag_gen P n j]

end Dagger

end TensorCategory.BraidingUniversality
