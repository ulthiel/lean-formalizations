/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.BraidingUniversality.Branching

/-!
# Braids span the endomorphism algebra

`Br X P n h` says that `h` is a linear combination of braids on `P ⊗ X^{⊗ (n + 2)}`. Let `X` be self-dual
and suppose that every simple object is a retract of the tensor powers `X^{⊗ (n + 3)}`. If the braids on four
strands span the endomorphism algebra of `X^{⊗ 4}`, then the analogous statement holds for all higher tensor
powers (`forall_br_of_forall_br_two`). This is [Thi26, Lemma 2.1]; the step from `n` to `n + 1` is the rigidity
argument of `Ulthiel.TensorCategory.BraidingUniversality.Rigidity`.

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCategory Matrix

universe v u

namespace TensorCategory.BraidingUniversality

open UnitaryGroup

set_option linter.unusedSectionVars false

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] (X : C)

/-- The span of the braids on the last `n + 2` strands of `rp X P (n + 2)`. -/
inductive Br (P : C) (n : ℕ) : (rp X P (n + 2) ⟶ rp X P (n + 2)) → Prop
  | id : Br P n (𝟙 _)
  | gen (i : Fin (n + 1)) : Br P n (gen X P n i)
  | genInv (i : Fin (n + 1)) : Br P n (genInv X P n i)
  | comp {f g : rp X P (n + 2) ⟶ rp X P (n + 2)} : Br P n f → Br P n g → Br P n (f ≫ g)
  | add {f g : rp X P (n + 2) ⟶ rp X P (n + 2)} : Br P n f → Br P n g → Br P n (f + g)
  | smul (c : ℂ) {f : rp X P (n + 2) ⟶ rp X P (n + 2)} : Br P n f → Br P n (c • f)

variable {X}

theorem Br.zero {P : C} {n : ℕ} : Br X P n 0 := by
  have := Br.smul (X := X) (P := P) (n := n) 0 Br.id
  rwa [zero_smul] at this

theorem Br.sum {P : C} {n : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → (rp X P (n + 2) ⟶ rp X P (n + 2))) (h : ∀ i ∈ s, Br X P n (f i)) :
    Br X P n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Br.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Br.add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Adding a strand on the right. -/
theorem Br.whiskerRight {P : C} {n : ℕ} {f : rp X P (n + 2) ⟶ rp X P (n + 2)} (h : Br X P n f) :
    Br X P (n + 1) (f ▷ X) := by
  induction h with
  | id =>
    have := Br.id (X := X) (P := P) (n := n + 1)
    rwa [← id_whiskerRight] at this
  | gen i => rw [← gen_castSucc]; exact Br.gen _
  | genInv i => rw [← genInv_castSucc]; exact Br.genInv _
  | comp _ _ hf hg => rw [comp_whiskerRight]; exact Br.comp hf hg
  | add _ _ hf hg => rw [MonoidalPreadditive.add_whiskerRight]; exact Br.add hf hg
  | smul c _ hf => rw [MonoidalLinear.smul_whiskerRight]; exact Br.smul c hf

/-- The coherence isomorphism. -/
def shiftIso (X P : C) : P ⊗ rp X (𝟙_ C) 4 ≅ rp X P 4 :=
  (α_ P (((𝟙_ C ⊗ X) ⊗ X) ⊗ X) X).symm ≪≫
    whiskerRightIso ((α_ P ((𝟙_ C ⊗ X) ⊗ X) X).symm ≪≫
      whiskerRightIso ((α_ P (𝟙_ C ⊗ X) X).symm ≪≫
        whiskerRightIso ((α_ P (𝟙_ C) X).symm ≪≫ whiskerRightIso (ρ_ P) X) X) X) X

/-- Adding an object on the left. -/
def shift (X P : C) (h : rp X (𝟙_ C) 4 ⟶ rp X (𝟙_ C) 4) : rp X P 4 ⟶ rp X P 4 :=
  (shiftIso X P).inv ≫ P ◁ h ≫ (shiftIso X P).hom

theorem shift_gen0 (P : C) : shift X P ((last X (𝟙_ C) ▷ X) ▷ X) = (last X P ▷ X) ▷ X := by
  simp only [shift, shiftIso, last, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

theorem shift_gen1 (P : C) : shift X P (last X (𝟙_ C ⊗ X) ▷ X) = last X (P ⊗ X) ▷ X := by
  simp only [shift, shiftIso, last, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

theorem shift_gen2 (P : C) : shift X P (last X ((𝟙_ C ⊗ X) ⊗ X)) = last X ((P ⊗ X) ⊗ X) := by
  simp only [shift, shiftIso, last, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

theorem shift_genInv0 (P : C) : shift X P ((lastInv X (𝟙_ C) ▷ X) ▷ X) = (lastInv X P ▷ X) ▷ X := by
  simp only [shift, shiftIso, lastInv, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

theorem shift_genInv1 (P : C) : shift X P (lastInv X (𝟙_ C ⊗ X) ▷ X) = lastInv X (P ⊗ X) ▷ X := by
  simp only [shift, shiftIso, lastInv, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

theorem shift_genInv2 (P : C) : shift X P (lastInv X ((𝟙_ C ⊗ X) ⊗ X)) = lastInv X ((P ⊗ X) ⊗ X) := by
  simp only [shift, shiftIso, lastInv, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

theorem shift_capCup [ExactPairing X X] (P : C) :
    shift X P (capCup ((𝟙_ C ⊗ X) ⊗ X) X) = capCup ((P ⊗ X) ⊗ X) X := by
  simp only [shift, shiftIso, capCup, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  generalize ExactPairing.evaluation X X ≫ ExactPairing.coevaluation X X = w
  monoidal

theorem gen_two (P : C) (i : Fin 3) : gen X P 2 i = (last X P ▷ X) ▷ X ∨ gen X P 2 i = last X (P ⊗ X) ▷ X ∨
    gen X P 2 i = last X ((P ⊗ X) ⊗ X) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Or.inr (Or.inr (gen_last X P 1))
  · rw [gen_castSucc X P 1 j]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · exact Or.inr (Or.inl (congrArg (· ▷ X) (gen_last X P 0)))
    · exact Or.inl (congrArg (· ▷ X) (gen_castSucc X P 0 l))

theorem br_last0 (P : C) : Br X P 2 ((last X P ▷ X) ▷ X) := (Br.gen (X := X) (P := P) (n := 0) 0).whiskerRight.whiskerRight

theorem br_last1 (P : C) : Br X P 2 (last X (P ⊗ X) ▷ X) := by
  have := (Br.gen (X := X) (P := P) (n := 1) (Fin.last 1)).whiskerRight
  rwa [gen_last] at this

theorem br_last2 (P : C) : Br X P 2 (last X ((P ⊗ X) ⊗ X)) := by
  have := Br.gen (X := X) (P := P) (n := 2) (Fin.last 2)
  rwa [gen_last] at this

theorem br_lastInv0 (P : C) : Br X P 2 ((lastInv X P ▷ X) ▷ X) := (Br.genInv (X := X) (P := P) (n := 0) 0).whiskerRight.whiskerRight

theorem br_lastInv1 (P : C) : Br X P 2 (lastInv X (P ⊗ X) ▷ X) := by
  have := (Br.genInv (X := X) (P := P) (n := 1) (Fin.last 1)).whiskerRight
  rwa [genInv_last] at this

theorem br_lastInv2 (P : C) : Br X P 2 (lastInv X ((P ⊗ X) ⊗ X)) := by
  have := Br.genInv (X := X) (P := P) (n := 2) (Fin.last 2)
  rwa [genInv_last] at this

theorem genInv_two (P : C) (i : Fin 3) : genInv X P 2 i = (lastInv X P ▷ X) ▷ X ∨
    genInv X P 2 i = lastInv X (P ⊗ X) ▷ X ∨ genInv X P 2 i = lastInv X ((P ⊗ X) ⊗ X) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Or.inr (Or.inr (genInv_last X P 1))
  · rw [genInv_castSucc X P 1 j]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · exact Or.inr (Or.inl (congrArg (· ▷ X) (genInv_last X P 0)))
    · exact Or.inl (congrArg (· ▷ X) (genInv_castSucc X P 0 l))

theorem Br.shift (P : C) {h : rp X (𝟙_ C) 4 ⟶ rp X (𝟙_ C) 4} (hh : Br X (𝟙_ C) 2 h) :
    Br X P 2 (shift X P h) := by
  induction hh with
  | id =>
    have : TensorCategory.BraidingUniversality.shift X P (𝟙 _) = 𝟙 _ := by
      simp [TensorCategory.BraidingUniversality.shift]
    rw [this]; exact Br.id
  | gen i =>
    rcases gen_two (X := X) (𝟙_ C) i with h | h | h <;> rw [h]
    · rw [shift_gen0]; exact br_last0 P
    · rw [shift_gen1]; exact br_last1 P
    · rw [shift_gen2]; exact br_last2 P
  | genInv i =>
    rcases genInv_two (X := X) (𝟙_ C) i with h | h | h <;> rw [h]
    · rw [shift_genInv0]; exact br_lastInv0 P
    · rw [shift_genInv1]; exact br_lastInv1 P
    · rw [shift_genInv2]; exact br_lastInv2 P
  | @comp f g _ _ hf hg =>
    have : TensorCategory.BraidingUniversality.shift X P (f ≫ g) =
        TensorCategory.BraidingUniversality.shift X P f ≫ TensorCategory.BraidingUniversality.shift X P g := by
      simp [TensorCategory.BraidingUniversality.shift]
    rw [this]; exact Br.comp hf hg
  | @add f g _ _ hf hg =>
    have : TensorCategory.BraidingUniversality.shift X P (f + g) =
        TensorCategory.BraidingUniversality.shift X P f + TensorCategory.BraidingUniversality.shift X P g := by
      simp [TensorCategory.BraidingUniversality.shift]
    rw [this]; exact Br.add hf hg
  | @smul c f _ hf =>
    have : TensorCategory.BraidingUniversality.shift X P (c • f) = c • TensorCategory.BraidingUniversality.shift X P f := by
      simp [TensorCategory.BraidingUniversality.shift]
    rw [this]; exact Br.smul c hf

/-- Braids on the last four strands are braids on all strands. -/
theorem Br.of_last_four : ∀ (n : ℕ) {h : rp X (rp X (𝟙_ C) n) 4 ⟶ rp X (rp X (𝟙_ C) n) 4},
    Br X (rp X (𝟙_ C) n) 2 h → Br X (𝟙_ C) (n + 2) h := by
  intro n h hh
  have l0 : Br X (𝟙_ C) (n + 2) ((last X (rp X (𝟙_ C) n) ▷ X) ▷ X) := by
    have : Br X (𝟙_ C) n (last X (rp X (𝟙_ C) n)) := by
      cases n with
      | zero => exact Br.gen 0
      | succ n => rw [← gen_last]; exact Br.gen _
    exact this.whiskerRight.whiskerRight
  have l1 : Br X (𝟙_ C) (n + 2) (last X (rp X (𝟙_ C) (n + 1)) ▷ X) := by
    have : Br X (𝟙_ C) (n + 1) (last X (rp X (𝟙_ C) (n + 1))) := by rw [← gen_last]; exact Br.gen _
    exact this.whiskerRight
  have l2 : Br X (𝟙_ C) (n + 2) (last X (rp X (𝟙_ C) (n + 2))) := by
    have := Br.gen (X := X) (P := 𝟙_ C) (n := n + 2) (Fin.last (n + 2))
    rwa [gen_last] at this
  have m0 : Br X (𝟙_ C) (n + 2) ((lastInv X (rp X (𝟙_ C) n) ▷ X) ▷ X) := by
    have : Br X (𝟙_ C) n (lastInv X (rp X (𝟙_ C) n)) := by
      cases n with
      | zero => exact Br.genInv 0
      | succ n => rw [← genInv_last]; exact Br.genInv _
    exact this.whiskerRight.whiskerRight
  have m1 : Br X (𝟙_ C) (n + 2) (lastInv X (rp X (𝟙_ C) (n + 1)) ▷ X) := by
    have : Br X (𝟙_ C) (n + 1) (lastInv X (rp X (𝟙_ C) (n + 1))) := by rw [← genInv_last]; exact Br.genInv _
    exact this.whiskerRight
  have m2 : Br X (𝟙_ C) (n + 2) (lastInv X (rp X (𝟙_ C) (n + 2))) := by
    have := Br.genInv (X := X) (P := 𝟙_ C) (n := n + 2) (Fin.last (n + 2))
    rwa [genInv_last] at this
  induction hh with
  | id => exact Br.id
  | gen i =>
    rcases gen_two (X := X) (rp X (𝟙_ C) n) i with h | h | h <;> rw [h]
    · exact l0
    · exact l1
    · exact l2
  | genInv i =>
    rcases genInv_two (X := X) (rp X (𝟙_ C) n) i with h | h | h <;> rw [h]
    · exact m0
    · exact m1
    · exact m2
  | comp _ _ hf hg => exact Br.comp hf hg
  | add _ _ hf hg => exact Br.add hf hg
  | smul c _ hf => exact Br.smul c hf

/-- **[Thi26, Lemma 2.1].** If the braids on four strands span `End(X^{⊗ 4})`, then the braids on `n` strands span
`End(X^{⊗ n})` for all `n ≥ 4`. -/
theorem forall_br_of_forall_br_two [TensorCategory.IsSemisimple C] [ExactPairing X X]
    (hocc : ∀ n, ∀ S : C, Simple S → Nonempty (Retract S (rp X (𝟙_ C) (n + 3))))
    (h4 : ∀ h, Br X (𝟙_ C) 2 h) : ∀ n h, Br X (𝟙_ C) (n + 2) h := by
  intro n
  induction n with
  | zero => exact h4
  | succ n ih =>
    intro h
    obtain ⟨m, a, a', rfl⟩ := exists_eq_sum_capCup (rp X (𝟙_ C) (n + 3)) X (hocc n) h
    have hcap : Br X (𝟙_ C) (n + 3) (capCup (rp X (𝟙_ C) (n + 3)) X) := by
      have h1 := Br.shift (rp X (𝟙_ C) (n + 1)) (h4 (capCup ((𝟙_ C ⊗ X) ⊗ X) X))
      rw [shift_capCup] at h1
      exact Br.of_last_four (n + 1) h1
    exact Br.sum _ _ fun i _ => Br.comp (ih (a' i)).whiskerRight
      (Br.comp hcap (ih (a i)).whiskerRight)

end TensorCategory.BraidingUniversality
