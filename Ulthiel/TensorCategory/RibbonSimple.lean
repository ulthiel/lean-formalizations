/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Duals
public import Ulthiel.TensorCategory.Fusion
public import Ulthiel.TensorCategory.Ribbon

/-!
# Ribbon structures from simple objects

In a semisimple category, a ribbon structure is determined by its values on simple objects. If the simple objects
are scalar, these values are scalars, and we show which conditions they have to satisfy, see `exists_ribbon`.
This gives the ribbon structure of a unitary braided fusion category (`Ulthiel.TensorCategory.UnitaryRibbon`). The
arguments are our own.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts

section Extend

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- The identity of an object is a sum of morphisms which factor through simple objects. -/
theorem exists_sum_simple {C : Type u} [Category.{v} C] [Abelian C] [IsSemisimple C] (X : C) :
    ∃ (n : ℕ) (A : Fin n → C) (p : ∀ i, X ⟶ A i) (j : ∀ i, A i ⟶ X), (∀ i, Simple (A i)) ∧
      ∑ i, p i ≫ j i = 𝟙 X := by
  obtain ⟨n, A, hA, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  refine ⟨n, A, fun i => e.hom ≫ biproduct.π A i, fun i => biproduct.ι A i ≫ e.inv, hA, ?_⟩
  have h : e.hom ≫ (∑ i, biproduct.π A i ≫ biproduct.ι A i) ≫ e.inv = 𝟙 X := by
    rw [biproduct.total]; simp
  rw [Preadditive.sum_comp, Preadditive.comp_sum] at h
  simpa using h

theorem simple_hom_ext [IsSemisimple C] {X Y : C} {f g : X ⟶ Y}
    (h : ∀ (S : C) [Simple S] (s : S ⟶ X), s ≫ f = s ≫ g) : f = g := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  rw [← cancel_epi e.inv]
  apply biproduct.hom_ext'
  intro i
  have := hS i
  simpa using h (S i) (biproduct.ι S i ≫ e.inv)

variable (t : C → k)

/-- An endomorphism of `X` acts by the scalar `t S` on the part belonging to a simple object `S`. -/
def ActsBy (X : C) (h : X ⟶ X) : Prop := ∀ (S : C) [Simple S] (s : S ⟶ X), s ≫ h = t S • s

variable {t}

theorem ActsBy.unique [IsSemisimple C] {X : C} {h h' : X ⟶ X} (H : ActsBy t X h) (H' : ActsBy t X h') :
    h = h' := simple_hom_ext fun S _ s => by rw [H S s, H' S s]

variable (t) in
theorem exists_actsBy [IsSemisimple C] (ht : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → t S = t T)
    (X : C) : ∃ h : X ⟶ X, ActsBy t X h := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  refine ⟨e.hom ≫ biproduct.map (fun i => t (S i) • 𝟙 (S i)) ≫ e.inv, fun T _ s => ?_⟩
  rw [← cancel_mono e.hom]
  apply biproduct.hom_ext
  intro i
  have := hS i
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, biproduct.map_π, Linear.comp_smul,
    Linear.smul_comp]
  by_cases h0 : s ≫ e.hom ≫ biproduct.π S i = 0
  · rw [h0]; simp
  · have := isIso_of_hom_simple h0
    rw [ht T (S i) inferInstance inferInstance ⟨asIso (s ≫ e.hom ≫ biproduct.π S i)⟩]

end Extend

section Ribbon

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k) in
theorem mate_smul [RightRigidCategory C] {X Y : C} (c : k) (f : X ⟶ Y) : (c • f)ᘁ = c • fᘁ := by
  simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

theorem mate_sum [RightRigidCategory C] {ι : Type*} (s : Finset ι) {X Y : C} (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ := by
  simp only [rightAdjointMate, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

variable [BraidedCategory C] [RigidCategory C] (t : C → k)

/-- A ribbon structure is determined by the twists of simple objects. -/
theorem exists_ribbon [IsSemisimple C] (h0 : ∀ S : C, Simple S → t S ≠ 0)
    (hiso : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → t S = t T)
    (htensor : ∀ S X Y : C, Simple S → Simple X → Simple Y → ∀ f : S ⟶ X ⊗ Y,
      (t X * t Y) • (f ≫ (β_ X Y).hom ≫ (β_ Y X).hom) = t S • f)
    (hdual : ∀ X : C, Simple X → t Xᘁ = t X) :
    ∃ r : RibbonStructure C, ∀ X : C, Simple X → (r.twist X).hom = t X • 𝟙 X := by
  choose θ hθ using exists_actsBy t hiso
  have hinv : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → (t S)⁻¹ = (t T)⁻¹ :=
    fun S T a b c => by rw [hiso S T a b c]
  choose θ' hθ' using exists_actsBy (fun S => (t S)⁻¹) hinv
  have hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f := fun {X Y} f => simple_hom_ext fun S _ s => by
    rw [← Category.assoc, hθ Y S, ← Category.assoc, hθ X S, Linear.smul_comp]
  let tw : ∀ X : C, X ≅ X := fun X =>
    { hom := θ X
      inv := θ' X
      hom_inv_id := simple_hom_ext fun S _ s => by
        rw [← Category.assoc, hθ X S, Linear.smul_comp, hθ' X S, smul_smul, mul_inv_cancel₀ (h0 S ‹_›), one_smul,
          Category.comp_id]
      inv_hom_id := simple_hom_ext fun S _ s => by
        rw [← Category.assoc, hθ' X S, Linear.smul_comp, hθ X S, smul_smul, inv_mul_cancel₀ (h0 S ‹_›), one_smul,
          Category.comp_id] }
  have htw : ∀ X Y : C, θ (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ X ⊗ₘ θ Y) := by
    intro X Y
    refine (hθ (X ⊗ Y)).unique fun S _ s => ?_
    obtain ⟨n, A, p, j, hA, hp⟩ := exists_sum_simple X
    obtain ⟨m, B, p', j', hB, hp'⟩ := exists_sum_simple Y
    have hs : s = ∑ i, ∑ l, (s ≫ (p i ⊗ₘ p' l)) ≫ (j i ⊗ₘ j' l) := by
      have h1 : (𝟙 X ⊗ₘ 𝟙 Y) = ∑ i, ∑ l, (p i ⊗ₘ p' l) ≫ (j i ⊗ₘ j' l) := by
        rw [← hp, ← hp', sum_tensor]
        simp only [tensor_sum, tensorHom_comp_tensorHom]
      calc s = s ≫ (𝟙 X ⊗ₘ 𝟙 Y) := by simp
        _ = _ := by rw [h1]; simp [Preadditive.comp_sum]
    have key : ∀ i l, ((s ≫ (p i ⊗ₘ p' l)) ≫ (j i ⊗ₘ j' l)) ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ X ⊗ₘ θ Y) =
        t S • ((s ≫ (p i ⊗ₘ p' l)) ≫ (j i ⊗ₘ j' l)) := by
      intro i l
      have := hA i
      have := hB l
      generalize s ≫ (p i ⊗ₘ p' l) = f
      have h2 : (j i ⊗ₘ j' l) ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ X ⊗ₘ θ Y) =
          (t (A i) * t (B l)) • ((β_ (A i) (B l)).hom ≫ (β_ (B l) (A i)).hom ≫ (j i ⊗ₘ j' l)) := by
        rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
          tensorHom_comp_tensorHom, hθ X (A i), hθ Y (B l)]
        simp [tensorHom_def, smul_smul, mul_comm]
      have h3 := htensor S (A i) (B l) inferInstance inferInstance inferInstance f
      calc _ = ((t (A i) * t (B l)) • (f ≫ (β_ (A i) (B l)).hom ≫ (β_ (B l) (A i)).hom)) ≫ (j i ⊗ₘ j' l) := by
            rw [Category.assoc, h2]; simp
        _ = _ := by rw [h3]; simp
    rw [hs]
    simp only [Preadditive.sum_comp, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => key i l
  refine ⟨{ twist := tw, twist_naturality := hnat, twist_tensor := htw, twist_dual := ?_ }, ?_⟩
  · intro X
    change (θ X)ᘁ = θ Xᘁ
    refine ActsBy.unique (t := t) (fun S _ s => ?_) (hθ Xᘁ)
    obtain ⟨n, A, p, j, hA, hp⟩ := exists_sum_simple X
    have hs : s = ∑ i, (s ≫ (j i)ᘁ) ≫ (p i)ᘁ := by
      calc s = s ≫ (𝟙 X)ᘁ := by simp
        _ = _ := by rw [← hp, mate_sum, Preadditive.comp_sum]; simp [comp_rightAdjointMate]
    have key : ∀ i, ((s ≫ (j i)ᘁ) ≫ (p i)ᘁ) ≫ (θ X)ᘁ = t S • ((s ≫ (j i)ᘁ) ≫ (p i)ᘁ) := by
      intro i
      have := hA i
      have h2 : (p i)ᘁ ≫ (θ X)ᘁ = t (A i) • (p i)ᘁ := by
        have hA' : θ (A i) = t (A i) • 𝟙 (A i) := by simpa using hθ (A i) (A i) (𝟙 _)
        rw [← comp_rightAdjointMate, ← hnat, hA', Linear.comp_smul, Category.comp_id, mate_smul]
      rw [Category.assoc, h2, Linear.comp_smul]
      by_cases h3 : s ≫ (j i)ᘁ = 0
      · rw [h3]; simp
      · have := isIso_of_hom_simple h3
        rw [hiso S (A i)ᘁ inferInstance inferInstance ⟨asIso (s ≫ (j i)ᘁ)⟩, hdual (A i) inferInstance]
    rw [hs]
    simp only [Preadditive.sum_comp, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => key i
  · intro X _
    change θ X = t X • 𝟙 X
    simpa using hθ X X (𝟙 X)

end Ribbon
end TensorCategory
