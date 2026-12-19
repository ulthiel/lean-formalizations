/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Abelian categories from von Neumann regular morphisms

A morphism `f : X ⟶ Y` of a preadditive category is *regular* if there is `g : Y ⟶ X` with
`f ≫ g ≫ f = f`. Let `C` be an idempotent complete preadditive category with finite biproducts in
which every morphism is regular. Then `C` is abelian: the kernel of `f` is the image of the
idempotent `1 - f ≫ g`, its cokernel is the image of `1 - g ≫ f`, and every monomorphism and every
epimorphism splits.

This applies to the idempotent completion of a linear category whose endomorphism algebras are
semisimple, since semisimple rings are von Neumann regular. It shows that the scalar extension
`C ⊠ K` of a semisimple category is abelian (`Ulthiel.TensorCategory.ScalarExtensionFusion`).
The arguments are our own.

## Main definitions

* `CategoryTheory.abelianOfRegular`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Idempotents

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Regular

variable {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (hg : f ≫ g ≫ f = f)

include hg

theorem idem_one_sub_comp_left : (𝟙 X - f ≫ g) ≫ (𝟙 X - f ≫ g) = 𝟙 X - f ≫ g := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    Category.assoc, reassoc_of% hg, sub_self, sub_zero]

theorem idem_one_sub_comp_right : (𝟙 Y - g ≫ f) ≫ (𝟙 Y - g ≫ f) = 𝟙 Y - g ≫ f := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    Category.assoc, hg, sub_self, sub_zero]

variable [IsIdempotentComplete C]

theorem hasKernel_of_regular : HasKernel f := by
  obtain ⟨K, i, r, hir, hri⟩ :=
    IsIdempotentComplete.idempotents_split X _ (idem_one_sub_comp_left f g hg)
  have hi : i ≫ (𝟙 X - f ≫ g) = i := by rw [← hri, ← Category.assoc, hir, Category.id_comp]
  have hw : i ≫ f = 0 := by
    rw [← hi, Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc, hg, sub_self,
      comp_zero]
  refine ⟨⟨⟨KernelFork.ofι i hw, KernelFork.IsLimit.ofι _ _ (fun h _ => h ≫ r) ?_ ?_⟩⟩⟩
  · intro T h hh
    rw [Category.assoc, hri, Preadditive.comp_sub, Category.comp_id, reassoc_of% hh, zero_comp,
      sub_zero]
  · intro T h hh m hm
    rw [← hm, Category.assoc, hir, Category.comp_id]

theorem hasCokernel_of_regular : HasCokernel f := by
  obtain ⟨Q, i, r, hir, hri⟩ :=
    IsIdempotentComplete.idempotents_split Y _ (idem_one_sub_comp_right f g hg)
  have hr : (𝟙 Y - g ≫ f) ≫ r = r := by rw [← hri, Category.assoc, hir, Category.comp_id]
  have hw : f ≫ r = 0 := by
    rw [← hr, ← Category.assoc, Preadditive.comp_sub, Category.comp_id, hg, sub_self, zero_comp]
  refine ⟨⟨⟨CokernelCofork.ofπ r hw, CokernelCofork.IsColimit.ofπ _ _ (fun h _ => i ≫ h) ?_ ?_⟩⟩⟩
  · intro T h hh
    rw [← Category.assoc, hri, Preadditive.sub_comp, Category.id_comp, Category.assoc, hh,
      comp_zero, sub_zero]
  · intro T h hh m hm
    rw [← hm, ← Category.assoc, hir, Category.id_comp]

end Regular

/-- Every element of a semisimple ring is von Neumann regular. -/
theorem IsSemisimpleRing.exists_mul_mul_eq {R : Type*} [Ring R] [IsSemisimpleRing R] (x : R) :
    ∃ y, x * y * x = x := by
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  have hex : e ∈ Ideal.span {x} := hspan ▸ Ideal.subset_span rfl
  have hxe : x ∈ Ideal.span {e} := hspan ▸ Ideal.subset_span rfl
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hex
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hxe
  refine ⟨y, ?_⟩
  calc x * y * x = x * (y * x) := mul_assoc _ _ _
    _ = z * (y * x) * (y * x) := by rw [hz]
    _ = z * ((y * x) * (y * x)) := mul_assoc _ _ _
    _ = x := by rw [he.eq, hz]

omit [Preadditive C] in
/-- If every morphism of `C` is regular, then so is every morphism of `Karoubi C`. -/
theorem Karoubi.exists_comp_comp_eq (h : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {P Q : Karoubi C} (f : P ⟶ Q) : ∃ g : Q ⟶ P, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := h f.f
  refine ⟨⟨Q.p ≫ g ≫ P.p, by simp [Q.idem_assoc, P.idem]⟩, Karoubi.hom_ext _ _ ?_⟩
  simp only [Karoubi.comp_f, Category.assoc, Karoubi.p_comp]
  rw [← Category.assoc f.f Q.p, Karoubi.comp_p, hg]

omit [Preadditive C] in
/-- Regularity is invariant under isomorphisms. -/
theorem regular_of_iso {X Y X' Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') (f : X' ⟶ Y')
    (h : ∃ g : Y ⟶ X, (eX.hom ≫ f ≫ eY.inv) ≫ g ≫ (eX.hom ≫ f ≫ eY.inv) = eX.hom ≫ f ≫ eY.inv) :
    ∃ g : Y' ⟶ X', f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := h
  refine ⟨eY.inv ≫ g ≫ eX.hom, ?_⟩
  have := congrArg (fun t => eX.inv ≫ t ≫ eY.hom) hg
  simpa using this

/-- If all endomorphisms are regular, then so are all morphisms. -/
theorem regular_of_regular_endo [HasBinaryBiproducts C]
    (h : ∀ (Z : C) (F : Z ⟶ Z), ∃ G : Z ⟶ Z, F ≫ G ≫ F = F) {X Y : C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨G, hG⟩ := h (X ⊞ Y) (biprod.fst ≫ f ≫ biprod.inr)
  refine ⟨biprod.inr ≫ G ≫ biprod.fst, ?_⟩
  have := congrArg (fun t => biprod.inl ≫ t ≫ biprod.snd) hG
  simpa using this

variable (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)

include hreg

/-- A monomorphism is split if it is regular. -/
theorem normalMono_of_regular {X Y : C} (m : X ⟶ Y) [Mono m] : Nonempty (NormalMono m) := by
  obtain ⟨g, hg⟩ := hreg m
  have hmg : m ≫ g = 𝟙 X := (cancel_mono m).1 (by rw [Category.assoc, hg, Category.id_comp])
  have hw : m ≫ (𝟙 Y - g ≫ m) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, reassoc_of% hmg, sub_self]
  refine ⟨⟨Y, 𝟙 Y - g ≫ m, hw, KernelFork.IsLimit.ofι _ _ (fun h _ => h ≫ g) ?_ ?_⟩⟩
  · intro T h hh
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hh
    rw [Category.assoc, ← hh]
  · intro T h hh n hn
    rw [← hn, Category.assoc, hmg, Category.comp_id]

/-- An epimorphism is split if it is regular. -/
theorem normalEpi_of_regular {X Y : C} (e : X ⟶ Y) [Epi e] : Nonempty (NormalEpi e) := by
  obtain ⟨g, hg⟩ := hreg e
  have hge : g ≫ e = 𝟙 Y := (cancel_epi e).1 (by rw [hg, Category.comp_id])
  have hw : (𝟙 X - e ≫ g) ≫ e = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hge, Category.comp_id, sub_self]
  refine ⟨⟨X, 𝟙 X - e ≫ g, hw, CokernelCofork.IsColimit.ofπ _ _ (fun h _ => g ≫ h) ?_ ?_⟩⟩
  · intro T h hh
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, Category.assoc] at hh
    exact hh.symm
  · intro T h hh n hn
    rw [← hn, ← Category.assoc, hge, Category.id_comp]

/-- An idempotent complete preadditive category with finite biproducts in which every morphism is
regular is abelian. -/
@[instance_reducible]
def abelianOfRegular [IsIdempotentComplete C] [HasFiniteBiproducts C] : Abelian C where
  normalMonoOfMono m _ := normalMono_of_regular hreg m
  normalEpiOfEpi e _ := normalEpi_of_regular hreg e
  has_kernels := ⟨fun f => by
    obtain ⟨g, hg⟩ := hreg f
    exact hasKernel_of_regular f g hg⟩
  has_cokernels := ⟨fun f => by
    obtain ⟨g, hg⟩ := hreg f
    exact hasCokernel_of_regular f g hg⟩

end CategoryTheory
