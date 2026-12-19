/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.EssentialImage

/-!
# Essential images of functors out of a Karoubi envelope

Let `G : Karoubi A ⥤ B` be fully faithful. Every retract of an object `G P` lies in the essential
image of `G` (`essImage_of_retract`): if `s ≫ r = 𝟙 Z` with `s : Z ⟶ G P`, then `r ≫ s = G e` for an
idempotent `e` of `P`, and `Z` is isomorphic to `G` of the image of `e` in `Karoubi A`.

This is used in `Ulthiel.TensorCategory.ScalarExtensionCenter` to show that the functor
`Z(C) ⊠ K ⥤ Z(C ⊠ K)` is an equivalence. The argument is our own.
-/

@[expose] public noncomputable section

open CategoryTheory Idempotents

namespace CategoryTheory.Idempotents

variable {A B : Type*} [Category A] [Category B]

/-- A retract of an object in the image of a fully faithful functor out of a Karoubi envelope lies
in its essential image. -/
theorem essImage_of_retract (G : Karoubi A ⥤ B) (hG : G.FullyFaithful) {Z : B} {P : Karoubi A}
    (s : Z ⟶ G.obj P) (r : G.obj P ⟶ Z) (hsr : s ≫ r = 𝟙 Z) : G.essImage Z := by
  let e : P ⟶ P := hG.preimage (r ≫ s)
  have he : G.map e = r ≫ s := hG.map_preimage _
  have hidem : e ≫ e = e := hG.map_injective (by
    rw [G.map_comp, he, Category.assoc, reassoc_of% hsr])
  have hf : e.f ≫ e.f = e.f := by rw [← Karoubi.comp_f, hidem]
  let P' : Karoubi A := ⟨P.X, e.f, hf⟩
  let i : P' ⟶ P := ⟨e.f, by
    change e.f ≫ e.f ≫ P.p = e.f
    rw [Karoubi.comp_p, hf]⟩
  let p : P ⟶ P' := ⟨e.f, by
    change P.p ≫ e.f ≫ e.f = e.f
    rw [hf, Karoubi.p_comp]⟩
  have hip : i ≫ p = 𝟙 P' := Karoubi.hom_ext _ _ hf
  have hpi : p ≫ i = e := Karoubi.hom_ext _ _ hf
  refine ⟨P', ⟨{ hom := G.map i ≫ r
                 inv := s ≫ G.map p
                 hom_inv_id := ?_
                 inv_hom_id := ?_ }⟩⟩
  · calc (G.map i ≫ r) ≫ s ≫ G.map p = G.map (i ≫ e ≫ p) := by
          rw [G.map_comp, G.map_comp, he]; simp only [Category.assoc]
      _ = 𝟙 _ := by rw [← hpi, Category.assoc, reassoc_of% hip, hip, G.map_id]
  · calc (s ≫ G.map p) ≫ G.map i ≫ r = s ≫ G.map (p ≫ i) ≫ r := by
          rw [G.map_comp]; simp only [Category.assoc]
      _ = 𝟙 Z := by rw [hpi, he, Category.assoc, reassoc_of% hsr, hsr]

end CategoryTheory.Idempotents
