/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Pivotal

/-!
# Pivotal functors

A monoidal functor `F` maps the exact pairing `(X, X*)` to an exact pairing `(F X, F(X*))`.
Comparing it with the chosen dual of `F X` gives the *duality transformation*
`ξ̃_X : F(X*) ≅ F(X)*`. A monoidal functor between pivotal categories *preserves the pivotal
structure* if `ξ̃_{X*} ∘ F(a_X) = (ξ̃_X)* ∘ a_{F X}` for all `X` [NS, Section 1]. We call such a
functor pivotal. The dimension criterion below shows that the equivalence of a fusion category with
the category of its skeletal data is pivotal (`Ulthiel.TensorCategory.SkeletalPivotal`), one of the
checks of TensorCategories.jl.

## Main results

* `map_qtrace`: monoidal functors preserve traces up to the duality transformation
  [NS, Lemma 6.1].
* `IsPivotalFunctorAt.map_leftTrace`: pivotal functors preserve left traces.
* `isPivotalFunctorAt_of_decomp`, `isPivotalFunctorAt_of_leftDim`: a monoidal functor that
  preserves the dimensions of a family of objects with scalar endomorphisms and nonzero
  dimension is pivotal at all their finite direct sums. This is the argument of
  [NS, Corollary 6.2].

## Reference

* [NS] S.-H. Ng, P. Schauenburg, *Higher Frobenius-Schur indicators for pivotal categories*,
  Contemp. Math. 441 (2007), 63–90.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The image `(F X, F Y)` of an exact pairing `(X, Y)` under a monoidal functor, with
`coev = ξ⁻¹ ∘ F(coev) ∘ ε` and `ev = η ∘ F(ev) ∘ ξ` [NS, Section 1]. -/
@[instance_reducible]
def mapExactPairing (X Y : C) [ExactPairing X Y] : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    rw [Functor.Monoidal.map_associator_inv']
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Functor.Monoidal.whiskerLeft_δ_μ_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc,
      μ_natural_right_assoc, δ_natural_left_assoc]
    rw [← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc,
      ExactPairing.coevaluation_evaluation, Functor.map_comp_assoc,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_leftUnitor_inv]
    simp
  evaluation_coevaluation' := by
    rw [Functor.Monoidal.map_associator']
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Functor.Monoidal.whiskerLeft_δ_μ_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc,
      μ_natural_left_assoc, δ_natural_right_assoc]
    rw [← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc,
      ExactPairing.evaluation_coevaluation, Functor.map_comp_assoc,
      Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv]
    simp

/-- The evaluation of one exact pairing, transported along the comparison isomorphism of right
duals, is the evaluation of the other. -/
theorem evaluation_rightDualIso {E : Type*} [Category E] [MonoidalCategory E] {X Y₁ Y₂ : E}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation E _ _ X Y₂ p₂ =
      @ExactPairing.evaluation E _ _ X Y₁ p₁ := by
  have := @rightAdjointMate_comp_evaluation E _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simpa [rightDualIso] using this

variable [RightRigidCategory C] [RightRigidCategory D]

/-- The duality transformation `ξ̃_X : F(X*) ≅ F(X)*` of a monoidal functor: the comparison
isomorphism between the dual `F(X*)` of `F X` given by `mapExactPairing` and the chosen dual
[NS, Section 1]. -/
def dualityIso (X : C) : F.obj Xᘁ ≅ (F.obj X)ᘁ :=
  rightDualIso (mapExactPairing F X Xᘁ) inferInstance

@[reassoc]
theorem coevaluation_dualityIso (X : C) :
    η_ (F.obj X) (F.obj X)ᘁ ≫ F.obj X ◁ (dualityIso F X).inv =
      ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ := by
  have h := coevaluation_rightDualIso (mapExactPairing F X Xᘁ)
    (inferInstance : ExactPairing (F.obj X) (F.obj X)ᘁ)
  change (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ F.obj X ◁ (dualityIso F X).hom = η_ _ _ at h
  rw [← h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem dualityIso_evaluation (X : C) :
    (dualityIso F X).hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F :=
  evaluation_rightDualIso _ _

/-- The duality transformation is natural [NS, Section 1]. -/
theorem map_rightAdjointMate_comp_dualityIso {X Y : C} (f : X ⟶ Y) :
    F.map (rightAdjointMate f) ≫ (dualityIso F X).hom =
      (dualityIso F Y).hom ≫ rightAdjointMate (F.map f) := by
  let := mapExactPairing F Y Yᘁ
  have e : ∀ h : F.obj Yᘁ ⟶ (F.obj X)ᘁ, h ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      F.obj Yᘁ ◁ F.map f ≫ ε_ (F.obj Y) (F.obj Yᘁ) →
      pairingMate (F.obj X)ᘁ (F.obj Yᘁ) (F.map f) = h :=
    fun h hh => (pairingMate_eq_iff _ _).mpr hh
  have hev : ε_ (F.obj Y) (F.obj Yᘁ) = μ F Yᘁ Y ≫ F.map (ε_ Y Yᘁ) ≫ η F := rfl
  rw [← e (F.map (rightAdjointMate f) ≫ (dualityIso F X).hom),
    e ((dualityIso F Y).hom ≫ rightAdjointMate (F.map f))]
  · rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, dualityIso_evaluation, hev]
  · rw [comp_whiskerRight, Category.assoc, dualityIso_evaluation, μ_natural_left_assoc,
      ← F.map_comp_assoc, rightAdjointMate_comp_evaluation, F.map_comp_assoc,
      ← μ_natural_right_assoc, hev]

/-- **Monoidal functors preserve traces** [NS, Lemma 6.1]: for `b : X ⟶ X**`,
`F(Tr(b)) = Tr((ξ̃_X⁻¹)* ∘ ξ̃_{X*} ∘ F(b))`, where `F(Tr(b))` is read in `End(𝟙)` through the unit
isomorphism of `F`. -/
theorem map_qtrace {X : C} (b : X ⟶ (Xᘁ)ᘁ) :
    ε F ≫ F.map (qtrace b) ≫ η F =
      qtrace (F.map b ≫ (dualityIso F Xᘁ).hom ≫ ((dualityIso F X).inv)ᘁ) := by
  rw [qtrace, qtrace, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    coevaluation_dualityIso_assoc, dualityIso_evaluation]
  simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.map_whiskerRight]

variable [PivotalCategory C] [PivotalCategory D]

/-- A monoidal functor between pivotal categories *preserves the pivotal structure at `X`* if
`ξ̃_{X*} ∘ F(a_X) = (ξ̃_X)* ∘ a_{F X}` [NS, Section 1]. -/
def IsPivotalFunctorAt (X : C) : Prop :=
  F.map (pivot X).hom ≫ (dualityIso F Xᘁ).hom =
    (pivot (F.obj X)).hom ≫ rightAdjointMate (dualityIso F X).hom

/-- A monoidal functor between pivotal categories is *pivotal* if it preserves the pivotal
structure at every object [NS, Section 1]. -/
def IsPivotalFunctor : Prop := ∀ X : C, IsPivotalFunctorAt F X

/-- The pivotal structure of the source, transported by `F`: `(ξ̃_X⁻¹)* ∘ ξ̃_{X*} ∘ F(a_X)`. -/
def mapPivot (X : C) : F.obj X ⟶ ((F.obj X)ᘁ)ᘁ :=
  F.map (pivot X).hom ≫ (dualityIso F Xᘁ).hom ≫ rightAdjointMate (dualityIso F X).inv

omit [RightRigidCategory C] [RightRigidCategory D] [PivotalCategory C] [PivotalCategory D] in
theorem rightAdjointMate_hom_inv {E : Type*} [Category E] [MonoidalCategory E] {A B : E}
    [HasRightDual A] [HasRightDual B] (e : A ≅ B) :
    rightAdjointMate e.hom ≫ rightAdjointMate e.inv = 𝟙 _ := by
  rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]

omit [RightRigidCategory C] [RightRigidCategory D] [PivotalCategory C] [PivotalCategory D] in
theorem rightAdjointMate_inv_hom {E : Type*} [Category E] [MonoidalCategory E] {A B : E}
    [HasRightDual A] [HasRightDual B] (e : A ≅ B) :
    rightAdjointMate e.inv ≫ rightAdjointMate e.hom = 𝟙 _ := by
  rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

/-- `F` is pivotal at `X` if and only if the transported pivotal structure is `a_{F X}`. -/
theorem isPivotalFunctorAt_iff (X : C) :
    IsPivotalFunctorAt F X ↔ mapPivot F X = (pivot (F.obj X)).hom := by
  unfold IsPivotalFunctorAt mapPivot
  constructor
  · intro h
    rw [← Category.assoc, h, Category.assoc, rightAdjointMate_hom_inv, Category.comp_id]
  · intro h
    rw [← h, Category.assoc, Category.assoc, rightAdjointMate_inv_hom, Category.comp_id]

omit [PivotalCategory D] in
/-- The transported pivotal structure is natural. -/
theorem map_comp_mapPivot {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ mapPivot F Y = mapPivot F X ≫ rightAdjointMate (rightAdjointMate (F.map f)) := by
  have h1 := map_rightAdjointMate_comp_dualityIso F f
  have h2 : (dualityIso F Y).inv ≫ F.map (rightAdjointMate f) =
      rightAdjointMate (F.map f) ≫ (dualityIso F X).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold mapPivot
  rw [← F.map_comp_assoc, pivot_naturality, F.map_comp_assoc,
    reassoc_of% (map_rightAdjointMate_comp_dualityIso F (rightAdjointMate f)),
    ← comp_rightAdjointMate, h2, comp_rightAdjointMate]
  simp only [Category.assoc]

/-- **Pivotal functors preserve left traces.** -/
theorem IsPivotalFunctorAt.map_leftTrace {X : C} (h : IsPivotalFunctorAt F X) (f : X ⟶ X) :
    ε F ≫ F.map (leftTrace f) ≫ η F = leftTrace (F.map f) := by
  rw [leftTrace, map_qtrace, F.map_comp_assoc, ← mapPivot, (isPivotalFunctorAt_iff F X).mp h,
    leftTrace]

/-- If `X` is a finite direct sum of objects at which `F` is pivotal, then `F` is pivotal at `X`. -/
theorem isPivotalFunctorAt_of_decomp [Preadditive C] [Preadditive D] [F.Additive] {X : C}
    {ι : Type*} [Fintype ι] {T : ι → Type*} [∀ c, Fintype (T c)] {S : ι → C}
    (i : ∀ c, T c → (S c ⟶ X)) (q : ∀ c, T c → (X ⟶ S c))
    (hsum : ∑ c, ∑ t, q c t ≫ i c t = 𝟙 X) (h : ∀ c, IsPivotalFunctorAt F (S c)) :
    IsPivotalFunctorAt F X := by
  rw [isPivotalFunctorAt_iff]
  have key : ∀ c t, F.map (q c t ≫ i c t) ≫ mapPivot F X =
      F.map (q c t ≫ i c t) ≫ (pivot (F.obj X)).hom := by
    intro c t
    rw [F.map_comp, Category.assoc, map_comp_mapPivot, ← Category.assoc,
      (isPivotalFunctorAt_iff F _).mp (h c), Category.assoc, ← pivot_naturality, Category.assoc]
  calc mapPivot F X = F.map (𝟙 X) ≫ mapPivot F X := by rw [F.map_id, Category.id_comp]
    _ = F.map (𝟙 X) ≫ (pivot (F.obj X)).hom := by
      rw [← hsum, F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun t _ => key c t
    _ = _ := by rw [F.map_id, Category.id_comp]

/-- **A dimension criterion.** Let `F S` have scalar endomorphisms and nonzero dimension. If `F`
preserves the dimension of `S`, then `F` is pivotal at `S`. This is the argument of
[NS, Corollary 6.2]: the transported pivotal structure differs from `a_{F S}` by a scalar, and
the traces of both are `dim S`. -/
theorem isPivotalFunctorAt_of_leftDim {K : Type*} [Field K] [Preadditive D] [Linear K D]
    [MonoidalPreadditive D] [MonoidalLinear K D] {S : C}
    (hS : ∀ g : F.obj S ⟶ F.obj S, ∃ c : K, g = c • 𝟙 _)
    (hd : leftDim D (F.obj S) ≠ 0)
    (hdim : ε F ≫ F.map (leftDim C S) ≫ η F = leftDim D (F.obj S)) :
    IsPivotalFunctorAt F S := by
  rw [isPivotalFunctorAt_iff]
  obtain ⟨c, hc⟩ := hS (mapPivot F S ≫ (pivot (F.obj S)).inv)
  have hm : mapPivot F S = c • (pivot (F.obj S)).hom := by
    rw [← Category.id_comp (pivot (F.obj S)).hom, ← Linear.smul_comp, ← hc]
    simp
  have htr : c • leftDim D (F.obj S) = leftDim D (F.obj S) := by
    have e1 : leftDim C S = qtrace (pivot S).hom := by rw [leftDim, leftTrace, Category.id_comp]
    have e2 : leftDim D (F.obj S) = qtrace (pivot (F.obj S)).hom := by
      rw [leftDim, leftTrace, Category.id_comp]
    conv_rhs => rw [← hdim]
    rw [e1, map_qtrace]
    change _ = qtrace (mapPivot F S)
    rw [hm, e2]
    simp [qtrace]
  have hc1 : c = 1 := by
    have : (c - 1) • leftDim D (F.obj S) = 0 := by rw [sub_smul, htr, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hd)
  rw [hm, hc1, one_smul]

end TensorCategory
