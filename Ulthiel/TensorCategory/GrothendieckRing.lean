/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Duals
public import Ulthiel.TensorCategory.FusionRing
public import Ulthiel.TensorCategory.Multiplicity
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The Grothendieck ring of a multifusion category

Let `C` be a multifusion category over a field `k`, with simple objects `X i` up to isomorphism.
Its Grothendieck ring has the basis `[X i]` and the multiplication

  `[X i] [X j] = [X i ⊗ X j] = ∑ l, [X i ⊗ X j : X l] [X l]`,

see [EGNO, Section 4.5]. The coefficients are the *fusion rules* of `C` [EGNO, Remark 4.5.3]. Since
`C` is split and semisimple, `[X : X l] = dim_k Hom(X l, X)`. The Grothendieck ring carries the
Frobenius–Perron dimensions of a fusion category (`Ulthiel.TensorCategory.FPdimCategory`), and
the dimension of a pivotal fusion category is a character of it
(`Ulthiel.TensorCategory.PivotalFusion`).

## Main results

* `TensorCategory.grothendieckRing`: the fusion rules of a multifusion category form a multifusion
  ring [EGNO, Proposition 4.9.1]. The involution is `X i ↦ X i*`.
* `TensorCategory.isUnital_grothendieckRing`: for a fusion category it is a fusion ring.
* `TensorCategory.toElem_tensor`: the class `[X]` of an object is multiplicative.
* `TensorCategory.nonempty_iso_dual_dual`: `X** ≅ X` for simple `X` [EGNO, Proposition 4.8.1].
* `TensorCategory.tensorLeftHomLinearEquiv`, `TensorCategory.tensorRightHomLinearEquiv`: Frobenius
  reciprocity, `Hom(Y* ⊗ X, Z) ≅ Hom(X, Y ⊗ Z)` and `Hom(X ⊗ Y, Z) ≅ Hom(X, Z ⊗ Y*)` as `k`-linear
  isomorphisms, cf. [EGNO, Proposition 2.10.8].

## Comparison with the literature

* [EGNO, Sections 4.8, 4.9] assume that `k` is algebraically closed. We only assume that the
  category is split. Neither the characteristic of `k` nor simplicity of the unit is assumed,
  except for `isUnital_grothendieckRing`.
* EGNO defines the Grothendieck ring for every multiring category, through composition series.
  We only consider multifusion categories, where `[X : X l] = dim_k Hom(X l, X)`.
* The involution uses the dual `Xᘁ` of Mathlib, which is the left dual `X*` of EGNO, see
  `Ulthiel.TensorCategory.Duals`. By [EGNO, Proposition 4.8.1] the other dual gives the same
  involution.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Module Finset

universe w v u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts

section Reciprocity

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Frobenius reciprocity `Hom(Y' ⊗ X, Z) ≅ Hom(X, Y ⊗ Z)` for an exact pairing of `Y` and `Y'`, as a
`k`-linear isomorphism. -/
def tensorLeftHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (Y' ⊗ X ⟶ Z) ≃ₗ[k] (X ⟶ Y ⊗ Z) :=
  { tensorLeftHomEquiv X Y Y' Z with
    map_add' := fun f g => by simp [tensorLeftHomEquiv]
    map_smul' := fun c f => by simp [tensorLeftHomEquiv] }

/-- Frobenius reciprocity `Hom(X ⊗ Y, Z) ≅ Hom(X, Z ⊗ Y')` for an exact pairing of `Y` and `Y'`, as a
`k`-linear isomorphism. -/
def tensorRightHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (X ⊗ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z ⊗ Y') :=
  { tensorRightHomEquiv X Y Y' Z with
    map_add' := fun f g => by simp [tensorRightHomEquiv]
    map_smul' := fun c f => by simp [tensorRightHomEquiv] }

end Reciprocity

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphisms of the unit commute (Eckmann–Hilton). -/
theorem unit_endo_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have h := whisker_exchange f g
  simp only [id_whiskerLeft, whiskerRight_id, Category.assoc, unitors_equal, unitors_inv_equal,
    Iso.inv_hom_id_assoc] at h
  simpa using h.symm

variable (k : Type w) [Field k] [Abelian C] [Linear k C] [IsSemisimple C] [IsSplit k C]

/-- A simple object occurs at most once in the unit. -/
theorem finrank_hom_unit_le_one (S : C) [Simple S] : finrank k (S ⟶ 𝟙_ C) ≤ 1 := by
  by_cases h : ∀ v : S ⟶ 𝟙_ C, v = 0
  · have : Subsingleton (S ⟶ 𝟙_ C) := ⟨fun v w => by rw [h v, h w]⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact zero_le_one
  push Not at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha⟩ := exists_comp_eq_id v hv
  refine finrank_le_one v fun w => ?_
  obtain ⟨c, hc⟩ := (IsSplit.isScalar (k := k) S).2 (w ≫ a)
  replace hc : w ≫ a = c • 𝟙 S := hc.symm
  refine ⟨c, ?_⟩
  -- Compare the commuting endomorphisms `a ≫ v` and `a ≫ w` of the unit.
  have h1 : (a ≫ v) ≫ (a ≫ w) = a ≫ w := by
    rw [Category.assoc, ← Category.assoc v, ha, Category.id_comp]
  have h2 : (a ≫ w) ≫ (a ≫ v) = c • (a ≫ v) := by
    rw [Category.assoc, ← Category.assoc w, hc]
    simp
  have h3 : a ≫ w = c • (a ≫ v) := by rw [← h1, unit_endo_comm, h2]
  calc c • v = v ≫ (c • (a ≫ v)) := by rw [Linear.comp_smul, ← Category.assoc, ha, Category.id_comp]
    _ = w := by rw [← h3, ← Category.assoc, ha, Category.id_comp]

end Unit

section Grothendieck

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsMultifusion k C]

open SimpleClass

/-- The dual of an isomorphism. -/
def dualIso {X Y : C} (e : X ≅ Y) : Xᘁ ≅ Yᘁ :=
  (@asIso _ _ _ _ (pairingMate Xᘁ Yᘁ e.hom) (isIso_pairingMate e.hom)).symm

variable {k}

theorem finrank_hom_dual_dual (X : C) [Simple X] : finrank k (X ⟶ (Xᘁ)ᘁ) = 1 := by
  calc finrank k (X ⟶ (Xᘁ)ᘁ) = finrank k (X ⟶ 𝟙_ C ⊗ (Xᘁ)ᘁ) :=
        (Linear.homCongr k (Iso.refl X) (λ_ _).symm).finrank_eq
    _ = finrank k (X ⊗ Xᘁ ⟶ 𝟙_ C) := (tensorRightHomLinearEquiv k X Xᘁ (Xᘁ)ᘁ (𝟙_ C)).finrank_eq.symm
    _ = finrank k (𝟙_ C ⟶ X ⊗ Xᘁ) := finrank_hom_comm _ _
    _ = finrank k (Xᘁ ⊗ 𝟙_ C ⟶ Xᘁ) := (tensorLeftHomLinearEquiv k (𝟙_ C) X Xᘁ Xᘁ).finrank_eq.symm
    _ = finrank k (Xᘁ ⟶ Xᘁ) := (Linear.homCongr k (ρ_ _) (Iso.refl _)).finrank_eq
    _ = 1 := by rw [finrank_hom_simple k]; simp [Nonempty.intro (Iso.refl Xᘁ)]

variable (k) in
include k in
/-- The double dual of a simple object is isomorphic to it [EGNO, Proposition 4.8.1]. -/
theorem nonempty_iso_dual_dual (X : C) [Simple X] : Nonempty (X ≅ (Xᘁ)ᘁ) := by
  have h := finrank_hom_dual_dual (k := k) X
  rw [finrank_hom_simple k] at h
  by_contra hn
  simp [hn] at h

/-- The multiplicity of a simple object in a tensor product with a fixed right factor. -/
theorem mult_tensor_left (A Y : C) (l : SimpleClass C) :
    mult k (A ⊗ Y) l = ∑ i, mult k A i * mult k (i.rep ⊗ Y) l :=
  eq_sum_mult (k := k) (fun A => mult k (A ⊗ Y) l)
    (fun e => mult_of_iso (whiskerRightIso e Y) l)
    (fun S _ => by
      rw [mult_of_iso (rightDistributor S Y), mult_biproduct]) A

/-- The multiplicity of a simple object in a tensor product with a fixed left factor. -/
theorem mult_tensor_right (Y A : C) (l : SimpleClass C) :
    mult k (Y ⊗ A) l = ∑ i, mult k A i * mult k (Y ⊗ i.rep) l :=
  eq_sum_mult (k := k) (fun A => mult k (Y ⊗ A) l)
    (fun e => mult_of_iso (whiskerLeftIso Y e) l)
    (fun S _ => by
      rw [mult_of_iso (leftDistributor Y S), mult_biproduct]) A

/-- The class of the dual. -/
def dualClass (i : SimpleClass C) : SimpleClass C := mk (i.rep)ᘁ

theorem dualClass_rep (i : SimpleClass C) : Nonempty ((dualClass i).rep ≅ (i.rep)ᘁ) :=
  ⟨repIso _⟩

variable (k) in
include k in
theorem nonempty_iso_dual_iff (i j : SimpleClass C) :
    Nonempty ((i.rep)ᘁ ≅ j.rep) ↔ i = dualClass j := by
  rw [dualClass, eq_mk_iff]
  constructor
  · rintro ⟨e⟩
    obtain ⟨d⟩ := nonempty_iso_dual_dual k i.rep
    exact ⟨d ≪≫ dualIso e⟩
  · rintro ⟨e⟩
    obtain ⟨d⟩ := nonempty_iso_dual_dual k j.rep
    exact ⟨dualIso e ≪≫ d.symm⟩

omit [MonoidalLinear k C] [IsMultifusion k C] in
/-- The multiplicity of the dual of a simple object. -/
theorem mult_dualClass (A : C) (l : SimpleClass C) :
    mult k A (dualClass l) = finrank k ((l.rep)ᘁ ⟶ A) :=
  (Linear.homCongr k (repIso _) (Iso.refl A)).finrank_eq

theorem finrank_hom_unit (X : C) : finrank k (𝟙_ C ⟶ X) = ∑ l, mult k (𝟙_ C) l * mult k X l :=
  finrank_hom_eq_sum _ _

variable (k C) in
/-- The Grothendieck ring of a multifusion category, described by its fusion rules
[EGNO, Definition 4.5.2, Proposition 4.9.1]. -/
def grothendieckRing : MultifusionRing (SimpleClass C) where
  N i j l := mult k (i.rep ⊗ j.rep) l
  unit i := mult k (𝟙_ C) i
  dual := dualClass
  assoc i j p l := by
    rw [← mult_tensor_left, ← mult_tensor_right]
    exact mult_of_iso (α_ _ _ _) l
  unit_mul j l := by
    rw [← mult_tensor_left, mult_of_iso (λ_ _), mult_rep]
    simp only [eq_comm]
  mul_unit j l := by
    rw [← mult_tensor_right, mult_of_iso (ρ_ _), mult_rep]
    simp only [eq_comm]
  dual_dual i := by
    rw [eq_comm, ← nonempty_iso_dual_iff k]
    obtain ⟨e⟩ := dualClass_rep i
    exact ⟨e.symm⟩
  N_dual i j l := by
    obtain ⟨ei⟩ := dualClass_rep i
    obtain ⟨ej⟩ := dualClass_rep j
    obtain ⟨dl⟩ := nonempty_iso_dual_dual k l.rep
    set Xi := i.rep
    set Xj := j.rep
    set Xl := l.rep
    calc mult k ((dualClass j).rep ⊗ (dualClass i).rep) (dualClass l)
        = finrank k (Xlᘁ ⟶ Xjᘁ ⊗ Xiᘁ) := by
          rw [mult_dualClass]
          exact (Linear.homCongr k (Iso.refl _) (ej ⊗ᵢ ei)).finrank_eq
      _ = finrank k (Xjᘁ ⊗ Xiᘁ ⟶ Xlᘁ) := finrank_hom_comm _ _
      _ = finrank k (Xiᘁ ⟶ Xj ⊗ Xlᘁ) := (tensorLeftHomLinearEquiv k _ _ _ _).finrank_eq
      _ = finrank k (Xj ⊗ Xlᘁ ⟶ Xiᘁ) := finrank_hom_comm _ _
      _ = finrank k (Xj ⟶ Xiᘁ ⊗ (Xlᘁ)ᘁ) := (tensorRightHomLinearEquiv k _ _ _ _).finrank_eq
      _ = finrank k (Xj ⟶ Xiᘁ ⊗ Xl) :=
          (Linear.homCongr k (Iso.refl _) (whiskerLeftIso _ dl.symm)).finrank_eq
      _ = finrank k (Xiᘁ ⊗ Xl ⟶ Xj) := finrank_hom_comm _ _
      _ = finrank k (Xl ⟶ Xi ⊗ Xj) := (tensorLeftHomLinearEquiv k _ _ _ _).finrank_eq
      _ = mult k (Xi ⊗ Xj) l := rfl
  tau i j := by
    calc ∑ l with mult k (𝟙_ C) l ≠ 0, mult k (i.rep ⊗ j.rep) l
        = ∑ l, mult k (𝟙_ C) l * mult k (i.rep ⊗ j.rep) l := by
          rw [sum_filter]
          refine sum_congr rfl fun l _ => ?_
          have := finrank_hom_unit_le_one k l.rep
          change _ = finrank k (l.rep ⟶ 𝟙_ C) * _
          split_ifs with h
          · rw [show finrank k (l.rep ⟶ 𝟙_ C) = 1 by unfold mult at h; omega, one_mul]
          · rw [show finrank k (l.rep ⟶ 𝟙_ C) = 0 by unfold mult at h; omega, zero_mul]
      _ = finrank k (𝟙_ C ⟶ i.rep ⊗ j.rep) := (finrank_hom_unit _).symm
      _ = finrank k ((i.rep)ᘁ ⊗ 𝟙_ C ⟶ j.rep) :=
          (tensorLeftHomLinearEquiv k _ _ _ _).finrank_eq.symm
      _ = finrank k ((i.rep)ᘁ ⟶ j.rep) := (Linear.homCongr k (ρ_ _) (Iso.refl _)).finrank_eq
      _ = if i = dualClass j then 1 else 0 := by
          rw [finrank_hom_simple k]
          by_cases h : i = dualClass j
          · have h' := (nonempty_iso_dual_iff k i j).mpr h
            rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
          · have h' := mt (nonempty_iso_dual_iff k i j).mp h
            rw [ite_eq_right_of_eq_false _ _ (eq_false h),
              ite_eq_right_of_eq_false _ _ (eq_false h')]

/-- The class `[X] = ∑ i, [X : X i] [X i]` of an object in the Grothendieck ring. -/
def toElem (X : C) : (grothendieckRing k C).Elem :=
  (grothendieckRing k C).coeff.symm fun i => mult k X i

variable (k) in
theorem coeff_toElem (X : C) (i : SimpleClass C) :
    (grothendieckRing k C).coeff (toElem X) i = mult k X i := by
  simp [toElem]

variable (k) in
theorem toElem_of_iso {X Y : C} (e : X ≅ Y) : toElem (k := k) X = toElem Y :=
  (grothendieckRing k C).ext fun i => by simp [coeff_toElem, mult_of_iso e]

variable (k) in
theorem toElem_rep (i : SimpleClass C) : toElem (k := k) i.rep = (grothendieckRing k C).basis i :=
  (grothendieckRing k C).ext fun j => by simp [coeff_toElem, MultifusionRing.coeff_basis, mult_rep]

variable (k C) in
theorem toElem_unit : toElem (k := k) (𝟙_ C) = 1 :=
  (grothendieckRing k C).ext fun i => by
    rw [coeff_toElem, MultifusionRing.coeff_one]
    rfl

variable (k) in
/-- The class of a tensor product is the product of the classes. -/
theorem toElem_tensor (X Y : C) : toElem (k := k) (X ⊗ Y) = toElem X * toElem Y :=
  (grothendieckRing k C).ext fun l => by
    rw [MultifusionRing.coeff_mul, coeff_toElem, mult_tensor_left]
    simp_rw [mult_tensor_right (A := Y), coeff_toElem]
    push_cast
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change _ = _ * _ * (mult k (i.rep ⊗ j.rep) l : ℤ)
    ring

end Grothendieck

section Fusion

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusion k C]

open SimpleClass

/-- The Grothendieck ring of a fusion category is a fusion ring. -/
theorem isUnital_grothendieckRing : (grothendieckRing k C).IsUnital :=
  ⟨mk (𝟙_ C), fun i => mult_simple (𝟙_ C) i⟩

end Fusion

end TensorCategory
