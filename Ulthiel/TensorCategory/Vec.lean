/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Fusion
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Vector spaces

The category of finite-dimensional vector spaces over a field is a fusion category
[EGNO, Example 4.1.2]. Mathlib only chooses duals on one side; the duals on the other side come from
the symmetric braiding. It is the basic example for the definitions of
`Ulthiel.TensorCategory.Fusion`.

## References

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type u) [Field k]

/-- The category of finite-dimensional vector spaces over `k`. -/
abbrev Vec := FGModuleCat.{u} k

namespace Vec

instance : RigidCategory (Vec k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k}

theorem isScalar_unit : IsScalar k (𝟙_ (Vec k)) := by
  constructor
  · intro a b hab
    have := congrArg (fun f : 𝟙_ (Vec k) ⟶ 𝟙_ (Vec k) => f.hom.hom (1 : k)) hab
    change a • (1 : k) = b • (1 : k) at this
    simpa using this
  · intro f
    refine ⟨f.hom.hom (1 : k), ?_⟩
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring (R := k) (M₃ := k)
    change (f.hom.hom (1 : k) : k) • (1 : k) = f.hom.hom (1 : k)
    simp

/-- A basis gives an isomorphism with a direct sum of copies of the unit. -/
theorem exists_iso_biproduct_unit (X : Vec k) :
    ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ (Vec k)) := by
  let n := Module.finrank k X
  let b : Module.Basis (Fin n) k X := Module.finBasis k X
  let ι (i : Fin n) : 𝟙_ (Vec k) ⟶ X :=
    FGModuleCat.ofHom (V := k) (W := X) (LinearMap.toSpanSingleton k X (b i))
  let π (i : Fin n) : X ⟶ 𝟙_ (Vec k) := FGModuleCat.ofHom (V := X) (W := k) (b.coord i)
  have hιπ (i j : Fin n) : ι i ≫ π j = if i = j then 𝟙 _ else 0 := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring (R := k) (M₃ := k)
    change b.coord j ((1 : k) • b i) = _
    rw [one_smul]
    split_ifs with h
    · subst h
      change b.coord i (b i) = (1 : k)
      simp
    · change b.coord j (b i) = (0 : k)
      simp [Module.Basis.coord_apply, h]
  have htotal : ∑ i, π i ≫ ι i = 𝟙 X := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let Φ : (X ⟶ X) →+ (X →ₗ[k] X) :=
      { toFun := fun f => f.hom.hom, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hsum : (∑ i, π i ≫ ι i).hom.hom = ∑ i, (π i ≫ ι i).hom.hom := map_sum Φ _ _
    rw [hsum, LinearMap.sum_apply]
    exact b.sum_repr x
  refine ⟨n, ⟨⟨biproduct.lift π, biproduct.desc ι, ?_, ?_⟩⟩⟩
  · rw [biproduct.lift_desc, htotal]
  · apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp,
      hιπ, biproduct.ι_π, eqToHom_refl, dite_eq_ite]

/-- The unit is simple. -/
instance simple_unit : Simple (𝟙_ (Vec k)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · rintro hf rfl
      have h0 : 𝟙 (𝟙_ (Vec k)) = 0 := by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (Vec k)), comp_zero]
      exact one_ne_zero (α := k) ((isScalar_unit (k := k)).1 (by simp [h0]))
    · intro hf
      obtain ⟨n, ⟨e⟩⟩ := exists_iso_biproduct_unit Y
      have : ∃ i, biproduct.ι (fun _ : Fin n => 𝟙_ (Vec k)) i ≫ e.inv ≫ f ≠ 0 := by
        by_contra! h
        apply hf
        have h1 : e.inv ≫ f = 0 := by
          apply biproduct.hom_ext'
          intro i
          rw [h i, comp_zero]
        rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, h1, comp_zero]
      obtain ⟨i, hi⟩ := this
      let j : 𝟙_ (Vec k) ⟶ Y := biproduct.ι (fun _ : Fin n => 𝟙_ (Vec k)) i ≫ e.inv
      replace hi : j ≫ f ≠ 0 := by simpa only [j, Category.assoc] using hi
      obtain ⟨a, ha⟩ := (isScalar_unit (k := k)).2 (j ≫ f)
      change a • 𝟙 _ = _ at ha
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hi (by rw [← ha, zero_smul])
      have : IsSplitEpi f := IsSplitEpi.mk' ⟨a⁻¹ • j, by
        rw [Linear.smul_comp, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
      exact isIso_of_mono_of_isSplitEpi f

/-- Every simple object is isomorphic to the unit. -/
theorem nonempty_iso_unit (X : Vec k) [Simple X] : Nonempty (X ≅ 𝟙_ (Vec k)) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_biproduct_unit X
  have : ∃ i, e.hom ≫ biproduct.π (fun _ : Fin n => 𝟙_ (Vec k)) i ≠ 0 := by
    by_contra! h
    apply id_ne_zero X
    have h1 : e.hom = 0 := by
      apply biproduct.hom_ext
      intro i
      rw [h i, zero_comp]
    rw [← e.hom_inv_id, h1, zero_comp]
  obtain ⟨i, hi⟩ := this
  have := isIso_of_hom_simple hi
  exact ⟨asIso (e.hom ≫ biproduct.π _ i)⟩

/-- Finite-dimensional vector spaces form a fusion category [EGNO, Example 4.1.2]. -/
instance isFusion : IsFusion k (Vec k) where
  exists_iso_biproduct X := by
    obtain ⟨n, h⟩ := exists_iso_biproduct_unit X
    exact ⟨n, _, fun _ => simple_unit, h⟩
  exists_simples := ⟨1, fun _ => 𝟙_ _, fun X _ => ⟨0, nonempty_iso_unit X⟩⟩
  finiteDimensional_hom X Y := inferInstance
  isScalar_unit := isScalar_unit
  isScalar X _ := by
    obtain ⟨e⟩ := nonempty_iso_unit X
    exact isScalar_unit.of_iso e.symm

end Vec

end TensorCategory
