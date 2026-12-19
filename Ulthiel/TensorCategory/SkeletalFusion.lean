/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalRigid
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# The category of skeletal data is a fusion category

The category of skeletal data `D` is equivalent to the category of families of finite-dimensional
vector spaces indexed by the labels, by sending a family of finite sets `V_c` to the family of
spaces `K^{V_c}`. Hence it is abelian. Its simple objects are the objects `δ_c` with one element at
the label `c`, every object is a direct sum of them, and their endomorphisms are scalars. So the
category of monoidal skeletal data is a fusion category if and only if the data are rigid.
TensorCategories.jl uses this to certify that computed skeletal data define a fusion category
(`SkeletalData.Cat.isFusion`). The proofs are our own.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TensorCategory.SkeletalData.Cat

universe u w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type w} [Field K] {D : SkeletalData K ι}

/-! ### Abelian structure -/

section Abelian

@[simp] private theorem ofHom_hom_hom {V W : Type (max u w)} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup W] [Module K W] [Module.Finite K W] (f : V →ₗ[K] W) :
    (FGModuleCat.ofHom f).hom.hom = f := rfl

variable (D) in
/-- The functor to families of finite-dimensional vector spaces: `V_c ↦ K^{V_c}`. -/
def toFamily : D.Cat ⥤ (Discrete ι ⥤ FGModuleCat.{max u w} K) where
  obj X := Discrete.functor fun c => FGModuleCat.of K (X.V c → K)
  map f := Discrete.natTrans fun c => FGModuleCat.ofHom (Matrix.mulVecLin (f.mat c.as))
  map_id X := by
    ext c v
    simp
  map_comp f g := by
    ext c v
    simp

/-- The functor to families of vector spaces is fully faithful. -/
def toFamilyFullyFaithful : (toFamily D).FullyFaithful where
  preimage α := (⟨fun c => LinearMap.toMatrix' (α.app ⟨c⟩).hom.hom⟩ : Hom _ _)
  map_preimage α := by
    ext ⟨c⟩ v
    exact LinearMap.congr_fun (Matrix.toLin'_toMatrix' (α.app ⟨c⟩).hom.hom) v
  preimage_map f := by
    ext c : 1
    exact LinearMap.toMatrix'_toLin' _

instance : (toFamily D).EssSurj where
  mem_essImage G := by
    let b := fun c : ι => Module.finBasis K (G.obj ⟨c⟩)
    let X : D.Cat := ⟨fun c => ULift.{u} (Fin (Module.finrank K (G.obj ⟨c⟩)))⟩
    refine ⟨X, ⟨Discrete.natIso fun c => ?_⟩⟩
    exact ((LinearEquiv.funCongrLeft K K Equiv.ulift.symm).trans
      (b c.as).equivFun.symm).toFGModuleCatIso

instance : (toFamily D).IsEquivalence where
  faithful := toFamilyFullyFaithful.faithful
  full := toFamilyFullyFaithful.full

/-- The category of skeletal data is abelian, by the equivalence with families of
finite-dimensional vector spaces. -/
instance abelian : Abelian D.Cat := abelianOfEquivalence (toFamily D)

end Abelian

/-! ### Semisimplicity -/

section Semisimple

theorem id_simple_ne_zero (c : ι) : 𝟙 (simple D c) ≠ 0 := fun h => by
  simpa using congrArg (fun f : simple D c ⟶ simple D c =>
    (f : Hom (simple D c) (simple D c)).mat c (pt c) (pt c)) h

theorem exists_pick_comp_ne_zero {Y W : D.Cat} {f : Y ⟶ W} (hf : f ≠ 0) :
    ∃ c y, pick Y c y ≫ f ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  rw [← Category.id_comp f, ← sum_unpick_pick Y]
  simp [Preadditive.sum_comp, h]

instance simple_simple (c : ι) : Simple (simple D c) where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun _ h => id_simple_ne_zero (D := D) c ?_, fun hf => ?_⟩
    · simpa [h] using (IsIso.inv_hom_id f).symm
    obtain ⟨c', y, hy⟩ := exists_pick_comp_ne_zero hf
    obtain rfl : c' = c := by
      by_contra hc
      exact hy (simple_hom_eq_zero _ _ hc _)
    obtain ⟨r, hr⟩ := (isScalar_simple (D := D) c').2 (pick Y c' y ≫ f)
    have hr0 : r ≠ 0 := fun h => hy (by simp [← hr, h])
    have : IsSplitEpi f := ⟨⟨r⁻¹ • pick Y c' y, by
      rw [Linear.smul_comp, ← (hr : r • 𝟙 _ = _), smul_smul, inv_mul_cancel₀ hr0, one_smul]⟩⟩
    exact isIso_of_mono_of_isSplitEpi f

/-- Every simple object is isomorphic to one of the objects `δ_c`. -/
theorem exists_iso_simple (W : D.Cat) [Simple W] : ∃ c, Nonempty (W ≅ simple D c) := by
  obtain ⟨c, w, -⟩ := exists_pick_comp_ne_zero (id_ne_zero W)
  have h : pick W c w ≠ 0 := fun h => id_simple_ne_zero (D := D) c (by
    have := pick_unpick W c w w
    rw [h, zero_comp, ite_eq_left rfl] at this
    exact this.symm)
  have := isIso_of_hom_simple h
  exact ⟨c, ⟨(asIso (pick W c w)).symm⟩⟩

/-- The decomposition of an object into the objects `δ_c`, as a bicone. -/
def decompBicone (W : D.Cat) : Bicone fun t : Σ c, W.V c => simple D t.1 where
  pt := W
  π t := unpick W t.1 t.2
  ι t := pick W t.1 t.2
  ι_π t t' := by
    split_ifs with h
    · subst h
      rw [pick_unpick, ite_eq_left rfl]
      rfl
    · exact pick_unpick_of_ne W t.2 t'.2 h

theorem decompBicone_total (W : D.Cat) :
    ∑ t, (decompBicone W).π t ≫ (decompBicone W).ι t = 𝟙 W := by
  rw [← sum_unpick_pick W, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rfl

instance isSemisimple : IsSemisimple D.Cat where
  exists_iso_biproduct W := by
    let e := Fintype.equivFin (Σ c, W.V c)
    let S : Fin (Fintype.card (Σ c, W.V c)) → D.Cat := fun i => simple D (e.symm i).1
    refine ⟨_, S, fun i => simple_simple _, ⟨?_⟩⟩
    exact biproduct.uniqueUpToIso S ((Bicone.whiskerIsBilimitIff (decompBicone W) e.symm).symm
      (isBilimitOfTotal _ (decompBicone_total W)))

instance hasFinitelyManySimples : HasFinitelyManySimples D.Cat where
  exists_simples := by
    let e := Fintype.equivFin ι
    refine ⟨_, fun i => simple D (e.symm i), fun W _ => ?_⟩
    obtain ⟨c, ⟨f⟩⟩ := exists_iso_simple W
    exact ⟨e c, ⟨f ≪≫ eqToIso (congrArg (simple D) (e.symm_apply_apply c).symm)⟩⟩

instance isSplit : IsSplit K D.Cat where
  isScalar W _ := by
    obtain ⟨c, ⟨f⟩⟩ := exists_iso_simple W
    exact (isScalar_simple c).of_iso f.symm

/-- Morphisms are families of matrices, as vector spaces. -/
def homLinearEquiv (X Y : D.Cat) : (X ⟶ Y) ≃ₗ[K] ∀ c, Matrix (Y.V c) (X.V c) K :=
  { homAddEquiv X Y with map_smul' := fun _ _ => rfl }

instance (X Y : D.Cat) : FiniteDimensional K (X ⟶ Y) :=
  Module.Finite.equiv (homLinearEquiv X Y).symm

end Semisimple

/-! ### Fusion -/

section Fusion

variable [D.IsMonoidal]

instance : Simple (𝟙_ D.Cat) := simple_simple D.unit

/-- The category of rigid monoidal skeletal data is a fusion category. -/
theorem isFusion (hD : D.IsRigid) :
    letI := rigidCategory hD
    IsFusion K D.Cat :=
  letI := rigidCategory hD
  { finiteDimensional_hom := inferInstance
    isScalar_unit := isScalar_simple D.unit }

/-- Rigid monoidal structures on the category of skeletal data exist only for rigid data. -/
theorem isRigid_of_rigidCategory [RigidCategory D.Cat] : D.IsRigid := by
  rw [← catBasis_data (D := D)]
  exact (catBasis_isNormalized (D := D)).isRigid exists_iso_simple

/-- The category of monoidal skeletal data is rigid, and then a fusion category, if and only if
the data are rigid. -/
theorem nonempty_rigidCategory_iff : Nonempty (RigidCategory D.Cat) ↔ D.IsRigid :=
  ⟨fun ⟨_⟩ => isRigid_of_rigidCategory, fun h => ⟨rigidCategory h⟩⟩

end Fusion

end TensorCategory.SkeletalData.Cat
