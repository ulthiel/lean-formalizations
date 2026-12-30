/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.CoendScalarExt
public import Ulthiel.TensorCategory.CenterDimension
public import Ulthiel.TensorCategory.CenterModular
public import Ulthiel.TensorCategory.ScalarExtensionCenterEquiv

/-!
# The dimension of the center via the coend

Let `C` be a spherical fusion category over a perfect field `k` with `dim(C) ≠ 0`. With the
dimension defined by the coend [BV, Section 3D], [MT, Equation (2.3)], `dim(Z(C)) = dim(C)²`
[BV, Theorem 2.1], [MT, Theorem 2.1], also if `Z(C)` is not split (`coendDim_center`). The
reduction to the split case by scalar extension, below, is our own.

Over an algebraic closure `K` of `k`:
* the dimension of `Z(C) ⊠ K` is the image of that of `Z(C)` (`ScalarExt.coendDim_scalarExt`);
* `Z(C) ⊠ K` is split, so its dimension is `∑ᵢ dim(Xᵢ)²` (`Split.coendDim_eq_globalDim`);
* the equivalence `Z(C) ⊠ K ≃ Z(C ⊠ K)` preserves dimensions (`dim_centerScalarExt`,
  `globalDim_eq_of_equivalence`);
* `dim(Z(C ⊠ K)) = dim(C)²` (`Center.globalDim_center_scalarExt`).

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Idempotents

universe w v u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-! ### Equivalences preserving dimensions -/

section Equivalence

variable (K : Type w) [Field K]
  {D₁ : Type*} [Category D₁] [Abelian D₁] [Linear K D₁] [MonoidalCategory D₁]
  [MonoidalPreadditive D₁] [MonoidalLinear K D₁] [RigidCategory D₁] [PivotalCategory D₁]
  [IsFusion K D₁]
  {D₂ : Type*} [Category D₂] [Abelian D₂] [Linear K D₂] [MonoidalCategory D₂]
  [MonoidalPreadditive D₂] [MonoidalLinear K D₂] [RigidCategory D₂] [PivotalCategory D₂]
  [IsFusion K D₂]

theorem dim_dual_of_isSpherical {D : Type*} [Category D] [Abelian D] [Linear K D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear K D] [RigidCategory D]
    [PivotalCategory D] [IsFusion K D] (h : IsSpherical D) (X : D) : dim K D Xᘁ = dim K D X := by
  rw [dim, dim, ← h X]

/-- An equivalence of spherical fusion categories that preserves dimensions of objects preserves
the dimension. -/
theorem globalDim_eq_of_equivalence (h₁ : IsSpherical D₁) (h₂ : IsSpherical D₂) (Φ : D₁ ⥤ D₂)
    [Φ.IsEquivalence] (hd : ∀ X, dim K D₂ (Φ.obj X) = dim K D₁ X) :
    Center.globalDim (k := K) (C := D₂) = Center.globalDim (k := K) (C := D₁) := by
  let f : SimpleClass D₁ → SimpleClass D₂ := fun i =>
    @SimpleClass.mk _ _ _ (Φ.obj i.rep) (simple_obj Φ i.rep)
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · have := (@SimpleClass.mk_eq_mk_iff _ _ _ _ _ (simple_obj Φ i.rep)
        (simple_obj Φ j.rep)).1 hij
      obtain ⟨e⟩ := this
      exact (SimpleClass.eq_iff i j).2 ⟨Φ.preimageIso e⟩
    · have : Simple (Φ.inv.obj j.rep) := simple_obj Φ.inv j.rep
      refine ⟨SimpleClass.mk (Φ.inv.obj j.rep), ?_⟩
      have : Simple (Φ.obj (SimpleClass.mk (Φ.inv.obj j.rep)).rep) := simple_obj Φ _
      refine (SimpleClass.eq_iff _ j).2 ⟨?_⟩
      exact SimpleClass.repIso _ ≪≫ Φ.mapIso (SimpleClass.repIso _) ≪≫
        Φ.asEquivalence.counitIso.app j.rep
  simp only [Center.globalDim, dim_dual_of_isSpherical K h₁, dim_dual_of_isSpherical K h₂]
  refine (Fintype.sum_bijective f hf _ _ fun i => ?_).symm
  have : Simple (Φ.obj i.rep) := simple_obj Φ i.rep
  rw [show dim K D₂ (f i).rep = dim K D₁ i.rep from
    (dim_of_iso K (SimpleClass.repIso (Φ.obj i.rep))).trans (hd i.rep)]

end Equivalence

/-! ### The center -/

universe u' v'

/-- The left trace is additive in any preadditive pivotal category. -/
theorem leftTrace_add' {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] [RigidCategory D] [PivotalCategory D] {Y : D} (f g : Y ⟶ Y) :
    leftTrace (f + g) = leftTrace f + leftTrace g := by
  simp only [leftTrace, qtrace, Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight,
    Preadditive.comp_add]

section CenterDim

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C] [PivotalCategory C]

/-- Traces are compatible with `Z(C) ⊗ K ⥤ Z(C ⊗ K)`. -/
theorem leftTrace_centerExtendMap {K : Type*} [Field K] [Algebra k K]
    {X : ExtendScalars k K (CategoryTheory.Center C)} (u : X ⟶ X) :
    leftTrace (ExtendScalars.centerExtendMap u) = ExtendScalars.centerExtendMap (leftTrace u) := by
  induction u using ExtendScalars.hom_induction with
  | tmul a h =>
    rw [ExtendScalars.centerExtendMap_tmul, ExtendScalars.leftTrace_tmul,
      ExtendScalars.leftTrace_tmul, ExtendScalars.centerExtendMap_tmul, Center.leftTrace_f]
    rfl
  | add f g hf hg =>
    have e (u : X ⟶ X) : ExtendScalars.centerExtendMap u =
        LinearMap.lTensor K (ExtendScalars.forgetL k C X.as X.as) u := rfl
    rw [e, map_add, leftTrace_add', ← e, ← e, hf, hg, leftTrace_add']
    exact (map_add (LinearMap.lTensor K (ExtendScalars.forgetL k C _ _)) _ _).symm

variable [PerfectField k]

/-- The equivalence `Z(C) ⊠ K ≃ Z(C ⊠ K)` preserves dimensions. -/
theorem dim_centerScalarExt (hD : Center.globalDim (k := k) (C := C) ≠ 0) (K : Type w) [Field K]
    [Algebra k K] [IsAlgClosed K] (P : ScalarExt k K (CategoryTheory.Center C)) :
    letI : IsWeakFusion k (CategoryTheory.Center C) := Induction.isWeakFusion_center k hD
    letI : IsSemisimple (CategoryTheory.Center C) := Center.isSemisimple_center k hD
    letI : IsFusion K (ScalarExt k K (CategoryTheory.Center C)) :=
      ScalarExt.isFusion_of_perfectField_of_isAlgClosed
    letI := ScalarExt.isFusion (k := k) (K := K) (C := C)
    letI : IsFusion K (CategoryTheory.Center (ScalarExt k K C)) :=
      (isWeakFusion_iff_isFusion K _).1 (ScalarExt.isWeakFusion_center hD)
    dim K (CategoryTheory.Center (ScalarExt k K C)) ((centerScalarExt k K C).obj P) =
      dim K (ScalarExt k K (CategoryTheory.Center C)) P := by
  let : IsWeakFusion k (CategoryTheory.Center C) := Induction.isWeakFusion_center k hD
  let : IsSemisimple (CategoryTheory.Center C) := Center.isSemisimple_center k hD
  let : HasFinitelyManySimples (CategoryTheory.Center C) :=
    (IsWeakFusion.toIsWeakMultifusion (k := k) (C := CategoryTheory.Center C)).toHasFinitelyManySimples
  let : IsFusion K (ScalarExt k K (CategoryTheory.Center C)) :=
    ScalarExt.isFusion_of_perfectField_of_isAlgClosed
  let := ScalarExt.isFusion (k := k) (K := K) (C := C)
  let : IsFusion K (CategoryTheory.Center (ScalarExt k K C)) :=
    (isWeakFusion_iff_isFusion K _).1 (ScalarExt.isWeakFusion_center hD)
  rw [dim, dim, toScalar_eq_iff]
  set c := toScalar K (leftDim (ScalarExt k K (CategoryTheory.Center C)) P)
  have hP : leftDim (ScalarExt k K (CategoryTheory.Center C)) P = c • 𝟙 _ :=
    (toScalar_smul K _).symm
  ext
  rw [Center.leftDim_f, KaroubiMonoidal.leftDim_f]
  change leftTrace (ExtendScalars.centerExtendMap P.p) = _
  rw [leftTrace_centerExtendMap, ← KaroubiMonoidal.leftDim_f, hP]
  change ExtendScalars.centerExtendMap
      (show 𝟙_ (ExtendScalars k K (CategoryTheory.Center C)) ⟶ 𝟙_ _ from c • ((1 : K) ⊗ₜ[k] 𝟙 _)) =
    (show 𝟙_ (ExtendScalars k K C) ⟶ 𝟙_ _ from c • ((1 : K) ⊗ₜ[k] 𝟙 _))
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ExtendScalars.centerExtendMap_tmul]
  rfl

/-- **The dimension of the center.** For a spherical fusion category `C` over a perfect field with
`dim(C) ≠ 0`, the dimension of `Z(C)`, defined by its coend, is `dim(C)²`
[BV, Theorem 2.1], [MT, Theorem 2.1]. -/
theorem coendDim_center (hC : IsSpherical C) (hD : Center.globalDim (k := k) (C := C) ≠ 0)
    [HasCoend (dualTensor (CategoryTheory.Center C))] :
    coendDim (CategoryTheory.Center C) =
      (Center.globalDim (k := k) (C := C)) ^ 2 • 𝟙 (𝟙_ (CategoryTheory.Center C)) := by
  let K := AlgebraicClosure k
  let : IsWeakFusion k (CategoryTheory.Center C) := Induction.isWeakFusion_center k hD
  let : IsSemisimple (CategoryTheory.Center C) := Center.isSemisimple_center k hD
  let : HasFinitelyManySimples (CategoryTheory.Center C) :=
    (IsWeakFusion.toIsWeakMultifusion (k := k) (C := CategoryTheory.Center C)).toHasFinitelyManySimples
  let hB : IsFusion K (ScalarExt k K (CategoryTheory.Center C)) :=
    ScalarExt.isFusion_of_perfectField_of_isAlgClosed
  let := ScalarExt.isFusion (k := k) (K := K) (C := C)
  let : IsFusion K (CategoryTheory.Center (ScalarExt k K C)) :=
    (isWeakFusion_iff_isFusion K _).1 (ScalarExt.isWeakFusion_center hD)
  let : IsSemisimple C := isSemisimple_of_isFusion k
  let := centerScalarExt_isEquivalence (k := k) (K := K) (C := C) hD
  let : HasCoend (dualTensor (ScalarExt k K (CategoryTheory.Center C))) :=
    ScalarExt.hasCoend_scalarExt
  have h1 : IsScalar k (𝟙_ (CategoryTheory.Center C)) := IsWeakFusion.isScalar_unit
  have h1K : IsScalar K (𝟙_ (ScalarExt k K (CategoryTheory.Center C))) :=
    IsWeakFusion.isScalar_unit
  have hsph₁ : IsSpherical (ScalarExt k K (CategoryTheory.Center C)) :=
    (isTraceSpherical_iff_isSpherical K _).1
      ((ScalarExt.isTraceSpherical_iff h1 h1K).1 (Center.isTraceSpherical_center (k := k) hC))
  have hsph₂ : IsSpherical (CategoryTheory.Center (ScalarExt k K C)) :=
    Center.isSpherical (ScalarExt.isSpherical hC)
  have hdim : Center.globalDim (k := K) (C := ScalarExt k K (CategoryTheory.Center C)) =
      algebraMap k K (Center.globalDim (k := k) (C := C) ^ 2) := by
    rw [← globalDim_eq_of_equivalence K hsph₁ hsph₂ (centerScalarExt k K C)
      (dim_centerScalarExt hD K)]
    exact Center.globalDim_center_scalarExt hD K
  apply ScalarExt.unitHom_injective (K := K) h1 h1K
  rw [← ScalarExt.coendDim_scalarExt, Split.coendDim_eq_globalDim K, hdim,
    ScalarExt.unitHom_smul_id]

end CenterDim

end TensorCategory
