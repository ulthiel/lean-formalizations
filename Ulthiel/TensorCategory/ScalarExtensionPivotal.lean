/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.ScalarExtensionFusion
public import Ulthiel.TensorCategory.KaroubiPivotal
public import Ulthiel.TensorCategory.PivotalFusion
public import Ulthiel.TensorCategory.Induction

/-!
# Scalar extension of pivotal and spherical fusion categories

Let `C` be a pivotal fusion category over `k` and `K/k` a field extension. The pivotal structure of
`C` gives one on `C ⊗ K` (`Ulthiel.TensorCategory.ScalarExtension`) and hence on its Karoubi
envelope `C ⊠ K` (`Ulthiel.TensorCategory.KaroubiPivotal`). Traces in `C ⊠ K` are computed in `C`:
the left trace of `a ⊗ f` is `a ⊗ Tr^L(f)`. In particular, if `C` is spherical, then so is `C ⊠ K`.
This is needed to compare dimensions and modularity of `C` and of `C ⊠ K`, see
`Ulthiel.TensorCategory.ScalarExtensionModular` and `Ulthiel.TensorCategory.CenterDimension`. The
arguments are our own.

## Main results

* `TensorCategory.ScalarExt.isSpherical`: the scalar extension of a spherical fusion category is
  spherical.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Idempotents TensorProduct MonoidalCategory

universe w₁ w₂ v u

namespace TensorCategory

variable {k : Type w₁} [Field k] {K : Type w₂} [Field K] [Algebra k K]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C]

namespace ScalarExt

attribute [-instance] hasRightDualUnit

/-- If left traces in `C` are invariant under taking mates, so are left traces in `C ⊗ K`. -/
theorem leftTrace_rightAdjointMate_extendScalars
    (h : ∀ {X : C} (f : X ⟶ X), leftTrace f = leftTrace (fᘁ)) {X : ExtendScalars k K C}
    (f : X ⟶ X) : leftTrace f = leftTrace (fᘁ) := by
  induction f using ExtendScalars.hom_induction with
  | add f g hf hg =>
    rw [ExtendScalars.rightAdjointMate_add]
    simp only [leftTrace, qtrace, Preadditive.add_comp, ExtendScalars.add_whiskerRight',
      Preadditive.comp_add] at hf hg ⊢
    rw [hf, hg]
  | tmul a f =>
    rw [ExtendScalars.rightAdjointMate_tmul, ExtendScalars.leftTrace_tmul,
      ExtendScalars.leftTrace_tmul, h f]

/-- The scalar extension of a spherical fusion category is spherical. -/
theorem isSpherical [IsFusion k C] (hC : IsSpherical C) : IsSpherical (ScalarExt k K C) := by
  intro P
  ext
  rw [KaroubiMonoidal.leftDim_f, KaroubiMonoidal.leftDim_f]
  refine leftTrace_rightAdjointMate_extendScalars (fun f => ?_) P.p
  rw [leftTrace_eq_rightTrace (k := k) hC, rightTrace_eq_leftTrace_dual (pivot_unit k)]

/-- The left dimension of an object of `C` in `C ⊠ K`. -/
theorem leftDim_ofExt_f (Z : C) :
    (leftDim (ScalarExt k K C) (ofExt (⟨Z⟩ : ExtendScalars k K C))).f =
      (show 𝟙_ (ExtendScalars k K C) ⟶ 𝟙_ _ from (1 : K) ⊗ₜ[k] leftDim C Z) :=
  (KaroubiMonoidal.leftDim_f _).trans (ExtendScalars.leftTrace_tmul (X := ⟨Z⟩) 1 (𝟙 Z))

omit [PivotalCategory C] in
/-- The right dual of an object of `C` in `C ⊠ K`. -/
theorem rightDual_ofExt (Z : C) :
    (ofExt (⟨Z⟩ : ExtendScalars k K C))ᘁ = ofExt (⟨Zᘁ⟩ : ExtendScalars k K C) := by
  change (⟨_, rightAdjointMate (𝟙 _), _⟩ : ScalarExt k K C) = ⟨_, 𝟙 _, _⟩
  congr 1
  exact rightAdjointMate_id

variable [IsFusion k C]

set_option linter.overlappingInstances false

/-- The dimension of an object of `C` in `C ⊠ K` is its dimension in `C`. -/
theorem dim_ofExt (Z : C) :
    letI := ScalarExt.isFusion (k := k) (K := K) (C := C)
    dim K (ScalarExt k K C) (ofExt (⟨Z⟩ : ExtendScalars k K C)) = algebraMap k K (dim k C Z) := by
  let _ := ScalarExt.isFusion (k := k) (K := K) (C := C)
  rw [dim, toScalar_eq_iff]
  ext
  rw [leftDim_ofExt_f, KaroubiMonoidal.smul_f, Karoubi.id_f, ← toScalar_smul k (leftDim C Z)]
  change (1 : K) ⊗ₜ[k] (dim k C Z • 𝟙 (𝟙_ C)) = algebraMap k K (dim k C Z) • ((1 : K) ⊗ₜ[k] 𝟙 _)
  rw [TensorProduct.tmul_smul]
  exact (algebraMap_smul K (dim k C Z) _).symm

instance (i : SimpleClass C) : Simple (ofExt (ExtendScalars.simpleRep k K i)) :=
  simple_ofExt (IsSplit.isScalar (k := k) i.rep)

variable (k K C) in
/-- The simple objects of `C ⊠ K` are those of `C`. -/
def simpleClassMap (i : SimpleClass C) : SimpleClass (ScalarExt k K C) :=
  SimpleClass.mk (ofExt (ExtendScalars.simpleRep k K i))

omit [PivotalCategory C] in
theorem simpleClassMap_bijective : Function.Bijective (simpleClassMap k K C) := by
  refine ⟨fun i j hij => ?_, fun j => ?_⟩
  · obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff).1 hij
    by_contra hne
    have h0 : e.hom.f = 0 :=
      (ExtendScalars.homOrthogonal_simpleRep (k := k) (K := K) hne).elim _ _
    apply id_ne_zero (ofExt (ExtendScalars.simpleRep k K i))
    rw [← e.hom_inv_id, show e.hom = 0 from Karoubi.hom_ext _ _ h0, zero_comp]
  · obtain ⟨i, ⟨e⟩⟩ := exists_iso_ofExt (k := k) (K := K) j.rep
    exact ⟨i, by rw [simpleClassMap, ← SimpleClass.mk_rep j, SimpleClass.mk_eq_mk_iff]; exact ⟨e.symm⟩⟩

/-- The dimension of `C ⊠ K` is the dimension of `C`. -/
theorem globalDim_eq :
    letI := ScalarExt.isFusion (k := k) (K := K) (C := C)
    Center.globalDim (k := K) (C := ScalarExt k K C) =
      algebraMap k K (Center.globalDim (k := k) (C := C)) := by
  let _ := ScalarExt.isFusion (k := k) (K := K) (C := C)
  rw [Center.globalDim, Center.globalDim, map_sum]
  refine (Fintype.sum_bijective _ simpleClassMap_bijective _ _ fun i => ?_).symm
  let e := SimpleClass.repIso (ofExt (ExtendScalars.simpleRep k K i))
  have h1 := dim_of_iso K e
  have h2 : dim K (ScalarExt k K C) (SimpleClass.mk (ofExt (ExtendScalars.simpleRep k K i))).repᘁ =
      dim K (ScalarExt k K C) (ofExt (ExtendScalars.simpleRep k K i))ᘁ := by
    rw [dim, dim, ← rightDim_eq_leftDim_dual_of_isFusion K,
      ← rightDim_eq_leftDim_dual_of_isFusion K, rightDim_of_iso e]
  rw [map_mul, simpleClassMap, h1, h2, rightDual_ofExt]
  change _ = dim K (ScalarExt k K C) (ofExt ⟨i.rep⟩) * dim K (ScalarExt k K C) (ofExt ⟨i.repᘁ⟩)
  rw [dim_ofExt, dim_ofExt]

/-- If `dim(C) ≠ 0`, the center of `C ⊠ K` is a weak fusion category over `K`. -/
theorem isWeakFusion_center (hD : Center.globalDim (k := k) (C := C) ≠ 0) :
    IsWeakFusion K (CategoryTheory.Center (ScalarExt k K C)) := by
  let _ := ScalarExt.isFusion (k := k) (K := K) (C := C)
  refine Induction.isWeakFusion_center K ?_
  rw [globalDim_eq]
  exact (map_ne_zero _).2 hD

set_option linter.overlappingInstances false in
/-- If `k` is perfect and `dim(C) ≠ 0`, the scalar extension `𝒵(C) ⊠ K` of the center is a weak
fusion category over `K`. -/
theorem isWeakFusion_scalarExtCenter [PerfectField k]
    (hD : Center.globalDim (k := k) (C := C) ≠ 0) :
    letI := Center.isSemisimple_center k hD
    IsWeakFusion K (ScalarExt k K (CategoryTheory.Center C)) := by
  let _ := Center.isSemisimple_center k hD
  let _ := Induction.isWeakFusion_center k hD
  exact ScalarExt.isWeakFusion_of_perfectField

end ScalarExt

end TensorCategory
