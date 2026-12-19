/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Induction
public import Ulthiel.TensorCategory.CenterPivotal
public import Ulthiel.TensorCategory.ScalarExtensionPivotal

/-!
# The dimension of the center

Let `C` be a pivotal fusion category over `k` with `dim(C) ≠ 0`. If the center `Z(C)` is split,
then `dim(Z(C)) = dim(C)²` [BV, Theorem 2.1], [MT, Theorem 2.1].

Write `d(X)` for the dimension and `d*(X) = d(X*)` for the right dimension, and let `X_i` be the
simple objects of `C` and `R` those of `Z(C)`. The proof, which is our own, compares
multiplicities through the adjunction `Hom_{Z(C)}(R, I(X_i)) ≅ Hom_C(F(R), X_i)`:
```
dim Z(C) = ∑_R d(R) d*(R) = ∑_R ∑_i [F(R) : X_i] d(X_i) d*(R)
         = ∑_i d(X_i) ∑_R [I(X_i) : R] d*(R) = ∑_i d(X_i) d*(I(X_i)) = ∑_i d(X_i) dim(C) d*(X_i),
```
since `I(X_i) = ⨁_j X_j ⊗ X_i ⊗ X_j*` has right dimension `∑_j d*(X_j) d*(X_i) d(X_j)`. Dimensions
and right dimensions in `Z(C)` are those in `C`.

The dimension of a fusion category is only defined if it is split. If `Z(C)` is not split, the
statement applies after scalar extension: `dim(Z(C ⊠ K)) = dim(C)²` for algebraically closed `K`.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Module

universe w v u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

section RightDim

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFusion k C]

variable (C) in
/-- The right dimension of an object as an element of `k`. -/
def rdim (X : C) : k := toScalar k (rightDim C X)

theorem rdim_eq_dim_dual (X : C) : rdim k C X = dim k C Xᘁ := by
  rw [rdim, dim, rightDim_eq_leftDim_dual_of_isFusion k]

theorem rdim_of_iso {X Y : C} (e : X ≅ Y) : rdim k C X = rdim k C Y := by
  rw [rdim, rdim, rightDim_of_iso e]

theorem leftDim_biproduct' {J : Type*} [Fintype J] [DecidableEq J] (S : J → C) :
    leftDim C (⨁ S) = ∑ q, leftDim C (S q) := by
  have h : 𝟙 (⨁ S) = ∑ q, biproduct.π S q ≫ biproduct.ι S q := biproduct.total.symm
  rw [leftDim, h]
  change leftTraceHom _ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change leftTrace _ = _
  rw [leftTrace_comp, biproduct.ι_π_self]
  rfl

theorem rightDim_biproduct' {J : Type*} [Fintype J] [DecidableEq J] (S : J → C) :
    rightDim C (⨁ S) = ∑ q, rightDim C (S q) := by
  have h : 𝟙 (⨁ S) = ∑ q, biproduct.π S q ≫ biproduct.ι S q := biproduct.total.symm
  rw [rightDim, h]
  change rightTraceHom _ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change rightTrace _ = _
  rw [rightTrace_comp, biproduct.ι_π_self]
  rfl

theorem dim_biproduct' {J : Type*} [Fintype J] [DecidableEq J] (S : J → C) :
    dim k C (⨁ S) = ∑ q, dim k C (S q) := by
  rw [dim, leftDim_biproduct', toScalar_sum]
  rfl

theorem rdim_biproduct' {J : Type*} [Fintype J] [DecidableEq J] (S : J → C) :
    rdim k C (⨁ S) = ∑ q, rdim k C (S q) := by
  rw [rdim, rightDim_biproduct', toScalar_sum]
  rfl

theorem rdim_tensor (X Y : C) : rdim k C (X ⊗ Y) = rdim k C X * rdim k C Y := by
  rw [rdim_eq_dim_dual, rdim_eq_dim_dual, rdim_eq_dim_dual, dim_of_iso k (rightDualTensorIso X Y),
    dim_tensor, mul_comm]

theorem rdim_dual (X : C) : rdim k C Xᘁ = dim k C X := by
  rw [rdim_eq_dim_dual, dim_of_iso k (pivot X).symm]

/-- The right dimension in terms of multiplicities. -/
theorem rdim_eq_sum (X : C) : rdim k C X = ∑ i, (mult k X i : k) * rdim k C i.rep := by
  have := isSemisimple_of_isFusion k (C := C)
  rw [eq_sum_mult (k := k) (rdim k C) (fun e => rdim_of_iso k e)
    (fun S _ => by classical exact rdim_biproduct' k S) X]
  simp [nsmul_eq_mul]

end RightDim

namespace Induction

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C]

local postfix:max "ᵛ" => HasRightDual.rightDual

variable [PivotalCategory C]

/-- `dim(I(V)) = dim(C) dim(V)`. -/
theorem dim_obj (V : C) :
    dim k C (obj V) = Center.globalDim (k := k) (C := C) * dim k C V := by
  rw [dim_biproduct', Center.globalDim, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dim_tensor, dim_tensor]
  ring

/-- `d*(I(V)) = dim(C) d*(V)`. -/
theorem rdim_obj (V : C) :
    rdim k C (obj V) = Center.globalDim (k := k) (C := C) * rdim k C V := by
  rw [rdim_biproduct', Center.globalDim, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rdim_tensor, rdim_tensor, rdim_dual, rdim_eq_dim_dual k j.rep]
  ring

end Induction

namespace Center

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C] [PivotalCategory C]
  [IsFusion k (CategoryTheory.Center C)]

open Induction

/-- Dimensions in the center are dimensions in `C`. -/
theorem dim_center (Zc : CategoryTheory.Center C) :
    dim k (CategoryTheory.Center C) Zc = dim k C Zc.1 := by
  rw [dim, toScalar_eq_iff]
  ext
  rw [leftDim_f]
  exact (toScalar_smul k (leftDim C Zc.1)).symm

/-- Right dimensions in the center are right dimensions in `C`. -/
theorem rdim_center (Zc : CategoryTheory.Center C) :
    rdim k (CategoryTheory.Center C) Zc = rdim k C Zc.1 := by
  rw [rdim, toScalar_eq_iff]
  ext
  rw [rightDim, rightTrace_f]
  exact (toScalar_smul k (rightDim C Zc.1)).symm

/-- The multiplicity of a simple object `R` of `Z(C)` in `I(X_i)` is that of `X_i` in `F(R)`. -/
theorem mult_induced (i : SimpleClass C) (R : SimpleClass (CategoryTheory.Center C)) :
    mult k (induced k i.rep) R = mult k R.rep.1 i := by
  have := isSemisimple_of_isFusion k (C := C)
  unfold mult
  rw [(adjLinearEquiv (k := k) i.rep R.rep).finrank_eq]
  exact finrank_hom_symm k _ _

/-- If the center of a pivotal fusion category `C` with `dim(C) ≠ 0` is split, then
`dim(Z(C)) = dim(C)²` [BV, Theorem 2.1], [MT, Theorem 2.1]. -/
theorem globalDim_center :
    globalDim (k := k) (C := CategoryTheory.Center C) = globalDim (k := k) (C := C) ^ 2 := by
  have hR (R : SimpleClass (CategoryTheory.Center C)) :
      dim k (CategoryTheory.Center C) R.rep * dim k (CategoryTheory.Center C) R.repᘁ =
        ∑ i : SimpleClass C, dim k C i.rep *
          ((mult k (induced k i.rep) R : k) * rdim k (CategoryTheory.Center C) R.rep) := by
    rw [← rdim_eq_dim_dual, dim_center, dim_eq_sum k R.rep.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mult_induced]
    ring
  have hI (i : SimpleClass C) :
      ∑ R : SimpleClass (CategoryTheory.Center C),
        (mult k (induced k i.rep) R : k) * rdim k (CategoryTheory.Center C) R.rep =
          globalDim (k := k) (C := C) * rdim k C i.rep := by
    rw [← rdim_eq_sum, rdim_center]
    exact rdim_obj k i.rep
  rw [globalDim, Finset.sum_congr rfl fun R _ => hR R, Finset.sum_comm]
  simp only [← Finset.mul_sum, hI]
  rw [sq, globalDim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rdim_eq_dim_dual]
  ring

end Center

namespace Center

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C] [PivotalCategory C]

/-- For algebraically closed `K`, `dim(Z(C ⊠ K)) = dim(C)²` if `dim(C) ≠ 0`. -/
theorem globalDim_center_scalarExt (hD : globalDim (k := k) (C := C) ≠ 0) (K : Type*) [Field K]
    [Algebra k K] [IsAlgClosed K] :
    letI := ScalarExt.isFusion (k := k) (K := K) (C := C)
    letI : IsFusion K (CategoryTheory.Center (ScalarExt k K C)) :=
      (isWeakFusion_iff_isFusion K _).1 (ScalarExt.isWeakFusion_center hD)
    globalDim (k := K) (C := CategoryTheory.Center (ScalarExt k K C)) =
      algebraMap k K (globalDim (k := k) (C := C) ^ 2) := by
  let _ := ScalarExt.isFusion (k := k) (K := K) (C := C)
  let _ : IsFusion K (CategoryTheory.Center (ScalarExt k K C)) :=
    (isWeakFusion_iff_isFusion K _).1 (ScalarExt.isWeakFusion_center hD)
  rw [globalDim_center K, ScalarExt.globalDim_eq, map_pow]

end Center

end TensorCategory
