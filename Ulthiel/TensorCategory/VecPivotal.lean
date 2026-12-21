/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Vec
public import Ulthiel.TensorCategory.PivotalFusion

/-!
# The pivotal structure on vector spaces

The canonical isomorphism `X ≅ X**` of a finite-dimensional vector space is a pivotal structure
on `Vec k`, see [EGNO, Example 4.7.10]. It is spherical, and the dimension of `X` is
`dim_k X` as an element of `k`. It is the basic example for the definitions of
`Ulthiel.TensorCategory.Pivotal`.

The mate of a linear map is its transpose, see `rightAdjointMate_eq`.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe u

namespace TensorCategory.Vec

attribute [-instance] hasRightDualUnit

variable {k : Type u} [Field k]

/-- Morphisms out of a tensor product are determined on pure tensors. -/
theorem tensor_hom_ext {X Y Z : Vec k} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x : X) (y : Y), f.hom.hom (x ⊗ₜ y) = g.hom.hom (x ⊗ₜ y)) : f = g := by
  apply FGModuleCat.hom_ext
  exact TensorProduct.ext' h

/-- The mate of a linear map is its transpose. -/
theorem rightAdjointMate_eq {X Y : Vec k} (f : X ⟶ Y) :
    fᘁ = FGModuleCat.ofHom (V := Module.Dual k Y) (W := Module.Dual k X) f.hom.hom.dualMap := by
  apply whiskerRight_evaluation_injective (A := X) (A' := Xᘁ)
  rw [rightAdjointMate_comp_evaluation]
  apply tensor_hom_ext
  intro φ x
  rfl

/-- The canonical isomorphism `X ≅ X**` [EGNO, Example 4.7.10]. -/
def pivotIso (X : Vec k) : X ≅ (Xᘁ)ᘁ := (Module.evalEquiv k X).toFGModuleCatIso

theorem pivotIso_naturality {X Y : Vec k} (f : X ⟶ Y) :
    f ≫ (pivotIso Y).hom = (pivotIso X).hom ≫ (fᘁ)ᘁ := by
  rw [rightAdjointMate_eq (rightAdjointMate f), rightAdjointMate_eq f]
  apply FGModuleCat.hom_ext
  ext x
  rfl

/-- Elements of the dual of a tensor product given by the inverse of `(X ⊗ Y)* ≅ Y* ⊗ X*`. -/
theorem rightDualTensorIso_inv_apply (X Y : Vec k) (ψ : Module.Dual k Y) (χ : Module.Dual k X)
    (x : X) (y : Y) :
    ((rightDualTensorIso X Y).inv.hom.hom (ψ ⊗ₜ χ)).toFun (x ⊗ₜ y) =
      χ x * ψ y := by
  have h := pairingMate_comp_evaluation (A' := (X ⊗ Y)ᘁ) (B' := Yᘁ ⊗ Xᘁ) (𝟙 (X ⊗ Y))
  have h2 := congrArg (fun g : (Yᘁ ⊗ Xᘁ) ⊗ (X ⊗ Y) ⟶ 𝟙_ (Vec k) => g.hom.hom ((ψ ⊗ₜ χ) ⊗ₜ (x ⊗ₜ y))) h
  refine (h2.trans ?_)
  change ψ (χ x • y) = χ x * ψ y
  rw [map_smul, smul_eq_mul]

omit [Field k] in
theorem apply_evalEquiv_symm_mul_apply_evalEquiv_symm {k V W : Type*} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (χ : Module.Dual k V) (ψ : Module.Dual k W) (ξ : Module.Dual k (Module.Dual k V))
    (ζ : Module.Dual k (Module.Dual k W)) :
    χ ((Module.evalEquiv k V).symm ξ) * ψ ((Module.evalEquiv k W).symm ζ) = ξ (ζ ψ • χ) := by
  rw [Module.apply_evalEquiv_symm_apply, Module.apply_evalEquiv_symm_apply, map_smul,
    smul_eq_mul, mul_comm]

theorem pivotIso_tensor (X Y : Vec k) :
    (pivotIso (X ⊗ Y)).hom = ((pivotIso X).hom ⊗ₘ (pivotIso Y).hom) ≫ doubleDualTensorHom X Y := by
  have key : doubleDualTensorHom X Y =
      ((pivotIso X).inv ⊗ₘ (pivotIso Y).inv) ≫ (pivotIso (X ⊗ Y)).hom := by
    refine (pairingMate_eq_iff _ _).mpr ?_
    rw [← cancel_epi (((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) ◁ (rightDualTensorIso X Y).inv),
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext_fourfold'
    intro ξ ζ ψ χ
    change ((rightDualTensorIso X Y).inv.hom.hom (ψ ⊗ₜ χ)).toFun
      ((Module.evalEquiv k X).symm ξ ⊗ₜ (Module.evalEquiv k Y).symm ζ) = ξ.toFun (ζ.toFun ψ • χ)
    refine (rightDualTensorIso_inv_apply X Y ψ χ _ _).trans ?_
    exact apply_evalEquiv_symm_mul_apply_evalEquiv_symm χ ψ ξ ζ
  rw [key, ← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp]

/-- The canonical pivotal structure on `Vec k` [EGNO, Example 4.7.10]. -/
instance : PivotalCategory (Vec k) where
  pivot := pivotIso
  pivot_naturality := pivotIso_naturality
  pivot_tensor := pivotIso_tensor

/-- The left dimension of a vector space is its dimension, as an element of `k`. -/
theorem leftDim_eq (X : Vec k) : leftDim (Vec k) X = (Module.finrank k X : k) • 𝟙 _ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  have hη : (η_ X Xᘁ).hom.hom (1 : k) = ∑ i : Module.Basis.ofVectorSpaceIndex k X,
      (Module.Basis.ofVectorSpace k X) i ⊗ₜ[k] (Module.Basis.ofVectorSpace k X).coord i :=
    FGModuleCat.FGModuleCatCoevaluation_apply_one k X
  change (ε_ Xᘁ (Xᘁ)ᘁ).hom.hom (((pivotIso X).hom ▷ Xᘁ).hom.hom ((η_ X Xᘁ).hom.hom 1)) = _
  rw [hη]
  erw [map_sum, map_sum]
  set b := Module.Basis.ofVectorSpace k X
  change ∑ i, (b.coord i) (b i) = (Module.finrank k X : k) • (1 : k)
  have h1 (i : Module.Basis.ofVectorSpaceIndex k X) : b.coord i (b i) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  simp_rw [h1]
  rw [Module.finrank_eq_card_basis b]
  simp

/-- The dimension of a vector space in the pivotal category `Vec k` is its dimension. -/
theorem dim_eq (X : Vec k) : dim k (Vec k) X = Module.finrank k X := by
  rw [dim, toScalar_eq_iff, leftDim_eq]

/-- The canonical pivotal structure on `Vec k` is spherical. -/
theorem isSpherical : IsSpherical (Vec k) := by
  intro X
  rw [leftDim_eq, leftDim_eq]
  congr 2
  exact (Subspace.dual_finrank_eq (K := k) (V := X)).symm

end TensorCategory.Vec
