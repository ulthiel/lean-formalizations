/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Induction
public import Ulthiel.TensorCategory.CenterSemisimple
public import Ulthiel.TensorCategory.PartialTrace

/-!
# Explicit formulas for the adjunctions between the forgetful functor and induction

Let `C` be a pivotal fusion category with simple objects `X_i`, `F : Z(C) ⥤ C` the forgetful
functor and `I` the induction functor, with `F(I(V)) = ⨁ᵢ (Xᵢ ⊗ V) ⊗ Xᵢ*`. We prove the explicit
formulas of [MT, Equations (4.4)–(4.7)] for the two adjunction bijections. With them
[MT, Algorithm 3] computes morphisms between induced objects and other objects of the center.

* `F ⊣ I`: the morphism `Z ⟶ I(V)` attached to `f : F(Z) ⟶ V` has the components
  `σᵢ(f) = (1 ⊗ coev) ≫ a⁻¹ ≫ (γ(Xᵢ) ⊗ 1) ≫ (1 ⊗ f ⊗ 1)` [MT, Equations (4.6), (4.7)]
  (`adjunction_homEquiv_f`).
* `I ⊣ F`: the morphism `I(V) ⟶ Z` attached to `f : V ⟶ F(Z)` is `∑ᵢ dim(Xᵢ*) φᵢ(f) ∘ pᵢ` with
  `φᵢ(f) = (1 ⊗ f ⊗ 1) ≫ (γ(Xᵢ)⁻¹ ⊗ 1) ≫ a ≫ (1 ⊗ ev_{Xᵢ*} ∘ (ψ_{Xᵢ} ⊗ 1))`
  [MT, Equations (4.4), (4.5)] (`adjunctionLeft_homEquiv_symm_f`). The weights are the right
  dimensions `dim(Xᵢ*)`; this morphism is `dim(C)` times the average [MT, Lemma 4.5] of `f` composed
  with the projection onto the summand at `𝟙`.

## Reference

* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TensorCategory.Induction

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C]

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

local postfix:max "ᵛ" => HasRightDual.rightDual

/-! ### The adjunction `F ⊣ I` -/

section Right

variable {Z : C} (γ : HalfBraiding Z) (V : C)

/-- The component `σᵢ(f) : Z ⟶ (Xᵢ ⊗ V) ⊗ Xᵢ*` of [MT, Equation (4.7)], for an object `A` in place
of `Xᵢ`. -/
def sigmaMT (A : C) (f : Z ⟶ V) : Z ⟶ (A ⊗ V) ⊗ Aᵛ :=
  (ρ_ Z).inv ≫ Z ◁ η_ A Aᵛ ≫ (α_ Z A Aᵛ).inv ≫ (γ.β A).hom ▷ Aᵛ ≫ (A ◁ f) ▷ Aᵛ

theorem pre_eq (A : C) :
    pre γ A = (ρ_ Z).inv ≫ Z ◁ η_ A Aᵛ ≫ (α_ Z A Aᵛ).inv ≫ (γ.β A).hom ▷ Aᵛ := by
  have h := coevaluation_halfBraiding γ A
  calc pre γ A = (𝟙 _ ⊗≫ η_ A Aᵛ ▷ Z ⊗≫ A ◁ (γ.β Aᵛ).inv : Z ⟶ A ⊗ (Z ⊗ Aᵛ)) ≫
        (α_ A Z Aᵛ).inv := by unfold pre; monoidal
    _ = (𝟙 _ ⊗≫ Z ◁ η_ A Aᵛ ⊗≫ (γ.β A).hom ▷ Aᵛ ⊗≫ 𝟙 _ : Z ⟶ A ⊗ (Z ⊗ Aᵛ)) ≫
        (α_ A Z Aᵛ).inv := by rw [h]
    _ = _ := by monoidal

/-- `psi` is the component `σᵢ` of [MT, Equation (4.7)]. -/
theorem psi_eq_sigmaMT (A : C) (f : Z ⟶ V) : psi γ V A f = sigmaMT γ V A f := by
  rw [psi, pre_eq, sigmaMT]
  simp only [Category.assoc]

variable [Simple (𝟙_ C)]

/-- The bijection `Hom_C(F(Z), V) ≅ Hom_{Z(C)}(Z, I(V))` of the adjunction `F ⊣ I` is
`f ↦ ∑ᵢ ιᵢ ∘ σᵢ(f)` [MT, Equations (4.6), (4.7)]. -/
theorem adjunction_homEquiv_f (Zc : CategoryTheory.Center C) (f : Zc.1 ⟶ V) :
    (((adjunction k).homEquiv Zc V) f).f =
      ∑ j : SimpleClass C, sigmaMT Zc.2 V j.rep f ≫ biproduct.ι (summand V) j := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change phi Zc.2 V f = _
  rw [phi, biproduct.lift_eq]
  simp only [psi_eq_sigmaMT]

end Right

/-! ### The adjunction `I ⊣ F` -/

section Left

variable [PivotalCategory C]

omit [IsFusion k C] [HasFinitelyManySimples C] in
/-- Loops over isomorphic objects agree. -/
theorem loop_iso {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (g : X ⟶ Y) {A B : C}
    (e : A ≅ B) : Center.loop γ δ g B = Center.loop γ δ g A := by
  unfold Center.loop
  have h1 : (γ.β B).hom = X ◁ e.inv ≫ (γ.β A).hom ≫ e.hom ▷ X := by
    rw [← cancel_epi (X ◁ e.hom), γ.naturality, ← MonoidalCategory.whiskerLeft_comp_assoc,
      e.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have h2 : (δ.β B).inv = e.inv ▷ Y ≫ (δ.β A).inv ≫ Y ◁ e.hom := by
    rw [← cancel_epi (e.hom ▷ Y), Center.halfBraiding_inv_naturality,
      ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [h1, h2]
  simp only [Category.assoc]
  have h3 : X ◁ e.inv ≫ (γ.β A).hom ≫ e.hom ▷ X ≫ B ◁ g ≫ e.inv ▷ Y ≫ (δ.β A).inv ≫ Y ◁ e.hom =
      X ◁ e.inv ≫ (((γ.β A).hom ≫ A ◁ g ≫ (δ.β A).inv) ≫ Y ◁ e.hom) := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    simp only [Category.assoc]
  rw [h3, ptr_cyclic, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

omit [HasFinitelyManySimples C] in
include k in
/-- The loop over `𝟙` is the identity operation. -/
theorem loop_unit {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (g : X ⟶ Y) :
    Center.loop γ δ g (𝟙_ C) = g := by
  have hinv : (δ.β (𝟙_ C)).inv = (λ_ Y).hom ≫ (ρ_ Y).inv := by
    apply Iso.inv_ext; rw [Center.halfBraiding_unit]; simp
  unfold Center.loop
  rw [Center.halfBraiding_unit, hinv]
  have : ((ρ_ X).hom ≫ (λ_ X).inv) ≫ 𝟙_ C ◁ g ≫ (λ_ Y).hom ≫ (ρ_ Y).inv = g ▷ 𝟙_ C := by
    simp
  rw [this, ptr_whiskerRight, leftDim_unit k]
  simp

variable (V) in
/-- The morphism `φᵢ(f) : (Xᵢ ⊗ V) ⊗ Xᵢ* ⟶ Y` of [MT, Equation (4.5)], for an object `A` in place of
`Xᵢ`. -/
def phiMT {Y : C} (δ : HalfBraiding Y) (A : C) (f : V ⟶ Y) : (A ⊗ V) ⊗ Aᵛ ⟶ Y :=
  (A ◁ f) ▷ Aᵛ ≫ (δ.β A).inv ▷ Aᵛ ≫ (α_ Y A Aᵛ).hom ≫ Y ◁ pev A ≫ (ρ_ Y).hom

variable [Simple (𝟙_ C)]

omit [IsFusion k C] [HasFinitelyManySimples C] [PivotalCategory C] in
/-- `κ` followed by the evaluation of `𝟙` is the identity. -/
theorem κ_comp_eval :
    κ ≫ inv (rightAdjointMate (SimpleClass.repIso (𝟙_ C)).hom) ≫
      (ρ_ (𝟙_ C)ᵛ).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᵛ = 𝟙 _ := by
  set e := SimpleClass.repIso (𝟙_ C)
  have hc := coevaluation_comp_rightAdjointMate e.hom
  have h1 : κ ≫ inv (rightAdjointMate e.hom) = η_ (𝟙_ C) (𝟙_ C)ᵛ ≫ (λ_ _).hom := by
    rw [IsIso.comp_inv_eq, κ, Category.assoc, ← leftUnitor_naturality, ← Category.assoc,
      ← Category.assoc, hc]
  rw [← Category.assoc, h1, Category.assoc, ← leftUnitor_naturality, ← Category.assoc,
    coev_unit_comp, Iso.inv_hom_id]

omit [IsFusion k C] [HasFinitelyManySimples C] [PivotalCategory C] in
/-- Inserting the summand at `𝟙` and collapsing it again is the identity. -/
theorem insert_comp_cu :
    ((λ_ V).inv ≫ (SimpleClass.repIso (𝟙_ C)).inv ▷ V ≫ (ρ_ _).inv ≫
      ((unitClass (C := C)).rep ⊗ V) ◁ κ) ≫ cu V = 𝟙 V := by
  set e := SimpleClass.repIso (𝟙_ C)
  set m := inv (rightAdjointMate e.hom)
  set g := (ρ_ (𝟙_ C)ᵛ).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᵛ
  have hκ : κ ≫ m ≫ g = 𝟙 _ := κ_comp_eval
  unfold cu
  rw [collapse_eq]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hκ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  monoidal

omit [HasFinitelyManySimples C] in
include k in
/-- The right dimension of `X_𝟙` is `1`. -/
theorem dim_unitClass_dual : dim k C (unitClass (C := C)).repᵛ = 1 := by
  rw [← dim_of_iso k (asIso (rightAdjointMate (SimpleClass.repIso (𝟙_ C)).hom)),
    dim_of_iso k (rightDualIso inferInstance (exactPairingUnit (C := C))), dim_unit]

omit [IsFusion k C] [HasFinitelyManySimples C] [Simple (𝟙_ C)] in
/-- Cancelling a coevaluation of `A` against the evaluation in `(A ⊗ V) ⊗ A*`. -/
theorem zigzag_summand (A : C) :
    (ρ_ ((A ⊗ V) ⊗ Aᵛ)).inv ≫ ((A ⊗ V) ⊗ Aᵛ) ◁ η_ A Aᵛ ≫ (α_ _ _ _).inv ≫
      (𝟙 _ ⊗≫ (A ⊗ V) ◁ ε_ A Aᵛ ⊗≫ 𝟙 _ : ((A ⊗ V) ⊗ Aᵛ) ⊗ A ⟶ A ⊗ V) ▷ Aᵛ = 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (A ⊗ V) ◁ (Aᵛ ◁ η_ A Aᵛ ⊗≫ ε_ A Aᵛ ▷ Aᵛ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The morphism `I(V) ⟶ V` that projects onto the summand at `𝟙`, followed by `f`. -/
abbrev unitProj {Y : C} (f : V ⟶ Y) : obj V ⟶ Y := biproduct.π (summand V) unitClass ≫ cu V ≫ f

/-- The loop over `X_i` of `unitProj f`, restricted to the summand at `i`, is `φᵢ(f)`. -/
theorem ι_loop_self {Y : C} (δ : HalfBraiding Y) (f : V ⟶ Y) (i : SimpleClass C) :
    biproduct.ι (summand V) i ≫ Center.loop (halfBraiding k V) δ (unitProj f) i.rep =
      phiMT V δ i.rep f := by
  set A := i.rep
  have hM : (θr i).hom ▷ V ≫ (ρ_ _).inv ≫ ((A ⊗ (unitClass (C := C)).rep) ⊗ V) ◁ κ ≫
      (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom = A ◁ ((λ_ V).inv ≫
        (SimpleClass.repIso (𝟙_ C)).inv ▷ V ≫ (ρ_ _).inv ≫ ((unitClass (C := C)).rep ⊗ V) ◁ κ) := by
    simp only [θr, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp]
    monoidal
  unfold Center.loop
  rw [← ptr_whiskerRight_comp]
  change ptr (biproduct.ι (summand V) i ▷ A ≫ σ k V A ≫
    A ◁ (biproduct.π (summand V) unitClass ≫ cu V ≫ f) ≫ (δ.β A).inv) = _
  have hι : ∀ {T : C} (X : A ⊗ summand V unitClass ⟶ T),
      biproduct.ι (summand V) i ▷ A ≫ σ k V A ≫ A ◁ biproduct.π (summand V) unitClass ≫ X =
        comp k V A i unitClass ≫ X := fun X => by
    rw [← ι_σ_π]; simp only [Category.assoc]
  rw [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hι, comp_unitClass_self, comp'_θr, hM, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← Category.assoc _ (cu V), insert_comp_cu, Category.id_comp]
  calc _ = ((ρ_ _).inv ≫ ((A ⊗ V) ⊗ Aᵛ) ◁ η_ A Aᵛ ≫ (α_ _ _ _).inv ≫
        (𝟙 _ ⊗≫ (A ⊗ V) ◁ ε_ A Aᵛ ⊗≫ 𝟙 _ : ((A ⊗ V) ⊗ Aᵛ) ⊗ A ⟶ A ⊗ V) ▷ Aᵛ) ≫
        (A ◁ f) ▷ Aᵛ ≫ (δ.β A).inv ▷ Aᵛ ≫ (α_ _ _ _).hom ≫ Y ◁ pev A ≫ (ρ_ Y).hom := by
        simp only [ptr, comp_whiskerRight, Category.assoc]; rfl
    _ = _ := by rw [zigzag_summand, Category.id_comp, phiMT]

/-- The loop over `X_i` of `unitProj f` vanishes on the summands at `j ≠ i`. -/
theorem ι_loop_ne {Y : C} (δ : HalfBraiding Y) (f : V ⟶ Y) {i j : SimpleClass C} (hij : j ≠ i) :
    biproduct.ι (summand V) j ≫ Center.loop (halfBraiding k V) δ (unitProj f) i.rep = 0 := by
  unfold Center.loop
  rw [← ptr_whiskerRight_comp]
  change ptr (biproduct.ι (summand V) j ▷ i.rep ≫ σ k V i.rep ≫
    i.rep ◁ (biproduct.π (summand V) unitClass ≫ cu V ≫ f) ≫ (δ.β i.rep).inv) = _
  have hι : ∀ {T : C} (X : i.rep ⊗ summand V unitClass ⟶ T),
      biproduct.ι (summand V) j ▷ i.rep ≫ σ k V i.rep ≫
        i.rep ◁ biproduct.π (summand V) unitClass ≫ X = comp k V i.rep j unitClass ≫ X :=
    fun X => by rw [← ι_σ_π]; simp only [Category.assoc]
  rw [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hι, comp_unitClass_ne V hij]
  simp [ptr]

/-- `dim(C)` times the average of `unitProj f` is `∑ᵢ dim(Xᵢ*) φᵢ(f) ∘ pᵢ`. -/
theorem globalDim_smul_average (hD : Center.globalDim (k := k) (C := C) ≠ 0) {Y : C}
    (δ : HalfBraiding Y) (f : V ⟶ Y) :
    Center.globalDim (k := k) (C := C) • Center.average (k := k) (halfBraiding k V) δ (unitProj f) =
      ∑ i : SimpleClass C, dim k C i.repᵛ • (biproduct.π (summand V) i ≫ phiMT V δ i.rep f) := by
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [Center.average, smul_smul, mul_inv_cancel₀ hD, one_smul, Preadditive.comp_sum,
    Preadditive.comp_sum]
  simp only [Linear.comp_smul]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [ι_loop_ne δ f (Ne.symm hi), smul_zero])
      (by simp),
    Finset.sum_eq_single j (fun i _ hi => by
      rw [biproduct.ι_π_ne_assoc _ (Ne.symm hi), zero_comp, smul_zero]) (by simp),
    ι_loop_self, biproduct.ι_π_self_assoc]

variable (k) in
include k in
/-- `φ` at the class of `𝟙` is `f ∘ cu`. -/
theorem phiMT_unitClass {Y : C} (δ : HalfBraiding Y) (f : V ⟶ Y) :
    phiMT V δ (unitClass (C := C)).rep f = cu V ≫ f := by
  rw [← ι_loop_self (k := k), ← loop_iso _ _ _ (SimpleClass.repIso (𝟙_ C)), loop_unit (k := k),
    unitProj, biproduct.ι_π_self_assoc]

variable (k) in
/-- The bijection `Hom_C(V, F(Z)) ≅ Hom_{Z(C)}(I(V), Z)` of the adjunction `I ⊣ F` is
`f ↦ ∑ᵢ dim(Xᵢ*) φᵢ(f) ∘ pᵢ` [MT, Equations (4.4), (4.5)]. -/
theorem adjunctionLeft_homEquiv_symm_f (hD : Center.globalDim (k := k) (C := C) ≠ 0)
    (Zc : CategoryTheory.Center C) (f : V ⟶ Zc.1) :
    (((adjunctionLeft k hD).homEquiv V Zc).symm f).f =
      ∑ i : SimpleClass C, dim k C i.repᵛ • (biproduct.π (summand V) i ≫ phiMT V Zc.2 i.rep f) := by
  let g : induced k V ⟶ Zc :=
    { f := Center.globalDim (k := k) (C := C) •
        Center.average (k := k) (halfBraiding k V) Zc.2 (unitProj f)
      comm := fun U => by
        erw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul]
        exact congrArg _ (Center.average_comm _ _ _ U) }
  have hg : (adjunctionLeft k hD).homEquiv V Zc g = f := by
    rw [adjunctionLeft_homEquiv_apply]
    change inv (cu V) ≫ biproduct.ι (summand V) unitClass ≫
      (Center.globalDim (k := k) (C := C) •
        Center.average (k := k) (halfBraiding k V) Zc.2 (unitProj f)) = f
    rw [globalDim_smul_average hD, Preadditive.comp_sum,
      Finset.sum_eq_single unitClass (fun i _ hi => by
        rw [Linear.comp_smul, biproduct.ι_π_ne_assoc _ (Ne.symm hi), zero_comp, smul_zero])
        (by simp),
      Linear.comp_smul, biproduct.ι_π_self_assoc, phiMT_unitClass k, dim_unitClass_dual (k := k), one_smul,
      IsIso.inv_hom_id_assoc]
  rw [show ((adjunctionLeft k hD).homEquiv V Zc).symm f = g from
    (Equiv.symm_apply_eq _).2 hg.symm]
  exact globalDim_smul_average hD Zc.2 f

end Left

end TensorCategory.Induction
