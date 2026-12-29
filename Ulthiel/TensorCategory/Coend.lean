/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.CenterDimension
public import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# The coend and the dimension of a category

Let `C` be a rigid monoidal category. The coend of `C` is the coend of the functor
`(X, Y) ↦ X* ⊗ Y : Cᵒᵖ × C ⥤ C` [BV, Section 3C], [MT, Section 2.2]. If `C` is pivotal and has a
coend, its dimension is the left dimension of the coend [BV, Section 3D], [MT, Equation (2.3)].

For a fusion category, `⨁ᵢ Xᵢ* ⊗ Xᵢ` over the simple objects is a coend [MT, Equation (2.2)], so the
dimension is `∑ᵢ dim(Xᵢ) dim(Xᵢ*)` (`coendDim_eq_globalDim`), the dimension used so far
[EGNO, Definition 7.21.3], [MT, Equation (2.4)]. For a weak fusion category, `⨁ᵢ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ`
is a coend (`Weak.hasCoend`). This is how the dimension of a center that is not split is defined,
see `Ulthiel.TensorCategory.CoendCenter`.

## Main definitions

* `TensorCategory.dualTensor`: the functor `(X, Y) ↦ X* ⊗ Y`.
* `TensorCategory.coendDim`: the dimension of a pivotal category with a coend.

## Main results

* `TensorCategory.coendDim_eq`: the dimension can be computed from any coend.
* `TensorCategory.Split.isColimitCowedge`: for a fusion category, `⨁ᵢ Xᵢ* ⊗ Xᵢ` is a coend.
* `TensorCategory.Weak.isColimitCowedge`, `TensorCategory.Weak.hasCoend`: for a weak fusion
  category, `⨁ᵢ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ` is a coend.
* `TensorCategory.coendDim_eq_globalDim`: for a fusion category, the dimension is
  `∑ᵢ dim(Xᵢ) dim(Xᵢ*)`.

## Comparison with the literature

* BV use the functor `(X, Y) ↦ ∨X ⊗ Y` with EGNO's right dual `∨X`; MT write the coend of a fusion
  category as `⨁ᵢ Xᵢ ⊗ Xᵢ*`. We use Mathlib's right dual `X*`, which is EGNO's left dual. The three
  coends are isomorphic via the pivotal structure; the dimension does not depend on the choice.
* [MT, Section 2.2] state that every weak fusion category has a coend. The explicit coend of a weak
  fusion category is our own.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Opposite

universe w v u

namespace TensorCategory

attribute [-instance] hasRightDualUnit

section Coend

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The functor `(X, Y) ↦ X* ⊗ Y`, whose coend is the coend of `C` [BV, Section 3C],
[MT, Section 2.2]. -/
abbrev dualTensor : Cᵒᵖ ⥤ C ⥤ C where
  obj X :=
    { obj := fun Y => HasRightDual.rightDual (unop X) ⊗ Y
      map := fun g => HasRightDual.rightDual (unop X) ◁ g }
  map f :=
    { app := fun Y => rightAdjointMate f.unop ▷ Y
      naturality := by
        intro _ _ g
        exact whisker_exchange (rightAdjointMate f.unop) g }
  map_id X := NatTrans.ext (funext fun Y => by simp)
  map_comp f g := NatTrans.ext <| funext fun Y => by
    change rightAdjointMate (g.unop ≫ f.unop) ▷ Y =
      rightAdjointMate f.unop ▷ Y ≫ rightAdjointMate g.unop ▷ Y
    rw [comp_rightAdjointMate, comp_whiskerRight]

variable {C}

/-- The cowedge condition for `dualTensor`: `(f* ⊗ 1) ≫ ι_X = (1 ⊗ f) ≫ ι_Y` for `f : X ⟶ Y`. -/
theorem cowedge_condition (c : Cowedge (dualTensor C)) {X Y : C} (f : X ⟶ Y) :
    fᘁ ▷ X ≫ c.π X = (Yᘁ : C) ◁ f ≫ c.π Y :=
  c.condition f

/-- A cowedge for `dualTensor` from a family satisfying the cowedge condition. -/
abbrev mkCowedge (P : C) (ι : ∀ X : C, Xᘁ ⊗ X ⟶ P)
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), fᘁ ▷ X ≫ ι X = (Yᘁ : C) ◁ f ≫ ι Y) :
    Cowedge (dualTensor C) :=
  Cowedge.mk P (fun X => ι X) h

variable [PivotalCategory C]

variable (C) in
/-- The dimension of a pivotal category with a coend: the left dimension of the coend
[BV, Section 3D], [MT, Equation (2.3)]. -/
def coendDim [HasCoend (dualTensor C)] : 𝟙_ C ⟶ 𝟙_ C := leftDim C (coend (dualTensor C))

/-- The dimension can be computed from any coend. -/
theorem coendDim_eq [HasCoend (dualTensor C)] (c : Cowedge (dualTensor C)) (hc : IsColimit c) :
    coendDim C = leftDim C c.pt :=
  leftDim_of_iso (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc)

end Coend

/-! ### Fusion categories -/

namespace Split

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C]

attribute [local instance] Abelian.hasFiniteBiproducts

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

theorem rightAdjointMate_add {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]

theorem rightAdjointMate_smul {X Y : C} (c : k) (f : X ⟶ Y) : (c • f)ᘁ = c • fᘁ := by
  simp [rightAdjointMate]

variable (C) in
/-- The object `⨁ᵢ Xᵢ* ⊗ Xᵢ`. -/
abbrev pt : C := ⨁ fun i : SimpleClass C => i.repᘁ ⊗ i.rep

/-- The bilinear expression `(v, u) ↦ (v* ⊗ u) ≫ ιᵢ`. -/
def bilin (i : SimpleClass C) (X Y : C) :
    (i.rep ⟶ Y) →ₗ[k] (X ⟶ i.rep) →ₗ[k] (Yᘁ ⊗ X ⟶ pt C) :=
  LinearMap.mk₂ k (fun v u => (vᘁ ⊗ₘ u) ≫ biproduct.ι (fun i : SimpleClass C => i.repᘁ ⊗ i.rep) i)
    (fun v v' u => by simp [rightAdjointMate_add, MonoidalPreadditive.add_tensor])
    (fun c v u => by simp [rightAdjointMate_smul k, tensorHom_def])
    (fun v u u' => by simp [MonoidalPreadditive.tensor_add])
    (fun c v u => by simp [tensorHom_def])

/-- The structure morphisms `Xᵢ* ⊗ X ⟶ ⨁ᵢ Xᵢ* ⊗ Xᵢ`, from a decomposition of `X`. -/
def ι (X : C) : Xᘁ ⊗ X ⟶ pt C :=
  ∑ i, ∑ a, bilin k i X X ((Decomp.choose X).v i a) ((Decomp.choose X).u i a)

theorem ι_condition {X Y : C} (f : X ⟶ Y) : fᘁ ▷ X ≫ ι k X = (Yᘁ : C) ◁ f ≫ ι k Y := by
  simp only [ι, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Decomp.sum_bilin_dinat (k := k) (Decomp.choose X) (Decomp.choose Y) f i
    (bilin k i X Y)
  have e1 (v : i.rep ⟶ X) (u : X ⟶ i.rep) :
      fᘁ ▷ X ≫ bilin k i X X v u = bilin k i X Y (v ≫ f) u := by
    simp only [bilin, LinearMap.mk₂_apply, comp_rightAdjointMate, ← Category.assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e2 (v : i.rep ⟶ Y) (u : Y ⟶ i.rep) :
      (Yᘁ : C) ◁ f ≫ bilin k i Y Y v u = bilin k i X Y v (f ≫ u) := by
    simp only [bilin, LinearMap.mk₂_apply, ← Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  simp only [e1, e2]
  exact h.symm

/-- The cowedge `⨁ᵢ Xᵢ* ⊗ Xᵢ`. -/
def cowedge : Cowedge (dualTensor C) := mkCowedge (pt C) (ι k) (fun _ _ f => ι_condition k f)

/-- At a simple object `Xᵢ`, the structure morphism is the inclusion of the summand. -/
theorem ι_rep (i : SimpleClass C) :
    ι k i.rep = biproduct.ι (fun i : SimpleClass C => i.repᘁ ⊗ i.rep) i := by
  rw [ι, Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun a _ => by
    have h0 := (Decomp.choose i.rep).comp_u_eq_zero (Ne.symm hj) (𝟙 i.rep) a
    rw [Category.id_comp] at h0
    rw [h0, map_zero]]
  rw [Decomp.sum_bilin_eq_of_iso (k := k) _ i (Iso.refl i.rep)]
  simp [bilin]

omit [Linear k C] [MonoidalLinear k C] [IsFusion k C] [HasFinitelyManySimples C] in
/-- The structure morphism `X* ⊗ X ⟶ E` of a cowedge. -/
def πE (E : Cowedge (dualTensor C)) (X : C) : (Xᘁ : C) ⊗ X ⟶ E.pt := E.π X

omit [Linear k C] [MonoidalLinear k C] [IsFusion k C] [HasFinitelyManySimples C] in
theorem πE_condition (E : Cowedge (dualTensor C)) {X Y : C} (f : X ⟶ Y) :
    fᘁ ▷ X ≫ πE E X = (Yᘁ : C) ◁ f ≫ πE E Y :=
  cowedge_condition E f

/-- For a fusion category, `⨁ᵢ Xᵢ* ⊗ Xᵢ` is a coend [MT, Equation (2.2)], [BV, Section 3C]. -/
def isColimitCowedge : IsColimit (cowedge k (C := C)) :=
  Multicofork.IsColimit.mk _
    (fun E => biproduct.desc fun i : SimpleClass C => πE E i.rep)
    (fun E (X : C) => by
      change ι k X ≫ biproduct.desc (fun i : SimpleClass C => πE E i.rep) = πE E X
      have hE (i : SimpleClass C) (v : i.rep ⟶ X) (u : X ⟶ i.rep) :
          bilin k i X X v u ≫ biproduct.desc (fun i : SimpleClass C => πE E i.rep) =
            (Xᘁ : C) ◁ (u ≫ v) ≫ πE E X := by
        simp only [bilin, LinearMap.mk₂_apply, Category.assoc, biproduct.ι_desc]
        rw [tensorHom_def', Category.assoc, πE_condition E v,
          MonoidalCategory.whiskerLeft_comp_assoc]
      have hs : ∑ i, ∑ a, (Xᘁ : C) ◁ ((Decomp.choose X).u i a ≫ (Decomp.choose X).v i a) =
          𝟙 _ := by
        simp only [← CategoryTheory.whiskerLeft_sum, (Decomp.choose X).sum_eq,
          MonoidalCategory.whiskerLeft_id]
      simp only [ι, Preadditive.sum_comp, hE]
      calc _ = (∑ i, ∑ a, (Xᘁ : C) ◁ ((Decomp.choose X).u i a ≫ (Decomp.choose X).v i a)) ≫
            πE E X := by simp only [Preadditive.sum_comp]
        _ = πE E X := by rw [hs, Category.id_comp])
    (fun E m hm => by
      change (⨁ fun i : SimpleClass C => i.repᘁ ⊗ i.rep) ⟶ E.pt at m
      refine biproduct.hom_ext' _ _ fun i => ?_
      rw [biproduct.ι_desc, ← ι_rep k i]
      exact hm i.rep)

include k in
theorem hasCoend : HasCoend (dualTensor C) := ⟨⟨⟨_, isColimitCowedge k⟩⟩⟩

variable [PivotalCategory C]

/-- For a fusion category, the dimension of the coend is `∑ᵢ dim(Xᵢ) dim(Xᵢ*)`
[MT, Equation (2.4)]. -/
theorem coendDim_eq_globalDim [HasCoend (dualTensor C)] :
    coendDim C = Center.globalDim (k := k) (C := C) • 𝟙 (𝟙_ C) := by
  rw [coendDim_eq _ (isColimitCowedge k), ← toScalar_eq_iff]
  change dim k C (pt C) = _
  rw [dim_biproduct', Center.globalDim]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dim_tensor, mul_comm]

end Split

/-! ### Weak fusion categories -/

namespace Weak

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsSemisimple C] [HasFinitelyManySimples C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

attribute [local instance] Abelian.hasFiniteBiproducts

set_option linter.unusedSectionVars false

/-- A bilinear map is balanced over `End(Xᵢ)` if `F(e ≫ v, u) = F(v, u ≫ e)`. -/
def Balanced {i : SimpleClass C} {X Y : C} {M : Type*} [AddCommGroup M] [Module k M]
    (F : (i.rep ⟶ Y) →ₗ[k] (X ⟶ i.rep) →ₗ[k] M) : Prop :=
  ∀ (e : i.rep ⟶ i.rep) (v : i.rep ⟶ Y) (u : X ⟶ i.rep), F (e ≫ v) u = F v (u ≫ e)

omit [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] in
/-- Sums of a balanced bilinear map over dual bases are dinatural. -/
theorem sum_balanced_dinat {X Y : C} (D : Decomp X) (D' : Decomp Y) (φ : X ⟶ Y)
    (i : SimpleClass C) {M : Type*} [AddCommGroup M] [Module k M]
    (F : (i.rep ⟶ Y) →ₗ[k] (X ⟶ i.rep) →ₗ[k] M) (hF : Balanced k F) :
    ∑ b, F (D'.v i b) (φ ≫ D'.u i b) = ∑ a, F (D.v i a ≫ φ) (D.u i a) := by
  -- `v ≫ φ` in terms of the dual basis of `Y`.
  have hv (a : D.ι i) : D.v i a ≫ φ = ∑ b, (D.v i a ≫ φ ≫ D'.u i b) ≫ D'.v i b := by
    calc D.v i a ≫ φ = (D.v i a ≫ φ) ≫ ∑ j, ∑ b, D'.u j b ≫ D'.v j b := by
          rw [D'.sum_eq, Category.comp_id]
      _ = _ := by
          simp only [Preadditive.comp_sum]
          rw [Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun b _ => by
            rw [← Category.assoc, D'.comp_u_eq_zero (Ne.symm hj), zero_comp]]
          simp only [Category.assoc]
  -- `∑ₐ uₐ ≫ vₐ` acts as the identity on morphisms to `Xᵢ`.
  have hu (g : X ⟶ i.rep) : ∑ a, D.u i a ≫ D.v i a ≫ g = g := by
    calc ∑ a, D.u i a ≫ D.v i a ≫ g = (∑ j, ∑ a, D.u j a ≫ D.v j a) ≫ g := by
          simp only [Preadditive.sum_comp, Category.assoc]
          rw [Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun a _ => by
            rw [D.v_comp_eq_zero hj, comp_zero]]
      _ = g := by rw [D.sum_eq, Category.id_comp]
  conv_rhs => arg 2; ext a; rw [hv a, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun a _ => hF _ _ _, ← map_sum]
  rw [hu]

theorem rightAdjointMate_add {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]

theorem rightAdjointMate_smul {X Y : C} (c : k) (f : X ⟶ Y) : (c • f)ᘁ = c • fᘁ := by
  simp [rightAdjointMate]

variable {k}

/-- A basis of `End(Xᵢ)`. -/
abbrev endBasis (i : SimpleClass C) := Module.finBasis k (i.rep ⟶ i.rep)

variable (k) in
/-- The relations `b* ⊗ 1 - 1 ⊗ b` on `Xᵢ* ⊗ Xᵢ`, for `b` in a basis of `End(Xᵢ)`. -/
def rel (i : SimpleClass C) :
    (⨁ fun _ : Fin (Module.finrank k (i.rep ⟶ i.rep)) => i.repᘁ ⊗ i.rep) ⟶ i.repᘁ ⊗ i.rep :=
  biproduct.desc fun a => (endBasis (k := k) i a)ᘁ ▷ i.rep - (i.repᘁ : C) ◁ endBasis (k := k) i a

variable (k) in
/-- The quotient `Xᵢ* ⊗_{End(Xᵢ)} Xᵢ` of `Xᵢ* ⊗ Xᵢ`. -/
abbrev Q (i : SimpleClass C) : C := cokernel (rel k i)

variable (k) in
/-- The projection `Xᵢ* ⊗ Xᵢ ⟶ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ`. -/
abbrev q (i : SimpleClass C) : i.repᘁ ⊗ i.rep ⟶ Q k i := cokernel.π (rel k i)

/-- A morphism out of `Xᵢ* ⊗ Xᵢ` satisfies the relations for all of `End(Xᵢ)` if it does so on a
basis. -/
theorem balanced_of_basis {i : SimpleClass C} {W : C} (h : i.repᘁ ⊗ i.rep ⟶ W)
    (hb : rel k i ≫ h = 0) (e : i.rep ⟶ i.rep) :
    eᘁ ▷ i.rep ≫ h = (i.repᘁ : C) ◁ e ≫ h := by
  have hbas (a) : (endBasis (k := k) i a)ᘁ ▷ i.rep ≫ h =
      (i.repᘁ : C) ◁ endBasis (k := k) i a ≫ h := by
    have := congrArg (biproduct.ι _ a ≫ ·) hb
    simp only [rel, biproduct.ι_desc_assoc, comp_zero, Preadditive.sub_comp] at this
    exact sub_eq_zero.mp this
  let L : (i.rep ⟶ i.rep) →ₗ[k] (i.repᘁ ⊗ i.rep ⟶ W) :=
    { toFun := fun e => eᘁ ▷ i.rep ≫ h - (i.repᘁ : C) ◁ e ≫ h
      map_add' := fun e e' => by
        simp only [rightAdjointMate_add, MonoidalPreadditive.add_whiskerRight,
          MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
        abel
      map_smul' := fun c e => by
        simp only [rightAdjointMate_smul k, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, RingHom.id_apply, smul_sub] }
  have hL : L = 0 := (endBasis (k := k) i).ext fun a => by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, hbas a, sub_self]
  exact sub_eq_zero.mp (LinearMap.congr_fun hL e)

variable (k C) in
/-- The object `⨁ᵢ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ`. -/
abbrev pt : C := ⨁ fun i : SimpleClass C => Q k i

variable (k) in
/-- The bilinear expression `(v, u) ↦ (v* ⊗ u) ≫ qᵢ ≫ ιᵢ`. -/
def bilin (i : SimpleClass C) (X Y : C) :
    (i.rep ⟶ Y) →ₗ[k] (X ⟶ i.rep) →ₗ[k] (Yᘁ ⊗ X ⟶ pt k C) :=
  LinearMap.mk₂ k (fun v u => (vᘁ ⊗ₘ u) ≫ q k i ≫ biproduct.ι (fun i : SimpleClass C => Q k i) i)
    (fun v v' u => by simp [rightAdjointMate_add, MonoidalPreadditive.add_tensor])
    (fun c v u => by simp [rightAdjointMate_smul k, tensorHom_def])
    (fun v u u' => by simp [MonoidalPreadditive.tensor_add])
    (fun c v u => by simp [tensorHom_def])

theorem bilin_balanced (i : SimpleClass C) (X Y : C) : Balanced k (bilin k i X Y) := by
  intro e v u
  simp only [bilin, LinearMap.mk₂_apply, comp_rightAdjointMate]
  have h1 : (vᘁ ≫ eᘁ) ⊗ₘ u = (vᘁ ⊗ₘ u) ≫ eᘁ ▷ i.rep := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : vᘁ ⊗ₘ (u ≫ e) = (vᘁ ⊗ₘ u) ≫ (i.repᘁ : C) ◁ e := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, h2, Category.assoc, Category.assoc,
    ← Category.assoc (eᘁ ▷ i.rep), balanced_of_basis (q k i) (cokernel.condition _) e,
    Category.assoc]

variable (k) in
/-- The structure morphisms `X* ⊗ X ⟶ ⨁ᵢ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ`. -/
def ι (X : C) : Xᘁ ⊗ X ⟶ pt k C :=
  ∑ i, ∑ a, bilin k i X X ((Decomp.choose X).v i a) ((Decomp.choose X).u i a)

theorem ι_condition {X Y : C} (f : X ⟶ Y) : fᘁ ▷ X ≫ ι k X = (Yᘁ : C) ◁ f ≫ ι k Y := by
  simp only [ι, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sum_balanced_dinat k (Decomp.choose X) (Decomp.choose Y) f i
    (bilin k i X Y) (bilin_balanced i X Y)
  have e1 (v : i.rep ⟶ X) (u : X ⟶ i.rep) :
      fᘁ ▷ X ≫ bilin k i X X v u = bilin k i X Y (v ≫ f) u := by
    simp only [bilin, LinearMap.mk₂_apply, comp_rightAdjointMate, ← Category.assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e2 (v : i.rep ⟶ Y) (u : Y ⟶ i.rep) :
      (Yᘁ : C) ◁ f ≫ bilin k i Y Y v u = bilin k i X Y v (f ≫ u) := by
    simp only [bilin, LinearMap.mk₂_apply, ← Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  simp only [e1, e2]
  exact h.symm

variable (k) in
/-- The cowedge `⨁ᵢ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ`. -/
def cowedge : Cowedge (dualTensor C) := mkCowedge (pt k C) (ι k) (fun _ _ f => ι_condition f)

/-- At a simple object `Xᵢ`, the structure morphism is the projection onto the summand. -/
theorem ι_rep (i : SimpleClass C) :
    ι k i.rep = q k i ≫ biproduct.ι (fun i : SimpleClass C => Q k i) i := by
  set D := Decomp.choose i.rep
  rw [ι, Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun a _ => by
    have h0 := D.comp_u_eq_zero (Ne.symm hj) (𝟙 i.rep) a
    rw [Category.id_comp] at h0
    rw [h0, map_zero]]
  have hs : ∑ a, D.u i a ≫ D.v i a = 𝟙 i.rep := by
    rw [← D.sum_eq, Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun a _ => by
      have h0 := D.comp_u_eq_zero (Ne.symm hj) (𝟙 i.rep) a
      rw [Category.id_comp] at h0
      rw [h0, zero_comp]]
  calc ∑ a, bilin k i i.rep i.rep (D.v i a) (D.u i a) =
        ∑ a, bilin k i i.rep i.rep (𝟙 _) (D.u i a ≫ D.v i a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← bilin_balanced i i.rep i.rep (D.v i a) (𝟙 _), Category.comp_id]
    _ = _ := by rw [← map_sum, hs]; simp [bilin]

/-- For a weak fusion category, `⨁ᵢ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ` is a coend. -/
def isColimitCowedge : IsColimit (cowedge k (C := C)) :=
  Multicofork.IsColimit.mk _
    (fun E => biproduct.desc fun i : SimpleClass C =>
      cokernel.desc (rel k i) (Split.πE E i.rep) (biproduct.hom_ext' _ _ fun a => by
        simp only [rel, biproduct.ι_desc_assoc, Preadditive.sub_comp, comp_zero]
        rw [Split.πE_condition, sub_self]))
    (fun E (X : C) => by
      change ι k X ≫ biproduct.desc (fun i : SimpleClass C =>
        cokernel.desc (rel k i) (Split.πE E i.rep) _) = Split.πE E X
      have hE (i : SimpleClass C) (v : i.rep ⟶ X) (u : X ⟶ i.rep) :
          bilin k i X X v u ≫ biproduct.desc (fun i : SimpleClass C =>
            cokernel.desc (rel k i) (Split.πE E i.rep) (biproduct.hom_ext' _ _ fun a => by
              simp only [rel, biproduct.ι_desc_assoc, Preadditive.sub_comp, comp_zero]
              rw [Split.πE_condition, sub_self])) =
            (Xᘁ : C) ◁ (u ≫ v) ≫ Split.πE E X := by
        simp only [bilin, LinearMap.mk₂_apply, Category.assoc, biproduct.ι_desc,
          cokernel.π_desc]
        rw [tensorHom_def', Category.assoc, Split.πE_condition E v,
          MonoidalCategory.whiskerLeft_comp_assoc]
      have hs : ∑ i, ∑ a, (Xᘁ : C) ◁ ((Decomp.choose X).u i a ≫ (Decomp.choose X).v i a) =
          𝟙 _ := by
        simp only [← CategoryTheory.whiskerLeft_sum, (Decomp.choose X).sum_eq,
          MonoidalCategory.whiskerLeft_id]
      simp only [ι, Preadditive.sum_comp, hE]
      calc _ = (∑ i, ∑ a, (Xᘁ : C) ◁ ((Decomp.choose X).u i a ≫ (Decomp.choose X).v i a)) ≫
            Split.πE E X := by simp only [Preadditive.sum_comp]
        _ = Split.πE E X := by rw [hs, Category.id_comp])
    (fun E m hm => by
      change (⨁ fun i : SimpleClass C => Q k i) ⟶ E.pt at m
      refine biproduct.hom_ext' _ _ fun i => ?_
      rw [biproduct.ι_desc, ← cancel_epi (q k i), cokernel.π_desc, ← Category.assoc, ← ι_rep]
      exact hm i.rep)

include k in
/-- A semisimple rigid category with finitely many simple objects and finite-dimensional morphism
spaces has a coend; in particular every weak fusion category has one. -/
theorem hasCoend : HasCoend (dualTensor C) := ⟨⟨⟨_, isColimitCowedge (k := k)⟩⟩⟩

omit [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [HasFinitelyManySimples C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] in
/-- In a semisimple category, every epimorphism has a right inverse. -/
theorem exists_section {X P : C} (e : X ⟶ P) [Epi e] : ∃ s : P ⟶ X, s ≫ e = 𝟙 P := by
  obtain ⟨r, hr⟩ := exists_retraction (kernel.ι e)
  have hg : kernel.ι e ≫ (𝟙 X - r ≫ kernel.ι e) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, reassoc_of% hr, sub_self]
  refine ⟨Abelian.epiDesc e _ hg, (cancel_epi e).1 ?_⟩
  rw [← Category.assoc, Abelian.comp_epiDesc, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, kernel.condition, comp_zero, sub_zero, Category.comp_id]

/-- The projection `qᵢ` splits, and the complement of the splitting factors through the
relations. -/
theorem exists_split (i : SimpleClass C) : ∃ (s : Q k i ⟶ i.repᘁ ⊗ i.rep)
    (t : i.repᘁ ⊗ i.rep ⟶ ⨁ fun _ : Fin (Module.finrank k (i.rep ⟶ i.rep)) => i.repᘁ ⊗ i.rep),
    s ≫ q k i = 𝟙 _ ∧ 𝟙 _ - q k i ≫ s = t ≫ rel k i := by
  obtain ⟨s, hs⟩ := exists_section (q k i)
  obtain ⟨r, hr⟩ := exists_section (Abelian.factorThruImage (rel k i))
  have h0 : (𝟙 _ - q k i ≫ s) ≫ q k i = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self]
  refine ⟨s, kernel.lift (q k i) _ h0 ≫ r, hs, ?_⟩
  have hι : kernel.ι (q k i) = r ≫ rel k i := by
    calc kernel.ι (q k i) = (r ≫ Abelian.factorThruImage (rel k i)) ≫ Abelian.image.ι (rel k i) := by
          rw [hr, Category.id_comp]
      _ = r ≫ rel k i := by rw [Category.assoc, Abelian.image.fac]
  rw [Category.assoc, ← hι, kernel.lift_ι]

/-- The component of `ι` at the summand `i`. -/
theorem ι_π (X : C) (i : SimpleClass C) :
    ι k X ≫ biproduct.π (fun i : SimpleClass C => Q k i) i =
      ∑ a, (rightAdjointMate ((Decomp.choose X).v i a) ⊗ₘ (Decomp.choose X).u i a) ≫ q k i := by
  simp only [ι, bilin, LinearMap.mk₂_apply, Preadditive.sum_comp, Category.assoc]
  rw [Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun a _ => by
    rw [biproduct.ι_π_ne _ hj, comp_zero, comp_zero]]
  simp

end Weak

end TensorCategory
