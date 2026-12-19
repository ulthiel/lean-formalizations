/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Coend
public import Ulthiel.TensorCategory.ScalarExtensionModular

/-!
# The coend under scalar extension

Let `C` be a semisimple rigid category over `k` with finitely many simple objects and
finite-dimensional morphism spaces, and let `K/k` be a field extension. The image in `C ⊠ K` of the
coend `⨁ᵢ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ` of `C` (`Ulthiel.TensorCategory.Coend`) is a coend of `C ⊠ K`. Hence
the dimension of `C ⊠ K` is the image of the dimension of `C` (`coendDim_scalarExt`). This is
used in `Ulthiel.TensorCategory.CoendCenter` to compute the dimension of a center that is not
split over an algebraic closure. The arguments are our own.

The structure morphism at an object `(X, p)` of `C ⊠ K` is `(p* ⊗ p) ≫ (1 ⊗ ι_X)`. For the universal
property, the projections `qᵢ : Xᵢ* ⊗ Xᵢ ⟶ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ` split in `C`, and the complement of the
splitting factors through the relations, which every cowedge of `C ⊠ K` kills.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Idempotents TensorProduct

universe w₁ w₂ v u

namespace TensorCategory.ScalarExt

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

set_option linter.unusedSectionVars false

variable {k : Type w₁} [Field k] {K : Type w₂} [Field K] [Algebra k K]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsSemisimple C] [HasFinitelyManySimples C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [ExtendScalars.IsRegular k K C]

open ExtendScalars

theorem pure_add {X Y : ExtendScalars k K C} (f g : X.as ⟶ Y.as) :
    pure (f + g) = pure f + pure g := by
  simp [ExtendScalars.pure, TensorProduct.tmul_add]

theorem pure_sub {X Y : ExtendScalars k K C} (f g : X.as ⟶ Y.as) :
    pure (f - g) = pure f - pure g := by
  simp [ExtendScalars.pure, TensorProduct.tmul_sub]

theorem pure_sum {X Y : ExtendScalars k K C} {ι : Type*} (s : Finset ι) (f : ι → (X.as ⟶ Y.as)) :
    pure (∑ i ∈ s, f i) = ∑ i ∈ s, pure (f i) := by
  simp [ExtendScalars.pure, TensorProduct.tmul_sum]

theorem pure_zero {X Y : ExtendScalars k K C} : pure (0 : X.as ⟶ Y.as) = 0 := by
  simp [ExtendScalars.pure]

/-- `pure` is functorial, with the intermediate object given. -/
theorem pure_comp' {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    pure (X := (⟨A⟩ : ExtendScalars k K C)) (Y := ⟨D⟩) (f ≫ g) =
      pure (X := (⟨A⟩ : ExtendScalars k K C)) (Y := ⟨B⟩) f ≫ pure (Y := ⟨D⟩) g :=
  (pure_comp _ _).symm

variable (k K C) in
/-- The image `⟨⨁ᵢ Xᵢ* ⊗_{End(Xᵢ)} Xᵢ⟩` of the coend of `C` in `C ⊗ K`. -/
abbrev ptE : ExtendScalars k K C := ⟨Weak.pt k C⟩

/-- The structure morphisms `X* ⊗ X ⟶ ptE` in `C ⊗ K`. -/
def ιE (X : ExtendScalars k K C) : Xᘁ ⊗ X ⟶ ptE k K C :=
  pure (X := Xᘁ ⊗ X) (Y := ptE k K C) (Weak.ι k X.as)

theorem ιE_condition {X Y : ExtendScalars k K C} (g : X ⟶ Y) :
    rightAdjointMate g ▷ X ≫ ιE X = (Yᘁ : ExtendScalars k K C) ◁ g ≫ ιE Y := by
  induction g using hom_induction with
  | tmul a g =>
    rw [rightAdjointMate_tmul, tmul_whiskerRight, whiskerLeft_tmul, ιE, ιE, tmul_comp_pure,
      tmul_comp_pure]
    exact congrArg (a ⊗ₜ[k] ·) (Weak.ι_condition (k := k) g)
  | add f g hf hg =>
    rw [rightAdjointMate_add, add_whiskerRight', whiskerLeft_add', Preadditive.add_comp,
      Preadditive.add_comp, hf, hg]

/-- `(g* ⊗ u) ≫ ι = (1 ⊗ (u ≫ g)) ≫ ι`. -/
theorem tensorHom_comp_ιE {X Y Z : ExtendScalars k K C} (g : X ⟶ Y) (u : Z ⟶ X) :
    (rightAdjointMate g ⊗ₘ u) ≫ ιE X = (Yᘁ : ExtendScalars k K C) ◁ (u ≫ g) ≫ ιE Y := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, ιE_condition,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-! ### The cowedge in `C ⊠ K` -/

/-- The structure morphism `(X, p)* ⊗ (X, p) ⟶ ptE` in `C ⊠ K`. -/
def ιK (P : ScalarExt k K C) : Pᘁ ⊗ P ⟶ ofExt (ptE k K C) :=
  ⟨(rightAdjointMate P.p ⊗ₘ P.p) ≫ ιE P.X, by
    change (rightAdjointMate P.p ⊗ₘ P.p) ≫ ((rightAdjointMate P.p ⊗ₘ P.p) ≫ ιE P.X) ≫ 𝟙 _ = _
    rw [Category.comp_id, ← Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
      P.idem]⟩

theorem ιK_f (P : ScalarExt k K C) : (ιK P).f = (rightAdjointMate P.p ⊗ₘ P.p) ≫ ιE P.X := rfl

theorem ιK_condition {P P' : ScalarExt k K C} (f : P ⟶ P') :
    rightAdjointMate f ▷ P ≫ ιK P = (P'ᘁ : ScalarExt k K C) ◁ f ≫ ιK P' := by
  apply Karoubi.hom_ext
  simp only [Karoubi.comp_f, KaroubiMonoidal.whiskerRight_f, KaroubiMonoidal.whiskerLeft_f,
    KaroubiMonoidal.rightAdjointMate_f, ιK_f]
  change (rightAdjointMate f.f ⊗ₘ P.p) ≫ (rightAdjointMate P.p ⊗ₘ P.p) ≫ ιE P.X =
    (rightAdjointMate P'.p ⊗ₘ f.f) ≫ (rightAdjointMate P'.p ⊗ₘ P'.p) ≫ ιE P'.X
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    ← comp_rightAdjointMate, ← comp_rightAdjointMate, Karoubi.p_comp, P.idem, P'.idem,
    Karoubi.comp_p, tensorHom_comp_ιE, tensorHom_comp_ιE, Karoubi.p_comp, Karoubi.comp_p]

variable (k K C) in
/-- The cowedge of `C ⊠ K` on the image of the coend of `C`. -/
def cowedgeK : Cowedge (dualTensor (ScalarExt k K C)) :=
  mkCowedge (ofExt (ptE k K C)) ιK (fun _ _ f => ιK_condition f)

/-- The underlying structure morphism of a cowedge at an object of `C`. -/
def πK (E : Cowedge (dualTensor (ScalarExt k K C))) (X : C) :
    ((⟨X⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨X⟩ : ExtendScalars k K C) ⟶ E.pt.X :=
  (Split.πE E (ofExt ⟨X⟩)).f

theorem πK_condition (E : Cowedge (dualTensor (ScalarExt k K C))) {X Y : C} (v : X ⟶ Y) :
    pure (X := (⟨Y⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨X⟩) (Y := (⟨X⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨X⟩)
        (rightAdjointMate v ▷ X) ≫ πK E X =
      pure (X := (⟨Y⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨X⟩) (Y := (⟨Y⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨Y⟩)
        ((Yᘁ : C) ◁ v) ≫ πK E Y := by
  have h := congrArg Karoubi.Hom.f (Split.πE_condition E (extHom k K v))
  simp only [Karoubi.comp_f, KaroubiMonoidal.whiskerRight_f, KaroubiMonoidal.whiskerLeft_f,
    KaroubiMonoidal.rightAdjointMate_f, extHom_f] at h
  rw [rightAdjointMate_pure] at h
  have hX : (ofExt (⟨X⟩ : ExtendScalars k K C)).p = 𝟙 _ := rfl
  have hY : (ofExt (⟨Y⟩ : ExtendScalars k K C))ᘁ.p = 𝟙 _ := rightAdjointMate_id
  rw [hX, hY, tensorHom_id, id_tensorHom, pure_whiskerRight, whiskerLeft_pure] at h
  exact h

/-! ### The universal property -/

variable (k) in
/-- A section of `qᵢ`. -/
def sQ (i : SimpleClass C) : Weak.Q k i ⟶ i.repᘁ ⊗ i.rep := (Weak.exists_split (k := k) i).choose

variable (k) in
/-- The complement of `qᵢ ≫ sQ i`, through the relations. -/
def tQ (i : SimpleClass C) :=
  (Weak.exists_split (k := k) i).choose_spec.choose

theorem sQ_q (i : SimpleClass C) : sQ k i ≫ Weak.q k i = 𝟙 _ :=
  (Weak.exists_split (k := k) i).choose_spec.choose_spec.1

theorem q_sQ (i : SimpleClass C) : Weak.q k i ≫ sQ k i = 𝟙 _ - tQ k i ≫ Weak.rel k i := by
  have h := (Weak.exists_split (k := k) i).choose_spec.choose_spec.2
  change 𝟙 _ - Weak.q k i ≫ sQ k i = tQ k i ≫ Weak.rel k i at h
  rw [← h, sub_sub_cancel]

/-- A cowedge of `C ⊠ K` kills the relations. -/
theorem pure_rel_πK (E : Cowedge (dualTensor (ScalarExt k K C))) (i : SimpleClass C) :
    pure (X := ⟨_⟩) (Y := (⟨i.rep⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨i.rep⟩) (Weak.rel k i) ≫
      πK E i.rep = 0 := by
  rw [Weak.rel, biproduct.desc_eq, pure_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← pure_comp, Category.assoc, pure_sub, Preadditive.sub_comp, Preadditive.comp_sub,
    πK_condition, sub_self]

theorem pure_q_sQ_πK (E : Cowedge (dualTensor (ScalarExt k K C))) (i : SimpleClass C) :
    pure (X := (⟨i.rep⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨i.rep⟩)
        (Y := (⟨i.rep⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨i.rep⟩) (Weak.q k i ≫ sQ k i) ≫ πK E i.rep =
      πK E i.rep := by
  rw [q_sQ, pure_sub, Preadditive.sub_comp, pure_comp', Category.assoc, pure_rel_πK, comp_zero,
    sub_zero]
  exact Category.id_comp _

/-- The morphism from the image of the coend of `C` to a cowedge of `C ⊠ K`. -/
def dK (E : Cowedge (dualTensor (ScalarExt k K C))) : ptE k K C ⟶ E.pt.X :=
  ∑ i : SimpleClass C, pure (X := ptE k K C) (Y := (⟨i.rep⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨i.rep⟩)
    (biproduct.π (fun i : SimpleClass C => Weak.Q k i) i ≫ sQ k i) ≫ πK E i.rep

theorem πK_comp_p (E : Cowedge (dualTensor (ScalarExt k K C))) (X : C) :
    πK E X ≫ E.pt.p = πK E X := Karoubi.comp_p _

theorem dK_comp_p (E : Cowedge (dualTensor (ScalarExt k K C))) : dK E ≫ E.pt.p = dK E := by
  simp only [dK, Preadditive.sum_comp, Category.assoc, πK_comp_p]

/-- The structure morphisms of `C ⊗ K` followed by `dK` are those of the cowedge. -/
theorem ιE_comp_dK (E : Cowedge (dualTensor (ScalarExt k K C))) (X : ExtendScalars k K C) :
    ιE X ≫ dK E = πK E X.as := by
  set D := Decomp.choose X.as
  have step (i : SimpleClass C) (a : D.ι i) :
      pure (X := Xᘁ ⊗ X) (Y := (⟨i.rep⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨i.rep⟩)
          ((rightAdjointMate (D.v i a) ⊗ₘ D.u i a) ≫ Weak.q k i ≫ sQ k i) ≫ πK E i.rep =
        pure (X := Xᘁ ⊗ X) (Y := Xᘁ ⊗ X) ((X.asᘁ : C) ◁ (D.u i a ≫ D.v i a)) ≫ πK E X.as := by
    rw [pure_comp', Category.assoc, pure_q_sQ_πK, MonoidalCategory.tensorHom_def', pure_comp',
      Category.assoc, πK_condition, ← Category.assoc, ← pure_comp']
    erw [← MonoidalCategory.whiskerLeft_comp]
    rfl
  calc ιE X ≫ dK E = ∑ i : SimpleClass C, ∑ a, pure (X := Xᘁ ⊗ X)
        (Y := (⟨i.rep⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨i.rep⟩)
          ((rightAdjointMate (D.v i a) ⊗ₘ D.u i a) ≫ Weak.q k i ≫ sQ k i) ≫ πK E i.rep := by
        simp only [dK, ιE, Preadditive.comp_sum, ← Category.assoc, pure_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Weak.ι_π, Preadditive.sum_comp, pure_sum, Preadditive.sum_comp]
    _ = ∑ i : SimpleClass C, ∑ a, pure (X := Xᘁ ⊗ X) (Y := Xᘁ ⊗ X)
          ((X.asᘁ : C) ◁ (D.u i a ≫ D.v i a)) ≫ πK E X.as := by simp only [step]
    _ = πK E X.as := by
        have hs : ∑ i, ∑ a, (X.asᘁ : C) ◁ (D.u i a ≫ D.v i a) = 𝟙 _ := by
          simp only [← CategoryTheory.whiskerLeft_sum, D.sum_eq, MonoidalCategory.whiskerLeft_id]
        simp only [← Preadditive.sum_comp, ← pure_sum]
        rw [hs]
        exact Category.id_comp _

/-- The structure morphism of a cowedge at `(X, p)` in terms of that at `X`. -/
theorem πE_f (E : Cowedge (dualTensor (ScalarExt k K C))) (P : ScalarExt k K C) :
    (Split.πE E P).f = (rightAdjointMate P.p ⊗ₘ 𝟙 P.X) ≫ πK E P.X.as := by
  have h := congrArg Karoubi.Hom.f (Split.πE_condition E (Karoubi.decompId_p P))
  simp only [Karoubi.comp_f, KaroubiMonoidal.whiskerRight_f, KaroubiMonoidal.whiskerLeft_f,
    KaroubiMonoidal.rightAdjointMate_f, Karoubi.decompId_p_f] at h
  rw [← Karoubi.p_comp (Split.πE E P)]
  exact h.symm

/-- The cowedge condition for the idempotent of `(X, p)`. -/
theorem πK_idem (E : Cowedge (dualTensor (ScalarExt k K C))) (P : ScalarExt k K C) :
    (𝟙 _ ⊗ₘ P.p) ≫ πK E P.X.as = (rightAdjointMate P.p ⊗ₘ 𝟙 P.X) ≫ πK E P.X.as := by
  have h := congrArg Karoubi.Hom.f (Split.πE_condition E ((toKaroubi _).map P.p))
  simp only [Karoubi.comp_f, KaroubiMonoidal.whiskerRight_f, KaroubiMonoidal.whiskerLeft_f,
    KaroubiMonoidal.rightAdjointMate_f, toKaroubi_map_f] at h
  have hX : (ofExt P.X).p = 𝟙 _ := rfl
  have hY : (ofExt P.X)ᘁ.p = 𝟙 _ := rightAdjointMate_id
  rw [hX, hY] at h
  exact h.symm

/-- The morphism from the image of the coend to a cowedge, in `C ⊠ K`. -/
def descK (E : Cowedge (dualTensor (ScalarExt k K C))) : ofExt (ptE k K C) ⟶ E.pt :=
  ⟨dK E, by
    change 𝟙 _ ≫ dK E ≫ E.pt.p = dK E
    rw [dK_comp_p, Category.id_comp]⟩

theorem ιK_descK (E : Cowedge (dualTensor (ScalarExt k K C))) (P : ScalarExt k K C) :
    ιK P ≫ descK E = Split.πE E P := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f, πE_f, ιK_f, Category.assoc]
  change (rightAdjointMate P.p ⊗ₘ P.p) ≫ ιE P.X ≫ dK E = _
  rw [ιE_comp_dK]
  calc (rightAdjointMate P.p ⊗ₘ P.p) ≫ πK E P.X.as =
        (rightAdjointMate P.p ⊗ₘ 𝟙 P.X) ≫ (𝟙 _ ⊗ₘ P.p) ≫ πK E P.X.as := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    _ = _ := by
        rw [πK_idem, ← Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate, P.idem,
          Category.comp_id]

theorem descK_unique (E : Cowedge (dualTensor (ScalarExt k K C))) (m : ofExt (ptE k K C) ⟶ E.pt)
    (hm : ∀ P : ScalarExt k K C, ιK P ≫ m = Split.πE E P) : m = descK E := by
  apply Karoubi.hom_ext
  change m.f = dK E
  have hi (i : SimpleClass C) :
      pure (X := (⟨Weak.Q k i⟩ : ExtendScalars k K C)) (Y := ptE k K C)
        (biproduct.ι (fun i : SimpleClass C => Weak.Q k i) i) ≫ m.f =
      pure (X := (⟨Weak.Q k i⟩ : ExtendScalars k K C))
        (Y := (⟨i.rep⟩ : ExtendScalars k K C)ᘁ ⊗ ⟨i.rep⟩) (sQ k i) ≫ πK E i.rep := by
    have h1 := congrArg Karoubi.Hom.f (hm (ofExt ⟨i.rep⟩))
    have hp : (ofExt (⟨i.rep⟩ : ExtendScalars k K C)).p = 𝟙 _ := rfl
    rw [Karoubi.comp_f, ιK_f, hp, rightAdjointMate_id, id_tensorHom_id, Category.id_comp] at h1
    change ιE ⟨i.rep⟩ ≫ m.f = πK E i.rep at h1
    rw [← h1, ιE, Weak.ι_rep, ← Category.assoc, pure_comp, ← Category.assoc (sQ k i), sQ_q,
      Category.id_comp]
  calc m.f = 𝟙 _ ≫ m.f := (Category.id_comp _).symm
    _ = ∑ i : SimpleClass C, pure (X := ptE k K C) (Y := ⟨Weak.Q k i⟩)
          (biproduct.π (fun i : SimpleClass C => Weak.Q k i) i) ≫
          pure (Y := ptE k K C) (biproduct.ι (fun i : SimpleClass C => Weak.Q k i) i) ≫ m.f := by
        rw [id_eq_pure]
        change pure (X := ptE k K C) (Y := ptE k K C)
          (𝟙 (⨁ fun i : SimpleClass C => Weak.Q k i)) ≫ m.f = _
        rw [← biproduct.total, pure_sum, Preadditive.sum_comp]
        simp only [pure_comp', Category.assoc]
    _ = dK E := by
        simp only [hi, dK, pure_comp', Category.assoc]

/-- The image of the coend of `C` is a coend of `C ⊠ K`. -/
def isColimitCowedgeK : IsColimit (cowedgeK k K C) :=
  Multicofork.IsColimit.mk _ (fun E => descK E) (fun E P => ιK_descK E P)
    (fun E m hm => descK_unique E m hm)

theorem hasCoend_scalarExt : HasCoend (dualTensor (ScalarExt k K C)) :=
  ⟨⟨⟨_, isColimitCowedgeK⟩⟩⟩

/-- The dimension of `C ⊠ K` is the image of the dimension of `C`. -/
theorem coendDim_scalarExt [PivotalCategory C] [HasCoend (dualTensor C)]
    [HasCoend (dualTensor (ScalarExt k K C))] :
    coendDim (ScalarExt k K C) = unitHom k K (coendDim C) := by
  rw [coendDim_eq _ isColimitCowedgeK, coendDim_eq _ (Weak.isColimitCowedge (k := k))]
  change leftTrace (𝟙 (ofExt (ptE k K C))) = _
  rw [show 𝟙 (ofExt (ptE k K C)) = extHom k K (𝟙 (Weak.pt k C)) from
    ((toKaroubi _).map_id _).symm, leftTrace_extHom]
  rfl

end TensorCategory.ScalarExt
