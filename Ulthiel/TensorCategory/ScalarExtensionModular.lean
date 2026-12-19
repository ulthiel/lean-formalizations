/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Modular
public import Ulthiel.TensorCategory.ScalarExtensionPivotal
public import Ulthiel.TensorCategory.KaroubiBraided

/-!
# Scalar extension of weak modular categories

Let `C` be a braided pivotal weak fusion category over `k` and `K/k` a field extension such that
`C ⊠ K` is weak fusion, for instance `k` perfect. The functor `C → C ⊠ K` induces a `k`-linear map
`ι : HH₀(C) → HH₀(C ⊠ K)` of trace spaces (`Ulthiel.TensorCategory.Modular`). We show:

* the image of `ι` spans `HH₀(C ⊠ K)` over `K`: an endomorphism of `(X, p)` has the same class as the
  endomorphism `p f p` of `(X, 1)`, which is a `K`-linear combination of morphisms of `C`;
* `ι` is injective: a linear form `φ` on `HH₀(C)` extends to the linear form `a ⊗ f ↦ a φ([f])` on
  `HH₀(C ⊠ K)`;
* `ι` is compatible with the trace pairings, since traces and braidings of `C ⊠ K` are computed in
  `C`.

By linear algebra, the trace pairing of `C` is nondegenerate if and only if that of `C ⊠ K` is. Hence
`C` is weak modular if and only if `C ⊠ K` is; if `C ⊠ K` is split, this means that `C ⊠ K` is
modular (`ScalarExt.isWeakModular_iff_isModular`). This is used in
`Ulthiel.TensorCategory.CenterModular` for the center of a fusion category that is not split and
for its scalar extensions. The arguments are our own.

## Main results

* `TensorCategory.ScalarExt.isNondegenerate_iff`: the trace pairing of `C` is nondegenerate if and
  only if that of `C ⊠ K` is.
* `TensorCategory.ScalarExt.isWeakModular_iff`: `C` is weak modular if and only if `C ⊠ K` is.
* `TensorCategory.ScalarExt.isWeakModular_iff_isModular`: if `C ⊠ K` is split, then `C` is weak
  modular if and only if `C ⊠ K` is modular.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Idempotents TensorProduct Module

universe w₁ w₂ v u

namespace TensorCategory

set_option linter.unusedSectionVars false

attribute [-instance] hasRightDualUnit

variable {k : Type w₁} [Field k] {K : Type w₂} [Field K] [Algebra k K]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [ExtendScalars.IsRegular k K C]

namespace ScalarExt

variable (k K) in
/-- The morphism `1 ⊗ f` of `C ⊠ K` between objects of `C`. -/
abbrev extHom {X Y : C} (f : X ⟶ Y) :
    ofExt (⟨X⟩ : ExtendScalars k K C) ⟶ ofExt (⟨Y⟩ : ExtendScalars k K C) :=
  (toKaroubi _).map (ExtendScalars.pure (X := ⟨X⟩) (Y := ⟨Y⟩) f)

@[simp]
theorem extHom_f {X Y : C} (f : X ⟶ Y) :
    (extHom k K f).f = ExtendScalars.pure (X := ⟨X⟩) (Y := ⟨Y⟩) f := rfl

theorem extHom_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    extHom k K (f ≫ g) = extHom k K f ≫ extHom k K g := by
  apply Karoubi.hom_ext; simp

theorem extHom_add {X Y : C} (f g : X ⟶ Y) : extHom k K (f + g) = extHom k K f + extHom k K g := by
  apply Karoubi.hom_ext; simp [ExtendScalars.pure, TensorProduct.tmul_add]

theorem extHom_smul {X Y : C} (c : k) (f : X ⟶ Y) :
    extHom k K (c • f) = algebraMap k K c • extHom k K f := by
  apply Karoubi.hom_ext
  simp only [extHom_f, KaroubiMonoidal.smul_f, ExtendScalars.pure]
  change (1 : K) ⊗ₜ[k] (c • f) = algebraMap k K c • ((1 : K) ⊗ₜ[k] f)
  rw [TensorProduct.tmul_smul]
  exact (algebraMap_smul K c _).symm

theorem extHom_zero {X Y : C} : extHom k K (0 : X ⟶ Y) = 0 := by
  apply Karoubi.hom_ext; simp [ExtendScalars.pure]

variable (k K) in
/-- The map `End(𝟙) → End(𝟙)` induced by `C → C ⊠ K`. -/
abbrev unitHom (x : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ (ScalarExt k K C) ⟶ 𝟙_ (ScalarExt k K C) :=
  extHom k K x

theorem unitHom_smul_id (c : k) :
    unitHom k K (c • 𝟙 (𝟙_ C)) = algebraMap k K c • 𝟙 (𝟙_ (ScalarExt k K C)) := by
  rw [unitHom, extHom_smul]
  rfl

section Pivotal

variable [PivotalCategory C]

/-- The left trace in `C ⊠ K` of a morphism of `C` is its left trace in `C`. -/
theorem leftTrace_extHom {X : C} (f : X ⟶ X) :
    leftTrace (extHom k K f) = unitHom k K (leftTrace f) := by
  apply Karoubi.hom_ext
  rw [KaroubiMonoidal.leftTrace_f]
  exact ExtendScalars.leftTrace_tmul (X := ⟨X⟩) 1 f

variable [BraidedCategory C]

/-- The trace pairing of `C ⊠ K` on morphisms of `C` is the trace pairing of `C`. -/
theorem pairHom_extHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    pairHom (extHom k K f) (extHom k K g) = unitHom k K (pairHom f g) := by
  have h : ((extHom k K f ⊗ₘ extHom k K g) ≫ (β_ _ _).hom ≫ (β_ _ _).hom).f =
      ExtendScalars.pure (X := ⟨X⟩ ⊗ ⟨Y⟩) (Y := ⟨X⟩ ⊗ ⟨Y⟩)
        ((f ⊗ₘ g) ≫ (β_ X Y).hom ≫ (β_ Y X).hom) := by
    have hb (P Q : ScalarExt k K C) : (β_ P Q).hom.f = (β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p) := rfl
    rw [Karoubi.comp_f, Karoubi.comp_f, KaroubiMonoidal.tensorHom_f, hb, hb]
    simp only [toKaroubi_obj_p, toKaroubi_obj_X, id_tensorHom_id, Category.comp_id, extHom_f]
    simp only [ExtendScalars.braiding_hom_def, ExtendScalars.tensorHom_def',
      ExtendScalars.pure_whiskerRight, ExtendScalars.whiskerLeft_pure, ExtendScalars.pure_comp]
    rw [tensorHom_def, Category.assoc]
  apply Karoubi.hom_ext
  rw [pairHom, KaroubiMonoidal.leftTrace_f, h]
  exact ExtendScalars.leftTrace_tmul (X := ⟨X⟩ ⊗ ⟨Y⟩) 1 _

end Pivotal

/-! ### Trace spaces -/

section TraceSpace

open TraceSpace

/-- The `k`-module structure of `HH₀(C ⊠ K)` by restriction of scalars. -/
instance : Module k (TraceSpace K (ScalarExt k K C)) := Module.compHom _ (algebraMap k K)

instance : IsScalarTower k K (TraceSpace K (ScalarExt k K C)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable (k K C) in
/-- The `k`-linear map `HH₀(C) → HH₀(C ⊠ K)` induced by `C → C ⊠ K`. -/
def iota : TraceSpace k C →ₗ[k] TraceSpace K (ScalarExt k K C) :=
  lift (fun X =>
    { toFun := fun f => cls (extHom k K f)
      map_add' := fun f g => by rw [extHom_add, cls_add]
      map_smul' := fun c f => by rw [extHom_smul, cls_smul]; rfl })
    (fun f g => by
      change cls (extHom k K (f ≫ g)) = cls (extHom k K (g ≫ f))
      rw [extHom_comp, extHom_comp, cls_comp_comm])

@[simp]
theorem iota_cls {X : C} (f : X ⟶ X) : iota k K C (cls f) = cls (extHom k K f) := by
  simp [iota]

/-- The image of `HH₀(C)` spans `HH₀(C ⊠ K)` over `K`. -/
theorem span_iota : Submodule.span K (Set.range (iota k K C)) = ⊤ := by
  -- A morphism of `C ⊗ K` is a `K`-linear combination of morphisms of `C`.
  have key (Z : C) (u : (⟨Z⟩ : ExtendScalars k K C) ⟶ ⟨Z⟩) :
      cls ((toKaroubi _).map u) ∈ Submodule.span K (Set.range (iota k K C)) := by
    induction u using ExtendScalars.hom_induction with
    | tmul a f =>
      have h : (toKaroubi _).map (show (⟨Z⟩ : ExtendScalars k K C) ⟶ ⟨Z⟩ from a ⊗ₜ[k] f) =
          a • extHom k K f := by
        apply Karoubi.hom_ext
        change a ⊗ₜ[k] f = a • ((1 : K) ⊗ₜ[k] f)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, cls_smul, ← iota_cls]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨_, rfl⟩)
    | add u w hu hw =>
      have h : (toKaroubi _).map (u + w) = (toKaroubi _).map u + (toKaroubi _).map w := by
        apply Karoubi.hom_ext; rfl
      rw [h, cls_add]
      exact Submodule.add_mem _ hu hw
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  induction z using TraceSpace.induction with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | cls F =>
    rename_i P
    -- `F` has the same class as the endomorphism `p F p` of `(X, 1)`.
    have hF : F = F ≫ P.decompId_i ≫ P.decompId_p := by
      rw [← Karoubi.decompId, Category.comp_id]
    have hG : P.decompId_p ≫ F ≫ P.decompId_i =
        (toKaroubi _).map (P.decompId_p ≫ F ≫ P.decompId_i).f := by
      apply Karoubi.hom_ext; rfl
    rw [hF, ← Category.assoc, cls_comp_comm, ← Category.assoc, Category.assoc, hG]
    exact key P.X.as _

/-- A linear form `φ` on `HH₀(C)` extends to the linear form `a ⊗ f ↦ a φ([f])` on morphisms of
`C ⊗ K`. -/
def extForm (φ : TraceSpace k C →ₗ[k] k) (Z : C) :
    ((⟨Z⟩ : ExtendScalars k K C) ⟶ ⟨Z⟩) →ₗ[K] K :=
  (TensorProduct.AlgebraTensorModule.rid k K K).toLinearMap ∘ₗ
    LinearMap.baseChange K (φ ∘ₗ clsL Z)

theorem extForm_tmul (φ : TraceSpace k C →ₗ[k] k) {Z : C} (a : K) (f : Z ⟶ Z) :
    extForm φ Z (show (⟨Z⟩ : ExtendScalars k K C) ⟶ ⟨Z⟩ from a ⊗ₜ[k] f) =
      φ (cls f) • a := by
  change (TensorProduct.AlgebraTensorModule.rid k K K)
    (LinearMap.baseChange K (φ ∘ₗ clsL Z) (a ⊗ₜ[k] f)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul]
  rfl

theorem extForm_comp (φ : TraceSpace k C →ₗ[k] k) {Y Z : C}
    (u : (⟨Y⟩ : ExtendScalars k K C) ⟶ ⟨Z⟩) (w : (⟨Z⟩ : ExtendScalars k K C) ⟶ ⟨Y⟩) :
    extForm φ Y (u ≫ w) = extForm φ Z (w ≫ u) := by
  induction u using ExtendScalars.hom_induction with
  | add u u' hu hu' => rw [ExtendScalars.add_comp, ExtendScalars.comp_add, map_add, map_add, hu, hu']
  | tmul a f =>
    induction w using ExtendScalars.hom_induction with
    | add w w' hw hw' =>
      rw [ExtendScalars.add_comp, ExtendScalars.comp_add, map_add, map_add, hw, hw']
    | tmul b g =>
      rw [ExtendScalars.tmul_comp_tmul, ExtendScalars.tmul_comp_tmul, extForm_tmul, extForm_tmul,
        cls_comp_comm, mul_comm]

/-- The extension of a linear form on `HH₀(C)` to `HH₀(C ⊠ K)`. -/
def extTraceForm (φ : TraceSpace k C →ₗ[k] k) : TraceSpace K (ScalarExt k K C) →ₗ[K] K :=
  lift (fun P =>
    { toFun := fun F => extForm φ P.X.as F.f
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun c F => map_smul (extForm φ P.X.as) c F.f })
    (fun F G => extForm_comp φ F.f G.f)

theorem extTraceForm_iota (φ : TraceSpace k C →ₗ[k] k) (x : TraceSpace k C) :
    extTraceForm φ (iota k K C x) = algebraMap k K (φ x) := by
  induction x using TraceSpace.induction with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | cls f =>
    rw [iota_cls, extTraceForm]
    erw [lift_cls]
    · change extForm φ _ ((1 : K) ⊗ₜ[k] f) = _
      rw [extForm_tmul, Algebra.smul_def, mul_one]
    · exact fun F G => extForm_comp φ F.f G.f

/-- The map `HH₀(C) → HH₀(C ⊠ K)` is injective. -/
theorem iota_injective : Function.Injective (iota k K C) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff k x).mp fun φ => ?_
  have h := extTraceForm_iota (K := K) φ x
  rw [hx, map_zero] at h
  exact (FaithfulSMul.algebraMap_injective k K) (by rw [← h, map_zero])

end TraceSpace

/-! ### Nondegeneracy and sphericity -/

section Main

open TraceSpace

variable [PivotalCategory C] [BraidedCategory C]

theorem unitHom_zero : unitHom k K (0 : 𝟙_ C ⟶ 𝟙_ C) = 0 := extHom_zero

theorem unitHom_add (a b : 𝟙_ C ⟶ 𝟙_ C) : unitHom k K (a + b) = unitHom k K a + unitHom k K b :=
  extHom_add a b

/-- The map `HH₀(C) → HH₀(C ⊠ K)` is compatible with the trace pairings. -/
theorem tracePairing_iota (x y : TraceSpace k C) :
    tracePairing K (ScalarExt k K C) (iota k K C x) (iota k K C y) =
      unitHom k K (tracePairing k C x y) := by
  induction x using TraceSpace.induction with
  | zero => simp [unitHom_zero]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', unitHom_add]
  | cls f =>
    induction y using TraceSpace.induction with
    | zero => simp [unitHom_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy', unitHom_add]
    | cls g =>
      rw [iota_cls, iota_cls, tracePairing_cls]
      erw [tracePairing_cls]
      exact pairHom_extHom f g

/-- If `End(𝟙) = k` in `C` and `End(𝟙) = K` in `C ⊠ K`, the map `End(𝟙) → End(𝟙)` is injective. -/
theorem unitHom_injective (h1 : IsScalar k (𝟙_ C)) (h1K : IsScalar K (𝟙_ (ScalarExt k K C))) :
    Function.Injective (unitHom k K (C := C)) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := h1.2 a
  obtain ⟨c', rfl⟩ := h1.2 b
  simp only [unitHom_smul_id] at hab
  have := FaithfulSMul.algebraMap_injective k K (h1K.1 hab)
  rw [this]

/-- If the trace pairing of `C ⊠ K` is nondegenerate, so is that of `C`. -/
theorem isNondegenerate_of_scalarExt (hD : IsNondegenerate K (ScalarExt k K C)) :
    IsNondegenerate k C := by
  intro x hx
  apply iota_injective (k := k) (K := K) (C := C)
  rw [map_zero]
  refine hD _ fun w => ?_
  have hw : w ∈ Submodule.span K (Set.range (iota k K C)) :=
    (span_iota (k := k) (K := K) (C := C)) ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, rfl⟩ := hw
    rw [tracePairing_iota, hx y, unitHom_zero]
  | zero => rw [map_zero]
  | add w w' _ _ hw hw' => rw [map_add, hw, hw', add_zero]
  | smul a w _ hw => rw [map_smul, hw, smul_zero]

/-- If `End(𝟙) = k` in `C`, `End(𝟙) = K` in `C ⊠ K`, `HH₀(C)` is finite-dimensional and the trace
pairing of `C` is nondegenerate, so is that of `C ⊠ K`.

Choose a basis `b_j` of `HH₀(C)` and, by nondegeneracy, elements `e_l` with `s(b_j, e_l) = δ_jl`.
The `ι(b_j)` span `HH₀(C ⊠ K)`. If `z = Σ a_j ι(b_j)` pairs trivially with everything, then
`0 = s(z, ι(e_l)) = a_l`. -/
theorem isNondegenerate_scalarExt [FiniteDimensional k (TraceSpace k C)] (h1 : IsScalar k (𝟙_ C))
    (h1K : IsScalar K (𝟙_ (ScalarExt k K C))) (hC : IsNondegenerate k C) :
    IsNondegenerate K (ScalarExt k K C) := by
  set V := TraceSpace k C
  -- The trace pairing of `C` with values in `k`.
  let E : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] k :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C))) h1).symm
  have hE (t : 𝟙_ C ⟶ 𝟙_ C) : t = E t • 𝟙 (𝟙_ C) := by
    have := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C))) h1).apply_symm_apply t
    exact this.symm
  let Φ : V →ₗ[k] Module.Dual k V := (tracePairing k C).compr₂ E.toLinearMap
  have hΦ (x y : V) : Φ x y = E (tracePairing k C x y) := rfl
  have hΦsymm (x y : V) : Φ x y = Φ y x := by rw [hΦ, hΦ, tracePairing_symm]
  have hΦinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => hC x fun y => ?_
    have : Φ x y = 0 := by rw [hx]; rfl
    rw [hE (tracePairing k C x y), ← hΦ, this, zero_smul]
  have hΦsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := k) (V := V)).symm).mp hΦinj
  let b := Module.finBasis k V
  choose e he using fun l => hΦsurj (b.coord l)
  have hbe (j l) : Φ (b j) (e l) = if j = l then 1 else 0 := by
    rw [hΦsymm, he, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  -- The `ι(b_j)` span `HH₀(C ⊠ K)`.
  have hspan : Submodule.span K (Set.range fun j => iota k K C (b j)) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← span_iota (k := k) (K := K) (C := C), Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  intro z hz
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (hspan ▸ Submodule.mem_top : z ∈ Submodule.span K (Set.range fun j => iota k K C (b j)))
  have ha (l) : a l = 0 := by
    have h := hz (iota k K C (e l))
    have hterm (j) : tracePairing K (ScalarExt k K C) (a j • iota k K C (b j)) (iota k K C (e l)) =
        (a j * algebraMap k K (if j = l then 1 else 0)) • 𝟙 (𝟙_ (ScalarExt k K C)) := by
      rw [map_smul, LinearMap.smul_apply, tracePairing_iota, hE (tracePairing k C _ _), ← hΦ,
        hbe, unitHom_smul_id, smul_smul]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => hterm j,
      ← Finset.sum_smul] at h
    simp only [apply_ite, map_one, map_zero, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    exact h1K.1 (by simpa using h)
  simp [ha]

/-- If `End(𝟙) = k` in `C` and `End(𝟙) = K` in `C ⊠ K`, then `C` is trace spherical if and only if
`C ⊠ K` is. -/
theorem isTraceSpherical_iff (h1 : IsScalar k (𝟙_ C)) (h1K : IsScalar K (𝟙_ (ScalarExt k K C))) :
    IsTraceSpherical C ↔ IsTraceSpherical (ScalarExt k K C) := by
  rw [isTraceSpherical_iff_leftTrace_rightAdjointMate h1,
    isTraceSpherical_iff_leftTrace_rightAdjointMate h1K]
  refine ⟨fun h P F => ?_, fun h X f => ?_⟩
  · apply Karoubi.hom_ext
    rw [KaroubiMonoidal.leftTrace_f, KaroubiMonoidal.leftTrace_f, KaroubiMonoidal.rightAdjointMate_f]
    exact leftTrace_rightAdjointMate_extendScalars (fun f => h f) F.f
  · apply unitHom_injective h1 h1K
    have e2 : unitHom k K (leftTrace (fᘁ)) = leftTrace ((extHom k K f)ᘁ) := by
      apply Karoubi.hom_ext
      rw [KaroubiMonoidal.leftTrace_f, KaroubiMonoidal.rightAdjointMate_f]
      change _ = leftTrace (rightAdjointMate (ExtendScalars.pure (X := (⟨X⟩ : ExtendScalars k K C))
        (Y := ⟨X⟩) f))
      rw [ExtendScalars.rightAdjointMate_pure]
      exact (ExtendScalars.leftTrace_tmul (X := ⟨Xᘁ⟩) 1 (fᘁ)).symm
    rw [← leftTrace_extHom, e2, h]

end Main

/-! ### The Frobenius form -/

section Frobenius

open TraceSpace

/-- The isomorphism `X ⊗ Y ≅ X ⊗ Y` in `C ⊠ K` between the tensor product of two objects of `C`
and the object of `C` given by their tensor product. -/
def tensorOfExtIso (X Y : C) :
    ofExt (⟨X⟩ : ExtendScalars k K C) ⊗ ofExt (⟨Y⟩ : ExtendScalars k K C) ≅
      ofExt (⟨X ⊗ Y⟩ : ExtendScalars k K C) where
  hom := ⟨𝟙 _, by simp⟩
  inv := ⟨𝟙 _, by simp⟩
  hom_inv_id := by apply Karoubi.hom_ext; simp
  inv_hom_id := by apply Karoubi.hom_ext; simp

theorem tensorHom_extHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    extHom k K f ⊗ₘ extHom k K g =
      (tensorOfExtIso X Y).hom ≫ extHom k K (f ⊗ₘ g) ≫ (tensorOfExtIso X Y).inv := by
  apply Karoubi.hom_ext
  simp only [KaroubiMonoidal.tensorHom_f, extHom_f, Karoubi.comp_f, tensorOfExtIso]
  rw [Category.id_comp, Category.comp_id, ExtendScalars.tensorHom_def',
    ExtendScalars.pure_whiskerRight, ExtendScalars.whiskerLeft_pure, ExtendScalars.pure_comp,
    tensorHom_def]
  rfl

/-- The map `HH₀(C) → HH₀(C ⊠ K)` is multiplicative. -/
theorem iota_traceMul (x y : TraceSpace k C) :
    iota k K C (traceMul k C x y) = traceMul K (ScalarExt k K C) (iota k K C x) (iota k K C y) := by
  induction x using TraceSpace.induction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | cls f =>
    induction y using TraceSpace.induction with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | cls g =>
      rw [traceMul_cls, iota_cls, iota_cls, iota_cls]
      erw [traceMul_cls]
      rw [tensorHom_extHom, cls_conj]

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- Morphisms of `C ⊠ K` between objects of `C ⊗ K` are morphisms of `C ⊗ K`. -/
def homOfExtEquiv (A B : ExtendScalars k K C) : (ofExt A ⟶ ofExt B) ≃ₗ[K] (A ⟶ B) where
  toFun F := F.f
  invFun h := (toKaroubi _).map h
  left_inv F := by apply Karoubi.hom_ext; rfl
  right_inv h := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map `HH₀(C) → HH₀(C ⊠ K)` is compatible with `unitTrace`. -/
theorem unitTrace_iota (x : TraceSpace k C) :
    unitTrace K (iota k K C x) = algebraMap k K (unitTrace k x) := by
  induction x using TraceSpace.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | cls f =>
    rename_i X
    rw [iota_cls]
    erw [unitTrace_cls]
    rw [unitTrace_cls]
    let e : (ofExt (⟨X⟩ : ExtendScalars k K C) ⟶ 𝟙_ (ScalarExt k K C)) ≃ₗ[K]
        ((⟨X⟩ : ExtendScalars k K C) ⟶ 𝟙_ (ExtendScalars k K C)) := homOfExtEquiv _ _
    have hconj : e.conj (Linear.leftComp K (𝟙_ (ScalarExt k K C)) (extHom k K f)) =
        LinearMap.baseChange K (Linear.leftComp k (𝟙_ C) f) := by
      apply LinearMap.ext
      intro h
      induction h using ExtendScalars.hom_induction with
      | add h h' hh hh' => rw [map_add, map_add, hh, hh']
      | tmul a h =>
        simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, Linear.leftComp_apply]
        change (extHom k K f ≫ e.symm (a ⊗ₜ[k] h)).f = _
        rw [Karoubi.comp_f, extHom_f]
        change ExtendScalars.pure f ≫ (show (⟨X⟩ : ExtendScalars k K C) ⟶ 𝟙_ _ from a ⊗ₜ[k] h) = _
        rw [ExtendScalars.pure_comp_tmul, LinearMap.baseChange_tmul]
        rfl
    rw [← LinearMap.trace_conj' _ e, hconj]
    exact LinearMap.trace_baseChange (Linear.leftComp k (𝟙_ C) f) K

/-- For a weak fusion category over a perfect field, the Frobenius form `(x, y) ↦ t(x · y)` is
nondegenerate: it becomes the duality permutation matrix after extending scalars to an algebraic
closure. -/
theorem unitTrace_traceMul_nondegenerate_of_scalarExt [IsWeakFusion k C]
    [IsFusion K (ScalarExt k K C)] (x : TraceSpace k C)
    (hx : ∀ y, unitTrace k (traceMul k C x y) = 0) : x = 0 := by
  apply iota_injective (k := k) (K := K) (C := C)
  rw [map_zero]
  refine unitTrace_traceMul_nondegenerate _ fun w => ?_
  have hw : w ∈ Submodule.span K (Set.range (iota k K C)) :=
    (span_iota (k := k) (K := K) (C := C)) ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, rfl⟩ := hw
    rw [← iota_traceMul, unitTrace_iota, hx y, map_zero]
  | zero => rw [map_zero, map_zero]
  | add w w' _ _ hw hw' => rw [map_add, map_add, hw, hw', add_zero]
  | smul a w _ hw => rw [map_smul, map_smul, hw, smul_zero]

end Frobenius

/-! ### Weak modular categories -/

section WeakFusion

set_option linter.overlappingInstances false

variable [PivotalCategory C] [BraidedCategory C] [IsWeakFusion k C]

/-- The trace pairing of `C` is nondegenerate if and only if that of `C ⊠ K` is. -/
theorem isNondegenerate_iff :
    IsNondegenerate k C ↔ IsNondegenerate K (ScalarExt k K C) := by
  have h1K := (ScalarExt.isWeakFusion (k := k) (K := K) (C := C)).isScalar_unit
  have h := IsWeakFusion.toIsWeakMultifusion (k := k) (C := C)
  have : IsSemisimple C := h.toIsSemisimple
  have : HasFinitelyManySimples C := h.toHasFinitelyManySimples
  have : FiniteDimensional k (TraceSpace k C) := TraceSpace.finiteDimensional
  exact ⟨isNondegenerate_scalarExt IsWeakFusion.isScalar_unit h1K, isNondegenerate_of_scalarExt⟩

/-- `C` is weak modular if and only if `C ⊠ K` is. -/
theorem isWeakModular_iff :
    letI := ScalarExt.isWeakFusion (k := k) (K := K) (C := C)
    IsWeakModular k C ↔ IsWeakModular K (ScalarExt k K C) := by
  have h1K := (ScalarExt.isWeakFusion (k := k) (K := K) (C := C)).isScalar_unit
  rw [IsWeakModular, IsWeakModular, isTraceSpherical_iff (K := K) IsWeakFusion.isScalar_unit h1K,
    isNondegenerate_iff (K := K)]

/-- If `C ⊠ K` is split, then `C` is weak modular if and only if `C ⊠ K` is modular. -/
theorem isWeakModular_iff_isModular [IsSplit K (ScalarExt k K C)] :
    letI := ScalarExt.isFusion_of_isSplit (k := k) (K := K) (C := C)
    IsWeakModular k C ↔ IsModular K (ScalarExt k K C) := by
  let _ := ScalarExt.isFusion_of_isSplit (k := k) (K := K) (C := C)
  exact (isWeakModular_iff (K := K)).trans (TensorCategory.isWeakModular_iff_isModular K _)

/-- If `K` is algebraically closed, then `C` is weak modular if and only if `C ⊠ K` is modular. -/
theorem isWeakModular_iff_isModular_of_isAlgClosed [IsAlgClosed K] :
    letI := ScalarExt.isFusion_of_isAlgClosed (k := k) (K := K) (C := C)
    IsWeakModular k C ↔ IsModular K (ScalarExt k K C) := by
  have := (ScalarExt.isFusion_of_isAlgClosed (k := k) (K := K) (C := C)).toIsSplit
  exact isWeakModular_iff_isModular

end WeakFusion

end ScalarExt

end TensorCategory
