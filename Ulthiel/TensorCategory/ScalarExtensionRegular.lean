/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.ScalarExtension
public import Ulthiel.TensorCategory.Multiplicity
public import Ulthiel.CategoryTheory.RegularAbelian
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Ulthiel.RingTheory.SemisimpleBaseChange

/-!
# Regular morphisms in the scalar extension of a semisimple category

Let `C` be a `k`-linear semisimple abelian category and `K/k` a field extension. We show that every
morphism of `C ⊗ K` is von Neumann regular, that is, there is `g` with `f ≫ g ≫ f = f`, in two
cases: if `C` is split, and if `k` is perfect and the morphism spaces of `C` are
finite-dimensional (`ExtendScalars.IsRegular`).

Every object of `C ⊗ K` is a direct sum of the representatives `X_i` of the simple objects of `C`,
and there are no nonzero morphisms between distinct `X_i`. So an endomorphism is a block diagonal
matrix over the rings `End_{C ⊗ K}(X_i)` (`HomOrthogonal.matrixDecomposition`), and it suffices that
these rings are semisimple. If `C` is split, `End_{C ⊗ K}(X_i) = K`. If `k` is perfect,
`End_{C ⊗ K}(X_i)` is a quotient of `K ⊗_k End_C(X_i)`, which is semisimple by
`Ulthiel.isSemisimpleRing_tensorProduct`.

With `Ulthiel.CategoryTheory.RegularAbelian`, this shows that `C ⊠ K` is abelian
(`Ulthiel.TensorCategory.ScalarExtensionFusion`). The arguments are our own.
-/

@[expose] public noncomputable section

open CategoryTheory Limits TensorProduct

universe w₁ w₂ v u

namespace TensorCategory.ExtendScalars

variable {k : Type w₁} [Field k] {K : Type w₂} [Field K] [Algebra k K]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k K) in
/-- The representatives of the simple objects of `C`, as objects of `C ⊗ K`. -/
abbrev simpleRep (i : SimpleClass C) : ExtendScalars k K C := ⟨i.rep⟩

theorem homOrthogonal_simpleRep : HomOrthogonal (simpleRep k K (C := C)) := by
  intro i j hij
  suffices h : ∀ f : simpleRep k K i ⟶ simpleRep k K j, f = 0 from ⟨fun f g => by rw [h f, h g]⟩
  intro f
  induction f using hom_induction with
  | tmul a g =>
    have hg : g = 0 := by
      by_contra h
      exact hij ((SimpleClass.eq_iff i j).2 ⟨@asIso _ _ _ _ g (isIso_of_hom_simple h)⟩)
    rw [hg]
    exact TensorProduct.tmul_zero _ _
  | add f g hf hg => rw [hf, hg, add_zero]

theorem exists_iso_biproduct_simpleRep [IsSemisimple C] (X : ExtendScalars k K C) :
    ∃ (n : ℕ) (f : Fin n → SimpleClass C), Nonempty (X ≅ ⨁ fun a => simpleRep k K (f a)) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X.as
  refine ⟨n, fun a => @SimpleClass.mk C _ _ (S a) (hS a), ⟨?_⟩⟩
  have e' : X.as ≅ ⨁ fun a => (@SimpleClass.mk C _ _ (S a) (hS a)).rep :=
    e ≪≫ biproduct.mapIso fun a => (@SimpleClass.repIso C _ _ (S a) (hS a)).symm
  exact (incl k K C).mapIso e' ≪≫ Functor.mapBiproduct (incl k K C) _

/-- The map `K ⊗_k End_C(Z) → End_{C ⊗ K}(Z)`. -/
def endTensorHom (Z : C) : K ⊗[k] End Z →+* End (⟨Z⟩ : ExtendScalars k K C) := by
  letI : Algebra k (End (⟨Z⟩ : ExtendScalars k K C)) := Algebra.compHom _ (algebraMap k K)
  haveI : IsScalarTower k K (End (⟨Z⟩ : ExtendScalars k K C)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : End Z →ₐ[k] End (⟨Z⟩ : ExtendScalars k K C) :=
    { toFun := fun h => End.of (pure (X := ⟨Z⟩) (Y := ⟨Z⟩) h.asHom)
      map_one' := rfl
      map_mul' := fun a b => End.ext (pure_comp (X := ⟨Z⟩) (Y := ⟨Z⟩) (Z := ⟨Z⟩) b.asHom a.asHom).symm
      map_zero' := End.ext (by simp [pure_def])
      map_add' := fun a b => End.ext (by simp [pure_def, TensorProduct.tmul_add])
      commutes' := fun c => End.ext (by
        change (1 : K) ⊗ₜ[k] (c • 𝟙 Z) = algebraMap k K c • ((1 : K) ⊗ₜ[k] 𝟙 Z)
        rw [TensorProduct.tmul_smul]
        exact (algebraMap_smul K c _).symm) }
  exact (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k K _) g
    fun a b => Algebra.commutes' a (g b)).toRingHom

theorem endTensorHom_surjective (Z : C) :
    Function.Surjective (endTensorHom (k := k) (K := K) Z) := by
  intro F
  induction F using End.rec with
  | of F =>
  induction F using hom_induction with
  | tmul a g =>
    refine ⟨a ⊗ₜ End.of g, End.ext ?_⟩
    change pure (X := ⟨Z⟩) (Y := ⟨Z⟩) g ≫ (a • 𝟙 _) = _
    rw [Linear.comp_smul, Category.comp_id]
    change a • ((1 : K) ⊗ₜ[k] g) = a ⊗ₜ[k] g
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add F G hF hG =>
    obtain ⟨x, hx⟩ := hF
    obtain ⟨y, hy⟩ := hG
    exact ⟨x + y, by rw [map_add, hx, hy]; rfl⟩

/-- If `k` is perfect, the endomorphism ring of a simple object of `C` in `C ⊗ K` is semisimple. -/
theorem isSemisimpleRing_end_of_perfectField [PerfectField k]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (i : SimpleClass C) :
    IsSemisimpleRing (End (simpleRep k K i)) := by
  have : FiniteDimensional k (End i.rep) :=
    Module.Finite.of_injective
      ({ toFun := End.asHom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        End i.rep →ₗ[k] (i.rep ⟶ i.rep)) fun _ _ h => End.ext h
  have := Ulthiel.isSemisimpleRing_tensorProduct k K (End i.rep)
  exact (endTensorHom i.rep).isSemisimpleRing_of_surjective (endTensorHom_surjective _)

section Split

variable [IsSplit k C]

/-- `K ⟶ End(X_i)`, `c ↦ c • 1`. -/
def scalarHom (i : SimpleClass C) : K →+* End (simpleRep k K i) where
  toFun c := End.of (c • 𝟙 (simpleRep k K i))
  map_one' := End.ext (one_smul _ _)
  map_mul' c d := End.ext (by
    change (c * d) • 𝟙 (simpleRep k K i) = (d • 𝟙 (simpleRep k K i)) ≫ (c • 𝟙 _)
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm])
  map_zero' := End.ext (zero_smul _ _)
  map_add' c d := End.ext (add_smul c d (𝟙 (simpleRep k K i)))

omit [IsSplit k C] in
/-- The endomorphisms of a scalar object of `C` in `C ⊗ K` are the scalars `K`. -/
theorem exists_smul_id_of_isScalar {Z : C} (hZ : IsScalar k Z)
    (F : (⟨Z⟩ : ExtendScalars k K C) ⟶ ⟨Z⟩) : ∃ c : K, c • 𝟙 _ = F := by
  induction F using hom_induction with
  | tmul a g =>
    obtain ⟨c, rfl⟩ := hZ.2 g
    refine ⟨a * algebraMap k K c, ?_⟩
    change (a * algebraMap k K c) • ((1 : K) ⊗ₜ[k] 𝟙 Z) = a ⊗ₜ[k] (c • 𝟙 Z)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_comm]
  | add F G hF hG =>
    obtain ⟨c, hc⟩ := hF
    obtain ⟨d, hd⟩ := hG
    exact ⟨c + d, by rw [add_smul, hc, hd]⟩

theorem exists_smul_id (i : SimpleClass C) (F : simpleRep k K i ⟶ simpleRep k K i) :
    ∃ c : K, c • 𝟙 _ = F :=
  exists_smul_id_of_isScalar (IsSplit.isScalar (k := k) i.rep) F

theorem scalarHom_surjective (i : SimpleClass C) :
    Function.Surjective (scalarHom (k := k) (K := K) i) := by
  intro F
  obtain ⟨c, hc⟩ := exists_smul_id (k := k) i F.asHom
  exact ⟨c, End.ext hc⟩

instance (i : SimpleClass C) : IsSemisimpleRing (End (simpleRep k K i)) :=
  (scalarHom i).isSemisimpleRing_of_surjective (scalarHom_surjective i)

end Split

section Regular

variable [IsSemisimple C]

/-- If the endomorphism rings of the simple objects of `C` stay semisimple in `C ⊗ K`, then every
endomorphism of `C ⊗ K` is regular. -/
theorem exists_comp_comp_eq_endo_of_isSemisimpleRing
    (h : ∀ i : SimpleClass C, IsSemisimpleRing (End (simpleRep k K i)))
    (X : ExtendScalars k K C) (F : X ⟶ X) : ∃ G : X ⟶ X, F ≫ G ≫ F = F := by
  classical
  obtain ⟨n, f, ⟨e⟩⟩ := exists_iso_biproduct_simpleRep (k := k) (K := K) X
  refine regular_of_iso e.symm e.symm F ?_
  set F' := e.symm.hom ≫ F ≫ e.symm.inv
  have o := homOrthogonal_simpleRep (k := k) (K := K) (C := C)
  choose N hN using fun i => by
    haveI := h i
    exact IsSemisimpleRing.exists_mul_mul_eq (o.matrixDecomposition F' i)
  refine ⟨o.matrixDecomposition.symm N, o.matrixDecomposition.injective (funext fun i => ?_)⟩
  rw [o.matrixDecomposition_comp, o.matrixDecomposition_comp, Equiv.apply_symm_apply]
  exact hN i

variable (k K C) in
/-- Every morphism of `C ⊗ K` is von Neumann regular. -/
class IsRegular : Prop where
  exists_comp_comp_eq {X Y : ExtendScalars k K C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f

theorem isRegular_of_isSemisimpleRing
    (h : ∀ i : SimpleClass C, IsSemisimpleRing (End (simpleRep k K i))) : IsRegular k K C where
  exists_comp_comp_eq f :=
    haveI := hasBinaryBiproducts_of_finite_biproducts (ExtendScalars k K C)
    regular_of_regular_endo (fun Z F => exists_comp_comp_eq_endo_of_isSemisimpleRing h Z F) f

/-- If `C` is split, every morphism of `C ⊗ K` is regular. -/
instance [IsSplit k C] : IsRegular k K C :=
  isRegular_of_isSemisimpleRing fun _ => inferInstance

/-- If `k` is perfect, every morphism of `C ⊗ K` is regular. -/
instance (priority := low) [PerfectField k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] :
    IsRegular k K C :=
  isRegular_of_isSemisimpleRing isSemisimpleRing_end_of_perfectField

omit [IsSemisimple C] in
theorem exists_comp_comp_eq [IsRegular k K C] {X Y : ExtendScalars k K C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f :=
  IsRegular.exists_comp_comp_eq f

end Regular

end TensorCategory.ExtendScalars
