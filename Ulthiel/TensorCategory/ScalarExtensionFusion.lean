/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.ScalarExtensionRegular
public import Ulthiel.TensorCategory.KaroubiMonoidal
public import Ulthiel.TensorCategory.Fusion
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Ulthiel.TensorCategory.SplitMono
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Scalar extension of semisimple and fusion categories

Let `C` be a `k`-linear semisimple abelian category and `K/k` a field extension. The scalar
extension `C ⊠ K` is the Karoubi envelope of `C ⊗ K` [MT, Section 5.1]. If every morphism of
`C ⊗ K` is von Neumann regular, which holds if `C` is split or if `k` is perfect
(`ExtendScalars.IsRegular`), then `C ⊠ K` is abelian (`CategoryTheory.abelianOfRegular`) and
semisimple. This lets us pass to a splitting field in the files on the center, see
`Ulthiel.TensorCategory.ScalarExtensionCenter`. The proofs are our own.

## Main results

* `ScalarExt.isFusion`: if `C` is fusion over `k`, then `C ⊠ K` is fusion over `K`.
* `ScalarExt.isWeakFusion_of_perfectField`: if `k` is perfect and `C` is weak fusion over `k`, then
  `C ⊠ K` is weak fusion over `K`.
* `ScalarExt.isFusion_of_isSplit`, `ScalarExt.isFusion_of_perfectField_of_isAlgClosed`: if moreover
  `C ⊠ K` is split, for instance if `K` is algebraically closed, then `C ⊠ K` is fusion.

## References

* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Idempotents TensorProduct

universe w₁ w₂ v u

namespace TensorCategory

variable (k : Type w₁) [Field k] (K : Type w₂) [Field K] [Algebra k K]
  (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]

/-- The scalar extension `C ⊠ K`: the Karoubi envelope of `C ⊗ K` [MT, Section 5.1]. -/
abbrev ScalarExt := Karoubi (ExtendScalars k K C)

attribute [local instance] Abelian.hasFiniteBiproducts

namespace ScalarExt

variable {k K C} [ExtendScalars.IsRegular k K C]

theorem exists_comp_comp_eq {P Q : ScalarExt k K C} (f : P ⟶ Q) : ∃ g : Q ⟶ P, f ≫ g ≫ f = f :=
  Karoubi.exists_comp_comp_eq (fun f => ExtendScalars.exists_comp_comp_eq f) f

instance : Abelian (ScalarExt k K C) := abelianOfRegular (fun f => exists_comp_comp_eq f)

/-- An object of `C ⊗ K` as an object of `C ⊠ K`. -/
abbrev ofExt (Z : ExtendScalars k K C) : ScalarExt k K C := (toKaroubi _).obj Z

omit [ExtendScalars.IsRegular k K C] in
theorem id_ofExt_ne_zero {Z : C} (hZ : 𝟙 Z ≠ 0) :
    𝟙 (ofExt (⟨Z⟩ : ExtendScalars k K C)) ≠ 0 := by
  intro h
  apply hZ
  have : ((1 : K) ⊗ₜ[k] 𝟙 Z) = 0 := congrArg Karoubi.Hom.f h
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := k) (A := K) (m := 𝟙 Z)).1 this

/-- A scalar object of `C` remains scalar in `C ⊠ K`. -/
theorem isScalar_ofExt {Z : C} (hZ : IsScalar k Z) :
    IsScalar K (ofExt (⟨Z⟩ : ExtendScalars k K C)) := by
  have h1 : 𝟙 Z ≠ 0 := fun h =>
    one_ne_zero (α := k) (hZ.1 (show (1 : k) • 𝟙 Z = (0 : k) • 𝟙 Z by simp [h]))
  refine ⟨fun a b hab => ?_, fun F => ?_⟩
  · by_contra hne
    apply id_ofExt_ne_zero (k := k) (K := K) h1
    have h0 : (a - b) • 𝟙 (ofExt (⟨Z⟩ : ExtendScalars k K C)) = 0 := by
      rw [sub_smul]; exact sub_eq_zero.2 hab
    have := congrArg (fun t => (a - b)⁻¹ • t) h0
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne)] using this
  · obtain ⟨c, hc⟩ := ExtendScalars.exists_smul_id_of_isScalar (K := K) hZ F.f
    exact ⟨c, Karoubi.hom_ext _ _ (by simpa using hc)⟩

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

omit [ExtendScalars.IsRegular k K C] in
instance (X Y : ExtendScalars k K C) : FiniteDimensional K (X ⟶ Y) :=
  inferInstanceAs (Module.Finite K (K ⊗[k] (X.as ⟶ Y.as)))

omit [ExtendScalars.IsRegular k K C] in
instance (P Q : ScalarExt k K C) : FiniteDimensional K (P ⟶ Q) := by
  let L : (P ⟶ Q) →ₗ[K] (P.X ⟶ Q.X) :=
    { toFun := Karoubi.Hom.f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective L (fun f g h => Karoubi.hom_ext _ _ h)

instance : IsSemisimple (ScalarExt k K C) :=
  isSemisimple_of_exists_retraction K fun ι _ => by
    obtain ⟨g, hg⟩ := exists_comp_comp_eq ι
    exact ⟨g, (cancel_mono ι).1 (by rw [Category.assoc, hg, Category.id_comp])⟩

theorem simple_ofExt {Z : C} (hZ : IsScalar k Z) : Simple (ofExt (⟨Z⟩ : ExtendScalars k K C)) :=
  (isScalar_ofExt hZ).simple K

variable [IsSemisimple C] [IsSplit k C]

/-- Every simple object of `C ⊠ K` is isomorphic to a simple object of `C`. -/
theorem exists_iso_ofExt (P : ScalarExt k K C) [Simple P] :
    ∃ i : SimpleClass C, Nonempty (P ≅ ofExt (ExtendScalars.simpleRep k K i)) := by
  obtain ⟨n, f, ⟨e⟩⟩ := ExtendScalars.exists_iso_biproduct_simpleRep (k := k) (K := K) P.X
  let E : ofExt P.X ≅ ⨁ fun a => ofExt (ExtendScalars.simpleRep k K (f a)) :=
    (toKaroubi _).mapIso e ≪≫ Functor.mapBiproduct (toKaroubi _) _
  have hne : ∃ a, P.decompId_i ≫ E.hom ≫ biproduct.π _ a ≠ 0 := by
    by_contra h
    push Not at h
    apply id_ne_zero P
    have h0 : P.decompId_i ≫ E.hom = 0 := biproduct.hom_ext _ _ fun a => by simpa using h a
    have hi : P.decompId_i = 0 := (cancel_mono E.hom).1 (by rw [h0, zero_comp])
    rw [Karoubi.decompId P, hi, zero_comp]
  obtain ⟨a, ha⟩ := hne
  have := simple_ofExt (K := K) (IsSplit.isScalar (k := k) (f a).rep)
  exact ⟨f a, ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple ha)⟩⟩

variable [HasFinitelyManySimples C]

instance : HasFinitelyManySimples (ScalarExt k K C) := by
  classical
  let e := Fintype.equivFin (SimpleClass C)
  refine ⟨⟨Fintype.card (SimpleClass C),
    fun m => ofExt (ExtendScalars.simpleRep k K (e.symm m)), fun P _ => ?_⟩⟩
  obtain ⟨i, ⟨f⟩⟩ := exists_iso_ofExt (k := k) (K := K) P
  exact ⟨e i, ⟨f ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩⟩

instance : IsSplit K (ScalarExt k K C) where
  isScalar P _ := by
    obtain ⟨i, ⟨f⟩⟩ := exists_iso_ofExt (k := k) (K := K) P
    exact (isScalar_ofExt (IsSplit.isScalar (k := k) i.rep)).of_iso f.symm

end ScalarExt

section Fusion

variable {k K C} [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsSemisimple C] [IsSplit k C] [HasFinitelyManySimples C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- The scalar extension of a (multi)fusion category is (multi)fusion over `K`: semisimple, with
finitely many simple objects, split, and with finite-dimensional morphism spaces. -/
theorem ScalarExt.isMultifusion : IsMultifusion K (ScalarExt k K C) where
  finiteDimensional_hom _ _ := inferInstance

set_option linter.overlappingInstances false in
/-- The scalar extension of a fusion category over `k` is a fusion category over `K`. -/
theorem ScalarExt.isFusion [IsFusion k C] : IsFusion K (ScalarExt k K C) where
  finiteDimensional_hom _ _ := inferInstance
  isScalar_unit := ScalarExt.isScalar_ofExt (IsWeakFusion.isScalar_unit (k := k))

end Fusion

section Simples

variable {k K C} [IsSemisimple C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [ExtendScalars.IsRegular k K C]

omit [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [ExtendScalars.IsRegular k K C] in
/-- Every simple object of `C ⊠ K` admits a nonzero morphism to an object of `C`. -/
theorem ScalarExt.exists_hom_ofExt_ne_zero (P : ScalarExt k K C) [Simple P] :
    ∃ (i : SimpleClass C) (f : P ⟶ ofExt (ExtendScalars.simpleRep k K i)), f ≠ 0 := by
  obtain ⟨n, f, ⟨e⟩⟩ := ExtendScalars.exists_iso_biproduct_simpleRep (k := k) (K := K) P.X
  let E : ofExt P.X ≅ ⨁ fun a => ofExt (ExtendScalars.simpleRep k K (f a)) :=
    (toKaroubi _).mapIso e ≪≫ Functor.mapBiproduct (toKaroubi _) _
  have hne : ∃ a, P.decompId_i ≫ E.hom ≫ biproduct.π _ a ≠ 0 := by
    by_contra h
    push Not at h
    apply id_ne_zero P
    have h0 : P.decompId_i ≫ E.hom = 0 := biproduct.hom_ext _ _ fun a => by simpa using h a
    have hi : P.decompId_i = 0 := (cancel_mono E.hom).1 (by rw [h0, zero_comp])
    rw [Karoubi.decompId P, hi, zero_comp]
  obtain ⟨a, ha⟩ := hne
  exact ⟨f a, _, ha⟩

instance ScalarExt.hasFinitelyManySimples [HasFinitelyManySimples C] :
    HasFinitelyManySimples (ScalarExt k K C) := by
  classical
  choose n S hS e using fun i : SimpleClass C =>
    IsSemisimple.exists_iso_biproduct (ofExt (ExtendScalars.simpleRep k K i))
  let ι := Σ i : SimpleClass C, Fin (n i)
  let eq := Fintype.equivFin ι
  refine ⟨⟨Fintype.card ι, fun m => S (eq.symm m).1 (eq.symm m).2, fun P _ => ?_⟩⟩
  obtain ⟨i, f, hf⟩ := ScalarExt.exists_hom_ofExt_ne_zero (k := k) (K := K) P
  obtain ⟨E⟩ := e i
  have : ∃ j, f ≫ E.hom ≫ biproduct.π _ j ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    have h0 : f ≫ E.hom = 0 := biproduct.hom_ext _ _ fun j => by simpa using h j
    rw [← Category.comp_id f, ← E.hom_inv_id, ← Category.assoc, h0, zero_comp]
  obtain ⟨j, hj⟩ := this
  have := hS i j
  refine ⟨eq ⟨i, j⟩, ⟨?_⟩⟩
  exact @asIso _ _ _ _ _ (isIso_of_hom_simple hj) ≪≫
    eqToIso (congrArg (fun x : ι => S x.1 x.2) (eq.symm_apply_apply ⟨i, j⟩).symm)

end Simples

section WeakFusion

variable {k K C} [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsWeakFusion k C] [ExtendScalars.IsRegular k K C]

set_option linter.overlappingInstances false in
/-- If `C` is weak fusion over `k`, then `C ⊠ K` is weak fusion over `K`. This holds if `C` is
split or if `k` is perfect, see the instances of `ExtendScalars.IsRegular`. -/
theorem ScalarExt.isWeakFusion : IsWeakFusion K (ScalarExt k K C) := by
  have h := IsWeakFusion.toIsWeakMultifusion (k := k) (C := C)
  have : IsSemisimple C := h.toIsSemisimple
  have : HasFinitelyManySimples C := h.toHasFinitelyManySimples
  have : ∀ X Y : C, FiniteDimensional k (X ⟶ Y) := h.finiteDimensional_hom
  exact { toIsSemisimple := inferInstance
          toHasFinitelyManySimples := ScalarExt.hasFinitelyManySimples
          finiteDimensional_hom := fun _ _ => inferInstance
          isScalar_unit := ScalarExt.isScalar_ofExt (IsWeakFusion.isScalar_unit (k := k)) }

set_option linter.overlappingInstances false in
/-- If `C` is weak fusion over `k` and `C ⊠ K` is split, then `C ⊠ K` is fusion over `K`. -/
theorem ScalarExt.isFusion_of_isSplit [IsSplit K (ScalarExt k K C)] :
    IsFusion K (ScalarExt k K C) :=
  { ScalarExt.isWeakFusion (k := k) with }

/-- If `C` is weak fusion over `k` and `K` is algebraically closed, then `C ⊠ K` is fusion over
`K`. -/
theorem ScalarExt.isFusion_of_isAlgClosed [IsAlgClosed K] :
    IsFusion K (ScalarExt k K C) :=
  (isWeakFusion_iff_isFusion K (ScalarExt k K C)).1 ScalarExt.isWeakFusion

end WeakFusion

section Perfect

set_option linter.overlappingInstances false

variable {k K C} [PerfectField k] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [IsSemisimple C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [IsWeakFusion k C]

/-- If `k` is perfect and `C` is weak fusion over `k`, then `C ⊠ K` is weak fusion over `K`. -/
theorem ScalarExt.isWeakFusion_of_perfectField : IsWeakFusion K (ScalarExt k K C) :=
  ScalarExt.isWeakFusion

/-- If `k` is perfect, `C` is weak fusion over `k` and `K` is algebraically closed, then `C ⊠ K` is
fusion over `K`. -/
theorem ScalarExt.isFusion_of_perfectField_of_isAlgClosed [IsAlgClosed K] :
    IsFusion K (ScalarExt k K C) :=
  ScalarExt.isFusion_of_isAlgClosed

end Perfect

end TensorCategory
