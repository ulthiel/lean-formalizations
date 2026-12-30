/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Ulthiel.LinearAlgebra.UnitaryGroup.BlockFamily

/-!
# Orthonormal bases in unitary categories

Let `C` be a unitary category (`Ulthiel.TensorCategory.Unitary`) and let `SimpleFamily` be a family of
representatives of the simple objects with scalar endomorphisms. The dagger makes the spaces `S T ⟶ P` Hermitian
spaces, and in a semisimple category with finite-dimensional morphism spaces they have orthonormal bases which
together decompose the identity of `P` (`ONB`, `exists_onb`). Such a basis identifies the endomorphism algebra
of `P` with a product of matrix algebras (`ONB.matEquiv`), under which the dagger becomes the conjugate transpose
(`ONB.mat_dag`). This is the setting of [Thi26, Section 2.1]; the facts are standard.

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Matrix TensorCategory

universe v u

namespace TensorCategory.BraidingUniversality

open UnitaryGroup

set_option linter.unusedSectionVars false

/-- Representatives of the simple objects. -/
structure SimpleFamily (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] (ι : Type) where
  S : ι → C
  simple : ∀ T, Simple (S T)
  scalar : ∀ T, TensorCategory.IsScalar ℂ (S T)
  disjoint : ∀ T R, T ≠ R → ∀ f : S T ⟶ S R, f = 0
  /-- Every simple object is isomorphic to one of the representatives. -/
  exhaust : ∀ Y : C, Simple Y → ∃ T, Nonempty (Y ≅ S T)

section ONB

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [Dagger C] {ι : Type}
  (𝒮 : SimpleFamily C ι)

instance (T : ι) : Simple (𝒮.S T) := 𝒮.simple T

/-- Endomorphisms of the simple representatives are scalars. -/
def scal (T : ι) : (𝒮.S T ⟶ 𝒮.S T) ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (𝒮.S T ⟶ 𝒮.S T) (𝟙 _)) (𝒮.scalar T)).symm

theorem scal_smul_id (T : ι) (f : 𝒮.S T ⟶ 𝒮.S T) : scal 𝒮 T f • 𝟙 (𝒮.S T) = f :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℂ (𝒮.S T ⟶ 𝒮.S T) (𝟙 _)) (𝒮.scalar T)) f

theorem scal_eq_iff (T : ι) (f : 𝒮.S T ⟶ 𝒮.S T) (c : ℂ) : scal 𝒮 T f = c ↔ f = c • 𝟙 _ := by
  constructor
  · rintro rfl; exact (scal_smul_id 𝒮 T f).symm
  · rintro rfl
    exact (𝒮.scalar T).1 (scal_smul_id 𝒮 T (c • 𝟙 _))

theorem scal_id (T : ι) : scal 𝒮 T (𝟙 _) = 1 := (scal_eq_iff 𝒮 T _ _).mpr (by rw [one_smul])

theorem scal_dag (T : ι) (f : 𝒮.S T ⟶ 𝒮.S T) : scal 𝒮 T (dag f) = star (scal 𝒮 T f) := by
  rw [scal_eq_iff]
  conv_lhs => rw [← scal_smul_id 𝒮 T f]
  rw [Dagger.dag_smul, dag_id]

/-- Orthonormal bases of the spaces `S T ⟶ P`. -/
structure ONB [Fintype ι] (P : C) (k : ι → Type) [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)] where
  f : ∀ T, k T → (𝒮.S T ⟶ P)
  ortho : ∀ T a b, f T a ≫ dag (f T b) = if a = b then 𝟙 _ else 0
  complete : ∑ T, ∑ a, dag (f T a) ≫ f T a = 𝟙 P

namespace ONB

variable [Fintype ι] [DecidableEq ι] {𝒮} {P : C} {k : ι → Type} [∀ T, Fintype (k T)]
  [∀ T, DecidableEq (k T)] (B : ONB 𝒮 P k)

theorem ortho' (T R : ι) (h : T ≠ R) (a : k T) (b : k R) : B.f T a ≫ dag (B.f R b) = 0 :=
  𝒮.disjoint T R h _

/-- The matrices of an endomorphism. -/
def mat (h : P ⟶ P) : Fam k := fun T => Matrix.of fun a b => scal 𝒮 T (B.f T b ≫ h ≫ dag (B.f T a))

theorem mat_apply (h : P ⟶ P) (T : ι) (a b : k T) :
    B.mat h T a b = scal 𝒮 T (B.f T b ≫ h ≫ dag (B.f T a)) := rfl

theorem expand {T : ι} (g : 𝒮.S T ⟶ P) : g = ∑ a, scal 𝒮 T (g ≫ dag (B.f T a)) • B.f T a := by
  calc g = g ≫ ∑ R, ∑ a, dag (B.f R a) ≫ B.f R a := by rw [B.complete, Category.comp_id]
    _ = ∑ R, ∑ a, (g ≫ dag (B.f R a)) ≫ B.f R a := by
      simp only [Preadditive.comp_sum, Category.assoc]
    _ = ∑ a, (g ≫ dag (B.f T a)) ≫ B.f T a := by
      refine Finset.sum_eq_single T (fun R _ hR => Finset.sum_eq_zero fun a _ => ?_) (by simp)
      rw [𝒮.disjoint T R (Ne.symm hR) (g ≫ dag (B.f R a)), zero_comp]
    _ = _ := Finset.sum_congr rfl fun a _ => by
      conv_lhs => rw [← scal_smul_id 𝒮 T (g ≫ dag (B.f T a))]
      rw [Linear.smul_comp, Category.id_comp]

theorem f_comp (h : P ⟶ P) (T : ι) (b : k T) : B.f T b ≫ h = ∑ a, B.mat h T a b • B.f T a := by
  conv_lhs => rw [B.expand (B.f T b ≫ h)]
  simp only [mat_apply, Category.assoc]

theorem mat_comp (h h' : P ⟶ P) : B.mat (h ≫ h') = B.mat h' * B.mat h := by
  funext T
  ext a b
  rw [Pi.mul_apply, Matrix.mul_apply, mat_apply, Category.assoc, ← Category.assoc, f_comp]
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => by rw [mul_comm]; rfl

theorem mat_id : B.mat (𝟙 P) = 1 := by
  funext T
  ext a b
  rw [mat_apply, Category.id_comp, B.ortho, Pi.one_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp [scal_id]
  · simp [h, Ne.symm h]

theorem mat_dag (h : P ⟶ P) : B.mat (dag h) = star (B.mat h) := by
  funext T
  ext a b
  rw [Pi.star_apply, star_eq_conjTranspose, conjTranspose_apply, mat_apply, mat_apply, ← scal_dag]
  congr 1
  rw [Dagger.dag_comp, Dagger.dag_comp, Dagger.dag_dag, Category.assoc]

/-- The endomorphism with given matrices. -/
def ofMat (M : Fam k) : P ⟶ P := ∑ T, ∑ b, ∑ a, M T a b • (dag (B.f T b) ≫ B.f T a)

theorem ofMat_mat (h : P ⟶ P) : B.ofMat (B.mat h) = h := by
  calc B.ofMat (B.mat h) = ∑ T, ∑ b, dag (B.f T b) ≫ (B.f T b ≫ h) := by
        simp only [f_comp, Preadditive.comp_sum, Linear.comp_smul, ofMat]
    _ = (∑ T, ∑ b, dag (B.f T b) ≫ B.f T b) ≫ h := by
        simp only [Preadditive.sum_comp, Category.assoc]
    _ = h := by rw [B.complete, Category.id_comp]

theorem mat_add (h h' : P ⟶ P) : B.mat (h + h') = B.mat h + B.mat h' := by
  funext T
  ext a b
  simp [mat_apply, Preadditive.comp_add, Preadditive.add_comp]

theorem mat_smul (c : ℂ) (h : P ⟶ P) : B.mat (c • h) = c • B.mat h := by
  funext T
  ext a b
  simp [mat_apply, Linear.comp_smul, Linear.smul_comp]

/-- `mat` as a linear map. -/
def matLin : (P ⟶ P) →ₗ[ℂ] Fam k where
  toFun := B.mat
  map_add' := B.mat_add
  map_smul' := B.mat_smul

theorem mat_ofMat (M : Fam k) : B.mat (B.ofMat M) = M := by
  have key : ∀ (T : ι) (a b : k T), B.mat (dag (B.f T b) ≫ B.f T a) =
      Pi.single T (Matrix.single a b 1) := by
    intro T a b
    funext R
    ext x y
    rw [mat_apply]
    by_cases hR : R = T
    · subst hR
      have : B.f R y ≫ (dag (B.f R b) ≫ B.f R a) ≫ dag (B.f R x) =
          (if y = b ∧ a = x then (1 : ℂ) else 0) • 𝟙 _ := by
        calc _ = (B.f R y ≫ dag (B.f R b)) ≫ (B.f R a ≫ dag (B.f R x)) := by
              simp only [Category.assoc]
          _ = _ := by
            rw [B.ortho, B.ortho]
            by_cases h1 : y = b <;> by_cases h2 : a = x <;> simp [h1, h2]
      rw [this, map_smul, scal_id, Pi.single_eq_same, Matrix.single_apply]
      by_cases h1 : y = b <;> by_cases h2 : a = x <;> simp [h1, h2, eq_comm]
    · have : B.f R y ≫ (dag (B.f T b) ≫ B.f T a) ≫ dag (B.f R x) = 0 := by
        calc _ = (B.f R y ≫ dag (B.f T b)) ≫ B.f T a ≫ dag (B.f R x) := by
              simp only [Category.assoc]
          _ = 0 := by rw [B.ortho' R T hR, zero_comp]
      rw [this, map_zero, Pi.single_eq_of_ne hR]
      rfl
  have h1 : B.mat (B.ofMat M) = ∑ T, ∑ b, ∑ a, M T a b • Pi.single T (Matrix.single a b (1 : ℂ)) := by
    change B.matLin (B.ofMat M) = _
    simp only [ofMat, map_sum, map_smul]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [← key]; rfl
  rw [h1]
  funext R
  rw [Finset.sum_apply, Finset.sum_eq_single R]
  · conv_rhs => rw [matrix_eq_sum_single (M R)]
    rw [Finset.sum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  · intro T _ hT
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hT), smul_zero]
  · simp

/-- The endomorphism algebra is a product of matrix algebras. -/
def matEquiv : (P ⟶ P) ≃ₗ[ℂ] Fam k :=
  { B.matLin with
    invFun := B.ofMat
    left_inv := B.ofMat_mat
    right_inv := B.mat_ofMat }

end ONB

/-! ### Existence -/

section Existence

/-- The Hermitian form on `S T ⟶ P`. -/
@[instance_reducible] def core (T : ι) (P : C) : InnerProductSpace.Core ℂ (𝒮.S T ⟶ P) where
  inner f g := scal 𝒮 T (g ≫ dag f)
  conj_inner_symm f g := by
    change star (scal 𝒮 T (f ≫ dag g)) = _
    rw [← scal_dag, Dagger.dag_comp, Dagger.dag_dag]
  re_inner_nonneg f := by
    by_cases hf : f = 0
    · subst hf; simp
    · obtain ⟨c, hc, h⟩ := Dagger.pos f hf
      rw [(scal_eq_iff 𝒮 T _ _).mpr h]
      simpa using hc.le
  add_left f g h := by rw [Dagger.dag_add, Preadditive.comp_add, map_add]
  smul_left f g r := by
    rw [Dagger.dag_smul, Linear.comp_smul, map_smul, smul_eq_mul]
    rfl
  definite f h := by
    by_contra hf
    obtain ⟨c, hc, h'⟩ := Dagger.pos f hf
    rw [(scal_eq_iff 𝒮 T _ _).mpr h'] at h
    exact hc.ne' (by exact_mod_cast h)

attribute [local instance] Abelian.hasFiniteBiproducts

theorem exists_onb [Fintype ι] [DecidableEq ι] [TensorCategory.IsSemisimple C]
    (hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (P : C) :
    Nonempty (ONB 𝒮 P fun T => Fin (Module.finrank ℂ (𝒮.S T ⟶ P))) := by
  have hb : ∀ T, ∃ f : Fin (Module.finrank ℂ (𝒮.S T ⟶ P)) → (𝒮.S T ⟶ P),
      (∀ a b, f a ≫ dag (f b) = if a = b then 𝟙 _ else 0) ∧
      ∀ g : 𝒮.S T ⟶ P, ∃ c : Fin (Module.finrank ℂ (𝒮.S T ⟶ P)) → ℂ, g = ∑ a, c a • f a := by
    intro T
    let _ : NormedAddCommGroup (𝒮.S T ⟶ P) := (core 𝒮 T P).toNormedAddCommGroup
    let _ : InnerProductSpace ℂ (𝒮.S T ⟶ P) := InnerProductSpace.ofCore (core 𝒮 T P).toCore
    have := hfin (𝒮.S T) P
    let B := stdOrthonormalBasis ℂ (𝒮.S T ⟶ P)
    refine ⟨fun a => B a, fun a b => ?_, fun g => ⟨fun a => B.repr g a, ?_⟩⟩
    · have h := orthonormal_iff_ite.mp B.orthonormal b a
      have h' : scal 𝒮 T (B a ≫ dag (B b)) = if b = a then 1 else 0 := h
      rw [scal_eq_iff] at h'
      rw [h']
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Ne.symm hab]
    · exact (B.sum_repr g).symm
  choose f hf1 hf2 using hb
  refine ⟨⟨f, hf1, ?_⟩⟩
  set e : P ⟶ P := ∑ T, ∑ a, dag (f T a) ≫ f T a with he
  -- `e` fixes all morphisms from simple objects
  have hfix : ∀ T (g : 𝒮.S T ⟶ P), g ≫ e = g := by
    intro T g
    obtain ⟨c, rfl⟩ := hf2 T g
    have h1 : ∀ a, f T a ≫ e = f T a := by
      intro a
      calc f T a ≫ e = ∑ R, ∑ b, (f T a ≫ dag (f R b)) ≫ f R b := by
            simp only [he, Preadditive.comp_sum, Category.assoc]
        _ = ∑ b, (f T a ≫ dag (f T b)) ≫ f T b := by
            refine Finset.sum_eq_single T (fun R _ hR => Finset.sum_eq_zero fun b _ => ?_) (by simp)
            rw [𝒮.disjoint T R (Ne.symm hR) (f T a ≫ dag (f R b)), zero_comp]
        _ = f T a := by
            rw [Finset.sum_eq_single a]
            · rw [hf1, ite_eq_left rfl, Category.id_comp]
            · intro b _ hb
              rw [hf1, ite_eq_right (Ne.symm hb), zero_comp]
            · simp
    simp only [Preadditive.sum_comp, Linear.smul_comp, h1]
  obtain ⟨n, Y, hY, ⟨i⟩⟩ := TensorCategory.IsSemisimple.exists_iso_biproduct P
  have hinv : i.inv ≫ e = i.inv := by
    apply biproduct.hom_ext'
    intro j
    obtain ⟨T, ⟨u⟩⟩ := 𝒮.exhaust (Y j) (hY j)
    have h2 := hfix T (u.inv ≫ biproduct.ι Y j ≫ i.inv)
    rw [← cancel_epi u.inv]
    simpa only [Category.assoc] using h2
  calc e = i.hom ≫ i.inv ≫ e := by rw [i.hom_inv_id_assoc]
    _ = 𝟙 P := by rw [hinv, i.hom_inv_id]

end Existence

end ONB

end TensorCategory.BraidingUniversality
