/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The center of a rigid abelian monoidal category is abelian

Let `C` be a `k`-linear abelian monoidal category in which every object has a left and a right
dual and the tensor product is `k`-bilinear on morphisms. We show that the Drinfeld center
`Center C` is again a `k`-linear abelian monoidal category with `k`-bilinear tensor product, and
that the forgetful functor `Center C ⥤ C` is `k`-linear, faithful and exact. This is part of the
statement that the center of a pivotal fusion category is a weak fusion category
[MT, Theorem 2.1], see `TensorCategory.Induction.isWeakFusion_center`.

Morphisms of central objects are added and scaled in `C`. Kernels, cokernels and biproducts are
formed in `C`. The kernel `K` of a morphism `f : X ⟶ Y` of central objects carries a
half-braiding for which `K ⟶ X` is central: tensoring with a fixed object is exact, since it has a
left and a right adjoint given by tensoring with duals [EGNO, Proposition 4.2.1]. Hence `K ⊗ U`
and `U ⊗ K` are kernels of `f ▷ U` and `U ◁ f`, and the half-braidings of `X` and `Y` identify
these two morphisms. Cokernels are dual. The half-braiding of `X ⊞ Y` is the direct sum of the
half-braidings of `X` and `Y`.

## Main results

* `TensorCategory.Center.abelian`: `Center C` is abelian.
* `TensorCategory.Center.linear`, `TensorCategory.Center.monoidalLinear`: `Center C` is
  `k`-linear with `k`-bilinear tensor product.
* `TensorCategory.Center.preservesFiniteLimits_forget`,
  `TensorCategory.Center.preservesFiniteColimits_forget`: the forgetful functor is exact.

## Comparison with the literature

[BV, Section 1J] states these facts without proof; the proofs are our own.
[EGNO, Exercise 7.13.7] asks to show that the center of an indecomposable multitensor category is
abelian. We need neither finiteness nor `End(𝟙) = k`.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace TensorCategory

section Whisker

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {X Y Z : C}

/-- Whiskering is additive. -/
theorem whiskerLeft_neg (f : Y ⟶ Z) : X ◁ (-f) = -(X ◁ f) := (tensorLeft X).map_neg
/-- Whiskering is additive. -/
theorem neg_whiskerRight (f : Y ⟶ Z) : (-f) ▷ X = -(f ▷ X) := (tensorRight X).map_neg
/-- Whiskering is additive. -/
theorem whiskerLeft_sub (f g : Y ⟶ Z) : X ◁ (f - g) = X ◁ f - X ◁ g := (tensorLeft X).map_sub
/-- Whiskering is additive. -/
theorem sub_whiskerRight (f g : Y ⟶ Z) : (f - g) ▷ X = f ▷ X - g ▷ X := (tensorRight X).map_sub
/-- Whiskering is additive. -/
theorem whiskerLeft_nsmul (n : ℕ) (f : Y ⟶ Z) : X ◁ (n • f) = n • (X ◁ f) :=
  (tensorLeft X).map_nsmul
/-- Whiskering is additive. -/
theorem nsmul_whiskerRight (n : ℕ) (f : Y ⟶ Z) : (n • f) ▷ X = n • (f ▷ X) :=
  (tensorRight X).map_nsmul
/-- Whiskering is additive. -/
theorem whiskerLeft_zsmul (n : ℤ) (f : Y ⟶ Z) : X ◁ (n • f) = n • (X ◁ f) :=
  (tensorLeft X).map_zsmul
/-- Whiskering is additive. -/
theorem zsmul_whiskerRight (n : ℤ) (f : Y ⟶ Z) : (n • f) ▷ X = n • (f ▷ X) :=
  (tensorRight X).map_zsmul

end Whisker

section Exact

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- **Tensoring is exact.** `U ⊗ -` preserves limits. With the next three instances, this
generalizes [EGNO, Proposition 4.2.1] to rigid abelian monoidal categories with additive tensor
product. -/
instance preservesLimits_tensorLeft (U : C) : PreservesLimits (tensorLeft U) :=
  (tensorLeftAdjunction U Uᘁ).rightAdjoint_preservesLimits
/-- `- ⊗ U` preserves limits, see `preservesLimits_tensorLeft`. -/
instance preservesLimits_tensorRight (U : C) : PreservesLimits (tensorRight U) :=
  (tensorRightAdjunction (ᘁU) U).rightAdjoint_preservesLimits
/-- `U ⊗ -` preserves colimits, see `preservesLimits_tensorLeft`. -/
instance preservesColimits_tensorLeft (U : C) : PreservesColimits (tensorLeft U) :=
  (tensorLeftAdjunction (ᘁU) U).leftAdjoint_preservesColimits
/-- `- ⊗ U` preserves colimits, see `preservesLimits_tensorLeft`. -/
instance preservesColimits_tensorRight (U : C) : PreservesColimits (tensorRight U) :=
  (tensorRightAdjunction U Uᘁ).leftAdjoint_preservesColimits

instance mono_whiskerLeft (U : C) {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (U ◁ f) :=
  (tensorLeft U).map_mono f
instance mono_whiskerRight (U : C) {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (f ▷ U) :=
  (tensorRight U).map_mono f
instance epi_whiskerLeft (U : C) {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (U ◁ f) :=
  (tensorLeft U).map_epi f
instance epi_whiskerRight (U : C) {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (f ▷ U) :=
  (tensorRight U).map_epi f

end Exact

namespace Center

open CategoryTheory.Center

set_option linter.unusedSectionVars false

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]


instance (X Y : Center C) : Zero (X ⟶ Y) := ⟨Hom.mk 0 (by simp)⟩

instance (X Y : Center C) : Add (X ⟶ Y) := ⟨fun f g => Hom.mk (f.f + g.f)
  (fun U => by simp [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add])⟩

instance (X Y : Center C) : Neg (X ⟶ Y) := ⟨fun f => Hom.mk (-f.f)
  (fun U => by simp [neg_whiskerRight, whiskerLeft_neg])⟩

instance (X Y : Center C) : Sub (X ⟶ Y) := ⟨fun f g => Hom.mk (f.f - g.f)
  (fun U => by simp [sub_whiskerRight, whiskerLeft_sub])⟩

instance (X Y : Center C) : SMul ℕ (X ⟶ Y) := ⟨fun n f => Hom.mk (n • f.f)
  (fun U => by simp [nsmul_whiskerRight, whiskerLeft_nsmul])⟩

instance (X Y : Center C) : SMul ℤ (X ⟶ Y) := ⟨fun n f => Hom.mk (n • f.f)
  (fun U => by simp [zsmul_whiskerRight, whiskerLeft_zsmul])⟩

@[simp] theorem zero_f (X Y : Center C) : (0 : X ⟶ Y).f = 0 := rfl
@[simp] theorem add_f {X Y : Center C} (f g : X ⟶ Y) : (f + g).f = f.f + g.f := rfl
@[simp] theorem neg_f {X Y : Center C} (f : X ⟶ Y) : (-f).f = -f.f := rfl
@[simp] theorem sub_f {X Y : Center C} (f g : X ⟶ Y) : (f - g).f = f.f - g.f := rfl
@[simp] theorem nsmul_f {X Y : Center C} (n : ℕ) (f : X ⟶ Y) : (n • f).f = n • f.f := rfl
@[simp] theorem zsmul_f {X Y : Center C} (n : ℤ) (f : X ⟶ Y) : (n • f).f = n • f.f := rfl

theorem hom_f_injective {X Y : Center C} : Function.Injective (Hom.f : (X ⟶ Y) → (X.1 ⟶ Y.1)) :=
  fun f g h => Center.ext f g h

instance (X Y : Center C) : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup Hom.f hom_f_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance preadditive : Preadditive (Center C) where
  add_comp _ _ _ _ _ _ := by ext; simp
  comp_add _ _ _ _ _ _ := by ext; simp

instance : (forget C).Additive where

/-- The forgetful functor `Z(C) ⥤ C` is faithful [BV, Section 1J]. -/
instance faithful_forget : (forget C).Faithful where
  map_injective h := Center.ext _ _ h

instance monoidalPreadditive : MonoidalPreadditive (Center C) := monoidalPreadditive_of_faithful (forget C)

section Linear

variable (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C]

instance (X Y : Center C) : SMul R (X ⟶ Y) := ⟨fun r f => Hom.mk (r • f.f) (fun U => by simp)⟩

@[simp] theorem smul_f {X Y : Center C} (r : R) (f : X ⟶ Y) : (r • f).f = r • f.f := rfl

instance (X Y : Center C) : Module R (X ⟶ Y) :=
  Function.Injective.module R ⟨⟨Hom.f, rfl⟩, fun _ _ => rfl⟩ hom_f_injective (fun _ _ => rfl)

/-- `Z(C)` is `R`-linear [BV, Section 1J]. -/
instance linear : Linear R (Center C) where
  smul_comp _ _ _ _ _ _ := by ext; simp
  comp_smul _ _ _ _ _ _ := by ext; simp

/-- The forgetful functor `Z(C) ⥤ C` is `R`-linear [BV, Section 1J]. -/
instance linear_forget : (forget C).Linear R where

/-- `Z(C)` is `R`-linear monoidal [BV, Section 1J]. -/
instance monoidalLinear : MonoidalLinear R (Center C) := MonoidalLinear.ofFaithful R (forget C)

end Linear

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-! ### Half-braidings on subobjects and quotients -/

theorem monoidal_comp_of_comp {X : Center C} {K : C} (ι : K ⟶ X.1) (β : ∀ U, K ⊗ U ≅ U ⊗ K)
    (hβ : ∀ U, (β U).hom ≫ U ◁ ι = ι ▷ U ≫ (X.2.β U).hom) (U U' : C) :
    (β (U ⊗ U')).hom ≫ (U ⊗ U') ◁ ι = ((α_ _ _ _).inv ≫ ((β U).hom ▷ U') ≫ (α_ _ _ _).hom ≫
      (U ◁ (β U').hom) ≫ (α_ _ _ _).inv) ≫ (U ⊗ U') ◁ ι := by
  rw [hβ, X.2.monoidal]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, hβ, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, hβ, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc]

theorem naturality_comp_of_comp {X : Center C} {K : C} (ι : K ⟶ X.1) (β : ∀ U, K ⊗ U ≅ U ⊗ K)
    (hβ : ∀ U, (β U).hom ≫ U ◁ ι = ι ▷ U ≫ (X.2.β U).hom) {U U' : C} (g : U ⟶ U') :
    (K ◁ g ≫ (β U').hom) ≫ U' ◁ ι = ((β U).hom ≫ g ▷ K) ≫ U' ◁ ι := by
  rw [Category.assoc, hβ, whisker_exchange_assoc, HalfBraiding.naturality,
    Category.assoc, ← whisker_exchange g ι, reassoc_of% hβ]

/-- A half-braiding on a subobject `ι : K ⟶ X` of a central object, compatible with the
half-braiding of `X`. -/
@[simps]
def halfBraidingOfMono {X : Center C} {K : C} (ι : K ⟶ X.1) [Mono ι] (β : ∀ U, K ⊗ U ≅ U ⊗ K)
    (hβ : ∀ U, (β U).hom ≫ U ◁ ι = ι ▷ U ≫ (X.2.β U).hom) : HalfBraiding K where
  β := β
  monoidal U U' := (cancel_mono _).1 (monoidal_comp_of_comp ι β hβ U U')
  naturality g := (cancel_mono _).1 (naturality_comp_of_comp ι β hβ g)

/-- A half-braiding on a quotient `π : X ⟶ Q` of a central object, compatible with the
half-braiding of `X`. -/
@[simps]
def halfBraidingOfEpi {X : Center C} {Q : C} (π : X.1 ⟶ Q) [Epi π] (β : ∀ U, Q ⊗ U ≅ U ⊗ Q)
    (hβ : ∀ U, π ▷ U ≫ (β U).hom = (X.2.β U).hom ≫ U ◁ π) : HalfBraiding Q where
  β := β
  monoidal U U' := by
    rw [← cancel_epi (π ▷ (U ⊗ U')), hβ, X.2.monoidal]
    simp only [Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hβ, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hβ, whiskerLeft_comp_assoc,
      associator_inv_naturality_right]
  naturality {U U'} g := by
    rw [← cancel_epi (π ▷ U), reassoc_of% hβ, whisker_exchange, ← Category.assoc, ← Category.assoc,
      ← whisker_exchange, Category.assoc, hβ, HalfBraiding.naturality_assoc, Category.assoc]

/-! ### Kernels -/

section Kernel

variable {X Y : Center C} (f : X ⟶ Y)

/-- The half-braiding of the kernel of a morphism of central objects. -/
def kernelβ (U : C) : kernel f.f ⊗ U ≅ U ⊗ kernel f.f :=
  PreservesKernel.iso (tensorRight U) f.f ≪≫
    kernel.mapIso (f := f.f ▷ U) (U ◁ f.f) (X.2.β U) (Y.2.β U) (f.comm U) ≪≫
      (PreservesKernel.iso (tensorLeft U) f.f).symm

@[reassoc]
theorem kernelβ_hom_ι (U : C) :
    (kernelβ f U).hom ≫ U ◁ kernel.ι f.f = kernel.ι f.f ▷ U ≫ (X.2.β U).hom := by
  have h1 := PreservesKernel.iso_inv_ι (tensorLeft U) f.f
  have h2 := kernelComparison_comp_ι f.f (tensorRight U)
  dsimp at h1 h2
  simp [kernelβ, h1, reassoc_of% h2]

/-- The kernel of a morphism of central objects. -/
def kernelObj : Center C := ⟨kernel f.f, halfBraidingOfMono (kernel.ι f.f) (kernelβ f) (kernelβ_hom_ι f)⟩

/-- The inclusion of the kernel. -/
def kernelι : kernelObj f ⟶ X := Hom.mk (kernel.ι f.f) (fun U => (kernelβ_hom_ι f U).symm)

@[simp] theorem kernelι_f : (kernelι f).f = kernel.ι f.f := rfl

theorem kernelι_comp : kernelι f ≫ f = 0 := by ext; exact kernel.condition f.f

end Kernel

/-- A kernel fork in the center is a limit if its image in `C` is a limit. -/
def isLimitOfIsLimitF {K X Y : Center C} {f : X ⟶ Y} (ι : K ⟶ X) (w : ι ≫ f = 0)
    (h : IsLimit (KernelFork.ofι ι.f (show ι.f ≫ f.f = 0 from congrArg Hom.f w))) :
    IsLimit (KernelFork.ofι ι w) :=
  have : Mono ι.f := Fork.IsLimit.mono h
  KernelFork.IsLimit.ofι _ _
    (fun {W} g hg => Hom.mk (h.lift (KernelFork.ofι g.f (congrArg Hom.f hg))) (fun U => by
      rw [← cancel_mono (U ◁ ι.f), Category.assoc, Category.assoc, ← Hom.comm,
        ← comp_whiskerRight_assoc, ← whiskerLeft_comp]
      rw [show h.lift (KernelFork.ofι g.f (congrArg Hom.f hg)) ≫ ι.f = g.f from
        Fork.IsLimit.lift_ι h, Hom.comm]))
    (fun g hg => by ext; exact Fork.IsLimit.lift_ι h)
    (fun g hg m hm => by
      ext
      rw [← cancel_mono ι.f]
      rw [show h.lift (KernelFork.ofι g.f (congrArg Hom.f hg)) ≫ ι.f = g.f from
        Fork.IsLimit.lift_ι h, ← comp_f, hm])

/-- The kernel of a morphism of central objects is a limit. -/
def kernelIsLimit {X Y : Center C} (f : X ⟶ Y) : IsLimit (KernelFork.ofι _ (kernelι_comp f)) :=
  isLimitOfIsLimitF _ _ (kernelIsKernel f.f)

instance : HasKernels (Center C) where
  has_limit f := HasLimit.mk ⟨_, kernelIsLimit f⟩

/-! ### Cokernels -/

section Cokernel

variable {X Y : Center C} (f : X ⟶ Y)

/-- The half-braiding of the cokernel of a morphism of central objects. -/
def cokernelβ (U : C) : cokernel f.f ⊗ U ≅ U ⊗ cokernel f.f :=
  PreservesCokernel.iso (tensorRight U) f.f ≪≫
    cokernel.mapIso (f := f.f ▷ U) (U ◁ f.f) (X.2.β U) (Y.2.β U) (f.comm U) ≪≫
      (PreservesCokernel.iso (tensorLeft U) f.f).symm

@[reassoc]
theorem π_cokernelβ_hom (U : C) :
    cokernel.π f.f ▷ U ≫ (cokernelβ f U).hom = (Y.2.β U).hom ≫ U ◁ cokernel.π f.f := by
  have h1 := PreservesCokernel.π_iso_hom (tensorRight U) f.f
  have h2 := π_comp_cokernelComparison f.f (tensorLeft U)
  dsimp at h1 h2
  simp [cokernelβ, reassoc_of% h1, h2]

/-- The cokernel of a morphism of central objects. -/
def cokernelObj : Center C :=
  ⟨cokernel f.f, halfBraidingOfEpi (cokernel.π f.f) (cokernelβ f) (π_cokernelβ_hom f)⟩

/-- The projection onto the cokernel. -/
def cokernelπ : Y ⟶ cokernelObj f := Hom.mk (cokernel.π f.f) (fun U => π_cokernelβ_hom f U)

@[simp] theorem cokernelπ_f : (cokernelπ f).f = cokernel.π f.f := rfl

theorem comp_cokernelπ : f ≫ cokernelπ f = 0 := by ext; exact cokernel.condition f.f

end Cokernel

/-- A cokernel cofork in the center is a colimit if its image in `C` is a colimit. -/
def isColimitOfIsColimitF {Q X Y : Center C} {f : X ⟶ Y} (π : Y ⟶ Q) (w : f ≫ π = 0)
    (h : IsColimit (CokernelCofork.ofπ π.f (show f.f ≫ π.f = 0 from congrArg Hom.f w))) :
    IsColimit (CokernelCofork.ofπ π w) :=
  have : Epi π.f := Cofork.IsColimit.epi h
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} g hg => Hom.mk (h.desc (CokernelCofork.ofπ g.f (congrArg Hom.f hg))) (fun U => by
      rw [← cancel_epi (π.f ▷ U), ← comp_whiskerRight_assoc, Hom.comm_assoc,
        ← whiskerLeft_comp]
      rw [show π.f ≫ h.desc (CokernelCofork.ofπ g.f (congrArg Hom.f hg)) = g.f from
        Cofork.IsColimit.π_desc h, Hom.comm]))
    (fun g hg => by ext; exact Cofork.IsColimit.π_desc h)
    (fun g hg m hm => by
      ext
      rw [← cancel_epi π.f]
      rw [show π.f ≫ h.desc (CokernelCofork.ofπ g.f (congrArg Hom.f hg)) = g.f from
        Cofork.IsColimit.π_desc h, ← comp_f, hm])

/-- The cokernel of a morphism of central objects is a colimit. -/
def cokernelIsColimit {X Y : Center C} (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ _ (comp_cokernelπ f)) :=
  isColimitOfIsColimitF _ _ (cokernelIsCokernel f.f)

instance : HasCokernels (Center C) where
  has_colimit f := HasColimit.mk ⟨_, cokernelIsColimit f⟩

/-! ### Monomorphisms and epimorphisms -/

theorem mono_f {X Y : Center C} (f : X ⟶ Y) [Mono f] : Mono f.f := by
  refine Abelian.mono_of_kernel_ι_eq_zero _ ?_
  have : kernelι f = 0 := by rw [← cancel_mono f, kernelι_comp, zero_comp]
  exact congrArg Hom.f this

theorem epi_f {X Y : Center C} (f : X ⟶ Y) [Epi f] : Epi f.f := by
  refine Abelian.epi_of_cokernel_π_eq_zero _ ?_
  have : cokernelπ f = 0 := by rw [← cancel_epi f, comp_cokernelπ, comp_zero]
  exact congrArg Hom.f this

instance : IsNormalMonoCategory (Center C) where
  normalMonoOfMono f _ :=
    have := mono_f f
    ⟨{ Z := cokernelObj f
       g := cokernelπ f
       w := comp_cokernelπ f
       isLimit := isLimitOfIsLimitF _ _
         (Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ _ (cokernel.condition f.f))
           (cokernelIsCokernel f.f)) }⟩

instance : IsNormalEpiCategory (Center C) where
  normalEpiOfEpi f _ :=
    have := epi_f f
    ⟨{ W := kernelObj f
       g := kernelι f
       w := kernelι_comp f
       isColimit := isColimitOfIsColimitF _ _
         (Abelian.epiIsCokernelOfKernel (KernelFork.ofι _ (kernel.condition f.f))
           (kernelIsKernel f.f)) }⟩

/-! ### Zero object and biproducts -/

theorem isZero_kernelObj_id (X : Center C) : IsZero (kernelObj (𝟙 X)) := by
  refine (IsZero.iff_id_eq_zero _).2 (Center.ext _ _ ?_)
  exact (isZero_kernel_of_mono (𝟙 X.1)).eq_of_src _ _

instance : HasZeroObject (Center C) := ⟨⟨_, isZero_kernelObj_id (𝟙_ (Center C))⟩⟩

section Biprod

variable (X Y : Center C)

theorem whiskerLeft_biprod_ext {Z U : C} {A B : C} {g h : Z ⟶ U ⊗ (A ⊞ B)}
    (h₁ : g ≫ U ◁ biprod.fst = h ≫ U ◁ biprod.fst) (h₂ : g ≫ U ◁ biprod.snd = h ≫ U ◁ biprod.snd) :
    g = h := by
  have : g ≫ U ◁ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) =
      h ≫ U ◁ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
    simp only [MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, Preadditive.comp_add,
      reassoc_of% h₁, reassoc_of% h₂]
  simpa using this

/-- The half-braiding of the biproduct of two central objects. -/
@[simps]
def biprodβ (U : C) : (X.1 ⊞ Y.1) ⊗ U ≅ U ⊗ (X.1 ⊞ Y.1) where
  hom := biprod.fst ▷ U ≫ (X.2.β U).hom ≫ U ◁ biprod.inl +
    biprod.snd ▷ U ≫ (Y.2.β U).hom ≫ U ◁ biprod.inr
  inv := U ◁ biprod.fst ≫ (X.2.β U).inv ≫ biprod.inl ▷ U +
    U ◁ biprod.snd ≫ (Y.2.β U).inv ≫ biprod.inr ▷ U
  hom_inv_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      ← whiskerLeft_comp_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
      MonoidalCategory.whiskerLeft_id, MonoidalPreadditive.whiskerLeft_zero, Category.id_comp,
      zero_comp, comp_zero, Iso.hom_inv_id_assoc, add_zero, zero_add, ← comp_whiskerRight,
      ← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]
  inv_hom_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      ← comp_whiskerRight_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
      id_whiskerRight, MonoidalPreadditive.zero_whiskerRight, Category.id_comp,
      zero_comp, comp_zero, Iso.inv_hom_id_assoc, add_zero, zero_add, ← whiskerLeft_comp,
      ← MonoidalPreadditive.whiskerLeft_add, biprod.total, MonoidalCategory.whiskerLeft_id]

@[reassoc]
theorem biprodβ_hom_fst (U : C) :
    (biprodβ X Y U).hom ≫ U ◁ biprod.fst = biprod.fst ▷ U ≫ (X.2.β U).hom := by
  simp [← whiskerLeft_comp]

@[reassoc]
theorem biprodβ_hom_snd (U : C) :
    (biprodβ X Y U).hom ≫ U ◁ biprod.snd = biprod.snd ▷ U ≫ (Y.2.β U).hom := by
  simp [← whiskerLeft_comp]

/-- The biproduct of two central objects. -/
def biprodObj : Center C :=
  ⟨X.1 ⊞ Y.1,
    { β := biprodβ X Y
      monoidal U U' := whiskerLeft_biprod_ext
        (monoidal_comp_of_comp (X := X) _ _ (biprodβ_hom_fst X Y) U U')
        (monoidal_comp_of_comp (X := Y) _ _ (biprodβ_hom_snd X Y) U U')
      naturality g := whiskerLeft_biprod_ext
        (naturality_comp_of_comp (X := X) _ _ (biprodβ_hom_fst X Y) g)
        (naturality_comp_of_comp (X := Y) _ _ (biprodβ_hom_snd X Y) g) }⟩

/-- The biproduct bicone of two central objects. -/
@[simps]
def biprodBicone : BinaryBicone X Y where
  pt := biprodObj X Y
  fst := Hom.mk biprod.fst (fun U => (biprodβ_hom_fst X Y U).symm)
  snd := Hom.mk biprod.snd (fun U => (biprodβ_hom_snd X Y U).symm)
  inl := Hom.mk biprod.inl (fun U => by
    simp [biprodObj, ← comp_whiskerRight_assoc])
  inr := Hom.mk biprod.inr (fun U => by
    simp [biprodObj, ← comp_whiskerRight_assoc])
  inl_fst := by ext; exact biprod.inl_fst
  inl_snd := by ext; exact biprod.inl_snd
  inr_fst := by ext; exact biprod.inr_fst
  inr_snd := by ext; exact biprod.inr_snd

/-- The biproduct bicone is a bilimit. -/
def biprodBiconeIsBilimit : (biprodBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (by ext; exact biprod.total)

end Biprod

instance : HasBinaryBiproducts (Center C) where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk ⟨_, biprodBiconeIsBilimit X Y⟩

instance : HasFiniteProducts (Center C) := hasFiniteProducts_of_has_binary_and_terminal

/-- The center of a rigid abelian monoidal category is abelian [BV, Section 1J]. Generalizes the
first part of [EGNO, Exercise 7.13.7], which assumes an indecomposable multitensor category. -/
instance abelian : Abelian (Center C) where

/-! ### Exactness of the forgetful functor -/

instance {X Y : Center C} (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) (forget C) :=
  preservesLimit_of_preserves_limit_cone (kernelIsLimit f)
    ((KernelFork.isLimitMapConeEquiv _ _).symm (kernelIsKernel f.f))

instance {X Y : Center C} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) (forget C) :=
  preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit f)
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (cokernelIsCokernel f.f))

/-- The forgetful functor `Z(C) ⥤ C` is left exact [BV, Section 1J]. -/
instance preservesFiniteLimits_forget : PreservesFiniteLimits (forget C) := Functor.preservesFiniteLimits_of_preservesKernels _

/-- The forgetful functor `Z(C) ⥤ C` is right exact [BV, Section 1J]. -/
instance preservesFiniteColimits_forget : PreservesFiniteColimits (forget C) := Functor.preservesFiniteColimits_of_preservesCokernels _

end Abelian

end Center

end TensorCategory
