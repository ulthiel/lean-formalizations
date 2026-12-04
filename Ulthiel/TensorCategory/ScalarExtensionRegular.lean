module

public import Ulthiel.TensorCategory.ScalarExtension
public import Ulthiel.TensorCategory.Multiplicity
public import Ulthiel.CategoryTheory.RegularAbelian
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Regular morphisms in the scalar extension of a split semisimple category

Let `C` be a `k`-linear split semisimple abelian category and `K/k` a field extension. Every
morphism of `C ⊗ K` is von Neumann regular: there is `g` with `f ≫ g ≫ f = f`. Every object of
`C ⊗ K` is a direct sum of the representatives `X_i` of the simple objects of `C`, there are no
nonzero morphisms between distinct `X_i`, and `End_{C ⊗ K}(X_i) = K`. So endomorphisms are block
diagonal matrices over `K` (`HomOrthogonal.matrixDecomposition`), and matrix rings over fields are
semisimple, hence regular.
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

variable [IsSemisimple C]

/-- Every endomorphism of `C ⊗ K` is regular. -/
theorem exists_comp_comp_eq_endo (X : ExtendScalars k K C) (F : X ⟶ X) :
    ∃ G : X ⟶ X, F ≫ G ≫ F = F := by
  classical
  obtain ⟨n, f, ⟨e⟩⟩ := exists_iso_biproduct_simpleRep (k := k) (K := K) X
  refine regular_of_iso e.symm e.symm F ?_
  set F' := e.symm.hom ≫ F ≫ e.symm.inv
  have o := homOrthogonal_simpleRep (k := k) (K := K) (C := C)
  choose N hN using fun i => IsSemisimpleRing.exists_mul_mul_eq (o.matrixDecomposition F' i)
  refine ⟨o.matrixDecomposition.symm N, o.matrixDecomposition.injective (funext fun i => ?_)⟩
  rw [o.matrixDecomposition_comp, o.matrixDecomposition_comp, Equiv.apply_symm_apply]
  exact hN i

/-- Every morphism of `C ⊗ K` is regular. -/
theorem exists_comp_comp_eq {X Y : ExtendScalars k K C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f :=
  haveI := hasBinaryBiproducts_of_finite_biproducts (ExtendScalars k K C)
  regular_of_regular_endo (fun Z F => exists_comp_comp_eq_endo Z F) f

end TensorCategory.ExtendScalars
