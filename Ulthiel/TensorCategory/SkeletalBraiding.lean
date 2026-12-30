/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalBraidedCategory
public import Ulthiel.TensorCategory.SkeletalEquivalence

/-!
# R-matrices of a braided tensor category

The R-matrix `R^{ab}_c` of a fusion basis of a braided category is the matrix of the braiding
`X_a ⊗ X_b → X_b ⊗ X_a` on the inclusions: `s^{ab}_μ ≫ β = ∑_ν R^{ab}_c(μ, ν) s^{ba}_ν`
[Bon07, Eq. (2.54)]. The R-matrices satisfy the hexagon equation [Bon07, Eq. (2.57)], and the
R-matrices of the reverse braiding, which are the inverses `(R^{ba}_c)⁻¹`, satisfy it as well
[Bon07, Eq. (2.58)]. Changing the basis changes the R-matrices by the gauge transformation. The
equivalence of a split semisimple category with the category of its skeletal data is braided for the
braiding defined by the R-matrices. TensorCategories.jl uses this to certify the R-symbols it has
computed for a braided category (`FusionBasis.functorBraided`). The proofs are our own.

## References

* [Bon07] P. Bonderson, *Non-Abelian anyons and interferometry*, PhD thesis, Caltech, 2007.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TensorCategory

set_option linter.unusedSectionVars false

universe u w v uC

section General

variable {K : Type w} [Field K] {C : Type uC} [Category.{v} C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace FusionBasis

variable {X : ι → C} {N : ι → ι → ι → ℕ} (B : FusionBasis K X N)

section Braided

variable [BraidedCategory C]

/-- The R-matrix `R^{ab}_c`: the entry `(μ, ν)` is the scalar of `s^{ab}_μ ≫ β ≫ p^{ba}_ν`
[Bon07, Eq. (2.54)]. -/
def Rmat (a b c : ι) : Matrix (Fin (N a b c)) (Fin (N b a c)) K :=
  fun μ ν => B.scal (B.s a b c μ ≫ (β_ (X a) (X b)).hom ≫ B.p b a c ν)

/-- The braiding on an inclusion, expanded in the inclusions. -/
theorem s_braiding (a b c : ι) (μ : Fin (N a b c)) :
    B.s a b c μ ≫ (β_ (X a) (X b)).hom = ∑ ν, B.Rmat a b c μ ν • B.s b a c ν := by
  conv_lhs => rw [B.expand (T := fun d => Fin (N b a d)) (B.s b a) (B.p b a) (B.sum_p_s b a)
    (B.s a b c μ ≫ (β_ (X a) (X b)).hom)]
  simp only [Category.assoc]
  rfl

theorem scal_Rtree_braiding (a b c d f : ι) (σ : Fin (N a b f)) (δ : Fin (N c f d))
    (y : RightPath N a b c d) :
    B.scal (B.Rtree c a b d ⟨f, σ, δ⟩ ≫ (β_ (X c) (X a ⊗ X b)).hom ≫
      (α_ (X a) (X b) (X c)).hom ≫ B.Rproj a b c d y) =
      ∑ ψ, B.Rmat c f d δ ψ * B.Fmat a b c d ⟨f, σ, ψ⟩ y := by
  simp only [Rtree, Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc (B.s c f d δ),
    s_braiding]
  simp only [Preadditive.sum_comp, Linear.smul_comp, B.scal_sum, B.scal_smul, Fmat, Ltree,
    Category.assoc]

theorem scal_Rtree_whisker_braiding (a b c d g : ι) (μ : Fin (N c b g)) (γ' γ : Fin (N a g d))
    (ν : Fin (N b c g)) :
    B.scal (B.Rtree a c b d ⟨g, μ, γ'⟩ ≫ (X a ◁ (β_ (X c) (X b)).hom) ≫
      B.Rproj a b c d ⟨g, ν, γ⟩) = B.Rmat c b g μ ν * if γ' = γ then 1 else 0 := by
  have h : B.s c b g μ ≫ (β_ (X c) (X b)).hom ≫ B.p b c g ν = B.Rmat c b g μ ν • 𝟙 (X g) :=
    (B.scal_smul_id _).symm
  simp only [Rtree, Rproj, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, h, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, B.s_p]
  split_ifs <;> simp

theorem scal_Rtree_whisker_braiding_ne (a b c d g g' : ι) (h : g' ≠ g) (μ : Fin (N c b g'))
    (γ' : Fin (N a g' d)) (y : Fin (N b c g) × Fin (N a g d)) :
    B.scal (B.Rtree a c b d ⟨g', μ, γ'⟩ ≫ (X a ◁ (β_ (X c) (X b)).hom) ≫
      B.Rproj a b c d ⟨g, y⟩) = 0 := by
  simp only [Rtree, Rproj, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, B.eq_zero_of_ne h (B.s c b g' μ ≫ _), MonoidalPreadditive.whiskerLeft_zero,
    Limits.zero_comp, Limits.comp_zero, B.scal_zero]

/-- The R-matrices of a fusion basis satisfy the hexagon equation [Bon07, Eq. (2.57)]. -/
theorem Rmat_hexagon (o : ι) : (B.data o).Hexagon B.Rmat := by
  intro a b c d e g α β γ ν
  have H := congrArg (fun φ => B.scal (B.Ltree c a b d ⟨e, α, β⟩ ≫ φ ≫ B.Rproj a b c d ⟨g, ν, γ⟩))
    (BraidedCategory.hexagon_forward (X c) (X a) (X b))
  simp only [Category.assoc] at H
  -- the left side of the hexagon axiom
  rw [← Category.assoc (B.Ltree c a b d _), B.Ltree_assoc] at H
  simp only [Preadditive.sum_comp, Linear.smul_comp, B.scal_sum, B.scal_smul,
    Fintype.sum_sigma, Fintype.sum_prod_type, B.scal_Rtree_braiding, Finset.mul_sum] at H
  -- the right side of the hexagon axiom
  have hR : B.Ltree c a b d ⟨e, α, β⟩ ≫ ((β_ (X c) (X a)).hom ▷ X b) =
      ∑ κ, B.Rmat c a e α κ • B.Ltree a c b d ⟨e, κ, β⟩ := by
    simp only [Ltree, Category.assoc]
    rw [← comp_whiskerRight, s_braiding, CategoryTheory.sum_whiskerRight]
    simp only [MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum, Linear.comp_smul]
  rw [← Category.assoc (B.Ltree c a b d _), hR] at H
  simp only [Preadditive.sum_comp, Linear.smul_comp, B.scal_sum, B.scal_smul] at H
  simp only [← Category.assoc (B.Ltree a c b d _), B.Ltree_assoc, Preadditive.sum_comp,
    Linear.smul_comp, B.scal_sum, B.scal_smul, Fintype.sum_sigma] at H
  have hcol : ∀ κ : Fin (N a c e), ∑ g', ∑ y : Fin (N c b g') × Fin (N a g' d),
      B.Fmat a c b d ⟨e, κ, β⟩ ⟨g', y⟩ * B.scal (B.Rtree a c b d ⟨g', y⟩ ≫
        (X a ◁ (β_ (X c) (X b)).hom) ≫ B.Rproj a b c d ⟨g, ν, γ⟩) =
      ∑ μ, B.Fmat a c b d ⟨e, κ, β⟩ ⟨g, μ, γ⟩ * B.Rmat c b g μ ν := by
    intro κ
    rw [Finset.sum_eq_single g]
    · simp only [Fintype.sum_prod_type, B.scal_Rtree_whisker_braiding, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · intro g' _ hg
      exact Finset.sum_eq_zero fun y _ => by
        rw [B.scal_Rtree_whisker_braiding_ne a b c d g g' hg, mul_zero]
    · simp
  simp only [hcol, Finset.mul_sum] at H
  simp only [mul_assoc]
  exact H.symm

/-- The R-matrices of the reverse braiding: the entry `(μ, ν)` is the scalar of
`s^{ab}_μ ≫ (β_{X_b, X_a})⁻¹ ≫ p^{ba}_ν`. -/
def RmatRev (a b c : ι) : Matrix (Fin (N a b c)) (Fin (N b a c)) K :=
  fun μ ν => B.scal (B.s a b c μ ≫ (β_ (X b) (X a)).inv ≫ B.p b a c ν)

theorem Rmat_mul_RmatRev (a b c : ι) : B.Rmat b a c * B.RmatRev a b c = 1 := by
  ext μ ν
  have h := B.scal_comp_eq_sum (T := fun d => Fin (N a b d)) (B.s a b) (B.p a b) (B.sum_p_s a b)
    (B.s b a c μ ≫ (β_ (X b) (X a)).hom) ((β_ (X b) (X a)).inv ≫ B.p b a c ν)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, B.s_p] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc ∑ κ, B.Rmat b a c μ κ * B.RmatRev a b c κ ν = B.scal (if μ = ν then 𝟙 (X c) else 0) := by
        rw [h]; rfl
    _ = _ := by split_ifs <;> simp

theorem RmatRev_mul_Rmat (a b c : ι) : B.RmatRev a b c * B.Rmat b a c = 1 := by
  ext μ ν
  have h := B.scal_comp_eq_sum (T := fun d => Fin (N b a d)) (B.s b a) (B.p b a) (B.sum_p_s b a)
    (B.s a b c μ ≫ (β_ (X b) (X a)).inv) ((β_ (X b) (X a)).hom ≫ B.p a b c ν)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, B.s_p] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc ∑ κ, B.RmatRev a b c μ κ * B.Rmat b a c κ ν = B.scal (if μ = ν then 𝟙 (X c) else 0) := by
        rw [h]; rfl
    _ = _ := by split_ifs <;> simp

/-- The R-matrices of a fusion basis are invertible. -/
theorem Rmat_invertible (o : ι) : (B.data o).RInvertible B.Rmat :=
  fun a b c => ⟨B.RmatRev b a c, B.Rmat_mul_RmatRev b a c, B.RmatRev_mul_Rmat b a c⟩

/-- The R-matrices of the reverse braiding are the inverses `(R^{ba}_c)⁻¹`. -/
theorem reverseR_Rmat (o : ι) : (B.data o).reverseR B.Rmat = B.RmatRev := by
  funext a b c
  have hex : ∃ G : Matrix (Fin (N a b c)) (Fin (N b a c)) K,
      B.Rmat b a c * G = 1 ∧ G * B.Rmat b a c = 1 :=
    ⟨B.RmatRev a b c, B.Rmat_mul_RmatRev a b c, B.RmatRev_mul_Rmat a b c⟩
  simp only [SkeletalData.reverseR, SkeletalData.Rinv]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  generalize_proofs hG
  obtain ⟨h1, h2⟩ := hG.choose_spec
  calc hG.choose = hG.choose * (B.Rmat b a c * B.RmatRev a b c) := by
        rw [B.Rmat_mul_RmatRev, Matrix.mul_one]
    _ = B.RmatRev a b c := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- The R-matrices of the reverse braiding satisfy the hexagon equation [Bon07, Eq. (2.58)]. -/
theorem reverseR_hexagon (o : ι) : (B.data o).Hexagon ((B.data o).reverseR B.Rmat) := by
  rw [B.reverseR_Rmat]
  exact @Rmat_hexagon K _ C _ _ _ _ _ _ ι _ _ X N B (reverseBraiding C) o

/-- The R-matrices of a fusion basis define a braiding [Bon07, Eqs. (2.54), (2.57), (2.58)]. -/
theorem Rmat_isBraiding (o : ι) : (B.data o).IsBraiding B.Rmat :=
  ⟨B.Rmat_hexagon o, B.Rmat_invertible o, B.reverseR_hexagon o⟩

/-- Changing the basis changes the R-matrices by the gauge transformation. -/
theorem rebase_Rmat (u : Gauge K N) : (B.rebase u).Rmat = gaugeR u B.Rmat := by
  funext a b c μ' ν'
  simp only [Rmat, rebase_scal]
  simp only [gaugeR, rebase, Rmat, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, smul_smul, B.scal_sum, B.scal_smul]

/-- The R-matrices of two fusion bases for the same objects differ by the gauge transformation of
their F-matrices. -/
theorem Rmat_eq_gaugeR (B' : FusionBasis K X N) : B'.Rmat = gaugeR (B.change B') B.Rmat := by
  rw [← B.rebase_Rmat, B.rebase_change]

/-- For a fusion basis normalized at the unit, braiding with the unit object is trivial:
`R^{1b}_b = 1` [Bon07, Eq. (2.59)]. -/
theorem IsNormalized.Rmat_left {o : ι} {ε : X o ≅ 𝟙_ C} (hB : B.IsNormalized ε) (b : ι)
    (μ : Fin (N o b b)) (ν : Fin (N b o b)) : B.Rmat o b b μ ν = 1 := by
  rw [Rmat, hB.s_left, hB.p_right]
  refine B.scal_of_eq _ _ ?_
  simp only [luIso, ruIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.trans_inv,
    whiskerLeftIso_inv, Iso.symm_inv, Category.assoc, one_smul]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp, leftUnitor_inv_braiding_assoc, Iso.inv_hom_id]

/-- For a fusion basis normalized at the unit, `R^{a1}_a = 1` [Bon07, Eq. (2.59)]. -/
theorem IsNormalized.Rmat_right {o : ι} {ε : X o ≅ 𝟙_ C} (hB : B.IsNormalized ε) (a : ι)
    (μ : Fin (N a o a)) (ν : Fin (N o a a)) : B.Rmat a o a μ ν = 1 := by
  rw [Rmat, hB.s_right, hB.p_left]
  refine B.scal_of_eq _ _ ?_
  simp only [luIso, ruIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv,
    whiskerRightIso_inv, Iso.symm_inv, Category.assoc, one_smul]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, rightUnitor_inv_braiding_assoc, Iso.inv_hom_id]

/-- Transport along isomorphisms does not change the R-matrices. -/
theorem transport_Rmat {Y : ι → C} (φ : ∀ i, X i ≅ Y i) : (B.transport φ).Rmat = B.Rmat := by
  funext a b c μ ν
  simp only [Rmat]
  rw [transport_scal]
  congr 1
  simp only [transport, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc]
  simp

/-- A fully faithful linear braided functor does not change the R-matrices. -/
theorem image_Rmat {C' : Type*} [Category C'] [Preadditive C'] [Linear K C'] [MonoidalCategory C']
    [MonoidalPreadditive C'] [MonoidalLinear K C'] [BraidedCategory C'] {F : C ⥤ C'}
    [F.Braided] [F.Additive] [F.Linear K] (hF : F.FullyFaithful) : (B.image hF).Rmat = B.Rmat := by
  funext a b c μ ν
  rw [Rmat, Rmat, ← B.image_scal hF]
  congr 1
  simp only [image, Functor.map_comp, Functor.map_braiding, Category.assoc]

end Braided

/-! ### The functor to `C` is braided -/

section Functor

open SkeletalData Matrix Kronecker

variable [HasFiniteBiproducts C] [BraidedCategory C] {o : ι} [(B.data o).IsMonoidal]

theorem incl_map_brHom {V W : (B.data o).Cat} (c a b : ι) (v : V.V a) (w : W.V b)
    (α : Fin (N a b c)) :
    B.incl (V ⊗ W) c ⟨(a, b), v, w, α⟩ ≫ B.map (Cat.brHom V W B.Rmat) =
      ∑ ν, B.Rmat a b c α ν • B.incl (W ⊗ V) c ⟨(b, a), w, v, ν⟩ := by
  rw [incl_map]
  erw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single (b, a)]
  · simp only [Cat.brHom_mat, Cat.brMat, submatrix_apply, Cat.eS, Cat.eT, Equiv.coe_fn_mk,
      blockDiagonal'_apply_eq, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      transpose_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
    simp [Finset.sum_ite_eq', ite_and]
    rfl
  · intro p _ hp
    refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨p₁, p₂⟩ := p
    rw [Cat.brHom_mat, Cat.brMat, submatrix_apply, blockDiagonal'_apply_ne, zero_smul]
    simp only [Cat.eS, Cat.eT, Equiv.coe_fn_mk, ne_eq, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact hp rfl
  · simp

/-- The tensor structure of the functor to `C` is compatible with the braidings. -/
theorem μ_braiding (V W : (B.data o).Cat) :
    B.μhom V W ≫ B.map (Cat.brHom V W B.Rmat) = (β_ (B.obj V) (B.obj W)).hom ≫ B.μhom W V :=
  B.hom_ext_tensor fun a v b w => B.hom_ext_s a b fun c α => by
    rw [s_incl_tensor_μhom_assoc, incl_map_brHom, BraidedCategory.braiding_naturality_assoc,
      ← Category.assoc, s_braiding]
    simp only [Preadditive.sum_comp, Linear.smul_comp, s_incl_tensor_μhom]

/-- For a basis normalized at the unit, the functor to `C` is braided, for the braiding of the
category of skeletal data given by the R-matrices of the basis. -/
@[instance_reducible]
def functorBraided {ε : X o ≅ 𝟙_ C} (hB : B.IsNormalized ε) :
    letI := B.monoidal o ε hB
    letI := Cat.braided (D := B.data o) B.Rmat (B.Rmat_isBraiding o)
    (B.functor o).Braided :=
  letI := B.monoidal o ε hB
  letI := Cat.braided (D := B.data o) B.Rmat (B.Rmat_isBraiding o)
  { braided := fun V W => B.μ_braiding V W }

end Functor

end FusionBasis

/-- Fusion bases of a braided category for isomorphic objects have gauge equivalent skeletal data
and R-matrices. -/
theorem FusionBasis.braidedGaugeEquivalent_of_iso [BraidedCategory C] {X Y : ι → C}
    {N N' : ι → ι → ι → ℕ} (B : FusionBasis K X N) (B' : FusionBasis K Y N')
    (φ : ∀ i, X i ≅ Y i) (o : ι) :
    (B.data o).BraidedGaugeEquivalent B.Rmat (B'.data o) B'.Rmat := by
  have hN : N = N' := by
    funext a b c
    rw [B.N_eq_finrank, B'.N_eq_finrank]
    exact (Linear.homCongr K (φ c) (tensorIso (φ a) (φ b))).finrank_eq
  subst hN
  refine ⟨rfl, (B.transport φ).change B', rfl, ?_, fun a b c μ ν => ?_⟩
  · change gaugeF _ B.Fmat = B'.Fmat
    rw [(B.transport φ).Fmat_eq_gaugeF B', FusionBasis.transport_Fmat]
  · rw [(B.transport φ).Rmat_eq_gaugeR B', B.transport_Rmat φ, Fin.cast_eq_self,
      Fin.cast_eq_self]

end General

/-! ### Braided split semisimple categories -/

section Existence

open SimpleClass

attribute [local instance] Abelian.hasFiniteBiproducts

variable (K : Type w) [Field K] (C : Type uC) [Category.{v} C] [Abelian C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [IsSemisimple C] [HasFinitelyManySimples C] [IsSplit K C] [Simple (𝟙_ C)]
  [BraidedCategory C]

/-- The R-matrices of a braided split semisimple category with simple unit and finitely many
simple objects, for the fusion basis of `skeletalData K C`. -/
def skeletalR : (skeletalData K C).RSymbols :=
  ((FusionBasis.ofSimpleClasses K C).normalize (repIso (𝟙_ C))).Rmat

/-- The R-matrices of a braided split semisimple category define a braiding of its skeletal data
[Bon07, Eqs. (2.54), (2.57), (2.58)]. -/
theorem skeletalR_isBraiding : (skeletalData K C).IsBraiding (skeletalR K C) :=
  FusionBasis.Rmat_isBraiding _ _

/-- Braiding with the unit object is trivial: `R^{1b}_b = R^{a1}_a = 1` [Bon07, Eq. (2.59)]. -/
theorem skeletalR_unit (a : SimpleClass C) :
    (∀ μ ν, skeletalR K C (skeletalData K C).unit a a μ ν = 1) ∧
      ∀ μ ν, skeletalR K C a (skeletalData K C).unit a μ ν = 1 :=
  ⟨FusionBasis.IsNormalized.Rmat_left _ (FusionBasis.normalize_isNormalized _ _) a,
    FusionBasis.IsNormalized.Rmat_right _ (FusionBasis.normalize_isNormalized _ _) a⟩

/-- The braiding of the category of skeletal data defined by the R-matrices of `C`. -/
@[instance_reducible]
instance : BraidedCategory (skeletalData K C).Cat :=
  SkeletalData.Cat.braided (skeletalR K C) (skeletalR_isBraiding K C)

/-- The equivalence of `C` with the category of its skeletal data is braided. -/
instance skeletalFunctor_braided : (skeletalFunctor K C).Braided where
  braided V W := (skeletalBasis K C).μ_braiding V W

end Existence

end TensorCategory
