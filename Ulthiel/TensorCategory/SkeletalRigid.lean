/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalClassification
public import Ulthiel.TensorCategory.GrothendieckRing
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Rigidity of skeletal data

Skeletal data are rigid if every label `a` has a dual label `a'` with `N_{aa'}^1 = N_{a'a}^1 = 1`
and nonzero entries of `F^{aa'a}_a` and `F^{a'aa'}_{a'}` at the unit labels. The category of rigid
skeletal data is rigid, and a split semisimple category is rigid if and only if its skeletal data
are rigid.

For a fusion basis normalized at the unit, the zigzag composite of `s^{aa'}_1` and `p^{a'a}_1` is
the entry of `F^{aa'a}_a` at the unit labels. Rescaling `s^{aa'}_1` by its inverse gives an exact
pairing of `X_a` and `X_{a'}`: one zigzag identity holds by construction, and the other zigzag
composite is a scalar that agrees with the first one. Direct sums of exact pairings are exact
pairings.

TensorCategories.jl uses these results to certify that computed skeletal data are rigid
(`rigidCategory`). The proofs are our own.

## References

* [Bon07] P. Bonderson, *Non-Abelian anyons and interferometry*, PhD thesis, Caltech, 2007.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TensorCategory

set_option linter.unusedSectionVars false

/-! ### Exact pairings -/

section Pairing

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The two zigzag composites of `η : 𝟙 → X ⊗ Y` and `ε : Y ⊗ X → 𝟙` agree after `ε`. -/
theorem zigzag_comp_eval {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C) :
    Y ◁ ((λ_ X).inv ≫ η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε ≫ (ρ_ X).hom) ≫ ε =
      ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom) ▷ X ≫ ε := by
  have h : (Y ⊗ X) ◁ ε ≫ (ρ_ (Y ⊗ X)).hom ≫ ε = ε ▷ (Y ⊗ X) ≫ (λ_ (Y ⊗ X)).hom ≫ ε := by
    rw [← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal,
      leftUnitor_naturality]
  calc _ = Y ◁ (λ_ X).inv ≫ Y ◁ η ▷ X ≫ Y ◁ (α_ X Y X).hom ≫ (α_ Y X (Y ⊗ X)).inv ≫
        (Y ⊗ X) ◁ ε ≫ (ρ_ (Y ⊗ X)).hom ≫ ε := by monoidal
    _ = Y ◁ (λ_ X).inv ≫ Y ◁ η ▷ X ≫ Y ◁ (α_ X Y X).hom ≫ (α_ Y X (Y ⊗ X)).inv ≫
        ε ▷ (Y ⊗ X) ≫ (λ_ (Y ⊗ X)).hom ≫ ε := by rw [h]
    _ = _ := by monoidal

variable (K : Type*) [Field K] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
  [MonoidalLinear K C]

/-- If both zigzag composites of `η` and `ε ≠ 0` are scalar multiples of the identity, then the
scalars agree. -/
theorem zigzag_scalar_eq {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C) (s t : K)
    (hs : (λ_ X).inv ≫ η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε ≫ (ρ_ X).hom = s • 𝟙 X)
    (ht : (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom = t • 𝟙 Y) (hε : ε ≠ 0) :
    s = t := by
  have h := zigzag_comp_eval η ε
  rw [hs, ht, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, whiskerLeft_id,
    id_whiskerRight, Linear.smul_comp, Linear.smul_comp, Category.id_comp] at h
  by_contra hst
  have h' : (s - t) • ε = 0 := by rw [sub_smul, h, sub_self]
  exact hε ((smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hst))

end Pairing

/-! ### Exact pairings of direct sums -/

section Sum

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {J : Type*} [Fintype J] [DecidableEq J] {V W : C} (X Y : J → C) [∀ j, ExactPairing (X j) (Y j)]
  (i : ∀ j, X j ⟶ V) (p : ∀ j, V ⟶ X j) (i' : ∀ j, Y j ⟶ W) (p' : ∀ j, W ⟶ Y j)

theorem ext_of_sum (hsum : ∑ j, p j ≫ i j = 𝟙 V) {Z : C} {f g : V ⟶ Z}
    (h : ∀ j, i j ≫ f = i j ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← hsum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, Category.assoc, h]

include X Y in
variable {X Y i p i' p'} in
private theorem whiskerLeft_eval (hip : ∀ j, i j ≫ p j = 𝟙 _)
    (hip0 : ∀ j k, j ≠ k → i j ≫ p k = 0) (l : J) :
    W ◁ i l ≫ ∑ j, (p' j ⊗ₘ p j) ≫ ε_ (X j) (Y j) = p' l ▷ X l ≫ ε_ (X l) (Y l) := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single l]
  · rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hip,
      whiskerLeft_id, Category.id_comp]
  · intro k _ hk
    rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
      hip0 l k (Ne.symm hk), MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
      Limits.comp_zero]
  · simp

include X Y in
variable {X Y i p i' p'} in
private theorem whiskerRight_eval (hip' : ∀ j, i' j ≫ p' j = 𝟙 _)
    (hip0' : ∀ j k, j ≠ k → i' j ≫ p' k = 0) (l : J) :
    i' l ▷ V ≫ ∑ j, (p' j ⊗ₘ p j) ≫ ε_ (X j) (Y j) = Y l ◁ p l ≫ ε_ (X l) (Y l) := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single l]
  · rw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hip', id_whiskerRight,
      Category.id_comp]
  · intro k _ hk
    rw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hip0' l k (Ne.symm hk),
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  · simp

include X Y in
variable {X Y i p i' p'} in
private theorem coev_whiskerLeft (hip0' : ∀ j k, j ≠ k → i' j ≫ p' k = 0)
    (hip' : ∀ j, i' j ≫ p' j = 𝟙 _) (l : J) :
    (∑ j, η_ (X j) (Y j) ≫ (i j ⊗ₘ i' j)) ≫ V ◁ p' l = η_ (X l) (Y l) ≫ i l ▷ Y l := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single l]
  · rw [tensorHom_def, Category.assoc, Category.assoc, ← whiskerLeft_comp, hip', whiskerLeft_id,
      Category.comp_id]
  · intro k _ hk
    rw [tensorHom_def, Category.assoc, Category.assoc, ← whiskerLeft_comp, hip0' k l hk,
      MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero]
  · simp

include X Y in
variable {X Y i p i' p'} in
private theorem coev_whiskerRight (hip0 : ∀ j k, j ≠ k → i j ≫ p k = 0)
    (hip : ∀ j, i j ≫ p j = 𝟙 _) (l : J) :
    (∑ j, η_ (X j) (Y j) ≫ (i j ⊗ₘ i' j)) ≫ p l ▷ W = η_ (X l) (Y l) ≫ X l ◁ i' l := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single l]
  · rw [tensorHom_def', Category.assoc, Category.assoc, ← comp_whiskerRight, hip,
      id_whiskerRight, Category.comp_id]
  · intro k _ hk
    rw [tensorHom_def', Category.assoc, Category.assoc, ← comp_whiskerRight, hip0 k l hk,
      MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, Limits.comp_zero]
  · simp

/-- Exact pairings of the summands give an exact pairing of the direct sums. -/
@[instance_reducible]
def exactPairingOfSum (hip : ∀ j, i j ≫ p j = 𝟙 _) (hip0 : ∀ j k, j ≠ k → i j ≫ p k = 0)
    (hsum : ∑ j, p j ≫ i j = 𝟙 V) (hip' : ∀ j, i' j ≫ p' j = 𝟙 _)
    (hip0' : ∀ j k, j ≠ k → i' j ≫ p' k = 0) (hsum' : ∑ j, p' j ≫ i' j = 𝟙 W) :
    ExactPairing V W where
  coevaluation' := ∑ j, η_ (X j) (Y j) ≫ (i j ⊗ₘ i' j)
  evaluation' := ∑ j, (p' j ⊗ₘ p j) ≫ ε_ (X j) (Y j)
  coevaluation_evaluation' := by
    have hs : ∑ j, p' j ▷ 𝟙_ C ≫ i' j ▷ 𝟙_ C = 𝟙 (W ⊗ 𝟙_ C) := by
      simp only [← comp_whiskerRight, ← sum_whiskerRight, hsum', id_whiskerRight]
    refine ext_of_sum (fun j => Y j ⊗ 𝟙_ C) (fun j => i' j ▷ 𝟙_ C) (fun j => p' j ▷ 𝟙_ C) hs
      fun l => ?_
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      whiskerRight_eval hip' hip0', comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, coev_whiskerRight hip0 hip, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange,
      reassoc_of% ExactPairing.coevaluation_evaluation,
      rightUnitor_naturality_assoc, leftUnitor_inv_naturality]
  evaluation_coevaluation' := by
    have hs : ∑ j, 𝟙_ C ◁ p j ≫ 𝟙_ C ◁ i j = 𝟙 (𝟙_ C ⊗ V) := by
      simp only [← whiskerLeft_comp, ← whiskerLeft_sum, hsum, whiskerLeft_id]
    refine ext_of_sum (fun j => 𝟙_ C ⊗ X j) (fun j => 𝟙_ C ◁ i j) (fun j => 𝟙_ C ◁ p j) hs
      fun l => ?_
    rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp,
      whiskerLeft_eval hip hip0, whiskerLeft_comp, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, coev_whiskerLeft hip0' hip', comp_whiskerRight, Category.assoc,
      associator_naturality_left_assoc, ← whisker_exchange,
      reassoc_of% ExactPairing.evaluation_coevaluation,
      ← rightUnitor_inv_naturality, leftUnitor_naturality_assoc]

end Sum

/-! ### Exact pairings from a fusion basis -/

namespace FusionBasis

variable {K : Type*} [Field K] {C : Type*} [Category C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → C} {N : ι → ι → ι → ℕ}
  (B : FusionBasis K X N) {o : ι} {ε : X o ≅ 𝟙_ C}

variable {B} in
/-- For a basis normalized at the unit, the zigzag composite of `s^{aa'}_1` and `p^{a'a}_1` is an
entry of the F-matrix `F^{aa'a}_a`. -/
theorem IsNormalized.zigzag_eq (hB : B.IsNormalized ε) (a a' : ι) (α : Fin (N a a' o))
    (β : Fin (N o a a)) (μ : Fin (N a' a o)) (ν : Fin (N a o a)) :
    (λ_ (X a)).inv ≫ (ε.inv ≫ B.s a a' o α) ▷ X a ≫ (α_ _ _ _).hom ≫
        X a ◁ (B.p a' a o μ ≫ ε.hom) ≫ (ρ_ (X a)).hom =
      B.Fmat a a' a a ⟨o, α, β⟩ ⟨o, μ, ν⟩ • 𝟙 (X a) := by
  rw [Fmat, B.scal_smul_id, Ltree, Rproj, hB.s_left, hB.p_right]
  simp only [luIso, ruIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_inv, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]

theorem p_ne_zero (a b c : ι) (μ : Fin (N a b c)) : B.p a b c μ ≠ 0 := fun h => by
  have := B.s_p a b c μ μ
  rw [h, Limits.comp_zero, ite_eq_left rfl] at this
  exact B.id_ne_zero' c this.symm

variable {B} in
/-- For a basis normalized at the unit, `X_a` and `X_{a'}` form an exact pairing if an entry of
`F^{aa'a}_a` at the unit labels is nonzero. -/
@[instance_reducible]
def IsNormalized.exactPairing (hB : B.IsNormalized ε) (a a' : ι) (α : Fin (N a a' o))
    (β : Fin (N o a a)) (μ : Fin (N a' a o)) (ν : Fin (N a o a))
    (hF : B.Fmat a a' a a ⟨o, α, β⟩ ⟨o, μ, ν⟩ ≠ 0) : ExactPairing (X a) (X a') := by
  let η := (B.Fmat a a' a a ⟨o, α, β⟩ ⟨o, μ, ν⟩)⁻¹ • (ε.inv ≫ B.s a a' o α)
  let ev := B.p a' a o μ ≫ ε.hom
  have h1 : (λ_ (X a)).inv ≫ η ▷ X a ≫ (α_ _ _ _).hom ≫ X a ◁ ev ≫ (ρ_ (X a)).hom =
      (1 : K) • 𝟙 (X a) := by
    have h := hB.zigzag_eq a a' α β μ ν
    simp only [η, ev, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul] at h ⊢
    rw [h, smul_smul, inv_mul_cancel₀ hF]
  have hev : ev ≠ 0 := fun h => B.p_ne_zero a' a o μ (by
    simpa [ev] using congrArg (· ≫ ε.inv) h)
  have h2 : (ρ_ (X a')).inv ≫ X a' ◁ η ≫ (α_ _ _ _).inv ≫ ev ▷ X a' ≫ (λ_ (X a')).hom =
      (1 : K) • 𝟙 (X a') := by
    rw [zigzag_scalar_eq K η ev 1 _ h1 (B.scal_smul_id _).symm hev]
    exact (B.scal_smul_id _).symm
  rw [one_smul] at h1 h2
  exact
    { coevaluation' := η
      evaluation' := ev
      evaluation_coevaluation' := by
        rw [← Iso.inv_comp_eq, ← Iso.comp_hom_eq_id]
        simpa only [Category.assoc] using h1
      coevaluation_evaluation' := by
        rw [← Iso.inv_comp_eq, ← Iso.comp_hom_eq_id]
        simpa only [Category.assoc] using h2 }

variable {B} in
/-- For a basis normalized at the unit and an exact pairing of `X_b` and `X_c`, the multiplicity
`N_{bc}^1` is one and the entries of `F^{bcb}_b` at the unit labels are nonzero. -/
theorem IsNormalized.of_exactPairing (hB : B.IsNormalized ε) (b c : ι) [ExactPairing (X b) (X c)] :
    N b c o = 1 ∧ ∀ x y, x.1 = o → y.1 = o → B.Fmat b c b b x y ≠ 0 := by
  have fb : Module.finrank K (X b ⟶ X b) = 1 := by rw [B.finrank_hom_X, ite_eq_left rfl]
  have f1 : Module.finrank K (𝟙_ C ⟶ X b ⊗ X c) = 1 := by
    rw [← (tensorRightHomLinearEquiv K (𝟙_ C) (X b) (X c) (X b)).finrank_eq,
      (Linear.homCongr K (λ_ (X b)) (Iso.refl _)).finrank_eq, fb]
  have f2 : Module.finrank K (X c ⊗ X b ⟶ 𝟙_ C) = 1 := by
    rw [(tensorLeftHomLinearEquiv K (X b) (X b) (X c) (𝟙_ C)).finrank_eq,
      (Linear.homCongr K (Iso.refl _) (ρ_ (X b))).finrank_eq, fb]
  refine ⟨by rw [B.N_eq_finrank, (Linear.homCongr K ε (Iso.refl _)).finrank_eq, f1], ?_⟩
  rintro ⟨e, α, β⟩ ⟨f, μ, ν⟩ (he : e = o) (hf : f = o)
  subst e f
  have hz := hB.zigzag_eq b c α β μ ν
  have h1 := ExactPairing.evaluation_coevaluation (X b) (X c)
  have hη : η_ (X b) (X c) ≠ 0 := fun h => B.id_ne_zero' b (by
    rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h1
    simpa using congrArg (fun g => (λ_ (X b)).inv ≫ g ≫ (ρ_ (X b)).hom) h1.symm)
  have hε : ε_ (X b) (X c) ≠ 0 := fun h => B.id_ne_zero' b (by
    rw [h, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero] at h1
    simpa using congrArg (fun g => (λ_ (X b)).inv ≫ g ≫ (ρ_ (X b)).hom) h1.symm)
  obtain ⟨cη, hcη⟩ := (finrank_eq_one_iff_of_ne_zero' _ hη).mp f1 (ε.inv ≫ B.s b c o α)
  obtain ⟨cε, hcε⟩ := (finrank_eq_one_iff_of_ne_zero' _ hε).mp f2 (B.p c b o μ ≫ ε.hom)
  rw [← hcη, ← hcε] at hz
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul, reassoc_of% h1, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at hz
  have hF : B.Fmat b c b b ⟨o, α, β⟩ ⟨o, μ, ν⟩ = cε * cη := by
    have := congrArg B.scal hz
    rw [scal_smul_one, scal_smul_one] at this
    exact this.symm
  rw [hF]
  refine mul_ne_zero (fun h0 => B.p_ne_zero c b o μ ?_) (fun h0 => B.s_ne_zero b c o α ?_)
  · simpa [h0] using congrArg (· ≫ ε.inv) hcε.symm
  · simpa [h0] using congrArg (ε.hom ≫ ·) hcη.symm

end FusionBasis

/-! ### Rigidity of the category of skeletal data -/

namespace SkeletalData.Cat

universe u w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type w} [Field K] {D : SkeletalData K ι}

theorem pick_unpick_of_ne (W : D.Cat) {c c' : ι} (w : W.V c) (w' : W.V c')
    (h : (⟨c, w⟩ : Σ c, W.V c) ≠ ⟨c', w'⟩) : pick W c w ≫ unpick W c' w' = 0 := by
  by_cases hc : c = c'
  · subst hc
    rw [pick_unpick, ite_eq_right fun hw => h (by rw [hw])]
  · exact simple_hom_eq_zero _ _ hc _

variable [D.IsMonoidal]

/-- The exact pairing of `δ_a` and `δ_{a'}` for a dual label `a'`. -/
@[instance_reducible]
def simplePairing (a a' : ι) (h1 : D.N a a' D.unit = 1) (h2 : D.N a' a D.unit = 1)
    (hF : ∀ x y, x.1 = D.unit → y.1 = D.unit → D.F a a' a a x y ≠ 0) :
    ExactPairing (simple D a) (simple D a') :=
  have hl : D.N D.unit a a = 1 := by
    rw [IsMonoidal.unitNormalized.N_unit_left, ite_eq_left rfl]
  have hr : D.N a D.unit a = 1 := by
    rw [IsMonoidal.unitNormalized.N_unit_right, ite_eq_left rfl]
  catBasis_isNormalized.exactPairing a a' ⟨0, by rw [h1]; exact one_pos⟩
    ⟨0, by rw [hl]; exact one_pos⟩ ⟨0, by rw [h2]; exact one_pos⟩ ⟨0, by rw [hr]; exact one_pos⟩
    (by rw [catBasis_Fmat]; exact hF _ _ rfl rfl)

variable (d : ι → ι) (V : D.Cat)

/-- The object with the elements of `V_c` at the label `d c`. -/
abbrev dualObj : D.Cat := ⟨fun c' => {q : Σ c, V.V c // d q.1 = c'}⟩

/-- The elements of `V` and of its dual object correspond. -/
def dualEquiv : (Σ c, V.V c) ≃ Σ c', (dualObj d V).V c' where
  toFun j := ⟨d j.1, ⟨j, rfl⟩⟩
  invFun q := q.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl

/-- `V` and its dual object form an exact pairing if the `δ_c` and `δ_{d c}` do. -/
@[instance_reducible]
def sumPairing [∀ c, ExactPairing (simple D c) (simple D (d c))] :
    ExactPairing V (dualObj d V) :=
  exactPairingOfSum (fun j : Σ c, V.V c => simple D j.1) (fun j => simple D (d j.1))
    (fun j => pick V j.1 j.2) (fun j => unpick V j.1 j.2)
    (fun j => pick (dualObj d V) (d j.1) ⟨j, rfl⟩) (fun j => unpick (dualObj d V) (d j.1) ⟨j, rfl⟩)
    (fun j => by rw [pick_unpick, ite_eq_left rfl])
    (fun j k h => pick_unpick_of_ne V _ _ h)
    (by rw [Fintype.sum_sigma]; exact sum_unpick_pick V)
    (fun j => by rw [pick_unpick, ite_eq_left rfl])
    (fun j k h => pick_unpick_of_ne _ _ _ fun h' => h (congrArg (fun s => s.2.1) h'))
    (by
      rw [← sum_unpick_pick (dualObj d V), ← Fintype.sum_sigma (fun q : Σ c', (dualObj d V).V c' =>
        unpick (dualObj d V) q.1 q.2 ≫ pick (dualObj d V) q.1 q.2)]
      exact Fintype.sum_equiv (dualEquiv d V) _ _ fun _ => rfl)

/-- The dual object of `V` and `V` form an exact pairing if the `δ_{d c}` and `δ_c` do. -/
@[instance_reducible]
def sumPairing' [∀ c, ExactPairing (simple D (d c)) (simple D c)] :
    ExactPairing (dualObj d V) V :=
  exactPairingOfSum (fun j : Σ c, V.V c => simple D (d j.1)) (fun j => simple D j.1)
    (fun j => pick (dualObj d V) (d j.1) ⟨j, rfl⟩) (fun j => unpick (dualObj d V) (d j.1) ⟨j, rfl⟩)
    (fun j => pick V j.1 j.2) (fun j => unpick V j.1 j.2)
    (fun j => by rw [pick_unpick, ite_eq_left rfl])
    (fun j k h => pick_unpick_of_ne _ _ _ fun h' => h (congrArg (fun s => s.2.1) h'))
    (by
      rw [← sum_unpick_pick (dualObj d V), ← Fintype.sum_sigma (fun q : Σ c', (dualObj d V).V c' =>
        unpick (dualObj d V) q.1 q.2 ≫ pick (dualObj d V) q.1 q.2)]
      exact Fintype.sum_equiv (dualEquiv d V) _ _ fun _ => rfl)
    (fun j => by rw [pick_unpick, ite_eq_left rfl])
    (fun j k h => pick_unpick_of_ne V _ _ h)
    (by rw [Fintype.sum_sigma]; exact sum_unpick_pick V)

/-- The category of rigid skeletal data is rigid. -/
@[instance_reducible]
def rigidCategory (hD : D.IsRigid) : RigidCategory D.Cat :=
  let d := fun a => (hD a).choose
  have h := fun a => (hD a).choose_spec
  letI : ∀ c, ExactPairing (simple D c) (simple D (d c)) := fun c =>
    simplePairing c (d c) (h c).1 (h c).2.1 (h c).2.2.1
  letI : ∀ c, ExactPairing (simple D (d c)) (simple D c) := fun c =>
    simplePairing (d c) c (h c).2.1 (h c).1 (h c).2.2.2
  { rightDual := fun V => { rightDual := dualObj d V, exact := sumPairing d V }
    leftDual := fun V => { leftDual := dualObj d V, exact := sumPairing' d V } }

end SkeletalData.Cat

/-! ### Rigid categories with a fusion basis -/

section RigidBasis

variable {K : Type*} [Field K] {C : Type*} [Category C] [Abelian C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] [RigidCategory C]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → C} {N : ι → ι → ι → ℕ}
  {B : FusionBasis K X N} {o : ι} {ε : X o ≅ 𝟙_ C}

/-- In a rigid category, the skeletal data of a fusion basis normalized at the unit are rigid if
the objects `X_i` are simple and every simple object is isomorphic to one of them. -/
theorem FusionBasis.IsNormalized.isRigid (hB : B.IsNormalized ε) [∀ i, Simple (X i)]
    (hX : ∀ (Y : C) [Simple Y], ∃ c, Nonempty (Y ≅ X c)) : (B.data o).IsRigid := by
  intro a
  obtain ⟨a', ⟨e0⟩⟩ := hX (X a)ᘁ
  let e1 : X a' ≅ (X a)ᘁ := e0.symm
  let : ExactPairing (X a) (X a') := exactPairingCongr (Iso.refl _) e1
  obtain ⟨hN1, hF1⟩ := hB.of_exactPairing a a'
  -- a nonzero morphism `X_a ⊗ X_a* → 𝟙` gives an isomorphism `X_a ≅ X_a**`
  let q : X a ⊗ (X a)ᘁ ⟶ 𝟙_ C :=
    X a ◁ e1.inv ≫ B.p a a' o ⟨0, by rw [hN1]; exact one_pos⟩ ≫ ε.hom
  have hq : q ≠ 0 := fun h => B.p_ne_zero _ _ _ _ (by
    simpa [q] using congrArg (fun g => X a ◁ e1.hom ≫ g ≫ ε.inv) h)
  let f := tensorRightHomLinearEquiv K (X a) (X a)ᘁ ((X a)ᘁ)ᘁ (𝟙_ C) q ≫ (λ_ _).hom
  have hf : f ≠ 0 := fun h => hq (by simpa [f] using congrArg (· ≫ (λ_ _).inv) h)
  have := isIso_of_hom_simple hf
  let : ExactPairing (X a') (X a) := exactPairingCongr e1 (asIso f)
  obtain ⟨hN2, hF2⟩ := hB.of_exactPairing a' a
  exact ⟨a', hN1, hN2, hF1, hF2⟩

end RigidBasis

/-! ### Rigid split semisimple categories -/

section Existence

open SimpleClass

attribute [local instance] Abelian.hasFiniteBiproducts

universe w v uC

variable (K : Type w) [Field K] (C : Type uC) [Category.{v} C] [Abelian C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [IsSemisimple C] [HasFinitelyManySimples C] [IsSplit K C] [Simple (𝟙_ C)]

/-- The skeletal data of a rigid split semisimple category are rigid. -/
theorem skeletalData_isRigid [RigidCategory C] : (skeletalData K C).IsRigid :=
  (FusionBasis.normalize_isNormalized _ _).isRigid fun Y _ => ⟨mk Y, ⟨(repIso Y).symm⟩⟩

/-- A split semisimple category with simple unit and finitely many simple objects is rigid if and
only if its skeletal data are rigid. -/
theorem nonempty_rigidCategory_iff : Nonempty (RigidCategory C) ↔ (skeletalData K C).IsRigid := by
  refine ⟨fun ⟨_⟩ => skeletalData_isRigid K C, fun h => ?_⟩
  let E := skeletalEquivalence K C
  let : E.functor.Monoidal := skeletalFunctor_monoidal K C
  let : E.inverse.Monoidal := E.inverseMonoidal
  let : RigidCategory (skeletalData K C).Cat := SkeletalData.Cat.rigidCategory h
  exact ⟨rigidCategoryOfEquivalence E.symm.toAdjunction⟩

end Existence

end TensorCategory
