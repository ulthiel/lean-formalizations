/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.BraidingUniversality.Transport
public import Ulthiel.TensorCategory.Multiplicity
public import Mathlib.LinearAlgebra.Projection

/-!
# Lemma 2.6: the connection condition with projections

Let `X` be an object of a semisimple braided category `D` over `ℂ`, and let `S` and `T` be simple objects.
The space `V(T, 4) = Hom(T, X^{⊗ 4})` is the sum of the subspaces `summand X R T` spanned by the morphisms
`(f ⊗ id_X) ∘ g` with `g : T → R ⊗ X` and `f : R → X^{⊗ 3}`, for the simple objects `R` up to isomorphism. As a
representation of the braid group on the first three strands, it decomposes accordingly. `summand X S T` has the
complement `summandCompl X S T`, spanned by the same morphisms for the simple objects `R` not isomorphic to `S`
(`isCompl_summand`), and `summandProj X S T` is the projection to `summand X S T` along it. If `T` occurs at
most once in `S ⊗ X`, then `summand X S T` is the image of `V(S, 3)` under `f ↦ (f ⊗ id_X) ∘ g` for a nonzero
`g : T → S ⊗ X` (`summand_eq_range`), and this map is injective (`branchMap_injective`). This is the decomposition
`V(T, 4) ≅ ⊕ V(S', 3)` of [Thi26, Lemma 2.6], and `branchProj` is its projection `π_S : V(T, 4) → V(S, 3)`.

Condition (2') of [Thi26, Lemma 2.6] says that `T` occurs in `S ⊗ X` and that `π_S σ_3` is nonzero on `V(S, 3)`.
It is equivalent to `ConnectedNoDagger X S T` (`connectedNoDagger_iff`, `connectedNoDagger_iff_branchProj`). The
proof uses the projection of `X^{⊗ 3}` to the sum of its simple summands isomorphic to `S`; it is our own.
`hypotheses_of_equivalence` is [Thi26, Lemma 2.6 (2)], and `sUnitary_subset_braidClosure_of_equivalence` and
`connectedComponentIn_braidClosure_eq_of_equivalence` combine it with [Thi26, Theorem 1.2].

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u v' u'

namespace TensorCategory.BraidingUniversality

attribute [local instance] Abelian.hasFiniteBiproducts

set_option linter.unusedSectionVars false

variable {D : Type u'} [Category.{v'} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]

/-! ### The summands -/

section Summand

variable (X : D)

/-- The map `V(S, 3) → V(T, 4)`, `f ↦ (f ⊗ id_X) ∘ g`, for `g : T → S ⊗ X`. -/
def branchMap {S T : D} (g : T ⟶ S ⊗ X) : (S ⟶ rp X (𝟙_ D) 3) →ₗ[ℂ] (T ⟶ rp X (𝟙_ D) 4) where
  toFun f := g ≫ f ▷ X
  map_add' f f' := by simp [MonoidalPreadditive.add_whiskerRight]
  map_smul' c f := by simp [MonoidalLinear.smul_whiskerRight]

theorem branchMap_apply {S T : D} (g : T ⟶ S ⊗ X) (f : S ⟶ rp X (𝟙_ D) 3) : branchMap X g f = g ≫ f ▷ X :=
  rfl

/-- The summand of `S` in `V(T, 4)`: the span of the morphisms `(f ⊗ id_X) ∘ g` with `g : T → S ⊗ X` and
`f : S → X^{⊗ 3}`. -/
def summand (S T : D) : Submodule ℂ (T ⟶ rp X (𝟙_ D) 4) :=
  Submodule.span ℂ {v | ∃ (g : T ⟶ S ⊗ X) (f : S ⟶ rp X (𝟙_ D) 3), v = g ≫ f ▷ X}

/-- The sum of the summands of the simple objects which are not isomorphic to `S`. -/
def summandCompl (S T : D) : Submodule ℂ (T ⟶ rp X (𝟙_ D) 4) :=
  Submodule.span ℂ {v | ∃ (R : D) (_ : Simple R) (_ : IsEmpty (R ≅ S)) (g : T ⟶ R ⊗ X)
    (f : R ⟶ rp X (𝟙_ D) 3), v = g ≫ f ▷ X}

/-- If `T` occurs at most once in `S ⊗ X`, the summand of `S` in `V(T, 4)` is the image of `V(S, 3)` under
`f ↦ (f ⊗ id_X) ∘ g` for every nonzero `g : T → S ⊗ X`. -/
theorem summand_eq_range {S T : D} (hN : Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    [FiniteDimensional ℂ (T ⟶ S ⊗ X)] {g : T ⟶ S ⊗ X} (hg : g ≠ 0) :
    summand X S T = LinearMap.range (branchMap X g) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g', f, rfl⟩
    obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hN
    obtain ⟨a, rfl⟩ := hv g
    obtain ⟨b, rfl⟩ := hv g'
    have ha : a ≠ 0 := by rintro rfl; exact hg (zero_smul _ _)
    refine ⟨(b * a⁻¹) • f, ?_⟩
    rw [branchMap_apply, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp, smul_smul,
      mul_assoc, inv_mul_cancel₀ ha, mul_one, Linear.smul_comp]
  · rintro _ ⟨f, rfl⟩
    exact Submodule.subset_span ⟨g, f, rfl⟩

end Summand

/-! ### The isotypic projection of an object -/

section Isotypic

omit [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] in
theorem hom_eq_zero_of_isEmpty {R S : D} [Simple R] [Simple S] (h : IsEmpty (R ≅ S)) (f : R ⟶ S) : f = 0 := by
  by_contra hf
  exact h.false (@asIso _ _ _ _ f (isIso_of_hom_simple hf))

omit [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] in
theorem hom_eq_zero_of_isEmpty' {R S : D} [Simple R] [Simple S] (h : IsEmpty (R ≅ S)) (f : S ⟶ R) : f = 0 :=
  hom_eq_zero_of_isEmpty ⟨fun u => h.false u.symm⟩ f

omit [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] in
/-- In a semisimple category, the identity of `P` is the sum of an endomorphism `e` which factors through sums of
copies of `S` and of an endomorphism which factors through simple objects not isomorphic to `S`. Here `e` is
given by morphisms `a k : P → S`, `b k : S → P` with `e = ∑ k ∈ s, a k ≫ b k`, and the rest by morphisms through
simple objects `Y k` not isomorphic to `S`. -/
theorem exists_isotypic_decomposition [TensorCategory.IsSemisimple D] (S : D) [Simple S] (P : D) :
    ∃ (n : ℕ) (s : Finset (Fin n)) (a : Fin n → (P ⟶ S)) (b : Fin n → (S ⟶ P)) (Y : Fin n → D)
      (_ : ∀ k, Simple (Y k)) (_ : ∀ k ∉ s, IsEmpty (Y k ≅ S)) (a' : ∀ k, P ⟶ Y k) (b' : ∀ k, Y k ⟶ P),
      ∑ k ∈ s, a k ≫ b k + ∑ k ∈ sᶜ, a' k ≫ b' k = 𝟙 P := by
  classical
  obtain ⟨n, Y, hY, ⟨e⟩⟩ := TensorCategory.IsSemisimple.exists_iso_biproduct P
  let s : Finset (Fin n) := Finset.univ.filter fun k => Nonempty (Y k ≅ S)
  let u : ∀ k, k ∈ s → (Y k ≅ S) := fun k hk => Classical.choice (Finset.mem_filter.mp hk).2
  let a : Fin n → (P ⟶ S) := fun k => if hk : k ∈ s then e.hom ≫ biproduct.π Y k ≫ (u k hk).hom else 0
  let b : Fin n → (S ⟶ P) := fun k => if hk : k ∈ s then (u k hk).inv ≫ biproduct.ι Y k ≫ e.inv else 0
  refine ⟨n, s, a, b, Y, hY, fun k hk => ⟨fun w => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w⟩⟩)⟩,
    fun k => e.hom ≫ biproduct.π Y k, fun k => biproduct.ι Y k ≫ e.inv, ?_⟩
  have h1 : ∀ k ∈ s, a k ≫ b k = (e.hom ≫ biproduct.π Y k) ≫ biproduct.ι Y k ≫ e.inv := by
    intro k hk
    simp only [a, b, hk, ↓reduceDIte, Category.assoc, Iso.hom_inv_id_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_sum_compl]
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]

end Isotypic

/-! ### The projection -/

section Projection

variable [TensorCategory.IsSemisimple D] (X : D)

/-- The properties of the endomorphism `e ▷ X` used below, where `e` is the isotypic projection for `S`. -/
private theorem exists_isotypic_whisker (S T : D) [Simple S] :
    ∃ e : rp X (𝟙_ D) 3 ⟶ rp X (𝟙_ D) 3,
      (∀ v : T ⟶ rp X (𝟙_ D) 4, v ≫ e ▷ X ∈ summand X S T) ∧
      (∀ v : T ⟶ rp X (𝟙_ D) 4, v ≫ (𝟙 _ - e) ▷ X ∈ summandCompl X S T) ∧
      (∀ f : S ⟶ rp X (𝟙_ D) 3, f ≫ e = f) ∧
      (∀ (R : D) [Simple R], IsEmpty (R ≅ S) → ∀ f : R ⟶ rp X (𝟙_ D) 3, f ≫ e = 0) ∧
      (∀ q : rp X (𝟙_ D) 3 ⟶ S, e ≫ q = q) ∧
      (∀ v : T ⟶ rp X (𝟙_ D) 4, v ≫ e ▷ X ≠ 0 → ∃ q : rp X (𝟙_ D) 3 ⟶ S, v ≫ q ▷ X ≠ 0) := by
  obtain ⟨n, s, a, b, Y, hY, hYS, a', b', htot⟩ := exists_isotypic_decomposition S (rp X (𝟙_ D) 3)
  set e := ∑ k ∈ s, a k ≫ b k with he
  have hcompl : 𝟙 _ - e = ∑ k ∈ sᶜ, a' k ≫ b' k := by rw [← htot, add_sub_cancel_left]
  refine ⟨e, fun v => ?_, fun v => ?_, fun f => ?_, fun R _ hR f => ?_, fun q => ?_, fun v hv => ?_⟩
  · rw [he, sum_whiskerRight, Preadditive.comp_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨v ≫ a k ▷ X, b k, ?_⟩
    rw [comp_whiskerRight, Category.assoc]
  · rw [hcompl, sum_whiskerRight, Preadditive.comp_sum]
    refine Submodule.sum_mem _ fun k hk => Submodule.subset_span
      ⟨Y k, hY k, hYS k (Finset.mem_compl.mp hk), v ≫ a' k ▷ X, b' k, ?_⟩
    rw [comp_whiskerRight, Category.assoc]
  · have h0 : f ≫ (𝟙 _ - e) = 0 := by
      rw [hcompl, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      have := hY k
      rw [← Category.assoc, hom_eq_zero_of_isEmpty' (hYS k (Finset.mem_compl.mp hk)) (f ≫ a' k), zero_comp]
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h0
    exact h0.symm
  · rw [he, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Category.assoc, hom_eq_zero_of_isEmpty hR (f ≫ a k), zero_comp]
  · have h0 : (𝟙 _ - e) ≫ q = 0 := by
      rw [hcompl, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun k hk => ?_
      have := hY k
      rw [Category.assoc, hom_eq_zero_of_isEmpty (hYS k (Finset.mem_compl.mp hk)) (b' k ≫ q), comp_zero]
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h0
    exact h0.symm
  · rw [he, sum_whiskerRight, Preadditive.comp_sum] at hv
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    refine ⟨a k, fun h0 => hk ?_⟩
    rw [comp_whiskerRight, ← Category.assoc, h0, zero_comp]

theorem isCompl_summand (S T : D) [Simple S] : IsCompl (summand X S T) (summandCompl X S T) := by
  obtain ⟨e, hmem, hmem', hS, hR, -, -⟩ := exists_isotypic_whisker X S T
  -- `e ▷ X` fixes the summand and kills its complement
  have hfix : summand X S T ≤ LinearMap.ker (Linear.rightComp ℂ T (e ▷ X) - LinearMap.id) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, f, rfl⟩
    change (g ≫ f ▷ X) ≫ e ▷ X - (g ≫ f ▷ X) = 0
    rw [Category.assoc, ← comp_whiskerRight, hS, sub_self]
  have hkill : summandCompl X S T ≤ LinearMap.ker (Linear.rightComp ℂ T (e ▷ X)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨R, hRs, hRS, g, f, rfl⟩
    change (g ≫ f ▷ X) ≫ e ▷ X = 0
    rw [Category.assoc, ← comp_whiskerRight, hR R hRS f, MonoidalPreadditive.zero_whiskerRight, comp_zero]
  constructor
  · rw [Submodule.disjoint_def]
    intro v h1 h2
    have e1 : v ≫ e ▷ X - v = 0 := hfix h1
    have e2 : v ≫ e ▷ X = 0 := hkill h2
    rw [e2, zero_sub, neg_eq_zero] at e1
    exact e1
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = v ≫ e ▷ X + v ≫ (𝟙 _ - e) ▷ X := by
      rw [← Preadditive.comp_add, ← MonoidalPreadditive.add_whiskerRight, add_sub_cancel, id_whiskerRight,
        Category.comp_id]
    rw [hv]
    exact Submodule.add_mem_sup (hmem v) (hmem' v)

/-- The projection `π_S` of `V(T, 4)` to the summand of `S` along the summands of the other simple objects. -/
def summandProj (S T : D) [Simple S] : (T ⟶ rp X (𝟙_ D) 4) →ₗ[ℂ] (T ⟶ rp X (𝟙_ D) 4) :=
  Submodule.projection (summand X S T) (summandCompl X S T) (isCompl_summand X S T)

/-- For nonzero `g : T → S ⊗ X`, the map `f ↦ (f ⊗ id_X) ∘ g` is injective on `V(S, 3)`. -/
theorem branchMap_injective {S T : D} (hS : Simple S) {g : T ⟶ S ⊗ X} (hg : g ≠ 0) :
    Function.Injective (branchMap X g) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  by_contra h0
  obtain ⟨a, ha⟩ := TensorCategory.exists_comp_eq_id f h0
  apply hg
  have e1 : g = (g ≫ f ▷ X) ≫ a ▷ X := by
    rw [Category.assoc, ← comp_whiskerRight, ha, id_whiskerRight, Category.comp_id]
  rw [e1, show g ≫ f ▷ X = 0 from hf, zero_comp]

/-- The projection `π_S : V(T, 4) → V(S, 3)` of [Thi26, Lemma 2.6], for a nonzero `g : T → S ⊗ X` when `T` occurs at
most once in `S ⊗ X`. `V(T, 4)` is the direct sum of the images of the spaces `V(S', 3)` under
`f ↦ (f ⊗ id_X) ∘ g'` for nonzero `g' : T → S' ⊗ X`, and `π_S` is the projection to the image of `V(S, 3)` along the
others, followed by the inverse of `f ↦ (f ⊗ id_X) ∘ g`. -/
def branchProj {S T : D} (hS : Simple S) {g : T ⟶ S ⊗ X} (hg : g ≠ 0)
    (hN : Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1) [FiniteDimensional ℂ (T ⟶ S ⊗ X)] :
    (T ⟶ rp X (𝟙_ D) 4) →ₗ[ℂ] (S ⟶ rp X (𝟙_ D) 3) :=
  haveI := hS
  (LinearEquiv.ofInjective (branchMap X g) (branchMap_injective X hS hg)).symm.toLinearMap ∘ₗ
    (LinearEquiv.ofEq _ _ (summand_eq_range X hN hg)).toLinearMap ∘ₗ
    Submodule.projectionOnto _ _ (isCompl_summand X S T)

variable [BraidedCategory D]

/-- Condition (2') of [Thi26, Lemma 2.6] in the form of the paper is equivalent to `ConnectedNoDagger X S T`: `T`
occurs in `S ⊗ X`, and `π_S σ_3` is nonzero on the summand of `S` in `V(T, 4)`. -/
theorem connectedNoDagger_iff {X S T : D} [Simple S] [Simple T] :
    ConnectedNoDagger X S T ↔ (∃ g : T ⟶ S ⊗ X, g ≠ 0) ∧
      ∃ w ∈ summand X S T, summandProj X S T (w ≫ gen X (𝟙_ D) 2 (Fin.last 2)) ≠ 0 := by
  obtain ⟨e, hmem, hmem', hS, hR, hq, hne⟩ := exists_isotypic_whisker X S T
  -- the projection is composition with `e ▷ X`
  have hproj : ∀ v, summandProj X S T v = v ≫ e ▷ X := by
    intro v
    have hv : v = v ≫ e ▷ X + v ≫ (𝟙 _ - e) ▷ X := by
      rw [← Preadditive.comp_add, ← MonoidalPreadditive.add_whiskerRight, add_sub_cancel, id_whiskerRight,
        Category.comp_id]
    conv_lhs => rw [hv]
    rw [map_add, summandProj, Submodule.projection_apply_of_mem_left _ (hmem v),
      Submodule.projection_apply_right _ ⟨_, hmem' v⟩, add_zero]
  set σ := gen X (𝟙_ D) 2 (Fin.last 2)
  constructor
  · rintro ⟨g, p, f, q, h⟩
    refine ⟨⟨g, fun hg => h (by rw [hg, zero_comp, zero_comp])⟩, g ≫ f ▷ X, Submodule.subset_span ⟨g, f, rfl⟩,
      fun h0 => h ?_⟩
    rw [hproj] at h0
    have e1 : (g ≫ f ▷ X) ≫ σ ≫ q ▷ X ≫ p = (((g ≫ f ▷ X) ≫ σ) ≫ e ▷ X) ≫ q ▷ X ≫ p := by
      conv_lhs => rw [← hq q]
      rw [comp_whiskerRight]
      simp only [Category.assoc]
    rw [e1, h0, zero_comp]
  · rintro ⟨-, w, hw, h⟩
    rw [hproj] at h
    obtain ⟨q, hq⟩ := hne _ h
    obtain ⟨p, hp⟩ := TensorCategory.exists_comp_eq_id _ hq
    -- some spanning vector has a nonzero image
    let L : (T ⟶ rp X (𝟙_ D) 4) →ₗ[ℂ] (T ⟶ T) := Linear.rightComp ℂ T (σ ≫ q ▷ X ≫ p)
    have hL : L w ≠ 0 := by
      change w ≫ σ ≫ q ▷ X ≫ p ≠ 0
      have e1 : w ≫ σ ≫ q ▷ X ≫ p = 𝟙 T := by
        rw [← hp]
        simp only [Category.assoc]
      rw [e1]
      exact id_ne_zero T
    by_contra hcon
    apply hL
    have hle : summand X S T ≤ LinearMap.ker L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, f, rfl⟩
      change (g ≫ f ▷ X) ≫ σ ≫ q ▷ X ≫ p = 0
      by_contra h0
      exact hcon ⟨g, p, f, q, h0⟩
    exact hle hw

/-- **Condition (2') of [Thi26, Lemma 2.6].** If `T` occurs in `S ⊗ X` exactly once, with nonzero `g : T → S ⊗ X`,
then `ConnectedNoDagger X S T` holds if and only if `π_S σ_3` is nonzero on `V(S, 3)`. -/
theorem connectedNoDagger_iff_branchProj {X S T : D} [Simple S] [Simple T] {g : T ⟶ S ⊗ X} (hg : g ≠ 0)
    (hN : Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1) [FiniteDimensional ℂ (T ⟶ S ⊗ X)] :
    ConnectedNoDagger X S T ↔
      branchProj X inferInstance hg hN ∘ₗ Linear.rightComp ℂ T (gen X (𝟙_ D) 2 (Fin.last 2)) ∘ₗ
        branchMap X g ≠ 0 := by
  have hp : ∀ v, branchProj X inferInstance hg hN v = 0 ↔ summandProj X S T v = 0 := by
    intro v
    simp only [branchProj, summandProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Submodule.projectionOnto_apply_eq_zero_iff,
      Submodule.projection_apply_eq_zero_iff]
  rw [connectedNoDagger_iff]
  constructor
  · rintro ⟨-, w, hw, h⟩ hL
    rw [summand_eq_range X hN hg] at hw
    obtain ⟨f, rfl⟩ := hw
    apply h
    rw [← hp]
    exact LinearMap.congr_fun hL f
  · intro hL
    obtain ⟨f, hf⟩ : ∃ f, (branchProj X inferInstance hg hN ∘ₗ
        Linear.rightComp ℂ T (gen X (𝟙_ D) 2 (Fin.last 2)) ∘ₗ branchMap X g) f ≠ 0 := by
      by_contra h
      push Not at h
      exact hL (LinearMap.ext h)
    refine ⟨⟨g, hg⟩, branchMap X g f, Submodule.subset_span ⟨g, f, rfl⟩, ?_⟩
    rw [Ne, ← hp]
    exact hf

end Projection

/-! ### Lemma 2.6 -/

section Equivalence

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [Dagger C] [UnitaryMonoidal C] [UnitaryBraided C]
  [RigidCategory C] [IsFusion ℂ C]
  [BraidedCategory D] [RigidCategory D] [IsFusion ℂ D]
  (F : D ⥤ C) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]

/-- **[Thi26, Lemma 2.6 (2)].** Let `F : D ⥤ C` be a `ℂ`-linear braided monoidal equivalence from a braided fusion
category `D` over `ℂ` to a unitary braided fusion category `C`, and let `X` be a self-dual simple object of `D`.
Suppose that every simple object of `D` occurs in `X^{⊗ 3}` and at most once in `S ⊗ X` for every simple object `S`,
and let `𝒮` be a set of simple objects of `D` such that:
1. (1') every `S ∈ 𝒮` satisfies `3 ≤ dim V(S, 3)` and `StartHypothesesNoDagger X S`;
2. (2') for every simple object `T` there is `S ∈ 𝒮` such that `T` occurs in `S ⊗ X`, with nonzero
   `g : T → S ⊗ X`, and `π_S σ_3` is nonzero on `V(S, 3)`, where `π_S` is `branchProj` and `V(S, 3)` is embedded
   into `V(T, 4)` by `f ↦ (f ⊗ id_X) ∘ g`;
3. (3') `FourStrands X`.
Then `F(X)` and the set `F(𝒮)` of the objects `F(S)`, `S ∈ 𝒮`, satisfy the hypotheses of [Thi26, Theorem 1.2]
(`sUnitary_subset_braidClosure`): `F(X)` is simple and self-dual, every simple object occurs in `F(X)^{⊗ 3}` and at
most once in `S ⊗ F(X)` for every simple object `S`, the objects of `F(𝒮)` are simple and satisfy condition (1),
condition (3) holds, and condition (2) holds with `F(𝒮)`. -/
theorem hypotheses_of_equivalence (X : D) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : D, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : D, Simple T → ∃ f : T ⟶ rp X (𝟙_ D) 3, f ≠ 0) (𝒮 : D → Prop)
    (h𝒮simple : ∀ S : D, 𝒮 S → Simple S)
    (h3 : ∀ S : D, 𝒮 S → 3 ≤ Module.finrank ℂ (S ⟶ rp X (𝟙_ D) 3) ∧ StartHypothesesNoDagger X S)
    (hconn : ∀ (T : D) (hT : Simple T), ∃ (S : D) (hS : 𝒮 S) (g : T ⟶ S ⊗ X) (hg : g ≠ 0),
      branchProj X (h𝒮simple S hS) hg (hN S T (h𝒮simple S hS) hT) ∘ₗ
        Linear.rightComp ℂ T (gen X (𝟙_ D) 2 (Fin.last 2)) ∘ₗ branchMap X g ≠ 0)
    (h4 : FourStrands X) :
    Simple (F.obj X) ∧ Nonempty (F.obj X ≅ (F.obj X)ᘁ) ∧
      (∀ S T : C, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ F.obj X) ≤ 1) ∧
      (∀ T : C, Simple T → ∃ f : T ⟶ rp (F.obj X) (𝟙_ C) 3, f ≠ 0) ∧
      (∀ S' : C, (∃ S, 𝒮 S ∧ F.obj S = S') → Simple S') ∧
      (∀ S' : C, (∃ S, 𝒮 S ∧ F.obj S = S') → StartCondition (F.obj X) S') ∧
      FourStrands (F.obj X) ∧
      (∀ T' : C, Simple T' → ∃ S' : C, (∃ S, 𝒮 S ∧ F.obj S = S') ∧ Connected (F.obj X) S' T') := by
  refine hypotheses_of_equivalence_of_connectedNoDagger F X hself hN hocc 𝒮 h𝒮simple h3 (fun T hT => ?_) h4
  obtain ⟨S, hS, g, hg, h⟩ := hconn T hT
  have := h𝒮simple S hS
  exact ⟨S, hS, (connectedNoDagger_iff_branchProj hg (hN S T inferInstance hT)).mpr h⟩

/-- **[Thi26, Lemma 2.6] together with [Thi26, Theorem 1.2].** Under the hypotheses of `hypotheses_of_equivalence`, for
all `n ≥ 4`, the closure `G_{F(X),n}` of the image of the braid group on `n` strands contains all unitary
endomorphisms of `F(X)^{⊗ n}` which act with determinant one on the spaces `V(T, n) = Hom(T, F(X)^{⊗ n})`.
Here, `n = n' + 4`. -/
theorem sUnitary_subset_braidClosure_of_equivalence (X : D) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : D, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : D, Simple T → ∃ f : T ⟶ rp X (𝟙_ D) 3, f ≠ 0) (𝒮 : D → Prop)
    (h𝒮simple : ∀ S : D, 𝒮 S → Simple S)
    (h3 : ∀ S : D, 𝒮 S → 3 ≤ Module.finrank ℂ (S ⟶ rp X (𝟙_ D) 3) ∧ StartHypothesesNoDagger X S)
    (hconn : ∀ (T : D) (hT : Simple T), ∃ (S : D) (hS : 𝒮 S) (g : T ⟶ S ⊗ X) (hg : g ≠ 0),
      branchProj X (h𝒮simple S hS) hg (hN S T (h𝒮simple S hS) hT) ∘ₗ
        Linear.rightComp ℂ T (gen X (𝟙_ D) 2 (Fin.last 2)) ∘ₗ branchMap X g ≠ 0)
    (h4 : FourStrands X) (n : ℕ) :
    SUnitary (rp (F.obj X) (𝟙_ C) (n + 4)) ⊆ braidClosure (F.obj X) n := by
  obtain ⟨hX, hselfC, hNC, hoccC, hsimpleC, h3C, h4C, hconnC⟩ :=
    hypotheses_of_equivalence F X hself hN hocc 𝒮 h𝒮simple h3 hconn h4
  exact sUnitary_subset_braidClosure (F.obj X) hselfC hNC hoccC _ hsimpleC h3C h4C hconnC n

/-- **[Thi26, Lemma 2.6] together with [Thi26, Theorem 1.2], identity component.** Under the hypotheses of
`hypotheses_of_equivalence`, for all `n ≥ 4`, the identity component of `G_{F(X),n}` consists of the unitary
endomorphisms of `F(X)^{⊗ n}` which act with determinant one on all spaces `V(T, n)`. Here, `n = n' + 4`. -/
theorem connectedComponentIn_braidClosure_eq_of_equivalence (X : D) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : D, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : D, Simple T → ∃ f : T ⟶ rp X (𝟙_ D) 3, f ≠ 0) (𝒮 : D → Prop)
    (h𝒮simple : ∀ S : D, 𝒮 S → Simple S)
    (h3 : ∀ S : D, 𝒮 S → 3 ≤ Module.finrank ℂ (S ⟶ rp X (𝟙_ D) 3) ∧ StartHypothesesNoDagger X S)
    (hconn : ∀ (T : D) (hT : Simple T), ∃ (S : D) (hS : 𝒮 S) (g : T ⟶ S ⊗ X) (hg : g ≠ 0),
      branchProj X (h𝒮simple S hS) hg (hN S T (h𝒮simple S hS) hT) ∘ₗ
        Linear.rightComp ℂ T (gen X (𝟙_ D) 2 (Fin.last 2)) ∘ₗ branchMap X g ≠ 0)
    (h4 : FourStrands X) (n : ℕ) :
    connectedComponentIn (braidClosure (F.obj X) n) (𝟙 _) = SUnitary (rp (F.obj X) (𝟙_ C) (n + 4)) := by
  obtain ⟨hX, hselfC, hNC, hoccC, hsimpleC, h3C, h4C, hconnC⟩ :=
    hypotheses_of_equivalence F X hself hN hocc 𝒮 h𝒮simple h3 hconn h4
  exact connectedComponentIn_braidClosure_eq (F.obj X) hselfC hNC hoccC _ hsimpleC h3C h4C hconnC n

end Equivalence

end TensorCategory.BraidingUniversality
