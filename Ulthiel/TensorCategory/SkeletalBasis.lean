/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalData
public import Ulthiel.TensorCategory.Fusion
public import Ulthiel.TensorCategory.SplitMono

/-!
# Skeletal data of a tensor category

A *fusion basis* of a linear monoidal category consists of objects `X_i` with `End(X_i) = K` and
`Hom(X_i, X_j) = 0` for `i ≠ j`, and of morphisms `s_μ : X_c → X_a ⊗ X_b`,
`p_μ : X_a ⊗ X_b → X_c` with `s_μ ≫ p_ν = δ_{μν}` and `∑ p_μ ≫ s_μ = 𝟙` [TY, Section 2]. The
F-matrices of the basis are the coefficients of the associativity constraint on the trees built from
the `s_μ` [Bon07, Eq. (2.6)]. They satisfy the pentagon equation and are invertible. With them,
`Ulthiel.TensorCategory.SkeletalEquivalence` shows that skeletal data computed by
TensorCategories.jl describe a given category. The proofs are our own.

## References

* [Bon07] P. Bonderson, *Non-Abelian anyons and interferometry*, PhD thesis, Caltech, 2007.
* [TY] D. Tambara, S. Yamagami, *Tensor categories with fusion rules of self-duality for finite
  abelian groups*, J. Algebra 209 (1998), 692–707.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TensorCategory

set_option linter.unusedSectionVars false

universe u w v uC

section General

variable (K : Type w) [Field K] {C : Type uC} [Category.{v} C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A fusion basis for objects `X_i` and multiplicities `N a b c`: the objects have scalar
endomorphisms and no morphisms between different labels, and for all labels `a, b` the object
`X_a ⊗ X_b` is decomposed into `N a b c` copies of `X_c` [TY, Section 2]. -/
structure FusionBasis (X : ι → C) (N : ι → ι → ι → ℕ) where
  isScalar : ∀ i, IsScalar K (X i)
  hom_eq_zero : ∀ i j, i ≠ j → ∀ f : X i ⟶ X j, f = 0
  /-- The inclusions `X_c → X_a ⊗ X_b`. -/
  s : ∀ a b c, Fin (N a b c) → (X c ⟶ X a ⊗ X b)
  /-- The projections `X_a ⊗ X_b → X_c`. -/
  p : ∀ a b c, Fin (N a b c) → (X a ⊗ X b ⟶ X c)
  s_p : ∀ a b c (μ ν : Fin (N a b c)), s a b c μ ≫ p a b c ν = if μ = ν then 𝟙 _ else 0
  sum_p_s : ∀ a b, ∑ c, ∑ μ, p a b c μ ≫ s a b c μ = 𝟙 (X a ⊗ X b)

namespace FusionBasis

variable {K} {X : ι → C} {N : ι → ι → ι → ℕ} (B : FusionBasis K X N)

/-! ### Scalars -/

/-- The isomorphism `K ≅ End(X_i)`. -/
def scalEquiv (i : ι) : K ≃ₗ[K] (X i ⟶ X i) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (𝟙 (X i))) (B.isScalar i)

/-- The scalar of an endomorphism of `X_i`. -/
def scal {i : ι} (f : X i ⟶ X i) : K := (B.scalEquiv i).symm f

theorem scal_smul_id {i : ι} (f : X i ⟶ X i) : B.scal f • 𝟙 (X i) = f :=
  (B.scalEquiv i).apply_symm_apply f

theorem scal_of_eq {i : ι} (f : X i ⟶ X i) (c : K) (h : c • 𝟙 (X i) = f) : B.scal f = c := by
  rw [← h]; exact (B.scalEquiv i).symm_apply_apply c

@[simp] theorem scal_smul_one {i : ι} (c : K) : B.scal (c • 𝟙 (X i)) = c :=
  B.scal_of_eq _ c rfl

@[simp] theorem scal_id {i : ι} : B.scal (𝟙 (X i)) = 1 :=
  B.scal_of_eq _ 1 (one_smul _ _)

@[simp] theorem scal_zero {i : ι} : B.scal (0 : X i ⟶ X i) = 0 :=
  map_zero (B.scalEquiv i).symm

@[simp] theorem scal_add {i : ι} (f g : X i ⟶ X i) : B.scal (f + g) = B.scal f + B.scal g :=
  map_add (B.scalEquiv i).symm f g

@[simp] theorem scal_smul {i : ι} (c : K) (f : X i ⟶ X i) : B.scal (c • f) = c * B.scal f :=
  map_smul (B.scalEquiv i).symm c f

@[simp] theorem scal_sum {i : ι} {J : Type*} (t : Finset J) (f : J → (X i ⟶ X i)) :
    B.scal (∑ j ∈ t, f j) = ∑ j ∈ t, B.scal (f j) :=
  map_sum (B.scalEquiv i).symm f t

theorem scal_comp {i : ι} (f g : X i ⟶ X i) : B.scal (f ≫ g) = B.scal f * B.scal g := by
  apply B.scal_of_eq
  conv_rhs => rw [← B.scal_smul_id f, ← B.scal_smul_id g]
  simp [smul_smul, mul_comm]

include B in
/-- A morphism between objects with different labels vanishes. -/
theorem eq_zero_of_ne {i j : ι} (h : i ≠ j) (f : X i ⟶ X j) : f = 0 :=
  B.hom_eq_zero i j h f

/-! ### Expansion in a decomposition -/

section Expand

variable {P : C} {T : ι → Type*} [∀ d, Fintype (T d)] (incl : ∀ d, T d → (X d ⟶ P))
  (proj : ∀ d, T d → (P ⟶ X d))

/-- A morphism `X_d → P` is a combination of the inclusions of a decomposition of `P`. -/
theorem expand (hsum : ∑ d, ∑ t, proj d t ≫ incl d t = 𝟙 P) {d : ι} (φ : X d ⟶ P) :
    φ = ∑ t, B.scal (φ ≫ proj d t) • incl d t := by
  calc φ = φ ≫ 𝟙 P := (Category.comp_id φ).symm
    _ = ∑ d', ∑ t, (φ ≫ proj d' t) ≫ incl d' t := by
        rw [← hsum]; simp only [Preadditive.comp_sum, Category.assoc]
    _ = ∑ t, (φ ≫ proj d t) ≫ incl d t := by
        rw [Finset.sum_eq_single d]
        · intro d' _ hd'
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [B.eq_zero_of_ne (Ne.symm hd') (φ ≫ proj d' t), Limits.zero_comp]
        · simp
    _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        conv_lhs => rw [← B.scal_smul_id (φ ≫ proj d t)]
        simp

/-- The scalar of a composition through a decomposition. -/
theorem scal_comp_eq_sum (hsum : ∑ d, ∑ t, proj d t ≫ incl d t = 𝟙 P) {d : ι}
    (φ : X d ⟶ P) (ψ : P ⟶ X d) :
    B.scal (φ ≫ ψ) = ∑ t, B.scal (φ ≫ proj d t) * B.scal (incl d t ≫ ψ) := by
  conv_lhs => rw [B.expand incl proj hsum φ]
  simp [Preadditive.sum_comp]

/-- A morphism `P → X_d` is a combination of the projections of a decomposition of `P`. -/
theorem expand' (hsum : ∑ d, ∑ t, proj d t ≫ incl d t = 𝟙 P) {d : ι} (ψ : P ⟶ X d) :
    ψ = ∑ t, B.scal (incl d t ≫ ψ) • proj d t := by
  calc ψ = 𝟙 P ≫ ψ := (Category.id_comp ψ).symm
    _ = ∑ d', ∑ t, proj d' t ≫ (incl d' t ≫ ψ) := by
        rw [← hsum]; simp only [Preadditive.sum_comp, Category.assoc]
    _ = ∑ t, proj d t ≫ (incl d t ≫ ψ) := by
        rw [Finset.sum_eq_single d]
        · intro d' _ hd'
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [B.eq_zero_of_ne hd' (incl d' t ≫ ψ), Limits.comp_zero]
        · simp
    _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        conv_lhs => rw [← B.scal_smul_id (incl d t ≫ ψ)]
        simp

end Expand

/-! ### Trees -/

/-- The left tree `X_d → (X_a ⊗ X_b) ⊗ X_c` of a left path. -/
def Ltree (a b c d : ι) (x : LeftPath N a b c d) : X d ⟶ (X a ⊗ X b) ⊗ X c :=
  B.s x.1 c d x.2.2 ≫ (B.s a b x.1 x.2.1 ▷ X c)

/-- The dual left tree `(X_a ⊗ X_b) ⊗ X_c → X_d`. -/
def Lproj (a b c d : ι) (x : LeftPath N a b c d) : (X a ⊗ X b) ⊗ X c ⟶ X d :=
  (B.p a b x.1 x.2.1 ▷ X c) ≫ B.p x.1 c d x.2.2

/-- The right tree `X_d → X_a ⊗ (X_b ⊗ X_c)` of a right path. -/
def Rtree (a b c d : ι) (y : RightPath N a b c d) : X d ⟶ X a ⊗ (X b ⊗ X c) :=
  B.s a y.1 d y.2.2 ≫ (X a ◁ B.s b c y.1 y.2.1)

/-- The dual right tree `X_a ⊗ (X_b ⊗ X_c) → X_d`. -/
def Rproj (a b c d : ι) (y : RightPath N a b c d) : X a ⊗ (X b ⊗ X c) ⟶ X d :=
  (X a ◁ B.p b c y.1 y.2.1) ≫ B.p a y.1 d y.2.2

theorem sum_Lproj_Ltree (a b c : ι) :
    ∑ d, ∑ x, B.Lproj a b c d x ≫ B.Ltree a b c d x = 𝟙 ((X a ⊗ X b) ⊗ X c) := by
  calc ∑ d, ∑ x, B.Lproj a b c d x ≫ B.Ltree a b c d x
      = ∑ e, ∑ α : Fin (N a b e), (B.p a b e α ▷ X c) ≫
          (∑ d, ∑ β : Fin (N e c d), B.p e c d β ≫ B.s e c d β) ≫ (B.s a b e α ▷ X c) := by
        simp only [Lproj, Ltree, Fintype.sum_sigma, Fintype.sum_prod_type, Preadditive.sum_comp,
          Preadditive.comp_sum, Category.assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
    _ = 𝟙 _ := by
        simp only [B.sum_p_s, Category.id_comp, ← comp_whiskerRight]
        simp only [← CategoryTheory.sum_whiskerRight, B.sum_p_s, id_whiskerRight]

theorem sum_Rproj_Rtree (a b c : ι) :
    ∑ d, ∑ y, B.Rproj a b c d y ≫ B.Rtree a b c d y = 𝟙 (X a ⊗ (X b ⊗ X c)) := by
  calc ∑ d, ∑ y, B.Rproj a b c d y ≫ B.Rtree a b c d y
      = ∑ f, ∑ μ : Fin (N b c f), (X a ◁ B.p b c f μ) ≫
          (∑ d, ∑ ν : Fin (N a f d), B.p a f d ν ≫ B.s a f d ν) ≫ (X a ◁ B.s b c f μ) := by
        simp only [Rproj, Rtree, Fintype.sum_sigma, Fintype.sum_prod_type, Preadditive.sum_comp,
          Preadditive.comp_sum, Category.assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
    _ = 𝟙 _ := by
        simp only [B.sum_p_s, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp]
        simp only [← CategoryTheory.whiskerLeft_sum, B.sum_p_s, whiskerLeft_id]

/-- The inclusion of `X_c` into `X_a ⊗ X_b` followed by a projection to another label vanishes. -/
theorem s_p_of_ne {a b c c' : ι} (h : c ≠ c') (μ : Fin (N a b c)) (ν : Fin (N a b c')) :
    B.s a b c μ ≫ B.p a b c' ν = 0 :=
  B.eq_zero_of_ne h _

theorem Ltree_Lproj (a b c d : ι) (x x' : LeftPath N a b c d) :
    B.Ltree a b c d x ≫ B.Lproj a b c d x' = if x = x' then 𝟙 _ else 0 := by
  obtain ⟨e, α, β⟩ := x
  obtain ⟨e', α', β'⟩ := x'
  have h1 : B.Ltree a b c d ⟨e, α, β⟩ ≫ B.Lproj a b c d ⟨e', α', β'⟩ =
      B.s e c d β ≫ ((B.s a b e α ≫ B.p a b e' α') ▷ X c) ≫ B.p e' c d β' := by
    simp [Ltree, Lproj, comp_whiskerRight]
  rw [h1]
  by_cases he : e = e'
  · subst he
    rw [B.s_p]
    by_cases hα : α = α'
    · subst hα
      simp only [ite_true, id_whiskerRight, Category.id_comp, B.s_p]
      by_cases hβ : β = β' <;> simp [hβ]
    · have : (⟨e, α, β⟩ : LeftPath N a b c d) ≠ ⟨e, α', β'⟩ := by
        intro h; apply hα; simp_all
      simp [hα, this]
  · have : (⟨e, α, β⟩ : LeftPath N a b c d) ≠ ⟨e', α', β'⟩ := by
      intro h; exact he (congrArg Sigma.fst h)
    rw [B.s_p_of_ne he]
    simp [this]

theorem Rtree_Rproj (a b c d : ι) (y y' : RightPath N a b c d) :
    B.Rtree a b c d y ≫ B.Rproj a b c d y' = if y = y' then 𝟙 _ else 0 := by
  obtain ⟨f, μ, ν⟩ := y
  obtain ⟨f', μ', ν'⟩ := y'
  have h1 : B.Rtree a b c d ⟨f, μ, ν⟩ ≫ B.Rproj a b c d ⟨f', μ', ν'⟩ =
      B.s a f d ν ≫ (X a ◁ (B.s b c f μ ≫ B.p b c f' μ')) ≫ B.p a f' d ν' := by
    simp [Rtree, Rproj]
  rw [h1]
  by_cases hf : f = f'
  · subst hf
    rw [B.s_p]
    by_cases hμ : μ = μ'
    · subst hμ
      simp only [ite_true, whiskerLeft_id, Category.id_comp, B.s_p]
      by_cases hν : ν = ν' <;> simp [hν]
    · have : (⟨f, μ, ν⟩ : RightPath N a b c d) ≠ ⟨f, μ', ν'⟩ := by
        intro h; apply hμ; simp_all
      simp [hμ, this]
  · have : (⟨f, μ, ν⟩ : RightPath N a b c d) ≠ ⟨f', μ', ν'⟩ := by
      intro h; exact hf (congrArg Sigma.fst h)
    rw [B.s_p_of_ne hf]
    simp [this]

/-! ### The skeletal data -/

/-- The F-matrix entry for a left path `x` and a right path `y`: the scalar of
`Ltree x ≫ α ≫ Rproj y` [Bon07, Eq. (2.6)]. -/
def Fmat (a b c d : ι) : Matrix (LeftPath N a b c d) (RightPath N a b c d) K :=
  fun x y => B.scal (B.Ltree a b c d x ≫ (α_ (X a) (X b) (X c)).hom ≫ B.Rproj a b c d y)

/-- The skeletal data of a fusion basis, with unit label `o`. -/
abbrev data (o : ι) : SkeletalData K ι where
  unit := o
  N := N
  F := B.Fmat

theorem Fmat_mk (a b c d e f : ι) (α : Fin (N a b e)) (β : Fin (N e c d))
    (μ : Fin (N b c f)) (ν : Fin (N a f d)) :
    B.Fmat a b c d ⟨e, α, β⟩ ⟨f, μ, ν⟩ =
      B.scal (B.s e c d β ≫ (B.s a b e α ▷ X c) ≫ (α_ (X a) (X b) (X c)).hom ≫
        (X a ◁ B.p b c f μ) ≫ B.p a f d ν) := by
  simp only [Fmat, Ltree, Rproj, Category.assoc]

/-- The associativity constraint on a left tree, expanded in right trees. -/
theorem Ltree_assoc (a b c d : ι) (x : LeftPath N a b c d) :
    B.Ltree a b c d x ≫ (α_ (X a) (X b) (X c)).hom =
      ∑ y, B.Fmat a b c d x y • B.Rtree a b c d y := by
  conv_lhs => rw [B.expand (T := fun d => RightPath N a b c d) (B.Rtree a b c) (B.Rproj a b c)
    (B.sum_Rproj_Rtree a b c)
    (B.Ltree a b c d x ≫ (α_ (X a) (X b) (X c)).hom)]
  simp only [Category.assoc]
  rfl

/-! ### The pentagon equation -/

section Pentagon

variable (a b c d e f g k l : ι) (α : Fin (N a b f)) (β : Fin (N f c g))
  (γ : Fin (N g d e)) (ν : Fin (N c d l)) (μ : Fin (N b l k)) (κ : Fin (N a k e))

/-- The tree `(((ab)_f c)_g d)_e`. -/
def T1 : X e ⟶ ((X a ⊗ X b) ⊗ X c) ⊗ X d :=
  B.s g d e γ ≫ (B.s f c g β ▷ X d) ≫ ((B.s a b f α ▷ X c) ▷ X d)

/-- The dual of the tree `(a (b (cd)_l)_k)_e`. -/
def Q1 : X a ⊗ (X b ⊗ (X c ⊗ X d)) ⟶ X e :=
  (X a ◁ (X b ◁ B.p c d l ν)) ≫ (X a ◁ B.p b l k μ) ≫ B.p a k e κ

/-- The right-hand side of Mac Lane's pentagon, between the two trees. -/
theorem scal_pentagon_two :
    B.scal (B.T1 a b c d e f g α β γ ≫ (α_ (X a ⊗ X b) (X c) (X d)).hom ≫
        (α_ (X a) (X b) (X c ⊗ X d)).hom ≫ B.Q1 a b c d e k l ν μ κ) =
      ∑ δ : Fin (N f l e), B.Fmat f c d e ⟨g, β, γ⟩ ⟨l, ν, δ⟩ *
        B.Fmat a b l e ⟨f, α, δ⟩ ⟨k, μ, κ⟩ := by
  have h1 : B.T1 a b c d e f g α β γ ≫ (α_ (X a ⊗ X b) (X c) (X d)).hom =
      (B.Ltree f c d e ⟨g, β, γ⟩ ≫ (α_ (X f) (X c) (X d)).hom) ≫
        (B.s a b f α ▷ (X c ⊗ X d)) := by
    simp only [T1, Ltree, Category.assoc]
    rw [associator_naturality_left]
  have h2 (y : RightPath N f c d e) :
      B.Rtree f c d e y ≫ (B.s a b f α ▷ (X c ⊗ X d)) ≫
        (α_ (X a) (X b) (X c ⊗ X d)).hom ≫ B.Q1 a b c d e k l ν μ κ =
      B.s f y.1 e y.2.2 ≫ (B.s a b f α ▷ X y.1) ≫ (α_ (X a) (X b) (X y.1)).hom ≫
        (X a ◁ (X b ◁ (B.s c d y.1 y.2.1 ≫ B.p c d l ν))) ≫ (X a ◁ B.p b l k μ) ≫
          B.p a k e κ := by
    simp only [Rtree, Q1, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc, associator_naturality_right_assoc]
  rw [← Category.assoc (B.T1 a b c d e f g α β γ), h1, Category.assoc,
    B.scal_comp_eq_sum (T := fun d' => RightPath N f c d d') (B.Rtree f c d) (B.Rproj f c d)
      (B.sum_Rproj_Rtree f c d)]
  simp only [h2, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single ν]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [B.s_p, ite_eq_left rfl, B.Fmat_mk, B.Fmat_mk]
      simp only [whiskerLeft_id, Category.id_comp, Ltree, Rproj, Category.assoc]
    · intro ν' _ hν'
      refine Finset.sum_eq_zero fun δ _ => ?_
      rw [B.s_p, ite_eq_right hν']
      simp
    · simp
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun ν' _ => Finset.sum_eq_zero fun δ _ => ?_
    rw [B.s_p_of_ne hl']
    simp
  · simp

/-- The left-hand side of Mac Lane's pentagon, between the two trees. -/
theorem scal_pentagon_three :
    B.scal (B.T1 a b c d e f g α β γ ≫ ((α_ (X a) (X b) (X c)).hom ▷ X d) ≫
        (α_ (X a) (X b ⊗ X c) (X d)).hom ≫ (X a ◁ (α_ (X b) (X c) (X d)).hom) ≫
          B.Q1 a b c d e k l ν μ κ) =
      ∑ h, ∑ ψ : Fin (N b c h), ∑ σ : Fin (N a h g), ∑ ρ : Fin (N h d k),
        B.Fmat a b c g ⟨f, α, β⟩ ⟨h, ψ, σ⟩ * B.Fmat a h d e ⟨g, σ, γ⟩ ⟨k, ρ, κ⟩ *
          B.Fmat b c d k ⟨h, ψ, ρ⟩ ⟨l, ν, μ⟩ := by
  -- The inner piece `X_{k'} → X_k`.
  let inner (h : ι) (ψ : Fin (N b c h)) (k' : ι) (ρ : Fin (N h d k')) : X k' ⟶ X k :=
    B.s h d k' ρ ≫ (B.s b c h ψ ▷ X d) ≫ (α_ (X b) (X c) (X d)).hom ≫
      (X b ◁ B.p c d l ν) ≫ B.p b l k μ
  have hin (h : ι) (ψ : Fin (N b c h)) (ρ : Fin (N h d k)) :
      inner h ψ k ρ = B.Fmat b c d k ⟨h, ψ, ρ⟩ ⟨l, ν, μ⟩ • 𝟙 (X k) := by
    rw [B.Fmat_mk, B.scal_smul_id]
  have s1 {W : C} (t : (X a ⊗ (X b ⊗ X c)) ⊗ X d ⟶ W) :
      B.T1 a b c d e f g α β γ ≫ ((α_ (X a) (X b) (X c)).hom ▷ X d) ≫ t =
        B.s g d e γ ≫ ((B.Ltree a b c g ⟨f, α, β⟩ ≫ (α_ (X a) (X b) (X c)).hom) ▷ X d) ≫
          t := by
    simp only [T1, Ltree, comp_whiskerRight, Category.assoc]
  have s2 (y : RightPath N a b c g) {W : C} (t : X a ⊗ ((X b ⊗ X c) ⊗ X d) ⟶ W) :
      B.s g d e γ ≫ (B.Rtree a b c g y ▷ X d) ≫
          (α_ (X a) (X b ⊗ X c) (X d)).hom ≫ t =
        (B.Ltree a y.1 d e ⟨g, y.2.2, γ⟩ ≫ (α_ (X a) (X y.1) (X d)).hom) ≫
          (X a ◁ (B.s b c y.1 y.2.1 ▷ X d)) ≫ t := by
    simp only [Rtree, Ltree, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc]
  have s3 (h : ι) (ψ : Fin (N b c h)) (z : RightPath N a h d e) :
      B.Rtree a h d e z ≫ (X a ◁ (B.s b c h ψ ▷ X d)) ≫
          (X a ◁ (α_ (X b) (X c) (X d)).hom) ≫ B.Q1 a b c d e k l ν μ κ =
        B.s a z.1 e z.2.2 ≫ (X a ◁ inner h ψ z.1 z.2.1) ≫ B.p a k e κ := by
    simp only [Rtree, Q1, inner, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  have s4 (h : ι) (ψ : Fin (N b c h)) (σ : Fin (N a h g)) :
      B.scal (B.s g d e γ ≫ (B.Rtree a b c g ⟨h, ψ, σ⟩ ▷ X d) ≫
          (α_ (X a) (X b ⊗ X c) (X d)).hom ≫
            (X a ◁ (α_ (X b) (X c) (X d)).hom) ≫ B.Q1 a b c d e k l ν μ κ) =
        ∑ ρ : Fin (N h d k), B.Fmat a h d e ⟨g, σ, γ⟩ ⟨k, ρ, κ⟩ *
          B.Fmat b c d k ⟨h, ψ, ρ⟩ ⟨l, ν, μ⟩ := by
    rw [s2 ⟨h, ψ, σ⟩, B.scal_comp_eq_sum (T := fun d' => RightPath N a h d d') (B.Rtree a h d)
      (B.Rproj a h d) (B.sum_Rproj_Rtree a h d)]
    simp only [s3, Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_eq_single κ]
      · rw [hin, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
          Linear.comp_smul, Category.id_comp, B.s_p, ite_eq_left rfl, B.scal_smul, B.scal_id,
          mul_one, B.Fmat_mk, B.Fmat_mk]
        simp only [Ltree, Rproj, Category.assoc, mul_comm]
      · intro κ' _ hκ'
        rw [hin, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
          Linear.comp_smul, Category.id_comp, B.s_p, ite_eq_right hκ']
        simp
      · simp
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun κ' _ => ?_
      rw [show inner h ψ k' ρ = 0 from B.eq_zero_of_ne hk' _]
      simp
    · simp
  rw [s1, B.Ltree_assoc]
  simp only [CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    B.scal_sum, B.scal_smul, Fintype.sum_sigma, Fintype.sum_prod_type, s4, Finset.mul_sum,
    mul_assoc]

/-- The F-matrices of a fusion basis satisfy the pentagon equation. -/
theorem data_pentagon (o : ι) : (B.data o).Pentagon := by
  intro a b c d e f g k l α β γ ν μ κ
  have h2 := B.scal_pentagon_two a b c d e f g k l α β γ ν μ κ
  have h3 := B.scal_pentagon_three a b c d e f g k l α β γ ν μ κ
  rw [MonoidalCategory.pentagon_assoc] at h3
  exact h2.symm.trans h3

end Pentagon

/-! ### Invertibility -/

/-- The inverse F-matrix: the coefficients of the inverse associativity constraint. -/
def Gmat (a b c d : ι) : Matrix (RightPath N a b c d) (LeftPath N a b c d) K :=
  fun y x => B.scal (B.Rtree a b c d y ≫ (α_ (X a) (X b) (X c)).inv ≫ B.Lproj a b c d x)

theorem Fmat_mul_Gmat (a b c d : ι) : B.Fmat a b c d * B.Gmat a b c d = 1 := by
  ext x x'
  have h := B.scal_comp_eq_sum (T := fun d' => RightPath N a b c d') (B.Rtree a b c)
    (B.Rproj a b c) (B.sum_Rproj_Rtree a b c) (B.Ltree a b c d x ≫ (α_ (X a) (X b) (X c)).hom)
    ((α_ (X a) (X b) (X c)).inv ≫ B.Lproj a b c d x')
  simp only [Category.assoc, Iso.hom_inv_id_assoc, B.Ltree_Lproj] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc _ = B.scal (if x = x' then 𝟙 (X d) else 0) := h.symm
    _ = _ := by split_ifs <;> simp

theorem Gmat_mul_Fmat (a b c d : ι) : B.Gmat a b c d * B.Fmat a b c d = 1 := by
  ext y y'
  have h := B.scal_comp_eq_sum (T := fun d' => LeftPath N a b c d') (B.Ltree a b c)
    (B.Lproj a b c) (B.sum_Lproj_Ltree a b c) (B.Rtree a b c d y ≫ (α_ (X a) (X b) (X c)).inv)
    ((α_ (X a) (X b) (X c)).hom ≫ B.Rproj a b c d y')
  simp only [Category.assoc, Iso.inv_hom_id_assoc, B.Rtree_Rproj] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc _ = B.scal (if y = y' then 𝟙 (X d) else 0) := h.symm
    _ = _ := by split_ifs <;> simp

/-- The F-matrices of a fusion basis are invertible. -/
theorem data_FInvertible (o : ι) : (B.data o).FInvertible :=
  fun a b c d => ⟨B.Gmat a b c d, B.Fmat_mul_Gmat a b c d, B.Gmat_mul_Fmat a b c d⟩

/-! ### Multiplicities -/

include B in
/-- The inclusions `s_μ` form a basis of `Hom(X_c, X_a ⊗ X_b)`, so the multiplicities are
determined by the objects. -/
theorem N_eq_finrank (a b c : ι) : N a b c = Module.finrank K (X c ⟶ X a ⊗ X b) := by
  have hli : LinearIndependent K (B.s a b c) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ν
    have := congrArg (· ≫ B.p a b c ν) hg
    simp only [Preadditive.sum_comp, Linear.smul_comp, B.s_p, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Limits.zero_comp] at this
    simpa using congrArg B.scal this
  have hsp : ⊤ ≤ Submodule.span K (Set.range (B.s a b c)) := by
    intro φ _
    rw [B.expand (T := fun d => Fin (N a b d)) (B.s a b) (B.p a b) (B.sum_p_s a b) φ]
    exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

/-! ### Change of basis -/

section Matrices

variable {n : ℕ} (U W : Matrix (Fin n) (Fin n) K)

include B in
theorem sum_smul_comp_sum_smul {Y Z T : C} (hUW : U * W = 1) (P : Fin n → (Y ⟶ Z))
    (S : Fin n → (Z ⟶ T)) :
    ∑ μ', (∑ μ, W μ' μ • P μ) ≫ (∑ ν, U ν μ' • S ν) = ∑ μ, P μ ≫ S μ := by
  calc ∑ μ', (∑ μ, W μ' μ • P μ) ≫ (∑ ν, U ν μ' • S ν)
      = ∑ μ', ∑ ν, ∑ μ, (U ν μ' * W μ' μ) • (P μ ≫ S ν) := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
          Linear.comp_smul, Finset.smul_sum, smul_smul]
    _ = ∑ ν, ∑ μ, ∑ μ', (U ν μ' * W μ' μ) • (P μ ≫ S ν) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    _ = ∑ ν, ∑ μ, (U * W) ν μ • (P μ ≫ S ν) := by
        simp only [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ μ, P μ ≫ S μ := by
        simp [hUW, Matrix.one_apply]

include B in
theorem sum_smul_comp_sum_smul' {Y Z : C} (hWU : W * U = 1) (S : Fin n → (Y ⟶ Z))
    (P : Fin n → (Z ⟶ Y)) (hSP : ∀ μ ν, S μ ≫ P ν = if μ = ν then 𝟙 Y else 0) (μ ν : Fin n) :
    (∑ μ₁, U μ₁ μ • S μ₁) ≫ (∑ ν₁, W ν ν₁ • P ν₁) = if μ = ν then 𝟙 Y else 0 := by
  have h := congrFun (congrFun hWU ν) μ
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
    hSP, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    smul_smul, ← Finset.sum_smul]
  simp only [h]
  by_cases hμν : μ = ν
  · subst hμν; simp
  · simp [hμν, Ne.symm hμν]

end Matrices

/-- The fusion basis obtained by the change of basis `u`: the new inclusions are
`s'_μ' = ∑_μ u(μ, μ') s_μ` and the new projections `p'_μ' = ∑_μ u⁻¹(μ', μ) p_μ`. -/
def rebase (u : Gauge K N) : FusionBasis K X N where
  isScalar := B.isScalar
  hom_eq_zero := B.hom_eq_zero
  s a b c μ' := ∑ μ, (u a b c : Matrix _ _ K) μ μ' • B.s a b c μ
  p a b c μ' := ∑ μ, (((u a b c)⁻¹ : GL _ K) : Matrix _ _ K) μ' μ • B.p a b c μ
  s_p a b c μ ν := B.sum_smul_comp_sum_smul' _ _ (Units.inv_mul (u a b c)) _ _ (B.s_p a b c) μ ν
  sum_p_s a b := by
    rw [← B.sum_p_s a b]
    exact Finset.sum_congr rfl fun c _ =>
      B.sum_smul_comp_sum_smul _ _ (Units.mul_inv (u a b c)) _ _

@[simp] theorem rebase_scal (u : Gauge K N) {i : ι} (f : X i ⟶ X i) :
    (B.rebase u).scal f = B.scal f := rfl

/-- Changing the basis changes the F-matrices by the gauge transformation. -/
theorem rebase_Fmat (u : Gauge K N) : (B.rebase u).Fmat = gaugeF u B.Fmat := by
  funext a b c d x y
  obtain ⟨e, α', β'⟩ := x
  obtain ⟨f, μ', ν'⟩ := y
  rw [Fmat_mk, rebase_scal]
  simp only [gaugeF, B.Fmat_mk, rebase, CategoryTheory.sum_whiskerRight,
    CategoryTheory.whiskerLeft_sum, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, smul_smul, B.scal_sum, B.scal_smul]

/-- Gauge transformations of the skeletal data of a fusion basis are the skeletal data of the
changed bases. -/
theorem data_gauge (o : ι) (u : Gauge K N) : (B.data o).gauge u = (B.rebase u).data o := by
  simp only [SkeletalData.gauge, data, rebase_Fmat]

/-! ### Comparison of two fusion bases -/

theorem ext' {B₁ B₂ : FusionBasis K X N} (hs : B₁.s = B₂.s) (hp : B₁.p = B₂.p) : B₁ = B₂ := by
  cases B₁; cases B₂; cases hs; cases hp; rfl

section Compare

variable (B' : FusionBasis K X N)

/-- The matrices of the change of basis from `B` to `B'`. -/
def changeMat (a b c : ι) : Matrix (Fin (N a b c)) (Fin (N a b c)) K :=
  fun μ μ' => B.scal (B'.s a b c μ' ≫ B.p a b c μ)

/-- The matrices of the inverse change of basis. -/
def changeMatInv (a b c : ι) : Matrix (Fin (N a b c)) (Fin (N a b c)) K :=
  fun μ' μ => B.scal (B.s a b c μ ≫ B'.p a b c μ')

theorem changeMatInv_mul (a b c : ι) : B.changeMatInv B' a b c * B.changeMat B' a b c = 1 := by
  ext μ' μ''
  have h := B.scal_comp_eq_sum (T := fun d => Fin (N a b d)) (B.s a b) (B.p a b) (B.sum_p_s a b)
    (B'.s a b c μ'') (B'.p a b c μ')
  rw [B'.s_p] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc ∑ μ, B.changeMatInv B' a b c μ' μ * B.changeMat B' a b c μ μ''
      = B.scal (if μ'' = μ' then 𝟙 (X c) else 0) := by
        rw [h]; exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
    _ = _ := by
        by_cases hμ : μ' = μ''
        · subst hμ; simp
        · simp [hμ, Ne.symm hμ]

/-- The change of basis from `B` to `B'` as a gauge transformation. -/
def change : Gauge K N := fun a b c =>
  ⟨B.changeMat B' a b c, B.changeMatInv B' a b c,
    mul_eq_one_comm.mp (B.changeMatInv_mul B' a b c), B.changeMatInv_mul B' a b c⟩

/-- Every fusion basis for the same objects is obtained from `B` by a change of basis. -/
theorem rebase_change : B.rebase (B.change B') = B' := by
  refine ext' ?_ ?_
  · funext a b c μ'
    exact (B.expand (T := fun d => Fin (N a b d)) (B.s a b) (B.p a b) (B.sum_p_s a b)
      (B'.s a b c μ')).symm
  · funext a b c μ'
    exact (B.expand' (T := fun d => Fin (N a b d)) (B.s a b) (B.p a b) (B.sum_p_s a b)
      (B'.p a b c μ')).symm

/-- The F-matrices of two fusion bases for the same objects differ by a gauge transformation. -/
theorem Fmat_eq_gaugeF : B'.Fmat = gaugeF (B.change B') B.Fmat := by
  rw [← B.rebase_Fmat, B.rebase_change]

end Compare

/-! ### Renaming the labels -/

section Reindex

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι)

/-- The fusion basis with the labels renamed along a bijection `σ : ι' ≃ ι`. -/
def reindex : FusionBasis K (fun i => X (σ i)) (fun a b c => N (σ a) (σ b) (σ c)) where
  isScalar i := B.isScalar (σ i)
  hom_eq_zero i j h := B.hom_eq_zero (σ i) (σ j) (σ.injective.ne h)
  s a b c := B.s (σ a) (σ b) (σ c)
  p a b c := B.p (σ a) (σ b) (σ c)
  s_p a b c := B.s_p (σ a) (σ b) (σ c)
  sum_p_s a b := by
    rw [← B.sum_p_s (σ a) (σ b)]
    exact Equiv.sum_comp σ fun c => ∑ μ, B.p (σ a) (σ b) c μ ≫ B.s (σ a) (σ b) c μ

/-- Renaming the labels of a fusion basis renames the labels of its skeletal data. -/
theorem reindex_data (o : ι) : (B.reindex σ).data (σ.symm o) = (B.data o).relabel σ := rfl

end Reindex

/-! ### Transport along isomorphisms -/

section Transport

variable {Y : ι → C} (φ : ∀ i, X i ≅ Y i)

/-- The fusion basis for isomorphic objects. -/
def transport : FusionBasis K Y N where
  isScalar i := (B.isScalar i).of_iso (φ i)
  hom_eq_zero i j hij f := by
    have h := B.hom_eq_zero i j hij ((φ i).hom ≫ f ≫ (φ j).inv)
    simpa using congrArg (fun g => (φ i).inv ≫ g ≫ (φ j).hom) h
  s a b c μ := (φ c).inv ≫ B.s a b c μ ≫ ((φ a).hom ⊗ₘ (φ b).hom)
  p a b c μ := ((φ a).inv ⊗ₘ (φ b).inv) ≫ B.p a b c μ ≫ (φ c).hom
  s_p a b c μ ν := by
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, tensorHom_id,
      id_whiskerRight, Category.id_comp]
    rw [← Category.assoc (B.s a b c μ), B.s_p]
    split_ifs <;> simp
  sum_p_s a b := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp [B.sum_p_s, tensorHom_comp_tensorHom]

theorem transport_scal {i : ι} (f : Y i ⟶ Y i) :
    (B.transport φ).scal f = B.scal ((φ i).hom ≫ f ≫ (φ i).inv) := by
  apply (B.transport φ).scal_of_eq
  have h := B.scal_smul_id ((φ i).hom ≫ f ≫ (φ i).inv)
  calc B.scal ((φ i).hom ≫ f ≫ (φ i).inv) • 𝟙 (Y i)
      = (φ i).inv ≫ (B.scal ((φ i).hom ≫ f ≫ (φ i).inv) • 𝟙 (X i)) ≫ (φ i).hom := by simp
    _ = f := by rw [h]; simp

/-- Transport along isomorphisms does not change the F-matrices. -/
theorem transport_Fmat : (B.transport φ).Fmat = B.Fmat := by
  funext a b c d x y
  obtain ⟨e, α, β⟩ := x
  obtain ⟨f, μ, ν⟩ := y
  rw [Fmat_mk, Fmat_mk, transport_scal]
  congr 1
  simp only [transport, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 : ((φ e).hom ⊗ₘ (φ c).hom) ≫
      (((φ e).inv ≫ B.s a b e α ≫ ((φ a).hom ⊗ₘ (φ b).hom)) ▷ Y c) =
      (B.s a b e α ▷ X c) ≫ (((φ a).hom ⊗ₘ (φ b).hom) ⊗ₘ (φ c).hom) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have h2 : ((φ a).hom ⊗ₘ ((φ b).hom ⊗ₘ (φ c).hom)) ≫
      (Y a ◁ (((φ b).inv ⊗ₘ (φ c).inv) ≫ B.p b c f μ ≫ (φ f).hom)) ≫
        ((φ a).inv ⊗ₘ (φ f).inv) = X a ◁ B.p b c f μ := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [tensorHom_comp_tensorHom_assoc]
  rw [reassoc_of% h1, associator_naturality_assoc, reassoc_of% h2]

end Transport

/-- Fusion bases for isomorphic objects have the same multiplicities, and their skeletal data are
gauge equivalent. -/
theorem gaugeEquivalent_of_iso {Y : ι → C} {N' : ι → ι → ι → ℕ} (B' : FusionBasis K Y N')
    (φ : ∀ i, X i ≅ Y i) (o : ι) : (B.data o).GaugeEquivalent (B'.data o) := by
  have hN : N = N' := by
    funext a b c
    rw [B.N_eq_finrank, B'.N_eq_finrank]
    exact (Linear.homCongr K (φ c) (tensorIso (φ a) (φ b))).finrank_eq
  subst hN
  refine ⟨rfl, (B.transport φ).change B', rfl, ?_⟩
  change gaugeF _ B.Fmat = B'.Fmat
  rw [(B.transport φ).Fmat_eq_gaugeF B', transport_Fmat]

/-! ### Image under a monoidal functor -/

section Map

variable {C' : Type*} [Category C'] [Preadditive C'] [Linear K C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear K C'] {F : C ⥤ C'} [F.Monoidal] [F.Additive]
  [F.Linear K] (hF : F.FullyFaithful)

open Functor.LaxMonoidal Functor.OplaxMonoidal

include hF in
/-- A fully faithful linear functor preserves scalar objects. -/
theorem _root_.TensorCategory.IsScalar.map {Y : C} (h : IsScalar K Y) : IsScalar K (F.obj Y) := by
  have : (fun a : K => a • 𝟙 (F.obj Y)) = F.map ∘ fun a : K => a • 𝟙 Y := by
    funext a
    simp
  rw [IsScalar, this]
  exact Function.Bijective.comp (hF.map_bijective Y Y) h

/-- The image of a fusion basis under a fully faithful linear monoidal functor. -/
def image : FusionBasis K (fun i => F.obj (X i)) N where
  isScalar i := (B.isScalar i).map hF
  hom_eq_zero i j hij f := by
    rw [← hF.map_preimage f, B.hom_eq_zero i j hij (hF.preimage f), F.map_zero]
  s a b c μ := F.map (B.s a b c μ) ≫ δ F (X a) (X b)
  p a b c ν := Functor.LaxMonoidal.μ F (X a) (X b) ≫ F.map (B.p a b c ν)
  s_p a b c μ ν := by
    rw [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp, B.s_p]
    split_ifs <;> simp
  sum_p_s a b := by
    simp only [Category.assoc, ← Functor.map_comp_assoc]
    simp only [← Preadditive.sum_comp, ← Preadditive.comp_sum, ← F.map_sum, B.sum_p_s,
      F.map_id, Category.id_comp, Functor.Monoidal.μ_δ]

theorem image_scal {i : ι} (f : X i ⟶ X i) : (B.image hF).scal (F.map f) = B.scal f := by
  apply (B.image hF).scal_of_eq
  conv_rhs => rw [← B.scal_smul_id f]
  simp

/-- A fully faithful linear monoidal functor does not change the F-matrices. -/
theorem image_Fmat : (B.image hF).Fmat = B.Fmat := by
  funext a b c d x y
  rw [Fmat, Fmat, ← B.image_scal hF]
  congr 1
  simp only [image, Ltree, Rproj, Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, whiskerLeft_comp]

end Map

/-! ### Normalization at the unit -/

section Unit

variable {o : ι} (ε : X o ≅ 𝟙_ C)

/-- The isomorphism `X_b ≅ X_1 ⊗ X_b` given by the left unit constraint. -/
def luIso (b : ι) : X b ≅ X o ⊗ X b := (λ_ (X b)).symm ≪≫ whiskerRightIso ε.symm (X b)

/-- The isomorphism `X_a ≅ X_a ⊗ X_1` given by the right unit constraint. -/
def ruIso (a : ι) : X a ≅ X a ⊗ X o := (ρ_ (X a)).symm ≪≫ whiskerLeftIso (X a) ε.symm

/-- A fusion basis is normalized at the unit if the inclusions `X_b → X_1 ⊗ X_b` and
`X_a → X_a ⊗ X_1` are the unit constraints [Bon07, pp. 13, 15]. -/
structure IsNormalized : Prop where
  s_left : ∀ b (μ : Fin (N o b b)), B.s o b b μ = (luIso ε b).hom
  s_right : ∀ a (μ : Fin (N a o a)), B.s a o a μ = (ruIso ε a).hom

include B in
theorem finrank_hom_X (b c : ι) : Module.finrank K (X c ⟶ X b) = if c = b then 1 else 0 := by
  by_cases h : c = b
  · subst h
    rw [ite_eq_left rfl, ← (B.scalEquiv c).finrank_eq, Module.finrank_self]
  · have : Subsingleton (X c ⟶ X b) :=
      ⟨fun f g => by rw [B.eq_zero_of_ne h f, B.eq_zero_of_ne h g]⟩
    rw [ite_eq_right h, Module.finrank_zero_of_subsingleton]

include B ε in
theorem N_left (b c : ι) : N o b c = if b = c then 1 else 0 := by
  rw [B.N_eq_finrank, ← (Linear.homCongr K (Iso.refl (X c)) (luIso ε b)).finrank_eq,
    B.finrank_hom_X]
  by_cases h : b = c
  · simp [h]
  · simp [h, Ne.symm h]

include B ε in
theorem N_right (a c : ι) : N a o c = if a = c then 1 else 0 := by
  rw [B.N_eq_finrank, ← (Linear.homCongr K (Iso.refl (X c)) (ruIso ε a)).finrank_eq,
    B.finrank_hom_X]
  by_cases h : a = c
  · simp [h]
  · simp [h, Ne.symm h]

include B ε in
theorem eq_of_left {b c : ι} (μ : Fin (N o b c)) : c = b := by
  by_contra h
  have h1 := μ.isLt
  have h2 := B.N_left ε b c
  rw [ite_eq_right (Ne.symm h)] at h2
  omega

include B ε in
theorem eq_of_right {a c : ι} (μ : Fin (N a o c)) : c = a := by
  by_contra h
  have h1 := μ.isLt
  have h2 := B.N_right ε a c
  rw [ite_eq_right (Ne.symm h)] at h2
  omega

variable {B ε}

theorem IsNormalized.p_left (hB : B.IsNormalized ε) (b : ι) (μ : Fin (N o b b)) :
    B.p o b b μ = (luIso ε b).inv := by
  have h := B.s_p o b b μ μ
  rw [ite_eq_left rfl, hB.s_left] at h
  calc B.p o b b μ = (luIso ε b).inv ≫ (luIso ε b).hom ≫ B.p o b b μ := by simp
    _ = _ := by rw [h, Category.comp_id]

theorem IsNormalized.p_right (hB : B.IsNormalized ε) (a : ι) (μ : Fin (N a o a)) :
    B.p a o a μ = (ruIso ε a).inv := by
  have h := B.s_p a o a μ μ
  rw [ite_eq_left rfl, hB.s_right] at h
  calc B.p a o a μ = (ruIso ε a).inv ≫ (ruIso ε a).hom ≫ B.p a o a μ := by simp
    _ = _ := by rw [h, Category.comp_id]

open Classical in
theorem IsNormalized.Fmat_left (hB : B.IsNormalized ε) (b c d : ι) (x : LeftPath N o b c d)
    (y : RightPath N o b c d) : B.Fmat o b c d x y = if HEq x.2.2 y.2.1 then 1 else 0 := by
  obtain ⟨e, α, β⟩ := x
  obtain ⟨f, μ, ν⟩ := y
  obtain rfl := B.eq_of_left ε α
  obtain rfl := B.eq_of_left ε ν
  rw [Fmat_mk, hB.s_left, hB.p_left]
  have h1 {W : C} (t : X o ⊗ (X e ⊗ X c) ⟶ W) :
      (α_ (𝟙_ C) (X e) (X c)).inv ≫ (ε.inv ▷ X e ▷ X c) ≫ (α_ (X o) (X e) (X c)).hom ≫ t =
        (ε.inv ▷ (X e ⊗ X c)) ≫ t := by
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc]
  simp only [luIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerRightIso_inv, comp_whiskerRight, leftUnitor_inv_whiskerRight,
    Category.assoc, h1]
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, leftUnitor_inv_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    leftUnitor_naturality, Iso.inv_hom_id_assoc, B.s_p]
  split_ifs with h h' <;> simp_all

open Classical in
theorem IsNormalized.Fmat_middle (hB : B.IsNormalized ε) (a c d : ι) (x : LeftPath N a o c d)
    (y : RightPath N a o c d) : B.Fmat a o c d x y = if HEq x.2.2 y.2.2 then 1 else 0 := by
  obtain ⟨e, α, β⟩ := x
  obtain ⟨f, μ, ν⟩ := y
  obtain rfl := B.eq_of_right ε α
  obtain rfl := B.eq_of_left ε μ
  rw [Fmat_mk, hB.s_right, hB.p_left]
  simp only [ruIso, luIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerRightIso_inv, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [triangle_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, B.s_p]
  split_ifs with h h' <;> simp_all

open Classical in
theorem IsNormalized.Fmat_right (hB : B.IsNormalized ε) (a b d : ι) (x : LeftPath N a b o d)
    (y : RightPath N a b o d) : B.Fmat a b o d x y = if HEq x.2.1 y.2.2 then 1 else 0 := by
  obtain ⟨e, α, β⟩ := x
  obtain ⟨f, μ, ν⟩ := y
  obtain rfl := B.eq_of_right ε β
  obtain rfl := B.eq_of_right ε μ
  rw [Fmat_mk, hB.s_right, hB.p_right]
  simp only [ruIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  rw [whiskerLeft_rightUnitor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, B.s_p]
  split_ifs with h h' <;> simp_all

variable (B ε) in
/-- The skeletal data of a normalized fusion basis are normalized at the unit. -/
theorem IsNormalized.data_unitNormalized (hB : B.IsNormalized ε) : (B.data o).UnitNormalized where
  N_unit_left := B.N_left ε
  N_unit_right := B.N_right ε
  F_left := hB.Fmat_left
  F_middle := hB.Fmat_middle
  F_right := hB.Fmat_right

/-! #### Renaming the labels and changing the basis -/

/-- Renaming the labels keeps a basis normalized. -/
theorem IsNormalized.reindex (hB : B.IsNormalized ε) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (σ : ι' ≃ ι) {o' : ι'} (h : σ o' = o) :
    (B.reindex σ).IsNormalized (eqToIso (congrArg X h) ≪≫ ε) := by
  subst h
  constructor
  · intro b μ
    simp only [FusionBasis.reindex, hB.s_left, luIso, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, Iso.trans_inv, eqToIso.inv, eqToHom_refl, Category.comp_id]
  · intro a μ
    simp only [FusionBasis.reindex, hB.s_right, ruIso, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, Iso.trans_inv, eqToIso.inv, eqToHom_refl, Category.comp_id]

variable (ε) in
/-- The isomorphism `ε` scaled by `t⁻¹`. -/
def scaleIso (t : Kˣ) : X o ≅ 𝟙_ C where
  hom := ((t⁻¹ : Kˣ) : K) • ε.hom
  inv := (t : K) • ε.inv
  hom_inv_id := by simp [smul_smul]
  inv_hom_id := by simp [smul_smul]

/-- A change of basis that is the same scalar `t` on all spaces `Hom(X_b, X_1 ⊗ X_b)` and
`Hom(X_a, X_a ⊗ X_1)` keeps a basis normalized, for `ε` scaled by `t⁻¹`. -/
theorem IsNormalized.rebase (hB : B.IsNormalized ε) (u : Gauge K N) (t : Kˣ)
    (hl : ∀ b μ, (u o b b : Matrix (Fin (N o b b)) (Fin (N o b b)) K) μ μ = t)
    (hr : ∀ a μ, (u a o a : Matrix (Fin (N a o a)) (Fin (N a o a)) K) μ μ = t) :
    (B.rebase u).IsNormalized (scaleIso ε t) := by
  constructor
  · intro b μ
    have : Subsingleton (Fin (N o b b)) := by
      rw [Fin.subsingleton_iff_le_one, B.N_left ε, ite_eq_left rfl]
    simp only [FusionBasis.rebase, Fintype.sum_subsingleton _ μ, hl, hB.s_left, luIso, scaleIso,
      Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul]
  · intro a μ
    have : Subsingleton (Fin (N a o a)) := by
      rw [Fin.subsingleton_iff_le_one, B.N_right ε, ite_eq_left rfl]
    simp only [FusionBasis.rebase, Fintype.sum_subsingleton _ μ, hr, hB.s_right, ruIso, scaleIso,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]

/-! #### Existence of normalized bases -/

variable (B ε)

include B in
theorem id_ne_zero' (i : ι) : 𝟙 (X i) ≠ 0 := by
  intro h
  have := (B.isScalar i).1 (a₁ := (1 : K)) (a₂ := 0) (by simp [h])
  exact one_ne_zero this

theorem s_ne_zero (a b c : ι) (μ : Fin (N a b c)) : B.s a b c μ ≠ 0 := by
  intro h
  have := B.s_p a b c μ μ
  rw [h, ite_eq_left rfl, Limits.zero_comp] at this
  exact B.id_ne_zero' c this.symm

/-- Rescaling the inclusions by units and the projections by their inverses. -/
def rescale (t : ∀ a b c, Fin (N a b c) → Kˣ) : FusionBasis K X N where
  isScalar := B.isScalar
  hom_eq_zero := B.hom_eq_zero
  s a b c μ := (t a b c μ : K) • B.s a b c μ
  p a b c μ := (↑(t a b c μ)⁻¹ : K) • B.p a b c μ
  s_p a b c μ ν := by
    rw [Linear.smul_comp, Linear.comp_smul, B.s_p, smul_smul]
    split_ifs with h
    · subst h; simp
    · simp
  sum_p_s a b := by
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul]
    exact B.sum_p_s a b

@[simp] theorem rescale_scal (t : ∀ a b c, Fin (N a b c) → Kˣ) {i : ι} (f : X i ⟶ X i) :
    (B.rescale t).scal f = B.scal f := rfl

/-- The scalars by which the inclusions at the unit differ from the unit constraints. -/
def normScal (a b c : ι) (μ : Fin (N a b c)) : K :=
  if h : a = o ∧ b = c then
    B.scal (B.s a b c μ ≫ (eqToHom (congrArg X h.1) ▷ X b) ≫ (luIso ε b).inv ≫
      eqToHom (congrArg X h.2))
  else if h : b = o ∧ a = c then
    B.scal (B.s a b c μ ≫ (X a ◁ eqToHom (congrArg X h.1)) ≫ (ruIso ε a).inv ≫
      eqToHom (congrArg X h.2))
  else 1

theorem scal_ne_zero_of_iso {c c' : ι} (h : c' = c) {Q : C} (f : X c ⟶ Q) (hf : f ≠ 0)
    (g : Q ≅ X c') : B.scal (f ≫ g.hom ≫ eqToHom (congrArg X h)) ≠ 0 := by
  subst h
  intro h0
  apply hf
  have h1 := B.scal_smul_id (f ≫ g.hom ≫ eqToHom rfl)
  rw [h0, zero_smul, eqToHom_refl, Category.comp_id] at h1
  simpa using congrArg (· ≫ g.inv) h1.symm

theorem normScal_ne_zero (a b c : ι) (μ : Fin (N a b c)) : B.normScal ε a b c μ ≠ 0 := by
  unfold normScal
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1
    simpa using B.scal_ne_zero_of_iso rfl (B.s a b b μ) (B.s_ne_zero a b b μ) (luIso ε b).symm
  · obtain ⟨rfl, rfl⟩ := h2
    simpa using B.scal_ne_zero_of_iso rfl (B.s a b a μ) (B.s_ne_zero a b a μ) (ruIso ε a).symm
  · exact one_ne_zero

/-- The fusion basis normalized at the unit. -/
def normalize : FusionBasis K X N :=
  B.rescale fun a b c μ => (Units.mk0 (B.normScal ε a b c μ) (B.normScal_ne_zero ε a b c μ))⁻¹

theorem luIso_hom_eq_ruIso_hom : (luIso ε o).hom = (ruIso ε o).hom := by
  rw [← cancel_epi ε.inv]
  simp only [luIso, ruIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc, whisker_exchange,
    unitors_inv_equal]

theorem eq_smul_of_scal {Q : C} {c : ι} (f : X c ⟶ Q) (g : Q ≅ X c) :
    f = B.scal (f ≫ g.hom) • g.inv := by
  calc f = (f ≫ g.hom) ≫ g.inv := by simp
    _ = (B.scal (f ≫ g.hom) • 𝟙 (X c)) ≫ g.inv := by rw [B.scal_smul_id]
    _ = _ := by simp

include B in
theorem inv_smul_eq {Q : C} {c : ι} (f : X c ⟶ Q) (g : Q ≅ X c) (h : B.scal (f ≫ g.hom) ≠ 0) :
    (B.scal (f ≫ g.hom))⁻¹ • f = g.inv := by
  set c := B.scal (f ≫ g.hom) with hc
  have hf : f = c • g.inv := B.eq_smul_of_scal f g
  rw [hf, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem normalize_isNormalized : (B.normalize ε).IsNormalized ε where
  s_left b μ := by
    change (↑(Units.mk0 (B.normScal ε o b b μ) _)⁻¹ : K) • B.s o b b μ = _
    have hn : B.normScal ε o b b μ = B.scal (B.s o b b μ ≫ (luIso ε b).inv) := by
      simp [normScal]
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, hn]
    exact (B.inv_smul_eq _ (luIso ε b).symm (by simpa [← hn] using B.normScal_ne_zero ε o b b μ))
  s_right a μ := by
    change (↑(Units.mk0 (B.normScal ε a o a μ) _)⁻¹ : K) • B.s a o a μ = _
    by_cases ha : a = o
    · subst ha
      have hn : B.normScal ε a a a μ = B.scal (B.s a a a μ ≫ (luIso ε a).inv) := by
        simp [normScal]
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, hn, ← luIso_hom_eq_ruIso_hom]
      exact (B.inv_smul_eq _ (luIso ε a).symm
        (by simpa [← hn] using B.normScal_ne_zero ε a a a μ))
    · have hn : B.normScal ε a o a μ = B.scal (B.s a o a μ ≫ (ruIso ε a).inv) := by
        simp [normScal, ha]
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, hn]
      exact (B.inv_smul_eq _ (ruIso ε a).symm (by simpa [← hn] using B.normScal_ne_zero ε a o a μ))

end Unit

end FusionBasis

end General

/-! ### Existence -/

section Existence

open SimpleClass

variable (K : Type w) [Field K] (C : Type uC) [Category.{v} C] [Abelian C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [IsSemisimple C] [HasFinitelyManySimples C] [IsSplit K C]

/-- The multiplicities of the chosen decompositions of the tensor products of the
representatives of the simple objects. -/
abbrev simpleMult (a b c : SimpleClass C) : ℕ := Fintype.card ((Decomp.choose (a.rep ⊗ b.rep)).ι c)

/-- A fusion basis of a split semisimple category with finitely many simple objects, indexed by
the isomorphism classes of simple objects. -/
def FusionBasis.ofSimpleClasses :
    FusionBasis K (fun i : SimpleClass C => i.rep) (simpleMult C) where
  isScalar i := IsSplit.isScalar i.rep
  hom_eq_zero i j hij f := by
    by_contra hf
    have := isIso_of_hom_simple hf
    exact hij ((SimpleClass.eq_iff i j).mpr ⟨asIso f⟩)
  s a b c μ := (Decomp.choose (a.rep ⊗ b.rep)).v c ((Fintype.equivFin _).symm μ)
  p a b c μ := (Decomp.choose (a.rep ⊗ b.rep)).u c ((Fintype.equivFin _).symm μ)
  s_p a b c μ ν := by
    rw [(Decomp.choose _).v_u]
    simp only [Equiv.apply_eq_iff_eq]
  sum_p_s a b := by
    rw [← (Decomp.choose (a.rep ⊗ b.rep)).sum_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Fintype.sum_equiv (Fintype.equivFin _).symm _ _ (fun _ => rfl)

variable [Simple (𝟙_ C)]

/-- Skeletal data of a split semisimple category with simple unit and finitely many simple objects:
the data of the fusion basis `FusionBasis.ofSimpleClasses`, normalized at the unit. -/
def skeletalData : SkeletalData K (SimpleClass C) :=
  ((FusionBasis.ofSimpleClasses K C).normalize (repIso (𝟙_ C))).data (mk (𝟙_ C))

/-- The skeletal data of a split semisimple category with simple unit and finitely many simple
objects satisfy the pentagon equation, have invertible F-matrices and are normalized at the unit
[TY, Section 2], [Bon07, Eqs. (2.6), (2.9)]. -/
theorem skeletalData_spec :
    (skeletalData K C).Pentagon ∧ (skeletalData K C).FInvertible ∧
      (skeletalData K C).UnitNormalized :=
  ⟨FusionBasis.data_pentagon _ _, FusionBasis.data_FInvertible _ _,
    (FusionBasis.normalize_isNormalized _ _).data_unitNormalized⟩

end Existence

end TensorCategory
