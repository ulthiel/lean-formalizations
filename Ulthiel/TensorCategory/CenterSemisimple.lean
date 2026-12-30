/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.CenterRigid
public import Ulthiel.TensorCategory.PartialTrace
public import Ulthiel.TensorCategory.PivotalFusion
public import Ulthiel.TensorCategory.SplitMono

/-!
# Semisimplicity of the center

Let `C` be a pivotal fusion category over a field `k` with `dim(C) ≠ 0`. We show that the
Drinfeld center `Center C` is semisimple, has finite-dimensional morphism spaces and a simple unit
object [BV, Corollary 2.3]. This is the part of [MT, Theorem 2.1] that needs `dim(C) ≠ 0`.
TensorCategories.jl uses the averaging operator `average` below to compute morphisms of the center
(`central_projection`).

Every monomorphism `ι : K ⟶ Z` of central objects has a left inverse in `C`, since `C` is
semisimple. It is averaged to a morphism of central objects. For a morphism `f : X ⟶ Y` between
central objects `(X, γ)` and `(Y, δ)` set
```
E(f) = dim(C)⁻¹ ∑ᵢ dim(Xᵢ*) ptr_{Xᵢ}(γ_{Xᵢ} ∘ (id ⊗ f) ∘ δ_{Xᵢ}⁻¹),
```
the sum over the simple objects up to isomorphism, see `average`. The weight `dim(Xᵢ*)` is the right
dimension of `Xᵢ`. Since the partial trace of `id_{Xᵢ}` is `dim(Xᵢ)` and
`dim(C) = ∑ᵢ dim(Xᵢ) dim(Xᵢ*)`, we get `E(id) = id`, and
`E(g ≫ f) = g ≫ E(f)` for morphisms `g` of central objects. The main point is that `E(f)`
commutes with the half-braidings, see `average_comm`. Both sides of this equation are sums of
morphisms of the form `sandwich` and are compared in `sum_sandwich_eq`: one side is decomposed
along `U ⊗ Xⱼ ≅ ⨁ Xᵢ`, and Frobenius reciprocity moves each summand to the other side. The
resulting families of morphisms are dual up to the factor `dim(Xᵢ*)/dim(Xⱼ*)`, computed with traces
in `frobB_comp_frobA`. This factor matches the weights, so no sphericality is needed.

## Main results

* `TensorCategory.Center.sum_sandwich_eq`: the sliding lemma.
* `TensorCategory.Center.average_comm`: the average of a morphism is a morphism of the center.
* `TensorCategory.Center.isSemisimple_center`: the center is semisimple.
* `TensorCategory.Center.finiteDimensional_hom`, `TensorCategory.Center.simple_unit_center`.

## Comparison with the literature

[BV, Corollary 2.3] proves semisimplicity for pivotal fusion categories over any field with Hopf
monads and a Maschke criterion. We use a direct averaging argument instead. [MT, Lemma 4.5] state an
averaging operator for pivotal `C` with weights `dim(Xᵢ)`. Unless `C` is spherical, this is not
correct: the weights have to be the right dimensions `dim(Xᵢ*)`. In both versions each summand,
applied to the identity of a central object, is `dim(Xᵢ)` times the identity. Hence, with the
weights `dim(Xᵢ)`, `E(id) = id` fails for the pivotal structure on `Vec_{ℤ/3}` with dimensions `1, ζ, ζ²` (`ζ` a primitive third root of unity):
then `∑ᵢ dim(Xᵢ)² = 1 + ζ² + ζ⁴ = 0`, while `dim(C) = 3`. The right dimensions agree with the
weights `dim_R(Xᵢ)` of [MT, Equation (4.4)] and with [BV, Section 2]. That the center has only
finitely many simple objects is not shown here.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCategory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [-instance] hasRightDualUnit

section Sandwich

variable {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (f : X ⟶ Y)

/-- A half-braiding at `A` followed by an evaluation `A ⊗ B ⟶ 𝟙` can be rewritten with the
half-braiding at `B`. -/
theorem halfBraiding_inv_comp_evaluation {A B : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    (δ.β A).inv ▷ B ⊗≫ Y ◁ e = 𝟙 _ ⊗≫ A ◁ (δ.β B).hom ⊗≫ e ▷ Y ⊗≫ 𝟙 _ := by
  have hn := δ.naturality e
  rw [δ.monoidal, halfBraiding_unit] at hn
  calc
    _ = 𝟙 _ ⊗≫ (δ.β A).inv ▷ B ⊗≫ (Y ◁ e ≫ (ρ_ Y).hom ≫ (λ_ Y).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((δ.β A).inv ≫ (δ.β A).hom) ▷ B ⊗≫ A ◁ (δ.β B).hom ⊗≫ e ▷ Y ⊗≫ 𝟙 _ := by
      rw [hn]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- The morphism `X ⊗ U ⟶ U ⊗ Y` obtained by passing `f` through a loop `P ⊗ M` attached to `U`
by `a` and `b`. -/
def sandwich {U : C} (P M : C) (a : U ⟶ P ⊗ M) (b : P ⊗ M ⟶ U) : X ⊗ U ⟶ U ⊗ Y :=
  X ◁ a ⊗≫ (γ.β P).hom ▷ M ⊗≫ P ◁ f ▷ M ⊗≫ P ◁ (δ.β M).hom ⊗≫ b ▷ Y

/-- `sandwich` is dinatural in the first loop variable. -/
theorem sandwich_dinat_left {U P P' M : C} (a : U ⟶ P ⊗ M) (b : P' ⊗ M ⟶ U) (φ : P ⟶ P') :
    sandwich γ δ f P' M (a ≫ φ ▷ M) b = sandwich γ δ f P M a (φ ▷ M ≫ b) := by
  unfold sandwich
  calc
    _ = X ◁ a ⊗≫ (X ◁ φ ≫ (γ.β P').hom) ▷ M ⊗≫ P' ◁ f ▷ M ⊗≫ P' ◁ (δ.β M).hom ⊗≫ b ▷ Y := by
      monoidal
    _ = X ◁ a ⊗≫ (γ.β P).hom ▷ M ⊗≫ (φ ▷ (X ⊗ M) ≫ P' ◁ (f ▷ M)) ⊗≫ P' ◁ (δ.β M).hom ⊗≫
          b ▷ Y := by rw [HalfBraiding.naturality]; monoidal
    _ = X ◁ a ⊗≫ (γ.β P).hom ▷ M ⊗≫ P ◁ (f ▷ M) ⊗≫ (φ ▷ (Y ⊗ M) ≫ P' ◁ (δ.β M).hom) ⊗≫
          b ▷ Y := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [comp_whiskerRight]; monoidal

/-- `sandwich` is dinatural in the second loop variable. -/
theorem sandwich_dinat_right {U P M M' : C} (a : U ⟶ P ⊗ M) (b : P ⊗ M' ⟶ U) (ψ : M ⟶ M') :
    sandwich γ δ f P M' (a ≫ P ◁ ψ) b = sandwich γ δ f P M a (P ◁ ψ ≫ b) := by
  unfold sandwich
  calc
    _ = X ◁ a ⊗≫ ((X ⊗ P) ◁ ψ ≫ (γ.β P).hom ▷ M') ⊗≫ P ◁ f ▷ M' ⊗≫ P ◁ (δ.β M').hom ⊗≫
          b ▷ Y := by monoidal
    _ = X ◁ a ⊗≫ (γ.β P).hom ▷ M ⊗≫ ((P ⊗ X) ◁ ψ ≫ (P ◁ f) ▷ M') ⊗≫ P ◁ (δ.β M').hom ⊗≫
          b ▷ Y := by rw [whisker_exchange]; monoidal
    _ = X ◁ a ⊗≫ (γ.β P).hom ▷ M ⊗≫ P ◁ f ▷ M ⊗≫ P ◁ (Y ◁ ψ ≫ (δ.β M').hom) ⊗≫
          b ▷ Y := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [HalfBraiding.naturality]; simp only [MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight]; monoidal

/-- `sandwich` is linear in `b`. -/
theorem sandwich_eq_comp {U : C} (P M : C) (a : U ⟶ P ⊗ M) (b : P ⊗ M ⟶ U) :
    sandwich γ δ f P M a b =
      (X ◁ a ⊗≫ (γ.β P).hom ▷ M ⊗≫ P ◁ f ▷ M ⊗≫ P ◁ (δ.β M).hom ⊗≫ 𝟙 _ :
        X ⊗ U ⟶ (P ⊗ M) ⊗ Y) ≫ b ▷ Y := by
  unfold sandwich; monoidal

/-- `sandwich` is additive in `b`. -/
theorem sandwich_sum [Preadditive C] [MonoidalPreadditive C] {U : C} (P M : C) (a : U ⟶ P ⊗ M)
    {ι : Type*} (s : Finset ι) (b : ι → (P ⊗ M ⟶ U)) :
    sandwich γ δ f P M a (∑ j ∈ s, b j) = ∑ j ∈ s, sandwich γ δ f P M a (b j) := by
  simp only [sandwich_eq_comp, CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]

/-- `sandwich` is homogeneous in `b`. -/
theorem sandwich_smul {R : Type*} [Semiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
    [MonoidalLinear R C] {U : C} (P M : C) (a : U ⟶ P ⊗ M) (r : R) (b : P ⊗ M ⟶ U) :
    sandwich γ δ f P M a (r • b) = r • sandwich γ δ f P M a b := by
  simp only [sandwich_eq_comp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

end Sandwich

section Loop

variable [RightRigidCategory C] [PivotalCategory C]
variable {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (f : X ⟶ Y)

/-- The coevaluation of `A`, attached to `U` on the right. -/
def cupL (A U : C) : U ⟶ A ⊗ (Aᘁ ⊗ U) := 𝟙 _ ⊗≫ η_ A Aᘁ ▷ U ⊗≫ 𝟙 _

/-- The pivotal evaluation of `A`, attached to `U` on the right. -/
def capL (A U : C) : A ⊗ (Aᘁ ⊗ U) ⟶ U := 𝟙 _ ⊗≫ pev A ▷ U ⊗≫ 𝟙 _

/-- The coevaluation of `A`, attached to `U` on the left. -/
def cupR (A U : C) : U ⟶ (U ⊗ A) ⊗ Aᘁ := 𝟙 _ ⊗≫ U ◁ η_ A Aᘁ ⊗≫ 𝟙 _

/-- The pivotal evaluation of `A`, attached to `U` on the left. -/
def capR (A U : C) : (U ⊗ A) ⊗ Aᘁ ⟶ U := 𝟙 _ ⊗≫ U ◁ pev A ⊗≫ 𝟙 _

/-- The partial trace over `A` of `f`, conjugated by the half-braidings at `A`. -/
def loop (A : C) : X ⟶ Y := ptr ((γ.β A).hom ≫ A ◁ f ≫ (δ.β A).inv)

/-- The loop of `f`, followed by the half-braiding of `Y`, as a sandwich. -/
theorem loop_whiskerRight_comp (A U : C) :
    loop γ δ f A ▷ U ≫ (δ.β U).hom =
      sandwich γ δ f A (Aᘁ ⊗ U) (cupL A U) (capL A U) := by
  have hn := δ.naturality (pev A ▷ U ≫ (λ_ U).hom)
  rw [δ.monoidal, δ.monoidal] at hn
  unfold loop sandwich cupL capL
  rw [ptr_eq, δ.monoidal (Aᘁ) U]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ η_ A Aᘁ) ▷ U ⊗≫ ((γ.β A).hom ▷ Aᘁ) ▷ U ⊗≫ ((A ◁ f) ▷ Aᘁ) ▷ U ⊗≫
          ((δ.β A).inv ▷ Aᘁ) ▷ U ⊗≫ (Y ◁ (pev A ▷ U ≫ (λ_ U).hom) ≫ (δ.β U).hom) ⊗≫ 𝟙 _ := by
      simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ A Aᘁ) ▷ U ⊗≫ ((γ.β A).hom ▷ Aᘁ) ▷ U ⊗≫ ((A ◁ f) ▷ Aᘁ) ▷ U ⊗≫
          (((δ.β A).inv ≫ (δ.β A).hom) ▷ Aᘁ) ▷ U ⊗≫ (A ◁ (δ.β Aᘁ).hom) ▷ U ⊗≫
            (A ⊗ Aᘁ) ◁ (δ.β U).hom ⊗≫ (pev A ▷ U) ▷ Y ⊗≫ 𝟙 _ := by
      rw [hn]; simp only [comp_whiskerRight]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- The half-braiding of `X`, followed by the loop of `f`, as a sandwich. -/
theorem halfBraiding_comp_whiskerLeft_loop (A U : C) :
    (γ.β U).hom ≫ U ◁ loop γ δ f A =
      sandwich γ δ f (U ⊗ A) Aᘁ (cupR A U) (capR A U) := by
  have he := halfBraiding_inv_comp_evaluation δ (pev A)
  unfold loop sandwich cupR capR
  rw [ptr_eq, γ.monoidal]
  calc
    _ = 𝟙 _ ⊗≫ ((γ.β U).hom ▷ 𝟙_ C ≫ (U ⊗ X) ◁ η_ A Aᘁ) ⊗≫ U ◁ ((γ.β A).hom ▷ Aᘁ) ⊗≫
          U ◁ ((A ◁ f) ▷ Aᘁ) ⊗≫ U ◁ ((δ.β A).inv ▷ Aᘁ ⊗≫ Y ◁ pev A) ⊗≫ 𝟙 _ := by
      simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ U) ◁ η_ A Aᘁ ≫ (γ.β U).hom ▷ (A ⊗ Aᘁ)) ⊗≫ U ◁ ((γ.β A).hom ▷ Aᘁ) ⊗≫
          U ◁ ((A ◁ f) ▷ Aᘁ) ⊗≫ U ◁ (𝟙 _ ⊗≫ A ◁ (δ.β Aᘁ).hom ⊗≫ pev A ▷ Y ⊗≫ 𝟙 _) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, he]
    _ = _ := by monoidal

/-! ### Frobenius reciprocity for sandwiches -/

/-- Moving the left strand of `a : U ⟶ A ⊗ M` to the other side. -/
def frobA (A : C) {U M : C} (a : U ⟶ A ⊗ M) : Aᘁ ⊗ U ⟶ M :=
  𝟙 _ ⊗≫ Aᘁ ◁ a ⊗≫ ε_ A Aᘁ ▷ M ⊗≫ 𝟙 _

/-- Moving the left strand of `b : A ⊗ M ⟶ U` to the other side. -/
def frobB (A : C) {U M : C} (b : A ⊗ M ⟶ U) : M ⟶ Aᘁ ⊗ U :=
  𝟙 _ ⊗≫ pcoev A ▷ M ⊗≫ Aᘁ ◁ b ⊗≫ 𝟙 _

omit [PivotalCategory C] in
/-- `frobA` is inverse to attaching the coevaluation. -/
theorem cupL_frobA (A : C) {U M : C} (a : U ⟶ A ⊗ M) : cupL A U ≫ A ◁ frobA A a = a := by
  unfold cupL frobA
  calc
    _ = 𝟙 _ ⊗≫ (η_ A Aᘁ ▷ U ≫ (A ⊗ Aᘁ) ◁ a) ⊗≫ A ◁ (ε_ A Aᘁ ▷ M) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ a ⊗≫ (η_ A Aᘁ ▷ A ⊗≫ A ◁ ε_ A Aᘁ) ▷ M ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = a := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- `frobB` is inverse to attaching the pivotal evaluation. -/
theorem frobB_capL (A : C) {U M : C} (b : A ⊗ M ⟶ U) : A ◁ frobB A b ≫ capL A U = b := by
  unfold capL frobB
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (pcoev A ▷ M) ⊗≫ ((A ⊗ Aᘁ) ◁ b ≫ pev A ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ pcoev A ⊗≫ pev A ▷ A) ▷ M ⊗≫ b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = b := by rw [pev_pcoev]; monoidal

/-- Every morphism into `A* ⊗ U` is in the image of `frobB`. -/
theorem frobB_whiskerLeft_comp_capL (A : C) {U M : C} (h : M ⟶ Aᘁ ⊗ U) :
    frobB A (A ◁ h ≫ capL A U) = h := by
  unfold capL frobB
  calc
    _ = 𝟙 _ ⊗≫ (pcoev A ▷ M ≫ (Aᘁ ⊗ A) ◁ h) ⊗≫ Aᘁ ◁ (pev A ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ h ⊗≫ (pcoev A ▷ Aᘁ ⊗≫ Aᘁ ◁ pev A) ▷ U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = h := by rw [pcoev_pev]; monoidal

/-- Frobenius reciprocity on the right. -/
theorem eq_whiskerRight_comp_capR (A T : C) {U : C} (b : A ⊗ Tᘁ ⟶ U) :
    b = (𝟙 _ ⊗≫ A ◁ pcoev T ⊗≫ b ▷ T ⊗≫ 𝟙 _ : A ⟶ U ⊗ T) ▷ Tᘁ ≫ capR T U := by
  unfold capR
  symm
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (pcoev T ▷ Tᘁ) ⊗≫ (b ▷ (T ⊗ Tᘁ) ≫ U ◁ pev T) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (pcoev T ▷ Tᘁ ⊗≫ Tᘁ ◁ pev T) ⊗≫ b ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = b := by rw [pcoev_pev]; monoidal

/-- A sandwich over `A ⊗ M` with `A` on the left is a sandwich over `A ⊗ (A* ⊗ U)`. -/
theorem sandwich_frob (A : C) {U M : C} (a : U ⟶ A ⊗ M) (b : A ⊗ M ⟶ U) :
    sandwich γ δ f A M a b =
      sandwich γ δ f A (Aᘁ ⊗ U) (cupL A U) (A ◁ (frobA A a ≫ frobB A b) ≫ capL A U) := by
  conv_lhs => rw [← cupL_frobA A a, ← frobB_capL A b]
  rw [sandwich_dinat_right, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Loop

section Trace

variable [RightRigidCategory C] [PivotalCategory C]

/-- The trace of the composite of the two Frobenius transforms is a trace over `A`. -/
theorem leftTrace_frobB_comp_frobA (A T U : C) (u : U ⊗ T ⟶ A) (v : A ⟶ U ⊗ T) :
    leftTrace (frobB A (v ▷ Tᘁ ≫ capR T U) ≫ frobA A (cupR T U ≫ u ▷ Tᘁ)) =
      leftTrace (pcoev A ≫ Aᘁ ◁ (v ≫ u) ≫ ε_ A Aᘁ) := by
  set Q : (Aᘁ ⊗ U) ⊗ T ⟶ (Aᘁ ⊗ U) ⊗ T :=
    (𝟙 _ ⊗≫ Aᘁ ◁ u ⊗≫ ε_ A Aᘁ : (Aᘁ ⊗ U) ⊗ T ⟶ 𝟙_ C) ≫ (pcoev A ⊗≫ Aᘁ ◁ v ⊗≫ 𝟙 _)
  have hQ : frobA A (cupR T U ≫ u ▷ Tᘁ) ≫ frobB A (v ▷ Tᘁ ≫ capR T U) = ptr Q := by
    rw [ptr_eq]; simp only [Q, frobA, frobB, cupR, capR]; monoidal
  rw [leftTrace_comp, hQ, ← leftTrace_eq_leftTrace_ptr, leftTrace_comp]
  congr 1
  simp only [MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- The right dimension in terms of the pivotal coevaluation. -/
theorem rightDim_eq_pcoev_comp (A : C) : rightDim C A = pcoev A ≫ ε_ A Aᘁ := by
  simp [rightDim, rightTrace, rqtrace, pcoev]

/-- `frobB` is linear. -/
theorem frobB_eq_comp (A : C) {U M : C} (b : A ⊗ M ⟶ U) :
    frobB A b = ((λ_ M).inv ≫ pcoev A ▷ M ≫ (α_ _ _ _).hom) ≫ Aᘁ ◁ b := by
  unfold frobB; monoidal

end Trace

section Fusion

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C] [IsFusion k C]

include k

/-- The trace of an endomorphism of `𝟙` is the endomorphism itself. -/
theorem leftTrace_unit (g : 𝟙_ C ⟶ 𝟙_ C) : leftTrace g = g := by
  rw [← toScalar_smul k g, leftTrace_smul, ← leftDim, leftDim_unit k]

variable {k}

/-- The composite of the two Frobenius transforms is scalar, with the scalar given by
dimensions. -/
theorem frobB_comp_frobA (A T U : C) [Simple A] [Simple T]
    (u : U ⊗ T ⟶ A) (v : A ⟶ U ⊗ T) (c : k) (hc : v ≫ u = c • 𝟙 A) :
    frobB A (v ▷ Tᘁ ≫ capR T U) ≫ frobA A (cupR T U ≫ u ▷ Tᘁ) =
      (c * dim k C Aᘁ / dim k C Tᘁ) • 𝟙 _ := by
  obtain ⟨x, hx⟩ := (IsSplit.isScalar (k := k) (C := C) Tᘁ).2
    (frobB A (v ▷ Tᘁ ≫ capR T U) ≫ frobA A (cupR T U ≫ u ▷ Tᘁ))
  rw [← hx]
  congr 1
  have h1 := leftTrace_frobB_comp_frobA A T U u v
  rw [← hx, hc, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, leftTrace_smul, leftTrace_smul, leftTrace_unit k,
    ← rightDim_eq_pcoev_comp, ← leftDim] at h1
  have hT : leftDim C Tᘁ = dim k C Tᘁ • 𝟙 _ := by rw [dim, toScalar_smul]
  have hA : rightDim C A = dim k C Aᘁ • 𝟙 _ := by
    rw [rightDim_eq_leftDim_dual_of_isFusion k, dim, toScalar_smul]
  rw [hT, hA, smul_smul, smul_smul] at h1
  have h2 : x * dim k C Tᘁ = c * dim k C Aᘁ := (unitEquiv k).injective h1
  rw [eq_div_iff (dim_ne_zero k Tᘁ), h2]

variable {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (f : X ⟶ Y)

/-- The sliding lemma: the loop `∑ dim(X_i*) X_i` can be slid across a strand `U`. -/
theorem sum_sandwich_eq (U : C) :
    ∑ T : SimpleClass C, dim k C T.repᘁ •
        sandwich γ δ f (U ⊗ T.rep) T.repᘁ (cupR T.rep U) (capR T.rep U) =
      ∑ i : SimpleClass C, dim k C i.repᘁ •
        sandwich γ δ f i.rep (i.repᘁ ⊗ U) (cupL i.rep U) (capL i.rep U) := by
  classical
  have := isSemisimple_of_isFusion k (C := C)
  choose ι hfin hdec u v hsum horth using fun T : SimpleClass C => exists_decomposition (U ⊗ T.rep)
  set β := fun (T i : SimpleClass C) (a : ι T i) =>
    frobA i.rep (cupR T.rep U ≫ u T i a ▷ T.repᘁ) with hβ
  set α := fun (T i : SimpleClass C) (a : ι T i) =>
    frobB i.rep (v T i a ▷ T.repᘁ ≫ capR T.rep U) with hα
  -- Decompose `U ⊗ T` into simple objects.
  have hR : ∀ T : SimpleClass C, sandwich γ δ f (U ⊗ T.rep) T.repᘁ (cupR T.rep U) (capR T.rep U) =
      ∑ i, ∑ a, sandwich γ δ f i.rep (i.repᘁ ⊗ U) (cupL i.rep U)
        (i.rep ◁ (β T i a ≫ α T i a) ≫ capL i.rep U) := by
    intro T
    conv_lhs => rw [← Category.id_comp (capR T.rep U), ← id_whiskerRight, ← hsum T,
      CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, sandwich_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, sandwich_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [comp_whiskerRight, Category.assoc, ← sandwich_dinat_left, sandwich_frob]
  -- The dual families.
  have hdual : ∀ (T i : SimpleClass C) (a b : ι T i),
      α T i a ≫ β T i b = if a = b then (dim k C i.repᘁ / dim k C T.repᘁ) • 𝟙 _ else 0 := by
    intro T i a b
    have hc : v T i a ≫ u T i b = (if a = b then (1 : k) else 0) • 𝟙 _ := by
      rw [horth]; split_ifs <;> simp
    rw [hα, hβ]; dsimp only
    rw [frobB_comp_frobA i.rep T.rep U (u T i b) (v T i a) _ hc]
    split_ifs <;> simp
  have hΨ : ∀ i : SimpleClass C,
      ∑ T, ∑ a, dim k C T.repᘁ • (β T i a ≫ α T i a) = dim k C i.repᘁ • 𝟙 (i.repᘁ ⊗ U) := by
    intro i
    have hcomp := sum_comp_eq_id k (J := SimpleClass C) (fun T => T.repᘁ)
      (fun T T' ⟨e⟩ => by
        obtain ⟨e1⟩ := nonempty_iso_dual_dual k T.rep
        obtain ⟨e2⟩ := nonempty_iso_dual_dual k T'.rep
        exact (SimpleClass.eq_iff T T').2 ⟨e1 ≪≫ dualIso e ≪≫ e2.symm⟩)
      (fun S hS => by
        obtain ⟨e1⟩ := nonempty_iso_dual_dual k S
        exact ⟨SimpleClass.mk Sᘁ, ⟨e1 ≪≫ (dualIso (SimpleClass.repIso Sᘁ)).symm⟩⟩)
      (ι := fun T => ι T i) (v := fun T a => α T i a)
      (u := fun T a => (dim k C T.repᘁ / dim k C i.repᘁ) • β T i a)
      (fun T a b => by
        rw [Linear.comp_smul, hdual]
        split_ifs
        · rw [smul_smul, div_mul_div_cancel₀ (dim_ne_zero k i.repᘁ), div_self (dim_ne_zero k T.repᘁ),
            one_smul]
        · rw [smul_zero])
      (fun T h => by
        obtain ⟨c, hc⟩ := exists_eq_sum_of_decomposition (k := k) (u T) (v T) (hsum T) i
          (𝟙 _ ⊗≫ i.rep ◁ pcoev T.rep ⊗≫ (i.rep ◁ h ≫ capL i.rep U) ▷ T.rep ⊗≫ 𝟙 _)
        refine ⟨c, ?_⟩
        conv_lhs => rw [← frobB_whiskerLeft_comp_capL i.rep h,
          eq_whiskerRight_comp_capR i.rep T.rep (i.rep ◁ h ≫ capL i.rep U), hc]
        simp only [hα, frobB_eq_comp, CategoryTheory.sum_whiskerRight, Preadditive.sum_comp,
          CategoryTheory.whiskerLeft_sum, Preadditive.comp_sum, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])
    simp only [Linear.smul_comp] at hcomp
    calc ∑ T, ∑ a, dim k C T.repᘁ • (β T i a ≫ α T i a)
        = dim k C i.repᘁ • ∑ T, ∑ a, (dim k C T.repᘁ / dim k C i.repᘁ) • (β T i a ≫ α T i a) := by
          simp only [Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun a _ => ?_
          rw [mul_div_cancel₀ _ (dim_ne_zero k i.repᘁ)]
      _ = _ := by rw [hcomp]
  calc _ = ∑ T, ∑ i, ∑ a, dim k C T.repᘁ • sandwich γ δ f i.rep (i.repᘁ ⊗ U) (cupL i.rep U)
        (i.rep ◁ (β T i a ≫ α T i a) ≫ capL i.rep U) := by
        simp only [hR, Finset.smul_sum]
    _ = ∑ i, sandwich γ δ f i.rep (i.repᘁ ⊗ U) (cupL i.rep U)
        (i.rep ◁ (∑ T, ∑ a, dim k C T.repᘁ • (β T i a ≫ α T i a)) ≫ capL i.rep U) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp, sandwich_sum,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, sandwich_smul]
    _ = _ := by
        simp only [hΨ, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
          Linear.smul_comp, Category.id_comp, sandwich_smul]

end Fusion

/-! ### The averaging operator -/

section Average

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C] [IsFusion k C]

variable (C) in
/-- The dimension `dim(C) = ∑ dim(X_i) dim(X_i*)` of a pivotal fusion category
[EGNO, Definition 7.21.3], [MT, Equation (2.4)]. -/
def globalDim : k := ∑ i : SimpleClass C, dim k C i.rep * dim k C i.repᘁ

/-- The loop of the identity is the dimension. -/
theorem loop_id {X : C} (γ : HalfBraiding X) (A : C) : loop γ γ (𝟙 X) A = dim k C A • 𝟙 X := by
  rw [loop, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, ← id_whiskerRight,
    ptr_whiskerRight, ← toScalar_smul k (leftDim C A), MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id]
  simp [dim]

omit [Abelian C] [MonoidalPreadditive C] in
/-- The loop is compatible with morphisms of the center. -/
theorem loop_comp_left {V X Y : C} (ω : HalfBraiding V) (γ : HalfBraiding X)
    (δ : HalfBraiding Y) (g : V ⟶ X) (hg : ∀ U, g ▷ U ≫ (γ.β U).hom = (ω.β U).hom ≫ U ◁ g)
    (f : X ⟶ Y) (A : C) : loop ω δ (g ≫ f) A = g ≫ loop γ δ f A := by
  rw [loop, loop, ← ptr_whiskerRight_comp, reassoc_of% (hg A), MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

variable {k}

/-- The averaging operator `Hom_C(X, Y) ⟶ Hom_{Z(C)}(X, Y)` [MT, Lemma 4.5], with the weights
corrected to the right dimensions (see the module docstring). -/
def average {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (f : X ⟶ Y) : X ⟶ Y :=
  (globalDim (k := k) (C := C))⁻¹ • ∑ i : SimpleClass C, dim k C i.repᘁ • loop γ δ f i.rep

/-- The average of a morphism commutes with the half-braidings. -/
theorem average_comm {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y)
    (f : X ⟶ Y) (U : C) :
    average (k := k) γ δ f ▷ U ≫ (δ.β U).hom = (γ.β U).hom ≫ U ◁ average (k := k) γ δ f := by
  simp only [average, MonoidalLinear.smul_whiskerRight, CategoryTheory.sum_whiskerRight,
    Linear.smul_comp, Preadditive.sum_comp, loop_whiskerRight_comp, MonoidalLinear.whiskerLeft_smul,
    CategoryTheory.whiskerLeft_sum, Linear.comp_smul, Preadditive.comp_sum,
    halfBraiding_comp_whiskerLeft_loop]
  rw [sum_sandwich_eq (k := k) γ δ f U]

/-- The average of the identity is the identity. -/
theorem average_id (hD : globalDim (k := k) (C := C) ≠ 0) {X : C}
    (γ : HalfBraiding X) : average (k := k) γ γ (𝟙 X) = 𝟙 X := by
  have hD' : globalDim (k := k) (C := C) = ∑ i : SimpleClass C, dim k C i.repᘁ * dim k C i.rep := by
    simp [globalDim, mul_comm]
  simp only [average, loop_id k, smul_smul, ← Finset.sum_smul]
  rw [← hD', inv_mul_cancel₀ hD, one_smul]

/-- The average is compatible with morphisms of the center. -/
theorem average_comp_left {V X Y : C} (ω : HalfBraiding V) (γ : HalfBraiding X)
    (δ : HalfBraiding Y) (g : V ⟶ X) (hg : ∀ U, g ▷ U ≫ (γ.β U).hom = (ω.β U).hom ≫ U ◁ g)
    (f : X ⟶ Y) : average (k := k) ω δ (g ≫ f) = g ≫ average (k := k) γ δ f := by
  simp only [average, Linear.comp_smul, Preadditive.comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [loop_comp_left ω γ δ g hg]

/-- The average is the identity on morphisms of the center. -/
theorem average_eq_self (hD : globalDim (k := k) (C := C) ≠ 0) {X Y : C} (γ : HalfBraiding X)
    (δ : HalfBraiding Y) (g : X ⟶ Y) (hg : ∀ U, g ▷ U ≫ (δ.β U).hom = (γ.β U).hom ≫ U ◁ g) :
    average (k := k) γ δ g = g := by
  have h := average_comp_left (k := k) γ δ δ g hg (𝟙 Y)
  rwa [Category.comp_id, average_id hD, Category.comp_id] at h

end Average

/-! ### Semisimplicity of the center -/

section Semisimple

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C] [IsFusion k C]

/-- The morphism spaces of the center are finite-dimensional. -/
instance finiteDimensional_hom (Z W : CategoryTheory.Center C) : FiniteDimensional k (Z ⟶ W) := by
  have : FiniteDimensional k (Z.1 ⟶ W.1) := IsWeakMultifusion.finiteDimensional_hom _ _
  let F : (Z ⟶ W) →ₗ[k] (Z.1 ⟶ W.1) :=
    { toFun := CategoryTheory.Center.Hom.f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective F hom_f_injective

variable {k}

/-- If `dim(C) ≠ 0`, every monomorphism in the center has a left inverse. -/
theorem exists_retraction_center (hD : globalDim (k := k) (C := C) ≠ 0)
    {K Z : CategoryTheory.Center C} (ι : K ⟶ Z) [Mono ι] : ∃ r : Z ⟶ K, ι ≫ r = 𝟙 K := by
  have := isSemisimple_of_isFusion k (C := C)
  have : Mono ι.f := mono_f ι
  obtain ⟨r, hr⟩ := exists_retraction ι.f
  refine ⟨CategoryTheory.Center.Hom.mk (average (k := k) Z.2 K.2 r)
    (fun U => average_comm Z.2 K.2 r U), ?_⟩
  ext
  change ι.f ≫ average (k := k) Z.2 K.2 r = 𝟙 K.1
  rw [← average_comp_left K.2 Z.2 K.2 ι.f (fun U => ι.comm U) r, hr, average_id hD]

variable (k) in
/-- The center of a pivotal fusion category `C` with `dim(C) ≠ 0` is semisimple
[BV, Corollary 2.3]. -/
theorem isSemisimple_center (hD : globalDim (k := k) (C := C) ≠ 0) :
    IsSemisimple (CategoryTheory.Center C) :=
  isSemisimple_of_exists_retraction k (fun ι _ => exists_retraction_center hD ι)

omit [PivotalCategory C] in
variable (k) in
include k in
/-- The unit object of the center is simple. -/
theorem simple_unit_center : Simple (𝟙_ (CategoryTheory.Center C)) := by
  have : Simple (𝟙_ C) := IsWeakFusion.simple_unit (k := k)
  refine ⟨fun {Y} f _ => ?_⟩
  have hm : Mono f.f := mono_f f
  have h : IsIso f.f ↔ f.f ≠ 0 := @Simple.mono_isIso_iff_nonzero C _ _ (𝟙_ C) this Y.1 f.f hm
  constructor
  · intro hf h0
    have : IsIso f.f := inferInstanceAs (IsIso ((CategoryTheory.Center.forget C).map f))
    exact h.1 this (by rw [h0]; rfl)
  · intro hf
    have : IsIso f.f := h.2 (fun h0 => hf (hom_f_injective h0))
    exact CategoryTheory.Center.isIso_of_f_isIso f

omit [PivotalCategory C] in
variable (k) in
include k in
/-- The unit object of the center is scalar. -/
theorem isScalar_unit_center : IsScalar k (𝟙_ (CategoryTheory.Center C)) := by
  have h : IsScalar k (𝟙_ C) := IsWeakFusion.isScalar_unit
  refine ⟨fun a b hab => h.1 ?_, fun f => ?_⟩
  · have := congrArg CategoryTheory.Center.Hom.f hab
    simp only [smul_f, CategoryTheory.Center.id_f] at this
    exact this
  · obtain ⟨a, ha⟩ := h.2 f.f
    refine ⟨a, CategoryTheory.Center.ext _ _ ?_⟩
    simp only [smul_f, CategoryTheory.Center.id_f]
    exact ha

end Semisimple

end TensorCategory.Center
