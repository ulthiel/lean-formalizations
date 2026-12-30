/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.CenterRigid
public import Ulthiel.TensorCategory.CenterPivotal
public import Ulthiel.TensorCategory.CenterSemisimple
public import Ulthiel.TensorCategory.SplitMono

/-!
# The induction functor

Let `C` be a fusion category over a field `k`. The forgetful functor `F : Z(C) ⟶ C` has a right
adjoint `I`, the induction functor [EGNO, Section 9.2]. Its underlying object is
`F(I(V)) = ⨁_j (X_j ⊗ V) ⊗ X_j*`, the sum over the simple objects up to isomorphism
[EGNO, Proposition 9.2.2]. We define `I(V)` with the explicit half-braiding of [MT, Equation (4.3)]:
the component from the summand `i` to the summand `j` at `W` is `∑ (f ⊗ id_V) ⊗ g`, where `f` runs
through a basis of `Hom(X_i, W ⊗ X_j)` and `g` corresponds to the dual basis of
`Hom(W ⊗ X_j, X_i)` under `Hom(W ⊗ X_j, X_i) ≅ Hom(X_i* ⊗ W, X_j*)`. Dual bases are given by
decompositions of `W ⊗ X_j` into simple objects (`Decomp`); the half-braiding does not depend on the
choice (`Decomp.sum_bilin_eq`). The induction functor is the tool of the algorithms of
[MT, Section 4] that compute the simple objects of `Z(C)`, see
`Ulthiel.TensorCategory.CenterAlgorithm`.

`I` is a functor (`inductionFunctor`). For a central object `(Z, γ)` and `p : Z ⟶ V` we construct
a morphism `Z ⟶ I(V)` of central objects (`phiHom`). This gives a bijection
`Hom_C(F(Z), V) ≃ Hom_{Z(C)}(Z, I(V))`, natural in both variables, so `F ⊣ I` (`adjunction`). The
inverse takes the component at the summand of `𝟙`; a morphism of central objects into `I(V)` is
determined by this component (`eq_zero_of_unit_component`), as one sees from the half-braiding at
`X_j`. Consequently every simple object of `Z(C)` is a summand of some `I(X_i)` once `Z(C)` is
semisimple, so `Z(C)` has only finitely many simple objects.

If `C` is pivotal with `dim(C) ≠ 0`, then `I` is also left adjoint to `F` (`adjunctionLeft`). The
bijection `Hom_{Z(C)}(I(V), Y) ⟶ Hom_C(V, F(Y))` restricts a morphism to the summand of `𝟙`
(`res`). It is injective, since a morphism of central objects out of `I(V)` is determined by its
restriction to the summand of `𝟙`, as one sees from the half-braiding at the left dual `ᘁX_j`
(`eq_zero_of_unit_component_left`). Both sides have the same dimension, because `C` and `Z(C)` are
semisimple:
`dim Hom_{Z(C)}(I(V), Y) = dim Hom_{Z(C)}(Y, I(V)) = dim Hom_C(F(Y), V) = dim Hom_C(V, F(Y))`.

## Main results

* `TensorCategory.Induction.induced`, `TensorCategory.Induction.inductionFunctor`: the induction
  functor.
* `TensorCategory.Induction.adjunction`: `F ⊣ I`.
* `TensorCategory.Induction.exists_mono_induced`: every simple object of `Z(C)` is a subobject of
  some `I(X_j)` [MT, Lemma 4.2].
* `TensorCategory.Induction.hasFinitelyManySimples_center`.
* `TensorCategory.Induction.isWeakFusion_center`: the center of a pivotal fusion category with
  `dim(C) ≠ 0` is a weak fusion category.
* `TensorCategory.Induction.adjunctionLeft`: `I ⊣ F` for pivotal `C` with `dim(C) ≠ 0`.

## Comparison with the literature

[MT, Equation (4.3)] is stated with explicit associators, as here, and refers to [BV, Section 2].
EGNO define `I` as a right adjoint and do not give the half-braiding; MT call `I` a two-sided
adjoint and write down the other adjunction. The half-braidings in EGNO are inverse to ours, see
`Ulthiel.TensorCategory.Center`.

[BV, Section 2] show that `I` is left adjoint to `F` for every pivotal fusion category, and
[MT, Equation (4.4)] give the bijection `Hom_C(V, F(Y)) ⟶ Hom_{Z(C)}(I(V), Y)` explicitly, with
weights `dim_R(X_i)`. We do not use this formula. Our proof needs the semisimplicity of `Z(C)`,
hence the assumption `dim(C) ≠ 0`.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TensorCategory.Induction

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C]

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

set_option linter.unusedSectionVars false
/- `HasFinitelyManySimples C` follows from `IsFusion k C`, but `k` cannot be inferred from it, so we
also assume it separately. -/
set_option linter.overlappingInstances false

local postfix:max "ᵛ" => HasRightDual.rightDual

variable {k}

/-- The summand `(X_j ⊗ V) ⊗ X_j*` of the induced object. -/
abbrev summand (V : C) (j : SimpleClass C) : C := (j.rep ⊗ V) ⊗ j.repᵛ

/-- Frobenius reciprocity `Hom(W ⊗ X_j, X_i) ≅ Hom(X_i* ⊗ W, X_j*)`. -/
def frobG {i j : SimpleClass C} {W : C} (u : W ⊗ j.rep ⟶ i.rep) : i.repᵛ ⊗ W ⟶ j.repᵛ :=
  𝟙 _ ⊗≫ i.repᵛ ◁ W ◁ η_ j.rep j.repᵛ ⊗≫ i.repᵛ ◁ u ▷ j.repᵛ ⊗≫
    ε_ i.rep i.repᵛ ▷ j.repᵛ ⊗≫ 𝟙 _

/-- `frobG` is linear. -/
theorem frobG_eq_comp {i j : SimpleClass C} {W : C} (u : W ⊗ j.rep ⟶ i.rep) :
    frobG u = (𝟙 _ ⊗≫ i.repᵛ ◁ W ◁ η_ j.rep j.repᵛ ⊗≫ 𝟙 _ :
      i.repᵛ ⊗ W ⟶ i.repᵛ ⊗ ((W ⊗ j.rep) ⊗ j.repᵛ)) ≫ i.repᵛ ◁ u ▷ j.repᵛ ≫
        (𝟙 _ ⊗≫ ε_ i.rep i.repᵛ ▷ j.repᵛ ⊗≫ 𝟙 _) := by
  unfold frobG; monoidal

/-- `frobG` is natural in `W`. -/
theorem whiskerLeft_comp_frobG {i j : SimpleClass C} {W W' : C} (h : W ⟶ W')
    (u : W' ⊗ j.rep ⟶ i.rep) : i.repᵛ ◁ h ≫ frobG u = frobG (h ▷ j.rep ≫ u) := by
  unfold frobG
  calc
    _ = 𝟙 _ ⊗≫ ((i.repᵛ ◁ h) ▷ 𝟙_ C ≫ (i.repᵛ ⊗ W') ◁ η_ j.rep j.repᵛ) ⊗≫
          i.repᵛ ◁ u ▷ j.repᵛ ⊗≫ ε_ i.rep i.repᵛ ▷ j.repᵛ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp]; monoidal

/-- The bilinear expression in MT (4.3), for a pair `v : X_i ⟶ W' ⊗ X_j`, `u : W ⊗ X_j ⟶ X_i`. -/
def comp' (V : C) {i j : SimpleClass C} {W W' : C} (v : i.rep ⟶ W' ⊗ j.rep)
    (u : W ⊗ j.rep ⟶ i.rep) : summand V i ⊗ W ⟶ W' ⊗ summand V j :=
  𝟙 _ ⊗≫ (v ▷ V) ▷ (i.repᵛ ⊗ W) ⊗≫ ((W' ⊗ j.rep) ⊗ V) ◁ frobG u ⊗≫ 𝟙 _

/-- `comp'` is linear. -/
theorem comp'_eq (V : C) {i j : SimpleClass C} {W W' : C} (v : i.rep ⟶ W' ⊗ j.rep)
    (u : W ⊗ j.rep ⟶ i.rep) :
    comp' V v u = (α_ _ _ _).hom ≫ (v ▷ V) ▷ (i.repᵛ ⊗ W) ≫ ((W' ⊗ j.rep) ⊗ V) ◁ frobG u ≫
      (𝟙 _ ⊗≫ 𝟙 _ : ((W' ⊗ j.rep) ⊗ V) ⊗ j.repᵛ ⟶ W' ⊗ summand V j) := by
  unfold comp'; monoidal

/-- `comp'` as a bilinear map. -/
def compBilin (V : C) (i j : SimpleClass C) (W W' : C) :
    (i.rep ⟶ W' ⊗ j.rep) →ₗ[k] (W ⊗ j.rep ⟶ i.rep) →ₗ[k] (summand V i ⊗ W ⟶ W' ⊗ summand V j) :=
  LinearMap.mk₂ k (comp' V)
    (fun v₁ v₂ u => by simp [comp'_eq, MonoidalPreadditive.add_whiskerRight])
    (fun c v u => by simp [comp'_eq, MonoidalLinear.smul_whiskerRight])
    (fun v u₁ u₂ => by simp [comp'_eq, frobG_eq_comp, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add])
    (fun c v u => by simp [comp'_eq, frobG_eq_comp, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul])

@[simp] theorem compBilin_apply (V : C) {i j : SimpleClass C} {W W' : C}
    (v : i.rep ⟶ W' ⊗ j.rep) (u : W ⊗ j.rep ⟶ i.rep) :
    compBilin (k := k) V i j W W' v u = comp' V v u := rfl

/-- `comp'` is natural in the target. -/
theorem comp'_comp_whiskerRight (V : C) {i j : SimpleClass C} {W W' : C}
    (v : i.rep ⟶ W ⊗ j.rep) (u : W ⊗ j.rep ⟶ i.rep) (h : W ⟶ W') :
    comp' V v u ≫ h ▷ summand V j = comp' V (v ≫ h ▷ j.rep) u := by
  unfold comp'
  calc
    _ = 𝟙 _ ⊗≫ (v ▷ V) ▷ (i.repᵛ ⊗ W) ⊗≫ (((W ⊗ j.rep) ⊗ V) ◁ frobG u ≫
          ((h ▷ j.rep) ▷ V) ▷ j.repᵛ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; simp only [comp_whiskerRight]; monoidal

/-- `comp'` is natural in the source. -/
theorem whiskerLeft_comp_comp' (V : C) {i j : SimpleClass C} {W W' : C}
    (v : i.rep ⟶ W' ⊗ j.rep) (u : W' ⊗ j.rep ⟶ i.rep) (h : W ⟶ W') :
    summand V i ◁ h ≫ comp' V v u = comp' V v (h ▷ j.rep ≫ u) := by
  unfold comp'
  rw [← whiskerLeft_comp_frobG]
  calc
    _ = 𝟙 _ ⊗≫ ((i.rep ⊗ V) ◁ (i.repᵛ ◁ h) ≫ (v ▷ V) ▷ (i.repᵛ ⊗ W')) ⊗≫
          ((W' ⊗ j.rep) ⊗ V) ◁ frobG u ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; simp only [MonoidalCategory.whiskerLeft_comp]; monoidal

variable (V : C)

variable (k) in
/-- The component `X_i ⊗ V ⊗ X_i* ⊗ W ⟶ W ⊗ X_j ⊗ V ⊗ X_j*` of the half-braiding. -/
def comp (W : C) (i j : SimpleClass C) : summand V i ⊗ W ⟶ W ⊗ summand V j :=
  ∑ a, comp' V ((Decomp.choose (W ⊗ j.rep)).v i a) ((Decomp.choose (W ⊗ j.rep)).u i a)

/-- The component does not depend on the chosen decomposition. -/
theorem comp_eq (W : C) (i j : SimpleClass C) (D : Decomp (W ⊗ j.rep)) :
    comp k V W i j = ∑ a, comp' V (D.v i a) (D.u i a) :=
  Decomp.sum_bilin_eq (k := k) D (Decomp.choose _) i (compBilin V i j W W)

/-- The components are natural in `W`. -/
theorem whiskerLeft_comp_comp {W W' : C} (h : W ⟶ W') (i j : SimpleClass C) :
    summand V i ◁ h ≫ comp k V W' i j = comp k V W i j ≫ h ▷ summand V j := by
  simp only [comp, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_comp_comp',
    comp'_comp_whiskerRight]
  exact Decomp.sum_bilin_dinat (k := k) _ _ (h ▷ j.rep) i (compBilin V i j W W')

/-- `frobG` of the left unitor. -/
theorem frobG_leftUnitor (j : SimpleClass C) :
    frobG (i := j) (j := j) (W := 𝟙_ C) (λ_ j.rep).hom = (ρ_ _).hom := by
  unfold frobG
  calc
    _ = 𝟙 _ ⊗≫ (j.repᵛ ◁ η_ j.rep j.repᵛ ⊗≫ ε_ j.rep j.repᵛ ▷ j.repᵛ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- `comp'` of the left unitor. -/
theorem comp'_leftUnitor (j : SimpleClass C) :
    comp' V (λ_ j.rep).inv (λ_ j.rep).hom = (ρ_ _).hom ≫ (λ_ _).inv := by
  unfold comp'
  rw [frobG_leftUnitor]
  monoidal

/-- The diagonal components at `W = 𝟙` are unitors. -/
theorem comp_unit_self (j : SimpleClass C) : comp k V (𝟙_ C) j j = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [comp_eq V (𝟙_ C) j j (Decomp.choose _)]
  change ∑ a, compBilin (k := k) V j j (𝟙_ C) (𝟙_ C) _ _ = _
  rw [Decomp.sum_bilin_eq_of_iso (k := k) _ j (λ_ j.rep).symm]
  exact comp'_leftUnitor V j

/-- The off-diagonal components at `W = 𝟙` vanish. -/
theorem comp_unit_ne {i j : SimpleClass C} (hij : i ≠ j) : comp k V (𝟙_ C) i j = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  have hv : (Decomp.choose (𝟙_ C ⊗ j.rep)).v i a = 0 := by
    rw [← cancel_mono (λ_ j.rep).hom, zero_comp]
    by_contra hne
    exact hij ((SimpleClass.eq_iff i j).2 ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hne)⟩)
  change compBilin (k := k) V i j (𝟙_ C) (𝟙_ C) _ _ = 0
  rw [hv, map_zero, LinearMap.zero_apply]

/-- `frobG` is compatible with composition. -/
theorem frobG_comp {i j l : SimpleClass C} {W W' : C} (u : W ⊗ j.rep ⟶ i.rep)
    (u' : W' ⊗ l.rep ⟶ j.rep) :
    (𝟙 _ ⊗≫ frobG u ▷ W' ⊗≫ frobG u' : i.repᵛ ⊗ (W ⊗ W') ⟶ l.repᵛ) =
      frobG (i := i) (j := l) (W := W ⊗ W') ((α_ W W' l.rep).hom ≫ W ◁ u' ≫ u) := by
  set Q : W' ⟶ j.rep ⊗ l.repᵛ := 𝟙 _ ⊗≫ W' ◁ η_ l.rep l.repᵛ ⊗≫ u' ▷ l.repᵛ with hQ
  set P1 : W ⟶ W ⊗ (j.rep ⊗ j.repᵛ) := (ρ_ W).inv ≫ W ◁ η_ j.rep j.repᵛ with hP1
  set M : i.repᵛ ⊗ (W ⊗ j.rep) ⟶ 𝟙_ C := i.repᵛ ◁ u ≫ ε_ i.rep i.repᵛ with hM
  set L : i.repᵛ ⊗ W ⟶ j.repᵛ := 𝟙 _ ⊗≫ i.repᵛ ◁ P1 ⊗≫ M ▷ j.repᵛ ⊗≫ 𝟙 _ with hL
  have hG : frobG u = L := by
    simp only [frobG, hL, hP1, hM, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]; monoidal
  rw [hG]
  calc
    _ = 𝟙 _ ⊗≫ (L ▷ W' ≫ j.repᵛ ◁ Q) ⊗≫ ε_ j.rep j.repᵛ ▷ l.repᵛ ⊗≫ 𝟙 _ := by
      simp only [frobG, hQ]; monoidal
    _ = 𝟙 _ ⊗≫ (i.repᵛ ⊗ W) ◁ Q ⊗≫ (i.repᵛ ◁ P1) ▷ (j.rep ⊗ l.repᵛ) ⊗≫
          (M ▷ (j.repᵛ ⊗ j.rep) ≫ 𝟙_ C ◁ ε_ j.rep j.repᵛ) ▷ l.repᵛ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [hL]; monoidal
    _ = 𝟙 _ ⊗≫ (i.repᵛ ⊗ W) ◁ Q ⊗≫
          i.repᵛ ◁ W ◁ (η_ j.rep j.repᵛ ▷ j.rep ⊗≫ j.rep ◁ ε_ j.rep j.repᵛ) ▷ l.repᵛ ⊗≫
            M ▷ l.repᵛ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [hP1]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      simp only [frobG, hQ, hM, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
      monoidal

/-- `comp'` is compatible with composition. -/
theorem comp'_comp {i j l : SimpleClass C} {W W' : C} (v : i.rep ⟶ W ⊗ j.rep)
    (u : W ⊗ j.rep ⟶ i.rep) (v' : j.rep ⟶ W' ⊗ l.rep) (u' : W' ⊗ l.rep ⟶ j.rep) :
    (α_ _ _ _).inv ≫ comp' V v u ▷ W' ≫ (α_ _ _ _).hom ≫ W ◁ comp' V v' u' ≫ (α_ _ _ _).inv =
      comp' V (v ≫ W ◁ v' ≫ (α_ W W' l.rep).inv) ((α_ W W' l.rep).hom ≫ W ◁ u' ≫ u) := by
  rw [comp', comp', comp', ← frobG_comp]
  calc
    _ = 𝟙 _ ⊗≫ ((v ▷ V) ▷ (i.repᵛ ⊗ W)) ▷ W' ⊗≫
          ((W ⊗ (j.rep ⊗ V)) ◁ frobG u ≫ (W ◁ (v' ▷ V)) ▷ j.repᵛ) ▷ W' ⊗≫
            W ◁ ((W' ⊗ l.rep) ⊗ V) ◁ frobG u' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [comp_whiskerRight]
      monoidal

/-- The decomposition of `W ⊗ P` obtained from a decomposition of `P` and decompositions of the
`W ⊗ X_j`. The summands are indexed by triples `(j, b, a)`; the first entry is enumerated by
`Fin` to stay in `Type`. -/
def decompComp (W : C) {P : C} (D' : Decomp P) (Dj : ∀ j : SimpleClass C, Decomp (W ⊗ j.rep)) :
    Decomp (W ⊗ P) :=
  let e := Fintype.equivFin (SimpleClass C)
  { ι := fun i => Σ n : Fin (Fintype.card (SimpleClass C)), D'.ι (e.symm n) × (Dj (e.symm n)).ι i
    u := fun i x => W ◁ D'.u (e.symm x.1) x.2.1 ≫ (Dj (e.symm x.1)).u i x.2.2
    v := fun i x => (Dj (e.symm x.1)).v i x.2.2 ≫ W ◁ D'.v (e.symm x.1) x.2.1
    sum_eq := by
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Category.assoc]
      rw [Finset.sum_comm]
      calc _ = ∑ n, ∑ b, W ◁ D'.u (e.symm n) b ≫
              (∑ i, ∑ a, (Dj (e.symm n)).u i a ≫ (Dj (e.symm n)).v i a) ≫ W ◁ D'.v (e.symm n) b := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        _ = W ◁ (∑ j, ∑ b, D'.u j b ≫ D'.v j b) := by
            simp only [(Dj _).sum_eq, Category.id_comp, CategoryTheory.whiskerLeft_sum,
              MonoidalCategory.whiskerLeft_comp]
            exact Equiv.sum_comp e.symm (fun j => ∑ b, W ◁ D'.u j b ≫ W ◁ D'.v j b)
        _ = 𝟙 _ := by rw [D'.sum_eq, MonoidalCategory.whiskerLeft_id]
    v_u := by
      rintro i ⟨n, b, a⟩ ⟨n', b', a'⟩
      dsimp only
      by_cases hn : n = n'
      · subst hn
        rw [Category.assoc, ← Category.assoc (W ◁ _), ← MonoidalCategory.whiskerLeft_comp, D'.v_u]
        by_cases hb : b = b'
        · subst hb
          simp only [ite_true, MonoidalCategory.whiskerLeft_id, Category.id_comp, (Dj _).v_u]
          by_cases ha : a = a' <;> simp [ha]
        · simp [hb]
      · rw [Category.assoc, ← Category.assoc (W ◁ _), ← MonoidalCategory.whiskerLeft_comp,
          D'.v_comp_eq_zero (fun h => hn (e.symm.injective h))]
        simp [hn] }

/-- The components satisfy the hexagon. -/
theorem comp_tensor (W W' : C) (i l : SimpleClass C) :
    comp k V (W ⊗ W') i l = ∑ j, ((α_ _ _ _).inv ≫ comp k V W i j ▷ W' ≫ (α_ _ _ _).hom ≫
      W ◁ comp k V W' j l ≫ (α_ _ _ _).inv) := by
  set D' := Decomp.choose (W' ⊗ l.rep)
  set Dj := fun j : SimpleClass C => Decomp.choose (W ⊗ j.rep)
  set D := decompComp (k := k) W D' Dj
  have hR : ∀ j, ((α_ _ _ _).inv ≫ comp k V W i j ▷ W' ≫ (α_ _ _ _).hom ≫
      W ◁ comp k V W' j l ≫ (α_ _ _ _).inv) = ∑ a, ∑ b,
        comp' V ((Dj j).v i a ≫ W ◁ D'.v j b ≫ (α_ W W' l.rep).inv)
          ((α_ W W' l.rep).hom ≫ W ◁ D'.u j b ≫ (Dj j).u i a) := by
    intro j
    simp only [comp, CategoryTheory.sum_whiskerRight, CategoryTheory.whiskerLeft_sum,
      Preadditive.sum_comp, Preadditive.comp_sum, ← comp'_comp]
    rw [Finset.sum_comm]
  simp only [hR]
  have := Decomp.sum_bilin_dinat (k := k) D (Decomp.choose ((W ⊗ W') ⊗ l.rep))
    (α_ W W' l.rep).inv i ((compBilin V i l (W ⊗ W') (W ⊗ W')).compl₂
      (Linear.leftComp k i.rep (α_ W W' l.rep).hom))
  simp only [LinearMap.compl₂_apply, Linear.leftComp_apply, Iso.hom_inv_id_assoc,
    compBilin_apply] at this
  refine this.trans ?_
  dsimp only [D, decompComp]
  refine (Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, Category.assoc]
  refine (Equiv.sum_comp (Fintype.equivFin (SimpleClass C)).symm (fun j => ∑ b, ∑ a,
    comp' V ((Dj j).v i a ≫ W ◁ D'.v j b ≫ (α_ W W' l.rep).inv)
      ((α_ W W' l.rep).hom ≫ W ◁ D'.u j b ≫ (Dj j).u i a))).trans ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-! ### The half-braiding of the induced object -/

/-- The underlying object `⨁_j (X_j ⊗ V) ⊗ X_j*` of the induced object [EGNO, Proposition 9.2.2]. -/
abbrev obj : C := ⨁ fun j : SimpleClass C => summand V j

variable (k) in
/-- The half-braiding of the induced object at `W` [MT, Equation (4.3)]. -/
def σ (W : C) : obj V ⊗ W ⟶ W ⊗ obj V :=
  ∑ i, ∑ j, biproduct.π (summand V) i ▷ W ≫ comp k V W i j ≫ W ◁ biproduct.ι (summand V) j

/-- The components of `σ`. -/
theorem ι_σ_π (W : C) (i j : SimpleClass C) :
    biproduct.ι (summand V) i ▷ W ≫ σ k V W ≫ W ◁ biproduct.π (summand V) j = comp k V W i j := by
  simp only [σ, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  simp_rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j' _ => by
    rw [biproduct.ι_π_ne _ (Ne.symm hi), MonoidalPreadditive.zero_whiskerRight, zero_comp])
    (by simp)]
  rw [Finset.sum_eq_single j (fun j' _ hj => by
    rw [biproduct.ι_π_ne _ hj, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero])
    (by simp)]
  simp

@[reassoc]
theorem ι_σ_π' (W : C) (i j : SimpleClass C) :
    biproduct.ι (summand V) i ▷ W ≫ σ k V W ≫ W ◁ biproduct.π (summand V) j = comp k V W i j :=
  ι_σ_π V W i j

/-- Morphisms out of and into the induced object are determined by their components. -/
theorem ext_components {W W' : C} {f g : obj V ⊗ W ⟶ W' ⊗ obj V}
    (h : ∀ i j, biproduct.ι (summand V) i ▷ W ≫ f ≫ W' ◁ biproduct.π (summand V) j =
      biproduct.ι (summand V) i ▷ W ≫ g ≫ W' ◁ biproduct.π (summand V) j) : f = g := by
  have key : ∀ f : obj V ⊗ W ⟶ W' ⊗ obj V, f = ∑ i, ∑ j, biproduct.π (summand V) i ▷ W ≫
      (biproduct.ι (summand V) i ▷ W ≫ f ≫ W' ◁ biproduct.π (summand V) j) ≫
        W' ◁ biproduct.ι (summand V) j := by
    intro f
    conv_lhs => rw [← Category.id_comp f, ← Category.comp_id f, ← id_whiskerRight,
      ← MonoidalCategory.whiskerLeft_id, ← biproduct.total]
    simp only [CategoryTheory.sum_whiskerRight, CategoryTheory.whiskerLeft_sum,
      Preadditive.sum_comp, Preadditive.comp_sum, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [Finset.sum_comm]
  rw [key f, key g]
  simp only [h]

/-- `σ` is natural. -/
theorem σ_naturality {W W' : C} (h : W ⟶ W') :
    obj V ◁ h ≫ σ k V W' = σ k V W ≫ h ▷ obj V := by
  apply ext_components
  intro i j
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ι_σ_π, ← whisker_exchange, ι_σ_π'_assoc, whiskerLeft_comp_comp]

/-- `σ` is unital. -/
theorem σ_unit : σ k V (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv := by
  apply ext_components
  intro i j
  rw [ι_σ_π, Category.assoc, rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality]
  by_cases hij : i = j
  · subst hij; rw [comp_unit_self, biproduct.ι_π_self_assoc]
  · rw [comp_unit_ne V hij, biproduct.ι_π_ne_assoc _ hij]; simp

/-- `σ` satisfies the hexagon. -/
theorem σ_tensor (W W' : C) : σ k V (W ⊗ W') =
    (α_ _ _ _).inv ≫ σ k V W ▷ W' ≫ (α_ _ _ _).hom ≫ W ◁ σ k V W' ≫ (α_ _ _ _).inv := by
  apply ext_components
  intro i l
  rw [ι_σ_π, comp_tensor]
  set P : summand V i ⊗ (W ⊗ W') ⟶ W ⊗ (obj V ⊗ W') :=
    (α_ _ _ _).inv ≫ (biproduct.ι (summand V) i ▷ W ≫ σ k V W) ▷ W' ≫ (α_ _ _ _).hom
  set Q : W ⊗ (obj V ⊗ W') ⟶ (W ⊗ W') ⊗ summand V l :=
    W ◁ (σ k V W' ≫ W' ◁ biproduct.π (summand V) l) ≫ (α_ _ _ _).inv
  have hj : ∀ j, (α_ _ _ _).inv ≫ comp k V W i j ▷ W' ≫ (α_ _ _ _).hom ≫ W ◁ comp k V W' j l ≫
      (α_ _ _ _).inv = P ≫ W ◁ ((biproduct.π (summand V) j ≫ biproduct.ι (summand V) j) ▷ W') ≫ Q := by
    intro j
    rw [← ι_σ_π V W i j, ← ι_σ_π V W' j l]
    simp only [P, Q, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_naturality_middle_assoc]
  simp only [hj, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.whiskerLeft_sum,
    ← CategoryTheory.sum_whiskerRight, biproduct.total, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [P, Q, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_left_assoc, associator_inv_naturality_right]

variable (k) in
/-- The half-braiding of the induced object [MT, Equation (4.3)]. -/
@[simps]
def halfBraiding : HalfBraiding (obj V) where
  β W :=
    { hom := σ k V W
      inv := Center.laxInv (σ k V) W
      hom_inv_id := Center.lax_hom_inv _ (σ_naturality V) (σ_tensor V) (σ_unit V) W
      inv_hom_id := Center.lax_inv_hom _ (σ_naturality V) (σ_tensor V) (σ_unit V) W }
  monoidal := σ_tensor V
  naturality := σ_naturality V

variable (k) in
/-- The induced object `I(V)` in the center [EGNO, Section 9.2], [MT, Equations (4.2), (4.3)]. -/
def induced : CategoryTheory.Center C := ⟨obj V, halfBraiding k V⟩

/-- The components of the half-braiding of `I(V)` at `W`, for an arbitrary decomposition of
`W ⊗ X_j` into simple objects [MT, Equation (4.3)]. -/
theorem induced_halfBraiding_component (W : C) (i j : SimpleClass C) (D : Decomp (W ⊗ j.rep)) :
    biproduct.ι (summand V) i ▷ W ≫ ((induced k V).2.β W).hom ≫ W ◁ biproduct.π (summand V) j =
      ∑ a, comp' V (D.v i a) (D.u i a) := by
  rw [← comp_eq (k := k) V W i j D]
  exact ι_σ_π V W i j

/-! ### Functoriality -/

/-- `comp'` is natural in `V`. -/
theorem comp'_natural {V V' : C} (f : V ⟶ V') {i j : SimpleClass C} {W W' : C}
    (v : i.rep ⟶ W' ⊗ j.rep) (u : W ⊗ j.rep ⟶ i.rep) :
    ((i.rep ◁ f) ▷ i.repᵛ) ▷ W ≫ comp' V' v u = comp' V v u ≫ W' ◁ ((j.rep ◁ f) ▷ j.repᵛ) := by
  unfold comp'
  calc
    _ = 𝟙 _ ⊗≫ ((i.rep ◁ f) ▷ (i.repᵛ ⊗ W) ≫ (v ▷ V') ▷ (i.repᵛ ⊗ W)) ⊗≫
          ((W' ⊗ j.rep) ⊗ V') ◁ frobG u ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (v ▷ V) ▷ (i.repᵛ ⊗ W) ⊗≫ (((W' ⊗ j.rep) ◁ f) ▷ (i.repᵛ ⊗ W) ≫
          ((W' ⊗ j.rep) ⊗ V') ◁ frobG u) ⊗≫ 𝟙 _ := by
      rw [← comp_whiskerRight, whisker_exchange, comp_whiskerRight]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Morphisms between whiskered induced objects are determined by their components. -/
theorem ext_components' {V V' W W' : C} {f g : obj V ⊗ W ⟶ W' ⊗ obj V'}
    (h : ∀ i j, biproduct.ι (summand V) i ▷ W ≫ f ≫ W' ◁ biproduct.π (summand V') j =
      biproduct.ι (summand V) i ▷ W ≫ g ≫ W' ◁ biproduct.π (summand V') j) : f = g := by
  have key : ∀ f : obj V ⊗ W ⟶ W' ⊗ obj V', f = ∑ i, ∑ j, biproduct.π (summand V) i ▷ W ≫
      (biproduct.ι (summand V) i ▷ W ≫ f ≫ W' ◁ biproduct.π (summand V') j) ≫
        W' ◁ biproduct.ι (summand V') j := by
    intro f
    conv_lhs => rw [← Category.id_comp f, ← Category.comp_id f, ← id_whiskerRight,
      ← MonoidalCategory.whiskerLeft_id, ← biproduct.total, ← biproduct.total]
    simp only [CategoryTheory.sum_whiskerRight, CategoryTheory.whiskerLeft_sum,
      Preadditive.sum_comp, Preadditive.comp_sum, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [Finset.sum_comm]
  rw [key f, key g]
  simp only [h]

/-- The induction functor on morphisms. -/
def imap {V V' : C} (f : V ⟶ V') : obj V ⟶ obj V' :=
  biproduct.map fun j => (j.rep ◁ f) ▷ j.repᵛ

/-- `imap f` commutes with the half-braidings. -/
theorem imap_comm {V V' : C} (f : V ⟶ V') (W : C) :
    imap f ▷ W ≫ σ k V' W = σ k V W ≫ W ◁ imap f := by
  apply ext_components'
  intro i j
  simp only [Category.assoc]
  rw [imap, ← comp_whiskerRight_assoc, biproduct.ι_map, comp_whiskerRight_assoc, ι_σ_π,
    ← MonoidalCategory.whiskerLeft_comp, biproduct.map_π, MonoidalCategory.whiskerLeft_comp,
    ι_σ_π'_assoc]
  simp only [comp, Preadditive.comp_sum, Preadditive.sum_comp, comp'_natural]

/-- `imap` preserves identities. -/
theorem imap_id (V : C) : imap (𝟙 V) = 𝟙 (obj V) := by
  refine biproduct.hom_ext _ _ fun j => ?_
  simp [imap]

/-- `imap` preserves composition. -/
theorem imap_comp {V V' V'' : C} (f : V ⟶ V') (g : V' ⟶ V'') :
    imap (f ≫ g) = imap f ≫ imap g := by
  refine biproduct.hom_ext _ _ fun j => ?_
  simp [imap, MonoidalCategory.whiskerLeft_comp]

variable (k) in
/-- The induction functor `I : C ⥤ Z(C)` [EGNO, Section 9.2]. -/
@[simps]
def inductionFunctor : C ⥤ CategoryTheory.Center C where
  obj V := induced k V
  map f := CategoryTheory.Center.Hom.mk (imap f) (fun W => imap_comm f W)
  map_id V := CategoryTheory.Center.ext _ _ (imap_id V)
  map_comp f g := CategoryTheory.Center.ext _ _ (imap_comp f g)

/-! ### The adjunction -/

section Adjunction

variable {Z : C} (γ : HalfBraiding Z)

/-- A half-braiding at `U` after the coevaluation of `U` can be rewritten with the half-braiding
at `U*`. -/
theorem coevaluation_halfBraiding (U : C) :
    (𝟙 _ ⊗≫ Z ◁ η_ U Uᵛ ⊗≫ (γ.β U).hom ▷ Uᵛ ⊗≫ 𝟙 _ : Z ⟶ U ⊗ (Z ⊗ Uᵛ)) =
      𝟙 _ ⊗≫ η_ U Uᵛ ▷ Z ⊗≫ U ◁ (γ.β Uᵛ).inv := by
  have hn := γ.naturality (η_ U Uᵛ)
  rw [γ.monoidal, Center.halfBraiding_unit] at hn
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ η_ U Uᵛ ⊗≫ (γ.β U).hom ▷ Uᵛ ⊗≫ U ◁ ((γ.β Uᵛ).hom ≫ (γ.β Uᵛ).inv) ⊗≫
          𝟙 _ := by rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ η_ U Uᵛ ≫ (α_ _ _ _).inv ≫ (γ.β U).hom ▷ Uᵛ ≫ (α_ _ _ _).hom ≫
          U ◁ (γ.β Uᵛ).hom ≫ (α_ _ _ _).inv) ⊗≫ U ◁ (γ.β Uᵛ).inv ⊗≫ 𝟙 _ := by
      simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = _ := by rw [hn]; monoidal

variable (V : C)

/-- The morphism `Z ⟶ (A ⊗ Z) ⊗ A*` built from the coevaluation and the half-braiding. -/
def pre (A : C) : Z ⟶ (A ⊗ Z) ⊗ Aᵛ := 𝟙 _ ⊗≫ η_ A Aᵛ ▷ Z ⊗≫ A ◁ (γ.β Aᵛ).inv ⊗≫ 𝟙 _

/-- The morphism `Z ⟶ (A ⊗ V) ⊗ A*` attached to `p : Z ⟶ V`. -/
def psi (A : C) (p : Z ⟶ V) : Z ⟶ (A ⊗ V) ⊗ Aᵛ := pre γ A ≫ (A ◁ p) ▷ Aᵛ

/-- `pre` is dinatural. -/
theorem pre_dinat {A B : C} (f : A ⟶ B) :
    pre γ A ≫ (f ▷ Z) ▷ Aᵛ = pre γ B ≫ (B ⊗ Z) ◁ rightAdjointMate f := by
  unfold pre
  calc
    _ = 𝟙 _ ⊗≫ η_ A Aᵛ ▷ Z ⊗≫ (A ◁ (γ.β Aᵛ).inv ≫ f ▷ (Z ⊗ Aᵛ)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ A Aᵛ ≫ f ▷ Aᵛ) ▷ Z ⊗≫ B ◁ (γ.β Aᵛ).inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ η_ B Bᵛ ▷ Z ⊗≫ B ◁ (rightAdjointMate f ▷ Z ≫ (γ.β Aᵛ).inv) ⊗≫ 𝟙 _ := by
      rw [← coevaluation_comp_rightAdjointMate]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = _ := by
      rw [Center.halfBraiding_inv_naturality]
      simp only [MonoidalCategory.whiskerLeft_comp]; monoidal

/-- `psi` is dinatural. -/
theorem psi_dinat {A B : C} (f : A ⟶ B) (p : Z ⟶ V) :
    psi γ V A p ≫ (f ▷ V) ▷ Aᵛ = psi γ V B p ≫ (B ⊗ V) ◁ rightAdjointMate f := by
  unfold psi
  rw [Category.assoc, ← comp_whiskerRight, whisker_exchange, comp_whiskerRight,
    ← Category.assoc, pre_dinat, Category.assoc, whisker_exchange, Category.assoc]

/-- Frobenius reciprocity `Hom(W ⊗ L, A) ⟶ Hom(A* ⊗ W, L*)` for arbitrary objects. -/
def frobGen (A : C) {W L : C} (t : W ⊗ L ⟶ A) : Aᵛ ⊗ W ⟶ Lᵛ :=
  𝟙 _ ⊗≫ Aᵛ ◁ W ◁ η_ L Lᵛ ⊗≫ Aᵛ ◁ t ▷ Lᵛ ⊗≫ ε_ A Aᵛ ▷ Lᵛ ⊗≫ 𝟙 _

omit [HasFinitelyManySimples C] in
/-- `frobG` is a special case of `frobGen`. -/
theorem frobG_eq_frobGen {i j : SimpleClass C} {W : C} (u : W ⊗ j.rep ⟶ i.rep) :
    frobG u = frobGen i.rep u := rfl

omit [HasFinitelyManySimples C] in
/-- `frobGen` is dinatural. -/
theorem rightAdjointMate_whiskerRight_frobGen {A B W L : C} (f : A ⟶ B) (t : W ⊗ L ⟶ A) :
    rightAdjointMate f ▷ W ≫ frobGen A t = frobGen B (t ≫ f) := by
  unfold frobGen
  calc
    _ = 𝟙 _ ⊗≫ (rightAdjointMate f ▷ (W ⊗ 𝟙_ C) ≫ Aᵛ ◁ (W ◁ η_ L Lᵛ)) ⊗≫ Aᵛ ◁ t ▷ Lᵛ ⊗≫
          ε_ A Aᵛ ▷ Lᵛ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Bᵛ ◁ (W ◁ η_ L Lᵛ) ⊗≫ (rightAdjointMate f ▷ ((W ⊗ L) ⊗ Lᵛ) ≫ Aᵛ ◁ (t ▷ Lᵛ)) ⊗≫
          ε_ A Aᵛ ▷ Lᵛ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Bᵛ ◁ (W ◁ η_ L Lᵛ) ⊗≫ Bᵛ ◁ (t ▷ Lᵛ) ⊗≫
          (rightAdjointMate f ▷ A ≫ ε_ A Aᵛ) ▷ Lᵛ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [rightAdjointMate_comp_evaluation]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal

omit [HasFinitelyManySimples C] in
/-- `frobGen` is additive. -/
theorem frobGen_sum (A : C) {W L : C} {ι : Type*} (s : Finset ι) (t : ι → (W ⊗ L ⟶ A)) :
    frobGen A (∑ x ∈ s, t x) = ∑ x ∈ s, frobGen A (t x) := by
  have h : ∀ t : W ⊗ L ⟶ A, frobGen A t = (𝟙 _ ⊗≫ Aᵛ ◁ W ◁ η_ L Lᵛ ⊗≫ 𝟙 _ :
      Aᵛ ⊗ W ⟶ Aᵛ ⊗ ((W ⊗ L) ⊗ Lᵛ)) ≫ Aᵛ ◁ t ▷ Lᵛ ≫ (𝟙 _ ⊗≫ ε_ A Aᵛ ▷ Lᵛ ⊗≫ 𝟙 _) := by
    intro t; unfold frobGen; monoidal
  simp only [h, CategoryTheory.sum_whiskerRight, CategoryTheory.whiskerLeft_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]

omit [HasFinitelyManySimples C] in
/-- A morphism `t` is recovered from `frobGen t`. -/
theorem eq_of_frobGen (A : C) {W L : C} (t : W ⊗ L ⟶ A) :
    t = 𝟙 _ ⊗≫ η_ A Aᵛ ▷ (W ⊗ L) ⊗≫ A ◁ frobGen A t ▷ L ⊗≫ A ◁ ε_ L Lᵛ ⊗≫ 𝟙 _ := by
  calc t = 𝟙 _ ⊗≫ W ◁ (η_ L Lᵛ ▷ L ⊗≫ L ◁ ε_ L Lᵛ) ⊗≫ t := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η_ L Lᵛ ▷ L ⊗≫ ((W ⊗ L) ◁ ε_ L Lᵛ ≫ t ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η_ L Lᵛ ▷ L ⊗≫ t ▷ (Lᵛ ⊗ L) ⊗≫
          (η_ A Aᵛ ▷ A ⊗≫ A ◁ ε_ A Aᵛ) ▷ (Lᵛ ⊗ L) ⊗≫ A ◁ ε_ L Lᵛ ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η_ L Lᵛ ▷ L ⊗≫
          (𝟙_ C ◁ (t ▷ (Lᵛ ⊗ L)) ≫ η_ A Aᵛ ▷ (A ⊗ (Lᵛ ⊗ L))) ⊗≫
          A ◁ ε_ A Aᵛ ▷ (Lᵛ ⊗ L) ⊗≫ A ◁ ε_ L Lᵛ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (W ◁ η_ L Lᵛ ▷ L) ≫ η_ A Aᵛ ▷ (W ⊗ ((L ⊗ Lᵛ) ⊗ L))) ⊗≫
          (A ⊗ Aᵛ) ◁ (t ▷ (Lᵛ ⊗ L)) ⊗≫
          A ◁ ε_ A Aᵛ ▷ (Lᵛ ⊗ L) ⊗≫ A ◁ ε_ L Lᵛ ⊗≫ 𝟙 _ := by
          conv_lhs => rw [whisker_exchange]
          monoidal
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      unfold frobGen
      monoidal

omit [HasFinitelyManySimples C] in
/-- `frobGen` is injective on nonzero morphisms. -/
theorem frobGen_ne_zero (A : C) {W L : C} (t : W ⊗ L ⟶ A) (ht : t ≠ 0) : frobGen A t ≠ 0 := by
  intro h
  apply ht
  rw [eq_of_frobGen A t, h]
  simp [monoidalComp]

/-- The key identity for the adjunction. -/
theorem pre_frobGen (W L : C) :
    (𝟙 _ ⊗≫ pre γ (W ⊗ L) ▷ W ⊗≫ ((W ⊗ L) ⊗ Z) ◁ frobGen (W ⊗ L) (𝟙 (W ⊗ L)) ⊗≫ 𝟙 _ :
      Z ⊗ W ⟶ W ⊗ ((L ⊗ Z) ⊗ Lᵛ)) = (γ.β W).hom ⊗≫ W ◁ pre γ L ⊗≫ 𝟙 _ := by
  set B := W ⊗ L
  set K : Z ⊗ W ⟶ B ⊗ (Z ⊗ Lᵛ) := 𝟙 _ ⊗≫ Z ◁ W ◁ η_ L Lᵛ ⊗≫ (γ.β B).hom ▷ Lᵛ ⊗≫ 𝟙 _ with hK
  set ηW : W ⟶ W ⊗ (L ⊗ Lᵛ) := (ρ_ W).inv ≫ W ◁ η_ L Lᵛ with hηW
  have hev := Center.halfBraiding_inv_evaluation γ B
  calc
    _ = 𝟙 _ ⊗≫ η_ B Bᵛ ▷ (Z ⊗ W) ⊗≫ ((B ◁ (γ.β Bᵛ).inv) ▷ W ≫ (B ⊗ (Z ⊗ Bᵛ)) ◁ ηW) ⊗≫
          B ◁ Z ◁ ε_ B Bᵛ ▷ Lᵛ ⊗≫ 𝟙 _ := by
      simp only [pre, frobGen, hηW, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ η_ B Bᵛ ▷ (Z ⊗ W) ⊗≫ (B ⊗ (Bᵛ ⊗ Z)) ◁ ηW ⊗≫
          B ◁ ((γ.β Bᵛ).inv ▷ B ⊗≫ Z ◁ ε_ B Bᵛ) ▷ Lᵛ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ B Bᵛ ▷ (Z ⊗ W) ≫ (B ⊗ Bᵛ) ◁ K) ⊗≫ B ◁ ε_ B Bᵛ ▷ (Z ⊗ Lᵛ) ⊗≫ 𝟙 _ := by
      rw [hev, hK, hηW]; simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = 𝟙 _ ⊗≫ K ⊗≫ (η_ B Bᵛ ▷ B ⊗≫ B ◁ ε_ B Bᵛ) ▷ (Z ⊗ Lᵛ) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ W ◁ η_ L Lᵛ ⊗≫ ((γ.β W).hom ▷ L ⊗≫ W ◁ (γ.β L).hom) ▷ Lᵛ ⊗≫ 𝟙 _ := by
      have hz : (η_ B Bᵛ ▷ B ⊗≫ B ◁ ε_ B Bᵛ) = ⊗𝟙.hom := by
        calc _ = η_ B Bᵛ ▷ B ≫ (α_ _ _ _).hom ≫ B ◁ ε_ B Bᵛ := by monoidal
          _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
      rw [hz, hK, γ.monoidal]
      simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ ((γ.β W).hom ▷ 𝟙_ C ≫ (W ⊗ Z) ◁ η_ L Lᵛ) ⊗≫ W ◁ (γ.β L).hom ▷ Lᵛ ⊗≫ 𝟙 _ := by
      calc _ = 𝟙 _ ⊗≫ ((Z ⊗ W) ◁ η_ L Lᵛ ≫ (γ.β W).hom ▷ (L ⊗ Lᵛ)) ⊗≫
              W ◁ (γ.β L).hom ▷ Lᵛ ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]
    _ = (γ.β W).hom ⊗≫ W ◁ (𝟙 _ ⊗≫ Z ◁ η_ L Lᵛ ⊗≫ (γ.β L).hom ▷ Lᵛ ⊗≫ 𝟙 _ :
          Z ⟶ L ⊗ (Z ⊗ Lᵛ)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [coevaluation_halfBraiding]; simp only [pre]; monoidal

/-- The key identity for the adjunction, with `p`. -/
theorem psi_frobGen (W L : C) (p : Z ⟶ V) :
    (𝟙 _ ⊗≫ psi γ V (W ⊗ L) p ▷ W ⊗≫ ((W ⊗ L) ⊗ V) ◁ frobGen (W ⊗ L) (𝟙 (W ⊗ L)) ⊗≫ 𝟙 _ :
      Z ⊗ W ⟶ W ⊗ ((L ⊗ V) ⊗ Lᵛ)) = (γ.β W).hom ≫ W ◁ psi γ V L p := by
  have h := pre_frobGen γ W L
  calc
    _ = 𝟙 _ ⊗≫ pre γ (W ⊗ L) ▷ W ⊗≫ (((W ⊗ L) ◁ p) ▷ ((W ⊗ L)ᵛ ⊗ W) ≫
          ((W ⊗ L) ⊗ V) ◁ frobGen (W ⊗ L) (𝟙 (W ⊗ L))) ⊗≫ 𝟙 _ := by
      simp only [psi, comp_whiskerRight]; monoidal
    _ = (𝟙 _ ⊗≫ pre γ (W ⊗ L) ▷ W ⊗≫ ((W ⊗ L) ⊗ Z) ◁ frobGen (W ⊗ L) (𝟙 (W ⊗ L)) ⊗≫ 𝟙 _ :
          Z ⊗ W ⟶ W ⊗ ((L ⊗ Z) ⊗ Lᵛ)) ⊗≫ W ◁ ((L ◁ p) ▷ Lᵛ) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; simp only [psi, MonoidalCategory.whiskerLeft_comp]; monoidal

/-- `psi` followed by a component. -/
theorem psi_comp' {j l : SimpleClass C} {W : C} (p : Z ⟶ V) (v : j.rep ⟶ W ⊗ l.rep)
    (u : W ⊗ l.rep ⟶ j.rep) :
    psi γ V j.rep p ▷ W ≫ comp' V v u = 𝟙 _ ⊗≫ psi γ V (W ⊗ l.rep) p ▷ W ⊗≫
      ((W ⊗ l.rep) ⊗ V) ◁ frobGen (W ⊗ l.rep) (u ≫ v) ⊗≫ 𝟙 _ := by
  rw [← rightAdjointMate_whiskerRight_frobGen, comp', frobG_eq_frobGen]
  calc
    _ = 𝟙 _ ⊗≫ (psi γ V j.rep p ≫ (v ▷ V) ▷ j.repᵛ) ▷ W ⊗≫
          ((W ⊗ l.rep) ⊗ V) ◁ frobGen j.rep u ⊗≫ 𝟙 _ := by
      simp only [comp_whiskerRight]; monoidal
    _ = _ := by
      rw [psi_dinat]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal

/-- Morphisms into `W ⊗ I(V)` are determined by their components. -/
theorem comp_eq_zero_whisker {X W : C} {f g : X ⟶ W ⊗ obj V}
    (h : ∀ l, f ≫ W ◁ biproduct.π (summand V) l = g ≫ W ◁ biproduct.π (summand V) l) : f = g := by
  have key : ∀ f : X ⟶ W ⊗ obj V,
      f = ∑ l, (f ≫ W ◁ biproduct.π (summand V) l) ≫ W ◁ biproduct.ι (summand V) l := by
    intro f
    conv_lhs => rw [← Category.comp_id f, ← MonoidalCategory.whiskerLeft_id, ← biproduct.total]
    simp only [CategoryTheory.whiskerLeft_sum, Preadditive.comp_sum,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [key f, key g]
  simp only [h]

/-- The morphism `Z ⟶ I(V)` attached to `p : F(Z) ⟶ V`. -/
def phi (p : Z ⟶ V) : Z ⟶ obj V := biproduct.lift fun j => psi γ V j.rep p

/-- The components of `phi`. -/
theorem phi_π (p : Z ⟶ V) (j : SimpleClass C) :
    phi γ V p ≫ biproduct.π (summand V) j = psi γ V j.rep p := biproduct.lift_π _ _

/-- Morphisms into `I(V)` are determined by their components. -/
theorem obj_hom_ext {X : C} {f g : X ⟶ obj V}
    (h : ∀ j, f ≫ biproduct.π (summand V) j = g ≫ biproduct.π (summand V) j) : f = g :=
  biproduct.hom_ext _ _ h

/-- `phi` commutes with the half-braidings. -/
theorem phi_comm (p : Z ⟶ V) (W : C) :
    phi γ V p ▷ W ≫ σ k V W = (γ.β W).hom ≫ W ◁ phi γ V p := by
  apply comp_eq_zero_whisker
  intro l
  have hphi : phi γ V p = ∑ j, psi γ V j.rep p ≫ biproduct.ι (summand V) j :=
    biproduct.lift_eq
  calc _ = ∑ j, psi γ V j.rep p ▷ W ≫ comp k V W j l := by
        rw [hphi, CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comp_whiskerRight, Category.assoc, Category.assoc, ι_σ_π]
    _ = ∑ j, ∑ a, (𝟙 _ ⊗≫ psi γ V (W ⊗ l.rep) p ▷ W ⊗≫ ((W ⊗ l.rep) ⊗ V) ◁
          frobGen (W ⊗ l.rep) ((Decomp.choose (W ⊗ l.rep)).u j a ≫
            (Decomp.choose (W ⊗ l.rep)).v j a) ⊗≫ 𝟙 _ : Z ⊗ W ⟶ W ⊗ summand V l) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun a _ => psi_comp' γ V p _ _
    _ = (𝟙 _ ⊗≫ psi γ V (W ⊗ l.rep) p ▷ W ⊗≫ ((W ⊗ l.rep) ⊗ V) ◁
          frobGen (W ⊗ l.rep) (𝟙 (W ⊗ l.rep)) ⊗≫ 𝟙 _ : Z ⊗ W ⟶ W ⊗ summand V l) := by
        rw [← (Decomp.choose (W ⊗ l.rep)).sum_eq, frobGen_sum]
        simp only [frobGen_sum, CategoryTheory.whiskerLeft_sum, monoidalComp,
          Preadditive.comp_sum, Preadditive.sum_comp]
    _ = _ := by
        rw [psi_frobGen, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, phi, biproduct.lift_π]

/-- Collapsing the summand at `𝟙`. -/
def collapse : ((𝟙_ C) ⊗ V) ⊗ (𝟙_ C)ᵛ ⟶ V :=
  𝟙 _ ⊗≫ V ◁ (ρ_ (𝟙_ C)ᵛ).inv ⊗≫ V ◁ ε_ (𝟙_ C) (𝟙_ C)ᵛ ⊗≫ 𝟙 _

/-- `psi` at `𝟙` has a left inverse. -/
theorem psi_unit_collapse (p : Z ⟶ V) : psi γ V (𝟙_ C) p ≫ collapse V = p := by
  set g : (𝟙_ C)ᵛ ⟶ 𝟙_ C := (ρ_ _).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᵛ with hg
  have hinv : (γ.β (𝟙_ C)).inv = (λ_ Z).hom ≫ (ρ_ Z).inv := by
    apply Iso.inv_ext; rw [Center.halfBraiding_unit]; simp
  have hn := Center.halfBraiding_inv_naturality γ g
  rw [hinv] at hn
  calc
    _ = 𝟙 _ ⊗≫ η_ (𝟙_ C) (𝟙_ C)ᵛ ▷ Z ⊗≫ 𝟙_ C ◁ ((γ.β (𝟙_ C)ᵛ).inv ≫ Z ◁ g) ⊗≫ p := by
      simp only [psi, pre, collapse, hg, MonoidalCategory.whiskerLeft_comp]
      calc _ = 𝟙 _ ⊗≫ η_ (𝟙_ C) (𝟙_ C)ᵛ ▷ Z ⊗≫ 𝟙_ C ◁ (γ.β (𝟙_ C)ᵛ).inv ⊗≫
              ((𝟙_ C ◁ p) ▷ (𝟙_ C)ᵛ ≫ (𝟙_ C ⊗ V) ◁ ((ρ_ _).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᵛ)) ⊗≫ 𝟙 _ := by
            simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
        _ = _ := by rw [← whisker_exchange]; simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (𝟙_ C) (𝟙_ C)ᵛ ≫ 𝟙_ C ◁ g) ▷ Z ⊗≫ p := by
      rw [← hn]; simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = _ := by
      have hz : η_ (𝟙_ C) (𝟙_ C)ᵛ ≫ 𝟙_ C ◁ g = (λ_ _).inv := by
        have := ExactPairing.evaluation_coevaluation (𝟙_ C) (𝟙_ C)ᵛ
        have h1 : η_ (𝟙_ C) (𝟙_ C)ᵛ ≫ 𝟙_ C ◁ g = (λ_ _).inv ≫ (η_ (𝟙_ C) (𝟙_ C)ᵛ ▷ 𝟙_ C ≫
            (α_ _ _ _).hom ≫ 𝟙_ C ◁ ε_ (𝟙_ C) (𝟙_ C)ᵛ) := by
          rw [hg]; simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
        rw [h1, this]; monoidal
      rw [hz]; monoidal

variable (k) in
include k in
/-- `phi` is injective. -/
theorem phi_ne_zero (p : Z ⟶ V) (hp : p ≠ 0) : phi γ V p ≠ 0 := by
  have : Simple (𝟙_ C) := IsWeakFusion.simple_unit (k := k)
  set θ := SimpleClass.repIso (𝟙_ C)
  intro h0
  have h1 : psi γ V (SimpleClass.mk (𝟙_ C)).rep p = 0 := by
    have := congrArg (· ≫ biproduct.π (summand V) (SimpleClass.mk (𝟙_ C))) h0
    simpa [phi] using this
  have h2 := psi_dinat γ V θ.hom p
  rw [h1, zero_comp] at h2
  have : IsIso (rightAdjointMate θ.hom) := isIso_pairingMate θ.hom
  have h3 : psi γ V (𝟙_ C) p = 0 := (cancel_mono ((𝟙_ C ⊗ V) ◁ rightAdjointMate θ.hom)).1
    (by rw [← h2, zero_comp])
  exact hp (by rw [← psi_unit_collapse γ V p, h3, zero_comp])

/-! ### The summand at `𝟙` -/

omit [HasFinitelyManySimples C] in
/-- A zigzag identity for the dual of `𝟙`. -/
theorem coev_unit_comp :
    η_ (𝟙_ C) (𝟙_ C)ᵛ ≫ 𝟙_ C ◁ ((ρ_ (𝟙_ C)ᵛ).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᵛ) = (λ_ _).inv := by
  have := ExactPairing.evaluation_coevaluation (𝟙_ C) (𝟙_ C)ᵛ
  have h1 : η_ (𝟙_ C) (𝟙_ C)ᵛ ≫ 𝟙_ C ◁ ((ρ_ (𝟙_ C)ᵛ).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᵛ) =
      (λ_ _).inv ≫ (η_ (𝟙_ C) (𝟙_ C)ᵛ ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ ε_ (𝟙_ C) (𝟙_ C)ᵛ) := by
    simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
  rw [h1, this]; monoidal

section Unit

variable [Simple (𝟙_ C)]

omit [HasFinitelyManySimples C] in
/-- The evaluation of `𝟙` is an isomorphism. -/
theorem isIso_unit_eval : IsIso ((ρ_ (𝟙_ C)ᵛ).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᵛ) := by
  refine isIso_of_hom_simple fun h0 => ?_
  have := coev_unit_comp (C := C)
  rw [h0, MonoidalPreadditive.whiskerLeft_zero, comp_zero] at this
  exact id_ne_zero (𝟙_ C) (by rw [← Iso.inv_hom_id (λ_ (𝟙_ C)), ← this, zero_comp])

omit [HasFinitelyManySimples C] in
/-- `collapse` as a composite of isomorphisms. -/
theorem collapse_eq : collapse V =
    (λ_ V).hom ▷ (𝟙_ C)ᵛ ≫ V ◁ ((ρ_ (𝟙_ C)ᵛ).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᵛ) ≫ (ρ_ V).hom := by
  unfold collapse; simp only [MonoidalCategory.whiskerLeft_comp]; monoidal

/-- The class of the unit object. -/
abbrev unitClass : SimpleClass C := SimpleClass.mk (𝟙_ C)

instance : IsIso (rightAdjointMate (SimpleClass.repIso (𝟙_ C)).hom) :=
  isIso_pairingMate (SimpleClass.repIso (𝟙_ C)).hom

/-- The isomorphism from the summand at `𝟙` of the induced object to `V`. -/
def cu : summand V unitClass ⟶ V :=
  ((SimpleClass.repIso (𝟙_ C)).hom ▷ V) ▷ (unitClass.rep)ᵛ ≫
    (𝟙_ C ⊗ V) ◁ inv (rightAdjointMate (SimpleClass.repIso (𝟙_ C)).hom) ≫ collapse V

instance : IsIso (cu V) := by
  have := isIso_unit_eval (C := C)
  unfold cu
  rw [collapse_eq]
  infer_instance

/-- `cu` is a left inverse of `psi` at the class of `𝟙`. -/
theorem psi_cu (p : Z ⟶ V) : psi γ V (unitClass (C := C)).rep p ≫ cu V = p := by
  unfold cu
  rw [← Category.assoc, psi_dinat, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, psi_unit_collapse]

/-- `psi` at the class of `𝟙` is inverse to composition with `cu`. -/
theorem psi_comp_cu (q : Z ⟶ summand V unitClass) :
    psi γ V (unitClass (C := C)).rep (q ≫ cu V) = q := by
  rw [← cancel_mono (cu V), psi_cu]

/-- The isomorphism `X_j ≅ X_j ⊗ X_𝟙`. -/
def θr (j : SimpleClass C) : j.rep ≅ j.rep ⊗ (unitClass (C := C)).rep :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (SimpleClass.repIso (𝟙_ C)).symm

/-- The component at `W = X_j` from `j` to the class of `𝟙`. -/
theorem comp_unitClass_self (j : SimpleClass C) :
    comp k V j.rep j unitClass = comp' V (θr j).hom (θr j).inv := by
  rw [comp_eq V j.rep j unitClass (Decomp.choose _)]
  change ∑ a, compBilin (k := k) V j unitClass j.rep j.rep _ _ = _
  rw [Decomp.sum_bilin_eq_of_iso (k := k) _ j (θr j)]
  rfl

/-- The other components at `W = X_j` into the class of `𝟙` vanish. -/
theorem comp_unitClass_ne {i j : SimpleClass C} (hij : i ≠ j) :
    comp k V j.rep i unitClass = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  have hv : (Decomp.choose (j.rep ⊗ (unitClass (C := C)).rep)).v i a = 0 := by
    rw [← cancel_mono (θr j).inv, zero_comp]
    by_contra hne
    exact hij ((SimpleClass.eq_iff i j).2 ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hne)⟩)
  change compBilin (k := k) V i unitClass j.rep j.rep _ _ = 0
  rw [hv, map_zero, LinearMap.zero_apply]

/-- The morphism `𝟙 ⟶ X_𝟙*`. -/
def κ : 𝟙_ C ⟶ (unitClass (C := C)).repᵛ :=
  η_ _ _ ≫ (SimpleClass.repIso (𝟙_ C)).hom ▷ _ ≫ (λ_ _).hom

variable (k) in
include k in
/-- `κ` is a monomorphism. -/
theorem mono_κ : Mono (κ (C := C)) := by
  refine mono_of_ne_zero_from_simple fun h0 => coevaluation_ne_zero k (unitClass (C := C)).rep ?_
  rw [← cancel_mono ((SimpleClass.repIso (𝟙_ C)).hom ▷ _ ≫ (λ_ _).hom), zero_comp]
  exact h0

/-- `frobG` of `θr`. -/
theorem frobG_θr_inv (j : SimpleClass C) :
    frobG (θr j).inv = 𝟙 _ ⊗≫ ε_ j.rep j.repᵛ ⊗≫ κ := by
  set g' : 𝟙_ C ⟶ 𝟙_ C ⊗ (unitClass (C := C)).repᵛ :=
    η_ _ _ ≫ (SimpleClass.repIso (𝟙_ C)).hom ▷ (unitClass (C := C)).repᵛ with hg'
  calc
    _ = 𝟙 _ ⊗≫ ((j.repᵛ ⊗ j.rep) ◁ g' ≫ ε_ j.rep j.repᵛ ▷ (𝟙_ C ⊗ (unitClass (C := C)).repᵛ)) ⊗≫
          𝟙 _ := by
      simp only [frobG, θr, hg', Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ (ε_ j.rep j.repᵛ ▷ 𝟙_ C ≫ 𝟙_ C ◁ g') ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp only [κ, hg', MonoidalCategory.whiskerLeft_comp]; monoidal

/-- The component `comp'` of `θr`, factored through the evaluation. -/
theorem comp'_θr (j : SimpleClass C) :
    comp' V (θr j).hom (θr j).inv =
      (𝟙 _ ⊗≫ (j.rep ⊗ V) ◁ ε_ j.rep j.repᵛ ⊗≫ 𝟙 _ : summand V j ⊗ j.rep ⟶ j.rep ⊗ V) ≫
        ((θr j).hom ▷ V ≫ (ρ_ _).inv ≫ ((j.rep ⊗ (unitClass (C := C)).rep) ⊗ V) ◁ κ ≫
          (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom) := by
  unfold comp'
  rw [frobG_θr_inv]
  calc
    _ = 𝟙 _ ⊗≫ ((θr j).hom ▷ V ▷ (j.repᵛ ⊗ j.rep) ≫
          ((j.rep ⊗ (unitClass (C := C)).rep) ⊗ V) ◁ ε_ j.rep j.repᵛ) ⊗≫
            ((j.rep ⊗ (unitClass (C := C)).rep) ⊗ V) ◁ κ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable (k) in
include k in
/-- A monomorphism used in `eq_zero_of_unit_component`. -/
theorem mono_θr_κ (j : SimpleClass C) : Mono ((θr j).hom ▷ V ≫ (ρ_ _).inv ≫
    ((j.rep ⊗ (unitClass (C := C)).rep) ⊗ V) ◁ κ ≫ (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom) := by
  have := mono_κ k (C := C)
  infer_instance

/-- A morphism into `I(V)` commuting with the half-braidings vanishes if its component at `𝟙`
vanishes. -/
theorem eq_zero_of_unit_component {X : C} (γ : HalfBraiding X) (f : X ⟶ obj V)
    (hf : ∀ W, f ▷ W ≫ σ k V W = (γ.β W).hom ≫ W ◁ f)
    (h : f ≫ biproduct.π (summand V) unitClass = 0) : f = 0 := by
  refine biproduct.hom_ext _ _ fun j => ?_
  rw [zero_comp]
  have := mono_θr_κ k V j
  set x := f ≫ biproduct.π (summand V) j with hx
  have h1 : f ▷ j.rep ≫ σ k V j.rep ≫ j.rep ◁ biproduct.π (summand V) unitClass = 0 := by
    rw [← Category.assoc, hf, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  have hφ : f = ∑ j', (f ≫ biproduct.π (summand V) j') ≫ biproduct.ι (summand V) j' := by
    conv_lhs => rw [← Category.comp_id f, ← biproduct.total]
    simp only [Preadditive.comp_sum, Category.assoc]
  have h2 : f ▷ j.rep ≫ σ k V j.rep ≫ j.rep ◁ biproduct.π (summand V) unitClass =
      x ▷ j.rep ≫ comp k V j.rep j unitClass := by
    conv_lhs => rw [hφ]
    simp only [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight,
      Category.assoc, ι_σ_π]
    rw [Fintype.sum_eq_single j (fun j' hj' => by rw [comp_unitClass_ne V hj']; simp), hx,
      comp_whiskerRight, Category.assoc]
  rw [h2, comp_unitClass_self, comp'_θr, ← Category.assoc] at h1
  have h3 := (cancel_mono _).1 (h1.trans (zero_comp).symm)
  apply Center.ext_evaluation
  rw [show (0 : X ⟶ summand V j) ▷ j.rep = 0 from MonoidalPreadditive.zero_whiskerRight]
  calc _ =
        (x ▷ j.rep ≫ (𝟙 _ ⊗≫ (j.rep ⊗ V) ◁ ε_ j.rep j.repᵛ ⊗≫ 𝟙 _ :
          summand V j ⊗ j.rep ⟶ j.rep ⊗ V)) ≫ (ρ_ _).inv := by monoidal
    _ = _ := by rw [h3]; simp [monoidalComp]

end Unit


end Adjunction

/-! ### The induction morphisms and finiteness -/

section Finite

variable (V : C)

/-- The morphism `Z ⟶ I(V)` in the center attached to `p : F(Z) ⟶ V`. -/
def phiHom (Z : CategoryTheory.Center C) (p : Z.1 ⟶ V) : Z ⟶ induced k V :=
  CategoryTheory.Center.Hom.mk (phi Z.2 V p) (fun W => phi_comm Z.2 V p W)

variable (k) in
include k in
/-- If the center is semisimple, it has only finitely many simple objects up to isomorphism. -/
theorem hasFinitelyManySimples_center [IsSemisimple (CategoryTheory.Center C)] :
    HasFinitelyManySimples (CategoryTheory.Center C) := by
  classical
  choose n S hS e using fun i : SimpleClass C =>
    IsSemisimple.exists_iso_biproduct (induced k i.rep)
  let I := Σ i : SimpleClass C, Fin (n i)
  let eI := Fintype.equivFin I
  refine ⟨⟨Fintype.card I, fun m => S (eI.symm m).1 (eI.symm m).2, fun Z hZ => ?_⟩⟩
  -- A nonzero morphism from `F(Z)` to a simple object.
  have hZ1 : 𝟙 Z.1 ≠ 0 := fun h => id_ne_zero Z (CategoryTheory.Center.ext _ _ h)
  obtain ⟨i, a, hp⟩ : ∃ i a, (Decomp.choose Z.1).u i a ≠ 0 := by
    by_contra h
    push Not at h
    apply hZ1
    rw [← (Decomp.choose Z.1).sum_eq]
    simp [h]
  set f := phiHom (k := k) i.rep Z ((Decomp.choose Z.1).u i a)
  have hf : f ≠ 0 := fun h0 => phi_ne_zero k Z.2 i.rep _ hp
    (congrArg CategoryTheory.Center.Hom.f h0)
  obtain ⟨ei⟩ := e i
  obtain ⟨m, hm⟩ : ∃ m, f ≫ ei.hom ≫ biproduct.π (S i) m ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    rw [← cancel_mono ei.hom, zero_comp]
    exact biproduct.hom_ext _ _ fun m => by simpa using h m
  have := hS i m
  refine ⟨eI ⟨i, m⟩, ⟨?_⟩⟩
  show Z ≅ S (eI.symm (eI ⟨i, m⟩)).1 (eI.symm (eI ⟨i, m⟩)).2
  rw [Equiv.symm_apply_apply]
  exact @asIso _ _ _ _ _ (isIso_of_hom_simple hm)

variable (k) in
include k in
/-- Every simple object of the center is a subobject of `I(X_j)` for some simple object `X_j`
[MT, Lemma 4.2]. -/
theorem exists_mono_induced (Z : CategoryTheory.Center C) [Simple Z] :
    ∃ (j : SimpleClass C) (f : Z ⟶ induced k j.rep), Mono f := by
  classical
  have hZ1 : 𝟙 Z.1 ≠ 0 := fun h => id_ne_zero Z (CategoryTheory.Center.ext _ _ h)
  obtain ⟨i, a, hp⟩ : ∃ i a, (Decomp.choose Z.1).u i a ≠ 0 := by
    by_contra h
    push Not at h
    apply hZ1
    rw [← (Decomp.choose Z.1).sum_eq]
    simp [h]
  exact ⟨i, phiHom (k := k) i.rep Z ((Decomp.choose Z.1).u i a), mono_of_ne_zero_from_simple
    fun h0 => phi_ne_zero k Z.2 i.rep _ hp (congrArg CategoryTheory.Center.Hom.f h0)⟩

end Finite

/-! ### The adjunction bijection -/

section Bijection

variable [Simple (𝟙_ C)]

/-- `phi` is a left inverse of taking the component at `𝟙`. -/
theorem phi_comp_cu {X : C} (γ : HalfBraiding X) (f : X ⟶ obj V)
    (hf : ∀ W, f ▷ W ≫ σ k V W = (γ.β W).hom ≫ W ◁ f) :
    phi γ V (f ≫ biproduct.π (summand V) unitClass ≫ cu V) = f := by
  refine (sub_eq_zero.mp (eq_zero_of_unit_component (k := k) V γ _ (fun W => ?_) ?_)).symm
  · rw [sub_whiskerRight, Preadditive.sub_comp, whiskerLeft_sub, Preadditive.comp_sub, hf,
      phi_comm]
  · rw [Preadditive.sub_comp, phi, biproduct.lift_π, ← Category.assoc f, psi_comp_cu, sub_self]

/-- The adjunction `Hom_{Z(C)}(Z, I(V)) ≃ Hom_C(F(Z), V)` [EGNO, Section 9.2]. -/
def adjEquiv (Zc : CategoryTheory.Center C) : (Zc ⟶ induced k V) ≃ (Zc.1 ⟶ V) where
  toFun φ := φ.f ≫ biproduct.π (summand V) unitClass ≫ cu V
  invFun p := phiHom (k := k) V Zc p
  left_inv φ := CategoryTheory.Center.ext _ _ (phi_comp_cu V Zc.2 φ.f φ.comm)
  right_inv p := by
    change phi Zc.2 V p ≫ _ ≫ _ = p
    rw [phi, biproduct.lift_π_assoc, psi_cu]

/-- `phi` is natural in `V`. -/
theorem phi_comp_imap {X : C} (γ : HalfBraiding X) {V' : C} (p : X ⟶ V) (g : V ⟶ V') :
    phi γ V' (p ≫ g) = phi γ V p ≫ imap g := by
  refine biproduct.hom_ext _ _ fun j => ?_
  simp only [phi, imap, biproduct.lift_π, Category.assoc, biproduct.map_π, biproduct.lift_π_assoc,
    psi, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

variable (k) in
/-- The forgetful functor is left adjoint to induction [EGNO, Section 9.2]. -/
def adjunction : CategoryTheory.Center.forget C ⊣ inductionFunctor k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Zc V => (adjEquiv V Zc).symm
      homEquiv_naturality_left_symm := fun f g => by
        change (f ≫ g).f ≫ _ ≫ _ = f.f ≫ g.f ≫ _ ≫ _
        rw [CategoryTheory.Center.comp_f, Category.assoc]
      homEquiv_naturality_right := fun f g => CategoryTheory.Center.ext _ _ (phi_comp_imap _ _ f g) }

/-- The inverse of the adjunction bijection takes the component at the summand of `𝟙`. -/
theorem adjunction_homEquiv_symm_apply (Z : CategoryTheory.Center C) (V : C)
    (φ : Z ⟶ induced k V) :
    ((adjunction k).homEquiv Z V).symm φ = φ.f ≫ biproduct.π (summand V) unitClass ≫ cu V := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end Bijection

section WeakFusion

variable [PivotalCategory C]

omit [HasFinitelyManySimples C] in
variable (k) in
/-- The center of a pivotal fusion category `C` with `dim(C) ≠ 0` is a weak fusion category
[MT, Theorem 2.1], [BV, Corollary 2.3]. -/
theorem isWeakFusion_center (hD : Center.globalDim (k := k) (C := C) ≠ 0) :
    IsWeakFusion k (CategoryTheory.Center C) := by
  have : HasFinitelyManySimples C := (inferInstance : IsWeakMultifusion k C).toHasFinitelyManySimples
  have := Center.isSemisimple_center k hD
  exact { toIsSemisimple := this
          toHasFinitelyManySimples := hasFinitelyManySimples_center k
          finiteDimensional_hom := fun X Y => inferInstance
          isScalar_unit := Center.isScalar_unit_center k }

end WeakFusion

/-! ### Induction as a left adjoint -/

section LeftAdjunction

variable [Simple (𝟙_ C)] (V : C)

/-- The left dual `ᘁX_j` of a representative. -/
abbrev ldual (j : SimpleClass C) : C := HasLeftDual.leftDual j.rep

/-- The coevaluation `X_𝟙 ≅ 𝟙 ⟶ ᘁX_j ⊗ X_j`. -/
def vL (j : SimpleClass C) : (unitClass (C := C)).rep ⟶ ldual j ⊗ j.rep :=
  (SimpleClass.repIso (𝟙_ C)).hom ≫ η_ (ldual j) j.rep

/-- Morphisms `X_𝟙 ⟶ ᘁX_j ⊗ X_l` correspond to morphisms `X_j ⟶ X_l`. -/
theorem hom_unit_ldual (j l : SimpleClass C) (v : (unitClass (C := C)).rep ⟶ ldual j ⊗ l.rep) :
    v = (SimpleClass.repIso (𝟙_ C)).hom ≫ tensorLeftHomEquiv _ _ _ _ ((ρ_ j.rep).hom ≫
      ((ρ_ j.rep).inv ≫ (tensorLeftHomEquiv _ _ _ _).symm ((SimpleClass.repIso (𝟙_ C)).inv ≫ v))) := by
  simp

/-- `Hom(X_𝟙, ᘁX_j ⊗ X_j)` is spanned by `vL j`. -/
theorem eq_smul_vL (j : SimpleClass C) (v : (unitClass (C := C)).rep ⟶ ldual j ⊗ j.rep) :
    ∃ c : k, v = c • vL j := by
  have h := hom_unit_ldual j j v
  set m := (ρ_ j.rep).inv ≫ (tensorLeftHomEquiv _ _ _ _).symm ((SimpleClass.repIso (𝟙_ C)).inv ≫ v)
  refine ⟨scal k m, ?_⟩
  rw [h]
  conv_lhs => rw [← scal_smul k m]
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, Linear.comp_smul, Category.comp_id,
    MonoidalLinear.whiskerLeft_smul, vL]
  congr 1
  monoidal

/-- `Hom(X_𝟙, ᘁX_j ⊗ X_l) = 0` for `l ≠ j`. -/
theorem hom_unit_ldual_eq_zero {j l : SimpleClass C} (hlj : l ≠ j)
    (v : (unitClass (C := C)).rep ⟶ ldual j ⊗ l.rep) : v = 0 := by
  have h := hom_unit_ldual j l v
  set m := (ρ_ j.rep).inv ≫ (tensorLeftHomEquiv _ _ _ _).symm ((SimpleClass.repIso (𝟙_ C)).inv ≫ v)
  have hm : m = 0 := by
    by_contra hne
    exact hlj ((SimpleClass.eq_iff l j).2 ⟨(@asIso _ _ _ _ _ (isIso_of_hom_simple hne)).symm⟩)
  rw [h, hm]
  simp [tensorLeftHomEquiv]

/-- The components at `W = ᘁX_j` from the class of `𝟙` to `l ≠ j` vanish. -/
theorem comp_ldual_ne {j l : SimpleClass C} (hlj : l ≠ j) :
    comp k V (ldual j) unitClass l = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  change compBilin (k := k) V unitClass l (ldual j) (ldual j) _ _ = 0
  rw [hom_unit_ldual_eq_zero hlj ((Decomp.choose _).v _ a), map_zero, LinearMap.zero_apply]

variable (k) in
include k in
/-- `vL j` is nonzero. -/
theorem vL_ne_zero (j : SimpleClass C) : vL j ≠ 0 := by
  intro h0
  have h1 : η_ (ldual j) j.rep = 0 := by
    rw [← cancel_epi (SimpleClass.repIso (𝟙_ C)).hom, comp_zero]; exact h0
  have := ExactPairing.coevaluation_evaluation (ldual j) j.rep
  rw [h1, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at this
  apply id_ne_zero j.rep
  rw [← cancel_mono (λ_ j.rep).inv, ← cancel_epi (ρ_ j.rep).hom]
  simp [← this]

variable (k) in
include k in
/-- The component at `W = ᘁX_j` from the class of `𝟙` to `j`. -/
theorem exists_comp_ldual (j : SimpleClass C) :
    ∃ u₀, vL j ≫ u₀ = 𝟙 _ ∧ comp k V (ldual j) unitClass j = comp' V (vL j) u₀ := by
  have := mono_of_ne_zero_from_simple (vL_ne_zero k j)
  obtain ⟨u₀, hu⟩ := exists_retraction (vL j)
  refine ⟨u₀, hu, ?_⟩
  rw [comp_eq V (ldual j) unitClass j (Decomp.choose _)]
  change ∑ a, compBilin (k := k) V unitClass j (ldual j) (ldual j) _ _ = _
  rw [Decomp.sum_bilin_eq_of_line k _ _ (vL j) u₀ hu (eq_smul_vL j)]
  rfl

/-- The component `comp' (vL j) u₀`, moved across the duality `ᘁX_j ⊣ X_j`. -/
theorem symm_comp'_vL (j : SimpleClass C) (u₀ : ldual j ⊗ j.rep ⟶ (unitClass (C := C)).rep) :
    (tensorLeftHomEquiv _ (ldual j) j.rep _).symm (comp' V (vL j) u₀) =
      𝟙 _ ⊗≫ ((j.rep ◁ (SimpleClass.repIso (𝟙_ C)).hom) ▷ V) ▷
        ((unitClass (C := C)).repᵛ ⊗ ldual j) ⊗≫ (j.rep ⊗ V) ◁ frobG u₀ ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ j.rep ◁ (((SimpleClass.repIso (𝟙_ C)).hom ▷ V) ▷
          ((unitClass (C := C)).repᵛ ⊗ ldual j)) ⊗≫
          ((j.rep ◁ η_ (ldual j) j.rep) ▷ V) ▷ ((unitClass (C := C)).repᵛ ⊗ ldual j) ⊗≫
          (((j.rep ⊗ ldual j) ⊗ (j.rep ⊗ V)) ◁ frobG u₀ ≫
            (ε_ (ldual j) j.rep ▷ (j.rep ⊗ V)) ▷ j.repᵛ) ⊗≫ 𝟙 _ := by
      simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, comp', vL, comp_whiskerRight]
      monoidal
    _ = 𝟙 _ ⊗≫ j.rep ◁ (((SimpleClass.repIso (𝟙_ C)).hom ▷ V) ▷
          ((unitClass (C := C)).repᵛ ⊗ ldual j)) ⊗≫
          ((j.rep ◁ η_ (ldual j) j.rep ⊗≫ ε_ (ldual j) j.rep ▷ j.rep) ▷ V) ▷
            ((unitClass (C := C)).repᵛ ⊗ ldual j) ⊗≫ (j.rep ⊗ V) ◁ frobG u₀ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

variable (k) in
include k in
/-- Composition with the component `comp' (vL j) u₀` is injective. -/
theorem eq_zero_of_comp'_vL (j : SimpleClass C) (u₀ : ldual j ⊗ j.rep ⟶ (unitClass (C := C)).rep)
    (h₀ : vL j ≫ u₀ = 𝟙 _) {Y : C} (y : summand V j ⟶ Y)
    (h : comp' V (vL j) u₀ ≫ ldual j ◁ y = 0) : y = 0 := by
  set f := (tensorLeftHomEquiv _ (ldual j) j.rep _).symm (comp' V (vL j) u₀) with hf
  have hu : u₀ ≠ 0 := fun h0 => id_ne_zero (unitClass (C := C)).rep (by rw [← h₀, h0, comp_zero])
  have : Epi (frobG u₀) := epi_of_ne_zero_to_simple (frobGen_ne_zero _ u₀ hu)
  have : Epi f := by rw [hf, symm_comp'_vL]; simp only [monoidalComp]; infer_instance
  have hfy : tensorLeftHomEquiv _ (ldual j) j.rep _ (f ≫ y) = 0 := by
    rw [tensorLeftHomEquiv_naturality, hf, Equiv.apply_symm_apply, h]
  have h0 : f ≫ y = 0 := by
    rw [← (tensorLeftHomEquiv _ (ldual j) j.rep _).symm_apply_apply (f ≫ y), hfy]
    simp [tensorLeftHomEquiv]
  rwa [← cancel_epi f, comp_zero]

variable (k) in
include k in
/-- A morphism out of `I(V)` commuting with the half-braidings vanishes if it vanishes on the
summand of `𝟙`. -/
theorem eq_zero_of_unit_component_left {Y : C} (δ : HalfBraiding Y) (g : obj V ⟶ Y)
    (hg : ∀ W, σ k V W ≫ W ◁ g = g ▷ W ≫ (δ.β W).hom)
    (h : biproduct.ι (summand V) unitClass ≫ g = 0) : g = 0 := by
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [comp_zero]
  obtain ⟨u₀, hu, hc⟩ := exists_comp_ldual k V j
  refine eq_zero_of_comp'_vL k V j u₀ hu _ ?_
  have h1 : biproduct.ι (summand V) unitClass ▷ ldual j ≫ σ k V (ldual j) ≫ ldual j ◁ g = 0 := by
    rw [hg, ← comp_whiskerRight_assoc, h, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  have hg' : g = ∑ l, biproduct.π (summand V) l ≫ biproduct.ι (summand V) l ≫ g := by
    conv_lhs => rw [← Category.id_comp g, ← biproduct.total]
    simp only [Preadditive.sum_comp, Category.assoc]
  rw [hg'] at h1
  simp only [CategoryTheory.whiskerLeft_sum, Preadditive.comp_sum,
    MonoidalCategory.whiskerLeft_comp] at h1
  simp only [← Category.assoc] at h1
  simp only [Category.assoc, ι_σ_π'_assoc] at h1
  rw [Fintype.sum_eq_single j (fun l hl => by rw [comp_ldual_ne V hl, zero_comp])] at h1
  rw [← hc, MonoidalCategory.whiskerLeft_comp]; exact h1

/-- `cu` is natural in `V`. -/
@[reassoc]
theorem cu_natural {V V' : C} (f : V ⟶ V') :
    ((unitClass (C := C)).rep ◁ f) ▷ (unitClass (C := C)).repᵛ ≫ cu V' = cu V ≫ f := by
  simp only [cu, collapse_eq, Category.assoc]
  rw [← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight_assoc]
  rw [← whisker_exchange_assoc]
  rw [← comp_whiskerRight_assoc, leftUnitor_naturality, comp_whiskerRight_assoc]
  rw [← whisker_exchange_assoc f, rightUnitor_naturality]

/-- Restriction of a morphism `I(V) ⟶ Y` of central objects to the summand of `𝟙`. -/
def res (Y : CategoryTheory.Center C) (g : induced k V ⟶ Y) : V ⟶ Y.1 :=
  inv (cu V) ≫ biproduct.ι (summand V) unitClass ≫ g.f

variable (k) in
/-- `res` as a linear map. -/
def resLinear (Y : CategoryTheory.Center C) : (induced k V ⟶ Y) →ₗ[k] (V ⟶ Y.1) where
  toFun := res V Y
  map_add' a b := by
    simp only [res, TensorCategory.Center.add_f]
    erw [Preadditive.comp_add, Preadditive.comp_add]
  map_smul' c a := by
    simp only [res, TensorCategory.Center.smul_f]
    erw [Linear.comp_smul, Linear.comp_smul]
    rfl

variable (k) in
include k in
/-- `res` is injective (`eq_zero_of_unit_component_left`). -/
theorem res_injective (Y : CategoryTheory.Center C) : Function.Injective (res (k := k) V Y) := by
  intro g g' h
  refine sub_eq_zero.mp (CategoryTheory.Center.ext _ _ ?_)
  refine eq_zero_of_unit_component_left k V Y.2 (g - g').f (fun W => ((g - g').comm W).symm) ?_
  simp only [res, cancel_epi] at h
  simp only [TensorCategory.Center.sub_f]
  erw [Preadditive.comp_sub, h, sub_self]

/-- `res` is natural in the central object. -/
theorem res_comp (Y Y' : CategoryTheory.Center C) (g : induced k V ⟶ Y) (h : Y ⟶ Y') :
    res V Y' (g ≫ h) = res V Y g ≫ h.f := by
  simp only [res, CategoryTheory.Center.comp_f, Category.assoc]
  erw [Category.assoc]
  rfl

/-- `res` is natural in `V`. -/
theorem res_imap {V' : C} (f : V ⟶ V') (Y : CategoryTheory.Center C) (g : induced k V' ⟶ Y) :
    res V Y ((inductionFunctor k).map f ≫ g) = f ≫ res V' Y g := by
  change inv (cu V) ≫ biproduct.ι (summand V) unitClass ≫ imap f ≫ g.f = _
  erw [imap, biproduct.ι_map_assoc]
  rw [res, IsIso.inv_comp_eq, ← cu_natural_assoc, IsIso.hom_inv_id_assoc]

/-- The adjunction bijection as a linear equivalence. -/
def adjLinearEquiv (Zc : CategoryTheory.Center C) : (Zc ⟶ induced k V) ≃ₗ[k] (Zc.1 ⟶ V) :=
  { adjEquiv V Zc with
    map_add' a b := by simp [adjEquiv, Preadditive.add_comp]
    map_smul' c a := by simp [adjEquiv, Linear.smul_comp] }

section LeftAdjoint

variable [PivotalCategory C]

variable (k) in
include k in
/-- `res` is bijective: it is injective, and both sides have the same dimension. -/
theorem res_bijective (hD : Center.globalDim (k := k) (C := C) ≠ 0)
    (Y : CategoryTheory.Center C) : Function.Bijective (res (k := k) V Y) := by
  have := Center.isSemisimple_center k hD
  have := isSemisimple_of_isFusion k (C := C)
  refine ⟨res_injective k V Y, ?_⟩
  have h : Module.finrank k (induced k V ⟶ Y) = Module.finrank k (V ⟶ Y.1) := by
    rw [finrank_hom_symm k, (adjLinearEquiv V Y).finrank_eq, finrank_hom_symm k]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := resLinear k V Y) h).mp
    (res_injective k V Y)

variable (k) in
/-- Induction is left adjoint to the forgetful functor [BV, Section 2], [MT, Equation (4.4)], here
for `dim(C) ≠ 0` and with a different proof. -/
def adjunctionLeft (hD : Center.globalDim (k := k) (C := C) ≠ 0) :
    inductionFunctor k ⊣ CategoryTheory.Center.forget C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V Y => Equiv.ofBijective _ (res_bijective k V hD Y)
      homEquiv_naturality_left_symm := fun {V V' Y} f g => by
        rw [Equiv.symm_apply_eq]
        change f ≫ g = res V Y (_ ≫ (Equiv.ofBijective _ (res_bijective k V' hD Y)).symm g)
        exact (congrArg (f ≫ ·) (Equiv.ofBijective_apply_symm_apply _
          (res_bijective k V' hD Y) g)).symm.trans (res_imap V f Y _).symm
      homEquiv_naturality_right := fun {V Y Y'} g h => res_comp V Y Y' g h }

/-- The bijection of `adjunctionLeft` is the restriction to the summand of `𝟙`. -/
theorem adjunctionLeft_homEquiv_apply (hD : Center.globalDim (k := k) (C := C) ≠ 0) (V : C)
    (Z : CategoryTheory.Center C) (g : induced k V ⟶ Z) :
    (adjunctionLeft k hD).homEquiv V Z g =
      inv (cu V) ≫ biproduct.ι (summand V) unitClass ≫ g.f := by
  rw [adjunctionLeft, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end LeftAdjoint

end LeftAdjunction


end TensorCategory.Induction
