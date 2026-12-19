/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.CenterCertificate
public import Ulthiel.TensorCategory.CenterRigid
public import Ulthiel.TensorCategory.Modular
public import Ulthiel.TensorCategory.GlobalDimension

/-!
# The simple objects of the center of a nondegenerate braided fusion category

Let `C` be a split braided pivotal fusion category over a field `k` with simple objects `X_i`,
nondegenerate trace pairing and `dim(C) ≠ 0`, for instance a split modular category in
characteristic zero. Then the central objects

  `(X_i, c_{X_i,-}) ⊗ (X_j, c_{-,X_j}⁻¹)`

are simple and pairwise non-isomorphic, and every simple object of `Z(C)` is isomorphic to one of
them (`ModularCenter.center_simples`). Half-braidings are `X ⊗ U ⟶ U ⊗ X`, as in
`Ulthiel.TensorCategory.Center`. So `X ↦ (X, c_{X,-})` is a braided functor `C ⥤ Z(C)` and
`X ↦ (X, c_{-,X}⁻¹)` a braided functor from the reverse category; these are the functors of
[EGNO, Proposition 8.6.1] after inverting half-braidings. The theorem is the statement of
[EGNO, Proposition 8.20.12] on simple objects: the functor `C ⊠ Cʳᵉᵛ ⥤ Z(C)` is an equivalence.
TensorCategories.jl obtains the simple objects of the center of a modular category in this way,
without decomposing induced objects.

## Proof

1. A simple object `X` with `c_{U,X} c_{X,U} = 1` for all `U` is isomorphic to `𝟙`
   (`iso_unit_of_isTransparent`). Indeed `[1_X] - d_X [1_𝟙]` lies in the radical of the trace
   pairing, and the classes `[1_{X_i}]` are linearly independent.
2. Let `P` have the braiding as half-braiding and `Q` the reverse braiding. A morphism
   `f : P ⟶ Q` of `Z(C)` is not changed by the double braiding of `Q` (`hom_transparent`). By 1, its
   composite with every projection of `Q` onto a simple summand other than `𝟙` is zero, so `f`
   factors through the summands of `Q` isomorphic to `𝟙` (`eq_sum_unit`).
3. By duality in `Z(C)`, `Hom(A ⊗ B, A' ⊗ B') ≅ Hom(A'* ⊗ A, B' ⊗ B*)` (`homEquiv`). For the
   objects above, `A'* ⊗ A` has the braiding and `B' ⊗ B*` the reverse braiding as half-braiding. So
   by 2 the dimension of `Hom` is at most `dim Hom(X_k* ⊗ X_i, 𝟙) · dim Hom(𝟙, X_l ⊗ X_j*)`, which is
   `δ_{ik} δ_{jl}`. The endomorphism spaces are nonzero, since they contain
   `ev ≫ coev ≠ 0`.
4. The multiplicities satisfy `∑_{i,j,m} [X_i ⊗ X_j : X_m]² = ∑_l [F(I(X_l)) : X_l]`
   (`sum_mult_sq`). Now the certificate `Induction.certificate_split` applies.

## Comparison with the literature

* [EGNO, Proposition 8.20.12] works over an algebraically closed field and defines nondegeneracy by
  the matrix `S̃` [EGNO, Definition 8.19.2]. We assume `C` split with `dim(C) ≠ 0` and nondegenerate
  trace pairing; for split `C` this is equivalent to `det S ≠ 0`
  (`isNondegenerate_iff_det_sMatrix_ne_zero`). We do not prove that the functor is an equivalence,
  only the statement on simple objects.
* EGNO deduce the proposition from the triviality of the Müger center [EGNO, Theorem 8.20.7] and
  the equality `FPdim(Z(C)) = FPdim(C)²`. We prove only the direction of
  [EGNO, Theorem 8.20.7] that is needed, for simple objects (step 1), and replace the dimension
  count by the multiplicity count of step 4.

## References

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys
  and Monographs 205, American Mathematical Society, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Module BraidedCategory

universe v u

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### Transparent simple objects -/

section Transparent

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [BraidedCategory C] [IsFusion k C]

attribute [-instance] hasRightDualUnit

/-- An object `X` is transparent if `c_{W,X} c_{X,W} = 1` for all `W`, that is, if `X` centralizes
every object [EGNO, Definition 8.20.1]. -/
def IsTransparent (X : C) : Prop := ∀ W : C, (β_ X W).hom ≫ (β_ W X).hom = 𝟙 (X ⊗ W)

/-- In a braided pivotal fusion category with nondegenerate trace pairing, every transparent
simple object is isomorphic to the unit object. This is the part of [EGNO, Theorem 8.20.7] saying
that the Müger center of a nondegenerate category is trivial, for simple objects. -/
theorem iso_unit_of_isTransparent (hN : IsNondegenerate k C) {X : C} [Simple X]
    (hX : IsTransparent X) : Nonempty (X ≅ 𝟙_ C) := by
  have := isSemisimple_of_isFusion k (C := C)
  have h1 : IsScalar k (𝟙_ C) := IsSplit.isScalar (𝟙_ C)
  obtain ⟨d, hd⟩ := h1.2 (leftTrace (𝟙 X))
  change d • 𝟙 _ = _ at hd
  set x : TraceSpace k C := TraceSpace.cls (𝟙 X) - d • TraceSpace.cls (𝟙 (𝟙_ C))
  have hx : x = 0 := by
    refine hN x fun y => ?_
    have : tracePairing k C x = 0 := by
      refine TraceSpace.hom_ext fun {W} h => ?_
      simp only [x, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        tracePairing_cls, pairHom_unit_left, LinearMap.zero_apply]
      have : pairHom (𝟙 X) h = leftTrace (𝟙 X ⊗ₘ h) := by
        unfold pairHom
        rw [hX W, Category.comp_id]
      rw [this, leftTrace_tensor h1, ← hd, Linear.smul_comp, Category.id_comp, sub_self]
    rw [this, LinearMap.zero_apply]
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, a = SimpleClass.mk X := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = SimpleClass.mk (𝟙_ C) := ⟨_, rfl⟩
  have hab : a ≠ b := fun h =>
    hne ⟨(SimpleClass.repIso X).symm ≪≫ eqToIso (by rw [← ha, ← hb, h]) ≪≫
      SimpleClass.repIso (𝟙_ C)⟩
  have hcls (Y : C) [Simple Y] :
      (TraceSpace.cls (𝟙 Y) : TraceSpace k C) = TraceSpace.cls (𝟙 (SimpleClass.mk Y).rep) := by
    have h := TraceSpace.cls_conj (k := k) (SimpleClass.repIso Y) (𝟙 Y)
    rw [Category.id_comp, Iso.hom_inv_id] at h
    exact h.symm
  have hinj : Function.Injective ![a, b] := by
    intro p q hpq
    fin_cases p <;> fin_cases q
    · rfl
    · exact absurd hpq hab
    · exact absurd hpq.symm hab
    · rfl
  have hli := (TraceSpace.linearIndependent_cls_id (k := k) (C := C)).comp ![a, b] hinj
  have hsum : (1 : k) • (TraceSpace.cls (𝟙 a.rep) : TraceSpace k C) +
      (-d) • TraceSpace.cls (𝟙 b.rep) = 0 := by
    rw [ha, hb, ← hcls X, ← hcls (𝟙_ C), one_smul, neg_smul, ← sub_eq_add_neg]
    exact hx
  have key := Fintype.linearIndependent_iff.mp hli ![1, -d] (by
    simp only [Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hsum) 0
  simp at key

end Transparent


/-! ### Central objects from the braiding -/

namespace ModularCenter

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A central object whose half-braiding is the braiding `c_{X,U}`. -/
def IsBr (Z : Center C) : Prop := ∀ U : C, (Z.2.β U).hom = (β_ Z.1 U).hom

/-- A central object whose half-braiding is the reverse braiding `c_{U,X}⁻¹`. -/
def IsRev (Z : Center C) : Prop := ∀ U : C, (Z.2.β U).hom = (β_ U Z.1).inv

/-- The tensor product of central objects with the braiding as half-braiding has the braiding as
half-braiding. -/
theorem IsBr.tensor {X Y : Center C} (hX : IsBr X) (hY : IsBr Y) : IsBr (X ⊗ Y) := fun U => by
  rw [Center.tensor_β]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, hX U, hY U,
    Center.tensor_fst, braiding_tensor_left_hom]

/-- The tensor product of central objects with the reverse braiding as half-braiding has the
reverse braiding as half-braiding. -/
theorem IsRev.tensor {X Y : Center C} (hX : IsRev X) (hY : IsRev Y) : IsRev (X ⊗ Y) := fun U => by
  rw [Center.tensor_β]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, hX U, hY U,
    Center.tensor_fst, braiding_tensor_right_inv]

/-- The central object `(X, c_{X,-})`. -/
abbrev br (X : C) : Center C := (Center.ofBraided C).obj X

theorem isBr_br (X : C) : IsBr (br X) := fun _ => rfl

/-- The central object `(X, c_{-,X}⁻¹)`. -/
def rev (X : C) : Center C :=
  ⟨X, { β := fun U => (β_ U X).symm
        monoidal := fun U U' => by simp [braiding_tensor_left_inv]
        naturality := fun f => by simp }⟩

theorem isRev_rev (X : C) : IsRev (rev X) := fun _ => rfl

/-- The double braiding `c_{-,X} c_{X,-}` is natural in `X`. -/
@[reassoc]
theorem doubleBraiding_naturality {X Y : C} (f : X ⟶ Y) (U : C) :
    f ▷ U ≫ (β_ Y U).hom ≫ (β_ U Y).hom = (β_ X U).hom ≫ (β_ U X).hom ≫ f ▷ U := by
  rw [braiding_naturality_left_assoc, braiding_naturality_right]

/-- A morphism from a braided to a reverse braided central object is transparent: it is not
changed by the double braiding of its target. -/
theorem hom_transparent {P Q : Center C} (hP : IsBr P) (hQ : IsRev Q) (f : P ⟶ Q) (U : C) :
    f.f ▷ U ≫ (β_ Q.1 U).hom ≫ (β_ U Q.1).hom = f.f ▷ U := by
  have h := f.comm U
  rw [hP U, hQ U, ← braiding_naturality_left] at h
  rw [← reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

end Braided


section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- If the half-braiding of `X` is the braiding, then so is the one of its right dual. -/
theorem dualσ_of_braiding {X : C} (γ : HalfBraiding X)
    (hγ : ∀ U, (γ.β U).hom = (β_ X U).hom) (U : C) :
    Center.dualσ γ U = (β_ (Xᘁ : C) U).hom := by
  apply Center.ext_evaluation
  have e : γ.β U = β_ X U := Iso.ext (hγ U)
  rw [Center.dualσ_evaluation, e]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((β_ X U).inv ≫ (β_ X U).hom) ⊗≫
          (β_ (Xᘁ : C) U).hom ▷ X ⊗≫ U ◁ ε_ X (Xᘁ : C) := by
      rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (β_ X U).inv ⊗≫
          ((β_ ((Xᘁ : C) ⊗ X) U).hom ≫ U ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_left_hom]; monoidal
    _ = _ := by
      rw [← braiding_naturality_left, braiding_tensorUnit_left]; monoidal

/-- If the half-braiding of `X` is the reverse braiding, then so is the one of its right dual. -/
theorem dualσ_of_braiding_inv {X : C} (γ : HalfBraiding X)
    (hγ : ∀ U, (γ.β U).hom = (β_ U X).inv) (U : C) :
    Center.dualσ γ U = (β_ U (Xᘁ : C)).inv := by
  apply Center.ext_evaluation
  have e : γ.β U = (β_ U X).symm := Iso.ext (hγ U)
  rw [Center.dualσ_evaluation, e]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((β_ U X).hom ≫ (β_ U X).inv) ⊗≫
          (β_ U (Xᘁ : C)).inv ▷ X ⊗≫ U ◁ ε_ X (Xᘁ : C) := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (β_ U X).hom ⊗≫
          ((β_ U ((Xᘁ : C) ⊗ X)).inv ≫ U ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_right_inv]; monoidal
    _ = _ := by
      rw [← braiding_inv_naturality_left]
      have hu : (β_ U (𝟙_ C)).inv = (λ_ U).hom ≫ (ρ_ U).inv := by simp
      rw [hu, Iso.symm_inv]
      monoidal

/-- The dual of a central object with the braiding as half-braiding has the braiding as
half-braiding. -/
theorem IsBr.dual {X : Center C} (hX : IsBr X) : IsBr (Center.dualObj X) := fun U =>
  dualσ_of_braiding X.2 hX U

/-- The dual of a central object with the reverse braiding as half-braiding has the reverse
braiding as half-braiding. -/
theorem IsRev.dual {X : Center C} (hX : IsRev X) : IsRev (Center.dualObj X) := fun U =>
  dualσ_of_braiding_inv X.2 hX U

end Dual


/-! ### Linear hom equivalences from exact pairings -/

section LinearEquiv

variable (k : Type*) [Field k] {D : Type*} [Category D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- `tensorLeftHomEquiv` as a `k`-linear equivalence. -/
def tensorLeftHomLEquiv (X Y Y' Z : D) [ExactPairing Y Y'] :
    (Y' ⊗ X ⟶ Z) ≃ₗ[k] (X ⟶ Y ⊗ Z) :=
  (tensorLeftHomEquiv X Y Y' Z).toLinearEquiv
    ⟨fun f g => by simp [tensorLeftHomEquiv], fun c f => by simp [tensorLeftHomEquiv]⟩

/-- `tensorRightHomEquiv` as a `k`-linear equivalence. -/
def tensorRightHomLEquiv (X Y Y' Z : D) [ExactPairing Y Y'] :
    (X ⊗ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z ⊗ Y') :=
  (tensorRightHomEquiv X Y Y' Z).toLinearEquiv
    ⟨fun f g => by simp [tensorRightHomEquiv], fun c f => by simp [tensorRightHomEquiv]⟩

end LinearEquiv

/-! ### Morphisms from braided to reverse braided central objects -/

section Main

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [BraidedCategory C] [IsFusion k C]

attribute [-instance] hasRightDualUnit

/-- If the trace pairing is nondegenerate and `g : Y ⟶ W` is not changed by the double braiding
of `W`, then `g` composed with any morphism from `W` to a simple object other than `𝟙` is zero. -/
theorem comp_eq_zero_of_transparent (hN : IsNondegenerate k C) {Y W : C} (g : Y ⟶ W)
    (hg : ∀ U, g ▷ U ≫ (β_ W U).hom ≫ (β_ U W).hom = g ▷ U) (i : SimpleClass C)
    (hi : i ≠ SimpleClass.mk (𝟙_ C)) (u : W ⟶ i.rep) : g ≫ u = 0 := by
  have := isSemisimple_of_isFusion k (C := C)
  by_contra h
  have : Epi (g ≫ u) := epi_of_ne_zero_to_simple h
  obtain ⟨s, hs⟩ := exists_section (g ≫ u)
  have ht : IsTransparent i.rep := fun U => by
    calc (β_ i.rep U).hom ≫ (β_ U i.rep).hom
        = (s ≫ g ≫ u) ▷ U ≫ (β_ i.rep U).hom ≫ (β_ U i.rep).hom := by
          rw [hs, id_whiskerRight, Category.id_comp]
      _ = s ▷ U ≫ (g ▷ U ≫ (β_ W U).hom ≫ (β_ U W).hom) ≫ u ▷ U := by
          rw [comp_whiskerRight, comp_whiskerRight]
          simp only [Category.assoc]
          rw [doubleBraiding_naturality u U]
      _ = 𝟙 _ := by
          rw [hg]
          simp only [← comp_whiskerRight, hs, id_whiskerRight]
  obtain ⟨e⟩ := iso_unit_of_isTransparent k hN ht
  exact hi ((SimpleClass.eq_mk_iff i (𝟙_ C)).mpr ⟨e⟩)

/-- Under the hypotheses of `comp_eq_zero_of_transparent`, `g` factors through the summands of
`W` isomorphic to `𝟙`. -/
theorem eq_sum_unit (hN : IsNondegenerate k C) {Y W : C} (g : Y ⟶ W)
    (hg : ∀ U, g ▷ U ≫ (β_ W U).hom ≫ (β_ U W).hom = g ▷ U) (D : Decomp W) :
    g = ∑ a, (g ≫ D.u (SimpleClass.mk (𝟙_ C)) a) ≫ D.v (SimpleClass.mk (𝟙_ C)) a := by
  conv_lhs => rw [← Category.comp_id g, ← D.sum_eq]
  rw [Preadditive.comp_sum, Finset.sum_eq_single (SimpleClass.mk (𝟙_ C))]
  · simp only [Preadditive.comp_sum, Category.assoc]
  · intro i _ hi
    simp only [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Category.assoc, comp_eq_zero_of_transparent k hN g hg i hi, zero_comp]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- If `Hom(P, 𝟙) = 0` or `Hom(𝟙, Q) = 0` in `C`, there are no nonzero morphisms `P ⟶ Q` in `Z(C)`
from a braided to a reverse braided central object. -/
theorem hom_subsingleton (hN : IsNondegenerate k C) {P Q : Center C} (hP : IsBr P)
    (hQ : IsRev Q) (h : finrank k (P.1 ⟶ (SimpleClass.mk (𝟙_ C)).rep) = 0 ∨
      finrank k ((SimpleClass.mk (𝟙_ C)).rep ⟶ Q.1) = 0) : Subsingleton (P ⟶ Q) := by
  suffices H : ∀ f : P ⟶ Q, f = 0 from ⟨fun f g => by rw [H f, H g]⟩
  intro f
  apply Center.hom_f_injective
  rw [eq_sum_unit k hN f.f (hom_transparent hP hQ f) (Decomp.choose Q.1), Center.zero_f]
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases h with h | h
  · have := Module.finrank_zero_iff.mp h
    rw [Subsingleton.elim (f.f ≫ _) 0, zero_comp]
  · have := Module.finrank_zero_iff.mp h
    rw [Subsingleton.elim ((Decomp.choose Q.1).v _ a) 0, comp_zero]

/-- If `Hom(P, 𝟙)` and `Hom(𝟙, Q)` have dimension at most one, so has the space of morphisms
`P ⟶ Q` in `Z(C)` from a braided to a reverse braided central object. -/
theorem finrank_hom_le_one (hN : IsNondegenerate k C) {P Q : Center C} (hP : IsBr P)
    (hQ : IsRev Q) (h1 : finrank k (P.1 ⟶ (SimpleClass.mk (𝟙_ C)).rep) ≤ 1)
    (h2 : finrank k ((SimpleClass.mk (𝟙_ C)).rep ⟶ Q.1) ≤ 1) : finrank k (P ⟶ Q) ≤ 1 := by
  obtain ⟨s, hs⟩ := finrank_le_one_iff.mp h1
  obtain ⟨t, ht⟩ := finrank_le_one_iff.mp h2
  let F : (P ⟶ Q) →ₗ[k] (P.1 ⟶ Q.1) :=
    { toFun := CategoryTheory.Center.Hom.f, map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : LinearMap.range F ≤ k ∙ (s ≫ t) := by
    rintro _ ⟨f, rfl⟩
    change f.f ∈ _
    rw [eq_sum_unit k hN f.f (hom_transparent hP hQ f) (Decomp.choose Q.1)]
    refine Submodule.sum_mem _ fun a _ => ?_
    obtain ⟨c, hc⟩ := hs (f.f ≫ (Decomp.choose Q.1).u _ a)
    obtain ⟨d, hd⟩ := ht ((Decomp.choose Q.1).v _ a)
    rw [← hc, ← hd, Linear.smul_comp, Linear.comp_smul, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  calc finrank k (P ⟶ Q) = finrank k (LinearMap.range F) :=
        (LinearMap.finrank_range_of_inj (f := F) Center.hom_f_injective).symm
    _ ≤ finrank k (k ∙ (s ≫ t)) := Submodule.finrank_mono hF
    _ ≤ 1 := (finrank_span_le_card ({s ≫ t} : Set _)).trans (by simp)

omit [PivotalCategory C] [BraidedCategory C] in
/-- `dim Hom(X_k* ⊗ X_i, 𝟙) = δ_{ik}`. -/
theorem finrank_dual_tensor_unit (A A' : SimpleClass C) :
    finrank k ((A'.rep)ᘁ ⊗ A.rep ⟶ (SimpleClass.mk (𝟙_ C)).rep) = if A = A' then 1 else 0 := by
  rw [(tensorLeftHomLEquiv k A.rep A'.rep (A'.rep)ᘁ _).finrank_eq,
    (Linear.homCongr k (Iso.refl A.rep)
      (whiskerLeftIso A'.rep (SimpleClass.repIso (𝟙_ C)) ≪≫ ρ_ A'.rep)).finrank_eq]
  exact mult_rep A A'

omit [PivotalCategory C] [BraidedCategory C] in
/-- `dim Hom(𝟙, X_l ⊗ X_j*) = δ_{jl}`. -/
theorem finrank_unit_tensor_dual (B B' : SimpleClass C) :
    finrank k ((SimpleClass.mk (𝟙_ C)).rep ⟶ B'.rep ⊗ (B.rep)ᘁ) = if B = B' then 1 else 0 := by
  rw [← (tensorRightHomLEquiv k _ B.rep (B.rep)ᘁ B'.rep).finrank_eq,
    (Linear.homCongr k (whiskerRightIso (SimpleClass.repIso (𝟙_ C)) B.rep ≪≫ λ_ B.rep)
      (Iso.refl B'.rep)).finrank_eq]
  exact mult_rep B B'

omit [PivotalCategory C] [BraidedCategory C] in
/-- The evaluation of a simple object is nonzero. -/
theorem evaluation_ne_zero (X : C) [Simple X] : ε_ X Xᘁ ≠ 0 := by
  intro h
  have := ExactPairing.evaluation_coevaluation X Xᘁ
  rw [h] at this
  simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at this
  apply id_ne_zero X
  rw [← cancel_epi (λ_ X).hom, ← cancel_mono (ρ_ X).inv]
  simp [← this]

/-- In the center, `Hom(A ⊗ B, A' ⊗ B') ≅ Hom(A'* ⊗ A, B' ⊗ B*)`. -/
def homEquiv (A B A' B' : Center C) :
    (A ⊗ B ⟶ A' ⊗ B') ≃ₗ[k] (Center.dualObj A' ⊗ A ⟶ B' ⊗ Center.dualObj B) :=
  tensorRightHomLEquiv k A B (Center.dualObj B) (A' ⊗ B') ≪≫ₗ
    Linear.homCongr k (Iso.refl A) (α_ A' B' (Center.dualObj B)) ≪≫ₗ
    (tensorLeftHomLEquiv k A A' (Center.dualObj A') (B' ⊗ Center.dualObj B)).symm

/-- The central object `(X_i, c_{X_i,-}) ⊗ (X_j, c_{-,X_j}⁻¹)` for a pair `p = (i, j)`. -/
def obj (p : SimpleClass C × SimpleClass C) : Center C := br p.1.rep ⊗ rev p.2.rep

/-- There are no nonzero morphisms between the central objects of different pairs. -/
theorem finrank_hom_obj (hN : IsNondegenerate k C) {p q : SimpleClass C × SimpleClass C}
    (h : p ≠ q) : finrank k (obj p ⟶ obj q) = 0 := by
  refine (homEquiv k (br p.1.rep) (rev p.2.rep) (br q.1.rep) (rev q.2.rep)).finrank_eq.trans ?_
  have := hom_subsingleton k hN ((isBr_br _).dual.tensor (isBr_br _))
    ((isRev_rev _).tensor (isRev_rev _).dual) (by
      by_cases h1 : p.1 = q.1
      · refine Or.inr ((finrank_unit_tensor_dual k p.2 q.2).trans ?_)
        simp only [ite_eq_right_iff]
        exact fun h2 => absurd (Prod.ext h1 h2) h
      · refine Or.inl ((finrank_dual_tensor_unit k p.1 q.1).trans ?_)
        simp only [ite_eq_right_iff]
        exact fun h2 => absurd h2 h1)
  exact Module.finrank_zero_iff.mpr this

/-- The central objects `obj p` have one-dimensional endomorphism spaces. -/
theorem finrank_end_obj (hN : IsNondegenerate k C) (p : SimpleClass C × SimpleClass C) :
    finrank k (obj p ⟶ obj p) = 1 := by
  refine (homEquiv k (br p.1.rep) (rev p.2.rep) (br p.1.rep) (rev p.2.rep)).finrank_eq.trans ?_
  apply le_antisymm
  · refine finrank_hom_le_one k hN ((isBr_br _).dual.tensor (isBr_br _))
      ((isRev_rev _).tensor (isRev_rev _).dual) ?_ ?_
    · exact ((finrank_dual_tensor_unit k p.1 p.1).trans (by simp)).le
    · exact ((finrank_unit_tensor_dual k p.2 p.2).trans (by simp)).le
  · refine Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨Center.ev (br p.1.rep) ≫ Center.coev (rev p.2.rep), fun h => ?_⟩
    have h' := congrArg CategoryTheory.Center.Hom.f h
    simp only [CategoryTheory.Center.comp_f, Center.ev_f, Center.coev_f, Center.zero_f] at h'
    have : Mono (η_ (rev p.2.rep).1 ((rev p.2.rep).1)ᘁ) :=
      mono_of_ne_zero_from_simple (coevaluation_ne_zero k p.2.rep)
    exact evaluation_ne_zero p.1.rep (this.right_cancellation _ _ (by rw [zero_comp]; exact h'))

omit [PivotalCategory C] in
/-- `∑_{i,j} ∑_m [X_i ⊗ X_j : X_m]² = ∑_l [F(I(X_l)) : X_l]`: the counting condition of
`Induction.certificate_split` for the objects `obj p`. -/
theorem sum_mult_sq :
    ∑ p : SimpleClass C × SimpleClass C, ∑ i, mult k (obj p).1 i ^ 2 =
      ∑ i : SimpleClass C, mult k (Induction.obj i.rep) i := by
  have h (l j : SimpleClass C) : mult k (Induction.summand l.rep j) l =
      ∑ m, mult k (j.rep ⊗ l.rep) m ^ 2 := by
    rw [mult, ← (tensorRightHomLEquiv k l.rep j.rep (j.rep)ᘁ (j.rep ⊗ l.rep)).finrank_eq,
      finrank_hom_eq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mult_of_iso (β_ l.rep j.rep), sq]
  simp_rw [Induction.mult_obj, h]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  rfl

/-- Let `C` be a split braided pivotal fusion category with nondegenerate trace pairing and
`dim(C) ≠ 0`. Then the central objects `(X_i, c_{X_i,-}) ⊗ (X_j, c_{-,X_j}⁻¹)` are simple and
pairwise non-isomorphic, and every simple central object is isomorphic to one of them
[EGNO, Proposition 8.20.12]. -/
theorem center_simples (hN : IsNondegenerate k C) (hD : Center.globalDim (k := k) (C := C) ≠ 0) :
    (∀ p : SimpleClass C × SimpleClass C, Simple (obj p)) ∧
      (∀ p q : SimpleClass C × SimpleClass C, p ≠ q → IsEmpty (obj p ≅ obj q)) ∧
      ∀ R : Center C, Simple R → ∃ p, Nonempty (R ≅ obj p) := by
  let e := Fintype.equivFin (SimpleClass C × SimpleClass C)
  obtain ⟨h1, h2, h3⟩ := Induction.certificate_split (k := k) hD (fun a => obj (e.symm a))
    (fun a => finrank_end_obj k hN _)
    (fun a b hab => finrank_hom_obj k hN (e.symm.injective.ne hab))
    (by rw [← sum_mult_sq]; exact Equiv.sum_comp e.symm (fun p => ∑ i, mult k (obj p).1 i ^ 2))
  refine ⟨fun p => ?_, fun p q hpq => ?_, fun R hR => ?_⟩
  · simpa using h1 (e p)
  · simpa using h2 (e p) (e q) (e.injective.ne hpq)
  · obtain ⟨a, ha⟩ := h3 R hR
    exact ⟨e.symm a, ha⟩

/-- `center_simples` for a split modular category with `dim(C) ≠ 0`. -/
theorem center_simples_of_isModular (hM : IsModular k C)
    (hD : Center.globalDim (k := k) (C := C) ≠ 0) :
    (∀ p : SimpleClass C × SimpleClass C, Simple (obj p)) ∧
      (∀ p q : SimpleClass C × SimpleClass C, p ≠ q → IsEmpty (obj p ≅ obj q)) ∧
      ∀ R : Center C, Simple R → ∃ p, Nonempty (R ≅ obj p) :=
  center_simples k ((isNondegenerate_iff_det_sMatrix_ne_zero k C).mpr hM.2) hD

/-- In characteristic zero, `dim(C) ≠ 0` holds automatically, so `center_simples` holds for every
split braided pivotal fusion category with nondegenerate trace pairing, in particular for every
split modular category. -/
theorem center_simples_of_charZero [CharZero k] (hN : IsNondegenerate k C) :
    (∀ p : SimpleClass C × SimpleClass C, Simple (obj p)) ∧
      (∀ p q : SimpleClass C × SimpleClass C, p ≠ q → IsEmpty (obj p ≅ obj q)) ∧
      ∀ R : Center C, Simple R → ∃ p, Nonempty (R ≅ obj p) :=
  center_simples k hN (globalDim_ne_zero k)

end Main

end ModularCenter

end TensorCategory
