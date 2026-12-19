/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Pivotal
public import Ulthiel.TensorCategory.GrothendieckRing

/-!
# Dimensions in pivotal fusion categories

Let `C` be a pivotal fusion category over a field `k`. Then `End(𝟙) = k`, so traces and dimensions
are elements of `k`. These dimensions define the dimension `dim(C) = ∑ᵢ dim(Xᵢ) dim(Xᵢ*)` and the
averaging operator in `Ulthiel.TensorCategory.CenterSemisimple`.

## Main results

* `TensorCategory.leftDim_ne_zero`: simple objects have nonzero dimension
  [EGNO, Proposition 4.8.4].
* `TensorCategory.pivot_unit`: `a_𝟙` is the canonical isomorphism `𝟙 ≅ 𝟙**`. Hence
  `a_{X*} = (a_X*)⁻¹` and the right dimension of `X` is the left dimension of `X*`.
* `TensorCategory.dimHom`, `TensorCategory.dimHom_toElem`: the dimension is a character of the
  Grothendieck ring [EGNO, Proposition 4.7.12].
* `TensorCategory.isIntegral_dim`: dimensions are algebraic integers [EGNO, Corollary 4.7.13].
* `TensorCategory.leftTrace_eq_rightTrace`: in a spherical fusion category, left and right traces
  agree [EGNO, Theorem 4.7.15].

## Comparison with the literature

* EGNO assume that `k` is algebraically closed in Section 4.8. We only assume that `C` is split.
* In EGNO, `a_𝟙` is the canonical isomorphism by [EGNO, Remark 2.4.9]. We prove this only for
  fusion categories, using that the dimension of `𝟙` is a nonzero idempotent in `k`.
* EGNO prove Theorem 4.7.15 for all tensor categories, using the socle filtration. We only treat
  fusion categories, where every object is a direct sum of simple objects.
* In positive characteristic, EGNO call an element of `k` an algebraic integer if it lies in a
  finite subfield. This is the same as being integral over `ℤ`.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Module Finset

universe w v u

namespace TensorCategory

set_option linter.unusedSectionVars false

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C]

section Additive

/-- The left trace as an additive map. -/
def leftTraceHom (X : C) : (X ⟶ X) →+ (𝟙_ C ⟶ 𝟙_ C) :=
  AddMonoidHom.mk' leftTrace leftTrace_add

/-- The right trace as an additive map. -/
def rightTraceHom (X : C) : (X ⟶ X) →+ (𝟙_ C ⟶ 𝟙_ C) :=
  AddMonoidHom.mk' rightTrace rightTrace_add

/-- The left trace of an endomorphism of a direct sum is the sum of the traces of its diagonal
blocks [EGNO, Proposition 4.7.3(2)]. -/
theorem leftTrace_biproduct {n : ℕ} (S : Fin n → C) (f : ⨁ S ⟶ ⨁ S) :
    leftTrace f = ∑ q, leftTrace (biproduct.ι S q ≫ f ≫ biproduct.π S q) := by
  have h : f = ∑ q, (f ≫ biproduct.π S q) ≫ biproduct.ι S q := by
    simp_rw [Category.assoc, ← Preadditive.comp_sum, biproduct.total, Category.comp_id]
  conv_lhs => rw [h]
  change leftTraceHom _ _ = _
  rw [map_sum]
  exact sum_congr rfl fun q _ => leftTrace_comp _ _

theorem rightTrace_biproduct {n : ℕ} (S : Fin n → C) (f : ⨁ S ⟶ ⨁ S) :
    rightTrace f = ∑ q, rightTrace (biproduct.ι S q ≫ f ≫ biproduct.π S q) := by
  have h : f = ∑ q, (f ≫ biproduct.π S q) ≫ biproduct.ι S q := by
    simp_rw [Category.assoc, ← Preadditive.comp_sum, biproduct.total, Category.comp_id]
  conv_lhs => rw [h]
  change rightTraceHom _ _ = _
  rw [map_sum]
  exact sum_congr rfl fun q _ => rightTrace_comp _ _

theorem leftDim_biproduct {n : ℕ} (S : Fin n → C) :
    leftDim C (⨁ S) = ∑ q, leftDim C (S q) := by
  rw [leftDim, leftTrace_biproduct]
  simp [leftDim]

end Additive

variable [IsFusion k C]
include k

theorem isSemisimple_of_isFusion : IsSemisimple C :=
  (IsFusion.toIsWeakFusion (k := k) (C := C)).toIsSemisimple

section Scalars

/-- The isomorphism `k ≅ End(𝟙)`. -/
def unitEquiv : k ≃ (𝟙_ C ⟶ 𝟙_ C) :=
  Equiv.ofBijective _ (IsSplit.isScalar (k := k) (𝟙_ C))

/-- The scalar by which an endomorphism of `𝟙` acts. -/
def toScalar (f : 𝟙_ C ⟶ 𝟙_ C) : k := (unitEquiv k).symm f

theorem toScalar_smul (f : 𝟙_ C ⟶ 𝟙_ C) : toScalar k f • 𝟙 (𝟙_ C) = f :=
  (unitEquiv k).apply_symm_apply f

theorem toScalar_eq_iff (f : 𝟙_ C ⟶ 𝟙_ C) (c : k) : toScalar k f = c ↔ f = c • 𝟙 (𝟙_ C) := by
  rw [toScalar, Equiv.symm_apply_eq]
  exact Iff.rfl

theorem toScalar_comp (f g : 𝟙_ C ⟶ 𝟙_ C) : toScalar k (f ≫ g) = toScalar k f * toScalar k g := by
  rw [toScalar_eq_iff]
  conv_lhs => rw [← toScalar_smul k f, ← toScalar_smul k g]
  simp [smul_smul, mul_comm]

theorem toScalar_add (f g : 𝟙_ C ⟶ 𝟙_ C) : toScalar k (f + g) = toScalar k f + toScalar k g := by
  rw [toScalar_eq_iff]
  conv_lhs => rw [← toScalar_smul k f, ← toScalar_smul k g]
  simp [add_smul]

theorem toScalar_sum {ι : Type*} (s : Finset ι) (f : ι → (𝟙_ C ⟶ 𝟙_ C)) :
    toScalar k (∑ i ∈ s, f i) = ∑ i ∈ s, toScalar k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toScalar_eq_iff]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, toScalar_add, ih]

theorem toScalar_id : toScalar k (𝟙 (𝟙_ C)) = 1 := by
  rw [toScalar_eq_iff, one_smul]

end Scalars

/-! ### Dimensions of simple objects -/

omit [PivotalCategory C] in
theorem coevaluation_ne_zero (X : C) [Simple X] : η_ X Xᘁ ≠ 0 := by
  intro h
  have := ExactPairing.coevaluation_evaluation X Xᘁ
  rw [h] at this
  simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at this
  apply id_ne_zero Xᘁ
  rw [← cancel_epi (ρ_ Xᘁ).hom, ← cancel_mono (λ_ Xᘁ).inv]
  simp [← this]

/-- The quantum trace of an isomorphism `X ≅ X**` of a simple object is nonzero
[EGNO, Proposition 4.8.4]. -/
theorem qtrace_ne_zero (X : C) [Simple X] (b : X ⟶ (Xᘁ)ᘁ) [IsIso b] : qtrace b ≠ 0 := by
  have := isSemisimple_of_isFusion k (C := C)
  obtain ⟨p, hp⟩ := exists_comp_eq_id (η_ X Xᘁ) (coevaluation_ne_zero k X)
  set e := b ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ
  have he : e ≠ 0 := by
    intro h0
    have h : tensorRightHomLinearEquiv k X Xᘁ (Xᘁ)ᘁ (𝟙_ C) e = b ≫ (λ_ _).inv :=
      tensorRightHomEquiv_pairing (A := Xᘁ) (A' := (Xᘁ)ᘁ) b
    rw [h0, map_zero] at h
    have hb : b = 0 := by simpa using (cancel_mono (λ_ _).inv).mp (h.symm.trans (zero_comp).symm)
    subst hb
    apply id_ne_zero X
    rw [← IsIso.hom_inv_id (0 : X ⟶ (Xᘁ)ᘁ), zero_comp]
  have hdim : finrank k (X ⊗ Xᘁ ⟶ 𝟙_ C) = 1 := by
    rw [(tensorRightHomLinearEquiv k X Xᘁ (Xᘁ)ᘁ (𝟙_ C)).finrank_eq,
      (Linear.homCongr k (Iso.refl X) (λ_ (Xᘁ)ᘁ)).finrank_eq, finrank_hom_simple k]
    simp [Nonempty.intro (asIso b)]
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' e he).mp hdim p
  intro h0
  apply id_ne_zero (𝟙_ C)
  rw [← hp, ← ht, Linear.comp_smul]
  change t • qtrace b = 0
  rw [h0, smul_zero]

/-- The left dimension of a simple object is nonzero [EGNO, Proposition 4.8.4]. -/
theorem leftDim_ne_zero (X : C) [Simple X] : leftDim C X ≠ 0 := by
  rw [leftDim, leftTrace, Category.id_comp]
  exact qtrace_ne_zero k X _

theorem leftDim_unit : leftDim C (𝟙_ C) = 𝟙 _ := by
  have h1 : IsScalar k (𝟙_ C) := IsSplit.isScalar _
  have hsq : leftDim C (𝟙_ C) ≫ leftDim C (𝟙_ C) = leftDim C (𝟙_ C) := by
    rw [leftDim, ← leftTrace_tensor h1, id_tensorHom_id, ← leftDim,
      leftDim_of_iso (λ_ (𝟙_ C))]
    rfl
  obtain ⟨c, hc⟩ := h1.2 (leftDim C (𝟙_ C))
  rw [← hc] at hsq ⊢
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact leftDim_ne_zero k (𝟙_ C) (by rw [← hc]; simp)
  have : c * c = c := by
    apply h1.1
    simpa [smul_smul] using hsq
  have hc1 : c = 1 := by
    have := mul_left_cancel₀ hc0 (this.trans (mul_one c).symm)
    exact this
  rw [hc1]
  simp

/-- The component `a_𝟙` of the pivotal structure is the canonical isomorphism `𝟙 ≅ 𝟙**`. -/
theorem pivot_unit : (pivot (𝟙_ C)).hom = doubleDualUnitHom := by
  have h1 : IsScalar k (𝟙_ C) := IsSplit.isScalar _
  obtain ⟨c, hc⟩ := h1.2 ((pivot (𝟙_ C)).hom ≫ inv doubleDualUnitHom)
  have hp : (pivot (𝟙_ C)).hom = c • doubleDualUnitHom := by
    rw [← Category.id_comp doubleDualUnitHom, ← Linear.smul_comp]
    change _ = (fun a : k => a • 𝟙 (𝟙_ C)) c ≫ _
    rw [hc]
    simp
  have h := leftDim_unit k (C := C)
  rw [leftDim, leftTrace, Category.id_comp, hp, qtrace_smul, qtrace_doubleDualUnitHom] at h
  have hc1 : c = 1 := h1.1 (by simpa using h)
  rw [hp, hc1, one_smul]

theorem pivot_dual_of_isFusion (X : C) : (pivot Xᘁ).hom = ((pivot X).inv)ᘁ := pivot_dual (pivot_unit k) X

theorem rightDim_eq_leftDim_dual_of_isFusion (X : C) : rightDim C X = leftDim C Xᘁ :=
  rightDim_eq_leftDim_dual (pivot_unit k) X

/-! ### Dimensions as elements of `k` -/

variable (C) in
/-- The dimension of an object as an element of `k`. -/
def dim (X : C) : k := toScalar k (leftDim C X)

theorem dim_of_iso {X Y : C} (e : X ≅ Y) : dim k C X = dim k C Y := by
  rw [dim, dim, leftDim_of_iso e]

theorem dim_tensor (X Y : C) : dim k C (X ⊗ Y) = dim k C X * dim k C Y := by
  rw [dim, dim, dim, ← toScalar_comp, leftDim, ← id_tensorHom_id, leftTrace_tensor
    (IsSplit.isScalar (k := k) (𝟙_ C))]
  rfl

variable (C) in
theorem dim_unit : dim k C (𝟙_ C) = 1 := by
  rw [dim, leftDim_unit k, toScalar_id]

theorem dim_biproduct {n : ℕ} (S : Fin n → C) : dim k C (⨁ S) = ∑ q, dim k C (S q) := by
  rw [dim, leftDim_biproduct, toScalar_sum]
  rfl

/-- The dimension of a simple object is nonzero [EGNO, Proposition 4.8.4]. -/
theorem dim_ne_zero (X : C) [Simple X] : dim k C X ≠ 0 := by
  rw [dim, Ne, toScalar_eq_iff, zero_smul]
  exact leftDim_ne_zero k X

theorem dim_eq_sum (X : C) : dim k C X = ∑ i, (mult k X i : k) * dim k C i.rep := by
  have := isSemisimple_of_isFusion k (C := C)
  rw [eq_sum_mult (k := k) (dim k C) (fun e => dim_of_iso k e) (fun S _ => dim_biproduct k S) X]
  simp [nsmul_eq_mul]

variable (C) in
/-- The dimension as a character of the Grothendieck ring [EGNO, Proposition 4.7.12]. -/
def dimHom : (grothendieckRing k C).Elem →+* k :=
  (grothendieckRing k C).liftHom (fun i => dim k C i.rep)
    (by
      change ∑ i, (mult k (𝟙_ C) i : k) * dim k C i.rep = 1
      rw [← dim_eq_sum, dim_unit])
    (fun i j => by
      change ∑ m, (mult k (i.rep ⊗ j.rep) m : k) * dim k C m.rep = _
      rw [← dim_eq_sum, dim_tensor])

theorem dimHom_toElem (X : C) : dimHom k C (toElem X) = dim k C X := by
  rw [dimHom, MultifusionRing.liftHom_apply, dim_eq_sum]
  simp [coeff_toElem]

/-- Dimensions are algebraic integers [EGNO, Corollary 4.7.13]. -/
theorem isIntegral_dim (X : C) : IsIntegral ℤ (dim k C X) := by
  rw [← dimHom_toElem]
  exact ((grothendieckRing k C).isIntegral _).map (dimHom k C).toIntAlgHom

/-! ### Spherical structures -/

variable (C) in
/-- A pivotal structure is spherical if `dim(X) = dim(X*)` for every object `X`
[EGNO, Definition 4.7.14]. -/
def IsSpherical : Prop := ∀ X : C, leftDim C X = leftDim C Xᘁ

/-- In a spherical fusion category, the left and the right trace agree [EGNO, Theorem 4.7.15]. -/
theorem leftTrace_eq_rightTrace (hC : IsSpherical C) {X : C} (f : X ⟶ X) :
    leftTrace f = rightTrace f := by
  have := isSemisimple_of_isFusion k (C := C)
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  rw [← leftTrace_conj e.symm, ← rightTrace_conj e.symm, leftTrace_biproduct,
    rightTrace_biproduct]
  refine sum_congr rfl fun q _ => ?_
  have := hS q
  obtain ⟨c, hc⟩ := (IsSplit.isScalar (k := k) (S q)).2
    (biproduct.ι S q ≫ (e.symm.hom ≫ f ≫ e.symm.inv) ≫ biproduct.π S q)
  change c • 𝟙 _ = _ at hc
  rw [← hc, leftTrace_smul, rightTrace_smul]
  congr 1
  change leftDim C (S q) = rightDim C (S q)
  rw [rightDim_eq_leftDim_dual_of_isFusion k, hC]

end TensorCategory
