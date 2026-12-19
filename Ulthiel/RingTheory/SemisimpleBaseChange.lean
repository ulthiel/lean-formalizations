/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Algebra.Central.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.Unramified.Field

/-!
# Semisimple algebras under base change

Let `k` be a perfect field, `A` a finite-dimensional semisimple `k`-algebra and `K/k` a field
extension. Then `K ⊗_k A` is semisimple (`isSemisimpleRing_tensorProduct`). Over an imperfect field
this fails: for `k = 𝔽_p(t)` and `L = k(t^{1/p})`, the ring `L ⊗_k L` has nonzero nilpotent
elements. The theorem is used for the extension of scalars of weak fusion categories over a
perfect field (`TensorCategory.ScalarExt.isWeakFusion_of_perfectField`).

The proof reduces, by the Wedderburn–Artin theorem, to a finite-dimensional division algebra `D`
over `k`. Let `L` be the center of `D`. It is a finite extension of `k`, separable since `k` is
perfect. So `L ⊗_k K` is reduced and Artinian, hence a finite product of fields `F`, and
`K ⊗_k D ≅ D ⊗_L (L ⊗_k K)` is the product of the rings `D ⊗_L F`. These are simple, since `D` is
central over `L` (`isSimpleRing_tensorProduct_of_isCentral`), and finite-dimensional over `F`,
hence semisimple. Both results are standard facts on central simple and separable algebras,
proved here because Mathlib lacks them.

## Main results

* `isSimpleRing_tensorProduct_of_isCentral`: `F ⊗_L D` is simple for a central division algebra
  `D` over `L` and a field extension `F/L`.
* `isSemisimpleRing_tensorProduct`: `K ⊗_k A` is semisimple.
-/

@[expose] public noncomputable section

open TensorProduct

namespace Ulthiel

variable {L : Type*} [Field L] {D : Type*} [DivisionRing D] [Algebra L D]
  {F : Type*} [Field F] [Algebra L F]

namespace CentralDivision

variable {κ : Type*} [DecidableEq κ] (𝒞 : Module.Basis κ L F)

local notation "c" => TensorProduct.equivFinsuppOfBasisLeft (N := D) 𝒞

theorem coeff_mul_left (u : D) (x : F ⊗[L] D) (i : κ) :
    c ((1 ⊗ₜ u) * x) i = u * c x i := by
  induction x using TensorProduct.inductionOn with
  | tmul d f =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def]
    rw [Algebra.commutes, mul_assoc, Algebra.commutes]
  | add x y hx hy => rw [mul_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply,
      mul_add]

theorem coeff_mul_right (u : D) (x : F ⊗[L] D) (i : κ) :
    c (x * (1 ⊗ₜ u)) i = c x i * u := by
  induction x using TensorProduct.inductionOn with
  | tmul d f =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def, mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply,
      add_mul]

theorem eq_tmul_of_coeff_central (x : F ⊗[L] D) (h : ∀ i, ∃ r : L, c x i = algebraMap L D r) :
    ∃ f : F, x = f ⊗ₜ 1 := by
  choose r hr using h
  refine ⟨(c x).sum fun i _ => r i • 𝒞 i, ?_⟩
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft 𝒞).symm_apply_apply x]
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, Finsupp.sum,
    TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr i, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]

end CentralDivision

open CentralDivision in
/-- If `D` is a central division algebra over `L` and `F/L` is a field extension, then `F ⊗_L D` is
a simple ring. -/
theorem isSimpleRing_tensorProduct_of_isCentral [Algebra.IsCentral L D] :
    IsSimpleRing (F ⊗[L] D) := by
  classical
  let 𝒞 := Module.Basis.ofVectorSpace L F
  have hc := coeff_mul_left (D := D) 𝒞
  have hc' := coeff_mul_right (D := D) 𝒞
  set c := TensorProduct.equivFinsuppOfBasisLeft (N := D) 𝒞 with hcdef
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => ?_
  have hex : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ (c x).support.card = n := by
    by_contra h
    push Not at h
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (by
      by_contra h0; exact h _ x hx h0 rfl))
  obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
  have hmin : ∀ z ∈ I, (c z).support.card < Nat.find hex → z = 0 := fun z hz hlt => by
    by_contra h
    exact Nat.find_min hex hlt ⟨z, hz, h, rfl⟩
  obtain ⟨i₀, hi₀⟩ : (c x).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 ((LinearEquiv.map_ne_zero_iff c).2 hx0)
  have ha : c x i₀ ≠ 0 := Finsupp.mem_support_iff.1 hi₀
  set y := ((1 : F) ⊗ₜ[L] (c x i₀)⁻¹) * x with hydef
  have hyI : y ∈ I := I.mul_mem_left _ _ hxI
  have hy : ∀ i, c y i = (c x i₀)⁻¹ * c x i := fun i => hc _ _ _
  have hy0 : c y i₀ = 1 := by rw [hy, inv_mul_cancel₀ ha]
  have hsupp : (c y).support ⊆ (c x).support := fun i hi => by
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [hy] at hi
    exact right_ne_zero_of_mul hi
  have hcentral : ∀ i (d : D), d * c y i = c y i * d := by
    intro i d
    set z := ((1 : F) ⊗ₜ[L] d) * y - y * ((1 : F) ⊗ₜ[L] d) with hzdef
    have hzI : z ∈ I := I.sub_mem (I.mul_mem_left _ _ hyI) (I.mul_mem_right _ _ hyI)
    have hz : ∀ j, c z j = d * c y j - c y j * d := fun j => by
      rw [hzdef, map_sub, Finsupp.sub_apply, hc, hc']
    have hzs : (c z).support ⊆ (c x).support.erase i₀ := by
      intro j hj
      rw [Finsupp.mem_support_iff, hz] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, hsupp ?_⟩
      · rintro rfl
        apply hj
        rw [hy0, one_mul, mul_one, sub_self]
      · rw [Finsupp.mem_support_iff]
        intro h0
        apply hj
        rw [h0, mul_zero, zero_mul, sub_self]
    have hlt : (c z).support.card < Nat.find hex := by
      rw [← hxn]
      exact (Finset.card_le_card hzs).trans_lt (Finset.card_erase_lt_of_mem hi₀)
    have h0 := hz i
    rw [hmin z hzI hlt, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    exact (sub_eq_zero.1 h0.symm)
  have hr : ∀ i, ∃ r : L, c y i = algebraMap L D r := fun i =>
    (Algebra.IsCentral.mem_center_iff L).1 (Subalgebra.mem_center_iff.2 fun d => hcentral i d)
  obtain ⟨f, hf⟩ := eq_tmul_of_coeff_central 𝒞 y hr
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [TensorProduct.zero_tmul] at hf
    rw [hf, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hy0
    exact zero_ne_one hy0
  have h1 := I.mul_mem_left (f⁻¹ ⊗ₜ[L] (1 : D)) _ hyI
  rw [hf, Algebra.TensorProduct.tmul_mul_tmul, mul_one, inv_mul_cancel₀ hf0,
    ← Algebra.TensorProduct.one_def] at h1
  exact (TwoSidedIdeal.one_mem_iff I).1 h1

section Center

variable (k : Type*) [Field k] (D : Type*) [DivisionRing D] [Algebra k D]

/-- The center of a division algebra as an algebra over the base field. -/
@[instance_reducible]
def centerAlgebra : Algebra k (Subring.center D) :=
  ((algebraMap k D).codRestrict (Subring.center D) fun r =>
    Subring.mem_center_iff.2 fun g => (Algebra.commutes r g).symm).toAlgebra

attribute [local instance] centerAlgebra

instance : IsScalarTower k (Subring.center D) D := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : Algebra.IsCentral (Subring.center D) D where
  out x hx := Algebra.mem_bot.2 ⟨⟨x, Subring.mem_center_iff.2 fun g =>
    Subalgebra.mem_center_iff.1 hx g⟩, rfl⟩

instance [FiniteDimensional k D] : FiniteDimensional k (Subring.center D) :=
  Module.Finite.of_injective (IsScalarTower.toAlgHom k (Subring.center D) D).toLinearMap
    Subtype.val_injective

end Center

/-- A commutative ring `L ⊗_k K`, `L/k` finite separable, is reduced. -/
theorem isReduced_tensorProduct_of_isSeparable (k L K : Type*) [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra k K] [FiniteDimensional k L] [Algebra.IsSeparable k L] :
    IsReduced (K ⊗[k] L) := by
  have : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  exact Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[k] L)

/-- The natural isomorphism `A ⊗_S (S ⊗_R B) ≅ A ⊗_R B` for a not necessarily commutative
`S`-algebra `A`. -/
def cancelBaseChange' (R S A B : Type*) [CommRing R] [CommRing S] [Algebra R S] [Ring A]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] [CommRing B] [Algebra R B] :
    A ⊗[S] (S ⊗[R] B) ≃ₐ[S] A ⊗[R] B :=
  AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S A B).symm
    (by simp [Algebra.TensorProduct.one_def]) <|
      LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ ↦ by simp)

/-- If `D` is a finite-dimensional central division algebra over `L` and `R` is a reduced commutative
Artinian `L`-algebra, then `D ⊗_L R` is semisimple. -/
theorem isSemisimpleRing_tensorProduct_of_isReduced (L D R : Type*) [Field L] [DivisionRing D]
    [Algebra L D] [Algebra.IsCentral L D] [FiniteDimensional L D] [CommRing R] [Algebra L R]
    [IsReduced R] [IsArtinianRing R] : IsSemisimpleRing (D ⊗[L] R) := by
  classical
  have : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have hF (I : MaximalSpectrum R) : IsSemisimpleRing (D ⊗[L] (R ⧸ I.asIdeal)) := by
    let _ : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have : IsSimpleRing ((R ⧸ I.asIdeal) ⊗[L] D) :=
      isSimpleRing_tensorProduct_of_isCentral (L := L) (D := D)
    have : IsArtinianRing ((R ⧸ I.asIdeal) ⊗[L] D) :=
      IsArtinianRing.of_finite (R ⧸ I.asIdeal) ((R ⧸ I.asIdeal) ⊗[L] D)
    exact (Algebra.TensorProduct.comm L (R ⧸ I.asIdeal) D).toRingEquiv.isSemisimpleRing
  let e : D ⊗[L] R ≃+* Π I : MaximalSpectrum R, D ⊗[L] (R ⧸ I.asIdeal) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[L] D)
      ((IsArtinianRing.equivPi R).restrictScalars L)).toRingEquiv.trans
    (Algebra.TensorProduct.piRight L L D fun I : MaximalSpectrum R => R ⧸ I.asIdeal).toRingEquiv
  exact e.symm.isSemisimpleRing

attribute [local instance] centerAlgebra in
/-- If `k` is perfect and `D` is a finite-dimensional division algebra over `k`, then `K ⊗_k D` is
semisimple for every field extension `K/k`. -/
theorem isSemisimpleRing_tensorProduct_divisionRing (k K D : Type*) [Field k] [PerfectField k]
    [Field K] [Algebra k K] [DivisionRing D] [Algebra k D] [FiniteDimensional k D] :
    IsSemisimpleRing (K ⊗[k] D) := by
  let L := Subring.center D
  have : IsReduced (L ⊗[k] K) :=
    have := isReduced_tensorProduct_of_isSeparable k L K
    isReduced_of_injective (Algebra.TensorProduct.comm k L K).toRingHom
      (Algebra.TensorProduct.comm k L K).injective
  have : IsArtinianRing (L ⊗[k] K) := by
    have : IsArtinianRing (K ⊗[k] L) := IsArtinianRing.of_finite K (K ⊗[k] L)
    exact (Algebra.TensorProduct.comm k K L).toRingEquiv.isArtinianRing
  have : Module.Finite L D := Module.Finite.of_restrictScalars_finite k L D
  have := isSemisimpleRing_tensorProduct_of_isReduced L D (L ⊗[k] K)
  exact ((Algebra.TensorProduct.comm k K D).toRingEquiv.trans
    (cancelBaseChange' k L D K).symm.toRingEquiv).symm.isSemisimpleRing

/-- If `k` is perfect and `A` is a finite-dimensional semisimple `k`-algebra, then `K ⊗_k A` is
semisimple for every field extension `K/k`. -/
theorem isSemisimpleRing_tensorProduct (k K A : Type*) [Field k] [PerfectField k] [Field K]
    [Algebra k K] [Ring A] [Algebra k A] [FiniteDimensional k A] [IsSemisimpleRing A] :
    IsSemisimpleRing (K ⊗[k] A) := by
  classical
  obtain ⟨n, D, d, _, _, _, -, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k A
  have hM (i : Fin n) : IsSemisimpleRing (K ⊗[k] Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
    have := isSemisimpleRing_tensorProduct_divisionRing k K (D i)
    let f : K ⊗[k] Matrix (Fin (d i)) (Fin (d i)) (D i) ≃+*
        Matrix (Fin (d i)) (Fin (d i)) (K ⊗[k] D i) :=
      (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) (matrixEquivTensor (Fin (d i)) k (D i))).toRingEquiv.trans <|
      (Algebra.TensorProduct.assoc k k k K (D i) (Matrix (Fin (d i)) (Fin (d i)) k)).symm.toRingEquiv.trans
      (matrixEquivTensor (Fin (d i)) k (K ⊗[k] D i)).symm.toRingEquiv
    exact f.symm.isSemisimpleRing
  let f : K ⊗[k] A ≃+* Π i, K ⊗[k] Matrix (Fin (d i)) (Fin (d i)) (D i) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e).toRingEquiv.trans
      (Algebra.TensorProduct.piRight k K K fun i => Matrix (Fin (d i)) (Fin (d i)) (D i)).toRingEquiv
  exact f.symm.isSemisimpleRing

end Ulthiel
