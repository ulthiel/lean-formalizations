/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Multifusion rings

Let `A` be a ring which is free of finite rank as a `ℤ`-module, with a basis `b i`, `i ∈ I`. Write
`b i * b j = ∑ l, N i j l • b l` and `1 = ∑ i, unit i • b i`. Following [EGNO, Definitions 3.1.1, 3.1.3
and 3.1.7], `A` is a *multifusion ring* if

* the coefficients `N i j l` and `unit i` are nonnegative integers,
* there is an involution `i ↦ i*` of `I` whose linear extension is an anti-involution of `A`,
* `τ (b i * b j) = 1` if `i = j*` and `0` otherwise, where `τ : A → ℤ` is the linear map with
  `τ (b i) = 1` if `b i` occurs in `1` and `τ (b i) = 0` otherwise.

It is a *fusion ring* if in addition `1` is a basis element. The fusion rules of a multifusion
category form a multifusion ring (`Ulthiel.TensorCategory.GrothendieckRing`), and Frobenius–Perron
dimensions are defined for fusion rings (`Ulthiel.TensorCategory.FPdim`).

The ring `A` is determined by `N` and `unit`. We therefore describe a multifusion ring by these data,
see `MultifusionRing`, and construct the ring `MultifusionRing.Elem` from them. In terms of the
structure constants, the anti-involution condition says `N j* i* l* = N i j l`.

## Main results

* `MultifusionRing.unit_eq`: every coefficient of `1` is `0` or `1` [EGNO, Proposition 3.1.4].
* `MultifusionRing.N_cyclic`: the number `N i j k*` is invariant under cyclic permutations of
  `i, j, k` [EGNO, Proposition 3.1.6].

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public section

open Finset

namespace TensorCategory

/-- A multifusion ring [EGNO, Definition 3.1.7] with basis indexed by `I`, given by its structure
constants: `N i j l` is the coefficient of `b l` in `b i * b j`, `unit i` is the coefficient of
`b i` in `1`, and `dual` is the involution of the basis. -/
structure MultifusionRing (I : Type*) [Fintype I] [DecidableEq I] where
  /-- The coefficient of `b l` in `b i * b j`. -/
  N : I → I → I → ℕ
  /-- The coefficient of `b i` in `1`. -/
  unit : I → ℕ
  /-- The involution of the basis. -/
  dual : I → I
  assoc (i j p l : I) : ∑ m, N i j m * N m p l = ∑ m, N j p m * N i m l
  unit_mul (j l : I) : ∑ i, unit i * N i j l = if j = l then 1 else 0
  mul_unit (j l : I) : ∑ i, unit i * N j i l = if j = l then 1 else 0
  dual_dual (i : I) : dual (dual i) = i
  N_dual (i j l : I) : N (dual j) (dual i) (dual l) = N i j l
  tau (i j : I) : ∑ l with unit l ≠ 0, N i j l = if i = dual j then 1 else 0

namespace MultifusionRing

variable {I : Type*} [Fintype I] [DecidableEq I] (R : MultifusionRing I)

/-- The involution of the basis as a permutation. -/
def dualEquiv : I ≃ I := Function.Involutive.toPerm R.dual R.dual_dual

theorem dual_injective : Function.Injective R.dual := R.dualEquiv.injective

theorem eq_dual_iff {i j : I} : i = R.dual j ↔ j = R.dual i := by
  constructor <;> rintro rfl <;> rw [R.dual_dual]

/-- The unit is self-dual. -/
theorem unit_dual (l : I) : R.unit (R.dual l) = R.unit l := by
  -- The coefficients of `1*` satisfy the axiom of a left unit.
  have hv (j l : I) : ∑ i, R.unit (R.dual i) * R.N i j l = if j = l then 1 else 0 := by
    have h : ∑ i, R.unit (R.dual i) * R.N (R.dual j) (R.dual i) (R.dual l) =
        ∑ i, R.unit i * R.N (R.dual j) i (R.dual l) :=
      Fintype.sum_equiv R.dualEquiv _ _ fun _ => rfl
    simp_rw [← R.N_dual _ j l]
    rw [h, R.mul_unit]
    simp [R.dual_injective.eq_iff]
  -- A left unit agrees with the right unit `1`.
  calc R.unit (R.dual l) = ∑ j, R.unit (R.dual j) * (if j = l then 1 else 0) := by simp
    _ = ∑ j, R.unit (R.dual j) * ∑ i, R.unit i * R.N j i l := by simp_rw [R.mul_unit]
    _ = ∑ i, R.unit i * ∑ j, R.unit (R.dual j) * R.N j i l := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = R.unit l := by simp_rw [hv]; simp

/-- Every coefficient of `1` is `0` or `1`, so `1` is the sum of the basis elements occurring in it
[EGNO, Proposition 3.1.4]. -/
theorem unit_eq (j : I) : R.unit j = if R.unit j ≠ 0 then 1 else 0 := by
  -- We compute `τ (b j * 1)` in two ways.
  have h1 : ∑ l with R.unit l ≠ 0, ∑ i, R.unit i * R.N j i l = if R.unit j ≠ 0 then 1 else 0 := by
    simp_rw [R.mul_unit]
    rw [sum_ite_eq]
    simp
  have h2 : ∑ l with R.unit l ≠ 0, ∑ i, R.unit i * R.N j i l = R.unit j := by
    rw [sum_comm]
    simp_rw [← mul_sum, R.tau, R.eq_dual_iff]
    simp [R.unit_dual]
  exact h2.symm.trans h1

theorem unit_le_one (j : I) : R.unit j ≤ 1 := by
  rw [R.unit_eq j]
  split_ifs <;> simp

/-- The number `N i j k*` is invariant under cyclic permutations of `i, j, k`
[EGNO, Proposition 3.1.6]. -/
theorem N_cyclic (i j k : I) : R.N i j (R.dual k) = R.N j k (R.dual i) := by
  -- Both sides are `τ (b i * b j * b k)`.
  calc R.N i j (R.dual k) = ∑ m, R.N i j m * ∑ l with R.unit l ≠ 0, R.N m k l := by
        simp_rw [R.tau]
        simp
    _ = ∑ l with R.unit l ≠ 0, ∑ m, R.N i j m * R.N m k l := by
        simp_rw [mul_sum]
        rw [sum_comm]
    _ = ∑ l with R.unit l ≠ 0, ∑ m, R.N j k m * R.N i m l := by
        simp_rw [R.assoc]
    _ = ∑ m, R.N j k m * ∑ l with R.unit l ≠ 0, R.N i m l := by
        simp_rw [mul_sum]
        rw [sum_comm]
    _ = R.N j k (R.dual i) := by
        simp_rw [R.tau, R.eq_dual_iff (i := i)]
        simp

/-- A multifusion ring is a fusion ring if `1` is a basis element [EGNO, Definition 3.1.7]. -/
def IsUnital : Prop := ∃ e : I, ∀ i, R.unit i = if i = e then 1 else 0

/-! ### The ring -/

/-- The ring described by a multifusion ring: the group `I → ℤ` with the multiplication given by the
structure constants. -/
def Elem (_R : MultifusionRing I) : Type _ := I → ℤ

instance : AddCommGroup R.Elem := inferInstanceAs (AddCommGroup (I → ℤ))

/-- The coefficients of an element. -/
def coeff : R.Elem ≃+ (I → ℤ) := AddEquiv.refl _

/-- The basis element `b i`. -/
def basis (i : I) : R.Elem := R.coeff.symm (Pi.single i 1)

theorem assoc_int (i j p l : I) :
    ∑ m, (R.N i j m : ℤ) * R.N m p l = ∑ m, (R.N j p m : ℤ) * R.N i m l := by
  exact_mod_cast R.assoc i j p l

omit [DecidableEq I] in
theorem sum_comm₄ {M : Type*} [AddCommMonoid M] (F : I → I → I → I → M) :
    ∑ m, ∑ p, ∑ i, ∑ j, F m p i j = ∑ i, ∑ j, ∑ p, ∑ m, F m p i j := by
  calc ∑ m, ∑ p, ∑ i, ∑ j, F m p i j = ∑ m, ∑ i, ∑ j, ∑ p, F m p i j := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [sum_comm]
    _ = ∑ i, ∑ j, ∑ p, ∑ m, F m p i j := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [sum_comm]

instance : Mul R.Elem where
  mul a b := R.coeff.symm fun l => ∑ i, ∑ j, R.coeff a i * R.coeff b j * R.N i j l

instance : One R.Elem where
  one := R.coeff.symm fun i => R.unit i

theorem coeff_mul (a b : R.Elem) (l : I) :
    R.coeff (a * b) l = ∑ i, ∑ j, R.coeff a i * R.coeff b j * R.N i j l := by
  change R.coeff (R.coeff.symm _) l = _
  simp

theorem coeff_one (i : I) : R.coeff 1 i = R.unit i := rfl

theorem ext {a b : R.Elem} (h : ∀ i, R.coeff a i = R.coeff b i) : a = b :=
  R.coeff.injective (funext h)

instance : Ring R.Elem where
  __ := (inferInstance : AddCommGroup R.Elem)
  mul_assoc a b c := by
    refine R.ext fun l => ?_
    simp only [coeff_mul, sum_mul, mul_sum]
    calc _ = ∑ i, ∑ j, ∑ p, R.coeff a i * R.coeff b j * R.coeff c p *
            ∑ m, (R.N i j m : ℤ) * R.N m p l := by
          refine (sum_comm₄ _).trans ?_
          simp only [mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
            sum_congr rfl fun _ _ => by ring
      _ = ∑ i, ∑ j, ∑ p, R.coeff a i * R.coeff b j * R.coeff c p *
            ∑ m, (R.N j p m : ℤ) * R.N i m l := by
          simp_rw [R.assoc_int]
      _ = _ := by
          simp only [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          refine (sum_congr rfl fun j _ => by rw [sum_comm]).trans ?_
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  one_mul a := by
    refine R.ext fun l => ?_
    rw [coeff_mul, sum_comm]
    calc _ = ∑ j, R.coeff a j * ((∑ i, R.unit i * R.N i j l : ℕ) : ℤ) := by
          push_cast
          simp_rw [mul_sum, coeff_one]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = R.coeff a l := by simp [R.unit_mul]
  mul_one a := by
    refine R.ext fun l => ?_
    rw [coeff_mul]
    calc _ = ∑ i, R.coeff a i * ((∑ j, R.unit j * R.N i j l : ℕ) : ℤ) := by
          push_cast
          simp_rw [mul_sum, coeff_one]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = R.coeff a l := by simp [R.mul_unit]
  left_distrib a b c := R.ext fun l => by
    simp [coeff_mul, mul_add, add_mul, sum_add_distrib]
  right_distrib a b c := R.ext fun l => by
    simp [coeff_mul, add_mul, sum_add_distrib]
  zero_mul a := R.ext fun l => by simp [coeff_mul]
  mul_zero a := R.ext fun l => by simp [coeff_mul]

theorem coeff_basis (i j : I) : R.coeff (R.basis i) j = if j = i then 1 else 0 := by
  simp [basis, Pi.single_apply]

/-- The product of two basis elements. -/
theorem coeff_basis_mul_basis (i j l : I) : R.coeff (R.basis i * R.basis j) l = R.N i j l := by
  rw [coeff_mul]
  simp [coeff_basis]

theorem eq_sum_basis (a : R.Elem) : a = ∑ i, R.coeff a i • R.basis i :=
  R.ext fun j => by
    rw [map_sum, Finset.sum_apply]
    simp only [map_zsmul, Pi.smul_apply, coeff_basis, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_univ, ite_true]

theorem basis_mul_basis (i j : I) : R.basis i * R.basis j = ∑ m, (R.N i j m : ℤ) • R.basis m :=
  R.ext fun l => by
    rw [coeff_basis_mul_basis, map_sum, Finset.sum_apply]
    simp only [map_zsmul, Pi.smul_apply, coeff_basis, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_univ, ite_true]

theorem one_eq_sum_basis : (1 : R.Elem) = ∑ i, (R.unit i : ℤ) • R.basis i := by
  conv_lhs => rw [R.eq_sum_basis 1]
  simp [coeff_one]

/-- The ring homomorphism to a commutative ring given by values `d i` on the basis which are
compatible with the unit and the structure constants. -/
def liftHom {S : Type*} [CommRing S] (d : I → S) (h1 : ∑ i, (R.unit i : S) * d i = 1)
    (hm : ∀ i j, ∑ m, (R.N i j m : S) * d m = d i * d j) : R.Elem →+* S where
  toFun a := ∑ i, (R.coeff a i : S) * d i
  map_one' := by simpa [coeff_one] using h1
  map_mul' a b := by
    simp only [coeff_mul]
    push_cast
    calc ∑ l, (∑ i, ∑ j, (R.coeff a i : S) * R.coeff b j * R.N i j l) * d l
        = ∑ i, ∑ j, (R.coeff a i : S) * R.coeff b j * ∑ l, (R.N i j l : S) * d l := by
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp_rw [hm, sum_mul, mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  map_zero' := by simp
  map_add' a b := by simp [add_mul, sum_add_distrib]

theorem liftHom_apply {S : Type*} [CommRing S] (d : I → S) (h1 hm) (a : R.Elem) :
    R.liftHom d h1 hm a = ∑ i, (R.coeff a i : S) * d i := rfl

theorem liftHom_basis {S : Type*} [CommRing S] (d : I → S) (h1 hm) (i : I) :
    R.liftHom d h1 hm (R.basis i) = d i := by
  simp [liftHom_apply, coeff_basis]

instance : Module.Finite ℤ R.Elem := Module.Finite.equiv R.coeff.toIntLinearEquiv.symm

/-- Every element of a multifusion ring is integral over `ℤ`. -/
theorem isIntegral (a : R.Elem) : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral a

end MultifusionRing

end TensorCategory
