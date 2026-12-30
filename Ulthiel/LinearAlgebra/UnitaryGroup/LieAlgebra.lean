/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Tactic

/-!
# The Lie algebra of a closed group of unitaries

Let `𝔸` be a finite-dimensional C*-algebra and let `G` be a closed group of unitary elements
(`ClosedUnitaryGroup`). The Lie algebra of `G` is the set of skew-adjoint `Z` such that `exp (t • Z) ∈ G` for all
real `t` (`lieAlgebra`). It is a real Lie algebra stable under conjugation by `G`; closure under sums follows from
the Lie product formula (`tendsto_lie_product`). `lieAlgebraC` is its complexification. This is the standard Lie
algebra of a closed linear group, needed for the proof of [Thi26, Theorem 1.2], where `G` is the closure of the image
of a braid group.

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open NormedSpace Filter Topology

namespace UnitaryGroup

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

/-- A closed group of unitary elements. -/
structure ClosedUnitaryGroup (𝔸 : Type*) [CStarAlgebra 𝔸] where
  carrier : Set 𝔸
  isClosed : IsClosed carrier
  one_mem : (1 : 𝔸) ∈ carrier
  mul_mem {x y : 𝔸} : x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  star_mem {x : 𝔸} : x ∈ carrier → star x ∈ carrier
  mem_unitary {x : 𝔸} : x ∈ carrier → x ∈ unitary 𝔸

namespace ClosedUnitaryGroup

variable (G : ClosedUnitaryGroup 𝔸)

theorem pow_mem {x : 𝔸} (hx : x ∈ G.carrier) (n : ℕ) : x ^ n ∈ G.carrier := by
  induction n with
  | zero => simpa using G.one_mem
  | succ n ih => rw [pow_succ]; exact G.mul_mem ih hx

/-- The Lie algebra as a set. -/
def lieSet : Set 𝔸 := {Z | star Z = -Z ∧ ∀ t : ℝ, exp (t • Z) ∈ G.carrier}

theorem norm_le_one_of_unitary {x : 𝔸} (hx : x ∈ unitary 𝔸) : ‖x‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial 𝔸 with h | h
  · rw [Subsingleton.elim x 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hx).le

theorem norm_pow_sub_pow_le {a b : 𝔸} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  have hpow : ∀ m : ℕ, ‖a ^ m * (a - b)‖ ≤ ‖a - b‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc ‖a ^ (m + 1) * (a - b)‖ = ‖a * (a ^ m * (a - b))‖ := by rw [pow_succ', mul_assoc]
        _ ≤ ‖a‖ * ‖a ^ m * (a - b)‖ := norm_mul_le _ _
        _ ≤ 1 * ‖a - b‖ := mul_le_mul ha ih (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  induction n with
  | zero => simp
  | succ n ih =>
    have : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [this]
    calc _ ≤ ‖a ^ n * (a - b)‖ + ‖(a ^ n - b ^ n) * b‖ := norm_add_le _ _
      _ ≤ ‖a - b‖ + n * ‖a - b‖ * 1 := by
        refine add_le_add (hpow n) ((norm_mul_le _ _).trans ?_)
        exact mul_le_mul ih hb (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; ring

theorem exp_smul_natCast (Z : 𝔸) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    exp ((t / n) • Z) ^ n = exp (t • Z) := by
  let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [← exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  field_simp

theorem exp_unitary {Z : 𝔸} (hZ : star Z = -Z) (t : ℝ) : exp (t • Z) ∈ unitary 𝔸 := by
  let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hs : star (t • Z) = -(t • Z) := by rw [star_smul, hZ, star_trivial, smul_neg]
  rw [Unitary.mem_iff, star_exp, hs]
  constructor
  · rw [← exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel, exp_zero]
  · rw [← exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel, exp_zero]

/-- The Lie product formula. -/
theorem tendsto_lie_product {X Y : 𝔸} (hX : star X = -X) (hY : star Y = -Y) :
    Tendsto (fun n : ℕ => (exp ((1 / (n : ℝ)) • X) * exp ((1 / (n : ℝ)) • Y)) ^ n) atTop
      (𝓝 (exp (X + Y))) := by
  let F : ℝ → 𝔸 := fun t => exp (t • X) * exp (t • Y) - exp (t • (X + Y))
  have hF : HasDerivAt F 0 0 := by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0)
    have h2 := h1.sub (hasDerivAt_exp_smul_const (𝕂 := ℝ) (X + Y) 0)
    convert h2 using 1
    simp
  have hslope : Tendsto (fun n : ℕ => (n : ℝ) • F (1 / n)) atTop (𝓝 0) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hF
    have hseq : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [hn]
    refine (h.comp hseq).congr fun n => ?_
    simp [slope, F]
  have hX' : ∀ n : ℕ, exp ((1 / (n : ℝ)) • X) ∈ unitary 𝔸 := fun n => exp_unitary hX _
  have hY' : ∀ n : ℕ, exp ((1 / (n : ℝ)) • Y) ∈ unitary 𝔸 := fun n => exp_unitary hY _
  have hXY : star (X + Y) = -(X + Y) := by rw [star_add, hX, hY, neg_add]
  have hdiff : Tendsto (fun n : ℕ => (exp ((1 / (n : ℝ)) • X) * exp ((1 / (n : ℝ)) • Y)) ^ n -
      exp (X + Y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp hslope)
    filter_upwards [eventually_ne_atTop 0] with n hn
    have h1 : exp (X + Y) = exp ((1 / (n : ℝ)) • (X + Y)) ^ n := by
      rw [exp_smul_natCast _ _ hn, one_smul]
    rw [h1]
    refine (norm_pow_sub_pow_le (norm_le_one_of_unitary ((unitary 𝔸).mul_mem (hX' n) (hY' n)))
      (norm_le_one_of_unitary (exp_unitary hXY _)) n).trans ?_
    simp [F, norm_smul]
  simpa using hdiff.add_const (exp (X + Y))

theorem add_mem_lieSet {X Y : 𝔸} (hX : X ∈ G.lieSet) (hY : Y ∈ G.lieSet) : X + Y ∈ G.lieSet := by
  refine ⟨by rw [star_add, hX.1, hY.1, neg_add], fun t => ?_⟩
  have hX' : star (t • X) = -(t • X) := by rw [star_smul, hX.1, star_trivial, smul_neg]
  have hY' : star (t • Y) = -(t • Y) := by rw [star_smul, hY.1, star_trivial, smul_neg]
  rw [smul_add]
  refine G.isClosed.mem_of_tendsto (tendsto_lie_product hX' hY') (Eventually.of_forall fun n => ?_)
  rw [smul_smul, smul_smul]
  exact G.pow_mem (G.mul_mem (hX.2 _) (hY.2 _)) n

/-- The Lie algebra as a real subspace. -/
def lieAlgebra : Submodule ℝ 𝔸 where
  carrier := G.lieSet
  add_mem' hX hY := G.add_mem_lieSet hX hY
  zero_mem' := ⟨by simp, fun t => by simpa using G.one_mem⟩
  smul_mem' c Z hZ := ⟨by rw [star_smul, hZ.1, star_trivial, smul_neg], fun t => by
    rw [smul_smul]; exact hZ.2 _⟩

theorem mem_lieAlgebra {Z : 𝔸} :
    Z ∈ G.lieAlgebra ↔ star Z = -Z ∧ ∀ t : ℝ, exp (t • Z) ∈ G.carrier := Iff.rfl

theorem conj_mem_lieAlgebra {g Z : 𝔸} (hg : g ∈ G.carrier) (hZ : Z ∈ G.lieAlgebra) :
    g * Z * star g ∈ G.lieAlgebra := by
  let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hu := G.mem_unitary hg
  have h1 : star g * g = 1 := Unitary.star_mul_self_of_mem hu
  have h2 : g * star g = 1 := Unitary.mul_star_self_of_mem hu
  refine ⟨?_, fun t => ?_⟩
  · rw [star_mul, star_mul, star_star, hZ.1]; noncomm_ring
  · let U : 𝔸ˣ := ⟨g, star g, h2, h1⟩
    have : t • (g * Z * star g) = U * (t • Z) * (U⁻¹ : 𝔸ˣ) := by
      change _ = g * (t • Z) * star g
      rw [mul_smul_comm, smul_mul_assoc]
    rw [this, exp_units_conj]
    exact G.mul_mem (G.mul_mem hg (hZ.2 t)) (G.star_mem hg)

theorem bracket_mem_lieAlgebra [FiniteDimensional ℝ 𝔸] {X Y : 𝔸} (hX : X ∈ G.lieAlgebra)
    (hY : Y ∈ G.lieAlgebra) : X * Y - Y * X ∈ G.lieAlgebra := by
  let f : ℝ → 𝔸 := fun t => exp (t • X) * Y * exp (t • (-X))
  have hf : HasDerivAt f (X * Y - Y * X) 0 := by
    have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const Y).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0)
    convert h using 1
    simp [sub_eq_add_neg]
  have hmem : ∀ t : ℝ, f t ∈ G.lieAlgebra := by
    intro t
    have hs : exp (t • (-X)) = star (exp (t • X)) := by
      rw [star_exp, star_smul, hX.1, star_trivial]
    change exp (t • X) * Y * exp (t • (-X)) ∈ _
    rw [hs]
    exact G.conj_mem_lieAlgebra (hX.2 t) hY
  have hclosed : IsClosed (G.lieAlgebra : Set 𝔸) := G.lieAlgebra.isClosed_of_finiteDimensional
  refine hclosed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hf) ?_
  refine Eventually.of_forall fun t => ?_
  rw [slope, vsub_eq_sub]
  exact G.lieAlgebra.smul_mem _ (G.lieAlgebra.sub_mem (hmem t) (hmem 0))

/-- The complexified Lie algebra. -/
def lieAlgebraC : Submodule ℂ 𝔸 := Submodule.span ℂ (G.lieAlgebra : Set 𝔸)

theorem subset_lieAlgebraC {Z : 𝔸} (hZ : Z ∈ G.lieAlgebra) : Z ∈ G.lieAlgebraC :=
  Submodule.subset_span hZ

theorem bracket_mem_lieAlgebraC [FiniteDimensional ℝ 𝔸] {X Y : 𝔸} (hX : X ∈ G.lieAlgebraC)
    (hY : Y ∈ G.lieAlgebraC) : X * Y - Y * X ∈ G.lieAlgebraC := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    induction hY using Submodule.span_induction with
    | mem Y hY => exact G.subset_lieAlgebraC (G.bracket_mem_lieAlgebra hX hY)
    | zero => simp
    | add Y Z _ _ hY hZ =>
      have : X * (Y + Z) - (Y + Z) * X = (X * Y - Y * X) + (X * Z - Z * X) := by noncomm_ring
      rw [this]; exact Submodule.add_mem _ hY hZ
    | smul c Y _ hY =>
      have : X * (c • Y) - (c • Y) * X = c • (X * Y - Y * X) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [this]; exact Submodule.smul_mem _ c hY
  | zero => simp
  | add X Z _ _ hX hZ =>
    have : (X + Z) * Y - Y * (X + Z) = (X * Y - Y * X) + (Z * Y - Y * Z) := by noncomm_ring
    rw [this]; exact Submodule.add_mem _ hX hZ
  | smul c X _ hX =>
    have : (c • X) * Y - Y * (c • X) = c • (X * Y - Y * X) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [this]; exact Submodule.smul_mem _ c hX

theorem conj_mem_lieAlgebraC {g Z : 𝔸} (hg : g ∈ G.carrier) (hZ : Z ∈ G.lieAlgebraC) :
    g * Z * star g ∈ G.lieAlgebraC := by
  induction hZ using Submodule.span_induction with
  | mem Z hZ => exact G.subset_lieAlgebraC (G.conj_mem_lieAlgebra hg hZ)
  | zero => simp
  | add Y Z _ _ hY hZ => rw [mul_add, add_mul]; exact Submodule.add_mem _ hY hZ
  | smul c Z _ hZ => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hZ

/-- Every element of the complexified Lie algebra is of the form `X + i Y`. -/
theorem exists_of_mem_lieAlgebraC {Z : 𝔸} (hZ : Z ∈ G.lieAlgebraC) :
    ∃ X ∈ G.lieAlgebra, ∃ Y ∈ G.lieAlgebra, Z = X + Complex.I • Y := by
  induction hZ using Submodule.span_induction with
  | mem Z hZ => exact ⟨Z, hZ, 0, G.lieAlgebra.zero_mem, by simp⟩
  | zero => exact ⟨0, G.lieAlgebra.zero_mem, 0, G.lieAlgebra.zero_mem, by simp⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨X, hX, Y, hY, rfl⟩ := h1
    obtain ⟨X', hX', Y', hY', rfl⟩ := h2
    exact ⟨X + X', G.lieAlgebra.add_mem hX hX', Y + Y', G.lieAlgebra.add_mem hY hY', by
      rw [smul_add]; abel⟩
  | smul c _ _ h =>
    obtain ⟨X, hX, Y, hY, rfl⟩ := h
    refine ⟨c.re • X - c.im • Y, G.lieAlgebra.sub_mem (G.lieAlgebra.smul_mem _ hX)
      (G.lieAlgebra.smul_mem _ hY), c.im • X + c.re • Y, G.lieAlgebra.add_mem
      (G.lieAlgebra.smul_mem _ hX) (G.lieAlgebra.smul_mem _ hY), ?_⟩
    have hr : ∀ (r : ℝ) (W : 𝔸), r • W = (r : ℂ) • W := fun r W => (Complex.coe_smul r W).symm
    simp only [hr, smul_add, smul_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    have hI : ((c.re : ℂ) + c.im * Complex.I) * Complex.I = Complex.I * c.re - c.im := by
      linear_combination (c.im : ℂ) * Complex.I_mul_I
    rw [hI, add_smul, sub_smul, mul_comm (c.im : ℂ) Complex.I]
    abel

/-- A skew-adjoint element of the complexified Lie algebra is in the Lie algebra. -/
theorem mem_lieAlgebra_of_mem_lieAlgebraC {Z : 𝔸} (hZ : Z ∈ G.lieAlgebraC) (hs : star Z = -Z) :
    Z ∈ G.lieAlgebra := by
  obtain ⟨X, hX, Y, hY, rfl⟩ := G.exists_of_mem_lieAlgebraC hZ
  have h : Complex.I • Y = 0 := by
    have h1 : star (X + Complex.I • Y) = -X + Complex.I • Y := by
      rw [star_add, hX.1, star_smul, hY.1]
      simp
    rw [h1, neg_add] at hs
    have h2 : Complex.I • Y = -(Complex.I • Y) := add_left_cancel hs
    have h3 : (2 : ℂ) • (Complex.I • Y) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  rw [h, add_zero]
  exact hX

end ClosedUnitaryGroup

end UnitaryGroup
