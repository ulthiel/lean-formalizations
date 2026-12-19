/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisPrimitive
public import Ulthiel.ComplexReflectionGroup.Classification.ShephardTodd

/-!
# Real line systems in `ℝ⁵` and their complexification

Let `Y ⊆ ℝ⁵` be a finite set of unit vectors that is closed under `y' ↦ 2 (y, y') y - y'` for all
`y, y' ∈ Y`, and suppose that `(y, y')²` is `0`, `1/4`, `1/2`, `(3 ± √5)/8` or `1` for all
`y, y' ∈ Y`. The lines `ℂ y` in `ℂ⁵` then form a star-closed line system in which every product of
two reflections has order at most `5` (`isKSystem_axLines_*`), and it is real in the sense of
`IsRealSet`. If it spans `ℂ⁵` and is indecomposable, the classification of the `k`-systems of
Lehrer and Taylor [LT, Definition 7.6] leaves `A₅`, `D₅` and `B₅` (`axLines_classification`): the
models of complex systems contain a non-real triangle, and the remaining real models have rank at
most `4` or at least `6`.

This serves the description of the axes of the reflections of order `2` in a primitive group of
rank two (`SymplecticReflectionGroup.OrderThree.IsQFrame.axisSet_cases`), a step of the
classification of these groups (`SymplecticReflectionGroup.OrderThree.classification_four`). Apart
from the classification of the `k`-systems, the arguments are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module Submodule ComplexReflectionGroup

namespace SymplecticReflectionGroup

/-- `ℂ⁵`. -/
abbrev C5 := EuclideanSpace ℂ (Fin 5)

/-- The vector `y ∈ ℝ⁵` as a vector of `ℂ⁵`. -/
noncomputable def cplx (y : Fin 5 → ℝ) : C5 := WithLp.toLp 2 fun i => (y i : ℂ)

theorem cplx_apply (y : Fin 5 → ℝ) (i : Fin 5) : cplx y i = (y i : ℂ) := rfl

theorem inner_cplx (y y' : Fin 5 → ℝ) : inner ℂ (cplx y) (cplx y') = (dot y y' : ℂ) := by
  simp only [PiLp.inner_apply, cplx_apply, dot, RCLike.inner_apply, Complex.conj_ofReal]
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cplx_sub_smul (y y' : Fin 5 → ℝ) (t : ℝ) :
    cplx (fun k => y' k - t * y k) = cplx y' - (t : ℂ) • cplx y := by
  ext i; simp [cplx_apply]

theorem cplx_add (y y' : Fin 5 → ℝ) : cplx (y + y') = cplx y + cplx y' := by
  ext i; simp [cplx_apply]

theorem cplx_smul (t : ℝ) (y : Fin 5 → ℝ) : cplx (t • y) = (t : ℂ) • cplx y := by
  ext i; simp [cplx_apply]

theorem norm_cplx {y : Fin 5 → ℝ} (hy : dot y y = 1) : ‖cplx y‖ = 1 := by
  have h : ‖cplx y‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, inner_cplx, hy]; simp
  nlinarith [norm_nonneg (cplx y)]

theorem cplx_ne_zero {y : Fin 5 → ℝ} (hy : dot y y = 1) : cplx y ≠ 0 := fun h => by
  simpa [h] using norm_cplx hy

/-- The reflection in `ℂ y` restricts to the reflection in `y` on `ℝ⁵`. -/
theorem lineReflection_cplx {y : Fin 5 → ℝ} (hy : dot y y = 1) (y' : Fin 5 → ℝ) :
    lineReflection (ℂ ∙ cplx y) (cplx y') = cplx (fun k => y' k - 2 * dot y y' * y k) := by
  rw [lineReflection_apply_of_eq_span (norm_cplx hy) rfl, inner_cplx,
    show (fun k => y' k - 2 * dot y y' * y k) = fun k => y' k - (2 * dot y y') * y k from rfl,
    cplx_sub_smul]
  push_cast; rfl

/-- The lines `ℂ y`, `y ∈ Y`. -/
noncomputable def axLines (Y : Set (Fin 5 → ℝ)) : Set (Submodule ℂ C5) := (fun y => ℂ ∙ cplx y) '' Y

/-- The admissible values of `(y, y')` for unit vectors `y, y'`. -/
def AngleOk (t : ℝ) : Prop :=
  t ^ 2 = 0 ∨ t ^ 2 = 1 / 4 ∨ t ^ 2 = 1 / 2 ∨ t ^ 2 = (3 + √5) / 8 ∨ t ^ 2 = (3 - √5) / 8 ∨
    t ^ 2 = 1

variable {Y : Set (Fin 5 → ℝ)}

/-- The standing hypotheses on `Y`. -/
structure IsAxisSystem (Y : Set (Fin 5 → ℝ)) : Prop where
  finite : Y.Finite
  unit : ∀ y ∈ Y, dot y y = 1
  star : ∀ y ∈ Y, ∀ y' ∈ Y, (fun k => 2 * dot y y' * y k - y' k) ∈ Y
  angle : ∀ y ∈ Y, ∀ y' ∈ Y, AngleOk (dot y y')

namespace IsAxisSystem

variable (hY : IsAxisSystem Y)
include hY

theorem isLineSystem : IsLineSystem (axLines Y) := by
  rintro _ ⟨y, hy, rfl⟩
  exact finrank_span_singleton (cplx_ne_zero (hY.unit y hy))

theorem isStarClosed : IsStarClosed (axLines Y) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
  refine ⟨_, hY.star y hy y' hy', ?_⟩
  rw [map_span_singleton_linMap, lineReflection_cplx (hY.unit y hy)]
  rw [show (fun k => y' k - 2 * dot y y' * y k) = -(fun k => 2 * dot y y' * y k - y' k) by
    funext k; simp]
  have : cplx (-(fun k => 2 * dot y y' * y k - y' k)) = -cplx (fun k => 2 * dot y y' * y k - y' k) :=
    by ext i; simp [cplx_apply]
  rw [this, ← neg_one_smul ℂ (cplx _), span_singleton_smul_eq isUnit_one.neg]

theorem finite_axLines : (axLines Y).Finite := hY.finite.image _

omit hY in
theorem isRealSet : IsRealSet (axLines Y) := by
  refine isRealSet_of_reps (R := cplx '' Y) ?_ ?_
  · rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩
    rw [inner_cplx, Complex.ofReal_im]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩

omit hY in
/-- Unit vectors with `(y, y')² = 1` are equal up to sign. -/
theorem eq_or_eq_neg {y y' : Fin 5 → ℝ} (hy : dot y y = 1) (hy' : dot y' y' = 1)
    (h : dot y y' ^ 2 = 1) : y' = dot y y' • y := by
  set t := dot y y'
  have hz : dot (y' - t • y) (y' - t • y) = 0 := by
    have e : dot (y' - t • y) (y' - t • y) = dot y' y' - 2 * t * dot y y' + t ^ 2 * dot y y := by
      simp only [dot, Fin.sum_univ_five, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, hy, hy']; simp only [t] at h ⊢; nlinarith
  have hzero : ∀ i, (y' - t • y) i = 0 := by
    intro i
    simp only [dot, Fin.sum_univ_five] at hz
    have := sq_nonneg ((y' - t • y) 0); have := sq_nonneg ((y' - t • y) 1)
    have := sq_nonneg ((y' - t • y) 2); have := sq_nonneg ((y' - t • y) 3)
    have := sq_nonneg ((y' - t • y) 4)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith
  funext i
  have := hzero i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

omit hY in
theorem span_eq_of_sq_eq_one {y y' : Fin 5 → ℝ} (hy : dot y y = 1) (hy' : dot y' y' = 1)
    (h : dot y y' ^ 2 = 1) : ℂ ∙ cplx y' = ℂ ∙ cplx y := by
  rw [eq_or_eq_neg hy hy' h, cplx_smul]
  refine span_singleton_smul_eq (IsUnit.mk0 _ ?_) _
  intro h0
  rw [Complex.ofReal_eq_zero] at h0
  rw [h0] at h; norm_num at h

/-- The powers of a product of two reflections of `axLines Y` that are `1`. -/
theorem pow_eq_one {y y' : Fin 5 → ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) :
    let u := lineReflection (ℂ ∙ cplx y) * lineReflection (ℂ ∙ cplx y')
    (dot y y' ^ 2 = 0 → u ^ 2 = 1) ∧ (dot y y' ^ 2 = 1 / 4 → u ^ 3 = 1) ∧
      (dot y y' ^ 2 = 1 / 2 → u ^ 4 = 1) ∧
      (dot y y' ^ 2 = (3 + √5) / 8 ∨ dot y y' ^ 2 = (3 - √5) / 8 → u ^ 5 = 1) ∧
      (dot y y' ^ 2 = 1 → u = 1) := by
  intro u
  have hn : ‖inner ℂ (cplx y) (cplx y')‖ ^ 2 = dot y y' ^ 2 := by
    rw [inner_cplx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have P := lineReflection_mul_pow_eq_one (norm_cplx (hY.unit y hy)) (norm_cplx (hY.unit y' hy'))
  rw [hn] at P
  refine ⟨P.1, P.2.1, P.2.2.1, P.2.2.2, fun h => ?_⟩
  have hl := span_eq_of_sq_eq_one (hY.unit y hy) (hY.unit y' hy') h
  simp only [u, hl]
  ext x
  simp [lineReflection]

theorem isOfFinOrder {y y' : Fin 5 → ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) :
    IsOfFinOrder (lineReflection (ℂ ∙ cplx y) * lineReflection (ℂ ∙ cplx y')) := by
  obtain ⟨P2, P3, P4, P5, P1⟩ := hY.pow_eq_one hy hy'
  rcases hY.angle y hy y' hy' with h | h | h | h | h | h
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, P2 h⟩
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, three_pos, P3 h⟩
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨4, four_pos, P4 h⟩
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, P5 (Or.inl h)⟩
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, P5 (Or.inr h)⟩
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by rw [pow_one, P1 h]⟩

/-- The order of a product of two reflections of `axLines Y`, read off from `(y, y')`. -/
theorem orderOf_iff {y y' : Fin 5 → ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) :
    let u := lineReflection (ℂ ∙ cplx y) * lineReflection (ℂ ∙ cplx y')
    (orderOf u = 3 ↔ dot y y' ^ 2 = 1 / 4) ∧ (orderOf u = 4 ↔ dot y y' ^ 2 = 1 / 2) ∧
      (orderOf u = 5 ↔ dot y y' ^ 2 = (3 + √5) / 8 ∨ dot y y' ^ 2 = (3 - √5) / 8) := by
  intro u
  have hn : ‖inner ℂ (cplx y) (cplx y')‖ ^ 2 = dot y y' ^ 2 := by
    rw [inner_cplx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have O := orderOf_lineReflection_mul (norm_cplx (hY.unit y hy)) (norm_cplx (hY.unit y' hy'))
    (hY.isOfFinOrder hy hy')
  rw [hn] at O
  exact O.2

/-- If no value `(y, y')²` exceeds the bound of `k`, all products have order at most `k`. -/
theorem orderOf_le {y y' : Fin 5 → ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) {k : ℕ} (hk : 2 ≤ k)
    (h3 : k < 3 → dot y y' ^ 2 ≠ 1 / 4) (h4 : k < 4 → dot y y' ^ 2 ≠ 1 / 2)
    (h5 : k < 5 → dot y y' ^ 2 ≠ (3 + √5) / 8 ∧ dot y y' ^ 2 ≠ (3 - √5) / 8) :
    orderOf (lineReflection (ℂ ∙ cplx y) * lineReflection (ℂ ∙ cplx y')) ≤ k := by
  obtain ⟨P2, P3, P4, P5, P1⟩ := hY.pow_eq_one hy hy'
  rcases hY.angle y hy y' hy' with h | h | h | h | h | h
  · exact (orderOf_le_of_pow_eq_one two_pos (P2 h)).trans hk
  · exact (orderOf_le_of_pow_eq_one three_pos (P3 h)).trans (by by_contra hc; exact h3 (by omega) h)
  · exact (orderOf_le_of_pow_eq_one four_pos (P4 h)).trans (by by_contra hc; exact h4 (by omega) h)
  · exact (orderOf_le_of_pow_eq_one (by norm_num) (P5 (Or.inl h))).trans
      (by by_contra hc; exact (h5 (by omega)).1 h)
  · exact (orderOf_le_of_pow_eq_one (by norm_num) (P5 (Or.inr h))).trans
      (by by_contra hc; exact (h5 (by omega)).2 h)
  · rw [P1 h, orderOf_one]; omega

omit hY in
/-- If `Y` spans `ℝ⁵`, the lines `ℂ y` span `ℂ⁵`. -/
theorem sSup_axLines (hspan : span ℝ Y = ⊤) : sSup (axLines Y) = ⊤ := by
  set S := sSup (axLines Y)
  let T : Submodule ℝ (Fin 5 → ℝ) :=
    { carrier := {y | cplx y ∈ S}
      add_mem' := fun {a b} ha hb => by
        change cplx (a + b) ∈ S; rw [cplx_add]; exact S.add_mem ha hb
      zero_mem' := by
        change cplx 0 ∈ S
        rw [show cplx 0 = 0 by ext i; simp [cplx_apply]]; exact S.zero_mem
      smul_mem' := fun t a ha => by
        change cplx (t • a) ∈ S; rw [cplx_smul]; exact S.smul_mem _ ha }
  have hYT : span ℝ Y ≤ T := by
    rw [span_le]
    intro y hy
    exact (le_sSup ⟨y, hy, rfl⟩ : ℂ ∙ cplx y ≤ S) (mem_span_singleton_self _)
  rw [hspan] at hYT
  refine eq_top_iff.mpr fun v _ => ?_
  have hv : v = ∑ i, v i • cplx (Pi.single i 1) := by
    ext j; simp [cplx_apply, Pi.single_apply, apply_ite]
  rw [hv]
  exact S.sum_mem fun i _ => S.smul_mem _ (hYT (Submodule.mem_top (x := Pi.single i 1)))

end IsAxisSystem

/-! ### The classification -/

section Classification

variable {L : Set (Submodule ℂ C5)}

theorem finrank_C5 : finrank ℂ C5 = 5 := finrank_euclideanSpace_fin

theorem eq_top_of_forall_le (hS : sSup L = ⊤) {W : Submodule ℂ C5} (h : ∀ ℓ ∈ L, ℓ ≤ W) :
    W = ⊤ :=
  top_unique (hS ▸ sSup_le h)

/-- A spanning line system does not lie in the span of fewer than `5` vectors. -/
theorem false_of_le_span (hS : sSup L = ⊤) {ι : Type*} [Fintype ι] (hc : Fintype.card ι < 5)
    (f : ι → C5) (h : ∀ ℓ ∈ L, ℓ ≤ span ℂ (Set.range f)) : False := by
  have htop := eq_top_of_forall_le hS h
  have := finrank_range_le_card (R := ℂ) f
  change finrank ℂ (span ℂ _) ≤ _ at this
  rw [htop, finrank_top, finrank_C5] at this
  omega

/-- A spanning line system in the span of an orthonormal family `g` forces `5` members. -/
theorem eq_five_of_le_span (hS : sSup L = ⊤) {m : ℕ} {g : Fin m → C5} (hg : Orthonormal ℂ g)
    (h : ∀ ℓ ∈ L, ℓ ≤ span ℂ (Set.range g)) : m = 5 := by
  have h1 := hg.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_C5] at h1
  by_contra hm
  exact false_of_le_span hS (by rw [Fintype.card_fin]; omega) g h

/-- A real line system contains no `D_3^{(k)}` when there is a non-real `k`-th root of unity. -/
theorem not_hasDLines_of_isRealSet (hR : IsRealSet L) {k : ℕ} {ζ : ℂ} (hζk : ζ ^ k = 1)
    (hζ : ζ.im ≠ 0) : ¬ HasDLines k L 3 := by
  rintro ⟨g, hg, hsub⟩
  exact not_isRealSet_of_dvecs hg (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    hζ (hsub ⟨0, 1, by decide, 1, one_pow _, rfl⟩) (hsub ⟨1, 2, by decide, ζ, hζk, rfl⟩)
    (hsub ⟨2, 0, by decide, 1, one_pow _, rfl⟩) hR

theorem omega_pow_three : omega ^ 3 = 1 := by
  rw [pow_succ, omega_sq]
  linear_combination -omega_sq

theorem zeta5_im_ne_zero : zeta5.im ≠ 0 := by
  simp only [zeta5, fifthRoot]
  rw [Complex.exp_ofReal_mul_I_im]
  refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
  · positivity
  · have := Real.pi_pos; push_cast; linarith

/-- A real spanning `5`-system in `ℂ⁵` does not exist. -/
theorem false_of_fiveSystem (hS : sSup L = ⊤) (hK : IsKSystem 5 L) (hind : ¬ IsDecomposable L)
    (hR : IsRealSet L) : False := by
  obtain ⟨e0, e1, -, rfl | ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩ | ⟨p0, p2, -, -, -, rfl⟩⟩ :=
    fiveSystem_noD3 hK hind (not_hasDLines_of_isRealSet hR zeta5_pow_five zeta5_im_ne_zero)
  · exact false_of_le_span hS (f := ![e0, e1]) (by simp) fun ℓ hℓ => bLines_le_span (Or.inl hℓ)
  · exact false_of_le_span hS (f := ![e0, e1, u]) (by simp)
      (h3Lines_le_span (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩) (subset_span ⟨2, rfl⟩))
  · have m0 : e0 ∈ span ℂ (Set.range ![e0, e1, u]) := subset_span ⟨0, rfl⟩
    have m1 : e1 ∈ span ℂ (Set.range ![e0, e1, u]) := subset_span ⟨1, rfl⟩
    have mu : u ∈ span ℂ (Set.range ![e0, e1, u]) := subset_span ⟨2, rfl⟩
    have hW : ∀ ℓ ∈ h3Lines e0 e1 u ∪ h3Lines e0 e1 (kappa0 • u),
        ℓ ≤ span ℂ (Set.range ![e0, e1, u]) := fun ℓ hℓ =>
      hℓ.elim (h3Lines_le_span m0 m1 mu ℓ) (h3Lines_le_span m0 m1 (smul_mem _ _ mu) ℓ)
    exact false_of_le_span hS (f := ![e0, e1, u]) (by simp) (starClosure_le_span hW)
  · have m0 : e0 ∈ span ℂ (Set.range ![e0, e1, p0, p2]) := subset_span ⟨0, rfl⟩
    have m1 : e1 ∈ span ℂ (Set.range ![e0, e1, p0, p2]) := subset_span ⟨1, rfl⟩
    have m2 : p0 ∈ span ℂ (Set.range ![e0, e1, p0, p2]) := subset_span ⟨2, rfl⟩
    have m3 : p2 ∈ span ℂ (Set.range ![e0, e1, p0, p2]) := subset_span ⟨3, rfl⟩
    have hW : ∀ ℓ ∈ h3Lines e0 e1 p0 ∪ h3Lines e0 e1 p2,
        ℓ ≤ span ℂ (Set.range ![e0, e1, p0, p2]) := fun ℓ hℓ =>
      hℓ.elim (h3Lines_le_span m0 m1 m2 ℓ) (h3Lines_le_span m0 m1 m3 ℓ)
    exact false_of_le_span hS (f := ![e0, e1, p0, p2]) (by simp) (starClosure_le_span hW)

/-- **The real rank-`5` line systems.** Let `Y` satisfy the standing hypotheses, span `ℝ⁵`, and
let the lines `ℂ y` form an indecomposable system. Then this system is `A₅` (given by a simplex
family of `6` vectors), `D₅` or `B₅` (given by an orthonormal basis).

By [LT, Theorems 7.31, 7.39, 7.40, 8.19], read through `threeSystem_real`, `fourSystem_bTwo` and
`fiveSystem_noD3`: the systems containing `D_3^{(k)}`, `k = 3, 4, 5`, are not real, and the other
models have rank different from `5`. -/
theorem axLines_classification (hY : IsAxisSystem Y) (hspan : span ℝ Y = ⊤)
    (hind : ¬ IsDecomposable (axLines Y)) :
    (∃ b : Fin 6 → C5, IsSimplex b ∧ axLines Y = dLines b 1) ∨
      ∃ g : Fin 5 → C5, Orthonormal ℂ g ∧ (axLines Y = dLines g 2 ∨ axLines Y = bLines g 2) := by
  have hS := IsAxisSystem.sSup_axLines hspan
  have hR := IsAxisSystem.isRealSet (Y := Y)
  -- the systems in the span of at most four vectors
  have small : ∀ {n : ℕ} (f : Fin n → C5), n < 5 →
      (∀ ℓ ∈ axLines Y, ℓ ≤ span ℂ (Set.range f)) → False := fun f hn h =>
    false_of_le_span hS (by rwa [Fintype.card_fin]) f h
  -- the orders of the products
  have hsys : ∀ k, 2 ≤ k → (∀ y ∈ Y, ∀ y' ∈ Y, (k < 3 → dot y y' ^ 2 ≠ 1 / 4) ∧
      (k < 4 → dot y y' ^ 2 ≠ 1 / 2) ∧
      (k < 5 → dot y y' ^ 2 ≠ (3 + √5) / 8 ∧ dot y y' ^ 2 ≠ (3 - √5) / 8)) →
      (∃ y ∈ Y, ∃ y' ∈ Y,
        orderOf (lineReflection (ℂ ∙ cplx y) * lineReflection (ℂ ∙ cplx y')) = k) →
      IsKSystem k (axLines Y) := by
    intro k hk hb ⟨y, hy, y', hy', hyy⟩
    refine ⟨hY.isLineSystem, hY.isStarClosed, ?_, ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, hyy⟩⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    obtain ⟨b3, b4, b5⟩ := hb z hz z' hz'
    exact ⟨hY.isOfFinOrder hz hz', hY.orderOf_le hz hz' hk b3 b4 b5⟩
  by_cases h5 : ∃ y ∈ Y, ∃ y' ∈ Y, dot y y' ^ 2 = (3 + √5) / 8 ∨ dot y y' ^ 2 = (3 - √5) / 8
  · -- a `5`-system: only rank at most `4`
    exfalso
    have hK : IsKSystem 5 (axLines Y) := hsys 5 (by norm_num)
      (fun _ _ _ _ => ⟨by omega, by omega, by omega⟩)
      (by obtain ⟨y, hy, y', hy', h⟩ := h5; exact ⟨y, hy, y', hy', ((hY.orderOf_iff hy hy').2.2).mpr h⟩)
    exact false_of_fiveSystem hS hK hind hR
  push Not at h5
  by_cases h4 : ∃ y ∈ Y, ∃ y' ∈ Y, dot y y' ^ 2 = 1 / 2
  · -- a `4`-system: `B₅`
    have hK : IsKSystem 4 (axLines Y) := hsys 4 (by norm_num)
      (fun y hy y' hy' => ⟨by omega, by omega, fun _ => h5 y hy y' hy'⟩)
      (by obtain ⟨y, hy, y', hy', h⟩ := h4; exact ⟨y, hy, y', hy', ((hY.orderOf_iff hy hy').2.1).mpr h⟩)
    rcases fourSystem_bTwo hK hind (not_hasDLines_of_isRealSet hR Complex.I_pow_four
        (by simp)) with ⟨m, -, g, hg, h⟩ | ⟨g, hg, h⟩ | ⟨g, hg, μ, -, h⟩ | ⟨g, hg, h⟩
    · have hm := eq_five_of_le_span hS hg fun ℓ hℓ => bLines_le_span (h ▸ hℓ)
      subst hm
      exact Or.inr ⟨g, hg, Or.inr h⟩
    · exact (small g (by norm_num) fun ℓ hℓ => bLines_le_span (h ▸ hℓ)).elim
    · exact (small g (by norm_num) fun ℓ hℓ => j3Model_le g μ ℓ (h ▸ hℓ)).elim
    · exact (small g (by norm_num) fun ℓ hℓ => f4Model_le g ℓ (h ▸ hℓ)).elim
  push Not at h4
  by_cases h3 : ∃ y ∈ Y, ∃ y' ∈ Y, dot y y' ^ 2 = 1 / 4
  · -- a `3`-system: `A₅` or `D₅`
    have hK : IsKSystem 3 (axLines Y) := hsys 3 (by norm_num)
      (fun y hy y' hy' => ⟨by omega, fun _ => h4 y hy y' hy', fun _ => h5 y hy y' hy'⟩)
      (by obtain ⟨y, hy, y', hy', h⟩ := h3; exact ⟨y, hy, y', hy', ((hY.orderOf_iff hy hy').1).mpr h⟩)
    rcases threeSystem_real hK hind hY.finite_axLines
        (not_hasDLines_of_isRealSet hR omega_pow_three (by simp [omega])) with
      ⟨n, -, b, hb, h⟩ | ⟨m, -, g, hg, h⟩ | ⟨f, hf, w, hw, hww, h⟩ | ⟨f, hf, w, hw, hww, h⟩ |
      ⟨f, hf, h⟩
    · have hspanb : span ℂ (Set.range b) = ⊤ :=
        eq_top_of_forall_le hS fun ℓ hℓ => bLines_le_span (Or.inl (h ▸ hℓ))
      have hn := finrank_of_simplex hb hspanb
      rw [finrank_C5] at hn
      subst hn
      exact Or.inl ⟨b, hb, h⟩
    · have hm := eq_five_of_le_span hS hg fun ℓ hℓ => bLines_le_span (Or.inl (h ▸ hℓ))
      subst hm
      exact Or.inr ⟨g, hg, Or.inl h⟩
    · exfalso
      have hc := hf.linearIndependent.span_eq_top_of_card_eq_finrank (by
        rw [Fintype.card_fin, finrank_C5])
      set B := OrthonormalBasis.mk hf hc.ge
      have hw0 : w = 0 := by
        rw [← B.sum_repr' w]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [OrthonormalBasis.coe_mk, hw, zero_smul]
      rw [hw0, inner_zero_left] at hww
      norm_num at hww
    · have h1 := hf.linearIndependent.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_C5] at h1
      omega
    · have h1 := hf.linearIndependent.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_C5] at h1
      omega
  push Not at h3
  -- only orthogonal or equal lines: decomposable
  exfalso
  obtain ⟨y0, hy0⟩ : Y.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, axLines, Set.image_empty, sSup_empty] at hS
    exact bot_ne_top hS
  refine hind ⟨{ℂ ∙ cplx y0}, axLines Y \ {ℂ ∙ cplx y0}, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr ⟨y0, hy0, rfl⟩)
  · exact Set.disjoint_sdiff_right
  · exact Set.singleton_nonempty _
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have := eq_top_of_forall_le hS fun ℓ hℓ => (Set.mem_singleton_iff.mp (hne hℓ)).le
    have h1 := finrank_span_singleton (K := ℂ) (cplx_ne_zero (hY.unit y0 hy0))
    rw [this, finrank_top, finrank_C5] at h1
    norm_num at h1
  · rintro _ rfl _ ⟨⟨y, hy, rfl⟩, hne⟩
    rw [isOrtho_span]
    rintro _ rfl _ rfl
    rw [inner_cplx]
    rcases hY.angle y0 hy0 y hy with h | h | h | h | h | h
    · rw [pow_eq_zero_iff two_ne_zero] at h; rw [h, Complex.ofReal_zero]
    · exact absurd h (h3 y0 hy0 y hy)
    · exact absurd h (h4 y0 hy0 y hy)
    · exact absurd (Or.inl h) (by simpa using h5 y0 hy0 y hy)
    · exact absurd (Or.inr h) (by simpa using h5 y0 hy0 y hy)
    · exact absurd (IsAxisSystem.span_eq_of_sq_eq_one (hY.unit y0 hy0) (hY.unit y hy) h) hne

end Classification

end SymplecticReflectionGroup
