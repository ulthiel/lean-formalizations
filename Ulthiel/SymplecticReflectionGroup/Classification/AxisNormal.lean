/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisDFive

/-!
# Real normal forms of the axes

We write the systems of axes found in `IsQFrame.axisSet_cases'` in real coordinates: five pairwise
orthogonal pairs `±xₖ` (`A₁⁵`), the system `B₅` in an orthonormal family, and `A₅` in a family
`v₁, …, v₅` with `(vᵢ, vⱼ) = (1 + δᵢⱼ)/2`.

This is a step in the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are our own.
-/

@[expose] public section

open Module Submodule ComplexReflectionGroup UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

section Dot

theorem dot_add_left (y y' z : Fin 5 → ℝ) : dot (y + y') z = dot y z + dot y' z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_smul_left (t : ℝ) (y z : Fin 5 → ℝ) : dot (t • y) z = t * dot y z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dot_add_right (y y' z : Fin 5 → ℝ) : dot z (y + y') = dot z y + dot z y' := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_smul_right (t : ℝ) (y z : Fin 5 → ℝ) : dot z (t • y) = t * dot z y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_sub_right (y y' z : Fin 5 → ℝ) : dot z (y - y') = dot z y - dot z y' := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → Fin 5 → ℝ)
    (z : Fin 5 → ℝ) : dot z (∑ k ∈ s, c k • x k) = ∑ k ∈ s, c k * dot z (x k) := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem eq_zero_of_dot_self {u : Fin 5 → ℝ} (h : dot u u = 0) : u = 0 := by
  simp only [dot, Fin.sum_univ_five] at h
  funext i
  fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3), sq_nonneg (u 4)]

/-- Expansion in an orthonormal family of five vectors. -/
theorem eq_sum_of_orthonormal {x : Fin 5 → Fin 5 → ℝ}
    (hx : ∀ k l, dot (x k) (x l) = if k = l then 1 else 0) (y : Fin 5 → ℝ) :
    y = ∑ k, dot (x k) y • x k := by
  set u := y - ∑ k, dot (x k) y • x k
  have hu : ∀ l, dot (x l) u = 0 := fun l => by
    simp only [u, dot_sub_right, dot_sum_right, hx, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [dot_comm, sub_self]
  have hall : ∀ v ∈ span ℝ (Set.range x), dot v u = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨l, rfl⟩ := hv; exact hu l
    | zero => simp [dot]
    | add v w _ _ hv hw => rw [dot_add_left, hv, hw, add_zero]
    | smul t v _ hv => rw [dot_smul_left, hv, mul_zero]
  have h0 := hall u (by rw [span_eq_top_of_dot hx]; trivial)
  exact (sub_eq_zero.mp (eq_zero_of_dot_self h0))

end Dot

section Cplx

theorem cplx_injective : Function.Injective cplx := fun y y' h => by
  funext i
  have := congrArg (fun v : C5 => v i) h
  simpa [cplx_apply] using this

/-- If `cplx y` lies on the line of `w`, then `cplx y = c • w`. -/
theorem exists_smul_of_line {y : Fin 5 → ℝ} {w : C5} (h : ℂ ∙ cplx y = ℂ ∙ w) :
    ∃ c : ℂ, cplx y = c • w := by
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (cplx y))
  exact ⟨c, hc.symm⟩

/-- If `cplx y = c • cplx u` with `u ≠ 0`, then `y` is a real multiple of `u`. -/
theorem exists_real_of_cplx {y u : Fin 5 → ℝ} {c : ℂ} (h : cplx y = c • cplx u)
    (hu : dot u u ≠ 0) : ∃ t : ℝ, y = t • u := by
  have e := congrArg (inner ℂ (cplx u)) h
  rw [inner_smul_right, inner_cplx, inner_cplx] at e
  refine ⟨dot u y / dot u u, cplx_injective ?_⟩
  rw [h, cplx_smul]
  congr 1
  have hu' : (dot u u : ℂ) ≠ 0 := by exact_mod_cast hu
  push_cast
  rw [eq_div_iff hu', e]

/-- `(y, y')²` is `|⟨cplx y, cplx y'⟩|²`. -/
theorem dot_sq_eq (y y' : Fin 5 → ℝ) : dot y y' ^ 2 = ‖⟪cplx y, cplx y'⟫_ℂ‖ ^ 2 := by
  rw [inner_cplx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Cplx

variable {Y : Set (Fin 5 → ℝ)}

theorem exists_mem_of_axLines {w : C5} (hw : ℂ ∙ w ∈ axLines Y) : ∃ y ∈ Y, ∃ c : ℂ, cplx y = c • w := by
  obtain ⟨y, hy, e⟩ := hw
  obtain ⟨c, hc⟩ := exists_smul_of_line e
  exact ⟨y, hy, c, hc⟩

/-- The model `A₁⁵` in a family `x`. -/
def _root_.SymplecticReflectionGroup.a1Set (x : Fin 5 → Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  {y | ∃ k, ∃ s : ℝ, s ^ 2 = 1 ∧ y = s • x k}

/-- The model `A₅`: the differences `uᵢ - uⱼ`, `i ≠ j`, of `u = (0, v₁, …, v₅)`. -/
def _root_.SymplecticReflectionGroup.a5Set (v : Fin 5 → Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  {y | ∃ i j : Fin 6, i ≠ j ∧
    y = (Fin.cons 0 v : Fin 6 → Fin 5 → ℝ) i - (Fin.cons 0 v : Fin 6 → Fin 5 → ℝ) j}

theorem _root_.SymplecticReflectionGroup.exists_two_ne (i j : Fin 6) :
    ∃ k m, k ≠ m ∧ k ≠ i ∧ k ≠ j ∧ m ≠ i ∧ m ≠ j := by
  have hc : 1 < ((Finset.univ \ {i, j}) : Finset (Fin 6)).card := by
    have h1 := Finset.card_le_two (a := i) (b := j)
    have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) {i, j}
    have h3 : (Finset.univ ∩ {i, j} : Finset (Fin 6)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans h1
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨k, hk, m, hm, hkm⟩ := Finset.one_lt_card.mp hc
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hk hm
  exact ⟨k, m, hkm, hk.1, hk.2, hm.1, hm.2⟩

namespace IsAxisSystem

variable (hY : IsAxisSystem Y)
include hY

theorem neg_mem {y y' : Fin 5 → ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) (h : dot y' y = 0) : -y ∈ Y := by
  have := hY.star y' hy' y hy
  rw [h] at this
  convert this using 1
  funext k; simp

theorem star_mem {y y' : Fin 5 → ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) :
    (2 * dot y y') • y - y' ∈ Y := by
  convert hY.star y hy y' hy' using 1

/-- The model `B₅` in a family `x`. -/
def _root_.SymplecticReflectionGroup.b5Set (x : Fin 5 → Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  {y | ∃ k, ∃ s : ℝ, s ^ 2 = 1 ∧ y = s • x k} ∪
    {y | ∃ i j, i ≠ j ∧ ∃ s t : ℝ, s ^ 2 = 1 / 2 ∧ t ^ 2 = 1 / 2 ∧ y = s • x i + t • x j}

/-- **Real normal form of `B₅`.** -/
theorem eq_b5Set {g : Fin 5 → C5} (hg : Orthonormal ℂ g) (hL : axLines Y = bLines g 2) :
    ∃ x : Fin 5 → Fin 5 → ℝ, (∀ k l, dot (x k) (x l) = if k = l then 1 else 0) ∧
      Y = b5Set x := by
  have hgi : ∀ k l, ⟪g k, g l⟫_ℂ = if k = l then 1 else 0 := orthonormal_iff_ite.mp hg
  have line : ∀ w : C5, ℂ ∙ w ∈ bLines g 2 → ∃ y ∈ Y, ∃ c : ℂ, cplx y = c • w := fun w hw =>
    exists_mem_of_axLines (hL ▸ hw)
  -- the squares of the coefficients of `y ∈ Y` with respect to `g`
  have pat : ∀ y ∈ Y, (∃ m, ∀ k, ‖⟪g k, cplx y⟫_ℂ‖ ^ 2 = if k = m then 1 else 0) ∨
      ∃ i j, i ≠ j ∧ ∀ k, ‖⟪g k, cplx y⟫_ℂ‖ ^ 2 =
        (if k = i then 1 / 2 else 0) + (if k = j then 1 / 2 else 0) := by
    intro y hy
    have hn := norm_cplx (hY.unit y hy)
    have hl : ℂ ∙ cplx y ∈ bLines g 2 := hL ▸ ⟨y, hy, rfl⟩
    rcases hl with ⟨i, j, hij, ζ, hζ, e⟩ | ⟨m, e⟩
    · obtain ⟨c, hc⟩ := exists_smul_of_line e
      have hζ1 : ‖ζ‖ = 1 := by
        have := congrArg norm hζ; rw [norm_pow, norm_one] at this
        nlinarith [norm_nonneg ζ]
      have hw : ‖g i - ζ • g j‖ ^ 2 = 2 := by
        rw [@norm_sub_sq ℂ, norm_smul, hζ1, hg.1 i, hg.1 j, inner_smul_right, hgi, ite_eq_right hij]
        norm_num
      have hc2 : ‖c‖ ^ 2 = 1 / 2 := by
        rw [hc, norm_smul] at hn
        have h2 : (‖c‖ * ‖g i - ζ • g j‖) ^ 2 = 1 := by rw [hn]; norm_num
        rw [mul_pow, hw] at h2; linarith
      right
      refine ⟨i, j, hij, fun k => ?_⟩
      rw [hc, inner_smul_right, inner_sub_right, inner_smul_right, hgi, hgi, norm_mul]
      by_cases hki : k = i
      · subst hki; simp [hij, hc2]
      · by_cases hkj : k = j
        · subst hkj; simp [hki, hζ1, hc2]
        · simp [hki, hkj]
    · obtain ⟨c, hc⟩ := exists_smul_of_line e.symm
      have hc1 : ‖c‖ = 1 := by rw [hc, norm_smul, hg.1 m, mul_one] at hn; exact hn
      left
      refine ⟨m, fun k => ?_⟩
      rw [hc, inner_smul_right, hgi, norm_mul]
      by_cases hkm : k = m
      · simp [hkm, hc1]
      · simp [hkm]
  -- one element of `Y` on each line `ℂ gₖ`
  have h1 : ∀ k, ∃ y ∈ Y, ∃ c : ℂ, cplx y = c • g k := fun k => line _ (span_mem_bLines g 2 k)
  choose x hxY μ hμ using h1
  have hμ1 : ∀ k, ‖μ k‖ = 1 := fun k => by
    have := norm_cplx (hY.unit _ (hxY k)); rwa [hμ, norm_smul, hg.1 k, mul_one] at this
  have hx : ∀ k l, dot (x k) (x l) = if k = l then 1 else 0 := fun k l => by
    by_cases hkl : k = l
    · subst hkl; simp [hY.unit _ (hxY k)]
    · have e := inner_cplx (x k) (x l)
      rw [hμ, hμ, inner_smul_left, inner_smul_right, hgi, ite_eq_right hkl] at e
      rw [ite_eq_right hkl]; exact_mod_cast (by simpa using e.symm : ((dot (x k) (x l) : ℝ) : ℂ) = 0)
  -- the coefficients of `y` with respect to `x`
  have coef : ∀ y k, dot (x k) y ^ 2 = ‖⟪g k, cplx y⟫_ℂ‖ ^ 2 := fun y k => by
    rw [dot_sq_eq, hμ, inner_smul_left, norm_mul, Complex.norm_conj, hμ1, one_mul]
  have negx : ∀ k, -x k ∈ Y := fun k => by
    obtain ⟨l, hl⟩ : ∃ l, l ≠ k := ⟨k + 1, by simp⟩
    exact hY.neg_mem (hxY k) (hxY l) (by rw [hx, ite_eq_right hl])
  have sub1 : ∀ y ∈ Y, y ∈ b5Set x := by
    intro y hy
    rw [eq_sum_of_orthonormal hx y]
    rcases pat y hy with ⟨m, hm⟩ | ⟨i, j, hij, hm⟩
    · left
      refine ⟨m, dot (x m) y, by rw [coef, hm, ite_eq_left rfl], ?_⟩
      rw [Finset.sum_eq_single m (fun k _ hk => ?_) (by simp)]
      have : dot (x k) y ^ 2 = 0 := by rw [coef, hm, ite_eq_right hk]
      rw [pow_eq_zero_iff two_ne_zero |>.mp this, zero_smul]
    · right
      refine ⟨i, j, hij, dot (x i) y, dot (x j) y, by rw [coef, hm]; simp [hij],
        by rw [coef, hm]; simp [Ne.symm hij], ?_⟩
      rw [Finset.sum_eq_add_of_mem i j (by simp) (by simp) hij fun k _ hk => ?_]
      have : dot (x k) y ^ 2 = 0 := by rw [coef, hm, ite_eq_right hk.1, ite_eq_right hk.2]; norm_num
      rw [pow_eq_zero_iff two_ne_zero |>.mp this, zero_smul]
  refine ⟨x, hx, Set.Subset.antisymm sub1 ?_⟩
  rintro y (⟨k, s, hs, rfl⟩ | ⟨i, j, hij, s, t, hs, ht, rfl⟩)
  · have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · rw [show s = 1 by linarith, one_smul]; exact hxY k
    · rw [show s = -1 by linarith, neg_one_smul]; exact negx k
  · -- an element `z = a xᵢ + b xⱼ` of `Y` on the line of `gᵢ - gⱼ`
    obtain ⟨z, hz, c, hc⟩ := line (g i - (1 : ℂ) • g j) (Or.inl ⟨i, j, hij, 1, one_pow _, rfl⟩)
    have hn := norm_cplx (hY.unit z hz)
    have hw : ‖g i - (1 : ℂ) • g j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, one_smul, hg.1 i, hg.1 j, hgi, ite_eq_right hij]; norm_num
    have hc2 : ‖c‖ ^ 2 = 1 / 2 := by
      rw [hc, norm_smul] at hn
      have h2 : (‖c‖ * ‖g i - (1 : ℂ) • g j‖) ^ 2 = 1 := by rw [hn]; norm_num
      rw [mul_pow, hw] at h2; linarith
    have hk : ∀ k, dot (x k) z ^ 2 =
        (if k = i then 1 / 2 else 0) + (if k = j then 1 / 2 else 0) := fun k => by
      rw [coef, hc, inner_smul_right, inner_sub_right, inner_smul_right, hgi, hgi, norm_mul]
      by_cases hki : k = i
      · subst hki; simp [hij, hc2]
      · by_cases hkj : k = j
        · subst hkj; simp [hki, hc2]
        · simp [hki, hkj]
    set a := dot (x i) z
    set b := dot (x j) z
    have ha : a ^ 2 = 1 / 2 := by rw [hk]; simp [hij]
    have hb : b ^ 2 = 1 / 2 := by rw [hk]; simp [Ne.symm hij]
    have hzab : z = a • x i + b • x j := by
      rw [eq_sum_of_orthonormal hx z]
      rw [Finset.sum_eq_add_of_mem i j (by simp) (by simp) hij fun k _ hk' => ?_]
      have : dot (x k) z ^ 2 = 0 := by rw [hk, ite_eq_right hk'.1, ite_eq_right hk'.2]; norm_num
      rw [pow_eq_zero_iff two_ne_zero |>.mp this, zero_smul]
    obtain ⟨l, hli, hlj⟩ : ∃ l, l ≠ i ∧ l ≠ j := by
      by_contra hcon
      push Not at hcon
      have h5 : (Finset.univ : Finset (Fin 5)) ⊆ {i, j} := fun l _ => by
        by_cases hl : l = i
        · simp [hl]
        · simp [hcon l hl]
      have := Finset.card_le_card h5
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := i) (b := j)
      omega
    have dxi : dot (x i) (x j) = 0 := by rw [hx, ite_eq_right hij]
    have dxj : dot (x j) (x i) = 0 := by rw [hx, ite_eq_right (Ne.symm hij)]
    have m1 : (-a) • x i + b • x j ∈ Y := by
      have := hY.star_mem (hxY j) hz
      convert this using 1
      rw [hzab, dot_add_right, dot_smul_right, dot_smul_right, dxj, hx j j, ite_eq_left rfl]
      module
    have m2 : a • x i + (-b) • x j ∈ Y := by
      have := hY.star_mem (hxY i) hz
      convert this using 1
      rw [hzab, dot_add_right, dot_smul_right, dot_smul_right, dxi, hx i i, ite_eq_left rfl]
      module
    have m3 : (-a) • x i + (-b) • x j ∈ Y := by
      have := hY.neg_mem hz (hxY l) (by
        rw [hzab, dot_add_right, dot_smul_right, dot_smul_right, hx, hx, ite_eq_right hli, ite_eq_right hlj]
        ring)
      convert this using 1
      rw [hzab]; module
    have hsa : s = a ∨ s = -a := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs, ha])
    have htb : t = b ∨ t = -b := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [ht, hb])
    rcases hsa with rfl | rfl <;> rcases htb with rfl | rfl
    · rw [← hzab]; exact hz
    · exact m2
    · exact m1
    · exact m3

/-- **Real normal form of `A₅`.** -/
theorem eq_a5Set {b : Fin 6 → C5} (hb : IsSimplex b) (hL : axLines Y = dLines b 1) :
    ∃ v : Fin 5 → Fin 5 → ℝ, (∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2) ∧
      Y = a5Set v := by
  have hbb : ∀ i j k m, ⟪b i - b j, b k - b m⟫_ℂ =
      ((if i = k then 1 else 0) - (if j = k then 1 else 0)) -
        ((if i = m then 1 else 0) - (if j = m then 1 else 0)) := fun i j k m => by
    rw [inner_sub_right, hb.inner_sub_left, hb.inner_sub_left]
  have line : ∀ i j, i ≠ j → ∃ y ∈ Y, ∃ c : ℂ, cplx y = c • (b i - b j) := fun i j hij => by
    have := exists_mem_of_axLines (Y := Y) (w := b i - (1 : ℂ) • b j)
      (hL ▸ ⟨i, j, hij, 1, one_pow 1, rfl⟩)
    simpa only [one_smul] using this
  have nbc : ∀ i j, i ≠ j → ⟪b i - b j, b i - b j⟫_ℂ = 2 := fun i j hij => by
    rw [hbb]; simp [hij, Ne.symm hij]; norm_num
  have nb : ∀ i j, i ≠ j → ‖b i - b j‖ ^ 2 = 2 := fun i j hij => by
    rw [@norm_sq_eq_re_inner ℂ, nbc i j hij]; norm_num
  -- the coefficient of an element of `Y` on a line
  have nc : ∀ {y i j} {c : ℂ}, y ∈ Y → i ≠ j → cplx y = c • (b i - b j) → ‖c‖ ^ 2 = 1 / 2 := by
    intro y i j c hy hij hc
    have hn := norm_cplx (hY.unit y hy)
    rw [hc, norm_smul] at hn
    have h2 : (‖c‖ * ‖b i - b j‖) ^ 2 = 1 := by rw [hn]; norm_num
    rw [mul_pow, nb i j hij] at h2; linarith
  -- `Y = -Y`
  have negY : ∀ y ∈ Y, -y ∈ Y := fun y hy => by
    obtain ⟨i, j, hij, ζ, hζ, e⟩ : ℂ ∙ cplx y ∈ dLines b 1 := hL ▸ ⟨y, hy, rfl⟩
    rw [pow_one] at hζ; subst hζ
    obtain ⟨c, hc⟩ := exists_smul_of_line e
    obtain ⟨k, m, hkm, hki, hkj, hmi, hmj⟩ := exists_two_ne i j
    obtain ⟨z, hz, d, hd⟩ := line k m hkm
    refine hY.neg_mem hy hz ?_
    have e := inner_cplx z y
    rw [hd, hc, one_smul, inner_smul_left, inner_smul_right, hbb] at e
    simp only [hki, hkj, hmi, hmj, ite_false, sub_zero, mul_zero] at e
    exact_mod_cast e.symm
  -- one element of `Y` on each line `b₀ - bₖ₊₁`
  have h1 : ∀ k : Fin 5, ∃ y ∈ Y, ∃ c : ℂ, cplx y = c • (b 0 - b k.succ) := fun k =>
    line 0 k.succ (Fin.succ_ne_zero k).symm
  choose v' hv'Y μ hμ using h1
  have hμ2 : ∀ k, ‖μ k‖ ^ 2 = 1 / 2 := fun k => nc (hv'Y k) (Fin.succ_ne_zero k).symm (hμ k)
  have hμ2c : ∀ k, (‖μ k‖ : ℂ) ^ 2 = 1 / 2 := fun k => by
    have := congrArg (fun r : ℝ => (r : ℂ)) (hμ2 k); push_cast at this; exact this
  have B01 : ∀ l : Fin 5, l ≠ 0 → ⟪b 0 - b (0 : Fin 5).succ, b 0 - b l.succ⟫_ℂ = 1 := by
    intro l hl
    rw [hbb]
    have : (l.succ : Fin 6) ≠ 1 := fun h => hl (Fin.succ_injective _ (by simpa using h))
    simp [(Fin.succ_ne_zero l).symm, Ne.symm this]
  -- renormalize the phases to `μ₀`
  set v : Fin 5 → Fin 5 → ℝ := fun l => if l = 0 then v' 0 else (2 * dot (v' 0) (v' l)) • v' l
  have hv : ∀ l, cplx (v l) = μ 0 • (b 0 - b l.succ) ∧ v l ∈ Y := by
    intro l
    by_cases hl : l = 0
    · subst hl; simp only [v, ite_true]; exact ⟨hμ 0, hv'Y 0⟩
    simp only [v, hl, ite_false]
    set σ := 2 * dot (v' 0) (v' l)
    have e1 : (σ : ℂ) = 2 * (conj (μ 0) * μ l) := by
      simp only [σ]; push_cast
      rw [← inner_cplx, hμ, hμ, inner_smul_left, inner_smul_right, B01 l hl]; ring
    have e2 : (σ : ℂ) = 2 * (μ 0 * conj (μ l)) := by
      have := congrArg conj e1
      rw [Complex.conj_ofReal] at this
      rw [this, map_mul, map_mul, Complex.conj_conj, map_ofNat]
    have hσμ : (σ : ℂ) * μ l = μ 0 := by
      rw [e2, mul_assoc, mul_assoc, Complex.conj_mul', hμ2c]; ring
    have hσ2 : σ ^ 2 = 1 := by
      have := congrArg (fun z : ℂ => ‖z‖ ^ 2) e1
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_conj,
        mul_pow, hμ2] at this
      rw [this]; norm_num
    refine ⟨by rw [cplx_smul, hμ, smul_smul, hσμ], ?_⟩
    have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ2
    rcases mul_eq_zero.mp this with h | h
    · rw [show σ = 1 by linarith, one_smul]; exact hv'Y l
    · rw [show σ = -1 by linarith, neg_one_smul]; exact negY _ (hv'Y l)
  -- the family `u = (0, v)`
  set u : Fin 6 → Fin 5 → ℝ := Fin.cons 0 v
  have hu : ∀ i, cplx (u i) = μ 0 • (b 0 - b i) := fun i => by
    cases i using Fin.cases with
    | zero => simp [u, cplx, sub_self]; rfl
    | succ l => exact (hv l).1
  have hcu : ∀ i j, cplx (u i - u j) = μ 0 • (b j - b i) := fun i j => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (u j), cplx_add, cplx_smul, hu, hu]
    push_cast; module
  have hμ0 : μ 0 ≠ 0 := fun h => by have := hμ2 0; rw [h, norm_zero] at this; norm_num at this
  have unit_u : ∀ i j, i ≠ j → dot (u i - u j) (u i - u j) = 1 := fun i j hij => by
    have e := inner_cplx (u i - u j) (u i - u j)
    rw [hcu, inner_smul_left, inner_smul_right, nbc j i (Ne.symm hij),
      ← mul_assoc, Complex.conj_mul', hμ2c 0] at e
    exact_mod_cast (by rw [← e]; ring : ((dot (u i - u j) (u i - u j) : ℝ) : ℂ) = 1)
  -- every element of `Y` on the line of `bⱼ - bᵢ` is `±(uᵢ - uⱼ)`
  have onl : ∀ {y i j} {c : ℂ}, y ∈ Y → i ≠ j → cplx y = c • (b j - b i) →
      y = u i - u j ∨ y = -(u i - u j) := by
    intro y i j c hy hij hc
    have hc' : cplx y = (c / μ 0) • cplx (u i - u j) := by
      rw [hcu, smul_smul, div_mul_cancel₀ _ hμ0, hc]
    obtain ⟨t, rfl⟩ := exists_real_of_cplx hc' (by rw [unit_u i j hij]; norm_num)
    have ht := hY.unit _ hy
    rw [dot_smul_left, dot_smul_right, unit_u i j hij] at ht
    have : (t - 1) * (t + 1) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp this with h | h
    · left; rw [show t = 1 by linarith, one_smul]
    · right; rw [show t = -1 by linarith, neg_one_smul]
  refine ⟨v, fun k l => ?_, Set.Subset.antisymm ?_ ?_⟩
  · have e := inner_cplx (v k) (v l)
    rw [(hv k).1, (hv l).1, inner_smul_left, inner_smul_right, hbb, ← mul_assoc,
      Complex.conj_mul', hμ2c 0] at e
    by_cases hkl : k = l
    · subst hkl
      simp only [(Fin.succ_ne_zero k).symm, Fin.succ_ne_zero k, ite_true, ite_false] at e
      rw [ite_eq_left rfl]
      apply Complex.ofReal_injective; rw [← e]; push_cast; ring
    · have : k.succ ≠ l.succ := fun h => hkl (Fin.succ_injective _ h)
      simp only [(Fin.succ_ne_zero l).symm, Fin.succ_ne_zero k, this, ite_true,
        ite_false] at e
      rw [ite_eq_right hkl]
      apply Complex.ofReal_injective; rw [← e]; push_cast; ring
  · intro y hy
    obtain ⟨i, j, hij, ζ, hζ, e⟩ : ℂ ∙ cplx y ∈ dLines b 1 := hL ▸ ⟨y, hy, rfl⟩
    rw [pow_one] at hζ; subst hζ
    obtain ⟨c, hc⟩ := exists_smul_of_line e
    rw [one_smul] at hc
    rcases onl hy (Ne.symm hij) hc with h | h
    · exact ⟨j, i, Ne.symm hij, h⟩
    · refine ⟨i, j, hij, ?_⟩; rw [h]; abel
  · rintro y ⟨i, j, hij, rfl⟩
    obtain ⟨z, hz, c, hc⟩ := line j i (Ne.symm hij)
    rcases onl hz hij hc with h | h
    · rw [← h]; exact hz
    · have := negY z hz; rw [h, neg_neg] at this; exact this

/-- **Real normal form of `A₁⁵`.** -/
theorem eq_a1Set (hspan : span ℝ Y = ⊤)
    (horth : ∀ y ∈ Y, ∀ y' ∈ Y, dot y y' = 0 ∨ dot y y' ^ 2 = 1) :
    ∃ x : Fin 5 → Fin 5 → ℝ, (∀ k l, dot (x k) (x l) = if k = l then 1 else 0) ∧
      Y = a1Set x := by
  have out : ∀ {n : ℕ} (w : Fin n → Fin 5 → ℝ), n < 5 → ∃ y ∈ Y, y ∉ span ℝ (Set.range w) := by
    intro n w hn
    by_contra hcon
    push Not at hcon
    have hle : span ℝ Y ≤ span ℝ (Set.range w) := span_le.mpr hcon
    rw [hspan] at hle
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℝ (span ℝ (Set.range w)) ≤ n := by
      have := finrank_range_le_card (R := ℝ) w; rw [Fintype.card_fin] at this; exact this
    rw [finrank_top, Module.finrank_fin_fun] at h1
    omega
  have orth : ∀ {n : ℕ} (w : Fin n → Fin 5 → ℝ), (∀ k, w k ∈ Y) → ∀ y ∈ Y,
      y ∉ span ℝ (Set.range w) → ∀ k, dot (w k) y = 0 := by
    intro n w hw y hy hyn k
    rcases horth _ (hw k) y hy with h | h
    · exact h
    · exact absurd (eq_or_eq_neg (hY.unit _ (hw k)) (hY.unit y hy) h ▸
        Submodule.smul_mem _ _ (subset_span ⟨k, rfl⟩)) hyn
  obtain ⟨x0, h0, -⟩ := out ![] (by norm_num)
  obtain ⟨x1, h1, n1⟩ := out ![x0] (by norm_num)
  obtain ⟨x2, h2, n2⟩ := out ![x0, x1] (by norm_num)
  obtain ⟨x3, h3, n3⟩ := out ![x0, x1, x2] (by norm_num)
  obtain ⟨x4, h4, n4⟩ := out ![x0, x1, x2, x3] (by norm_num)
  have o1 := orth ![x0] (fun k => by fin_cases k; assumption) x1 h1 n1
  have o2 := orth ![x0, x1] (fun k => by fin_cases k <;> assumption) x2 h2 n2
  have o3 := orth ![x0, x1, x2] (fun k => by fin_cases k <;> assumption) x3 h3 n3
  have o4 := orth ![x0, x1, x2, x3] (fun k => by fin_cases k <;> assumption) x4 h4 n4
  set x : Fin 5 → Fin 5 → ℝ := ![x0, x1, x2, x3, x4]
  have hxY : ∀ k, x k ∈ Y := fun k => by fin_cases k <;> assumption
  have hx : ∀ k l, dot (x k) (x l) = if k = l then 1 else 0 := by
    have d10 := o1 0; have d20 := o2 0; have d21 := o2 1; have d30 := o3 0; have d31 := o3 1
    have d32 := o3 2; have d40 := o4 0; have d41 := o4 1; have d42 := o4 2; have d43 := o4 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at d10 d20 d21 d30 d31 d32 d40 d41 d42 d43
    have e10 : dot x1 x0 = 0 := (dot_comm _ _).trans d10
    have e20 : dot x2 x0 = 0 := (dot_comm _ _).trans d20
    have e21 : dot x2 x1 = 0 := (dot_comm _ _).trans d21
    have e30 : dot x3 x0 = 0 := (dot_comm _ _).trans d30
    have e31 : dot x3 x1 = 0 := (dot_comm _ _).trans d31
    have e32 : dot x3 x2 = 0 := (dot_comm _ _).trans d32
    have e40 : dot x4 x0 = 0 := (dot_comm _ _).trans d40
    have e41 : dot x4 x1 = 0 := (dot_comm _ _).trans d41
    have e42 : dot x4 x2 = 0 := (dot_comm _ _).trans d42
    have e43 : dot x4 x3 = 0 := (dot_comm _ _).trans d43
    have u0 := hY.unit _ h0; have u1 := hY.unit _ h1; have u2 := hY.unit _ h2
    have u3 := hY.unit _ h3; have u4 := hY.unit _ h4
    intro k l
    fin_cases k <;> fin_cases l <;> simp [x] <;> assumption
  refine ⟨x, hx, Set.Subset.antisymm (fun y hy => ?_) ?_⟩
  · by_contra hcon
    have h0 : ∀ k, dot (x k) y = 0 := fun k => by
      rcases horth _ (hxY k) y hy with h | h
      · exact h
      · exact absurd ⟨k, dot (x k) y, h, eq_or_eq_neg (hY.unit _ (hxY k)) (hY.unit y hy) h⟩ hcon
    have := eq_sum_of_orthonormal hx y
    simp only [h0, zero_smul, Finset.sum_const_zero] at this
    have hu := hY.unit y hy
    rw [this] at hu; simp [dot] at hu
  · rintro y ⟨k, s, hs, rfl⟩
    have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · rw [show s = 1 by linarith, one_smul]; exact hxY k
    · rw [show s = -1 by linarith, neg_one_smul]
      obtain ⟨l, hl⟩ : ∃ l, l ≠ k := ⟨k + 1, by simp⟩
      exact hY.neg_mem (hxY k) (hxY l) (by rw [hx, ite_eq_right hl])

end IsAxisSystem

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

/-- **Real normal forms of the axes of the reflections of order two.** -/
theorem IsQFrame.axisSet_normal {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) :
    axisSet J a f G = ∅ ∨
      (∃ x : Fin 5 → Fin 5 → ℝ, (∀ k l, dot (x k) (x l) = if k = l then 1 else 0) ∧
        axisSet J a f G = a1Set x) ∨
      (∃ v : Fin 5 → Fin 5 → ℝ, (∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2) ∧
        axisSet J a f G = a5Set v) ∨
      ∃ x : Fin 5 → Fin 5 → ℝ, (∀ k l, dot (x k) (x l) = if k = l then 1 else 0) ∧
        axisSet J a f G = b5Set x := by
  have hY := h.isAxisSystem hV hprim hGJ
  rcases h.axisSet_cases' hV hprim hGJ with e | e | ⟨b, hb, e⟩ | ⟨g, hg, e⟩
  · exact Or.inl e
  · by_cases hne : axisSet J a f G = ∅
    · exact Or.inl hne
    exact Or.inr (Or.inl (hY.eq_a1Set (h.span_axisSet hV hprim hGJ hne) e))
  · exact Or.inr (Or.inr (Or.inl (hY.eq_a5Set hb e)))
  · exact Or.inr (Or.inr (Or.inr (hY.eq_b5Set hg e)))

end OrderThree

end SymplecticReflectionGroup
