/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoLinesHigh
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoR

/-!
# The number of root lines of `R` in Cohen's Table II

The `315` lines of `R` [Coh80, Table II] fall into four families: `3` coordinate lines, `24`
lines `(eₛ + u eₜ)/√2` with `u ∈ Q₈`, `192` lines with the entry `α` in one of three places, and
`96` lines `(ρ p ω², σ q ω j, r)` in one of six orders. The third family is normalized by the
rigidity of `α`: if `X α Y = α` with `X, Y ∈ Q₈`, then `X = Y = ±1`. The fourth family is
normalized because `ω` and `j` normalize `Q₈`.

This checks an entry of the column "lines" of Cohen's table (`CohenTableTwoLines`). The count is
our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/
@[expose] public section

open Module Equiv Quaternion Matrix

namespace SymplecticReflectionGroup

/-- **Rigidity of `α`.** If `X α Y = α` with `X, Y ∈ Q₈`, then `X = Y = ±1`. -/
theorem alpha_rigid {X Y : ℍ} (hX : X ∈ phQ8) (hY : Y ∈ phQ8)
    (h : X * cohenAlpha * Y = cohenAlpha) : (X = 1 ∧ Y = 1) ∨ (X = -1 ∧ Y = -1) := by
  have h5 : 0 < Real.sqrt 5 := by positivity
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cohenAlpha, qI, qJ, qK, Quaternion.ext_iff] at h ⊢ <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem omega2_conj_mem {c : ℍ} (hc : c ∈ phQ8) : qω ^ 2 * c * star (qω ^ 2) ∈ phQ8 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [phQ8, qω, qI, qJ, qK, pow_two, Quaternion.ext_iff]

theorem omegaJ_conj_mem {c : ℍ} (hc : c ∈ phQ8) : qω * qJ * c * star (qω * qJ) ∈ phQ8 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [phQ8, qω, qI, qJ, qK, Quaternion.ext_iff]

theorem omega_cocycle {r : ℍ} (hr : r ∈ phQ8) :
    star r * (qω * qJ * star r * star (qω * qJ)) * (qω ^ 2 * star r * star (qω ^ 2)) ∈ phC2 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [phC2, qω, qI, qJ, qK, pow_two, Quaternion.ext_iff]

/-! ### Normal forms -/

theorem r_eq_of_prod {a b r : ℍ} (ha : a ∈ phQ8) (hb : b ∈ phQ8) {e : Bool}
    (h : a * b * r = qsg e) : r = qsg e * (star b * star a) := by
  have hP := isPhaseGroup_phQ8
  have : star b * star a * (a * b * r) = r := by
    rw [show star b * star a * (a * b * r) = star b * (star a * a) * b * r by noncomm_ring,
      star_mul_self_of_mem hP ha, mul_one, star_mul_self_of_mem hP hb, one_mul]
  rw [← this, h, qsg_comm]

/-- The vector `½(1, x, p̄ x̄ p̄ α p̄)` in the order given by `tauQ k`. -/
noncomputable def rVec3 (k : Fin 3) (x p : ℍ) : Fin 3 → ℍ := fun j =>
  ![half, half * x, half * (star p * star x * star p * cohenAlpha * star p)] (tauQ k j)

theorem rVec3_normal (k : Fin 3) {a b r : ℍ} (ha : a ∈ phQ8) (e : Bool)
    (hr : r = qsg e * (star b * star a)) :
    (fun j => ![half * a, half * b, half * (r * cohenAlpha)] (tauQ k j) * star a) =
      rVec3 k (b * star a) (qsg e * a) := by
  have haa : a * star a = 1 := mul_star_self_of_mem isPhaseGroup_phQ8 ha
  have haa' : star a * a = 1 := star_mul_self_of_mem isPhaseGroup_phQ8 ha
  funext j
  simp only [rVec3]
  generalize tauQ k j = m
  fin_cases m
  · simp [mul_assoc, haa]
  · simp [mul_assoc]
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [hr]
    cases e <;> simp only [qsg_true, qsg_false, star_mul, star_star, star_neg, one_mul,
      neg_mul, mul_neg, neg_neg, mul_assoc] <;>
      rw [← mul_assoc (star a) a, haa', one_mul]

theorem normSq_qω2 : normSq (qω ^ 2) = 1 := by
  rw [map_pow, show normSq qω = 1 by rw [normSq_def']; simp [qω]; norm_num, one_pow]

theorem normSq_qωJ : normSq (qω * qJ) = 1 := by
  rw [map_mul, show normSq qω = 1 by rw [normSq_def']; simp [qω]; norm_num,
    show normSq qJ = 1 by rw [normSq_def']; simp [qJ], one_mul]

theorem star_mul_of_normSq {u : ℍ} (hu : normSq u = 1) : star u * u = 1 := by
  rw [Quaternion.star_mul_self, hu, Quaternion.coe_one]

theorem mul_star_of_normSq {u : ℍ} (hu : normSq u = 1) : u * star u = 1 := by
  rw [Quaternion.self_mul_star, hu, Quaternion.coe_one]

/-- The vector `½(ρ p ω², σ z p̄ ω j, 1)` in the order given by `τ`. -/
noncomputable def rVec4 (τ : Perm (Fin 3)) (p z : ℍ) : Fin 3 → ℍ := fun j =>
  ![half * (gr * (p * qω ^ 2)), half * ((1 - gr) * (z * star p * qω * qJ)), half * 1] (τ j)

theorem rVec4_normal (τ : Perm (Fin 3)) {a b r : ℍ} (ha : a ∈ phQ8) (hr : r ∈ phQ8) :
    (fun j => ![half * (gr * (a * qω ^ 2)), half * ((1 - gr) * (b * qω * qJ)), half * r] (τ j) *
      star r) =
      rVec4 τ (a * (qω ^ 2 * star r * star (qω ^ 2)))
        (b * (qω * qJ) * star r * star (qω * qJ) * (a * (qω ^ 2 * star r * star (qω ^ 2)))) := by
  have hrr := mul_star_self_of_mem isPhaseGroup_phQ8 hr
  have h2 := star_mul_of_normSq normSq_qω2
  have hJ := star_mul_of_normSq normSq_qωJ
  set P := a * (qω ^ 2 * star r * star (qω ^ 2)) with hP
  have hpp : P * star P = 1 := by
    apply mul_star_of_normSq
    simp only [hP, map_mul, normSq_star, normSq_qω2, isPhaseGroup_phQ8.normSq_eq a ha,
      isPhaseGroup_phQ8.normSq_eq r hr, mul_one]
  funext j
  simp only [rVec4]
  generalize τ j = m
  fin_cases m
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [show a * (qω ^ 2 * star r * star (qω ^ 2)) * qω ^ 2 = a * qω ^ 2 * star r *
      (star (qω ^ 2) * qω ^ 2) by noncomm_ring, h2, mul_one]
    noncomm_ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show ∀ X Y : ℍ, half * ((1 - (gr : ℍ)) * X) * Y = half * ((1 - gr) * (X * Y)) from
      fun X Y => by noncomm_ring]
    congr 2
    rw [show b * (qω * qJ) * star r * star (qω * qJ) * P * star P * qω * qJ =
        b * (qω * qJ) * star r * star (qω * qJ) * (P * star P) * (qω * qJ) by noncomm_ring, hpp,
      mul_one, show b * (qω * qJ) * star r * star (qω * qJ) * (qω * qJ) =
        b * (qω * qJ) * star r * (star (qω * qJ) * (qω * qJ)) by noncomm_ring, hJ, mul_one]
    noncomm_ring
  · simp [mul_assoc, hrr]

theorem qsg_mul_mem_phC2 (e : Bool) {x : ℍ} (hx : x ∈ phC2) : qsg e * x ∈ phC2 := by
  rcases hx with rfl | rfl <;> cases e <;> simp [phC2]

theorem neg_mem_phC2' {x : ℍ} (hx : x ∈ phC2) : -x ∈ phC2 := by
  rcases hx with rfl | rfl <;> simp [phC2]

/-- The second factor of the normal form of the fourth family is a sign. -/
theorem rZ_mem {a b r : ℍ} (ha : a ∈ phQ8) (hr : r ∈ phQ8) {e : Bool}
    (h : a * b * r = qsg e) :
    b * (qω * qJ) * star r * star (qω * qJ) * (a * (qω ^ 2 * star r * star (qω ^ 2))) ∈ phC2 := by
  have hP := isPhaseGroup_phQ8
  have hb' : b = qsg e * (star a * star r) := by
    have : star a * (a * b * r) * star r = b := by
      rw [show star a * (a * b * r) * star r = (star a * a) * b * (r * star r) by noncomm_ring,
        star_mul_self_of_mem hP ha, mul_star_self_of_mem hP hr, one_mul, mul_one]
    rw [← this, h, ← qsg_comm, mul_assoc]
  have hW : star r * (qω * qJ * star r * star (qω * qJ)) ∈ phQ8 :=
    hP.mul_mem _ (hP.star_mem r hr) _ (omegaJ_conj_mem (hP.star_mem r hr))
  have hc := omega_cocycle hr
  have e1 : b * (qω * qJ) * star r * star (qω * qJ) * (a * (qω ^ 2 * star r * star (qω ^ 2))) =
      qsg e * (star a * ((star r * (qω * qJ * star r * star (qω * qJ))) * a)) *
        (qω ^ 2 * star r * star (qω ^ 2)) := by
    rw [hb']; noncomm_ring
  rw [e1]
  set W := star r * (qω * qJ * star r * star (qω * qJ))
  have haa := star_mul_self_of_mem hP ha
  rcases mul_comm_or_anticomm_phQ8 hW ha with h' | h'
  · rw [show star a * (W * a) = W by rw [← h', ← mul_assoc, haa, one_mul], mul_assoc]
    exact qsg_mul_mem_phC2 e hc
  · rw [show star a * (W * a) = -W by
      rw [show W * a = -(a * W) by rw [h', neg_neg], mul_neg, ← mul_assoc, haa, one_mul],
      mul_neg, neg_mul, mul_assoc]
    exact neg_mem_phC2' (qsg_mul_mem_phC2 e hc)

/-! ### Moduli -/

/-- Two vectors of norm `1` on one line have coordinates of the same moduli. -/
theorem normSq_eq_of_qline_eq_one {n : ℕ} {x y : Fin n → ℍ} (h : qline x = qline y)
    (hx : ∑ l, normSq (x l) = 1) (hy : ∑ l, normSq (y l) = 1) (l : Fin n) :
    normSq (y l) = normSq (x l) := by
  obtain ⟨c, hc⟩ := exists_normSq_of_qline_eq h
  have : c = 1 := by
    have := congrArg id hy
    simp only [hc, ← Finset.mul_sum, hx, mul_one] at this
    exact this
  rw [hc l, this, one_mul]

theorem gr_gt_one : 1 < gr := by
  have : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold gr; linarith

theorem normSq_rVec3 (k : Fin 3) {x p : ℍ} (hx : x ∈ phQ8) (hp : p ∈ phQ8) (l : Fin 3) :
    normSq (rVec3 k x p l) = if l = k then 1 / 2 else 1 / 4 := by
  have hx' := isPhaseGroup_phQ8.normSq_eq x hx
  have hp' := isPhaseGroup_phQ8.normSq_eq p hp
  have hα := normSq_cohenAlpha
  fin_cases k <;> fin_cases l <;>
    simp [rVec3, tauQ, Equiv.swap_apply_def, hx', hp', hα, half, Quaternion.normSq_coe] <;>
    norm_num

/-- The squared moduli of the entries of the fourth family. -/
noncomputable def rMod : Fin 3 → ℝ := ![gr ^ 2 / 4, (1 - gr) ^ 2 / 4, 1 / 4]

theorem rMod_injective : Function.Injective rMod := by
  have h1 := gr_gt_one
  have h2 := gr_sq
  intro m m' h
  fin_cases m <;> fin_cases m' <;> simp [rMod] at h ⊢ <;> nlinarith

theorem normSq_rVec4 (τ : Perm (Fin 3)) {p z : ℍ} (hp : p ∈ phQ8) (hz : z ∈ phC2) (l : Fin 3) :
    normSq (rVec4 τ p z l) = rMod (τ l) := by
  have hp' := isPhaseGroup_phQ8.normSq_eq p hp
  have hz' : normSq z = 1 := by rcases hz with rfl | rfl <;> simp
  have hω : normSq qω = 1 := by rw [normSq_def']; simp [qω]; norm_num
  have hJ : normSq qJ = 1 := by rw [normSq_def']; simp [qJ]
  have hg : (1 - (gr : ℍ)) = ((1 - gr : ℝ) : ℍ) := by push_cast; rfl
  simp only [rVec4, hg]
  generalize τ l = m
  fin_cases m <;> simp only [rMod, half, Quaternion.normSq_coe, map_mul, hp', hz', hω, hJ,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, map_one, normSq_qω2, normSq_star]
    <;> ring

theorem sum_rVec3 (k : Fin 3) {x p : ℍ} (hx : x ∈ phQ8) (hp : p ∈ phQ8) :
    ∑ l, normSq (rVec3 k x p l) = 1 := by
  simp only [normSq_rVec3 k hx hp, Fin.sum_univ_three]
  fin_cases k <;> norm_num

theorem sum_rVec4 (τ : Perm (Fin 3)) {p z : ℍ} (hp : p ∈ phQ8) (hz : z ∈ phC2) :
    ∑ l, normSq (rVec4 τ p z l) = 1 := by
  simp only [normSq_rVec4 τ hp hz]
  rw [Equiv.sum_comp τ rMod, Fin.sum_univ_three]
  have := gr_sq
  simp [rMod]
  nlinarith

theorem rVec3_ne_zero (k : Fin 3) {x p : ℍ} (hx : x ∈ phQ8) (hp : p ∈ phQ8) (l : Fin 3) :
    rVec3 k x p l ≠ 0 := by
  intro h0
  have := normSq_rVec3 k hx hp l
  rw [h0, map_zero] at this
  split_ifs at this <;> norm_num at this

theorem rMod_pos (m : Fin 3) : 0 < rMod m := by
  have := gr_gt_one
  fin_cases m <;> simp [rMod] <;> nlinarith

theorem rVec4_ne_zero (τ : Perm (Fin 3)) {p z : ℍ} (hp : p ∈ phQ8) (hz : z ∈ phC2) (l : Fin 3) :
    rVec4 τ p z l ≠ 0 := by
  intro h0
  have := normSq_rVec4 τ hp hz l
  rw [h0, map_zero] at this
  exact (rMod_pos _).ne this

/-! ### Injectivity on representatives -/

/-- If `c y c α c = c' y c' α c'` with `y, c, c' ∈ Q₈`, then `c = c'`. -/
theorem alpha_cancel {y c c' : ℍ} (hy : y ∈ phQ8) (hc : c ∈ phQ8) (hc' : c' ∈ phQ8)
    (h : c * y * c * cohenAlpha * c = c' * y * c' * cohenAlpha * c') : c = c' := by
  have hP := isPhaseGroup_phQ8
  have hA : c * y * c ∈ phQ8 := hP.mul_mem _ (hP.mul_mem _ hc _ hy) _ hc
  have hA' : c' * y * c' ∈ phQ8 := hP.mul_mem _ (hP.mul_mem _ hc' _ hy) _ hc'
  have key : star (c' * y * c') * (c * y * c) * cohenAlpha * (c * star c') = cohenAlpha := by
    calc star (c' * y * c') * (c * y * c) * cohenAlpha * (c * star c')
        = star (c' * y * c') * (c * y * c * cohenAlpha * c) * star c' := by noncomm_ring
      _ = (star (c' * y * c') * (c' * y * c')) * cohenAlpha * (c' * star c') := by
        rw [h]; noncomm_ring
      _ = cohenAlpha := by
        rw [star_mul_self_of_mem hP hA', mul_star_self_of_mem hP hc', one_mul, mul_one]
  rcases alpha_rigid (hP.mul_mem _ (hP.star_mem _ hA') _ hA)
    (hP.mul_mem _ hc _ (hP.star_mem _ hc')) key with ⟨_, h1⟩ | ⟨h1, h2⟩
  · calc c = c * star c' * c' := by rw [mul_assoc, star_mul_self_of_mem hP hc', mul_one]
      _ = c' := by rw [h1, one_mul]
  · exfalso
    have hcc : c = -c' := by
      calc c = c * star c' * c' := by rw [mul_assoc, star_mul_self_of_mem hP hc', mul_one]
        _ = -c' := by rw [h2, neg_one_mul]
    rw [hcc, show -c' * y * -c' = c' * y * c' by noncomm_ring,
      star_mul_self_of_mem hP hA'] at h1
    norm_num [Quaternion.ext_iff] at h1

theorem rVec3_symm (k : Fin 3) (x p : ℍ) (m : Fin 3) :
    rVec3 k x p ((tauQ k).symm m) =
      ![half, half * x, half * (star p * star x * star p * cohenAlpha * star p)] m := by
  simp [rVec3]

theorem rVec3_inj {k k' : Fin 3} {x p x' p' : ℍ} (hx : x ∈ phQ8) (hp : p ∈ phQ8)
    (hx' : x' ∈ phQ8) (hp' : p' ∈ phQ8) (h : qline (rVec3 k x p) = qline (rVec3 k' x' p')) :
    k = k' ∧ x = x' ∧ p = p' := by
  have hP := isPhaseGroup_phQ8
  by_cases hk : k = k'
  · subst hk
    have e := eq_of_qline_eq h (k := (tauQ k).symm 0) (by rw [rVec3_symm, rVec3_symm]; rfl)
      (by rw [rVec3_symm]; exact half_ne_zero')
    have e1 := congrFun e ((tauQ k).symm 1)
    have e2 := congrFun e ((tauQ k).symm 2)
    simp only [rVec3_symm, Matrix.cons_val] at e1 e2
    have hxx := mul_left_cancel₀ half_ne_zero' e1
    subst hxx
    have := alpha_cancel (hP.star_mem x hx) (hP.star_mem p hp) (hP.star_mem p' hp')
      (mul_left_cancel₀ half_ne_zero' e2)
    exact ⟨rfl, rfl, star_injective this⟩
  · exfalso
    obtain ⟨c, hc⟩ := exists_normSq_of_qline_eq h
    have h1 := hc k
    have h2 := hc k'
    rw [normSq_rVec3 _ hx hp, normSq_rVec3 _ hx' hp'] at h1 h2
    simp only [hk, Ne.symm hk, ↓reduceIte] at h1 h2
    linarith

theorem rVec3_ne_rVec4 (k : Fin 3) (τ : Perm (Fin 3)) {x p p' z : ℍ} (hx : x ∈ phQ8)
    (hp : p ∈ phQ8) (hp' : p' ∈ phQ8) (hz : z ∈ phC2) :
    qline (rVec3 k x p) ≠ qline (rVec4 τ p' z) := by
  intro h
  have hm := normSq_eq_of_qline_eq_one h (sum_rVec3 k hx hp) (sum_rVec4 τ hp' hz)
  have hfree : ∀ k : Fin 3, ∃ l₁ l₂, l₁ ≠ l₂ ∧ l₁ ≠ k ∧ l₂ ≠ k := by decide
  obtain ⟨l₁, l₂, h12, h1, h2⟩ := hfree k
  have e1 := hm l₁
  have e2 := hm l₂
  rw [normSq_rVec4 τ hp' hz, normSq_rVec3 k hx hp] at e1 e2
  simp only [h1, h2, ↓reduceIte] at e1 e2
  exact h12 (τ.injective (rMod_injective (e1.trans e2.symm)))

theorem rVec4_symm (τ : Perm (Fin 3)) (p z : ℍ) (m : Fin 3) :
    rVec4 τ p z (τ.symm m) =
      ![half * (gr * (p * qω ^ 2)), half * ((1 - gr) * (z * star p * qω * qJ)), half * 1] m := by
  simp [rVec4]

theorem rVec4_inj {τ τ' : Perm (Fin 3)} {p z p' z' : ℍ} (hp : p ∈ phQ8) (hz : z ∈ phC2)
    (hp' : p' ∈ phQ8) (hz' : z' ∈ phC2) (h : qline (rVec4 τ p z) = qline (rVec4 τ' p' z')) :
    τ = τ' ∧ p = p' ∧ z = z' := by
  have hm := normSq_eq_of_qline_eq_one h (sum_rVec4 τ hp hz) (sum_rVec4 τ' hp' hz')
  have hτ : τ = τ' := Equiv.ext fun l => by
    have := hm l
    rw [normSq_rVec4 τ hp hz, normSq_rVec4 τ' hp' hz'] at this
    exact (rMod_injective this).symm
  subst hτ
  have hω : qω ≠ 0 := fun h0 => by
    have : normSq qω = 1 := by rw [normSq_def']; simp [qω]; norm_num
    rw [h0, map_zero] at this; norm_num at this
  have hJ : qJ ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℍ => q.imJ) h0; simp [qJ] at this
  have hg : (gr : ℍ) ≠ 0 := coe_ne_zero' (by linarith [gr_gt_one])
  have hg' : (1 - (gr : ℍ)) ≠ 0 := by
    rw [show (1 - (gr : ℍ)) = ((1 - gr : ℝ) : ℍ) by push_cast; rfl]
    exact coe_ne_zero' (by linarith [gr_gt_one])
  have e := eq_of_qline_eq h (k := τ.symm 2) (by rw [rVec4_symm, rVec4_symm]; rfl)
    (by simp only [rVec4_symm, Matrix.cons_val, mul_one]; exact half_ne_zero'')
  have e0 := congrFun e (τ.symm 0)
  have e1 := congrFun e (τ.symm 1)
  simp only [rVec4_symm, Matrix.cons_val] at e0 e1
  have hpp := mul_right_cancel₀ (pow_ne_zero 2 hω)
    (mul_left_cancel₀ hg (mul_left_cancel₀ half_ne_zero' e0))
  subst hpp
  have := mul_right_cancel₀ hJ (mul_left_cancel₀ hg' (mul_left_cancel₀ half_ne_zero' e1))
  have := mul_right_cancel₀ (star_ne_zero.mpr (ne_zero_of_mem_phQ8 hp)) (mul_right_cancel₀ hω this)
  exact ⟨rfl, rfl, this⟩

/-! ### The count -/

theorem rFam1 (σ : Perm (Fin 3)) : (fun j => (![1, 0, 0] : Fin 3 → ℍ) (σ j)) = cbasis (σ.symm 0) := by
  funext j
  obtain ⟨m, rfl⟩ := σ.symm.surjective j
  simp only [Equiv.apply_symm_apply, cbasis, (σ.symm.injective.eq_iff)]
  fin_cases m <;> simp

theorem rFam2 (σ : Perm (Fin 3)) (p : ℍ) :
    (fun j => ![half * star cohenAlpha, half * (p * star cohenAlpha), 0] (σ j)) =
      fun j => pv (σ.symm 0) (σ.symm 1) p j * (isq * star cohenAlpha) := by
  have h01 : σ.symm 0 ≠ σ.symm 1 := σ.symm.injective.ne (by decide)
  have hh : isq * isq = half := isq_mul_isq
  funext j
  obtain ⟨m, rfl⟩ := σ.symm.surjective j
  simp only [Equiv.apply_symm_apply]
  fin_cases m
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, pv_apply_left h01]
    rw [← mul_assoc, hh]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, pv_apply_right h01]
    have hc : p * isq = isq * p := (Quaternion.coe_commutes _ p).symm
    rw [show isq * p * (isq * star cohenAlpha) = isq * (p * isq) * star cohenAlpha by noncomm_ring,
      hc, show isq * (isq * p) * star cohenAlpha = isq * isq * (p * star cohenAlpha) by
        noncomm_ring, hh]
  · have h20 : σ.symm 2 ≠ σ.symm 0 := σ.symm.injective.ne (by decide)
    have h21 : σ.symm 2 ≠ σ.symm 1 := σ.symm.injective.ne (by decide)
    simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [pv_apply_of_ne h20 h21, zero_mul]

theorem exists_perm_symm : ∀ s t : Fin 3, s ≠ t → ∃ σ : Perm (Fin 3), σ.symm 0 = s ∧ σ.symm 1 = t := by
  decide

/-- Representatives of the `315` lines of `R`. -/
noncomputable def rRep :
    Fin 3 ⊕ (OPair 3 × Fin 8) ⊕ (Fin 3 × Fin 8 × Fin 8) ⊕ (Perm (Fin 3) × Fin 8 × Bool) →
      Fin 3 → ℍ
  | .inl s => cbasis s
  | .inr (.inl (p, i)) => pv p.1.1 p.1.2 (q8 i)
  | .inr (.inr (.inl (k, x, p))) => rVec3 k (q8 x) (q8 p)
  | .inr (.inr (.inr (τ, p, z))) => rVec4 τ (q8 p) (qsg z)

theorem card_rIdx : Fintype.card
    (Fin 3 ⊕ (OPair 3 × Fin 8) ⊕ (Fin 3 × Fin 8 × Fin 8) ⊕ (Perm (Fin 3) × Fin 8 × Bool)) =
      315 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool]
  rfl

/-- **The root system `R` has `315` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenR : (qline '' cohenR).ncard = 315 := by
  have hP := isPhaseGroup_phQ8
  have hc : isq * star cohenAlpha ≠ 0 :=
    mul_ne_zero isq_ne_zero (star_ne_zero.mpr cohenAlpha_ne_zero)
  have hfree : ∀ s t : Fin 3, ∃ l, l ≠ s ∧ l ≠ t := by decide
  have hs1 : ∀ s : Fin 3, s + 1 ≠ s := by decide
  have hq8 : ∀ (e : Bool) {a : ℍ}, a ∈ phQ8 → qsg e * a ∈ phQ8 := fun e a ha => by
    cases e
    · simpa using neg_mem_phQ8 ha
    · simpa using ha
  rw [← card_rIdx]
  refine ncard_qline_eq_card rRep ?_ ?_ ?_
  · rintro x ⟨σ, p, q, r, hp, hq, hr, h3, rfl | rfl | rfl | rfl⟩
    · exact ⟨.inl (σ.symm 0), by rw [rFam1]; rfl⟩
    · rw [rFam2, qline_rmul _ hc]
      have hst : σ.symm 0 ≠ σ.symm 1 := σ.symm.injective.ne (by decide)
      rcases lt_or_gt_of_ne hst with h | h
      · obtain ⟨i, rfl⟩ := exists_q8 hp
        exact ⟨.inr (.inl (⟨(_, _), h⟩, i)), rfl⟩
      · obtain ⟨i, hi⟩ := exists_q8 (hP.star_mem p hp)
        refine ⟨.inr (.inl (⟨(_, _), h⟩, i)), ?_⟩
        rw [pv_swap_star (hP.normSq_eq p hp), qline_rmul _ (ne_zero_of_mem_phQ8 hp), hi]
        rfl
    · obtain ⟨k, rfl | rfl⟩ := tauQ_cases σ
      · obtain ⟨e, he⟩ := exists_qsg h3
        obtain ⟨i, hi⟩ := exists_q8 (hP.mul_mem _ hq _ (hP.star_mem p hp))
        obtain ⟨i', hi'⟩ := exists_q8 (hq8 e hp)
        refine ⟨.inr (.inr (.inl (k, i, i'))), ?_⟩
        show _ = qline (rVec3 k (q8 i) (q8 i'))
        rw [← hi, ← hi', ← rVec3_normal k hp e (r_eq_of_prod hp hq he),
          qline_rmul _ (star_ne_zero.mpr (ne_zero_of_mem_phQ8 hp))]
      · have hw : (fun j => ![half * p, half * q, half * (r * cohenAlpha)]
            ((Equiv.swap (0 : Fin 3) 1 * tauQ k : Perm (Fin 3)) j)) =
            fun j => ![half * q, half * p, half * (r * cohenAlpha)] (tauQ k j) := by
          funext j
          simp only [Perm.mul_apply]
          generalize tauQ k j = m
          fin_cases m <;> simp [Equiv.swap_apply_def]
        rw [hw]
        obtain ⟨e, he⟩ := exists_qsg (swap_mem_phC2 hp hq h3)
        obtain ⟨i, hi⟩ := exists_q8 (hP.mul_mem _ hp _ (hP.star_mem q hq))
        obtain ⟨i', hi'⟩ := exists_q8 (hq8 e hq)
        refine ⟨.inr (.inr (.inl (k, i, i'))), ?_⟩
        show _ = qline (rVec3 k (q8 i) (q8 i'))
        rw [← hi, ← hi', ← rVec3_normal k hq e (r_eq_of_prod hq hp he),
          qline_rmul _ (star_ne_zero.mpr (ne_zero_of_mem_phQ8 hq))]
    · obtain ⟨e, he⟩ := exists_qsg h3
      obtain ⟨i, hi⟩ := exists_q8 (hP.mul_mem _ hp _ (omega2_conj_mem (hP.star_mem r hr)))
      obtain ⟨z, hz⟩ := exists_qsg (rZ_mem hp hr he)
      refine ⟨.inr (.inr (.inr (σ, i, z))), ?_⟩
      show _ = qline (rVec4 σ (q8 i) (qsg z))
      rw [← hi, ← hz, ← rVec4_normal σ hp hr,
        qline_rmul _ (star_ne_zero.mpr (ne_zero_of_mem_phQ8 hr))]
  · rintro (s | ⟨⟨⟨s, t⟩, hst⟩, i⟩ | ⟨k, x, p⟩ | ⟨τ, p, z⟩)
    · refine ⟨_, ⟨Equiv.swap 0 s, 1, 1, 1, hP.one_mem, hP.one_mem, hP.one_mem,
        Or.inl (by simp), Or.inl rfl⟩, ?_⟩
      rw [rFam1]
      simp [rRep]
    · obtain ⟨σ, h0, h1⟩ := exists_perm_symm s t hst.ne
      have hu := q8_mem i
      refine ⟨_, ⟨σ, q8 i, star (q8 i), 1, hu, hP.star_mem _ hu, hP.one_mem,
        Or.inl (by rw [mul_one, mul_star_self_of_mem hP hu]), Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [rFam2, h0, h1, qline_rmul _ hc]
      rfl
    · have ha := q8_mem p
      have hb := hP.mul_mem _ (q8_mem x) _ ha
      have e1 : rVec3 k (q8 x) (q8 p) = rVec3 k (q8 x * q8 p * star (q8 p)) (qsg true * q8 p) := by
        rw [mul_assoc, mul_star_self_of_mem hP ha, mul_one, qsg_true, one_mul]
      refine ⟨_, ⟨tauQ k, q8 p, q8 x * q8 p, star (q8 x * q8 p) * star (q8 p), ha, hb,
        hP.mul_mem _ (hP.star_mem _ hb) _ (hP.star_mem _ ha), Or.inl ?_,
        Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
      · rw [show q8 p * (q8 x * q8 p) * (star (q8 x * q8 p) * star (q8 p)) =
          q8 p * ((q8 x * q8 p) * star (q8 x * q8 p)) * star (q8 p) by noncomm_ring,
          mul_star_self_of_mem hP hb, mul_one, mul_star_self_of_mem hP ha]
      · show _ = qline (rVec3 k (q8 x) (q8 p))
        rw [e1, ← rVec3_normal k ha true (by rw [qsg_true, one_mul]),
          qline_rmul _ (star_ne_zero.mpr (ne_zero_of_mem_phQ8 ha))]
    · have ha := q8_mem p
      have hprod : q8 p * (qsg z * star (q8 p)) * 1 = qsg z := by
        rw [mul_one, ← mul_assoc, ← qsg_comm, mul_assoc, mul_star_self_of_mem hP ha, mul_one]
      refine ⟨_, ⟨τ, q8 p, qsg z * star (q8 p), 1, ha, hq8 z (hP.star_mem _ ha), hP.one_mem,
        by rw [hprod]; exact qsg_mem_phC2 z, Or.inr (Or.inr (Or.inr rfl))⟩, rfl⟩
  · have n3 := fun k x p => rVec3_ne_zero k (q8_mem x) (q8_mem p)
    have n4 := fun τ p z => rVec4_ne_zero τ (q8_mem p) (qsg_mem_phC2 z)
    rintro (s | ⟨p, i⟩ | ⟨k, x, p⟩ | ⟨τ, p, z⟩) (s' | ⟨p', i'⟩ | ⟨k', x', p'⟩ | ⟨τ', p', z'⟩) h
    · rw [cbasis_inj h]
    · exact absurd h (cbasis_ne_pv s p' (ne_zero_of_mem_phQ8 (q8_mem i')))
    · exact absurd h (qline_ne_of_nonzero (n3 k' x' p') (cbasis_of_ne (l := s + 1) (hs1 s)))
    · exact absurd h (qline_ne_of_nonzero (n4 τ' p' z') (cbasis_of_ne (l := s + 1) (hs1 s)))
    · exact absurd h.symm (cbasis_ne_pv s' p (ne_zero_of_mem_phQ8 (q8_mem i)))
    · obtain ⟨rfl, e⟩ := pv_inj (ne_zero_of_mem_phQ8 (q8_mem i))
        (ne_zero_of_mem_phQ8 (q8_mem i')) h
      rw [q8_injective e]
    · obtain ⟨l, h1, h2⟩ := hfree p.1.1 p.1.2
      exact absurd h (qline_ne_of_nonzero (n3 k' x' p') (pv_apply_of_ne h1 h2 _))
    · obtain ⟨l, h1, h2⟩ := hfree p.1.1 p.1.2
      exact absurd h (qline_ne_of_nonzero (n4 τ' p' z') (pv_apply_of_ne h1 h2 _))
    · exact absurd h.symm (qline_ne_of_nonzero (n3 k x p) (cbasis_of_ne (l := s' + 1) (hs1 s')))
    · obtain ⟨l, h1, h2⟩ := hfree p'.1.1 p'.1.2
      exact absurd h.symm (qline_ne_of_nonzero (n3 k x p) (pv_apply_of_ne h1 h2 _))
    · obtain ⟨rfl, e1, e2⟩ := rVec3_inj (q8_mem x) (q8_mem p) (q8_mem x') (q8_mem p') h
      rw [q8_injective e1, q8_injective e2]
    · exact absurd h (rVec3_ne_rVec4 k τ' (q8_mem x) (q8_mem p) (q8_mem p') (qsg_mem_phC2 z'))
    · exact absurd h.symm (qline_ne_of_nonzero (n4 τ p z) (cbasis_of_ne (l := s' + 1) (hs1 s')))
    · obtain ⟨l, h1, h2⟩ := hfree p'.1.1 p'.1.2
      exact absurd h.symm (qline_ne_of_nonzero (n4 τ p z) (pv_apply_of_ne h1 h2 _))
    · exact absurd h.symm
        (rVec3_ne_rVec4 k' τ (q8_mem x') (q8_mem p') (q8_mem p) (qsg_mem_phC2 z))
    · obtain ⟨rfl, e1, e2⟩ := rVec4_inj (q8_mem p) (qsg_mem_phC2 z) (q8_mem p')
        (qsg_mem_phC2 z') h
      rw [q8_injective e1, qsg_injective e2]

end SymplecticReflectionGroup
