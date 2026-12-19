/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.GoldenFour
public import Ulthiel.SymplecticReflectionGroup.Classification.CoordOcta
public import Ulthiel.SymplecticReflectionGroup.Classification.CoordR

/-!
# Three families of vectors in `ℍ⁴`

We identify the index set of `ℍ⁴` with the basis `e₀, …, e₃ = 1, i, j, k` of `ℍ`. Three families
of vectors are attached to quaternions:

* the *real* vectors `rv h = (h₀, h₁, h₂, h₃)`, the coordinates of `h`;
* the *proper* vectors `pvec p = (eμ p / 2)_μ`;
* the *improper* vectors `ivec p = (ēμ p / 2)_μ`.

For unit quaternions, reflections `b ↦ b - 2 ⟨a, b⟩ a` with `⟨a, b⟩ = ∑ bμ āμ` map these families
to unit multiples of vectors of the three families (`refl_rv_rv`, `refl_rv_pvec`, …). The system
`T` of [Coh80, Table II] consists of the unit multiples of these vectors for `h` and `p` in the
binary icosahedral group.

Conversely, every vector `y` with `Re(yμ ȳν) = δμν / 4` is a unit multiple of a proper or of an
improper vector (`exists_of_gram`). The proof uses that every rotation of the imaginary
quaternions is the conjugation by a unit (`exists_conj_ij_of_orth`).

Used for the system `T` in the classification of the primitive groups with `dim_ℂ V > 4`
(`SymplecticReflectionGroup.classification_high`): to identify the roots and to construct the group.
The arguments are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-! ### Coordinates -/

/-- The real coordinate vector of a quaternion. -/
def rv (x : ℍ) : Fin 4 → ℍ := fun μ => (qcomp x μ : ℍ)

/-- The proper vector `(eμ p / 2)_μ`. -/
noncomputable def pvec (p : ℍ) : Fin 4 → ℍ := fun μ => ((1 / 2 : ℝ) : ℍ) * (qbasis μ * p)

/-- The improper vector `(ēμ p / 2)_μ`. -/
noncomputable def ivec (p : ℍ) : Fin 4 → ℍ := fun μ => ((1 / 2 : ℝ) : ℍ) * (star (qbasis μ) * p)

/-- The left multiple `(q wμ)_μ`. -/
def lsmul (q : ℍ) (w : Fin 4 → ℍ) : Fin 4 → ℍ := fun μ => q * w μ

/-- The real inner product of two quaternions. -/
def qdot (x y : ℍ) : ℝ := x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK

/-- Proves an identity of quaternions with fixed basis vectors componentwise. -/
macro "qring" : tactic => `(tactic| (ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul,
  Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
  Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
  Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
  Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_one,
  Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, Quaternion.re_neg, Quaternion.imI_neg,
  Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_zero, Quaternion.imI_zero,
  Quaternion.imJ_zero, Quaternion.imK_zero, normSq_def', qdot, qcomp, qbasis, qI, qJ, qK,
  Matrix.cons_val_zero,
  Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
  Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val] <;>
  ring))

theorem re_mul_star (x y : ℍ) : (x * star y).re = qdot x y := by
  simp only [qdot, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]; ring

theorem qdot_star_conj {r : ℍ} (hr : normSq r = 1) (x y : ℍ) :
    qdot (star r * x * r) y = qdot x (r * y * star r) := by
  have h := hr
  rw [normSq_def'] at h
  simp only [qdot, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem normSq_star_conj {r : ℍ} (hr : normSq r = 1) (x : ℍ) :
    normSq (star r * x * r) = normSq x := by
  rw [normSq.map_mul, normSq.map_mul, normSq_star, hr, one_mul, mul_one]

theorem re_star_conj {r : ℍ} (hr : normSq r = 1) (x : ℍ) : (star r * x * r).re = x.re := by
  have h := hr
  rw [normSq_def'] at h
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination x.re * h

theorem star_mul_self_eq_one {p : ℍ} (hp : normSq p = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, hp, Quaternion.coe_one]

theorem mul_star_self_eq_one {p : ℍ} (hp : normSq p = 1) : p * star p = 1 := by
  rw [Quaternion.self_mul_star, hp, Quaternion.coe_one]

/-! ### Inner products and norms -/

theorem cinner_rv_rv (x y : ℍ) : cinner (rv x) (rv y) = (qdot x y : ℍ) := by
  simp only [cinner, rv, Fin.sum_univ_four]; qring

theorem cinner_rv_pvec (h p : ℍ) : cinner (rv h) (pvec p) = ((1 / 2 : ℝ) : ℍ) * (h * p) := by
  simp only [cinner, rv, pvec, Fin.sum_univ_four]; qring

theorem cinner_rv_ivec (h p : ℍ) : cinner (rv h) (ivec p) = ((1 / 2 : ℝ) : ℍ) * (star h * p) := by
  simp only [cinner, rv, ivec, Fin.sum_univ_four]; qring

theorem cinner_pvec_rv (p h : ℍ) :
    cinner (pvec p) (rv h) = ((1 / 2 : ℝ) : ℍ) * (star p * star h) := by
  simp only [cinner, rv, pvec, Fin.sum_univ_four]; qring

theorem cinner_ivec_rv (p h : ℍ) : cinner (ivec p) (rv h) = ((1 / 2 : ℝ) : ℍ) * (star p * h) := by
  simp only [cinner, rv, ivec, Fin.sum_univ_four]; qring

theorem cinner_pvec_ivec (p q : ℍ) :
    cinner (pvec p) (ivec q) = -((1 / 2 : ℝ) : ℍ) * (p * star q) := by
  simp only [cinner, pvec, ivec, Fin.sum_univ_four]; qring

theorem cinner_ivec_pvec (p q : ℍ) :
    cinner (ivec p) (pvec q) = -((1 / 2 : ℝ) : ℍ) * (p * star q) := by
  simp only [cinner, pvec, ivec, Fin.sum_univ_four]; qring

theorem cinner_pvec_pvec (p q : ℍ) : cinner (pvec p) (pvec q) = (qdot p q : ℍ) := by
  simp only [cinner, pvec, Fin.sum_univ_four]; qring

theorem cinner_ivec_ivec (p q : ℍ) : cinner (ivec p) (ivec q) = (qdot p q : ℍ) := by
  simp only [cinner, ivec, Fin.sum_univ_four]; qring

theorem cinner_lsmul_left (q : ℍ) (a b : Fin 4 → ℍ) :
    cinner (lsmul q a) b = cinner a b * star q := by
  simp only [cinner, lsmul, star_mul, Finset.sum_mul, mul_assoc]

theorem cinner_lsmul_right (q : ℍ) (a b : Fin 4 → ℍ) :
    cinner a (lsmul q b) = q * cinner a b := by
  simp only [cinner, lsmul, Finset.mul_sum, mul_assoc]

theorem normSq_qb (μ : Fin 4) : normSq (qbasis μ) = 1 := by
  fin_cases μ <;> simp [qbasis, qI, qJ, qK, normSq_def']

theorem sum_normSq_rv (x : ℍ) : ∑ μ, normSq (rv x μ) = normSq x := by
  simp only [rv, Fin.sum_univ_four, Quaternion.normSq_coe]
  rw [normSq_def']
  simp [qcomp]

theorem sum_normSq_pvec (p : ℍ) : ∑ μ, normSq (pvec p μ) = normSq p := by
  simp only [pvec, normSq.map_mul, Quaternion.normSq_coe, normSq_qb, Fin.sum_univ_four]
  ring

theorem sum_normSq_ivec (p : ℍ) : ∑ μ, normSq (ivec p μ) = normSq p := by
  simp only [ivec, normSq.map_mul, Quaternion.normSq_coe, normSq_star, normSq_qb,
    Fin.sum_univ_four]
  ring

theorem sum_normSq_lsmul (q : ℍ) (w : Fin 4 → ℍ) :
    ∑ μ, normSq (lsmul q w μ) = normSq q * ∑ μ, normSq (w μ) := by
  simp only [lsmul, normSq.map_mul, Finset.mul_sum]

/-! ### Reflections -/

theorem crefl_rv_rv' (x y : ℍ) : crefl (rv x) (rv y) =
    fun μ => -rv (x * star y * x) μ + ((1 - normSq x : ℝ) : ℍ) * rv y μ := by
  funext μ; simp only [crefl, cinner_rv_rv, two_eq_coe]
  fin_cases μ <;> simp only [rv] <;> qring

theorem refl_rv_rv {x : ℍ} (hx : normSq x = 1) (y : ℍ) :
    crefl (rv x) (rv y) = lsmul (-1) (rv (x * star y * x)) := by
  rw [crefl_rv_rv']; funext μ; simp [lsmul, hx]

theorem crefl_rv_pvec' (h p : ℍ) : crefl (rv h) (pvec p) =
    fun μ => -h * ivec (h * p) μ + ((1 - normSq h : ℝ) : ℍ) * pvec p μ := by
  funext μ; simp only [crefl, cinner_rv_pvec, two_eq_coe]
  fin_cases μ <;> simp only [rv, pvec, ivec] <;> qring

theorem refl_rv_pvec {h : ℍ} (hh : normSq h = 1) (p : ℍ) :
    crefl (rv h) (pvec p) = lsmul (-h) (ivec (h * p)) := by
  rw [crefl_rv_pvec']; funext μ; simp [lsmul, hh]

theorem crefl_rv_ivec' (h p : ℍ) : crefl (rv h) (ivec p) =
    fun μ => -star h * pvec (star h * p) μ + ((1 - normSq h : ℝ) : ℍ) * ivec p μ := by
  funext μ; simp only [crefl, cinner_rv_ivec, two_eq_coe]
  fin_cases μ <;> simp only [rv, pvec, ivec] <;> qring

theorem refl_rv_ivec {h : ℍ} (hh : normSq h = 1) (p : ℍ) :
    crefl (rv h) (ivec p) = lsmul (-star h) (pvec (star h * p)) := by
  rw [crefl_rv_ivec']; funext μ; simp [lsmul, hh]

theorem crefl_pvec_rv' (p h : ℍ) : crefl (pvec p) (rv h) =
    fun μ => star p * ivec (h * p) μ + ((1 - normSq p : ℝ) : ℍ) * rv h μ := by
  funext μ; simp only [crefl, cinner_pvec_rv, two_eq_coe]
  fin_cases μ <;> simp only [rv, pvec, ivec] <;> qring

theorem refl_pvec_rv {p : ℍ} (hp : normSq p = 1) (h : ℍ) :
    crefl (pvec p) (rv h) = lsmul (star p) (ivec (h * p)) := by
  rw [crefl_pvec_rv']; funext μ; simp [lsmul, hp]

theorem crefl_ivec_rv' (p h : ℍ) : crefl (ivec p) (rv h) =
    fun μ => star p * pvec (star h * p) μ + ((1 - normSq p : ℝ) : ℍ) * rv h μ := by
  funext μ; simp only [crefl, cinner_ivec_rv, two_eq_coe]
  fin_cases μ <;> simp only [rv, pvec, ivec] <;> qring

theorem refl_ivec_rv {p : ℍ} (hp : normSq p = 1) (h : ℍ) :
    crefl (ivec p) (rv h) = lsmul (star p) (pvec (star h * p)) := by
  rw [crefl_ivec_rv']; funext μ; simp [lsmul, hp]

theorem refl_pvec_ivec_mul {p : ℍ} (hp : normSq p = 1) (X : ℍ) :
    crefl (pvec p) (ivec (X * p)) = lsmul p (rv X) := by
  have hc : cinner (pvec p) (ivec (X * p)) = -((1 / 2 : ℝ) : ℍ) * star X := by
    rw [cinner_pvec_ivec, star_mul, ← mul_assoc p, mul_star_self_eq_one hp, one_mul]
  funext μ
  simp only [crefl, hc, two_eq_coe]
  fin_cases μ <;> simp only [ivec, pvec, lsmul, rv] <;> qring

theorem refl_pvec_ivec {p : ℍ} (hp : normSq p = 1) (q : ℍ) :
    crefl (pvec p) (ivec q) = lsmul p (rv (q * star p)) := by
  have hq : q = q * star p * p := by rw [mul_assoc, star_mul_self_eq_one hp, mul_one]
  conv_lhs => rw [hq]
  exact refl_pvec_ivec_mul hp _

theorem refl_ivec_pvec_mul {p : ℍ} (hp : normSq p = 1) (Y : ℍ) :
    crefl (ivec p) (pvec (Y * p)) = lsmul p (rv (star Y)) := by
  have hc : cinner (ivec p) (pvec (Y * p)) = -((1 / 2 : ℝ) : ℍ) * star Y := by
    rw [cinner_ivec_pvec, star_mul, ← mul_assoc p, mul_star_self_eq_one hp, one_mul]
  funext μ
  simp only [crefl, hc, two_eq_coe]
  fin_cases μ <;> simp only [ivec, pvec, lsmul, rv] <;> qring

theorem refl_ivec_pvec {p : ℍ} (hp : normSq p = 1) (q : ℍ) :
    crefl (ivec p) (pvec q) = lsmul p (rv (p * star q)) := by
  have hq : q = q * star p * p := by rw [mul_assoc, star_mul_self_eq_one hp, mul_one]
  have hs : star (q * star p) = p * star q := by rw [star_mul, star_star]
  conv_lhs => rw [hq]
  rw [refl_ivec_pvec_mul hp, hs]

theorem refl_pvec_pvec (p q : ℍ) :
    crefl (pvec p) (pvec q) = pvec (q - 2 * (qdot p q : ℍ) * p) := by
  funext μ; simp only [crefl, cinner_pvec_pvec, two_eq_coe]
  fin_cases μ <;> simp only [pvec] <;> qring

theorem refl_ivec_ivec (p q : ℍ) :
    crefl (ivec p) (ivec q) = ivec (q - 2 * (qdot p q : ℍ) * p) := by
  funext μ; simp only [crefl, cinner_ivec_ivec, two_eq_coe]
  fin_cases μ <;> simp only [ivec] <;> qring

theorem sub_qdot_eq' (p q : ℍ) :
    q - 2 * (qdot p q : ℍ) * p = -(p * star q * p) + ((1 - normSq p : ℝ) : ℍ) * q := by
  rw [two_eq_coe]; qring

/-- `q - 2 ⟨p, q⟩ p = -p q̄ p` for a unit `p`. -/
theorem sub_qdot_eq {p : ℍ} (hp : normSq p = 1) (q : ℍ) :
    q - 2 * (qdot p q : ℍ) * p = -(p * star q * p) := by
  rw [sub_qdot_eq', hp]; simp

theorem crefl_lsmul_left {a : Fin 4 → ℍ} {q : ℍ} (hq : normSq q = 1) (b : Fin 4 → ℍ) :
    crefl (lsmul q a) b = crefl a b := by
  funext μ
  simp only [crefl, cinner_lsmul_left, lsmul, mul_assoc, ← mul_assoc (star q) q,
    star_mul_self_eq_one hq, one_mul]

theorem crefl_lsmul_right (a : Fin 4 → ℍ) (q : ℍ) (b : Fin 4 → ℍ) :
    crefl a (lsmul q b) = lsmul q (crefl a b) := by
  funext μ
  simp only [crefl, cinner_lsmul_right, lsmul, mul_sub, ← mul_assoc]
  rw [show (2 : ℍ) * q = q * 2 by rw [two_eq_coe]; exact Quaternion.coe_commutes 2 q]

theorem lsmul_lsmul (p q : ℍ) (w : Fin 4 → ℍ) : lsmul p (lsmul q w) = lsmul (p * q) w := by
  funext μ; simp [lsmul, mul_assoc]

theorem lsmul_one (w : Fin 4 → ℍ) : lsmul 1 w = w := by funext μ; simp [lsmul]

/-! ### Rotations of the imaginary quaternions -/

/-- The quaternion `v - a v i - b v j - c v k`, which intertwines `i, j` with `a, b`. -/
def bmat (a b c v : ℍ) : ℍ := v - a * v * qI - b * v * qJ - c * v * qK

theorem sum_bmat (a b c : ℍ) : ∑ ν, bmat a b c (qbasis ν) * star (qbasis ν) = ((4 : ℝ) : ℍ) := by
  simp only [Fin.sum_univ_four, bmat, qI, qJ, qK]
  qring

theorem unit_conj {B c d : ℍ} {s : ℝ} (hs : s * s * normSq B = 1) (h : B * c = d * B) :
    (s : ℍ) * B * c * star ((s : ℍ) * B) = d := by
  rw [star_mul, Quaternion.star_coe]
  calc (s : ℍ) * B * c * (star B * s) = s * (B * c * star B) * s := by simp only [mul_assoc]
    _ = s * (d * (B * star B)) * s := by rw [h]; simp only [mul_assoc]
    _ = d * ((normSq B * (s * s) : ℝ) : ℍ) := by
      rw [Quaternion.self_mul_star, Quaternion.coe_commutes]
      simp only [mul_assoc, Quaternion.coe_mul]
    _ = d := by
      rw [show normSq B * (s * s) = 1 by linear_combination hs, Quaternion.coe_one, mul_one]

/-- **Rotations are conjugations.** For orthonormal imaginary units `a, b` there is a unit `r`
with `r i r̄ = a` and `r j r̄ = b`. -/
theorem exists_conj_ij_of_orth {a b : ℍ} (ha : a.re = 0) (hb : b.re = 0) (ha1 : normSq a = 1)
    (hb1 : normSq b = 1) (hab : qdot a b = 0) :
    ∃ r : ℍ, normSq r = 1 ∧ r * qI * star r = a ∧ r * qJ * star r = b := by
  -- the relations `a² = b² = -1`, `ba = -ab`
  have haa : a * a = -1 := by
    rw [normSq_def'] at ha1; ext <;> simp [ha] <;> nlinarith
  have hbb : b * b = -1 := by
    rw [normSq_def'] at hb1; ext <;> simp [hb] <;> nlinarith
  have hba : b * a = -(a * b) := by
    simp only [qdot, ha, hb] at hab; ext <;> simp [ha, hb] <;> nlinarith
  have hii : qI * qI = -1 := by ext <;> simp [qI]
  have hjj : qJ * qJ = -1 := by ext <;> simp [qJ]
  have hij : qI * qJ = qK := by ext <;> simp [qI, qJ, qK]
  have hji : qJ * qI = -qK := by ext <;> simp [qI, qJ, qK]
  have hki : qK * qI = qJ := by ext <;> simp [qI, qJ, qK]
  have hkj : qK * qJ = -qI := by ext <;> simp [qI, qJ, qK]
  have haa' : ∀ X, a * (a * X) = -X := fun X => by rw [← mul_assoc, haa, neg_one_mul]
  have hbb' : ∀ X, b * (b * X) = -X := fun X => by rw [← mul_assoc, hbb, neg_one_mul]
  have hba' : ∀ X, b * (a * X) = -(a * (b * X)) := fun X => by
    rw [← mul_assoc, hba, neg_mul, mul_assoc]
  -- the intertwining relations
  have hBi : ∀ v, bmat a b (a * b) v * qI = a * bmat a b (a * b) v := fun v => by
    simp only [bmat, sub_mul, mul_sub, mul_assoc, hii, hji, hki, haa', mul_neg, mul_one]
    abel
  have hBj : ∀ v, bmat a b (a * b) v * qJ = b * bmat a b (a * b) v := fun v => by
    simp only [bmat, sub_mul, mul_sub, mul_assoc, hij, hjj, hkj, hba', hbb', mul_neg, mul_one,
      neg_neg]
    abel
  -- some `bmat` does not vanish
  obtain ⟨ν, hν⟩ : ∃ ν, bmat a b (a * b) (qbasis ν) ≠ 0 := by
    by_contra h
    push Not at h
    have := sum_bmat a b (a * b)
    simp only [h, zero_mul, Finset.sum_const_zero] at this
    have := congrArg (fun x : ℍ => x.re) this
    norm_num at this
  set B := bmat a b (a * b) (qbasis ν)
  have hn : 0 < normSq B := lt_of_le_of_ne (normSq_nonneg) (Ne.symm (mt normSq_eq_zero.mp hν))
  set s : ℝ := (Real.sqrt (normSq B))⁻¹
  have hs : s * s * normSq B = 1 := by
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  exact ⟨(s : ℍ) * B, by rw [normSq.map_mul, Quaternion.normSq_coe]; linear_combination hs,
    unit_conj hs (hBi _), unit_conj hs (hBj _)⟩

/-! ### Vectors with Gram matrix `I/4` -/

theorem half_two (r x z : ℍ) :
    r * (((1 / 2 : ℝ) : ℍ) * (x * (star r * (((2 : ℝ) : ℍ) * z)))) = r * x * star r * z := by
  qring

/-- **Proper and improper vectors.** A vector `y ∈ ℍ⁴` with `Re(yμ ȳν) = δμν / 4` is a unit
multiple of a proper or of an improper vector. -/
theorem exists_of_gram {y : Fin 4 → ℍ}
    (hy : ∀ μ ν, (y μ * star (y ν)).re = if μ = ν then 1 / 4 else 0) :
    ∃ q p : ℍ, normSq q = 1 ∧ normSq p = 1 ∧ (y = lsmul q (pvec p) ∨ y = lsmul q (ivec p)) := by
  have hn : ∀ μ, normSq (y μ) = 1 / 4 := fun μ => by
    simpa [Quaternion.self_mul_star] using hy μ μ
  set y0 := y 0 with hy0
  -- the quaternions `wμ = 4 yμ ȳ₀`, with `yμ = wμ y₀`
  set w : Fin 4 → ℍ := fun μ => (4 : ℝ) • (y μ * star y0) with hw_def
  have hw : ∀ μ, y μ = w μ * y0 := fun μ => by
    rw [show w μ * y0 = (4 : ℝ) • (y μ * (star y0 * y0)) by
      simp only [w, smul_mul_assoc, mul_assoc], Quaternion.star_mul_self, hn 0,
      Quaternion.mul_coe_eq_smul, smul_smul]
    norm_num
  have hww : ∀ μ ν, (w μ * star (w ν)).re = if μ = ν then 1 else 0 := fun μ ν => by
    have e : w μ * star (w ν) = (4 : ℝ) • (y μ * star (y ν)) := by
      simp only [w, Quaternion.star_smul, star_mul, star_star, smul_mul_assoc, mul_smul_comm,
        smul_smul, mul_assoc]
      rw [← mul_assoc (star y0) y0, Quaternion.star_mul_self, hn 0, Quaternion.coe_mul_eq_smul,
        mul_smul_comm, smul_smul]
      norm_num
    rw [e, Quaternion.re_smul, hy]
    split_ifs <;> norm_num
  have hw0 : w 0 = 1 := by
    simp only [w]
    rw [Quaternion.self_mul_star, hn 0, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
    norm_num
  have hre : ∀ μ, μ ≠ 0 → (w μ).re = 0 := fun μ hμ => by
    simpa [hw0, hμ] using hww μ 0
  have hnorm : ∀ μ, normSq (w μ) = 1 := fun μ => by
    simpa [Quaternion.self_mul_star] using hww μ μ
  have horth : ∀ μ ν, μ ≠ ν → qdot (w μ) (w ν) = 0 := fun μ ν h => by
    rw [← re_mul_star]; simpa [h] using hww μ ν
  -- a rotation taking `i, j` to `w₁, w₂`
  obtain ⟨r, hr, hri, hrj⟩ := exists_conj_ij_of_orth (hre 1 (by decide)) (hre 2 (by decide))
    (hnorm 1) (hnorm 2) (horth 1 2 (by decide))
  -- the conjugate of `w₃` is `±k`
  set c := star r * w 3 * r with hc_def
  have hc3 : w 3 = r * c * star r := by
    simp only [c, ← mul_assoc]
    rw [mul_star_self_eq_one hr, one_mul, mul_assoc, mul_star_self_eq_one hr, mul_one]
  have hcre : c.re = 0 := by rw [re_star_conj hr]; exact hre 3 (by decide)
  have hci : c.imI = 0 := by
    have := qdot_star_conj hr (w 3) qI
    rw [hri, horth 3 1 (by decide), ← hc_def] at this
    simpa [qdot, qI] using this
  have hcj : c.imJ = 0 := by
    have := qdot_star_conj hr (w 3) qJ
    rw [hrj, horth 3 2 (by decide), ← hc_def] at this
    simpa [qdot, qJ] using this
  have hck : c.imK ^ 2 = 1 := by
    have := normSq_star_conj hr (w 3)
    rw [hnorm 3, ← hc_def, normSq_def', hcre, hci, hcj] at this
    linarith
  have hc : c = ⟨0, 0, 0, c.imK⟩ := by ext <;> simp [hcre, hci, hcj]
  have hp : ∀ R : ℍ, normSq R = 1 → normSq (star R * (((2 : ℝ) : ℍ) * y0)) = 1 := fun R hR => by
    rw [normSq.map_mul, normSq.map_mul, normSq_star, hR, Quaternion.normSq_coe, hn 0]; norm_num
  have hw' : ∀ μ, w μ * y0 = y μ := fun μ => (hw μ).symm
  have qb1 : qbasis 1 = qI := rfl
  have qb2 : qbasis 2 = qJ := rfl
  have qb3 : qbasis 3 = qK := rfl
  have qb0 : qbasis 0 = 1 := rfl
  have hfin : ∀ P : Fin 4 → Prop, P 0 → P 1 → P 2 → P 3 → ∀ μ, P μ := fun P h0 h1 h2 h3 μ => by
    fin_cases μ
    exacts [h0, h1, h2, h3]
  rcases mul_self_eq_one_iff.mp (show c.imK * c.imK = 1 by rw [← sq]; exact hck) with h1 | h1
  · -- `w₃ = r k r̄`: a proper vector
    have key : ∀ μ, w μ = r * qbasis μ * star r := hfin _
      (by rw [qb0, hw0, mul_one, mul_star_self_eq_one hr]) (by rw [qb1, hri]) (by rw [qb2, hrj])
      (by rw [qb3, hc3, hc, h1]; rfl)
    refine ⟨r, star r * (((2 : ℝ) : ℍ) * y0), hr, hp r hr, Or.inl ?_⟩
    funext μ
    rw [hw μ, key μ]
    simp only [lsmul, pvec, half_two]
  · -- `w₃ = -r k r̄`: an improper vector
    have hk : normSq qK = 1 := by simp [qK, normSq_def']
    have hrk : normSq (r * qK) = 1 := by rw [normSq.map_mul, hr, hk, one_mul]
    have key : ∀ μ, w μ = r * (qK * star (qbasis μ) * star qK) * star r := hfin _
      (by rw [qb0, show qK * star 1 * star qK = 1 by ext <;> simp [qK], hw0, mul_one,
        mul_star_self_eq_one hr])
      (by rw [qb1, show qK * star qI * star qK = qI by ext <;> simp [qK, qI], hri])
      (by rw [qb2, show qK * star qJ * star qK = qJ by ext <;> simp [qK, qJ], hrj])
      (by rw [qb3, show qK * star qK * star qK = ⟨0, 0, 0, -1⟩ by ext <;> simp [qK], hc3, hc,
        h1])
    refine ⟨r * qK, star (r * qK) * (((2 : ℝ) : ℍ) * y0), hrk, hp _ hrk, Or.inr ?_⟩
    funext μ
    rw [hw μ, key μ]
    simp only [lsmul, ivec, half_two]
    simp only [star_mul, mul_assoc]

end SymplecticReflectionGroup
