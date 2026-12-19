/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# The ten lines of `O₁` in coordinates

We work in `ℂ⁴` with the inner product `⟪x, z⟫ = ∑ x̄ᵢ zᵢ` and the antilinear map
`J z = (-z̄₂, z̄₁, -z̄₄, z̄₃)`; this is the quaternionic structure in an orthonormal basis
`f₁, J f₁, f₂, J f₂`. Let `ω = (-1 + i√3)/2` and `θ = ω - ω² = i√3`. The ten vectors

* `(θ, 0, 0, 0)`,
* `(0, 1, -α, -β)` with `α ≠ β` cube roots of unity,
* `(1, w, w̄, 0)` with `w` a cube root of unity

have squared norm `3`. For a vector `w` of squared norm `3` and `z ∈ ℂ⁴` put
`c_w(z) = (|⟪w, z⟫|² + |⟪J w, z⟫|²)/3`, the squared quaternionic angle between the line of `w` and
`z` when `‖z‖ = 1`. With `t_T = 2 c_T(z) - ‖z‖²` for the ten lines `T` we show
`∑ t_T² = 2 ‖z‖⁴` (`Witting.sum_sq_t`) and `∑_S g_{TS} t_S = 2 t_T` for the Gram matrix `g` of the
ten lines, whose off-diagonal entries are `±1/3` (`Witting.frame_t`). In the language of the
symmetric space of quaternionic lines in `ℍ²`, a `4`-sphere, the ten lines form a tight frame.
From these two identities, if every `t_T` lies in `{±1, ±1/3, ±√5/3}`, then some `t_T = ±1`
(`Witting.exists_t_eq_one`).

Finally let `r_a`, `r_b` be the reflections with eigenvalue `ω` and roots `a = (1, 0, 0, 0)` and
`b = (θ/3)(1, 1, 1, 0)`. Ten words in `r_a`, `r_b`, `r_b⁻¹` carry `a` to unit multiples of
`(θ/3) T` for the ten lines `T` (`Witting.word_a`), and `f = (0, 0, 1, 0)` to ten further vectors
`(θ/3) E_T` (`Witting.word_f`). The unit multiples of the vectors `(θ/3) T`, `(θ/3) J T` form
`Witting.o1Set`; together with those of `(θ/3) E_T`, `(θ/3) J E_T` they form `Witting.o2Set`.

Used for the groups `O₁` and `O₂` in rank two
(`SymplecticReflectionGroup.OrderThree.roots_eq_o1_or_o2`,
`SymplecticReflectionGroup.OrderThree.eq_wGroup`). The model and the arguments are our own.
-/

@[expose] public section

open ComplexConjugate

namespace SymplecticReflectionGroup

namespace Witting

/-- The cube root of unity `ω = (-1 + i√3)/2`. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem ω_sq : ω ^ 2 = -1 - ω := by
  apply Complex.ext <;> simp [ω, sq] <;> nlinarith [sqrt3_sq]

theorem conj_ω : conj ω = -1 - ω := by
  apply Complex.ext <;> norm_num [ω]

theorem ω_mul_conj : ω * conj ω = 1 := by
  rw [conj_ω]; linear_combination -ω_sq

/-- The inner product `∑ x̄ᵢ zᵢ` on `ℂ⁴`. -/
def cinner (x z : Fin 4 → ℂ) : ℂ := ∑ i, conj (x i) * z i

/-- The quaternionic structure `J z = (-z̄₂, z̄₁, -z̄₄, z̄₃)` on `ℂ⁴`. -/
def cJ (z : Fin 4 → ℂ) : Fin 4 → ℂ := ![-conj (z 1), conj (z 0), -conj (z 3), conj (z 2)]

/-- `3 c_w(z) = |⟪w, z⟫|² + |⟪J w, z⟫|²`. -/
noncomputable def cang (w z : Fin 4 → ℂ) : ℝ := ‖cinner w z‖ ^ 2 + ‖cinner (cJ w) z‖ ^ 2

/-- The squared norm `∑ |zᵢ|²`. -/
noncomputable def nsq (z : Fin 4 → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

/-- The ten lines of `O₁`. -/
noncomputable def line : Fin 10 → Fin 4 → ℂ :=
  ![![ω - ω ^ 2, 0, 0, 0],
    ![0, 1, -ω ^ 2, -ω], ![0, 1, -ω, -ω ^ 2], ![0, 1, -1, -ω ^ 2],
    ![0, 1, -ω, -1], ![0, 1, -ω ^ 2, -1], ![0, 1, -1, -ω],
    ![1, ω ^ 2, ω, 0], ![1, ω, ω ^ 2, 0], ![1, 1, 1, 0]]

/-- Three times the Gram matrix `2 c_{S}(T) - 1` of the ten lines. -/
def gram3 : Fin 10 → Fin 10 → ℤ :=
  ![![3, -1, -1, -1, -1, -1, -1, 1, 1, 1],
    ![-1, 3, -1, -1, -1, 1, 1, -1, -1, 1],
    ![-1, -1, 3, 1, 1, -1, -1, -1, -1, 1],
    ![-1, -1, 1, 3, -1, -1, 1, -1, 1, -1],
    ![-1, -1, 1, -1, 3, 1, -1, 1, -1, -1],
    ![-1, 1, -1, -1, 1, 3, -1, -1, 1, -1],
    ![-1, 1, -1, 1, -1, -1, 3, 1, -1, -1],
    ![1, -1, -1, -1, 1, -1, 1, 3, -1, -1],
    ![1, -1, -1, 1, -1, 1, -1, -1, 3, -1],
    ![1, 1, 1, -1, -1, -1, -1, -1, -1, 3]]

theorem cJ_smul (c : ℂ) (z : Fin 4 → ℂ) : cJ (c • z) = conj c • cJ z := by
  funext i; fin_cases i <;> simp [cJ]

theorem cinner_smul_left (c : ℂ) (x z : Fin 4 → ℂ) : cinner (c • x) z = conj c * cinner x z := by
  simp [cinner, Finset.mul_sum, mul_assoc]

theorem cang_smul (c : ℂ) (w z : Fin 4 → ℂ) : cang (c • w) z = ‖c‖ ^ 2 * cang w z := by
  simp only [cang, cJ_smul, cinner_smul_left, norm_mul, Complex.norm_conj]; ring

/-- `t_T(z) = 2 c_T(z) - ‖z‖²`. -/
noncomputable def tval (z : Fin 4 → ℂ) (T : Fin 10) : ℝ := 2 * cang (line T) z / 3 - nsq z

/-- `|u|²` as the complex number `u ū`. -/
theorem sq_norm_eq (u : ℂ) : (‖u‖ : ℂ) ^ 2 = u * conj u := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem ω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sq

/-! ### The embedding of quaternionic lines into `ℝ⁵` -/

/-- `D(z) = |z₁|² + |z₂|² - |z₃|² - |z₄|²`. -/
noncomputable def pD (z : Fin 4 → ℂ) : ℝ := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 - ‖z 3‖ ^ 2

/-- `A(z) = z₁ z̄₃ + z̄₂ z₄`. -/
def pA (z : Fin 4 → ℂ) : ℂ := z 0 * conj (z 2) + conj (z 1) * z 3

/-- `B(z) = z₁ z̄₄ - z̄₂ z₃`. -/
def pB (z : Fin 4 → ℂ) : ℂ := z 0 * conj (z 3) - conj (z 1) * z 2

/-- The traceless part of the projection onto the quaternionic line of `z`, in coordinates. -/
noncomputable def phi (z : Fin 4 → ℂ) : Fin 5 → ℝ :=
  ![pD z, 2 * (pA z).re, 2 * (pA z).im, 2 * (pB z).re, 2 * (pB z).im]

theorem re_mul_conj (u v : ℂ) : ((u * conj v).re : ℂ) = (u * conj v + conj u * v) / 2 := by
  rw [Complex.re_eq_add_conj]; simp

/-- **The pairing of two lines.** `⟨Φ(x), Φ(z)⟩ = 2 (|⟪x, z⟫|² + |⟪J x, z⟫|²) - ‖x‖² ‖z‖²`. -/
theorem sum_phi_mul (x z : Fin 4 → ℂ) :
    ∑ k, phi x k * phi z k = 2 * cang x z - nsq x * nsq z := by
  have e : ∑ k, phi x k * phi z k =
      pD x * pD z + 4 * (pA x * conj (pA z)).re + 4 * (pB x * conj (pB z)).re := by
    simp [phi, Fin.sum_univ_five, Complex.mul_re]; ring
  rw [e]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
    re_mul_conj, pD, cang, nsq]
  push_cast
  simp only [sq_norm_eq, Fin.sum_univ_four, cinner, pA, pB]
  simp [cJ]
  ring_nf

theorem cinner_cJ_self (z : Fin 4 → ℂ) : cinner (cJ z) z = 0 := by
  simp [cinner, cJ, Fin.sum_univ_four]; ring

theorem cang_self (z : Fin 4 → ℂ) : cang z z = nsq z ^ 2 := by
  have h : cinner z z = ((nsq z : ℝ) : ℂ) := by
    simp only [cinner, nsq]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [sq_norm_eq, mul_comm]
  rw [cang, h, cinner_cJ_self, norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- `‖Φ(z)‖² = ‖z‖⁴`. -/
theorem sum_phi_sq (z : Fin 4 → ℂ) : ∑ k, phi z k ^ 2 = nsq z ^ 2 := by
  have := sum_phi_mul z z
  rw [cang_self] at this
  simp only [sq] at this ⊢
  linarith

/-- The vectors `Φ(T)` of the ten lines. -/
noncomputable def vline : Fin 10 → Fin 5 → ℝ :=
  let r := Real.sqrt 3
  ![![3, 0, 0, 0, 0], ![-1, 1, -r, -1, -r], ![-1, 1, r, -1, r], ![-1, 1, r, 2, 0],
    ![-1, -2, 0, -1, r], ![-1, -2, 0, -1, -r], ![-1, 1, -r, 2, 0], ![1, -1, -r, 1, r],
    ![1, -1, r, 1, -r], ![1, 2, 0, -2, 0]]

theorem ω_re : ω.re = -1 / 2 := rfl

theorem ω_im : ω.im = Real.sqrt 3 / 2 := rfl

theorem norm_ω : ‖ω‖ = 1 := by
  have h := ω_mul_conj
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h' : ‖ω‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg ω]

theorem sq_norm_θ : ‖ω - ω ^ 2‖ ^ 2 = 3 := by
  rw [ω_sq, Complex.sq_norm, Complex.normSq_apply]
  simp [ω_re, ω_im]; nlinarith [sqrt3_sq]

theorem norm_one_add_ω : ‖1 + ω‖ = 1 := by
  rw [show 1 + ω = -ω ^ 2 by rw [ω_sq]; ring, norm_neg, norm_pow, norm_ω, one_pow]

theorem norm_neg_one_sub_ω : ‖-1 - ω‖ = 1 := by
  rw [show -1 - ω = -(1 + ω) by ring, norm_neg, norm_one_add_ω]

theorem sq_norm_one_add_two_ω : ‖1 + ω * 2‖ ^ 2 = 3 := by
  rw [show 1 + ω * 2 = ω - ω ^ 2 by rw [ω_sq]; ring, sq_norm_θ]

theorem nsq_line (T : Fin 10) : nsq (line T) = 3 := by
  fin_cases T <;> simp [nsq, line, Fin.sum_univ_four, norm_ω, sq_norm_θ] <;> norm_num

theorem phi_line (T : Fin 10) : phi (line T) = vline T := by
  fin_cases T <;> funext k <;> fin_cases k <;>
    simp [phi, vline, pD, pA, pB, line, norm_ω, ω_sq, norm_neg_one_sub_ω, conj_ω, Complex.mul_re,
      Complex.mul_im, ω_re, ω_im] <;> ring_nf <;>
    (try simp only [norm_one_add_ω, sq_norm_one_add_two_ω]) <;> norm_num [sqrt3_sq]


theorem tval_eq_phi (z : Fin 4 → ℂ) (T : Fin 10) :
    tval z T = (∑ k, vline T k * phi z k) / 3 := by
  have h := sum_phi_mul (line T) z
  rw [phi_line, nsq_line] at h
  rw [tval, h]; ring

/-- **The ten lines form a tight frame:** `∑_T t_T² = 2 ‖z‖⁴`. -/
theorem sum_sq_t (z : Fin 4 → ℂ) : ∑ T, tval z T ^ 2 = 2 * nsq z ^ 2 := by
  rw [← sum_phi_sq]
  simp only [tval_eq_phi, Fin.sum_univ_succ, Fin.sum_univ_zero, vline]
  simp
  linear_combination (2 / 3 * (phi z 2 ^ 2 + phi z 4 ^ 2)) * sqrt3_sq

/-- **Frame relations:** `∑_S g_{TS} t_S = 2 t_T` with `g = gram3/3`. -/
theorem frame_t (z : Fin 4 → ℂ) (T : Fin 10) :
    ∑ S, (gram3 T S : ℝ) * tval z S = 6 * tval z T := by
  simp only [tval_eq_phi]
  fin_cases T <;> simp [Fin.sum_univ_succ, vline, gram3] <;> ring


/-! ### The values of `t` -/

theorem eq_zero_of_add_mul_sqrt5 {a b : ℚ} (h : (a : ℝ) + b * Real.sqrt 5 = 0) : b = 0 := by
  by_contra hb
  have hirr : Irrational (Real.sqrt 5) := by
    have := Nat.Prime.irrational_sqrt Nat.prime_five
    exact_mod_cast this
  apply hirr.ne_rat (-a / b)
  push_cast
  field_simp
  linear_combination h

theorem abs_gram3 (T S : Fin 10) (h : S ≠ T) : |(gram3 T S : ℚ)| = 1 := by
  fin_cases T <;> fin_cases S <;> simp_all [gram3]

theorem gram3_self (T : Fin 10) : gram3 T T = 3 := by
  fin_cases T <;> rfl

/-- **Value analysis.** If every `t_T` lies in `{±1, ±1/3, ±√5/3}`, `∑ t_T² = 2` and the frame
relations hold, then some `t_T` is `±1`. If not, write `t_T = r_T + q_T √5` with rational
`r_T, q_T ∈ {0, ±1/3}`. The `√5`-part of the frame relation gives `3 q_T = ∑_{S ≠ T} g_{TS} q_S`
with `|g_{TS}| = 1`. Without golden values `∑ t_T² = 10/9`; with a golden value `q_T ≠ 0`, at
least three further `q_S` are nonzero, and `∑ t_T² ≥ 5 · 4/9 > 2`. -/
theorem exists_t_eq_one (t : Fin 10 → ℝ)
    (hval : ∀ T, t T = -1 ∨ t T = -1 / 3 ∨ t T = 1 / 3 ∨ t T = 1 ∨
      t T = Real.sqrt 5 / 3 ∨ t T = -(Real.sqrt 5 / 3))
    (hsq : ∑ T, t T ^ 2 = 2) (hfr : ∀ T, ∑ S, (gram3 T S : ℝ) * t S = 6 * t T) :
    ∃ T, t T = -1 ∨ t T = 1 := by
  by_contra! hno
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpart : ∀ T, ∃ r q : ℚ, r * q = 0 ∧ (r = 0 ∨ r = 1 / 3 ∨ r = -1 / 3) ∧
      (q = 0 ∨ q = 1 / 3 ∨ q = -1 / 3) ∧ t T = r + q * Real.sqrt 5 := by
    intro T
    rcases hval T with h | h | h | h | h | h
    · exact absurd h (hno T).1
    · exact ⟨-1 / 3, 0, by norm_num, by norm_num, by norm_num, by rw [h]; push_cast; ring⟩
    · exact ⟨1 / 3, 0, by norm_num, by norm_num, by norm_num, by rw [h]; push_cast; ring⟩
    · exact absurd h (hno T).2
    · exact ⟨0, 1 / 3, by norm_num, by norm_num, by norm_num, by rw [h]; push_cast; ring⟩
    · exact ⟨0, -1 / 3, by norm_num, by norm_num, by norm_num, by rw [h]; push_cast; ring⟩
  choose r q hrq hr hq ht using hpart
  -- the `√5`-part of the frame relations
  have hfq : ∀ T, ∑ S, (gram3 T S : ℚ) * q S = 6 * q T := by
    intro T
    have h := hfr T
    simp only [ht] at h
    have hs : ∑ S, (gram3 T S : ℝ) * ((r S : ℝ) + q S * Real.sqrt 5) =
        ∑ S, (gram3 T S : ℝ) * r S + (∑ S, (gram3 T S : ℝ) * q S) * Real.sqrt 5 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    have e : (((∑ S, (gram3 T S : ℚ) * r S - 6 * r T : ℚ)) : ℝ) +
        ((∑ S, (gram3 T S : ℚ) * q S - 6 * q T : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
      push_cast
      linear_combination h - hs
    exact sub_eq_zero.mp (eq_zero_of_add_mul_sqrt5 e)
  have hs5 : 0 < Real.sqrt 5 := by positivity
  -- `t_T² = 1/9 + 4 q_T²`
  have he : ∀ T, t T ^ 2 = 1 / 9 + 4 * (q T : ℝ) ^ 2 := by
    intro T
    have h0 : t T ≠ 0 := by
      rcases hval T with h | h | h | h | h | h <;> rw [h] <;> norm_num
    rw [ht T] at h0 ⊢
    have hrqT := hrq T
    rcases hr T with h1 | h1 | h1 <;> rcases hq T with h2 | h2 | h2 <;>
      simp only [h1, h2] at h0 hrqT ⊢ <;> push_cast at h0 hrqT ⊢ <;> simp at h0 <;> nlinarith [h5]
  have hq2 : ∑ T, (q T : ℝ) ^ 2 = 2 / 9 := by
    have : ∑ T, t T ^ 2 = ∑ _T : Fin 10, (1 / 9 : ℝ) + 4 * ∑ T, (q T : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun T _ => he T
    rw [hsq] at this
    simp at this
    linarith
  obtain ⟨T, hT⟩ : ∃ T, q T ≠ 0 := by
    by_contra! h
    simp [h] at hq2
    norm_num at hq2
  have habs : ∀ S, |q S| = 3 * q S ^ 2 := by
    intro S
    rcases hq S with h | h | h <;> rw [h] <;> norm_num [abs_of_neg]
  have hrel : ∑ S ∈ Finset.univ.erase T, (gram3 T S : ℚ) * q S = 3 * q T := by
    have h := hfq T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T), gram3_self] at h
    push_cast at h
    linarith
  have hbound : 1 ≤ ∑ S ∈ Finset.univ.erase T, |q S| := by
    have h1 : |3 * q T| = 1 := by
      rcases hq T with h | h | h
      · exact absurd h hT
      all_goals rw [h]; norm_num [abs_of_neg]
    rw [← h1, ← hrel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [abs_mul, abs_gram3 T S (Finset.ne_of_mem_erase hS), one_mul]
  have hqT : q T ^ 2 = 1 / 9 := by
    rcases hq T with h | h | h
    · exact absurd h hT
    all_goals rw [h]; norm_num
  have hsum : (4 : ℚ) / 9 ≤ ∑ S, q S ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T), hqT]
    have : ∑ S ∈ Finset.univ.erase T, |q S| = 3 * ∑ S ∈ Finset.univ.erase T, q S ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => habs S
    linarith
  have hq2' : ∑ T, q T ^ 2 = (2 / 9 : ℚ) := by
    have : ((∑ T, q T ^ 2 : ℚ) : ℝ) = ((2 / 9 : ℚ) : ℝ) := by push_cast; exact hq2
    exact_mod_cast this
  linarith


/-! ### Reflections and the orbit of the first two frame vectors -/

/-- The reflection with unit root `x` and eigenvalue `ζ` on `x`, in coordinates. -/
noncomputable def crefl (ζ : ℂ) (x z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  z + ((ζ - 1) * cinner x z) • x + ((conj ζ - 1) * cinner (cJ x) z) • cJ x

/-- `θ = ω - ω² = 1 + 2ω = i√3`. -/
noncomputable def θ : ℂ := 1 + 2 * ω

/-- The root `b = (θ/3)(1, 1, 1, 0)`. -/
noncomputable def bvec : Fin 4 → ℂ := (θ / 3) • ![1, 1, 1, 0]

/-- The reflections `r_a`, `r_b`, `r_b⁻¹` in coordinates, `a = (1, 0, 0, 0)`. -/
noncomputable def ra : (Fin 4 → ℂ) → Fin 4 → ℂ := crefl ω ![1, 0, 0, 0]
noncomputable def rb : (Fin 4 → ℂ) → Fin 4 → ℂ := crefl ω bvec
noncomputable def rbi : (Fin 4 → ℂ) → Fin 4 → ℂ := crefl (conj ω) bvec

theorem conj_θ : conj θ = -θ := by
  simp only [θ, map_add, map_mul, map_one, map_ofNat, conj_ω]; ring

theorem θ_sq : θ ^ 2 = -3 := by simp only [θ]; linear_combination 4 * ω_sq

theorem ω_pow_four : ω ^ 4 = ω := by rw [pow_succ, ω_cube, one_mul]

theorem ω_pow_five : ω ^ 5 = ω ^ 2 := by rw [pow_succ, ω_pow_four, sq]

theorem ω_pow_six : ω ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, ω_cube, one_pow]

/-- Simplification of `ω`-polynomials. -/
macro "ω_ring" : tactic =>
  `(tactic| ((try simp) <;> (try ring_nf) <;>
    (try simp only [ω_pow_six, ω_pow_five, ω_pow_four, ω_cube]) <;> (try simp only [ω_sq]) <;>
    (try ring_nf) <;> (try simp)))

theorem ra_apply (z : Fin 4 → ℂ) : ra z = ![ω * z 0, (-1 - ω) * z 1, z 2, z 3] := by
  funext i
  fin_cases i <;> simp [ra, crefl, cinner, cJ, Fin.sum_univ_four, conj_ω, Matrix.vecHead,
    Matrix.vecTail] <;> ω_ring

theorem rb_apply (z : Fin 4 → ℂ) : rb z = z + ((ω - 1) / 3 * (z 0 + z 1 + z 2)) • ![1, 1, 1, 0] +
    ((-2 - ω) / 3 * (z 0 - z 1 - z 3)) • ![1, -1, 0, -1] := by
  funext i
  fin_cases i <;>
    simp [rb, crefl, bvec, cinner, cJ, Fin.sum_univ_four, conj_ω, θ, map_ofNat, map_div₀] <;> ω_ring

theorem rbi_apply (z : Fin 4 → ℂ) : rbi z = z + ((-2 - ω) / 3 * (z 0 + z 1 + z 2)) • ![1, 1, 1, 0] +
    ((ω - 1) / 3 * (z 0 - z 1 - z 3)) • ![1, -1, 0, -1] := by
  funext i
  fin_cases i <;>
    simp [rbi, crefl, bvec, cinner, cJ, Fin.sum_univ_four, conj_ω, θ, map_ofNat, map_div₀] <;> ω_ring

/-- The words in `r_a`, `r_b` carrying `a` to the ten lines. -/
noncomputable def word : Fin 10 → (Fin 4 → ℂ) → Fin 4 → ℂ :=
  ![id, rb, rbi, ra ∘ rb, ra ∘ ra ∘ rb, ra ∘ rbi, ra ∘ ra ∘ rbi, rb ∘ ra ∘ rb,
    ra ∘ ra ∘ rb ∘ ra ∘ rb, ra ∘ rb ∘ ra ∘ rb]

/-- The phases `u_T` with `W_T a = u_T (θ/3) T`. -/
noncomputable def uline : Fin 10 → ℂ := ![-1, 1, -1, -1 - ω, ω, 1 + ω, -ω, -ω, -1, 1 + ω]

/-- The ten further lines of `O₂`, `W_T f = (θ/3) E_T` for `f = (0, 0, 1, 0)`. -/
noncomputable def eline : Fin 10 → Fin 4 → ℂ :=
  ![![0, 0, -θ, 0], ![1 + ω, 1 + ω, -ω, 0], ![ω, ω, -1 - ω, 0], ![-1, -ω, -ω, 0],
    ![-ω, -1, -ω, 0], ![-1 - ω, 1, -1 - ω, 0], ![1, -1 - ω, -1 - ω, 0], ![1 + ω, 0, 1, -1],
    ![-ω, 0, 1, -1], ![-1, 0, 1, -1]]

theorem word_a (T : Fin 10) : word T ![1, 0, 0, 0] = (uline T * (θ / 3)) • line T := by
  fin_cases T <;> funext i <;> fin_cases i <;>
    simp [word, uline, line, ra_apply, rb_apply, rbi_apply, θ] <;> ω_ring

theorem word_f (T : Fin 10) : word T ![0, 0, 1, 0] = (θ / 3) • eline T := by
  fin_cases T <;> funext i <;> fin_cases i <;>
    simp [word, eline, ra_apply, rb_apply, rbi_apply, θ] <;> ω_ring


theorem sq_norm_θ' : ‖θ‖ ^ 2 = 3 := by
  rw [show θ = ω - ω ^ 2 by rw [θ, ω_sq]; ring, sq_norm_θ]

theorem norm_uline (T : Fin 10) : ‖uline T‖ = 1 := by
  fin_cases T <;> simp [uline, norm_ω, norm_one_add_ω, norm_neg_one_sub_ω]

/-- The twenty roots of `O₁` and their unit multiples: `u (θ/3) T` and `u (θ/3) J T` for the ten
lines `T`. -/
noncomputable def o1Set : Set (Fin 4 → ℂ) :=
  {z | ∃ T : Fin 10, ∃ u : ℂ, ‖u‖ = 1 ∧
    (z = (u * (θ / 3)) • line T ∨ z = (u * (θ / 3)) • cJ (line T))}

/-- The forty roots of `O₂` and their unit multiples: those of `O₁` and `u (θ/3) E_T`,
`u (θ/3) J E_T`. -/
noncomputable def o2Set : Set (Fin 4 → ℂ) :=
  o1Set ∪ {z | ∃ T : Fin 10, ∃ u : ℂ, ‖u‖ = 1 ∧
    (z = (u * (θ / 3)) • eline T ∨ z = (u * (θ / 3)) • cJ (eline T))}


theorem sq_norm_θ3 : ‖θ / 3‖ ^ 2 = 1 / 3 := by
  rw [norm_div, div_pow, sq_norm_θ']; norm_num

theorem sq_norm_uθ (T : Fin 10) : ‖uline T * (θ / 3)‖ ^ 2 = 1 / 3 := by
  rw [norm_mul, mul_pow, norm_uline, one_pow, one_mul, sq_norm_θ3]

theorem conj_θ3 : conj (θ / 3) = -(θ / 3) := by
  rw [map_div₀, conj_θ, map_ofNat, neg_div]

end Witting

end SymplecticReflectionGroup
