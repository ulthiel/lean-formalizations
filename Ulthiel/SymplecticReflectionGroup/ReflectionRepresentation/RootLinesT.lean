/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.RootStabilizers
import Mathlib.Tactic.NormNum.Prime

/-!
# The root lines of the system `T` orthogonal to a frame vector

The binary icosahedral group, in the form `I'`, enters the system `T` [Coh80, Table II]: the real
coordinates of its elements give vectors of `T`, and up to multiples the vectors of `T` orthogonal
to the first frame vector come from the pure elements. We list the pure elements
(`SymplecticReflectionGroup.IsIco.exists_cycQ`) and obtain representatives of the `15` root lines of
`T` orthogonal to the first frame vector (`SymplecticReflectionGroup.isRepSystem_pureRep`).

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Coordinates of the elements of the binary icosahedral group -/

/-- The squared real part of an element of `I'`. -/
theorem IsIco.isGAngle_re {x : ℍ} (hx : IsIco x) : IsGAngle (x.re ^ 2) := by
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx
  have hre : (((MulAut.conj sju).toMonoidHom q : ℍˣ) : ℍ).re = (q : ℍ).re := by
    rw [val_conj_sju, conj_qsj]
  rw [hre]
  have hq' : q ∈ cohenI := hq
  have hq'' := hq'
  rw [← map_cohenIK] at hq''
  obtain ⟨x, hx, rfl⟩ := hq''
  have hgx : ιU (gU x) ∈ cohenI := by rw [← map_cohenIK]; exact ⟨_, gU_mem_cohenIK hx, rfl⟩
  have hn : Quaternion.normSq (ιU x : ℍ) = 1 := normSq_of_finite hq'
  set B : GoldenField := 2 * (x : ℍ[GoldenField]).re
  have hB : ιK B = 2 * (ιU x : ℍ).re := by simp [B, ιU]
  have hB' : ιK (Star.star B) = 2 * (ιU (gU x) : ℍ).re := by simp [B, ιU, gU, galTw]
  have hint : IsIntegral ℤ B := isIntegral_of_ιK (by
    rw [hB]; exact isIntegral_two_re_of_mem_cohenI hq')
  have h1 : ιK B ^ 2 ≤ 4 := by rw [hB]; nlinarith [re_sq_le_one hn]
  have h2 : ιK (Star.star B) ^ 2 ≤ 4 := by rw [hB']; nlinarith [re_sq_le_one (normSq_of_finite hgx)]
  have h5 := sqrt5_sq
  have key := golden_trace_cases hint h1 h2
  rw [hB] at key
  generalize (ιU x : ℍ).re = r at key
  rcases key with h | h | h | h | h | h | h
  · left; nlinarith
  · right; left; nlinarith
  · right; left; nlinarith
  · right; right; right; right; nlinarith
  · right; right; right; right; nlinarith
  · have : (4 * r - 1 - Real.sqrt 5) * (4 * r - 1 + Real.sqrt 5) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · right; right; right; left
      have : r = (1 + Real.sqrt 5) / 4 := by linarith
      rw [this]; nlinarith
    · right; right; left
      have : r = (1 - Real.sqrt 5) / 4 := by linarith
      rw [this]; nlinarith
  · have : (4 * r + 1 - Real.sqrt 5) * (4 * r + 1 + Real.sqrt 5) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · right; right; left
      have : r = (-1 + Real.sqrt 5) / 4 := by linarith
      rw [this]; nlinarith
    · right; right; right; left
      have : r = (-1 - Real.sqrt 5) / 4 := by linarith
      rw [this]; nlinarith

theorem IsIco.isGAngle_imI {x : ℍ} (hx : IsIco x) : IsGAngle (x.imI ^ 2) := by
  have := (IsIco.mul (isIco_qbasis 1) hx).isGAngle_re
  simpa [qbasis, qI] using this

theorem IsIco.isGAngle_imJ {x : ℍ} (hx : IsIco x) : IsGAngle (x.imJ ^ 2) := by
  have := (IsIco.mul (isIco_qbasis 2) hx).isGAngle_re
  simpa [qbasis, qJ] using this

theorem IsIco.isGAngle_imK {x : ℍ} (hx : IsIco x) : IsGAngle (x.imK ^ 2) := by
  have := (IsIco.mul (isIco_qbasis 3) hx).isGAngle_re
  simpa [qbasis, qK] using this

/-! ### The pure elements -/

/-- The pure quaternion with the coordinates `x, y, z`, moved cyclically by `p` places. -/
def cycQ (p : Fin 3) (x y z : ℝ) : ℍ := ![⟨0, x, y, z⟩, ⟨0, z, x, y⟩, ⟨0, y, z, x⟩] p

theorem isIco_omega : IsIco ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
  have := (isIco_conj ωu_mem_cohenI).neg
  rw [show (ωu : ℍ) = qω from rfl, conj_qsj] at this
  convert this using 1; ext <;> simp [qω]; norm_num

theorem isIco_rotate {x y z : ℝ} (h : IsIco ⟨0, x, y, z⟩) : IsIco ⟨0, z, x, y⟩ := by
  have := (isIco_omega.mul h).mul isIco_omega.star
  convert this using 1; ext <;> simp <;> ring

theorem isIco_cycQ {x y z : ℝ} (h : IsIco ⟨0, x, y, z⟩) (p : Fin 3) : IsIco (cycQ p x y z) := by
  fin_cases p
  · exact h
  · exact isIco_rotate h
  · exact isIco_rotate (isIco_rotate h)

/-- The pure elements of `I'` are closed under changing the signs of the coordinates. -/
theorem isIco_signs {x y z : ℝ} (h : IsIco ⟨0, x, y, z⟩) (a b c : Bool) :
    IsIco ⟨0, sgn a * x, sgn b * y, sgn c * z⟩ := by
  have fi : ∀ {x y z : ℝ}, IsIco ⟨0, x, y, z⟩ → IsIco ⟨0, x, -y, -z⟩ := fun h => by
    have := ((isIco_qbasis 1).mul h).mul (isIco_qbasis 1).star
    convert this using 1; ext <;> simp [qbasis, qI]
  have fj : ∀ {x y z : ℝ}, IsIco ⟨0, x, y, z⟩ → IsIco ⟨0, -x, y, -z⟩ := fun h => by
    have := ((isIco_qbasis 2).mul h).mul (isIco_qbasis 2).star
    convert this using 1; ext <;> simp [qbasis, qJ]
  have fn : ∀ {x y z : ℝ}, IsIco ⟨0, x, y, z⟩ → IsIco ⟨0, -x, -y, -z⟩ := fun h => by
    convert h.neg using 1; ext <;> simp
  cases a <;> cases b <;> cases c <;> simp only [sgn, ite_true, one_mul, Bool.false_eq_true,
    ite_false, neg_one_mul]
  · exact fn h
  · simpa using fj (fi h)
  · exact fj h
  · simpa using fn (fi h)
  · exact fi h
  · simpa using fn (fj h)
  · simpa using fn (fj (fi h))
  · exact h

/-- The quaternions `½(±i ± φ j ± φ⁻¹ k)` belong to `I'`. -/
theorem isIco_golden (a b c : Bool) : IsIco ⟨0, sgn a * (1 / 2), sgn b * gh, sgn c * gl⟩ := by
  refine isIco_signs ?_ a b c
  have h0 := isIco_tσ.mul (isIco_qbasis 2)
  have h1 : IsIco ⟨0, -(1 / 2), gh, gl⟩ := by
    convert h0 using 1; ext <;> simp [tσ, qbasis, qJ, gh, gl, gr] <;> ring
  have h2 := isIco_signs h1 false true true
  convert h2 using 1; ext <;> simp [sgn]

theorem isIco_cycQ_one (p : Fin 3) : IsIco (cycQ p 1 0 0) :=
  isIco_cycQ (isIco_qbasis 1) p

theorem isIco_cycQ_golden (p : Fin 3) (b c : Bool) :
    IsIco (cycQ p (1 / 2) (sgn b * gh) (sgn c * gl)) :=
  isIco_cycQ (by have := isIco_golden true b c; simpa [sgn] using this) p

theorem gh_mul_gl : gh * gl = 1 / 4 := by simp only [gh, gl]; nlinarith [sqrt5_sq]

theorem abs_eq_sgn {x c : ℝ} (h : x ^ 2 = c ^ 2) : ∃ b, x = sgn b * c := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨true, by simp [sgn, h]⟩
  · exact ⟨false, by simp [sgn, h]⟩

/-- The square of a number between `0.74` and `0.99` is not the squared cosine of an angle
between axes of the icosahedron. -/
theorem not_isGAngle_of {s t : ℝ} (hs : s = t) (h1 : 0.74 < t) (h2 : t < 0.99)
    (h3 : t ^ 2 ≠ (3 + Real.sqrt 5) / 8 := by nlinarith [sqrt5_sq, sqrt5_lo, sqrt5_hi]) :
    ¬ IsGAngle (s ^ 2) := by
  subst hs
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  have hlow : 0.54 < s ^ 2 := by nlinarith
  rintro (h | h | h | h | h)
  · linarith
  · linarith
  · linarith
  · exact h3 h
  · nlinarith

theorem golden_signs (p : Fin 3) (a b c : Bool) : ∃ p' a' b' c',
    cycQ p (sgn a * (1 / 2)) (sgn b * gh) (sgn c * gl) =
      (sgn a' : ℍ) * cycQ p' (1 / 2) (sgn b' * gh) (sgn c' * gl) := by
  refine ⟨p, a, a == b, a == c, ?_⟩
  cases a <;> cases b <;> cases c <;> fin_cases p <;> ext <;> simp [cycQ, sgn]

/-- **The pure elements of `I'`** are the `30` elements `±i, ±j, ±k` and
`½(±i ± φ j ± φ⁻¹ k)` with cyclically permuted coordinates. -/
theorem IsIco.exists_cycQ {h : ℍ} (hh : IsIco h) (h0 : h.re = 0) :
    (∃ p a, h = (sgn a : ℍ) * cycQ p 1 0 0) ∨
      ∃ p a b c, h = (sgn a : ℍ) * cycQ p (1 / 2) (sgn b * gh) (sgn c * gl) := by
  have hn := hh.normSq
  rw [normSq_def', h0] at hn
  have h1 := hh.isGAngle_imI
  have h2 := hh.isGAngle_imJ
  have h3 := hh.isGAngle_imK
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  have h5 := sqrt5_sq
  have s1 : ∀ b, sgn b * sgn b = 1 := sgn_mul_self
  have hg := gh_mul_gl
  have hgh := gh_sq
  have hgl := gl_sq
  obtain ⟨r, x, y, z⟩ := h
  simp only at h0 hn h1 h2 h3
  subst h0
  -- the products with the elements with coordinates `½, φ/2, φ⁻¹/2`
  have prod : ∀ a b c, IsGAngle ((x * (sgn a * (1 / 2)) + y * (sgn b * gh) + z *
      (sgn c * gl)) ^ 2) := by
    intro a b c
    have := (hh.mul (isIco_golden a b c)).isGAngle_re
    simp only [Quaternion.re_mul] at this
    convert this using 1; ring
  have one : ∀ {t : ℝ}, t ^ 2 = 1 → ∃ a, t = sgn a := fun {t} ht => by
    obtain ⟨b, hb⟩ := abs_eq_sgn (c := 1) (by rw [ht, one_pow]); exact ⟨b, by rw [hb, mul_one]⟩
  have half : ∀ {t : ℝ}, t ^ 2 = 1 / 4 → ∃ a, t = sgn a * (1 / 2) := fun {t} ht =>
    abs_eq_sgn (by rw [ht]; norm_num)
  have low : ∀ {t : ℝ}, t ^ 2 = (3 - Real.sqrt 5) / 8 → ∃ a, t = sgn a * gl := fun {t} ht =>
    abs_eq_sgn (by rw [ht, hgl])
  have high : ∀ {t : ℝ}, t ^ 2 = (3 + Real.sqrt 5) / 8 → ∃ a, t = sgn a * gh := fun {t} ht =>
    abs_eq_sgn (by rw [ht, hgh])
  have zero : ∀ {t : ℝ}, t ^ 2 = 0 → t = 0 := fun ht => pow_eq_zero_iff two_ne_zero |>.mp ht
  rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 | h3 | h3 <;>
    try (exfalso; rw [h1, h2, h3] at hn; linarith)
  · obtain ⟨a, rfl⟩ := one h3
    exact Or.inl ⟨2, a, by rw [zero h1, zero h2]; ext <;> simp [cycQ]⟩
  · obtain ⟨a, rfl⟩ := one h2
    exact Or.inl ⟨1, a, by rw [zero h1, zero h3]; ext <;> simp [cycQ]⟩
  · obtain ⟨a, rfl⟩ := half h1
    obtain ⟨b, rfl⟩ := low h2
    obtain ⟨c, rfl⟩ := high h3
    refine absurd (prod a b c) (not_isGAngle_of ?_ (t := 3 / 4) (by norm_num) (by norm_num))
    linear_combination (1 / 4) * s1 a + gh * gl * s1 b + gh * gl * s1 c + 2 * hg
  · obtain ⟨a, rfl⟩ := half h1
    obtain ⟨b, rfl⟩ := high h2
    obtain ⟨c, rfl⟩ := low h3
    exact Or.inr (golden_signs 0 a b c)
  · obtain ⟨a, rfl⟩ := low h1
    obtain ⟨b, rfl⟩ := half h2
    obtain ⟨c, rfl⟩ := high h3
    exact Or.inr (golden_signs 1 b c a)
  · obtain ⟨a, rfl⟩ := low h1
    obtain ⟨b, rfl⟩ := high h2
    obtain ⟨c, rfl⟩ := half h3
    refine absurd (prod a b c) (not_isGAngle_of ?_ (t := (1 + 3 * Real.sqrt 5) / 8)
      (by linarith) (by linarith))
    have e : gl + gh ^ 2 = (1 + 3 * Real.sqrt 5) / 8 := by rw [hgh, gl]; ring
    linear_combination (gl / 2) * s1 a + gh ^ 2 * s1 b + (gl / 2) * s1 c + e
  · obtain ⟨a, rfl⟩ := high h1
    obtain ⟨b, rfl⟩ := half h2
    obtain ⟨c, rfl⟩ := low h3
    refine absurd (prod a b c) (not_isGAngle_of ?_ (t := (5 + Real.sqrt 5) / 8)
      (by linarith) (by linarith))
    have e : gh + gl ^ 2 = (5 + Real.sqrt 5) / 8 := by rw [hgl, gh]; ring
    linear_combination (gh / 2) * s1 a + (gh / 2) * s1 b + gl ^ 2 * s1 c + e
  · obtain ⟨a, rfl⟩ := high h1
    obtain ⟨b, rfl⟩ := low h2
    obtain ⟨c, rfl⟩ := half h3
    exact Or.inr (golden_signs 2 c a b)
  · obtain ⟨a, rfl⟩ := one h1
    exact Or.inl ⟨0, a, by rw [zero h2, zero h3]; ext <;> simp [cycQ]⟩

/-! ### The root lines orthogonal to the first frame vector -/

/-- Representatives `±i, ±j, ±k`, `½(i ± φ j ± φ⁻¹ k)` of the pure elements of `I'` up to sign. -/
noncomputable def pureRep : Fin 3 ⊕ (Fin 3 × Bool × Bool) → ℍ
  | .inl p => cycQ p 1 0 0
  | .inr (p, b, c) => cycQ p (1 / 2) (sgn b * gh) (sgn c * gl)

theorem isIco_pureRep (i) : IsIco (pureRep i) := by
  rcases i with p | ⟨p, b, c⟩
  exacts [isIco_cycQ_one p, isIco_cycQ_golden p b c]

theorem pureRep_re (i) : (pureRep i).re = 0 := by
  rcases i with p | ⟨p, b, c⟩ <;> fin_cases p <;> rfl

/-- Every pure element of `I'` is one of the `15` representatives up to sign. -/
theorem IsIco.exists_pureRep {h : ℍ} (hh : IsIco h) (h0 : h.re = 0) :
    ∃ i a, h = (sgn a : ℍ) * pureRep i := by
  rcases hh.exists_cycQ h0 with ⟨p, a, e⟩ | ⟨p, a, b, c, e⟩
  exacts [⟨.inl p, a, e⟩, ⟨.inr (p, b, c), a, e⟩]

/-- Two real vectors which are quaternionic multiples of each other are real multiples. -/
theorem eq_or_eq_neg_of_rv {x y q : ℍ} (hx : normSq x = 1) (hy : normSq y = 1)
    (h : rv x = fun l => q * rv y l) : x = y ∨ x = -y := by
  have hc : ∀ μ, (qcomp x μ : ℍ) = q * (qcomp y μ : ℍ) := fun μ => congrFun h μ
  have hy' : ∃ μ, qcomp y μ ≠ 0 := by
    by_contra hne
    push Not at hne
    have := sum_normSq_rv y
    simp [rv, hne, hy] at this
  obtain ⟨μ, hμ⟩ := hy'
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, q = (r : ℍ) := by
    refine ⟨qcomp x μ * (qcomp y μ)⁻¹, ?_⟩
    have hne : (qcomp y μ : ℍ) ≠ 0 := coe_ne_zero' hμ
    rw [Quaternion.coe_mul, Quaternion.coe_inv, hc μ, mul_inv_cancel_right₀ hne]
  have hr : ∀ μ, qcomp x μ = r * qcomp y μ := fun μ => by
    have := hc μ; rw [← Quaternion.coe_mul] at this; exact Quaternion.coe_injective this
  have e : x = (r : ℍ) * y := by
    ext
    · simpa [qcomp] using hr 0
    · simpa [qcomp] using hr 1
    · simpa [qcomp] using hr 2
    · simpa [qcomp] using hr 3
  have hr2 : r ^ 2 = 1 := by
    have := congrArg (normSq : ℍ → ℝ) e
    rwa [normSq.map_mul, hx, hy, Quaternion.normSq_coe, mul_one, eq_comm] at this
  rw [pow_two] at hr2
  rcases mul_self_eq_one_iff.mp hr2 with rfl | rfl
  · left; rw [e]; simp
  · right; rw [e]; simp

/-- The `15` representatives are distinct up to sign. -/
theorem pureRep_inj {i j} (h : pureRep i = pureRep j ∨ pureRep i = -pureRep j) : i = j := by
  have h5 := sqrt5_sq
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  have hgh := gh_sq
  have hgl := gl_sq
  have s1 : ∀ b, sgn b ^ 2 = 1 := fun b => by rw [pow_two, sgn_mul_self]
  have hs : (pureRep i).imI ^ 2 = (pureRep j).imI ^ 2 ∧
      (pureRep i).imJ ^ 2 = (pureRep j).imJ ^ 2 := by
    rcases h with h | h <;> rw [h] <;> simp
  have hgh0 : gh ≠ 0 := fun h => by rw [h] at hgh; norm_num at hgh; linarith
  have hgl0 : gl ≠ 0 := fun h => by rw [h] at hgl; norm_num at hgl; linarith
  rcases i with p | ⟨p, b, c⟩ <;> rcases j with p' | ⟨p', b', c'⟩
  · fin_cases p <;> fin_cases p' <;> simp [pureRep, cycQ] at hs ⊢
  · exfalso
    fin_cases p <;> fin_cases p' <;> simp [pureRep, cycQ, mul_pow, s1, hgh, hgl] at hs <;>
      obtain ⟨h1, h2⟩ := hs <;> linarith
  · exfalso
    fin_cases p <;> fin_cases p' <;> simp [pureRep, cycQ, mul_pow, s1, hgh, hgl] at hs <;>
      obtain ⟨h1, h2⟩ := hs <;> linarith
  · have hp : p = p' := by
      fin_cases p <;> fin_cases p' <;> first
        | rfl
        | (exfalso
           simp [pureRep, cycQ, mul_pow, s1, hgh, hgl] at hs
           obtain ⟨h1, h2⟩ := hs
           linarith)
    subst hp
    have h1 : pureRep (.inr (p, b, c)) = pureRep (.inr (p, b', c')) := by
      refine h.resolve_right fun h => ?_
      have := congrArg QuaternionAlgebra.imI h
      have := congrArg QuaternionAlgebra.imJ h
      have := congrArg QuaternionAlgebra.imK h
      fin_cases p <;> simp [pureRep, cycQ] at * <;> linarith
    have h2 : sgn b * gh = sgn b' * gh ∧ sgn c * gl = sgn c' * gl := by
      have e1 := congrArg QuaternionAlgebra.imI h1
      have e2 := congrArg QuaternionAlgebra.imJ h1
      have e3 := congrArg QuaternionAlgebra.imK h1
      fin_cases p
      exacts [⟨e2, e3⟩, ⟨e3, e1⟩, ⟨e1, e2⟩]
    rw [sgn_inj' (mul_right_cancel₀ hgh0 h2.1), sgn_inj' (mul_right_cancel₀ hgl0 h2.2)]

/-- The vectors `rv (pureRep i)` represent the lines of `T` orthogonal to the first frame vector,
each once. -/
theorem isRepSystem_pureRep :
    IsRepSystem (fun i => rv (pureRep i))
      {w ∈ tSet | ∀ a ∈ ({cbasis 0} : Set (Fin 4 → ℍ)), cinner a w = 0} := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun w hw => ?_, fun i j q hq => ?_⟩
  · obtain ⟨u, hu, e⟩ := isIco_pureRep i
    rw [← e]; exact rv_mem_tSet hu
  · rintro _ rfl
    rw [cinner_cbasis_left]
    change (((pureRep i).re : ℝ) : ℍ) = 0
    rw [pureRep_re, Quaternion.coe_zero]
  · obtain ⟨⟨q, hq, h, hh, e⟩, hw0⟩ := hw
    have h0 := hw0 _ rfl
    rw [cinner_cbasis_left] at h0
    have hq0 : q ≠ 0 := fun h => by rw [h, _root_.map_zero] at hq; exact zero_ne_one hq
    have hhn : (h : ℍ) ≠ 0 := h.ne_zero
    rcases e with rfl | rfl | rfl
    · have hre : (h : ℍ).re = 0 := by
        have := (mul_eq_zero.mp h0).resolve_left hq0
        exact Quaternion.coe_injective (by rw [Quaternion.coe_zero]; exact this)
      obtain ⟨i, a, e⟩ := IsIco.exists_pureRep ⟨h, hh, rfl⟩ hre
      refine ⟨i, q * (sgn a : ℍ), mul_ne_zero hq0 (coe_ne_zero' (sgn_ne_zero a)),
          funext fun l => ?_⟩
      simp only [lsmul, rv, e, mul_assoc]
      congr 1
      rw [← Quaternion.coe_mul]
      congr 1
      fin_cases l <;> simp [qcomp]
    · exact absurd h0 (mul_ne_zero hq0 (mul_ne_zero (coe_ne_zero' (by norm_num))
        (mul_ne_zero one_ne_zero hhn)))
    · exact absurd h0 (mul_ne_zero hq0 (mul_ne_zero (coe_ne_zero' (by norm_num))
        (mul_ne_zero (star_ne_zero.mpr one_ne_zero) hhn)))
  · exact pureRep_inj (eq_or_eq_neg_of_rv (isIco_pureRep i).normSq (isIco_pureRep j).normSq hq)

end SymplecticReflectionGroup
