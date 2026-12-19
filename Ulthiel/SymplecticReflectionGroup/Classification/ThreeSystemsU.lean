/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ThreeSystemsPrimitive

/-!
# Primitive groups whose roots form a `3`-system: the systems `S` and `U`

Let `G` be a primitive symplectic reflection group with `dim_ℂ V > 4` whose roots `R` form a
quaternionic `3`-system. By `SymplecticReflectionGroup.exists_isSConfig`, `R` contains the
system `S` of `36` lines, with an orthonormal frame `f₁, …, f₄` in `R` and the `32` sign changes
of the four types `SymplecticReflectionGroup.sType`. Let `W` be the quaternionic span of the
`fᵢ`. This file shows that either `V = W` and `R = S`, or `V = W ⊕ ℍh` for a vector `h ⊥ W`
with `2h ∈ R`, and `R` is a system of `165` lines: the `36` lines of `S`, the line of `2h`, and
`128` lines of roots with three nonzero coordinates
(`SymplecticReflectionGroup.roots_eq_S_or_U`). These are the systems `S` (`n = 4`) and `U`
(`n = 5`) of [Coh80, Table II]. Cohen obtains them from the classification of the primitive
complex reflection groups ([Coh80, Proposition 4.1, Theorem 4.2]); the argument here is our own
and works with the roots directly.

Used for the case of angles in `{0, 1/4, 1}` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`).

## Coordinates

Write `y = ∑ zᵢ fᵢ + y⊥` with `zᵢ = ⟨fᵢ, y⟩` and `y⊥ ⊥ W`. For a root `y ∉ W`, every `|zᵢ|²` is
`0` or `1/4`, since `|zᵢ|² = 1` would put `y` on the line of `fᵢ`. One nonzero coordinate gives
the value `1/16` on a line of `S`; two give `A = ±B` for two types, which the types do not allow;
four give `y⊥ = 0` by Bessel's identity. So `y` has no or exactly three nonzero coordinates
(`SymplecticReflectionGroup.coord_cases`).

## The vector `h`

If `y` has three nonzero coordinates, the reflections in `f₁, …, f₄` give `y' = -∑ zᵢ fᵢ + y⊥`
with `⟨y, y'⟩ = -1/2`, and `r_y y' = 2 y⊥` (`SymplecticReflectionGroup.two_perp_mem`). Put
`a = 2 y⊥`. The orthogonal part of a root has squared norm `0`, `1/4` or `1`. A root `b ⊥ W`
has `⟨y, b⟩ = ⟨a, b⟩/2`, so it lies on the line of `a` or is orthogonal to `a`. A root `b` with
three nonzero coordinates and `b⊥ ⊥ a` would give roots `r_{y_ε} b` with
`‖(r_{y_ε} b)⊥‖² = 1/4 + |⟨y_ε, b⟩|²` for the sign changes `y_ε` of `y`, so `⟨y_ε, b⟩ = 0` for
all of them, which is impossible; otherwise `b⊥ ∈ ℍa`. Hence every root lies in `W ⊕ ℍa` or is
orthogonal to it (`SymplecticReflectionGroup.mem_or_orth`), and for a primitive group
`V = W ⊕ ℍa` (`SymplecticReflectionGroup.forall_eq_of_roots`).

## The sixteen classes

For a root with three nonzero coordinates and a type of `S`, the four values `|⟨m, y⟩|²` over the
sign classes of lines `m` of this type lie in `{0, 1/4}` and sum to `3/4`, so one of them is `0`
(`SymplecticReflectionGroup.three_signs`). For the first two types this gives two linear
relations, which determine the coordinates from the first nonzero one
(`SymplecticReflectionGroup.elim`). Up to a unit and sign changes, the coordinates are one of
sixteen vectors `SymplecticReflectionGroup.uD` (`SymplecticReflectionGroup.shape_uD`). Fifteen
reflections in lines of `S` connect the sixteen classes (`SymplecticReflectionGroup.uD_mem`), so
after normalizing `h` all of them, shifted by `h`, lie in `R`. Comparing an arbitrary root with
three nonzero coordinates with the root of its class shows that its component along `h` is `±h`
(`SymplecticReflectionGroup.classify`).

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure Submodule UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

/-! ### Sign patterns -/

theorem normSq_add_add_normSq_sub (A B : ℍ) :
    normSq (A + B) + normSq (A - B) = 2 * (normSq A + normSq B) := by
  simp only [normSq_def', Quaternion.re_add, Quaternion.re_sub, Quaternion.imI_add,
    Quaternion.imI_sub, Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imK_add,
    Quaternion.imK_sub]
  ring

/-- If `|A + B|²` and `|A - B|²` lie in `{0, 1/4}` and `|A|² = |B|² = 1/16`, then `A = ± B`. -/
theorem two_signs {A B : ℍ} (hA : normSq A = 1 / 16) (hB : normSq B = 1 / 16)
    (h1 : normSq (A + B) = 0 ∨ normSq (A + B) = 1 / 4)
    (h2 : normSq (A - B) = 0 ∨ normSq (A - B) = 1 / 4) : A = B ∨ A = -B := by
  have hs := normSq_add_add_normSq_sub A B
  rw [hA, hB] at hs
  rcases h1 with h1 | h1
  · exact Or.inr (eq_neg_of_add_eq_zero_left (normSq_eq_zero.mp h1))
  · rcases h2 with h2 | h2
    · exact Or.inl (sub_eq_zero.mp (normSq_eq_zero.mp h2))
    · rw [h1, h2] at hs; norm_num at hs

/-- If the four values `|A ± B ± C|²` lie in `{0, 1/4}` and `|A|² = |B|² = |C|² = 1/16`, then
one of them is `0`. -/
theorem three_signs {A B C : ℍ} (hA : normSq A = 1 / 16) (hB : normSq B = 1 / 16)
    (hC : normSq C = 1 / 16)
    (h : ∀ e₂ e₃ : ℍ, (e₂ = 1 ∨ e₂ = -1) → (e₃ = 1 ∨ e₃ = -1) →
      normSq (A + e₂ * B + e₃ * C) = 0 ∨ normSq (A + e₂ * B + e₃ * C) = 1 / 4) :
    ∃ e₂ e₃ : ℍ, (e₂ = 1 ∨ e₂ = -1) ∧ (e₃ = 1 ∨ e₃ = -1) ∧ A + e₂ * B + e₃ * C = 0 := by
  have s : normSq (A + B + C) + normSq (A + B - C) + normSq (A - B + C) +
      normSq (A - B - C) = 4 * (normSq A + normSq B + normSq C) := by
    simp only [normSq_def', Quaternion.re_add, Quaternion.re_sub, Quaternion.imI_add,
      Quaternion.imI_sub, Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imK_add,
      Quaternion.imK_sub]
    ring
  rw [hA, hB, hC] at s
  have h1 := h 1 1 (Or.inl rfl) (Or.inl rfl)
  have h2 := h 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have h3 := h (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have h4 := h (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2 h3 h4
  rcases h1 with h1 | h1
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simpa using normSq_eq_zero.mp h1⟩
  rcases h2 with h2 | h2
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by simpa [← sub_eq_add_neg] using normSq_eq_zero.mp h2⟩
  rcases h3 with h3 | h3
  · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simpa [← sub_eq_add_neg] using normSq_eq_zero.mp h3⟩
  rcases h4 with h4 | h4
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl,
      by simpa [← sub_eq_add_neg] using normSq_eq_zero.mp h4⟩
  rw [h1, h2, h3, h4] at s
  norm_num at s

/-! ### Elimination -/

/-- A homogeneous `2 × 2` system over `ℍ` with nonzero "determinant" has only the trivial
solution. -/
theorem solve_two {A1 A1' A2 B1 B2 w1 w2 : ℍ} (hA : A1 * A1' = 1)
    (hM : B2 - A2 * A1' * B1 ≠ 0) (h1 : w1 * A1 + w2 * A2 = 0) (h2 : w1 * B1 + w2 * B2 = 0) :
    w1 = 0 ∧ w2 = 0 := by
  have e1 : w1 = -(w2 * A2 * A1') := by
    have := congrArg (· * A1') h1
    simp only [add_mul, zero_mul, mul_assoc, hA, mul_one] at this
    rw [eq_neg_iff_add_eq_zero, mul_assoc]; exact this
  rw [e1] at h2
  have e2 : w2 * (B2 - A2 * A1' * B1) = 0 := by rw [← h2]; noncomm_ring
  have hw2 := (mul_eq_zero.mp e2).resolve_right hM
  refine ⟨?_, hw2⟩
  rw [e1, hw2]; simp

/-- The signs of the second type in the sixteen classes. -/
def sg2 : Fin 4 → ℍ := ![1, 1, -1, -1]
def sg3 : Fin 4 → ℍ := ![1, -1, 1, -1]

/-- **Elimination.** Three quaternions `a₀, a₁, a₂` of norm `1/2`, satisfying two linear
relations with coefficients `s`, are determined by `a₀` once the relations are known for four
solutions `D t`. -/
theorem elim {a0 b1 b2 : ℍ} {s0 s1 : Fin 3 → ℍ} {D : Fin 4 → Fin 3 → ℍ} (t : Fin 4)
    (ha0 : normSq a0 = 1 / 4) (hs : normSq (s0 1) = 1 / 4) (hDn : normSq (D t 0) = 1 / 4)
    (hD0 : D t 0 * star (s0 0) + D t 1 * star (s0 1) + D t 2 * star (s0 2) = 0)
    (hD1 : D t 0 * star (s1 0) + D t 1 * (sg2 t * star (s1 1)) +
      D t 2 * (sg3 t * star (s1 2)) = 0)
    (hM : sg3 t * star (s1 2) - star (s0 2) * (4 * s0 1) * (sg2 t * star (s1 1)) ≠ 0)
    (h0 : a0 * star (s0 0) + b1 * star (s0 1) + b2 * star (s0 2) = 0)
    (h1 : a0 * star (s1 0) + b1 * (sg2 t * star (s1 1)) + b2 * (sg3 t * star (s1 2)) = 0) :
    ∃ u : ℍ, normSq u = 1 ∧ a0 = u * D t 0 ∧ b1 = u * D t 1 ∧ b2 = u * D t 2 := by
  set u := a0 * (4 * star (D t 0))
  have hu0 : u * D t 0 = a0 := by
    rw [mul_assoc, mul_assoc, Quaternion.star_mul_self, hDn]
    rw [show (4 : ℍ) * (((1 / 4 : ℝ)) : ℍ) = 1 by
      rw [show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num, mul_one]
  have hA : star (s0 1) * (4 * s0 1) = 1 := by
    rw [show star (s0 1) * (4 * s0 1) = 4 * (star (s0 1) * s0 1) by
      rw [← mul_assoc, ← mul_assoc, (Commute.ofNat_right (star (s0 1)) 4).eq]]
    rw [Quaternion.star_mul_self, hs]
    rw [show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num
  obtain ⟨w1, w2⟩ := solve_two (w1 := b1 - u * D t 1) (w2 := b2 - u * D t 2) hA hM
    (by
      have := congrArg (u * ·) hD0
      simp only [mul_add, mul_zero, ← mul_assoc, hu0] at this
      rw [← sub_eq_zero.mpr (h0.trans this.symm)]; noncomm_ring)
    (by
      have := congrArg (u * ·) hD1
      simp only [mul_add, mul_zero, ← mul_assoc, hu0] at this
      rw [← sub_eq_zero.mpr (h1.trans this.symm)]; noncomm_ring)
  refine ⟨u, ?_, hu0.symm, sub_eq_zero.mp w1, sub_eq_zero.mp w2⟩
  have h4 : normSq (4 : ℍ) = 16 := by
    rw [show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, Quaternion.normSq_coe]; norm_num
  simp only [u, map_mul, Quaternion.normSq_star, ha0, hDn, h4]
  norm_num

/-- A unit quaternion `d` with `|3/4 + d/4|² ∈ {0, 1/4, 1}` is `±1`. -/
theorem eq_one_or_neg_one {d : ℍ} (hd : normSq d = 1)
    (h : normSq (((3 / 4 : ℝ) : ℍ) + d * ((1 / 4 : ℝ) : ℍ)) = 0 ∨
      normSq (((3 / 4 : ℝ) : ℍ) + d * ((1 / 4 : ℝ) : ℍ)) = 1 / 4 ∨
      normSq (((3 / 4 : ℝ) : ℍ) + d * ((1 / 4 : ℝ) : ℍ)) = 1) : d = 1 ∨ d = -1 := by
  rw [normSq_def'] at hd
  simp only [Quaternion.mul_coe_eq_smul, normSq_def', Quaternion.re_add, Quaternion.re_coe,
    Quaternion.re_smul, Quaternion.imI_add, Quaternion.imI_coe, Quaternion.imI_smul,
    Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_smul, Quaternion.imK_add,
    Quaternion.imK_coe, Quaternion.imK_smul, zero_add, smul_eq_mul] at h
  have hr : d.re = 1 ∨ d.re = -1 := by
    rcases h with h | h | h
    · nlinarith [sq_nonneg d.imI, sq_nonneg d.imJ, sq_nonneg d.imK, sq_nonneg (d.re + 1)]
    · right; nlinarith
    · left; nlinarith
  have him : d.imI = 0 ∧ d.imJ = 0 ∧ d.imK = 0 := by
    have : d.imI ^ 2 + d.imJ ^ 2 + d.imK ^ 2 = 0 := by
      rcases hr with hr | hr <;> rw [hr] at hd <;> nlinarith
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg d.imI, sq_nonneg d.imJ, sq_nonneg d.imK]
  rcases hr with hr | hr
  · left; ext <;> simp [hr, him]
  · right; ext <;> simp [hr, him]

/-! ### Coordinates with respect to an orthonormal quadruple -/

section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- The coordinates `⟨f i, y⟩` of `y` with respect to `f`. -/
noncomputable def coord (J : QuaternionicStructure V) (f : Fin 4 → V) (y : V) : Fin 4 → ℍ :=
  fun i => J.qinner (f i) y

theorem qinner_comb_left (f : Fin 4 → V) (w : Fin 4 → ℍ) (y : V) :
    J.qinner (comb J f w) y = coord J f y 0 * star (w 0) + coord J f y 1 * star (w 1) +
      coord J f y 2 * star (w 2) + coord J f y 3 * star (w 3) := by
  simp only [comb, qinner_add_left, qinner_qsmul_left, coord]

variable {f : Fin 4 → V} (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

theorem coord_comb' (w : Fin 4 → ℍ) : coord J f (comb J f w) = w := by
  funext i; exact qinner_orth_comb hf i w

theorem qinner_perp (y : V) (i : Fin 4) :
    J.qinner (f i) (y - comb J f (coord J f y)) = 0 := by
  rw [qinner_sub_right, qinner_orth_comb hf]; simp [coord]

theorem qinner_comb_perp (y : V) (w : Fin 4 → ℍ) :
    J.qinner (comb J f w) (y - comb J f (coord J f y)) = 0 := by
  rw [qinner_comb_left]; simp [coord, qinner_perp hf]

/-- Bessel's identity. -/
theorem norm_perp_sq (y : V) :
    ‖y - comb J f (coord J f y)‖ ^ 2 = ‖y‖ ^ 2 - (normSq (coord J f y 0) +
      normSq (coord J f y 1) + normSq (coord J f y 2) + normSq (coord J f y 3)) := by
  set z := coord J f y
  have e : J.qinner (y - comb J f z) (y - comb J f z) =
      J.qinner y y - J.qinner (comb J f z) y := by
    conv_lhs => rw [qinner_sub_right]
    rw [J.qinner_comm (comb J f z), qinner_comb_perp hf, star_zero, sub_zero, qinner_sub_left]
  rw [qinner_self, qinner_self, qinner_comb_left] at e
  have := congrArg (·.re) e
  simp only [Quaternion.re_coe, Quaternion.re_sub, Quaternion.re_add, z, Quaternion.self_mul_star]
    at this
  linarith

/-- The component of `y` orthogonal to the `f i`. -/
noncomputable def perp (J : QuaternionicStructure V) (f : Fin 4 → V) (y : V) : V :=
  y - comb J f (coord J f y)

omit hf in
theorem eq_comb_add_perp (y : V) : y = comb J f (coord J f y) + perp J f y := by
  rw [perp]; abel

omit hf in
theorem comb_neg (w : Fin 4 → ℍ) : comb J f (fun i => -w i) = -comb J f w := by
  simp only [comb, neg_qsmul]; abel

include hf

theorem qinner_f_perp (y : V) (i : Fin 4) : J.qinner (f i) (perp J f y) = 0 :=
  qinner_perp hf y i

theorem coord_comb_add {p : V} (hp : ∀ i, J.qinner (f i) p = 0) (w : Fin 4 → ℍ) :
    coord J f (comb J f w + p) = w := by
  funext i; rw [coord, qinner_add_right, qinner_orth_comb hf, hp, add_zero]

theorem perp_comb_add {p : V} (hp : ∀ i, J.qinner (f i) p = 0) (w : Fin 4 → ℍ) :
    perp J f (comb J f w + p) = p := by
  rw [perp, coord_comb_add hf hp]; abel

omit hf in
theorem qinner_perp_comb {p : V} (hp : ∀ i, J.qinner (f i) p = 0) (w : Fin 4 → ℍ) :
    J.qinner p (comb J f w) = 0 := by
  rw [J.qinner_comm, qinner_comb_left]; simp [coord, hp]

theorem norm_perp_sq' (y : V) :
    ‖perp J f y‖ ^ 2 = ‖y‖ ^ 2 - (normSq (coord J f y 0) +
      normSq (coord J f y 1) + normSq (coord J f y 2) + normSq (coord J f y 3)) :=
  norm_perp_sq hf y

/-- Sign changes of the coordinates, by the reflections in the `f i`. -/
theorem comb_add_mem_of_signs {R : Set V} (hR : IsThreeSystem J R) (hfR : ∀ i, f i ∈ R)
    {p : V} (hp : ∀ i, J.qinner (f i) p = 0) {z : Fin 4 → ℍ} (hz : comb J f z + p ∈ R)
    (z' : Fin 4 → ℍ) (h : ∀ i, z' i = z i ∨ z' i = -z i) : comb J f z' + p ∈ R := by
  have step : ∀ (w : Fin 4 → ℍ) (i : Fin 4), comb J f w + p ∈ R → ∀ q, (q = w i ∨ q = -w i) →
      comb J f (Function.update w i q) + p ∈ R := by
    intro w i hw q hq
    rcases hq with rfl | rfl
    · rwa [comb_update_eq]
    · have e := qrefl_orth_comb hf i w
      rw [qrefl, qinner_orth_comb hf] at e
      have : qrefl J (f i) (comb J f w + p) = comb J f (Function.update w i (-w i)) + p := by
        rw [← e, qrefl, qinner_add_right, hp, add_zero, qinner_orth_comb hf]; abel
      rw [← this]; exact hR.qrefl_mem _ (hfR i) _ hw
  have e : z' = Function.update (Function.update (Function.update (Function.update z 0 (z' 0))
      1 (z' 1)) 2 (z' 2)) 3 (z' 3) := by
    funext k; fin_cases k <;> simp [Function.update]
  rw [e]
  refine step _ 3 (step _ 2 (step _ 1 (step _ 0 hz _ (h 0)) _ ?_) _ ?_) _ ?_
  · simpa [Function.update] using h 1
  · simpa [Function.update] using h 2
  · simpa [Function.update] using h 3

end Frame

theorem sType_pair (i j : Fin 4) (h : i ≠ j) :
    normSq (star (sType 0 j) * sType 0 i - star (sType 1 j) * sType 1 i) ≠ 0 ∧
      normSq (star (sType 0 j) * sType 0 i + star (sType 1 j) * sType 1 i) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [sType, normSq_def'] <;> norm_num

/-! ### The sixteen classes -/

/-- Evaluate an identity between explicit quaternions componentwise. -/
local macro "qnorm" : tactic =>
  `(tactic| ((try ext) <;> (try simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]) <;> norm_num))

/-- The sixteen classes of roots with three coordinates: `uD l t` has the coordinate `l` equal
to zero. -/
noncomputable def uD : Fin 4 → Fin 4 → Fin 4 → ℍ :=
![
  ![![0, ⟨1/2, 0, 0, 0⟩, ⟨-1/4, -1/4, 1/4, 1/4⟩, ⟨1/4, -1/4, 1/4, 1/4⟩],
    ![0, ⟨0, 0, 1/2, 0⟩, ⟨-1/4, -1/4, -1/4, -1/4⟩, ⟨1/4, 1/4, -1/4, 1/4⟩],
    ![0, ⟨0, 0, 0, 1/2⟩, ⟨1/4, -1/4, -1/4, 1/4⟩, ⟨-1/4, 1/4, 1/4, 1/4⟩],
    ![0, ⟨0, 1/2, 0, 0⟩, ⟨-1/4, 1/4, -1/4, 1/4⟩, ⟨-1/4, -1/4, -1/4, 1/4⟩]],
  ![![⟨0, 0, -1/2, 0⟩, 0, ⟨1/4, -1/4, -1/4, -1/4⟩, ⟨1/4, -1/4, -1/4, 1/4⟩],
    ![⟨0, 1/2, 0, 0⟩, 0, ⟨1/4, -1/4, 1/4, 1/4⟩, ⟨1/4, 1/4, -1/4, -1/4⟩],
    ![⟨-1/2, 0, 0, 0⟩, 0, ⟨-1/4, -1/4, -1/4, 1/4⟩, ⟨1/4, -1/4, 1/4, -1/4⟩],
    ![⟨0, 0, 0, -1/2⟩, 0, ⟨1/4, 1/4, -1/4, 1/4⟩, ⟨1/4, 1/4, 1/4, 1/4⟩]],
  ![![⟨1/4, -1/4, -1/4, 1/4⟩, ⟨-1/4, -1/4, 1/4, -1/4⟩, 0, ⟨0, 0, 1/2, 0⟩],
    ![⟨-1/4, -1/4, -1/4, -1/4⟩, ⟨-1/4, 1/4, 1/4, 1/4⟩, 0, ⟨0, 0, 0, -1/2⟩],
    ![⟨-1/4, 1/4, -1/4, 1/4⟩, ⟨1/4, -1/4, 1/4, 1/4⟩, 0, ⟨-1/2, 0, 0, 0⟩],
    ![⟨1/4, 1/4, -1/4, -1/4⟩, ⟨-1/4, -1/4, -1/4, 1/4⟩, 0, ⟨0, -1/2, 0, 0⟩]],
  ![![⟨-1/4, 1/4, -1/4, -1/4⟩, ⟨1/4, -1/4, 1/4, -1/4⟩, ⟨0, 1/2, 0, 0⟩, 0],
    ![⟨1/4, 1/4, 1/4, -1/4⟩, ⟨-1/4, -1/4, 1/4, 1/4⟩, ⟨-1/2, 0, 0, 0⟩, 0],
    ![⟨-1/4, 1/4, 1/4, 1/4⟩, ⟨-1/4, -1/4, -1/4, -1/4⟩, ⟨0, 0, -1/2, 0⟩, 0],
    ![⟨-1/4, -1/4, 1/4, -1/4⟩, ⟨1/4, -1/4, -1/4, 1/4⟩, ⟨0, 0, 0, -1/2⟩, 0]]]

theorem uD_normSq (l t i : Fin 4) (hi : i ≠ l) : normSq (uD l t i) = 1 / 4 := by
  fin_cases l <;> fin_cases t <;> fin_cases i <;> simp at hi <;>
    simp [uD, normSq_def'] <;> norm_num

theorem uD_zero (l t : Fin 4) : uD l t l = 0 := by
  fin_cases l <;> fin_cases t <;> simp [uD]

/-! ### Connecting the sixteen classes by reflections -/

/-- Fifteen reflections in lines of `S` connecting the sixteen classes: the reflection in the
line with coordinates `eSg e i * sType (eTy e) i` maps class `eSrc e` to a sign change, by
`eEps e`, of class `eDst e`. -/
def eSrc : Fin 15 → Fin 4 × Fin 4 := 
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (3, 2), (3, 2), (3, 2)]
def eDst : Fin 15 → Fin 4 × Fin 4 := 
  ![(3, 2), (2, 1), (1, 2), (3, 1), (2, 2),
    (1, 1), (3, 3), (2, 3), (1, 3), (3, 0),
    (2, 0), (1, 0), (0, 1), (0, 3), (0, 2)]
def eTy : Fin 15 → Fin 4 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 1, 2, 3]
def eSg : Fin 15 → Fin 4 → ℍ :=
  ![![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, 1, 1, -1],
    ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1],
    ![1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
    ![1, 1, -1, 1], ![1, -1, 1, 1], ![1, -1, 1, 1]]
def eEps : Fin 15 → Fin 4 → ℍ :=
  ![![1, -1, -1, 1], ![1, -1, 1, -1], ![1, 1, 1, 1], ![1, -1, 1, 1],
    ![1, 1, 1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, 1, 1],
    ![1, 1, -1, 1], ![1, 1, -1, 1], ![1, -1, 1, 1], ![1, 1, -1, 1],
    ![1, -1, 1, -1], ![1, -1, 1, 1], ![1, -1, 1, 1]]

set_option maxHeartbeats 4000000 in
theorem edge_eq (e : Fin 15) (i : Fin 4) :
    uD (eSrc e).1 (eSrc e).2 i - 2 * (∑ j : Fin 4, uD (eSrc e).1 (eSrc e).2 j *
      star (eSg e j * sType (eTy e) j)) * (eSg e i * sType (eTy e) i) =
      eEps e i * uD (eDst e).1 (eDst e).2 i := by
  fin_cases e <;> fin_cases i <;>
    simp [Fin.sum_univ_four, uD, sType, eSrc, eDst, eTy, eSg, eEps] <;> qnorm

theorem eSg_sign (e : Fin 15) (i : Fin 4) : eSg e i = 1 ∨ eSg e i = -1 := by
  fin_cases e <;> fin_cases i <;> simp [eSg]

theorem eEps_sign (e : Fin 15) (i : Fin 4) : eEps e i = 1 ∨ eEps e i = -1 := by
  fin_cases e <;> fin_cases i <;> simp [eEps]

section Roots

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
variable {f : Fin 4 → V} (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
variable {R : Set V} (hR : IsThreeSystem J R) (hfR : ∀ i, f i ∈ R)
  (hS : ∀ t z', (∀ i, z' i = sType t i ∨ z' i = -sType t i) → comb J f z' ∈ R)

theorem qsmul_comb' (c : ℍ) (w : Fin 4 → ℍ) :
    J.qsmul c (comb J f w) = comb J f (fun i => c * w i) := by
  simp only [comb, qsmul_add, mul_qsmul]

include hf in
theorem perp_qsmul_comb (c : ℍ) (w : Fin 4 → ℍ) :
    J.qsmul c (comb J f w) - comb J f (coord J f (J.qsmul c (comb J f w))) = 0 := by
  rw [qsmul_comb', coord_comb' hf, sub_self]

include hf hR hS in
/-- The value of a root outside the span of `f` on a line of `S`. -/
theorem val_mem {y : V} (hy : y ∈ R) (hp : y - comb J f (coord J f y) ≠ 0) (t : Fin 4)
    (z' : Fin 4 → ℍ) (hz' : ∀ i, z' i = sType t i ∨ z' i = -sType t i) :
    normSq (J.qinner (comb J f z') y) = 0 ∨ normSq (J.qinner (comb J f z') y) = 1 / 4 := by
  rcases hR.angle _ (hS t z' hz') _ hy with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    apply hp
    set c := J.qinner (comb J f z') y
    have e := eq_qsmul_of_normSq (hR.norm_eq _ (hS t z' hz')) (hR.norm_eq _ hy) h
    rw [e]
    exact perp_qsmul_comb hf c z'

include hf hR hfR in
theorem coord_mem {y : V} (hy : y ∈ R) (hp : y - comb J f (coord J f y) ≠ 0) (i : Fin 4) :
    normSq (coord J f y i) = 0 ∨ normSq (coord J f y i) = 1 / 4 := by
  rcases hR.angle _ (hfR i) _ hy with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    apply hp
    change normSq (coord J f y i) = 1 at h
    have hn := norm_perp_sq hf y
    rw [hR.norm_eq _ hy] at hn
    have n0 : 0 ≤ normSq (coord J f y 0) := normSq_nonneg
    have n1 : 0 ≤ normSq (coord J f y 1) := normSq_nonneg
    have n2 : 0 ≤ normSq (coord J f y 2) := normSq_nonneg
    have n3 : 0 ≤ normSq (coord J f y 3) := normSq_nonneg
    have hle : ‖y - comb J f (coord J f y)‖ ^ 2 ≤ 0 := by
      fin_cases i <;> simp at h <;> linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm hle (sq_nonneg _)))

include hf hR hfR hS in
/-- A root outside the span of `f` has zero, three or four coordinates of norm `1/4`, and the
other coordinates zero. -/
theorem coord_cases {y : V} (hy : y ∈ R) (hp : y - comb J f (coord J f y) ≠ 0) :
    (∀ i, coord J f y i = 0) ∨
      ∃ l, coord J f y l = 0 ∧ ∀ i, i ≠ l → normSq (coord J f y i) = 1 / 4 := by
  set z := coord J f y with hzdef
  have hz : ∀ i, normSq (z i) = 0 ∨ normSq (z i) = 1 / 4 := coord_mem hf hR hfR hy hp
  have z0 : ∀ i, normSq (z i) = 0 → z i = 0 := fun i h => normSq_eq_zero.mp h
  have hs : ∀ i, normSq (sType 0 i) = 1 / 4 ∧ normSq (sType 1 i) = 1 / 4 :=
    fun i => ⟨sType_normSq 0 i, sType_normSq 1 i⟩
  -- one nonzero coordinate
  have one : ∀ i, normSq (z i) = 1 / 4 → (∀ m, m ≠ i → z m = 0) → False := by
    intro i hi h0
    have hv := val_mem hf hR hS hy hp 0 (sType 0) (fun _ => Or.inl rfl)
    have zz : ∀ m, z m = if m = i then z i else 0 := fun m => by
      by_cases hm : m = i
      · rw [ite_eq_left hm, hm]
      · rw [ite_eq_right hm, h0 m hm]
    have e : J.qinner (comb J f (sType 0)) y = z i * star (sType 0 i) := by
      rw [qinner_comb_left, ← hzdef, zz 0, zz 1, zz 2, zz 3]
      fin_cases i <;> simp
    rw [e, map_mul, Quaternion.normSq_star, hi, (hs i).1] at hv
    norm_num at hv
  -- two nonzero coordinates
  have two : ∀ i j, i ≠ j → normSq (z i) = 1 / 4 → normSq (z j) = 1 / 4 →
      (∀ m, m ≠ i → m ≠ j → z m = 0) → False := by
    intro i j hij hi hj h0
    have zz : ∀ m, z m = if m = i then z i else if m = j then z j else 0 := fun m => by
      by_cases hm : m = i
      · rw [ite_eq_left hm, hm]
      · by_cases hm' : m = j
        · rw [ite_eq_right hm, ite_eq_left hm', hm']
        · rw [ite_eq_right hm, ite_eq_right hm', h0 m hm hm']
    have key : ∀ t : Fin 4, normSq (sType t i) = 1 / 4 → normSq (sType t j) = 1 / 4 →
        z i * star (sType t i) = z j * star (sType t j) ∨
          z i * star (sType t i) = -(z j * star (sType t j)) := by
      intro t hti htj
      have v1 := val_mem hf hR hS hy hp t (sType t) (fun _ => Or.inl rfl)
      have v2 := val_mem hf hR hS hy hp t (Function.update (sType t) j (-sType t j))
        (fun m => by by_cases hm : m = j <;> simp [hm, Function.update])
      have e1 : J.qinner (comb J f (sType t)) y =
          z i * star (sType t i) + z j * star (sType t j) := by
        rw [qinner_comb_left, ← hzdef, zz 0, zz 1, zz 2, zz 3]
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> abel
      have e2 : J.qinner (comb J f (Function.update (sType t) j (-sType t j))) y =
          z i * star (sType t i) - z j * star (sType t j) := by
        rw [qinner_comb_left, ← hzdef, zz 0, zz 1, zz 2, zz 3]
        fin_cases i <;> fin_cases j <;> simp [Function.update] at hij ⊢ <;> abel
      rw [e1] at v1
      rw [e2] at v2
      refine two_signs ?_ ?_ v1 v2 <;> rw [map_mul, Quaternion.normSq_star] <;>
        simp only [hi, hj, hti, htj] <;> norm_num
    have hzj : z j ≠ 0 := fun h => by rw [h, _root_.map_zero] at hj; norm_num at hj
    have m : ∀ t : Fin 4, normSq (sType t i) = 1 / 4 →
        z i * ((1 / 4 : ℝ) : ℍ) = z i * star (sType t i) * sType t i := by
      intro t ht; rw [mul_assoc, Quaternion.star_mul_self, ht]
    obtain ⟨h1, h2⟩ := sType_pair i j hij
    have m0 := m 0 (hs i).1
    have m1 := m 1 (hs i).2
    set X := star (sType 0 j) * sType 0 i
    set Y := star (sType 1 j) * sType 1 i
    rcases key 0 (hs i).1 (hs j).1 with k0 | k0 <;> rcases key 1 (hs i).2 (hs j).2 with k1 | k1 <;>
      rw [k0] at m0 <;> rw [k1] at m1 <;>
      simp only [neg_mul, mul_assoc] at m0 m1
    · apply h1
      have e : z j * (X - Y) = 0 := by rw [mul_sub, ← m0, ← m1, sub_self]
      rw [(mul_eq_zero.mp e).resolve_left hzj, _root_.map_zero]
    · apply h2
      have e : z j * (X + Y) = 0 := by
        rw [mul_add, ← m0, show z j * Y = -(z i * ((1 / 4 : ℝ) : ℍ)) by rw [m1, neg_neg],
          add_neg_cancel]
      rw [(mul_eq_zero.mp e).resolve_left hzj, _root_.map_zero]
    · apply h2
      have e : z j * (X + Y) = 0 := by
        rw [mul_add, ← m1, show z j * X = -(z i * ((1 / 4 : ℝ) : ℍ)) by rw [m0, neg_neg],
          neg_add_cancel]
      rw [(mul_eq_zero.mp e).resolve_left hzj, _root_.map_zero]
    · apply h1
      have e : z j * (X - Y) = 0 := by
        rw [mul_sub, show z j * X = -(z i * ((1 / 4 : ℝ) : ℍ)) by rw [m0, neg_neg],
          show z j * Y = -(z i * ((1 / 4 : ℝ) : ℍ)) by rw [m1, neg_neg], sub_self]
      rw [(mul_eq_zero.mp e).resolve_left hzj, _root_.map_zero]
  have four : normSq (z 0) = 1 / 4 → normSq (z 1) = 1 / 4 → normSq (z 2) = 1 / 4 →
      normSq (z 3) = 1 / 4 → False := by
    intro a0 a1 a2 a3
    apply hp
    have hn := norm_perp_sq hf y
    rw [hR.norm_eq _ hy, ← hzdef, a0, a1, a2, a3] at hn
    norm_num at hn
    exact hn
  rcases hz 0 with a0 | a0 <;> rcases hz 1 with a1 | a1 <;> rcases hz 2 with a2 | a2 <;>
    rcases hz 3 with a3 | a3
  all_goals first
    | (left; intro i; fin_cases i <;> dsimp only <;> (apply z0; assumption))
    | (exfalso; exact four a0 a1 a2 a3)
    | (right; refine ⟨0, z0 0 a0, fun i hi => ?_⟩; fin_cases i <;> dsimp only at hi ⊢ <;>
        first | exact absurd rfl hi | assumption)
    | (right; refine ⟨1, z0 1 a1, fun i hi => ?_⟩; fin_cases i <;> dsimp only at hi ⊢ <;>
        first | exact absurd rfl hi | assumption)
    | (right; refine ⟨2, z0 2 a2, fun i hi => ?_⟩; fin_cases i <;> dsimp only at hi ⊢ <;>
        first | exact absurd rfl hi | assumption)
    | (right; refine ⟨3, z0 3 a3, fun i hi => ?_⟩; fin_cases i <;> dsimp only at hi ⊢ <;>
        first | exact absurd rfl hi | assumption)
    | (exfalso; refine one _ (by assumption) fun m hm => ?_; fin_cases m <;> dsimp only at hm ⊢ <;>
        first | exact absurd rfl hm | (apply z0; assumption))
    | (exfalso; refine two 0 1 (by decide) a0 a1 fun m hm hm' => ?_; fin_cases m <;>
        dsimp only at hm hm' ⊢ <;>
        first | exact absurd rfl hm | exact absurd rfl hm' | (apply z0; assumption))
    | (exfalso; refine two 0 2 (by decide) a0 a2 fun m hm hm' => ?_; fin_cases m <;>
        dsimp only at hm hm' ⊢ <;>
        first | exact absurd rfl hm | exact absurd rfl hm' | (apply z0; assumption))
    | (exfalso; refine two 0 3 (by decide) a0 a3 fun m hm hm' => ?_; fin_cases m <;>
        dsimp only at hm hm' ⊢ <;>
        first | exact absurd rfl hm | exact absurd rfl hm' | (apply z0; assumption))
    | (exfalso; refine two 1 2 (by decide) a1 a2 fun m hm hm' => ?_; fin_cases m <;>
        dsimp only at hm hm' ⊢ <;>
        first | exact absurd rfl hm | exact absurd rfl hm' | (apply z0; assumption))
    | (exfalso; refine two 1 3 (by decide) a1 a3 fun m hm hm' => ?_; fin_cases m <;>
        dsimp only at hm hm' ⊢ <;>
        first | exact absurd rfl hm | exact absurd rfl hm' | (apply z0; assumption))
    | (exfalso; refine two 2 3 (by decide) a2 a3 fun m hm hm' => ?_; fin_cases m <;>
        dsimp only at hm hm' ⊢ <;>
        first | exact absurd rfl hm | exact absurd rfl hm' | (apply z0; assumption))

theorem sum_normSq_three {z : Fin 4 → ℍ} {l : Fin 4} (hl : z l = 0)
    (h3 : ∀ i, i ≠ l → normSq (z i) = 1 / 4) :
    normSq (z 0) + normSq (z 1) + normSq (z 2) + normSq (z 3) = 3 / 4 := by
  have h : ∀ i, normSq (z i) = if i = l then 0 else 1 / 4 := fun i => by
    by_cases hi : i = l
    · simp [hi, hl]
    · simp [hi, h3 i hi]
  rw [h 0, h 1, h 2, h 3]; fin_cases l <;> simp <;> norm_num

include hf hR hfR hS in
/-- The squared norm of the orthogonal part of a root is `0`, `1/4` or `1`. -/
theorem norm_perp_mem {b : V} (hb : b ∈ R) :
    ‖perp J f b‖ ^ 2 = 0 ∨ ‖perp J f b‖ ^ 2 = 1 / 4 ∨ ‖perp J f b‖ ^ 2 = 1 := by
  by_cases hp : perp J f b = 0
  · left; rw [hp, norm_zero]; norm_num
  rcases coord_cases hf hR hfR hS hb hp with h0 | ⟨l, hl, h3⟩
  · right; right
    rw [norm_perp_sq' hf, hR.norm_eq _ hb]; simp [h0]
  · right; left
    rw [norm_perp_sq' hf, hR.norm_eq _ hb, sum_normSq_three hl h3]; norm_num

include hf hR hfR in
/-- **The orthogonal part of a root with three coordinates.** If `y ∈ R` has exactly three
nonzero coordinates, then twice its orthogonal part lies in `R`. -/
theorem two_perp_mem {y : V} (hy : y ∈ R) {l : Fin 4} (hl : coord J f y l = 0)
    (h3 : ∀ i, i ≠ l → normSq (coord J f y i) = 1 / 4) :
    perp J f y + perp J f y ∈ R ∧ ‖perp J f y‖ ^ 2 = 1 / 4 := by
  set z := coord J f y
  set p := perp J f y
  have hp : ∀ i, J.qinner (f i) p = 0 := qinner_f_perp hf y
  have hs := sum_normSq_three hl h3
  have hpn : ‖p‖ ^ 2 = 1 / 4 := by
    rw [norm_perp_sq' hf, hR.norm_eq _ hy, hs]; norm_num
  have hy' : comb J f z + p ∈ R := by rw [← eq_comb_add_perp]; exact hy
  have hy2 := comb_add_mem_of_signs hf hR hfR hp hy' (fun i => -z i) (fun i => Or.inr rfl)
  have hval : J.qinner (comb J f z + p) (comb J f (fun i => -z i) + p) = ((-1 / 2 : ℝ) : ℍ) := by
    rw [qinner_add_left, qinner_add_right, qinner_add_right, qinner_comb_orth hf,
      qinner_perp_comb hp, J.qinner_comm p (comb J f z), qinner_perp_comb hp, star_zero,
      qinner_self,
      hpn]
    simp only [neg_mul, Quaternion.self_mul_star, zero_add]
    rw [show (-1 / 2 : ℝ) = -(normSq (z 0) + normSq (z 1) + normSq (z 2) + normSq (z 3)) + 1 / 4
      by linarith]
    push_cast; abel
  refine ⟨?_, hpn⟩
  have := hR.qrefl_mem _ hy' _ hy2
  rw [qrefl, hval, comb_neg] at this
  convert this using 1
  rw [show (2 : ℍ) * ((-1 / 2 : ℝ) : ℍ) = -1 by
    rw [show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num]
  simp only [neg_qsmul, one_qsmul]; abel

theorem exists_ne_ne (l m : Fin 4) : ∃ i, i ≠ l ∧ i ≠ m := by
  fin_cases l <;> fin_cases m <;> decide

theorem exists_ne (l : Fin 4) : ∃ i, i ≠ l := by
  fin_cases l <;> decide

include hf hR hfR hS in
/-- **Roots relative to `W ⊕ ℍa`.** Let `y ∈ R` have exactly three nonzero coordinates and let
`a` be twice its orthogonal part. Every `b ∈ R` lies in the span of the `f i` and `a`, or is
orthogonal to it. -/
theorem mem_or_orth {y : V} (hy : y ∈ R) {l : Fin 4} (hl : coord J f y l = 0)
    (h3 : ∀ i, i ≠ l → normSq (coord J f y i) = 1 / 4) {b : V} (hb : b ∈ R) :
    b = comb J f (coord J f b) +
        J.qsmul (J.qinner (perp J f y + perp J f y) b) (perp J f y + perp J f y) ∨
      (coord J f b = 0 ∧ J.qinner (perp J f y + perp J f y) b = 0) := by
  set z := coord J f y
  set p := perp J f y
  set a := p + p
  obtain ⟨haR, hpn⟩ := two_perp_mem hf hR hfR hy hl h3
  have hpf : ∀ i, J.qinner (f i) p = 0 := qinner_f_perp hf y
  have haf : ∀ i, J.qinner (f i) a = 0 := fun i => by rw [qinner_add_right, hpf, add_zero]
  have ha1 : ‖a‖ = 1 := hR.norm_eq _ haR
  have hy' : comb J f z + p ∈ R := by rw [← eq_comb_add_perp]; exact hy
  have hqp : ∀ {q : V}, (∀ i, J.qinner (f i) q = 0) → ∀ v, J.qinner q v = J.qinner q (perp J f v) :=
    fun hq v => by
      conv_lhs => rw [eq_comb_add_perp (J := J) (f := f) v]
      rw [qinner_add_right, qinner_perp_comb hq, zero_add]
  have hab : J.qinner a b = 2 * J.qinner p b := by rw [qinner_add_left, two_mul]
  have hb' : b = comb J f (coord J f b) + (perp J f b) := eq_comb_add_perp b
  by_cases hpb : (perp J f b) = 0
  · left
    rw [hqp haf, hpb, qinner_zero_right, zero_qsmul, add_zero]
    conv_lhs => rw [hb', hpb, add_zero]
  rcases coord_cases hf hR hfR hS hb hpb with h0 | ⟨m, hm, h3b⟩
  · have hx0 : (coord J f b) = 0 := funext h0
    have hcomb : comb J f (coord J f b) = 0 := by rw [hx0]; simp [comb]
    rcases hR.angle a haR b hb with h | h | h
    · exact Or.inr ⟨hx0, normSq_eq_zero.mp h⟩
    · exfalso
      have hyb : J.qinner (comb J f z + p) b = J.qinner p b := by
        rw [qinner_add_left, qinner_comb_left]; simp [h0]
      rcases hR.angle _ hy' b hb with h' | h' | h' <;> rw [hyb] at h' <;>
        rw [hab, normSq_two_mul, h'] at h <;> norm_num at h
    · left
      rw [hcomb, zero_add]
      exact eq_qsmul_of_normSq ha1 (hR.norm_eq _ hb) h
  have hpbn : ‖perp J f b‖ ^ 2 = 1 / 4 := by
    rw [norm_perp_sq' hf, hR.norm_eq _ hb, sum_normSq_three hm h3b]; norm_num
  rcases hR.angle a haR b hb with h | h | h
  · -- the reflection argument
    exfalso
    have hpb0 : J.qinner p (perp J f b) = 0 := by
      have e := normSq_eq_zero.mp h
      rw [hab, hqp hpf] at e
      exact (mul_eq_zero.mp e).resolve_left two_ne_zero_quat
    have key : ∀ z' : Fin 4 → ℍ, (∀ i, z' i = z i ∨ z' i = -z i) →
        J.qinner (comb J f z') b = 0 := by
      intro z' hz'
      have hm' := comb_add_mem_of_signs hf hR hfR hpf hy' z' hz'
      set c := J.qinner (comb J f z' + p) b with hc
      have hc' : c = J.qinner (comb J f z') b := by
        rw [hc, qinner_add_left, hqp hpf, hpb0, add_zero]
      have hr := hR.qrefl_mem _ hm' _ hb
      have hperp_ok : ∀ i, J.qinner (f i) (perp J f b - J.qsmul (2 * c) p) = 0 := fun i => by
        rw [qinner_sub_right, qinner_qsmul_right, hpf, qinner_f_perp hf, mul_zero, sub_zero]
      have hre : qrefl J (comb J f z' + p) b =
          comb J f (fun i => coord J f b i - 2 * c * z' i) + (perp J f b - J.qsmul (2 * c) p) := by
        rw [qrefl, ← hc]
        nth_rewrite 1 [hb']
        simp only [comb, sub_qsmul, mul_qsmul, qsmul_add]; abel
      have hnr := norm_perp_mem hf hR hfR hS hr
      rw [hre, perp_comb_add hf hperp_ok] at hnr
      have hn : ‖perp J f b - J.qsmul (2 * c) p‖ ^ 2 = 1 / 4 + normSq c := by
        rw [@norm_sub_sq ℂ, hpbn, norm_qsmul, mul_pow, hpn, ← fst_qinner, qinner_qsmul_right,
          J.qinner_comm p (perp J f b), hpb0, star_zero, mul_zero]
        have : ‖(2 : ℍ) * c‖ ^ 2 = 4 * normSq c := by
          rw [sq, ← normSq_eq_norm_mul_self, normSq_two_mul]
        rw [this]; simp; ring
      rw [hn] at hnr
      rcases hR.angle _ hm' b hb with h' | h' | h'
      · rw [← hc']; exact normSq_eq_zero.mp h'
      · rw [h'] at hnr; norm_num at hnr
      · rw [h'] at hnr; norm_num at hnr
    obtain ⟨i, hil, him⟩ := exists_ne_ne l m
    have k1 := key z (fun _ => Or.inl rfl)
    have k2 := key (Function.update z i (-z i))
      (fun j => by by_cases hj : j = i <;> simp [hj, Function.update])
    rw [qinner_comb_left] at k1 k2
    have e : coord J f b i * star (z i) = 0 := by
      have : (2 : ℍ) * (coord J f b i * star (z i)) = 0 := by
        have d : (coord J f b 0 * star (z 0) + coord J f b 1 * star (z 1) +
            coord J f b 2 * star (z 2) + coord J f b 3 * star (z 3)) -
            (coord J f b 0 * star (Function.update z i (-z i) 0) +
              coord J f b 1 * star (Function.update z i (-z i) 1) +
              coord J f b 2 * star (Function.update z i (-z i) 2) +
              coord J f b 3 * star (Function.update z i (-z i) 3)) =
            2 * (coord J f b i * star (z i)) := by
          fin_cases i <;> simp [Function.update] <;> noncomm_ring
        rw [← d, k1, k2, sub_zero]
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero_quat
    have := congrArg normSq e
    rw [map_mul, Quaternion.normSq_star, h3b i him, h3 i hil, _root_.map_zero] at this
    norm_num at this
  · left
    have hu : ‖perp J f b + (perp J f b)‖ = 1 := by
      rw [← two_smul ℂ (perp J f b), norm_smul]
      have : ‖perp J f b‖ = 1 / 2 := by
        have := norm_nonneg (perp J f b)
        nlinarith [sq_nonneg (‖perp J f b‖ - 1 / 2)]
      rw [this]; norm_num
    have hv : normSq (J.qinner a ((perp J f b) + (perp J f b))) = 1 := by
      rw [qinner_add_right, ← two_mul, normSq_two_mul, ← hqp haf, h]; norm_num
    have e := eq_qsmul_of_normSq ha1 hu hv
    rw [qinner_add_right, ← hqp haf, ← two_mul, two_mul, add_qsmul] at e
    have e' : (perp J f b) = J.qsmul (J.qinner a b) a := by
      have := congrArg (fun v => (1 / 2 : ℂ) • v) e
      simp only [← two_smul ℂ] at this
      rwa [smul_smul, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, one_smul] at this
    conv_lhs => rw [hb', e']
  · exfalso
    have e := eq_qsmul_of_normSq ha1 (hR.norm_eq _ hb) h
    obtain ⟨i, hi⟩ := exists_ne m
    have hx : coord J f b i = 0 := by
      change J.qinner (f i) b = 0
      rw [e, qinner_qsmul_right, haf, mul_zero]
    have := h3b i hi
    rw [hx, _root_.map_zero] at this
    norm_num at this

theorem sign_rel {e d z S : ℍ} (he : e = 1 ∨ e = -1) (hd : d = 1 ∨ d = -1) :
    e * z * (d * e * S) = d * (z * S) := by
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> simp

theorem exists_sg {e2 e3 d2 d3 : ℍ} (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1)
    (hd2 : d2 = 1 ∨ d2 = -1) (hd3 : d3 = 1 ∨ d3 = -1) :
    ∃ t, sg2 t = d2 * e2 ∧ sg3 t = d3 * e3 := by
  rcases he2 with rfl | rfl <;> rcases he3 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
    rcases hd3 with rfl | rfl
  exacts [⟨0, by simp [sg2], by simp [sg3]⟩, ⟨1, by simp [sg2], by simp [sg3]⟩,
    ⟨2, by simp [sg2], by simp [sg3]⟩, ⟨3, by simp [sg2], by simp [sg3]⟩,
    ⟨1, by simp [sg2], by simp [sg3]⟩, ⟨0, by simp [sg2], by simp [sg3]⟩,
    ⟨3, by simp [sg2], by simp [sg3]⟩, ⟨2, by simp [sg2], by simp [sg3]⟩,
    ⟨2, by simp [sg2], by simp [sg3]⟩, ⟨3, by simp [sg2], by simp [sg3]⟩,
    ⟨0, by simp [sg2], by simp [sg3]⟩, ⟨1, by simp [sg2], by simp [sg3]⟩,
    ⟨3, by simp [sg2], by simp [sg3]⟩, ⟨2, by simp [sg2], by simp [sg3]⟩,
    ⟨1, by simp [sg2], by simp [sg3]⟩, ⟨0, by simp [sg2], by simp [sg3]⟩]

include hf hR hS in
/-- **The shape of a root with three coordinates.** Its coordinates are a unit multiple of a
sign change of one of four given solutions of the relations coming from the first two types. -/
theorem shape {x : V} (hx : x ∈ R) (hp : perp J f x ≠ 0) {i0 i1 i2 l : Fin 4}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (hl1 : l ≠ i1) (hl2 : l ≠ i2)
    (hall : ∀ i, i = l ∨ i = i0 ∨ i = i1 ∨ i = i2)
    (hsum : ∀ c w : Fin 4 → ℍ, c l = 0 →
      c 0 * w 0 + c 1 * w 1 + c 2 * w 2 + c 3 * w 3 = c i0 * w i0 + c i1 * w i1 + c i2 * w i2)
    (hxl : coord J f x l = 0) (hn : ∀ i, i ≠ l → normSq (coord J f x i) = 1 / 4)
    (h0l : i0 ≠ l) (h1l : i1 ≠ l) (h2l : i2 ≠ l)
    (D : Fin 4 → Fin 4 → ℍ) (hDl : ∀ t, D t l = 0) (hDn : ∀ t, normSq (D t i0) = 1 / 4)
    (hD0 : ∀ t, D t i0 * star (sType 0 i0) + D t i1 * star (sType 0 i1) +
      D t i2 * star (sType 0 i2) = 0)
    (hD1 : ∀ t, D t i0 * star (sType 1 i0) + D t i1 * (sg2 t * star (sType 1 i1)) +
      D t i2 * (sg3 t * star (sType 1 i2)) = 0)
    (hM : ∀ t, sg3 t * star (sType 1 i2) -
      star (sType 0 i2) * (4 * sType 0 i1) * (sg2 t * star (sType 1 i1)) ≠ 0) :
    ∃ t, ∃ u : ℍ, ∃ z' : Fin 4 → ℍ, normSq u = 1 ∧ (∀ i, z' i = D t i ∨ z' i = -D t i) ∧
      ∀ i, coord J f x i = u * z' i := by
  set z := coord J f x with hzdef
  have hv : ∀ t : Fin 4, ∀ e2 e3 : ℍ, (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) →
      normSq (z i0 * star (sType t i0) + e2 * (z i1 * star (sType t i1)) +
        e3 * (z i2 * star (sType t i2))) = 0 ∨
      normSq (z i0 * star (sType t i0) + e2 * (z i1 * star (sType t i1)) +
        e3 * (z i2 * star (sType t i2))) = 1 / 4 := by
    intro t e2 e3 he2 he3
    set z' : Fin 4 → ℍ := fun i =>
      if i = i1 then e2 * sType t i else if i = i2 then e3 * sType t i else sType t i
    have hz' : ∀ i, z' i = sType t i ∨ z' i = -sType t i := by
      intro i; simp only [z']
      split_ifs
      · rcases he2 with rfl | rfl <;> simp
      · rcases he3 with rfl | rfl <;> simp
      · exact Or.inl rfl
    have hm := val_mem hf hR hS hx hp t z' hz'
    have e := hsum z (fun i => star (z' i)) hxl
    rw [qinner_comb_left, ← hzdef, e] at hm
    simp only [z', ite_eq_right h01, ite_eq_right h02, ite_eq_left rfl, ite_eq_right h12.symm] at hm
    rcases he2 with rfl | rfl <;> rcases he3 with rfl | rfl <;>
      simpa [star_neg, mul_neg, neg_mul] using hm
  have hq : ∀ t i, i ≠ l → normSq (z i * star (sType t i)) = 1 / 16 := by
    intro t i hi
    rw [map_mul, Quaternion.normSq_star, hn i hi, sType_normSq]; norm_num
  obtain ⟨e2, e3, he2, he3, r0⟩ :=
    three_signs (hq 0 i0 h0l) (hq 0 i1 h1l) (hq 0 i2 h2l) (hv 0)
  obtain ⟨d2, d3, hd2, hd3, r1⟩ :=
    three_signs (hq 1 i0 h0l) (hq 1 i1 h1l) (hq 1 i2 h2l) (hv 1)
  obtain ⟨t, ht2, ht3⟩ := exists_sg he2 he3 hd2 hd3
  set ι : Fin 3 → Fin 4 := ![i0, i1, i2]
  obtain ⟨u, hu, hu0, hu1, hu2⟩ := elim (a0 := z i0) (b1 := e2 * z i1) (b2 := e3 * z i2)
    (s0 := fun k => sType 0 (ι k)) (s1 := fun k => sType 1 (ι k))
    (D := fun t k => D t (ι k)) t (hn i0 h0l) (sType_normSq 0 i1) (hDn t) (hD0 t) (hD1 t) (hM t)
    (by simp only [mul_assoc]; exact r0)
    (by simp only [ι, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [ht2, ht3, sign_rel he2 hd2, sign_rel he3 hd3]; exact r1)
  simp only [ι, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hu0 hu1 hu2
  have sq : ∀ {e : ℍ}, (e = 1 ∨ e = -1) → ∀ w, e * (e * w) = w := by
    rintro e (rfl | rfl) w <;> simp
  have cm : ∀ {e : ℍ}, (e = 1 ∨ e = -1) → ∀ w, u * (e * w) = e * (u * w) := by
    rintro e (rfl | rfl) w <;> simp
  refine ⟨t, u, fun i => if i = i1 then e2 * D t i else if i = i2 then e3 * D t i else D t i,
    hu, ?_, ?_⟩
  · intro i
    simp only
    split_ifs
    · rcases he2 with rfl | rfl <;> simp
    · rcases he3 with rfl | rfl <;> simp
    · exact Or.inl rfl
  · intro i
    rcases hall i with rfl | rfl | rfl | rfl
    · simp [hl1, hl2, hxl, hDl]
    · simp [h01, h02, hu0]
    · dsimp only; rw [ite_eq_left rfl, cm he2, ← hu1, sq he2]
    · dsimp only; rw [ite_eq_right h12.symm, ite_eq_left rfl, cm he3, ← hu2, sq he3]

include hf hR hS in
/-- **Roots with three coordinates, up to units.** -/
theorem shape_uD {x : V} (hx : x ∈ R) (hp : perp J f x ≠ 0) {l : Fin 4}
    (hxl : coord J f x l = 0) (hn : ∀ i, i ≠ l → normSq (coord J f x i) = 1 / 4) :
    ∃ t, ∃ u : ℍ, ∃ z' : Fin 4 → ℍ, normSq u = 1 ∧ (∀ i, z' i = uD l t i ∨ z' i = -uD l t i) ∧
      ∀ i, coord J f x i = u * z' i := by
  fin_cases l
  · refine shape hf hR hS hx hp (i0 := 1) (i1 := 2) (i2 := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun c w (h : c 0 = 0) => by rw [h]; simp only [zero_mul, zero_add])
      hxl hn
      (by decide) (by decide) (by decide) (uD 0) (uD_zero 0) (fun t => uD_normSq 0 t 1 (by decide))
      ?_ ?_ ?_ <;> intro t <;> fin_cases t <;>
      simp [uD, sType, sg2, sg3, Quaternion.ext_iff, QuaternionAlgebra.re_ofNat,
        QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;>
      norm_num
  · refine shape hf hR hS hx hp (i0 := 0) (i1 := 2) (i2 := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun c w (h : c 1 = 0) => by rw [h]; simp only [zero_mul, add_zero])
      hxl hn
      (by decide) (by decide) (by decide) (uD 1) (uD_zero 1) (fun t => uD_normSq 1 t 0 (by decide))
      ?_ ?_ ?_ <;> intro t <;> fin_cases t <;>
      simp [uD, sType, sg2, sg3, Quaternion.ext_iff, QuaternionAlgebra.re_ofNat,
        QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;>
      norm_num
  · refine shape hf hR hS hx hp (i0 := 0) (i1 := 1) (i2 := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun c w (h : c 2 = 0) => by rw [h]; simp only [zero_mul, add_zero])
      hxl hn
      (by decide) (by decide) (by decide) (uD 2) (uD_zero 2) (fun t => uD_normSq 2 t 0 (by decide))
      ?_ ?_ ?_ <;> intro t <;> fin_cases t <;>
      simp [uD, sType, sg2, sg3, Quaternion.ext_iff, QuaternionAlgebra.re_ofNat,
        QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;>
      norm_num
  · refine shape hf hR hS hx hp (i0 := 0) (i1 := 1) (i2 := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun c w (h : c 3 = 0) => by rw [h]; simp only [zero_mul, add_zero])
      hxl hn
      (by decide) (by decide) (by decide) (uD 3) (uD_zero 3) (fun t => uD_normSq 3 t 0 (by decide))
      ?_ ?_ ?_ <;> intro t <;> fin_cases t <;>
      simp [uD, sType, sg2, sg3, Quaternion.ext_iff, QuaternionAlgebra.re_ofNat,
        QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;>
      norm_num

theorem qrefl_qrefl {a : V} (ha : ‖a‖ = 1) (v : V) : qrefl J a (qrefl J a v) = v := by
  have h : J.qinner a (qrefl J a v) = -J.qinner a v := by
    rw [qinner_qrefl, qinner_self_of_norm ha]; noncomm_ring
  rw [qrefl, h, qrefl]
  simp only [mul_neg, neg_qsmul, sub_neg_eq_add, sub_add_cancel]

include hf hR hfR hS in
/-- Each of the fifteen reflections exchanges two classes. -/
theorem class_iff {p : V} (hp : ∀ i, J.qinner (f i) p = 0) (e : Fin 15) :
    comb J f (uD (eSrc e).1 (eSrc e).2) + p ∈ R ↔ comb J f (uD (eDst e).1 (eDst e).2) + p ∈ R := by
  set s : Fin 4 → ℍ := fun j => eSg e j * sType (eTy e) j
  set w := uD (eSrc e).1 (eSrc e).2
  set w' := uD (eDst e).1 (eDst e).2
  have hs : comb J f s ∈ R :=
    hS (eTy e) s (fun j => by rcases eSg_sign e j with h | h <;> simp [s, h])
  have hs1 : ‖comb J f s‖ = 1 := hR.norm_eq _ hs
  have hsp : J.qinner (comb J f s) p = 0 := by rw [qinner_comb_left]; simp [coord, hp]
  have key : qrefl J (comb J f s) (comb J f w + p) = comb J f (fun i => eEps e i * w' i) + p := by
    have he : (fun i => eEps e i * w' i) =
        fun i => w i - 2 * (∑ j : Fin 4, w j * star (s j)) * s i :=
      funext fun i => (edge_eq e i).symm
    rw [qrefl, qinner_add_right, hsp, add_zero, qinner_comb_orth hf, he]
    simp only [Fin.sum_univ_four, comb, sub_qsmul, mul_qsmul, qsmul_add]; abel
  have sgn : ∀ i, w' i = eEps e i * w' i ∨ w' i = -(eEps e i * w' i) := fun i => by
    rcases eEps_sign e i with h | h <;> simp [h]
  have sgn' : ∀ i, eEps e i * w' i = w' i ∨ eEps e i * w' i = -w' i := fun i => by
    rcases eEps_sign e i with h | h <;> simp [h]
  constructor
  · intro h
    have := hR.qrefl_mem _ hs _ h
    rw [key] at this
    exact comb_add_mem_of_signs hf hR hfR hp this _ sgn
  · intro h
    have := hR.qrefl_mem _ hs _ (comb_add_mem_of_signs hf hR hfR hp h _ sgn')
    rwa [← key, qrefl_qrefl hs1] at this

include hf hR hfR hS in
/-- **The sixteen classes form one orbit.** If one class, shifted by a vector `p` orthogonal to
the `f i`, lies in `R`, then all sixteen do. -/
theorem uD_mem {p : V} (hp : ∀ i, J.qinner (f i) p = 0) {l₀ t₀ : Fin 4}
    (h : comb J f (uD l₀ t₀) + p ∈ R) (l t : Fin 4) : comb J f (uD l t) + p ∈ R := by
  have E := class_iff hf hR hfR hS hp
  have root : ∀ l t, comb J f (uD l t) + p ∈ R ↔ comb J f (uD 0 0) + p ∈ R := by
    intro l t
    fin_cases l <;> fin_cases t
    exacts [Iff.rfl, (E 12).symm.trans (E 0).symm, (E 14).symm.trans (E 0).symm,
      (E 13).symm.trans (E 0).symm, (E 11).symm, (E 5).symm, (E 2).symm, (E 8).symm,
      (E 10).symm, (E 1).symm, (E 4).symm, (E 7).symm, (E 9).symm, (E 3).symm, (E 0).symm,
      (E 6).symm]
  exact (root l t).mpr ((root l₀ t₀).mp h)

include hf hR hfR hS in
/-- **The roots outside the span of `S`.** Suppose `R` contains a root `y` with exactly three
nonzero coordinates. Then there is a vector `h` orthogonal to the `f i` with `2h ∈ R` such that
all sixteen classes, shifted by `h`, lie in `R`, and every `b ∈ R`

* lies in the span of the `f i`, or
* is a multiple of `2h`, or
* is a multiple of a sign change of one of the sixteen classes, shifted by `h`, or
* is orthogonal to the `f i` and to `h`. -/
theorem classify {y : V} (hy : y ∈ R) {l : Fin 4} (hl : coord J f y l = 0)
    (h3 : ∀ i, i ≠ l → normSq (coord J f y i) = 1 / 4) :
    ∃ h : V, (∀ i, J.qinner (f i) h = 0) ∧ h + h ∈ R ∧ (∀ l t, comb J f (uD l t) + h ∈ R) ∧
      ∀ b ∈ R, perp J f b = 0 ∨ (∃ q : ℍ, b = J.qsmul q (h + h)) ∨
        (∃ q : ℍ, ∃ l t : Fin 4, ∃ z' : Fin 4 → ℍ, (∀ i, z' i = uD l t i ∨ z' i = -uD l t i) ∧
          b = J.qsmul q (comb J f z' + h)) ∨
        (coord J f b = 0 ∧ J.qinner (h + h) b = 0) := by
  obtain ⟨haR, hpn⟩ := two_perp_mem hf hR hfR hy hl h3
  set p := perp J f y
  have hpf : ∀ i, J.qinner (f i) p = 0 := qinner_f_perp hf y
  have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hpn; norm_num at hpn
  obtain ⟨t, u, z', hu, hz', hcy⟩ := shape_uD hf hR hS hy hp0 hl h3
  have huu : star u * u = 1 := star_mul_self_of_normSq hu
  have hu' : normSq (star u) = 1 := by rw [Quaternion.normSq_star, hu]
  set h := J.qsmul (star u) p with hh
  clear_value h
  have hhf : ∀ i, J.qinner (f i) h = 0 := fun i => by rw [hh, qinner_qsmul_right, hpf, mul_zero]
  have hh2 : h + h = J.qsmul (star u) (p + p) := by rw [hh, qsmul_add]
  have hn : ‖h‖ ^ 2 = 1 / 4 := by
    have : ‖star u‖ ^ 2 = 1 := by rw [sq, ← normSq_eq_norm_mul_self, hu']
    rw [hh, norm_qsmul, mul_pow, hpn, this, one_mul]
  -- the normalized `y`
  have hyn : comb J f z' + h ∈ R := by
    have := hR.qsmul_mem _ hy (star u) hu'
    convert this using 1
    conv_rhs => rw [eq_comb_add_perp (J := J) (f := f) y]
    rw [qsmul_add, hh, qsmul_comb']
    congr 2
    funext i; rw [hcy i, ← mul_assoc, huu, one_mul]
  have hall : ∀ l t, comb J f (uD l t) + h ∈ R := by
    have h0 := comb_add_mem_of_signs hf hR hfR hhf hyn (uD l t)
      (fun i => by rcases hz' i with e | e <;> simp [e])
    exact uD_mem hf hR hfR hS hhf h0
  refine ⟨h, hhf, by rw [hh2]; exact hR.qsmul_mem _ haR _ hu', hall, fun b hb => ?_⟩
  have hqa : ∀ v, J.qinner (h + h) v = J.qinner (p + p) v * u := fun v => by
    rw [hh2, qinner_qsmul_left, star_star]
  have hpp : p + p = J.qsmul u (h + h) := by
    rw [hh2, ← mul_qsmul, mul_star_self_of_normSq hu, one_qsmul]
  rcases mem_or_orth hf hR hfR hS hy hl h3 hb with hb' | ⟨hcb, hab⟩
  swap
  · exact Or.inr (Or.inr (Or.inr ⟨hcb, by rw [hqa, hab, zero_mul]⟩))
  by_cases hpb : perp J f b = 0
  · exact Or.inl hpb
  set c := J.qinner (p + p) b
  rcases coord_cases hf hR hfR hS hb hpb with h0 | ⟨m, hm, h3b⟩
  · refine Or.inr (Or.inl ⟨c * u, ?_⟩)
    rw [mul_qsmul, ← hpp]
    conv_lhs => rw [hb']
    rw [show coord J f b = 0 from funext h0]
    simp [comb]
    rfl
  refine Or.inr (Or.inr (Or.inl ?_))
  obtain ⟨t', v, z'', hv, hz'', hcb⟩ := shape_uD hf hR hS hb hpb hm h3b
  have hvv : star v * v = 1 := star_mul_self_of_normSq hv
  have hv' : normSq (star v) = 1 := by rw [Quaternion.normSq_star, hv]
  set d := star v * c * u + star v * c * u
  have hdh : ∀ i, J.qinner (f i) (J.qsmul d h) = 0 := fun i => by
    rw [qinner_qsmul_right, hhf, mul_zero]
  have hx : J.qsmul (star v) b = comb J f z'' + J.qsmul d h := by
    conv_lhs => rw [hb']
    rw [qsmul_add, qsmul_comb', hpp, ← mul_qsmul, ← mul_qsmul, qsmul_add, ← add_qsmul]
    congr 2
    funext i; rw [hcb i, ← mul_assoc, hvv, one_mul]
  have hxR : comb J f z'' + J.qsmul d h ∈ R := hx ▸ hR.qsmul_mem _ hb _ hv'
  have hz2 : ∀ i, i ≠ m → normSq (z'' i) = 1 / 4 := fun i hi => by
    rcases hz'' i with e | e <;> rw [e] <;> (try rw [Quaternion.normSq_neg]) <;>
      exact uD_normSq m t' i hi
  have hzm : z'' m = 0 := by rcases hz'' m with e | e <;> rw [e, uD_zero]; simp
  have hs3 := sum_normSq_three hzm hz2
  have hd : normSq d = 1 := by
    have e1 := norm_perp_sq' hf (comb J f z'' + J.qsmul d h)
    rw [perp_comb_add hf hdh, coord_comb_add hf hdh, hR.norm_eq _ hxR, hs3, norm_qsmul, mul_pow,
      hn] at e1
    rw [normSq_eq_norm_mul_self, ← sq]; linarith
  have hρ := comb_add_mem_of_signs hf hR hfR hhf (hall m t') z'' hz''
  have hval : J.qinner (comb J f z'' + h) (comb J f z'' + J.qsmul d h) =
      ((3 / 4 : ℝ) : ℍ) + d * ((1 / 4 : ℝ) : ℍ) := by
    rw [qinner_add_left, qinner_add_right, qinner_add_right, qinner_comb_orth hf,
      qinner_qsmul_right, qinner_qsmul_right, J.qinner_comm h (comb J f z''),
      qinner_perp_comb hhf, qinner_self, hn, star_zero, mul_zero, add_zero, zero_add]
    simp only [Quaternion.self_mul_star]
    rw [show (3 / 4 : ℝ) = normSq (z'' 0) + normSq (z'' 1) + normSq (z'' 2) + normSq (z'' 3)
      from hs3.symm]
    push_cast; rfl
  have hang := hR.angle _ hρ _ hxR
  rw [hval] at hang
  have hb2 : b = J.qsmul v (comb J f z'' + J.qsmul d h) := by
    rw [← hx, ← mul_qsmul, mul_star_self_of_normSq hv, one_qsmul]
  rcases eq_one_or_neg_one hd hang with e | e
  · refine ⟨v, m, t', z'', hz'', ?_⟩
    rw [hb2, e, one_qsmul]
  · refine ⟨-v, m, t', fun i => -z'' i, fun i => by rcases hz'' i with e | e <;> simp [e], ?_⟩
    rw [hb2, e, comb_neg, neg_qsmul, one_qsmul, neg_qsmul, qsmul_add, qsmul_add]
    simp only [qsmul_neg]; abel

end Roots

/-! ### Primitive groups -/

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem map_eq_qsmul (v : V) : J v = J.qsmul ⟨0, 0, 1, 0⟩ v := by
  rw [qsmul_def, show QuaternionicStructure.fst ⟨0, 0, 1, 0⟩ = 0 from Complex.ext rfl rfl,
    show QuaternionicStructure.snd ⟨0, 0, 1, 0⟩ = 1 from Complex.ext rfl rfl, zero_smul, one_smul,
    zero_add]

/-- **Stable subspaces.** Let `P` be a linear map commuting with `J` that fixes a nonzero
vector. If every root of a primitive symplectic reflection group `G` with `dim V > 4` is fixed by
`P` or orthogonal to all vectors fixed by `P`, then `P` is the identity. -/
theorem forall_eq_of_roots [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (P : V →ₗ[ℂ] V) (hPJ : ∀ v, P (J v) = J (P v)) {v₀ : V} (hv₀ : P v₀ = v₀) (hv₀0 : v₀ ≠ 0)
    (hroots : ∀ b ∈ roots2 J G, P b = b ∨ ∀ y, P y = y → J.qinner b y = 0) : ∀ v, P v = v := by
  obtain ⟨hfin, hGJ, hgen⟩ := hG
  set S := {g | g ∈ G ∧ IsSymplecticReflection (linMap g)}
  have hSa : ∀ r ∈ S, ∃ a ∈ roots2 J G, ∀ v, r v = v - (2 : ℂ) • qproj J a v := by
    rintro r ⟨hrG, hr⟩
    have h2 := orderOf_isSymplecticReflection_eq_two hprim hV hGJ hrG hr
    obtain ⟨a, ha, hra⟩ := exists_qproj_of_orderOf_eq_two (hGJ r hrG) hr h2
    exact ⟨a, ⟨ha, r, hrG, hra⟩, hra⟩
  set Y := LinearMap.ker (LinearMap.id - P)
  have hY : ∀ y, y ∈ Y ↔ P y = y := fun y => by
    simp only [Y, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact eq_comm
  have hSY : ∀ r ∈ S, ∀ y ∈ Y, r y ∈ Y := by
    intro r hr y hy
    rw [hY] at hy ⊢
    obtain ⟨a, ha, hra⟩ := hSa r hr
    rw [hra]
    rcases hroots a ha with hPa | hperp
    · rw [_root_.map_sub, _root_.map_smul, hy, qproj_apply, _root_.map_add, _root_.map_smul,
        _root_.map_smul, hPa, hPJ, hPa]
    · rw [qproj_eq_qsmul, hperp y hy, zero_qsmul, smul_zero, sub_zero, hy]
  by_contra hne
  push Not at hne
  obtain ⟨v, hv⟩ := hne
  apply hprim
  refine isImprimitive_of_map_eq Y (fun h => hv₀0 ?_) (fun h => hv ?_)
    (map_eq_of_closure hgen Y hSY)
  · have : v₀ ∈ Y := (hY v₀).mpr hv₀
    rwa [h, Submodule.mem_bot] at this
  · exact (hY v).mp (h ▸ Submodule.mem_top)

/-- The lines of `S` with respect to the frame `f`: multiples of a frame vector or of a sign
change of one of the four types. -/
def IsSLine (J : QuaternionicStructure V) (f : Fin 4 → V) (b : V) : Prop :=
  (∃ i, ∃ q : ℍ, b = J.qsmul q (f i)) ∨
    ∃ t, ∃ z' : Fin 4 → ℍ, (∀ i, z' i = sType t i ∨ z' i = -sType t i) ∧
      ∃ q : ℍ, b = J.qsmul q (comb J f z')

/-- The lines of `U` outside the span of `f`: multiples of `2h` or of a sign change of one of
the sixteen classes, shifted by `h`. -/
def IsULine (J : QuaternionicStructure V) (f : Fin 4 → V) (h b : V) : Prop :=
  (∃ q : ℍ, b = J.qsmul q (h + h)) ∨
    ∃ q : ℍ, ∃ l t : Fin 4, ∃ z' : Fin 4 → ℍ, (∀ i, z' i = uD l t i ∨ z' i = -uD l t i) ∧
      b = J.qsmul q (comb J f z' + h)

theorem coord_qsmul (f : Fin 4 → V) (q : ℍ) (v : V) :
    coord J f (J.qsmul q v) = fun i => q * coord J f v i := by
  funext i; exact J.qinner_qsmul_right q (f i) v

theorem qinner_eq_zero_of_coord {f : Fin 4 → V} {b : V} (hb : coord J f b = 0) (w : Fin 4 → ℍ) :
    J.qinner b (comb J f w) = 0 := by
  rw [J.qinner_comm, qinner_comb_left, hb]; simp

/-- **Primitive groups with a `3`-system of roots.** Let `G` be a primitive symplectic reflection
group with `dim V > 4` whose roots form a `3`-system `R`. Then `R` contains an orthonormal frame
`f` with all sign changes of the four types of `S`, and either `V` is spanned by `f` and `R`
consists of the lines of `S`, or there is `h ⊥ f` with `2h ∈ R` such that `V` is spanned by `f`
and `h`, and `R` consists of the lines of `S` and the lines `IsULine`, all of which lie in `R`. -/
theorem roots_eq_S_or_U [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hR : IsThreeSystem J (roots2 J G)) :
    ∃ f : Fin 4 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ b, IsSLine J f b → ‖b‖ = 1 → b ∈ roots2 J G) ∧
      (((∀ v, v = comb J f (coord J f v)) ∧ ∀ b ∈ roots2 J G, IsSLine J f b) ∨
        ∃ h : V, (∀ i, J.qinner (f i) h = 0) ∧ ‖h + h‖ = 1 ∧
          (∀ b, IsULine J f h b → ‖b‖ = 1 → b ∈ roots2 J G) ∧
          (∀ v, v = comb J f (coord J f v) + J.qsmul (J.qinner (h + h) v) (h + h)) ∧
          ∀ b ∈ roots2 J G, IsSLine J f b ∨ IsULine J f h b) := by
  obtain ⟨g, hg⟩ := exists_isSConfig hG hprim hV hR
  set R := roots2 J G with hRdef
  set f : Fin 4 → V := fun i => comb J g (sFrame i) with hfdef
  have hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0 := hg.frame_orth
  have hfR : ∀ i, f i ∈ R := hg.mem_frame hR
  have hS : ∀ t z', (∀ i, z' i = sType t i ∨ z' i = -sType t i) → comb J f z' ∈ R := hg.mem_S hR
  have hunit : ∀ {q : ℍ} {x : V}, x ∈ R → ‖J.qsmul q x‖ = 1 → J.qsmul q x ∈ R := by
    intro q x hx h1
    rw [norm_qsmul, hR.norm_eq _ hx, mul_one] at h1
    exact hR.qsmul_mem _ hx q (by rw [normSq_eq_norm_mul_self, h1, one_mul])
  have hSmem : ∀ b, IsSLine J f b → ‖b‖ = 1 → b ∈ R := by
    rintro b (⟨i, q, rfl⟩ | ⟨t, z', hz', q, rfl⟩) h1
    · exact hunit (hfR i) h1
    · exact hunit (hS t z' hz') h1
  have hSline : ∀ b ∈ R, perp J f b = 0 → IsSLine J f b := by
    intro b hb hpb
    have e : b = comb J f (coord J f b) := by
      conv_lhs => rw [eq_comb_add_perp (J := J) (f := f) b, hpb, add_zero]
    rw [e] at hb ⊢
    rcases eq_of_orth hf hR hfR sType sType_normSq hS sType_span hb with ⟨i, h⟩ | ⟨t, z', hz', h⟩
    · exact Or.inl ⟨i, _, h⟩
    · exact Or.inr ⟨t, z', hz', _, h⟩
  have hJ : ∀ v, J v = J.qsmul ⟨0, 0, 1, 0⟩ v := map_eq_qsmul
  set P1 : V →ₗ[ℂ] V := qproj J (f 0) + qproj J (f 1) + qproj J (f 2) + qproj J (f 3)
  have hP1 : ∀ v, P1 v = comb J f (coord J f v) := fun v => by
    simp only [P1, LinearMap.add_apply, qproj_eq_qsmul, comb, coord]
  refine ⟨f, hf, hSmem, ?_⟩
  by_cases hk : ∃ y ∈ R, ∃ l, coord J f y l = 0 ∧ ∀ i, i ≠ l → normSq (coord J f y i) = 1 / 4
  · right
    obtain ⟨y, hy, l, hl, h3⟩ := hk
    obtain ⟨h, hhf, h2R, hall, hb⟩ := classify hf hR hfR hS hy hl h3
    have h2f : ∀ i, J.qinner (f i) (h + h) = 0 := fun i => by
      rw [qinner_add_right, hhf, add_zero]
    have h21 : ‖h + h‖ = 1 := hR.norm_eq _ h2R
    have hhh : J.qinner (h + h) (h + h) = 1 := qinner_self_of_norm h21
    set P2 : V →ₗ[ℂ] V := P1 + qproj J (h + h)
    have hP2 : ∀ v, P2 v =
        comb J f (coord J f v) + J.qsmul (J.qinner (h + h) v) (h + h) := fun v => by
      simp only [P2, LinearMap.add_apply, hP1, qproj_eq_qsmul]
    have hP2J : ∀ v, P2 (J v) = J (P2 v) := fun v => by
      rw [hP2, hP2, hJ, hJ (comb J f _ + _), coord_qsmul, qinner_qsmul_right]
      simp only [qsmul_add, qsmul_comb', mul_qsmul]
    have hcw : ∀ c : ℍ, ∀ i, J.qinner (f i) (J.qsmul c (h + h)) = 0 := fun c i => by
      rw [qinner_qsmul_right, h2f, mul_zero]
    have hfix : ∀ (w : Fin 4 → ℍ) (c : ℍ),
        P2 (comb J f w + J.qsmul c (h + h)) = comb J f w + J.qsmul c (h + h) := by
      intro w c
      rw [hP2, coord_comb_add hf (hcw c), qinner_add_right, qinner_perp_comb h2f, zero_add,
        qinner_qsmul_right, hhh, mul_one]
    have half : J.qsmul ((1 / 2 : ℝ) : ℍ) (h + h) = h := by
      rw [qsmul_add, ← add_qsmul, ← Quaternion.coe_add]; norm_num
    have hrep : ∀ b ∈ R, (∃ (w : Fin 4 → ℍ) (c : ℍ), b = comb J f w + J.qsmul c (h + h)) ∨
        (coord J f b = 0 ∧ J.qinner (h + h) b = 0) := by
      intro b hbR
      rcases hb b hbR with hpb | ⟨q, e⟩ | ⟨q, l, t, z', -, e⟩ | hor
      · refine Or.inl ⟨coord J f b, 0, ?_⟩
        rw [zero_qsmul, add_zero]
        conv_lhs => rw [eq_comb_add_perp (J := J) (f := f) b, hpb, add_zero]
      · exact Or.inl ⟨0, q, by rw [e]; simp [comb]⟩
      · exact Or.inl ⟨fun i => q * z' i, q * ((1 / 2 : ℝ) : ℍ), by
          rw [e, qsmul_add, qsmul_comb', mul_qsmul, half]⟩
      · exact Or.inr hor
    have hallP := forall_eq_of_roots hG hprim hV P2 hP2J (v₀ := h + h)
      (by simpa [comb] using hfix 0 1)
      (fun e => by rw [e, norm_zero] at h21; norm_num at h21)
      (by
        intro b hbR
        rcases hrep b hbR with ⟨w, c, rfl⟩ | ⟨hcb, hab⟩
        · exact Or.inl (hfix w c)
        · right
          intro y hy
          rw [← hy, hP2, qinner_add_right, qinner_eq_zero_of_coord hcb, qinner_qsmul_right,
            J.qinner_comm (h + h) b, hab, star_zero, mul_zero, zero_add])
    refine ⟨h, hhf, h21, ?_, fun v => by rw [← hP2, hallP], ?_⟩
    · rintro b (⟨q, rfl⟩ | ⟨q, l, t, z', hz', rfl⟩) h1
      · exact hunit h2R h1
      · exact hunit (comb_add_mem_of_signs hf hR hfR hhf (hall l t) z' hz') h1
    · intro b hbR
      rcases hb b hbR with hpb | h1 | h2 | ⟨hcb, hab⟩
      · exact Or.inl (hSline b hbR hpb)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exfalso
        have e := hallP b
        rw [hP2, hcb, hab] at e
        simp [comb] at e
        have := hR.norm_eq _ hbR
        rw [← e, norm_zero] at this
        norm_num at this
  · left
    push Not at hk
    have hP1J : ∀ v, P1 (J v) = J (P1 v) := fun v => by
      rw [hP1, hP1, hJ, hJ (comb J f _), coord_qsmul, qsmul_comb']
    have hrt : ∀ b ∈ R, perp J f b = 0 ∨ coord J f b = 0 := by
      intro b hbR
      by_cases hpb : perp J f b = 0
      · exact Or.inl hpb
      rcases coord_cases hf hR hfR hS hbR hpb with h0 | ⟨l, hl, h3⟩
      · exact Or.inr (funext h0)
      · obtain ⟨i, hi, hne⟩ := hk b hbR l hl
        exact absurd (h3 i hi) hne
    have hallP := forall_eq_of_roots hG hprim hV P1 hP1J (v₀ := f 0)
      (by
        have e : f 0 = comb J f (Pi.single 0 1) := (comb_single (J := J) (g := f) 0).symm
        rw [hP1, e, coord_comb' hf])
      (fun e => by
        have := hR.norm_eq _ (hfR 0)
        rw [e, norm_zero] at this
        norm_num at this)
      (by
        intro b hbR
        rcases hrt b hbR with hpb | hcb
        · left
          rw [hP1]
          conv_rhs => rw [eq_comb_add_perp (J := J) (f := f) b, hpb, add_zero]
        · right
          intro y hy
          rw [← hy, hP1, qinner_eq_zero_of_coord hcb])
    refine ⟨fun v => by rw [← hP1, hallP], fun b hbR => hSline b hbR ?_⟩
    rw [perp, ← hP1, hallP, sub_self]

end Group

end SymplecticReflectionGroup
