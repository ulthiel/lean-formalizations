/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersK

/-!
# The order of `W(J₃⁽⁵⁾)`

We compute the order of the reflection groups of type `J₃⁽⁵⁾` (the group `G₂₇` of Shephard and
Todd), as part of the computation of the orders of the primitive types. Lehrer and Taylor describe
the `45` lines of `J₃⁽⁵⁾` [LT, §7.6.3] and obtain `|W(J₃⁽⁵⁾)| = 2160` by reduction modulo primes
of `ℤ[τ, ω]` [LT, Theorem 8.41]. We use the order formula `|W(L)| = |W(L) v| · |W(L_v)|`
(`ComplexReflectionGroup.card_lineReflectionGroup`) instead. The proof that `J₃⁽⁵⁾` has exactly
these `45` lines and the computation of the orbit, the scalars and the orthogonal lines are our
own.

## The lattice

Let `e₀, e₁, e₂` be an orthonormal basis, `π = τ + ω`, `h₁ = (1, τ, τ⁻¹)` and
`h₃ = (π, τ⁻¹ ω - 1, 0)`. We work with the lattice `Λ` over `O = ℤ[τ, ω]` spanned by the vectors
`π eₖ`, `h₁' = (π/2) h₁` and `h₃' = (π/2) h₃` (`ComplexReflectionGroup.j5Lattice`). Every model
`j3Lines e₀ e₁ u` of `J₃⁽⁵⁾` is the line system of such a lattice
(`ComplexReflectionGroup.exists_j5Lattice_eq`).

## The lines

A root `y ∈ Λ` is `y = ∑ (π/2) cₖ eₖ` with `cₖ = (π eₖ, y) ∈ O`. The squared absolute values
`|cₖ|²` are angle values of the `5`-system and sum to `4`. Either `y` is a multiple of some `eₖ`,
or every `cₖ` is a sixth root of unity times one of `0, 1, τ, τ⁻¹, π, π̄`
(`ComplexReflectionGroup.exists_coordVal_of_isAngleValue`); we compute in `O` through the integer
coordinates of `a + b ω + (c + d ω) τ` (`ComplexReflectionGroup.TauEisCoords`). Moreover
`(h₁', y) = ½ ∑ h₁ₖ cₖ` and `(h₃', y) = ½ ∑ h̄₃ₖ cₖ` lie in `O`, which gives two congruences
modulo `2`. A finite check over the possible absolute values and units shows that `(c₀, c₁, c₂)` is
proportional to a cyclic shift, with signs on the second and third entry, of one of
`(2, 0, 0)`, `(π, τ⁻¹ ω - 1, 0)`, `(1, τ, τ⁻¹)`, `(τ ω, 1, τ⁻¹ ω²)` and `(ω², 1, τ ω + 1)`
(`ComplexReflectionGroup.exists_j35Param`). Divided by `π`, these roots are the vectors given in
[LT, §7.6.3]. They lie in `Λ` and span `3 + 6 + 3 · 12 = 45` distinct lines
(`ComplexReflectionGroup.ncard_j35`).

## The order

We take `v = π e₀`. The reflections in the lines of the `eₖ` change the signs of the coordinates,
and the fifteen roots with signs `+` are joined to `v` by chains of roots whose inner products have
absolute value `1`; hence `W(J₃⁽⁵⁾)` is transitive on the lines
(`ComplexReflectionGroup.orbit_j35`).
Since `(h₁', v) = 1`, the scalars `c` with `c v` in the orbit of `v` lie in `O`; they have absolute
value `1`, so they are the six units of `ℤ[ω]`, and the reflection in `v` and a product of three
reflections realize `-1` and `ω` (`ComplexReflectionGroup.scalars_j35`). The lines orthogonal to
`v` are those of `e₁`, `e₂` and `e₁ ± ω e₂`, which form `B₂` on `e₁, ω e₂`
(`ComplexReflectionGroup.orthLines_j35`). Hence `|W(J₃⁽⁵⁾)| = 45 · 6 · 8 = 2160`
(`ComplexReflectionGroup.card_of_isPrimGroup_j35`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

section Coords

/-- An element `a + b ω + (c + d ω) τ` of `ℤ[τ, ω]`, given by its integer coordinates. -/
structure TauEisCoords where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace TauEisCoords

/-- The complex number with these coordinates. -/
noncomputable def toC (x : TauEisCoords) : ℂ := x.a + x.b * omega + (x.c + x.d * omega) * tau

def zero : TauEisCoords := ⟨0, 0, 0, 0⟩

def add (x y : TauEisCoords) : TauEisCoords := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- Twice an element. -/
def dbl (x : TauEisCoords) : TauEisCoords := ⟨2 * x.a, 2 * x.b, 2 * x.c, 2 * x.d⟩

/-- Half an element, rounded coordinatewise. -/
def half (x : TauEisCoords) : TauEisCoords := ⟨x.a / 2, x.b / 2, x.c / 2, x.d / 2⟩

/-- Products in `ℤ[ω]`, using `ω² = -1 - ω`. -/
def emul (a b c d : ℤ) : ℤ × ℤ := (a * c - b * d, a * d + b * c - b * d)

/-- Products in `ℤ[τ, ω]`, using `ω² = -1 - ω` and `τ² = τ + 1`. -/
def mul (x y : TauEisCoords) : TauEisCoords :=
  ⟨(emul x.a x.b y.a y.b).1 + (emul x.c x.d y.c y.d).1,
    (emul x.a x.b y.a y.b).2 + (emul x.c x.d y.c y.d).2,
    (emul x.a x.b y.c y.d).1 + (emul x.c x.d y.a y.b).1 + (emul x.c x.d y.c y.d).1,
    (emul x.a x.b y.c y.d).2 + (emul x.c x.d y.a y.b).2 + (emul x.c x.d y.c y.d).2⟩

/-- Complex conjugation: `τ` is fixed and `ω ↦ -1 - ω`. -/
def conj (x : TauEisCoords) : TauEisCoords := ⟨x.a - x.b, -x.b, x.c - x.d, -x.d⟩

/-- `x · x̄`. -/
def normSq (x : TauEisCoords) : TauEisCoords := mul (conj x) x

/-- All coordinates are even. -/
def IsEven (x : TauEisCoords) : Prop := 2 ∣ x.a ∧ 2 ∣ x.b ∧ 2 ∣ x.c ∧ 2 ∣ x.d

instance (x : TauEisCoords) : Decidable x.IsEven := by unfold IsEven; infer_instance

theorem toC_zero : zero.toC = 0 := by simp [toC, zero]

theorem toC_add (x y : TauEisCoords) : (add x y).toC = x.toC + y.toC := by
  simp only [toC, add]; push_cast; ring

theorem toC_dbl (x : TauEisCoords) : (dbl x).toC = 2 * x.toC := by
  simp only [toC, dbl]; push_cast; ring

theorem toC_mul (x y : TauEisCoords) : (mul x y).toC = x.toC * y.toC := by
  simp only [toC, mul, emul]; push_cast
  linear_combination (-(tau * x.b * y.d) - tau * x.d * y.b - tau * x.d * y.d - x.b * y.b -
    x.d * y.d : ℂ) * omega_sq + (-(omega ^ 2 * x.d * y.d) - omega * x.c * y.d -
    omega * x.d * y.c - x.c * y.c : ℂ) * tau_sq

theorem toC_conj (x : TauEisCoords) : (conj x).toC = starRingEnd ℂ x.toC := by
  simp only [toC, conj, map_add, map_mul, map_intCast, conj_omega, conj_tau]; push_cast; ring

theorem toC_normSq (x : TauEisCoords) : (normSq x).toC = (‖x.toC‖ ^ 2 : ℝ) := by
  rw [normSq, toC_mul, toC_conj, Complex.conj_mul']; push_cast; rfl

theorem dbl_half {x : TauEisCoords} (h : x.IsEven) : dbl (half x) = x := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  simp only [dbl, half]
  rw [Int.mul_ediv_cancel' ha, Int.mul_ediv_cancel' hb, Int.mul_ediv_cancel' hc,
    Int.mul_ediv_cancel' hd]

theorem isEven_dbl (x : TauEisCoords) : (dbl x).IsEven :=
  ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩

/-- `1, τ` are linearly independent over `ℤ` inside `ℝ`. -/
theorem eq_of_add_mul_tau_re {A B C D : ℤ}
    (h : (A : ℝ) + B * ((1 + √5) / 2) = C + D * ((1 + √5) / 2)) : A = C ∧ B = D := by
  have := eq_of_add_mul_sqrt_five (p := 2 * A + B) (q := B) (P := 2 * C + D) (Q := D)
    (by push_cast; linear_combination 2 * h)
  omega

theorem toC_injective {x y : TauEisCoords} (h : x.toC = y.toC) : x = y := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [toC, tau, omega, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im] at him hre
  have h3 : (0 : ℝ) < √3 / 2 := by positivity
  have him' : (x.b : ℝ) + x.d * ((1 + √5) / 2) = y.b + y.d * ((1 + √5) / 2) := by
    have : (√3 / 2) * ((x.b : ℝ) + x.d * ((1 + √5) / 2)) =
        (√3 / 2) * ((y.b : ℝ) + y.d * ((1 + √5) / 2)) := by linear_combination him
    exact mul_left_cancel₀ h3.ne' this
  obtain ⟨hb, hd⟩ := eq_of_add_mul_tau_re him'
  have hre' : ((2 * x.a - x.b : ℤ) : ℝ) + (2 * x.c - x.d : ℤ) * ((1 + √5) / 2) =
      ((2 * y.a - y.b : ℤ) : ℝ) + (2 * y.c - y.d : ℤ) * ((1 + √5) / 2) := by
    push_cast; linear_combination 2 * hre
  obtain ⟨ha, hc⟩ := eq_of_add_mul_tau_re hre'
  obtain ⟨xa, xb, xc, xd⟩ := x
  obtain ⟨ya, yb, yc, yd⟩ := y
  simp only at ha hb hc hd ⊢
  rw [TauEisCoords.mk.injEq]; omega

theorem exists_of_mem_tauEis {z : ℂ} (hz : z ∈ tauEis) : ∃ x : TauEisCoords, z = x.toC := by
  obtain ⟨_, ⟨a, b, rfl⟩, _, ⟨c, d, rfl⟩, rfl⟩ := hz
  exact ⟨⟨a, b, c, d⟩, rfl⟩

theorem isEven_of_half_mem {x : TauEisCoords} (h : x.toC / 2 ∈ tauEis) : x.IsEven := by
  obtain ⟨y, hy⟩ := exists_of_mem_tauEis h
  have : x = dbl y := toC_injective (by rw [toC_dbl, ← hy]; ring)
  rw [this]; exact isEven_dbl y

end TauEisCoords

open TauEisCoords


/-- Differences. -/
def TauEisCoords.sub (x y : TauEisCoords) : TauEisCoords :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

/-- Negatives. -/
def TauEisCoords.neg (x : TauEisCoords) : TauEisCoords := ⟨-x.a, -x.b, -x.c, -x.d⟩

theorem TauEisCoords.toC_sub (x y : TauEisCoords) : (sub x y).toC = x.toC - y.toC := by
  simp only [toC, sub]; push_cast; ring

theorem TauEisCoords.toC_neg (x : TauEisCoords) : (neg x).toC = -x.toC := by
  simp only [toC, neg]; push_cast; ring

theorem TauEisCoords.toC_mem (x : TauEisCoords) : x.toC ∈ tauEis :=
  ⟨_, ⟨x.a, x.b, rfl⟩, _, ⟨x.c, x.d, rfl⟩, rfl⟩

/-- The units `ζ₆ᵏ = e^{πik/3}` of `ℤ[ω]`. -/
def unitCoords : Fin 6 → TauEisCoords
  | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨1, 1, 0, 0⟩ | 2 => ⟨0, 1, 0, 0⟩
  | 3 => ⟨-1, 0, 0, 0⟩ | 4 => ⟨-1, -1, 0, 0⟩ | 5 => ⟨0, -1, 0, 0⟩

/-- The base values `1, τ, τ⁻¹ = τ - 1, π = τ + ω, π̄ = τ + ω²` and `0`. -/
def baseCoords : Fin 6 → TauEisCoords
  | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 0, 1, 0⟩ | 2 => ⟨-1, 0, 1, 0⟩
  | 3 => ⟨0, 1, 1, 0⟩ | 4 => ⟨-1, -1, 1, 0⟩ | 5 => zero

/-- The squared absolute values `1, τ², τ⁻², 2, 2, 0` of the base values. -/
def baseNormSq : Fin 6 → TauEisCoords
  | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨1, 0, 1, 0⟩ | 2 => ⟨2, 0, -1, 0⟩
  | 3 => ⟨2, 0, 0, 0⟩ | 4 => ⟨2, 0, 0, 0⟩ | 5 => zero

/-- The unit `ζ₆ᵘ` times the base value `b`. -/
def coordVal (u b : Fin 6) : TauEisCoords := mul (unitCoords u) (baseCoords b)

theorem normSq_unitCoords : ∀ s : Fin 6, normSq (unitCoords s) = ⟨1, 0, 0, 0⟩ := by decide

theorem normSq_coordVal : ∀ u b : Fin 6, normSq (coordVal u b) = baseNormSq b := by decide

/-- The elements of `ℤ[τ, ω]` of squared absolute value `1, τ², τ⁻²` or `2` are the unit
multiples of the base values. -/
theorem exists_coordVal (x : TauEisCoords)
    (h : normSq x = ⟨1, 0, 0, 0⟩ ∨ normSq x = ⟨1, 0, 1, 0⟩ ∨ normSq x = ⟨2, 0, -1, 0⟩ ∨
      normSq x = ⟨2, 0, 0, 0⟩) : ∃ u b : Fin 6, coordVal u b = x := by
  have ha : (normSq x).a ≤ 2 := by rcases h with h | h | h | h <;> rw [h] <;> norm_num
  obtain ⟨a, b, c, d⟩ := x
  simp only [TauEisCoords.normSq, TauEisCoords.mul, TauEisCoords.conj, TauEisCoords.emul] at ha
  have k1 : 3 * a ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (2 * b - a), sq_nonneg (2 * c - d), sq_nonneg d]
  have k2 : 3 * b ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (2 * a - b), sq_nonneg (2 * c - d), sq_nonneg d]
  have k3 : 3 * c ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (2 * d - c), sq_nonneg (2 * a - b), sq_nonneg b]
  have k4 : 3 * d ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (2 * c - d), sq_nonneg (2 * a - b), sq_nonneg b]
  have : a ≤ 1 := by nlinarith
  have : -1 ≤ a := by nlinarith
  have : b ≤ 1 := by nlinarith
  have : -1 ≤ b := by nlinarith
  have : c ≤ 1 := by nlinarith
  have : -1 ≤ c := by nlinarith
  have : d ≤ 1 := by nlinarith
  have : -1 ≤ d := by nlinarith
  revert h
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> decide

/-- An element of `ℤ[τ, ω]` whose squared absolute value is an angle value other than `4` is a
unit multiple of a base value. -/
theorem exists_coordVal_of_isAngleValue (x : TauEisCoords) (h : IsAngleValue (‖x.toC‖ ^ 2))
    (h4 : ‖x.toC‖ ^ 2 ≠ 4) : ∃ u b : Fin 6, coordVal u b = x := by
  have key : ∀ y : TauEisCoords, ((‖x.toC‖ ^ 2 : ℝ) : ℂ) = y.toC → normSq x = y := fun y hy =>
    toC_injective (by rw [toC_normSq, hy])
  have h5 : ((√5 : ℝ) : ℂ) = 2 * tau - 1 := by simp only [tau]; push_cast; ring
  rcases h with h | h | h | h | h | h
  · refine ⟨0, 5, toC_injective ?_⟩
    rw [show coordVal 0 5 = zero by decide, toC_zero]
    exact (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)).symm
  · exact exists_coordVal x (Or.inl (key _ (by rw [h]; simp [toC])))
  · exact exists_coordVal x (Or.inr (Or.inr (Or.inr (key _ (by rw [h]; simp [toC])))))
  · exact absurd h h4
  · refine exists_coordVal x (Or.inr (Or.inl (key _ ?_)))
    rw [h]; push_cast; rw [h5]; simp [toC]; ring
  · refine exists_coordVal x (Or.inr (Or.inr (Or.inl (key _ ?_))))
    rw [h]; push_cast; rw [h5]; simp [toC]; ring

end Coords

section Families

open TauEisCoords

/-- `∑ₖ fₖ tₖ`. -/
def tripleDot (f t : Fin 3 → TauEisCoords) : TauEisCoords :=
  add (add (mul (f 0) (t 0)) (mul (f 1) (t 1))) (mul (f 2) (t 2))

/-- `∑ₖ t̄ₖ t'ₖ`. -/
def tripleInner (t t' : Fin 3 → TauEisCoords) : TauEisCoords := tripleDot (fun k => conj (t k)) t'

/-- The triple `(x, y, z)`. -/
def triple (x y z : TauEisCoords) (k : Fin 3) : TauEisCoords :=
  if k.val = 0 then x else if k.val = 1 then y else z

/-- The triple `(ζ₆^{u₀} b₀, ζ₆^{u₁} b₁, ζ₆^{u₂} b₂)` of unit multiples of base values. -/
def coordTriple (u0 u1 u2 b0 b1 b2 : Fin 6) : Fin 3 → TauEisCoords :=
  triple (coordVal u0 b0) (coordVal u1 b1) (coordVal u2 b2)

/-- The coordinates of `h₁ = (1, τ, τ⁻¹)`. -/
def h1Coords : Fin 3 → TauEisCoords | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 0, 1, 0⟩ | 2 => ⟨-1, 0, 1, 0⟩

/-- The coordinates of `h₃ = (τ + ω, τ⁻¹ ω - 1, 0)`. -/
def h3Coords : Fin 3 → TauEisCoords | 0 => ⟨0, 1, 1, 0⟩ | 1 => ⟨-1, -1, 0, 1⟩ | 2 => zero

/-- The element with coordinates given by the four bits of `p`. -/
def bitsCoords (p : Fin 16) : TauEisCoords :=
  ⟨p.val % 2, p.val / 2 % 2, p.val / 4 % 2, p.val / 8 % 2⟩

/-- The five base triples of the roots of `J₃⁽⁵⁾`, divided by `π/2`: `(2, 0, 0)`,
`(π, τ⁻¹ ω - 1, 0)`, `(1, τ, τ⁻¹)`, `(τ ω, 1, τ⁻¹ ω²)` and `(ω², 1, τ ω + 1)`. -/
def famBase : Fin 5 → Fin 3 → TauEisCoords
  | 0 => triple ⟨2, 0, 0, 0⟩ TauEisCoords.zero TauEisCoords.zero
  | 1 => triple ⟨0, 1, 1, 0⟩ ⟨-1, -1, 0, 1⟩ TauEisCoords.zero
  | 2 => triple ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨-1, 0, 1, 0⟩
  | 3 => triple ⟨0, 0, 0, 1⟩ ⟨1, 0, 0, 0⟩ ⟨1, 1, -1, -1⟩
  | 4 => triple ⟨-1, -1, 0, 0⟩ ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 1⟩

/-- `x` or `-x`. -/
def signed (s : Bool) (x : TauEisCoords) : TauEisCoords := if s then x else neg x

/-- A parameter `(f, m, s, t)` of a root of `J₃⁽⁵⁾`: the base triple `f`, with the signs `s` and
`t` on its second and third entry, shifted cyclically by `m`. -/
abbrev J35Param := Fin 5 × Fin 3 × Bool × Bool

/-- The coordinates of the root with parameter `p`, divided by `π/2`. -/
def j35Coords (p : J35Param) (k : Fin 3) : TauEisCoords :=
  triple (famBase p.1 0) (signed p.2.2.1 (famBase p.1 1)) (signed p.2.2.2 (famBase p.1 2))
    ⟨(k.val + 3 - p.2.1.val) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The signs of zero entries are `+`. -/
def J35Param.IsCanonical (p : J35Param) : Prop :=
  (p.1 = 0 → p.2.2.1 = true) ∧ (p.1 ≤ 1 → p.2.2.2 = true)

instance (p : J35Param) : Decidable p.IsCanonical := by unfold J35Param.IsCanonical; infer_instance

/-- The parameters of the `45` lines of `J₃⁽⁵⁾`. -/
abbrev J35Index := {p : J35Param // p.IsCanonical}

theorem card_j35Index : Fintype.card J35Index = 45 := by decide

/-- Negation of the `k`-th entry. -/
def negAt (k : Fin 3) (t : Fin 3 → TauEisCoords) (j : Fin 3) : TauEisCoords :=
  if j = k then neg (t j) else t j

/-- **The roots up to scalars** [LT, §7.6.3]. A triple of unit multiples of base values whose
squared absolute values sum to `4` and which satisfies the congruences modulo `2` coming from `h₁`
and `h₃` is proportional to one of the `45` triples `j35Coords p`. Here the first nonzero entry
is normalized to have unit part `1`. -/
theorem exists_j35Param' : ∀ b0 b1 b2 : Fin 6,
    add (add (baseNormSq b0) (baseNormSq b1)) (baseNormSq b2) = ⟨4, 0, 0, 0⟩ →
    ∀ u0 : Fin 6, (b0 ≠ 5 → u0 = 0) → ∀ u1 : Fin 6, (b0 = 5 → u1 = 0) → ∀ u2 : Fin 6,
    (tripleDot h1Coords (coordTriple u0 u1 u2 b0 b1 b2)).IsEven →
    (tripleDot (fun k => conj (h3Coords k)) (coordTriple u0 u1 u2 b0 b1 b2)).IsEven →
    ∃ p : J35Param, p.IsCanonical ∧ ∀ i j : Fin 3,
      mul (coordTriple u0 u1 u2 b0 b1 b2 i) (j35Coords p j) =
        mul (coordTriple u0 u1 u2 b0 b1 b2 j) (j35Coords p i) := by
  decide +kernel

theorem coordVal_add : ∀ u a b : Fin 6, coordVal (u + a) b = mul (unitCoords a) (coordVal u b) := by
  decide

theorem toC_tripleDot (f t : Fin 3 → TauEisCoords) :
    (tripleDot f t).toC =
      (f 0).toC * (t 0).toC + (f 1).toC * (t 1).toC + (f 2).toC * (t 2).toC := by
  simp only [tripleDot, toC_add, toC_mul]

theorem isEven_mul {x : TauEisCoords} (y : TauEisCoords) (hx : x.IsEven) : (mul y x).IsEven := by
  rw [← dbl_half hx, show mul y (dbl (half x)) = dbl (mul y (half x)) from
    toC_injective (by rw [toC_mul, toC_dbl, toC_dbl, toC_mul]; ring)]
  exact isEven_dbl _

theorem toC_unitCoords_ne_zero (s : Fin 6) : (unitCoords s).toC ≠ 0 := by
  intro h
  have := toC_normSq (unitCoords s)
  rw [normSq_unitCoords, h, norm_zero] at this
  simp [toC] at this

/-- `exists_j35Param'` without the normalization. -/
theorem exists_j35Param (u b : Fin 3 → Fin 6)
    (hn : add (add (baseNormSq (b 0)) (baseNormSq (b 1))) (baseNormSq (b 2)) = ⟨4, 0, 0, 0⟩)
    (h1 : (tripleDot h1Coords (coordTriple (u 0) (u 1) (u 2) (b 0) (b 1) (b 2))).IsEven)
    (h3 : (tripleDot (fun k => conj (h3Coords k))
      (coordTriple (u 0) (u 1) (u 2) (b 0) (b 1) (b 2))).IsEven) :
    ∃ p : J35Param, p.IsCanonical ∧ ∀ i j : Fin 3,
      mul (coordTriple (u 0) (u 1) (u 2) (b 0) (b 1) (b 2) i) (j35Coords p j) =
        mul (coordTriple (u 0) (u 1) (u 2) (b 0) (b 1) (b 2) j) (j35Coords p i) := by
  set T := coordTriple (u 0) (u 1) (u 2) (b 0) (b 1) (b 2)
  set a : Fin 6 := if b 0 = 5 then -u 1 else -u 0
  have hT : coordTriple (u 0 + a) (u 1 + a) (u 2 + a) (b 0) (b 1) (b 2) =
      fun k => mul (unitCoords a) (T k) := by
    funext k; fin_cases k <;> simp [T, coordTriple, triple, coordVal_add]
  have hdot : ∀ f, tripleDot f (fun k => mul (unitCoords a) (T k)) =
      mul (unitCoords a) (tripleDot f T) := fun f =>
    toC_injective (by simp only [toC_tripleDot, toC_mul]; ring)
  obtain ⟨p, hp, hx⟩ := exists_j35Param' (b 0) (b 1) (b 2) hn (u 0 + a)
    (fun h => by simp [a, h]) (u 1 + a) (fun h => by simp [a, h]) (u 2 + a)
    (by rw [hT, hdot]; exact isEven_mul _ h1) (by rw [hT, hdot]; exact isEven_mul _ h3)
  refine ⟨p, hp, fun i j => toC_injective ?_⟩
  have := congrArg toC (hx i j)
  rw [hT] at this
  simp only [toC_mul] at this ⊢
  have ha := toC_unitCoords_ne_zero a
  apply mul_left_cancel₀ ha
  linear_combination this

/-- The triples `j35Coords p` lie in the lattice: modulo `2`, they are combinations of `h₁` and
`h₃`. -/
theorem j35Coords_mem : ∀ p : J35Param, ∃ a b : Fin 16, ∀ k : Fin 3,
    (sub (j35Coords p k)
      (add (mul (bitsCoords a) (h1Coords k)) (mul (bitsCoords b) (h3Coords k)))).IsEven := by
  decide +kernel

theorem tripleInner_j35Coords_self : ∀ p : J35Param,
    tripleInner (j35Coords p) (j35Coords p) = ⟨4, 0, 0, 0⟩ := by
  decide +kernel

/-- Distinct canonical parameters give roots whose inner product does not have absolute value
`2`. -/
theorem eq_of_normSq_tripleInner' : ∀ (f : Fin 5) (m : Fin 3) (s t : Bool) (f' : Fin 5)
    (m' : Fin 3) (s' t' : Bool), J35Param.IsCanonical (f, m, s, t) →
    J35Param.IsCanonical (f', m', s', t') →
    normSq (tripleInner (j35Coords (f, m, s, t)) (j35Coords (f', m', s', t'))) = ⟨16, 0, 0, 0⟩ →
    f = f' ∧ m = m' ∧ s = s' ∧ t = t' := by
  decide +kernel

theorem eq_of_normSq_tripleInner (p q : J35Param) (hp : p.IsCanonical) (hq : q.IsCanonical)
    (h : normSq (tripleInner (j35Coords p) (j35Coords q)) = ⟨16, 0, 0, 0⟩) : p = q := by
  obtain ⟨f, m, s, t⟩ := p
  obtain ⟨f', m', s', t'⟩ := q
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_of_normSq_tripleInner' f m s t f' m' s' t' hp hq h
  rfl

/-- The lines orthogonal to the first axis. -/
theorem j35Coords_orth : ∀ p : J35Param, p.IsCanonical →
    tripleInner (j35Coords p) (j35Coords (0, 0, true, true)) = TauEisCoords.zero →
    p = (0, 1, true, true) ∨ p = (0, 2, true, true) ∨ p = (1, 1, true, true) ∨
      p = (1, 1, false, true) := by
  decide +kernel

theorem j35Coords_axis : ∀ m k : Fin 3,
    j35Coords (0, m, true, true) k = if k = m then ⟨2, 0, 0, 0⟩ else TauEisCoords.zero := by
  decide

theorem j35Coords_false_left : ∀ (f : Fin 5) (m : Fin 3) (t : Bool) (k : Fin 3),
    j35Coords (f, m, false, t) k = negAt (m + 1) (j35Coords (f, m, true, t)) k := by
  decide

theorem j35Coords_false_right : ∀ (f : Fin 5) (m : Fin 3) (s : Bool) (k : Fin 3),
    j35Coords (f, m, s, false) k = negAt (m + 2) (j35Coords (f, m, s, true)) k := by
  decide

/-- The roots with parameters `q` and `p` have inner product of absolute value `1`. -/
def IsJoined (q p : J35Param) : Prop :=
  (tripleInner (j35Coords q) (j35Coords p)).IsEven ∧
    normSq (half (tripleInner (j35Coords q) (j35Coords p))) = ⟨1, 0, 0, 0⟩

instance (q p : J35Param) : Decidable (IsJoined q p) := by unfold IsJoined; infer_instance

end Families

section Vectors

open TauEisCoords

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {e : Fin 3 → V}

/-- The vector with coordinates `(π/2) cₖ`. -/
noncomputable def vecOfCoords (e : Fin 3 → V) (c : Fin 3 → ℂ) : V := ∑ k, (piJ / 2 * c k) • e k

/-- The vector with coordinates `(π/2) tₖ`. -/
noncomputable def tripleVec (e : Fin 3 → V) (t : Fin 3 → TauEisCoords) : V :=
  vecOfCoords e fun k => (t k).toC

/-- The root of `J₃⁽⁵⁾` with parameter `p`. -/
noncomputable def rootVec (e : Fin 3 → V) (p : J35Param) : V := tripleVec e (j35Coords p)

/-- The `45` lines of `J₃⁽⁵⁾`. -/
noncomputable def j35Lines (e : Fin 3 → V) : Set (Submodule ℂ V) :=
  Set.range fun i : J35Index => ℂ ∙ rootVec e i.1

theorem toC_h1Coords (k : Fin 3) : (h1Coords k).toC = h1c k := by
  fin_cases k <;> simp [h1Coords, h1c, toC]; ring

theorem toC_h3Coords (k : Fin 3) : (h3Coords k).toC = h3c k := by
  fin_cases k <;> simp [h3Coords, h3c, toC, TauEisCoords.zero] <;> ring

theorem rootVec_axis (m : Fin 3) : rootVec e (0, m, true, true) = piJ • e m := by
  have h : ∀ k, (j35Coords (0, m, true, true) k).toC = if k = m then 2 else 0 := fun k => by
    rw [j35Coords_axis]; split_ifs <;> simp [toC, TauEisCoords.zero]
  simp only [rootVec, tripleVec, vecOfCoords, h, mul_ite, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1; ring

theorem span_e_mem_j35Lines (k : Fin 3) : ℂ ∙ e k ∈ j35Lines e :=
  ⟨⟨(0, k, true, true), fun _ => rfl, fun _ => rfl⟩, by
    show ℂ ∙ rootVec e (0, k, true, true) = ℂ ∙ e k
    rw [rootVec_axis, span_smul_of_ne_zero piJ_ne_zero]⟩

/-- Proportional triples give the same line. -/
theorem span_tripleVec_eq {t t' : Fin 3 → TauEisCoords}
    (hx : ∀ i j, mul (t i) (t' j) = mul (t j) (t' i)) (ht : tripleVec e t ≠ 0)
    (ht' : tripleVec e t' ≠ 0) : ℂ ∙ tripleVec e t = ℂ ∙ tripleVec e t' := by
  obtain ⟨k, hk⟩ : ∃ k, (t' k).toC ≠ 0 := by
    by_contra h
    push Not at h
    exact ht' (by simp [tripleVec, vecOfCoords, h])
  set μ := (t k).toC / (t' k).toC
  have hj : ∀ j, (t j).toC = μ * (t' j).toC := fun j => by
    have := congrArg toC (hx j k)
    rw [toC_mul, toC_mul] at this
    simp only [μ]; field_simp; linear_combination this
  have hv : tripleVec e t = μ • tripleVec e t' := by
    simp only [tripleVec, vecOfCoords, Finset.smul_sum, smul_smul, hj]
    exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hμ : μ ≠ 0 := fun h0 => ht (by rw [hv, h0, zero_smul])
  rw [hv, span_smul_of_ne_zero hμ]

variable (he : Orthonormal ℂ e)
include he

theorem inner_vecOfCoords (c c' : Fin 3 → ℂ) :
    inner ℂ (vecOfCoords e c) (vecOfCoords e c') = (∑ k, starRingEnd ℂ (c k) * c' k) / 2 := by
  rw [vecOfCoords, vecOfCoords, inner_scaled he, conj_half_piJ]; ring

theorem inner_tripleVec (t t' : Fin 3 → TauEisCoords) :
    inner ℂ (tripleVec e t) (tripleVec e t') = (tripleInner t t').toC / 2 := by
  rw [tripleVec, tripleVec, inner_vecOfCoords he, tripleInner, tripleDot, toC_add, toC_add, toC_mul,
    toC_mul, toC_mul, toC_conj, toC_conj, toC_conj, Fin.sum_univ_three]

theorem inner_pe_vecOfCoords (k : Fin 3) (c : Fin 3 → ℂ) :
    inner ℂ (piJ • e k) (vecOfCoords e c) = c k := by
  have : piJ • e k = vecOfCoords e (Pi.single k 2) := by
    simp only [vecOfCoords, Pi.single_apply, mul_ite, mul_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1; ring
  rw [this, inner_vecOfCoords he, Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp only [Pi.single_eq_same, map_ofNat]; ring

theorem eq_vecOfCoords (hspan : Submodule.span ℂ (Set.range e) = ⊤) (y : V) :
    y = vecOfCoords e fun k => inner ℂ (piJ • e k) y := by
  set b := OrthonormalBasis.mk he hspan.ge
  conv_lhs => rw [← b.sum_repr' y]
  simp only [b, OrthonormalBasis.coe_mk, vecOfCoords, inner_smul_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  linear_combination (-inner ℂ (e k) y / 2) * conj_piJ_mul

theorem inner_rootVec_self (p : J35Param) : inner ℂ (rootVec e p) (rootVec e p) = (2 : ℂ) := by
  rw [rootVec, inner_tripleVec he, tripleInner_j35Coords_self]; simp [toC]; norm_num

theorem rootVec_ne_zero (p : J35Param) : rootVec e p ≠ 0 := by
  intro h0; have := inner_rootVec_self he p; rw [h0, inner_zero_left] at this; norm_num at this

/-- **Every line of the lattice is one of the `45` lines** [LT, §7.6.3]. For a root `y`, the
coordinates `cₖ = (π eₖ, y)` lie in `ℤ[τ, ω]`, their squared absolute values are angle values
summing to `4`, and `(h₁', y), (h₃', y) ∈ ℤ[τ, ω]` gives two congruences modulo `2`. -/
theorem latticeLines_subset_j35Lines [FiniteDimensional ℂ V]
    (hspan : Submodule.span ℂ (Set.range e) = ⊤) : latticeLines (j5Lattice e) ⊆ j35Lines e := by
  have hΛ := isIntegralLattice_j5Lattice he
  have hK := isKSystem_j5 he hspan
  have hpe : ∀ k, piJ • e k ∈ j5Lattice e := fun k => by
    simpa using smul_e_mem (e := e) tauEis.one_mem k
  rintro _ ⟨y, ⟨hyΛ, hy2⟩, rfl⟩
  show ℂ ∙ y ∈ j35Lines e
  set c : Fin 3 → ℂ := fun k => inner ℂ (piJ • e k) y with hc
  have hy : y = vecOfCoords e c := eq_vecOfCoords he hspan y
  have hcO : ∀ k, c k ∈ tauEis := fun k => hΛ.inner_mem _ (hpe k) _ hyΛ
  have hang : ∀ k, IsAngleValue (‖c k‖ ^ 2) := fun k =>
    isAngleValue_of_isKSystem le_rfl hK (inner_pe_self he k) hy2
      ⟨_, ⟨hpe k, inner_pe_self he k⟩, rfl⟩
      ⟨y, ⟨hyΛ, hy2⟩, rfl⟩
  have hsum : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 + ‖c 2‖ ^ 2 = 4 := by
    have h := hy2
    rw [hy, inner_vecOfCoords he, Fin.sum_univ_three, Complex.conj_mul', Complex.conj_mul',
      Complex.conj_mul'] at h
    have : ((‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 + ‖c 2‖ ^ 2 : ℝ) : ℂ) = 4 := by
      push_cast; linear_combination 2 * h
    exact_mod_cast this
  by_cases h4 : ∃ k, ‖c k‖ ^ 2 = 4
  · obtain ⟨k, hk⟩ := h4
    have hz : ∀ j, j ≠ k → c j = 0 := by
      intro j hj
      have : ‖c j‖ ^ 2 = 0 := by
        have := sq_nonneg ‖c 0‖; have := sq_nonneg ‖c 1‖; have := sq_nonneg ‖c 2‖
        fin_cases k <;> fin_cases j <;> simp at hj <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> linarith
      simpa using this
    have hyk : y = (piJ / 2 * c k) • e k := by
      rw [hy, vecOfCoords, Finset.sum_eq_single k
        (fun j _ hj => by rw [hz j hj, mul_zero, zero_smul]) (by simp)]
    have hck : piJ / 2 * c k ≠ 0 := by
      refine mul_ne_zero (div_ne_zero piJ_ne_zero two_ne_zero) fun h0 => ?_
      rw [h0, norm_zero] at hk; norm_num at hk
    rw [hyk, span_smul_of_ne_zero hck]
    exact span_e_mem_j35Lines k
  simp only [not_exists] at h4
  choose x hx using fun k => exists_of_mem_tauEis (hcO k)
  choose u b hub using fun k => exists_coordVal_of_isAngleValue (x k) (hx k ▸ hang k) (hx k ▸ h4 k)
  set T := coordTriple (u 0) (u 1) (u 2) (b 0) (b 1) (b 2) with hT
  have hTc : ∀ k, (T k).toC = c k := fun k => by
    fin_cases k <;> simp [T, coordTriple, triple, hub, hx]
  have hyT : y = tripleVec e T := by
    rw [hy, tripleVec]; congr 1; funext k; exact (hTc k).symm
  have hns : add (add (baseNormSq (b 0)) (baseNormSq (b 1))) (baseNormSq (b 2)) =
      ⟨4, 0, 0, 0⟩ := by
    apply toC_injective
    rw [toC_add, toC_add, ← normSq_coordVal (u 0), ← normSq_coordVal (u 1), ← normSq_coordVal (u 2),
      toC_normSq, toC_normSq, toC_normSq, hub, hub, hub, ← hx, ← hx, ← hx]
    have : ((‖c 0‖ ^ 2 : ℝ) : ℂ) + ((‖c 1‖ ^ 2 : ℝ) : ℂ) + ((‖c 2‖ ^ 2 : ℝ) : ℂ) = 4 := by
      exact_mod_cast hsum
    rw [this]; simp [toC]
  have h1 : (tripleDot h1Coords T).IsEven := by
    apply isEven_of_half_mem
    convert hΛ.inner_mem _ glueA_mem _ hyΛ using 1
    rw [hy, show glueA e = vecOfCoords e h1c from rfl, inner_vecOfCoords he, tripleDot, toC_add,
      toC_add, toC_mul, toC_mul, toC_mul, Fin.sum_univ_three, hTc, hTc, hTc, toC_h1Coords,
      toC_h1Coords, toC_h1Coords, conj_h1c, conj_h1c, conj_h1c]
  have h3 : (tripleDot (fun k => conj (h3Coords k)) T).IsEven := by
    apply isEven_of_half_mem
    convert hΛ.inner_mem _ glueB_mem _ hyΛ using 1
    rw [hy, show glueB e = vecOfCoords e h3c from rfl, inner_vecOfCoords he, tripleDot, toC_add,
      toC_add, toC_mul, toC_mul, toC_mul, Fin.sum_univ_three, hTc, hTc, hTc, toC_conj,
      toC_conj, toC_conj, toC_h3Coords, toC_h3Coords, toC_h3Coords]
  obtain ⟨p, hp, hcross⟩ := exists_j35Param u b hns h1 h3
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hy2; norm_num at hy2
  refine ⟨⟨p, hp⟩, ?_⟩
  show ℂ ∙ rootVec e p = ℂ ∙ y
  rw [hyT]
  exact (span_tripleVec_eq hcross (hyT ▸ hy0) (rootVec_ne_zero he p)).symm

end Vectors

section Order

open TauEisCoords

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {e : Fin 3 → V}

theorem toC_unitCoords_mem (s : Fin 6) :
    (unitCoords s).toC ∈ ({1, -1, omega, -omega, omega ^ 2, -omega ^ 2} : Set ℂ) := by
  have h := omega_sq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases s
  · left; simp [unitCoords, toC]
  · right; right; right; right; right; simp [unitCoords, toC]; linear_combination h
  · right; right; left; simp [unitCoords, toC]
  · right; left; simp [unitCoords, toC]
  · right; right; right; right; left; simp [unitCoords, toC]; linear_combination -h
  · right; right; right; left; simp [unitCoords, toC]

theorem conj_omega_mul_omega : starRingEnd ℂ omega * omega = 1 := by
  rw [conj_omega]; linear_combination -omega_sq

theorem rootVec_mem (p : J35Param) : rootVec e p ∈ j5Lattice e := by
  obtain ⟨a, b, hab⟩ := j35Coords_mem p
  set X : Fin 3 → TauEisCoords := fun k => half (sub (j35Coords p k)
    (add (mul (bitsCoords a) (h1Coords k)) (mul (bitsCoords b) (h3Coords k))))
  have hX : ∀ k, (j35Coords p k).toC =
      2 * (X k).toC + (bitsCoords a).toC * h1c k + (bitsCoords b).toC * h3c k := fun k => by
    have := congrArg toC (dbl_half (hab k))
    rw [toC_dbl, toC_sub, toC_add, toC_mul, toC_mul, toC_h1Coords, toC_h3Coords] at this
    linear_combination -this
  refine ⟨_, ⟨_, ⟨fun k => (X k).toC, fun k => (X k).toC_mem, rfl⟩, (bitsCoords a).toC,
    (bitsCoords a).toC_mem, rfl⟩, (bitsCoords b).toC, (bitsCoords b).toC_mem, ?_⟩
  rw [rootVec, tripleVec, vecOfCoords, glueA, glueB, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hX k, smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1; beta_reduce; ring

variable (he : Orthonormal ℂ e)
include he

theorem j35Lines_subset : j35Lines e ⊆ latticeLines (j5Lattice e) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, ⟨rootVec_mem i.1, inner_rootVec_self he i.1⟩, rfl⟩

theorem latticeLines_eq_j35Lines [FiniteDimensional ℂ V]
    (hspan : Submodule.span ℂ (Set.range e) = ⊤) : latticeLines (j5Lattice e) = j35Lines e :=
  le_antisymm (latticeLines_subset_j35Lines he hspan) (j35Lines_subset he)

/-- **`J₃⁽⁵⁾` has `45` lines** [LT, §7.6.3]. -/
theorem ncard_j35 [FiniteDimensional ℂ V] (hspan : Submodule.span ℂ (Set.range e) = ⊤) :
    (latticeLines (j5Lattice e)).ncard = 45 := by
  rw [latticeLines_eq_j35Lines he hspan, j35Lines, Set.ncard_range_of_injective,
    Nat.card_eq_fintype_card, card_j35Index]
  intro i i' h
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp
    ((congrArg (fun ℓ => rootVec e i'.1 ∈ ℓ) h).mpr (Submodule.mem_span_singleton_self _))
  have hμ1 : starRingEnd ℂ μ * μ = 1 := by
    have h := inner_rootVec_self he i'.1
    rw [← hμ, inner_smul_left, inner_smul_right, inner_rootVec_self he, ← mul_assoc] at h
    linear_combination h / 2
  have hin : (tripleInner (j35Coords i.1) (j35Coords i'.1)).toC = 4 * μ := by
    have h := inner_tripleVec he (j35Coords i.1) (j35Coords i'.1)
    rw [show tripleVec e (j35Coords i'.1) = rootVec e i'.1 from rfl, ← hμ, inner_smul_right,
      show tripleVec e (j35Coords i.1) = rootVec e i.1 from rfl, inner_rootVec_self he] at h
    linear_combination -2 * h
  refine Subtype.ext (eq_of_normSq_tripleInner _ _ i.2 i'.2 (toC_injective ?_))
  rw [normSq, toC_mul, toC_conj, hin, map_mul]
  simp only [map_ofNat]
  simp [toC]
  linear_combination 16 * hμ1

/-- The reflection in `π eₖ` changes the sign of the `k`-th coordinate. -/
theorem lineReflection_tripleVec [FiniteDimensional ℂ V] (k : Fin 3) (t : Fin 3 → TauEisCoords) :
    lineReflection (ℂ ∙ (piJ • e k)) (tripleVec e t) = tripleVec e (negAt k t) := by
  rw [lineReflection_apply_of_inner_self_eq_two (inner_pe_self he k), tripleVec,
    inner_pe_vecOfCoords he, tripleVec, vecOfCoords, vecOfCoords]
  simp only [Fin.sum_univ_three, negAt]
  fin_cases k <;> simp [toC_neg] <;> module

/-- **`W(J₃⁽⁵⁾)` is transitive on its lines.** -/
theorem orbit_j35 [FiniteDimensional ℂ V] (hspan : Submodule.span ℂ (Set.range e) = ⊤) :
    {m | ∃ g ∈ lineReflectionGroup (latticeLines (j5Lattice e)),
      (ℂ ∙ rootVec e (0, 0, true, true)).map (linMap g) = m} = latticeLines (j5Lattice e) := by
  set L := latticeLines (j5Lattice e)
  set v := rootVec e (0, 0, true, true)
  have hmem : ∀ p : J35Param, ℂ ∙ rootVec e p ∈ L := fun p =>
    ⟨_, ⟨rootVec_mem p, inner_rootVec_self he p⟩, rfl⟩
  have hv0 := rootVec_ne_zero he (0, 0, true, true)
  set R : (Fin 3 → TauEisCoords) → Prop := fun t => ∃ g ∈ lineReflectionGroup L,
    (ℂ ∙ v).map (linMap g) = ℂ ∙ tripleVec e t
  have hneg : ∀ k t, R t → R (negAt k t) := by
    rintro k t ⟨g, hg, hgt⟩
    have hr : lineReflection (ℂ ∙ (piJ • e k)) ∈ lineReflectionGroup L :=
      Subgroup.subset_closure ⟨_, by simpa [rootVec_axis] using hmem (0, k, true, true), rfl⟩
    refine ⟨lineReflection (ℂ ∙ (piJ • e k)) * g, mul_mem hr hg, ?_⟩
    rw [show linMap (lineReflection (ℂ ∙ (piJ • e k)) * g) =
        (linMap (lineReflection (ℂ ∙ (piJ • e k)))).comp (linMap g) from rfl, Submodule.map_comp,
      hgt, map_span_singleton, lineReflection_tripleVec he]
  have hsigns : ∀ f m, R (j35Coords (f, m, true, true)) → ∀ s t, R (j35Coords (f, m, s, t)) := by
    intro f m h s t
    have h' : ∀ s, R (j35Coords (f, m, s, true)) → R (j35Coords (f, m, s, false)) := fun s hs => by
      rw [show j35Coords (f, m, s, false) = negAt (m + 2) (j35Coords (f, m, s, true)) from
        funext (j35Coords_false_right f m s)]
      exact hneg _ _ hs
    have hl : R (j35Coords (f, m, false, true)) := by
      rw [show j35Coords (f, m, false, true) = negAt (m + 1) (j35Coords (f, m, true, true)) from
        funext (j35Coords_false_left f m true)]
      exact hneg _ _ h
    cases s <;> cases t
    · exact h' _ hl
    · exact hl
    · exact h' _ h
    · exact h
  have hstep : ∀ q p, R (j35Coords q) → IsJoined q p → R (j35Coords p) := by
    rintro q p hq ⟨hev, hnorm⟩
    refine exists_map_eq_of_inner hv0 (hmem p) (hmem q) (inner_rootVec_self he p)
      (inner_rootVec_self he q) ?_ hq
    have hh : inner ℂ (rootVec e q) (rootVec e p) =
        (half (tripleInner (j35Coords q) (j35Coords p))).toC := by
      rw [rootVec, rootVec, inner_tripleVec he, ← dbl_half hev, toC_dbl, dbl_half hev]; ring
    rw [show tripleVec e (j35Coords p) = rootVec e p from rfl, hh, mul_comm, ← toC_conj, ← toC_mul,
      show mul (conj _) _ = normSq _ from rfl, hnorm]
    simp [toC]
  have h00 : R (j35Coords (0, 0, true, true)) := ⟨1, one_mem _, by
    rw [show linMap (1 : V ≃ₗᵢ[ℂ] V) = LinearMap.id from rfl, Submodule.map_id]; rfl⟩
  have hall : ∀ f m, R (j35Coords (f, m, true, true)) := by
    have r20 := hstep (0, 0, true, true) (2, 0, true, true) h00 (by decide)
    have r21 := hstep (2, 0, false, false) (2, 1, true, true) (hsigns _ _ r20 _ _) (by decide)
    have r22 := hstep (2, 0, true, false) (2, 2, true, true) (hsigns _ _ r20 _ _) (by decide)
    have r30 := hstep (2, 0, true, false) (3, 0, true, true) (hsigns _ _ r20 _ _) (by decide)
    have r31 := hstep (2, 0, true, true) (3, 1, true, true) r20 (by decide)
    have r32 := hstep (0, 0, true, true) (3, 2, true, true) h00 (by decide)
    have r40 := hstep (0, 0, true, true) (4, 0, true, true) h00 (by decide)
    have r41 := hstep (2, 1, true, false) (4, 1, true, true) (hsigns _ _ r21 _ _) (by decide)
    have r42 := hstep (0, 0, true, true) (4, 2, true, true) h00 (by decide)
    have r01 := hstep (2, 1, true, true) (0, 1, true, true) r21 (by decide)
    have r02 := hstep (2, 2, true, true) (0, 2, true, true) r22 (by decide)
    have r10 := hstep (2, 0, true, true) (1, 0, true, true) r20 (by decide)
    have r11 := hstep (1, 0, true, true) (1, 1, true, true) r10 (by decide)
    have r12 := hstep (1, 0, true, true) (1, 2, true, true) r10 (by decide)
    intro f m
    match f, m with
    | 0, 0 => exact h00 | 0, 1 => exact r01 | 0, 2 => exact r02
    | 1, 0 => exact r10 | 1, 1 => exact r11 | 1, 2 => exact r12
    | 2, 0 => exact r20 | 2, 1 => exact r21 | 2, 2 => exact r22
    | 3, 0 => exact r30 | 3, 1 => exact r31 | 3, 2 => exact r32
    | 4, 0 => exact r40 | 4, 1 => exact r41 | 4, 2 => exact r42
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup (finite_j5Lines he) (isStarClosed_j5Lines he) hg _
      (hmem _)
  · intro ℓ hℓ
    obtain ⟨⟨⟨f, m, s, t⟩, _⟩, rfl⟩ := latticeLines_subset_j35Lines he hspan hℓ
    exact hsigns f m (hall f m) s t

/-- The scalars `c` with `c v` in the orbit of `v = π e₀` are the six units of `ℤ[ω]`. -/
theorem scalars_j35 [FiniteDimensional ℂ V] :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (j5Lattice e)),
      g (rootVec e (0, 0, true, true)) = c • rootVec e (0, 0, true, true)} =
        {1, -1, omega, -omega, omega ^ 2, -omega ^ 2} := by
  set L := latticeLines (j5Lattice e)
  set v := rootVec e (0, 0, true, true) with hv
  have hmem : ∀ p : J35Param, ℂ ∙ rootVec e p ∈ L := fun p =>
    ⟨_, ⟨rootVec_mem p, inner_rootVec_self he p⟩, rfl⟩
  have hv0 : v ≠ 0 := rootVec_ne_zero he _
  ext c
  constructor
  · rintro ⟨g, hg, hgc⟩
    have hhv : inner ℂ (glueA e) v = 1 := by
      rw [show glueA e = tripleVec e h1Coords by simp [glueA, tripleVec, vecOfCoords, toC_h1Coords],
        hv, rootVec, inner_tripleVec he,
        show tripleInner h1Coords (j35Coords (0, 0, true, true)) = ⟨2, 0, 0, 0⟩ by decide]
      simp [toC]
    have hcO := mem_of_apply_eq_smul (isIntegralLattice_j5Lattice he) (rootVec_mem _) glueA_mem
      hhv hg hgc
    have hnorm : ‖c‖ = 1 := by
      have := congrArg norm hgc
      rw [LinearIsometryEquiv.norm_map, norm_smul c v] at this
      exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hv0)).mp this.symm
    obtain ⟨x, rfl⟩ := exists_of_mem_tauEis hcO
    have hx : normSq x = ⟨1, 0, 0, 0⟩ := toC_injective (by rw [toC_normSq, hnorm]; simp [toC])
    obtain ⟨u, b, rfl⟩ := exists_coordVal x (Or.inl hx)
    have hb : ∀ b : Fin 6, baseNormSq b = ⟨1, 0, 0, 0⟩ → b = 0 := by decide
    obtain rfl := hb b (by rw [← normSq_coordVal u]; exact hx)
    rw [show ∀ u, coordVal u 0 = unitCoords u by decide]
    exact toC_unitCoords_mem u
  · set b := rootVec e (2, 0, true, true)
    set w := rootVec e (4, 2, true, true)
    have hbv : inner ℂ b v = 1 := by
      show inner ℂ (tripleVec e _) (tripleVec e _) = _
      rw [inner_tripleVec he,
        show tripleInner (j35Coords (2, 0, true, true)) (j35Coords (0, 0, true, true)) =
          ⟨2, 0, 0, 0⟩ by decide]
      simp [toC]
    have hwb : inner ℂ w b = -omega := by
      show inner ℂ (tripleVec e _) (tripleVec e _) = _
      rw [inner_tripleVec he,
        show tripleInner (j35Coords (4, 2, true, true)) (j35Coords (2, 0, true, true)) =
          ⟨0, -2, 0, 0⟩ by decide]
      simp [toC]; ring
    have hvw : inner ℂ v w = 1 := by
      show inner ℂ (tripleVec e _) (tripleVec e _) = _
      rw [inner_tripleVec he,
        show tripleInner (j35Coords (0, 0, true, true)) (j35Coords (4, 2, true, true)) =
          ⟨2, 0, 0, 0⟩ by decide]
      simp [toC]
    have hω : -omega * starRingEnd ℂ (-omega) = 1 := by
      rw [map_neg, conj_omega]; linear_combination -omega_sq
    obtain ⟨g1, hg1, e1⟩ := exists_apply_eq_neg_inner_smul (hmem _) (hmem (2, 0, true, true))
      (inner_rootVec_self he _) (inner_rootVec_self he _) (by rw [hbv]; simp)
    obtain ⟨g2, hg2, e2⟩ := exists_apply_eq_neg_inner_smul (hmem _) (hmem (4, 2, true, true))
      (inner_rootVec_self he _) (inner_rootVec_self he _) (by rw [hwb]; exact hω)
    obtain ⟨g3, hg3, e3⟩ := exists_apply_eq_neg_inner_smul (hmem _) (hmem (0, 0, true, true))
      (inner_rootVec_self he _) (inner_rootVec_self he _) (by rw [hvw]; simp)
    set G := g3 * g2 * g1
    have hG : G ∈ lineReflectionGroup L := mul_mem (mul_mem hg3 hg2) hg1
    have eG : G v = omega • v := by
      rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, e1, map_smul, e2, map_smul, map_smul, e3, hbv, hwb, hvw, smul_smul,
        smul_smul]
      congr 1; ring
    set R := lineReflection (ℂ ∙ v)
    have hR : R ∈ lineReflectionGroup L := Subgroup.subset_closure ⟨_, hmem _, rfl⟩
    have eR : R v = (-1 : ℂ) • v := by
      rw [lineReflection_apply_of_mem (Submodule.mem_span_singleton_self _), neg_one_smul]
    have eGG : (G * G) v = (omega ^ 2) • v := by
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eG, map_smul, eG, smul_smul, sq]
    have eRG : ∀ {a : ℂ} {H : V ≃ₗᵢ[ℂ] V}, H v = a • v → (R * H) v = (-a) • v := fun h => by
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, h, map_smul, eR, smul_smul]
      congr 1; ring
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, one_mem _, by simp⟩
    · exact ⟨R, hR, eR⟩
    · exact ⟨G, hG, eG⟩
    · exact ⟨R * G, mul_mem hR hG, eRG eG⟩
    · exact ⟨G * G, mul_mem hG hG, eGG⟩
    · exact ⟨R * (G * G), mul_mem hR (mul_mem hG hG), eRG eGG⟩

theorem ncard_scalars_j35 [FiniteDimensional ℂ V] :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (j5Lattice e)),
      g (rootVec e (0, 0, true, true)) = c • rootVec e (0, 0, true, true)}.ncard = 6 := by
  rw [scalars_j35 he, ncard_units_eisenstein]

theorem orthonormal_j35Frame : Orthonormal ℂ ![e 1, omega • e 2] := by
  have ho := orthonormal_iff_ite.mp he
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [inner_smul_left, inner_smul_right, ho, -inner_self_eq_norm_sq_to_K, mul_comm omega,
      conj_omega_mul_omega]

/-- The lines orthogonal to `v = π e₀` form `B₂` on `e₁, ω e₂`. -/
theorem orthLines_j35 [FiniteDimensional ℂ V] (hspan : Submodule.span ℂ (Set.range e) = ⊤) :
    orthLines (latticeLines (j5Lattice e)) (rootVec e (0, 0, true, true)) =
      bLines ![e 1, omega • e 2] 2 := by
  have hπ2 : piJ ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 piJ_ne_zero) two_ne_zero
  have hm : ∀ s : Bool, rootVec e (1, 1, s, true) =
      (piJ ^ 2 / 2) • (e 1 - (if s then (-1 : ℂ) else 1) • (omega • e 2)) := by
    intro s
    have hc : ∀ k, j35Coords (1, 1, s, true) k =
        ![zero, ⟨0, 1, 1, 0⟩, signed s ⟨-1, -1, 0, 1⟩] k := by
      intro k; cases s <;> fin_cases k <;> rfl
    simp only [rootVec, tripleVec, vecOfCoords, Fin.sum_univ_three, hc]
    have h1 : (tau + omega) / 2 * (omega + tau) = (tau + omega) ^ 2 / 2 := by ring
    cases s <;> simp [signed, toC, TauEisCoords.neg, TauEisCoords.zero, piJ]
    · rw [h1, show (tau + omega) / 2 * (1 + omega + -(omega * tau)) =
          -((tau + omega) ^ 2 / 2 * omega) by linear_combination ((tau + omega) / 2) * omega_sq,
        smul_sub, smul_smul, neg_smul,
        sub_eq_add_neg]
    · rw [h1, show (tau + omega) / 2 * (-1 + -omega + omega * tau) = (tau + omega) ^ 2 / 2 * omega
        by linear_combination (-(tau + omega) / 2) * omega_sq, smul_smul]
  have v43 : ℂ ∙ rootVec e (1, 1, true, true) = ℂ ∙ (e 1 - (-1 : ℂ) • (omega • e 2)) := by
    rw [hm]; simp only [↓reduceIte]; rw [span_smul_of_ne_zero hπ2]
  have v44 : ℂ ∙ rootVec e (1, 1, false, true) = ℂ ∙ (e 1 - (1 : ℂ) • (omega • e 2)) := by
    rw [hm]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [span_smul_of_ne_zero hπ2]
  have v17 : ℂ ∙ rootVec e (0, 1, true, true) = ℂ ∙ e 1 := by
    rw [rootVec_axis, span_smul_of_ne_zero piJ_ne_zero]
  have v18 : ℂ ∙ rootVec e (0, 2, true, true) = ℂ ∙ (omega • e 2) := by
    rw [rootVec_axis, span_smul_of_ne_zero piJ_ne_zero, span_smul_of_ne_zero omega_ne_zero]
  have horth : ∀ p, rootVec e (0, 0, true, true) ∈ (ℂ ∙ rootVec e p)ᗮ ↔
      tripleInner (j35Coords p) (j35Coords (0, 0, true, true)) = TauEisCoords.zero := fun p => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, rootVec, rootVec, inner_tripleVec he]
    constructor
    · intro h; apply toC_injective; rw [toC_zero]; linear_combination 2 * h
    · intro h; rw [h, toC_zero, zero_div]
  have hO : ∀ p : J35Param, p.IsCanonical →
      tripleInner (j35Coords p) (j35Coords (0, 0, true, true)) = TauEisCoords.zero →
      ℂ ∙ rootVec e p ∈ orthLines (j35Lines e) (rootVec e (0, 0, true, true)) :=
    fun p hp h => ⟨⟨⟨p, hp⟩, rfl⟩, (horth p).mpr h⟩
  rw [latticeLines_eq_j35Lines he hspan]
  apply le_antisymm
  · rintro _ ⟨⟨⟨p, hp⟩, rfl⟩, hv⟩
    rcases j35Coords_orth p hp ((horth p).mp hv) with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨0, v17.symm⟩
    · exact Or.inr ⟨1, v18.symm⟩
    · exact Or.inl ⟨0, 1, by decide, -1, by norm_num, v43⟩
    · exact Or.inl ⟨0, 1, by decide, 1, by norm_num, v44⟩
  · rintro _ (⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨i, rfl⟩)
    · have h43 := hO (1, 1, true, true) (by decide) (by decide)
      have h44 := hO (1, 1, false, true) (by decide) (by decide)
      rw [v43] at h43
      rw [v44] at h44
      rcases eq_one_or_neg_one_of_sq hζ with rfl | rfl <;> fin_cases h <;> fin_cases j
      · exact absurd rfl hhj
      · simpa using h44
      · rw [span_eq_of_eq_smul (k := -1) (v := e 1 - (1 : ℂ) • (omega • e 2)) (by norm_num)
          (by simp)]
        exact h44
      · exact absurd rfl hhj
      · exact absurd rfl hhj
      · simpa using h43
      · rw [span_eq_of_eq_smul (k := 1) (v := e 1 - (-1 : ℂ) • (omega • e 2)) (by norm_num)
          (by simp; abel)]
        exact h43
      · exact absurd rfl hhj
    · fin_cases i
      · have := hO (0, 1, true, true) (by decide) (by decide); rwa [v17] at this
      · have := hO (0, 2, true, true) (by decide) (by decide); rwa [v18] at this

/-- **The order of `W(J₃⁽⁵⁾)`** is `2160` [LT, Theorem 8.41]. -/
theorem card_j35 [FiniteDimensional ℂ V] (hspan : Submodule.span ℂ (Set.range e) = ⊤) :
    Nat.card (lineReflectionGroup (latticeLines (j5Lattice e))) = 2160 := by
  have : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_j5 he hspan]; norm_num)
  have := finite_lineReflectionGroup (finite_j5Lines he) isLineSystem_latticeLines
    (isStarClosed_j5Lines he) (not_isDecomposable_j5Lines he) (sSup_j5Lines he hspan)
  rw [card_lineReflectionGroup isLineSystem_latticeLines (rootLines_j5 he hspan)
      (rootVec e (0, 0, true, true)),
    ncard_orbit_eq_mul (rootVec_ne_zero he _), orbit_j35 he hspan, ncard_j35 he hspan,
    ncard_scalars_j35 he, orthLines_j35 he hspan, card_bGroup (orthonormal_j35Frame he)]
  rfl

omit he in
/-- **The groups of type `J₃⁽⁵⁾`** have order `2160` [LT, Theorem 8.41]. -/
theorem card_of_isPrimGroup_j35 [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimGroup G .J35) : Nat.card G = 2160 := by
  obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
  obtain ⟨f, hf, hspan, hL⟩ := exists_j5Lattice_eq h3 hst hu
  rw [hL]
  exact card_j35 hf hspan

end Order

end ComplexReflectionGroup
