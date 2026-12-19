/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ComplexPrimitive
public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionicInner

/-!
# Orders of symplectic reflections in groups with primitive complexification

Let `G` be a finite group of unitary maps commuting with a quaternionic structure `J` on `V`,
acting primitively on `V` as a complex space. A symplectic reflection `p ∈ G` with root `a` and
eigenvalue `ζ` moves the root `b` of a second reflection `q` (eigenvalue `ξ`) to `q a`, and
`|⟪a, q a⟫_ℍ|² = 1 - 2 (1 - Re ξ) c (1 - c)` with `c = |⟪b, a⟫_ℍ|²` (`qangle_apply_self`).
Iterating the conjugation `q ↦ q p q⁻¹` inside the finite group `G` gives an eventually periodic
sequence of angles (`angleSeq`).

For `Re ζ = Re ξ = 0` (reflections of order `4`) the recursion is `e ↦ 2 e²` for `e = c - 1/2`,
so `c ∈ {0, 1/2, 1}` (`qangle_mem_of_re_eq_zero`). This excludes reflections of order `4` when
`dim_ℂ V > 4` (`false_of_isQRoot_re_eq_zero`), part of [Coh80, Proposition 4.1].

Used for `SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two`; the iterated conjugation
is also the tool for the orders three and five. The arguments are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Root data -/

/-- `r` is the symplectic reflection with unit root `a` and eigenvalue `ζ` on `a`:
`r v = v + (ζ - 1) ⟪a, v⟫ a + (ζ̄ - 1) ⟪J a, v⟫ J a`. -/
def IsQRoot (J : QuaternionicStructure V) (r : V → V) (a : V) (ζ : ℂ) : Prop :=
  ‖a‖ = 1 ∧ ‖ζ‖ = 1 ∧
    ∀ v, r v = v + ((ζ - 1) * ⟪a, v⟫_ℂ) • a + ((conj ζ - 1) * ⟪J a, v⟫_ℂ) • J a

theorem inner_self_map_eq_zero (a : V) : ⟪a, J a⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_map_self, map_zero]

theorem inner_map_self_map {a : V} (ha : ‖a‖ = 1) : ⟪J a, J a⟫_ℂ = 1 := by
  rw [QuaternionicStructure.inner_map_map, inner_self_of_norm ha]

/-- The normal form of `exists_root_of_isSymplecticReflection` gives root data. -/
theorem isQRoot_of_root {r : V ≃ₗᵢ[ℂ] V} {a : V} {ζ : ℂ} (ha : ‖a‖ = 1) (hζ : ‖ζ‖ = 1)
    (hra : r a = ζ • a) (hrJa : r (J a) = conj ζ • J a)
    (hfix : ∀ v, ⟪a, v⟫_ℂ = 0 → ⟪J a, v⟫_ℂ = 0 → r v = v) : IsQRoot J r a ζ := by
  refine ⟨ha, hζ, fun v => ?_⟩
  set w := v - ⟪a, v⟫_ℂ • a - ⟪J a, v⟫_ℂ • J a with hw
  have h1 : ⟪a, w⟫_ℂ = 0 := by
    simp only [hw, inner_sub_right, inner_smul_right, inner_self_of_norm ha,
      inner_self_map_eq_zero]; ring
  have h2 : ⟪J a, w⟫_ℂ = 0 := by
    simp only [hw, inner_sub_right, inner_smul_right, inner_map_self_map ha, inner_map_self]; ring
  have hv : v = w + ⟪a, v⟫_ℂ • a + ⟪J a, v⟫_ℂ • J a := by rw [hw]; abel
  have : r v = w + ⟪a, v⟫_ℂ • (ζ • a) + ⟪J a, v⟫_ℂ • (conj ζ • J a) := by
    conv_lhs => rw [hv]
    rw [map_add, map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, hra, hrJa,
      hfix w h1 h2]
  rw [this, hw]
  module

/-! ### The angle between a root and its image -/

theorem normSq_key (ξ α β : ℂ) (h : ξ.re ^ 2 + ξ.im ^ 2 = 1) :
    Complex.normSq (1 + (ξ - 1) * (α * conj α) + (conj ξ - 1) * (β * conj β)) +
        Complex.normSq ((ξ - 1) * α * -β + (conj ξ - 1) * β * α) =
      1 - 2 * (1 - ξ.re) * (Complex.normSq α + Complex.normSq β) *
        (1 - (Complex.normSq α + Complex.normSq β)) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  linear_combination (α.re * α.re + α.im * α.im + (β.re * β.re + β.im * β.im)) ^ 2 * h

/-- **The angle dynamics.** If `q` has root `b` and eigenvalue `ξ` and `a` is a unit vector, then
`|⟪a, q a⟫_ℍ|² = 1 - 2 k c (1 - c)` with `c = |⟪b, a⟫_ℍ|²` and `k = 1 - Re ξ`. -/
theorem qangle_apply_self {q : V → V} {b : V} {ξ : ℂ} (hq : IsQRoot J q b ξ) {a : V}
    (ha : ‖a‖ = 1) :
    qangle J a (q a) = 1 - 2 * (1 - ξ.re) * qangle J b a * (1 - qangle J b a) := by
  obtain ⟨hb, hξ, hqv⟩ := hq
  have hξ' : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
    have := Complex.sq_norm ξ
    rw [hξ, Complex.normSq_apply] at this; nlinarith
  have e1 : ⟪a, q a⟫_ℂ = 1 + (ξ - 1) * (⟪b, a⟫_ℂ * conj ⟪b, a⟫_ℂ) +
      (conj ξ - 1) * (⟪J b, a⟫_ℂ * conj ⟪J b, a⟫_ℂ) := by
    rw [hqv, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_of_norm ha, ← inner_conj_symm a b, ← inner_conj_symm a (J b)]
    ring
  have e2 : ⟪J a, q a⟫_ℂ = (ξ - 1) * ⟪b, a⟫_ℂ * -⟪J b, a⟫_ℂ +
      (conj ξ - 1) * ⟪J b, a⟫_ℂ * ⟪b, a⟫_ℂ := by
    rw [hqv, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_map_self, inner_map_swap a b, QuaternionicStructure.inner_map_map]
    ring
  simp only [qangle, Complex.sq_norm, e1, e2]
  exact normSq_key ξ _ _ hξ'

/-- **Pair dynamics, first coordinate.** With `x = |⟪a, b⟫|²` and `y = |⟪J a, b⟫|²`,
`|⟪a, q a⟫|² = (1 + (Re ξ - 1)(x + y))² + (Im ξ)² (x - y)²`. -/
theorem normSq_inner_apply_self {q : V → V} {b : V} {ξ : ℂ} (hq : IsQRoot J q b ξ) {a : V}
    (ha : ‖a‖ = 1) :
    ‖⟪a, q a⟫_ℂ‖ ^ 2 = (1 + (ξ.re - 1) * (‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪J a, b⟫_ℂ‖ ^ 2)) ^ 2 +
      ξ.im ^ 2 * (‖⟪a, b⟫_ℂ‖ ^ 2 - ‖⟪J a, b⟫_ℂ‖ ^ 2) ^ 2 := by
  obtain ⟨hb, hξ, hqv⟩ := hq
  have e1 : ⟪a, q a⟫_ℂ = 1 + (ξ - 1) * (Complex.normSq ⟪a, b⟫_ℂ : ℂ) +
      (conj ξ - 1) * (Complex.normSq ⟪J a, b⟫_ℂ : ℂ) := by
    rw [hqv, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_of_norm ha, ← Complex.mul_conj, ← Complex.mul_conj, ← inner_conj_symm a b,
      ← inner_conj_symm a (J b), inner_map_swap a b, map_neg, Complex.conj_conj]
    ring
  rw [e1, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply (1 + _ + _), Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Pair dynamics, second coordinate.** `|⟪J a, q a⟫|² = 4 (Im ξ)² x y`. -/
theorem normSq_inner_map_apply_self {q : V → V} {b : V} {ξ : ℂ} (hq : IsQRoot J q b ξ) (a : V) :
    ‖⟪J a, q a⟫_ℂ‖ ^ 2 = 4 * ξ.im ^ 2 * ‖⟪a, b⟫_ℂ‖ ^ 2 * ‖⟪J a, b⟫_ℂ‖ ^ 2 := by
  obtain ⟨hb, hξ, hqv⟩ := hq
  have e2 : ⟪J a, q a⟫_ℂ = (conj ξ - ξ) * (⟪b, a⟫_ℂ * ⟪J b, a⟫_ℂ) := by
    rw [hqv, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_map_self, inner_map_swap a b, QuaternionicStructure.inner_map_map]
    ring
  have hab : ‖⟪b, a⟫_ℂ‖ = ‖⟪a, b⟫_ℂ‖ := norm_inner_symm _ _
  have hJab : ‖⟪J b, a⟫_ℂ‖ = ‖⟪J a, b⟫_ℂ‖ := by rw [inner_map_swap a b, norm_neg]
  have hc : ‖conj ξ - ξ‖ ^ 2 = 4 * ξ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [e2, norm_mul, norm_mul, mul_pow, mul_pow, hc, hab, hJab]; ring

theorem norm_map_of_norm {a : V} (ha : ‖a‖ = 1) : ‖J a‖ = 1 := by rw [norm_map_J, ha]

theorem orthonormal_pair {a : V} (ha : ‖a‖ = 1) : Orthonormal ℂ ![a, J a] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [inner_self_map_eq_zero, inner_map_self, ha, norm_map_of_norm ha]

theorem qangle_nonneg (a b : V) : 0 ≤ qangle J a b := by unfold qangle; positivity

/-- Bessel's inequality: `|⟪a, b⟫_ℍ|² ≤ 1` for unit vectors. -/
theorem qangle_le_one {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : qangle J a b ≤ 1 := by
  have := (orthonormal_pair (J := J) ha).sum_inner_products_le (s := Finset.univ) (x := b)
  simpa [Fin.sum_univ_two, qangle, hb] using this

/-- Conjugation transports root data. -/
theorem IsQRoot.conj {r : V → V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) {g : V ≃ₗᵢ[ℂ] V}
    (hgJ : ∀ x, J (g x) = g (J x)) : IsQRoot J (fun v => g (r (g.symm v))) (g a) ζ := by
  obtain ⟨ha, hζ, hr⟩ := h
  refine ⟨by rw [LinearIsometryEquiv.norm_map, ha], hζ, fun v => ?_⟩
  have e1 : ⟪a, g.symm v⟫_ℂ = ⟪g a, v⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map g, LinearIsometryEquiv.apply_symm_apply]
  have e2 : ⟪J a, g.symm v⟫_ℂ = ⟪J (g a), v⟫_ℂ := by
    rw [hgJ, ← LinearIsometryEquiv.inner_map_map g, LinearIsometryEquiv.apply_symm_apply]
  simp only [hr, map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply,
    e1, e2, hgJ]

theorem IsQRoot.inner_root {r : V → V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) (v : V) :
    ⟪a, r v⟫_ℂ = ζ * ⟪a, v⟫_ℂ := by
  rw [h.2.2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_self_of_norm h.1, inner_self_map_eq_zero]; ring

theorem IsQRoot.inner_map_root {r : V → V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) (v : V) :
    ⟪J a, r v⟫_ℂ = conj ζ * ⟪J a, v⟫_ℂ := by
  rw [h.2.2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_map_self_map h.1, inner_map_self]; ring

/-- Two reflections with the same root compose to a reflection with the product eigenvalue. -/
theorem IsQRoot.comp {r s : V → V} {a : V} {ζ ξ : ℂ} (hr : IsQRoot J r a ζ)
    (hs : IsQRoot J s a ξ) : IsQRoot J (r ∘ s) a (ζ * ξ) := by
  refine ⟨hr.1, by rw [norm_mul, hr.2.1, hs.2.1, one_mul], fun v => ?_⟩
  rw [Function.comp_apply, hr.2.2 (s v), hs.inner_root, hs.inner_map_root, hs.2.2 v, map_mul]
  module

/-- The inverse of a reflection with eigenvalue `ζ` has eigenvalue `ζ̄`. -/
theorem IsQRoot.symm {r : V ≃ₗᵢ[ℂ] V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) :
    IsQRoot J r.symm a (conj ζ) := by
  set s : V → V := fun v => v + ((conj ζ - 1) * ⟪a, v⟫_ℂ) • a + ((ζ - 1) * ⟪J a, v⟫_ℂ) • J a
  have hs : IsQRoot J s a (conj ζ) :=
    ⟨h.1, by rw [Complex.norm_conj, h.2.1], fun v => by simp only [s, Complex.conj_conj]⟩
  have hc := h.comp hs
  rw [Complex.mul_conj, ← Complex.sq_norm, h.2.1] at hc
  refine ⟨h.1, by rw [Complex.norm_conj, h.2.1], fun v => ?_⟩
  have : r (s v) = v := by
    rw [← Function.comp_apply (f := r), hc.2.2]; simp [map_one]
  have e : r.symm v = s v := by
    conv_lhs => rw [← this]
    exact LinearIsometryEquiv.symm_apply_apply r (s v)
  rw [e]; simp only [s, Complex.conj_conj]

/-- A reflection with root `a` and eigenvalue `ζ` has root `J a` and eigenvalue `ζ̄`. -/
theorem IsQRoot.map_root {r : V → V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) :
    IsQRoot J r (J a) (conj ζ) := by
  refine ⟨norm_map_of_norm h.1, by rw [Complex.norm_conj, h.2.1], fun v => ?_⟩
  rw [h.2.2, QuaternionicStructure.map_map, Complex.conj_conj, inner_neg_left]
  module

theorem IsQRoot.pow {r : V ≃ₗᵢ[ℂ] V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) (k : ℕ) :
    IsQRoot J ⇑(r ^ k) a (ζ ^ k) := by
  induction k with
  | zero =>
    refine ⟨h.1, by simp, fun v => ?_⟩
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show (⇑(r ^ k * r) : V → V) = (r ^ k) ∘ r from
      LinearIsometryEquiv.coe_mul _ _]
    exact ih.comp h

theorem IsQRoot.apply_root {r : V → V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) : r a = ζ • a := by
  rw [h.2.2, inner_self_of_norm h.1, inner_map_self]; module

theorem IsQRoot.eq_one {r : V ≃ₗᵢ[ℂ] V} {a : V} (h : IsQRoot J r a 1) : r = 1 := by
  ext v; rw [h.2.2]; simp

/-! ### Iterated conjugation -/

section Iterate

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] {p q : V ≃ₗᵢ[ℂ] V}

/-- The sequence `q₀ = q`, `qₙ₊₁ = qₙ p qₙ⁻¹`. -/
def conjSeq (p q : V ≃ₗᵢ[ℂ] V) : ℕ → V ≃ₗᵢ[ℂ] V
  | 0 => q
  | n + 1 => conjSeq p q n * p * (conjSeq p q n)⁻¹

omit [Finite G] in
theorem conjSeq_mem (hp : p ∈ G) (hq : q ∈ G) (n : ℕ) : conjSeq p q n ∈ G := by
  induction n with
  | zero => exact hq
  | succ n ih => exact G.mul_mem (G.mul_mem ih hp) (G.inv_mem ih)

theorem conjSeq_comm (hpJ : ∀ x, J (p x) = p (J x)) (hqJ : ∀ x, J (q x) = q (J x)) (n : ℕ) :
    ∀ x, J (conjSeq p q n x) = conjSeq p q n (J x) := by
  induction n with
  | zero => exact hqJ
  | succ n ih =>
    intro x
    have hinv : ∀ y, J ((conjSeq p q n)⁻¹ y) = (conjSeq p q n)⁻¹ (J y) := by
      intro y
      apply (conjSeq p q n).injective
      rw [← ih]
      change J ((conjSeq p q n) ((conjSeq p q n).symm y)) =
        (conjSeq p q n) ((conjSeq p q n).symm (J y))
      simp
    simp only [conjSeq, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, hpJ, hinv]

/-- Roots of the iterated conjugates: `b₀ = b`, `bₙ₊₁ = qₙ a`. -/
def conjRoot (p q : V ≃ₗᵢ[ℂ] V) (a b : V) : ℕ → V
  | 0 => b
  | n + 1 => conjSeq p q n a

theorem isQRoot_conjSeq {a b : V} {ζ ξ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ξ)
    (hpJ : ∀ x, J (p x) = p (J x)) (hqJ : ∀ x, J (q x) = q (J x)) (n : ℕ) :
    IsQRoot J (conjSeq p q n) (conjRoot p q a b n) (if n = 0 then ξ else ζ) := by
  cases n with
  | zero => exact hqb
  | succ n =>
    rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero n))]
    exact hpa.conj (conjSeq_comm hpJ hqJ n)

/-- The sequence of roots is eventually periodic. -/
theorem exists_conjRoot_periodic (hp : p ∈ G) (hq : q ∈ G) (a b : V) :
    ∃ N M, N < M ∧ ∀ j, conjRoot p q a b (N + 1 + j) = conjRoot p q a b (M + 1 + j) := by
  obtain ⟨N, M, hNM, hNMeq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨conjSeq p q n, conjSeq_mem hp hq n⟩ : G))
  have heq : conjSeq p q N = conjSeq p q M := congrArg Subtype.val hNMeq
  have hall : ∀ j, conjSeq p q (N + j) = conjSeq p q (M + j) := by
    intro j
    induction j with
    | zero => simpa using heq
    | succ j ih =>
      show conjSeq p q (N + j) * p * (conjSeq p q (N + j))⁻¹ =
        conjSeq p q (M + j) * p * (conjSeq p q (M + j))⁻¹
      rw [ih]
  rcases lt_or_gt_of_ne hNM with h | h
  · exact ⟨N, M, h, fun j => by
      simp only [show N + 1 + j = (N + j) + 1 by omega, show M + 1 + j = (M + j) + 1 by omega,
        conjRoot, hall]⟩
  · exact ⟨M, N, h, fun j => by
      simp only [show N + 1 + j = (N + j) + 1 by omega, show M + 1 + j = (M + j) + 1 by omega,
        conjRoot, hall]⟩

/-- **Angle sequence.** With `cₙ = |⟪a, bₙ⟫_ℍ|²`, one has `c₀ = |⟪b, a⟫_ℍ|²`,
`cₙ₊₁ = 1 - 2 kₙ cₙ (1 - cₙ)` with `k₀ = 1 - Re ξ` and `kₙ = 1 - Re ζ` for `n ≥ 1`, and the
sequence is eventually periodic. -/
theorem angleSeq {a b : V} {ζ ξ : ℂ} (hp : p ∈ G) (hq : q ∈ G) (hpa : IsQRoot J p a ζ)
    (hqb : IsQRoot J q b ξ) (hpJ : ∀ x, J (p x) = p (J x)) (hqJ : ∀ x, J (q x) = q (J x)) :
    (∀ n, qangle J a (conjRoot p q a b (n + 1)) =
      1 - 2 * (1 - (if n = 0 then ξ else ζ).re) * qangle J a (conjRoot p q a b n) *
        (1 - qangle J a (conjRoot p q a b n))) ∧
    ∃ N M, N < M ∧ ∀ j, qangle J a (conjRoot p q a b (N + 1 + j)) =
      qangle J a (conjRoot p q a b (M + 1 + j)) := by
  refine ⟨fun n => ?_, ?_⟩
  · have h := qangle_apply_self (isQRoot_conjSeq hpa hqb hpJ hqJ n) hpa.1
    rw [qangle_comm (J := J) (conjRoot p q a b n) a] at h
    simpa [conjRoot] using h
  · obtain ⟨N, M, hNM, h⟩ := exists_conjRoot_periodic hp hq a b
    exact ⟨N, M, hNM, fun j => by rw [h]⟩

omit [Finite G] in
/-- The coordinates `xₙ = |⟪a, bₙ⟫|²`, `yₙ = |⟪J a, bₙ⟫|²` along the sequence of roots. -/
theorem coordSeq {a b : V} {ζ ξ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ξ)
    (hpJ : ∀ x, J (p x) = p (J x)) (hqJ : ∀ x, J (q x) = q (J x)) (n : ℕ) :
    ‖⟪a, conjRoot p q a b (n + 1)⟫_ℂ‖ ^ 2 =
        (1 + ((if n = 0 then ξ else ζ).re - 1) * (‖⟪a, conjRoot p q a b n⟫_ℂ‖ ^ 2 +
          ‖⟪J a, conjRoot p q a b n⟫_ℂ‖ ^ 2)) ^ 2 +
        (if n = 0 then ξ else ζ).im ^ 2 * (‖⟪a, conjRoot p q a b n⟫_ℂ‖ ^ 2 -
          ‖⟪J a, conjRoot p q a b n⟫_ℂ‖ ^ 2) ^ 2 ∧
    ‖⟪J a, conjRoot p q a b (n + 1)⟫_ℂ‖ ^ 2 = 4 * (if n = 0 then ξ else ζ).im ^ 2 *
        ‖⟪a, conjRoot p q a b n⟫_ℂ‖ ^ 2 * ‖⟪J a, conjRoot p q a b n⟫_ℂ‖ ^ 2 :=
  ⟨normSq_inner_apply_self (isQRoot_conjSeq hpa hqb hpJ hqJ n) hpa.1,
    normSq_inner_map_apply_self (isQRoot_conjSeq hpa hqb hpJ hqJ n) a⟩

end Iterate

/-! ### Reflections of order four -/

/-- If `cₙ₊₁ = 1 - 2 cₙ (1 - cₙ)` with `0 ≤ cₙ ≤ 1` and the sequence is eventually periodic,
then `c₀ ∈ {0, 1/2, 1}`: with `eₙ = cₙ - 1/2` one has `eₙ₊₁ = 2 eₙ²`, so `|eₙ|` decreases. -/
theorem mem_of_angle_four (c : ℕ → ℝ) (h0 : ∀ n, 0 ≤ c n) (h1 : ∀ n, c n ≤ 1)
    (hrec : ∀ n, c (n + 1) = 1 - 2 * c n * (1 - c n)) {N M : ℕ} (hNM : N < M)
    (hper : ∀ j, c (N + 1 + j) = c (M + 1 + j)) : c 0 = 0 ∨ c 0 = 1 / 2 ∨ c 0 = 1 := by
  set F : ℕ → ℝ := fun n => (c n - 1 / 2) ^ 2 with hF
  have hFrec : ∀ n, F (n + 1) = 4 * F n ^ 2 := fun n => by simp only [hF, hrec]; ring
  have hFle : ∀ n, F n ≤ 1 / 4 := fun n => by simp only [hF]; nlinarith [h0 n, h1 n]
  have hF0 : ∀ n, 0 ≤ F n := fun n => sq_nonneg _
  have hanti : Antitone F := antitone_nat_of_succ_le fun n => by
    rw [hFrec]; nlinarith [hFle n, hF0 n]
  have hfix : F (N + 2) = F (N + 1) := by
    refine le_antisymm (hanti (by omega)) ?_
    have := hper 0
    have e : F (M + 1) = F (N + 1) := by simp only [hF, ← this, add_zero]
    rw [← e]; exact hanti (by omega)
  have hP : ∀ n, (F (n + 1) = 0 ∨ F (n + 1) = 1 / 4) → (F n = 0 ∨ F n = 1 / 4) := by
    intro n h
    rw [hFrec] at h
    rcases h with h | h
    · left; nlinarith [hF0 n]
    · right; nlinarith [hF0 n, hFle n]
  have hN : F (N + 1) = 0 ∨ F (N + 1) = 1 / 4 := by
    have h := hFrec (N + 1)
    rw [show N + 1 + 1 = N + 2 by omega, hfix] at h
    rcases (by nlinarith [hF0 (N + 1)] : F (N + 1) * (4 * F (N + 1) - 1) = 0) |> mul_eq_zero.mp
      with h' | h'
    · exact Or.inl h'
    · right; linarith
  have hdown : ∀ d, d ≤ N + 1 → F (N + 1 - d) = 0 ∨ F (N + 1 - d) = 1 / 4 := by
    intro d
    induction d with
    | zero => intro _; simpa using hN
    | succ d ih =>
      intro hd
      have := ih (by omega)
      rw [show N + 1 - d = (N + 1 - (d + 1)) + 1 by omega] at this
      exact hP _ this
  have := hdown (N + 1) le_rfl
  rw [Nat.sub_self] at this
  simp only [hF] at this
  rcases this with h | h
  · right; left; nlinarith
  · have : (c 0 - 0) * (c 0 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; right; linarith

/-- **Angles of reflections of order four.** If `p, q` in a finite group of unitary maps
commuting with `J` have roots `a, b` and eigenvalues `ζ, ξ` with `Re ζ = Re ξ = 0`, then
`|⟪b, a⟫_ℍ|² ∈ {0, 1/2, 1}`. -/
theorem qangle_mem_of_re_eq_zero {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] {p q : V ≃ₗᵢ[ℂ] V}
    (hp : p ∈ G) (hq : q ∈ G) {a b : V} {ζ ξ : ℂ} (hpa : IsQRoot J p a ζ)
    (hqb : IsQRoot J q b ξ) (hpJ : ∀ x, J (p x) = p (J x)) (hqJ : ∀ x, J (q x) = q (J x))
    (hζ : ζ.re = 0) (hξ : ξ.re = 0) :
    qangle J b a = 0 ∨ qangle J b a = 1 / 2 ∨ qangle J b a = 1 := by
  obtain ⟨hrec, N, M, hNM, hper⟩ := angleSeq hp hq hpa hqb hpJ hqJ
  have hroot : ∀ n, ‖conjRoot p q a b n‖ = 1 := fun n => (isQRoot_conjSeq hpa hqb hpJ hqJ n).1
  have := mem_of_angle_four (fun n => qangle J a (conjRoot p q a b n))
    (fun n => qangle_nonneg _ _) (fun n => qangle_le_one hpa.1 (hroot n))
    (fun n => by rw [hrec n]; split_ifs <;> simp [hζ, hξ]) hNM hper
  simpa [conjRoot, qangle_comm (J := J) a b] using this

/-! ### Blocks -/

/-- Let `G` be primitive and let `U` be a subspace such that each `g U` lies in `U` or in `Uᗮ`.
Then `U` is `0` or `V`. -/
theorem eq_bot_or_eq_top_of_le [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (U : Submodule ℂ V)
    (hU : ∀ g ∈ G, U.map (linMap g) ≤ U ∨ U.map (linMap g) ≤ Uᗮ) : U = ⊥ ∨ U = ⊤ := by
  refine eq_bot_or_eq_top_of_commute hG U fun g hg => ?_
  set W := U.map (linMap g)
  refine (commute_starProjection (A := (W.starProjection : End ℂ V)) (K := U) ?_ ?_).symm
  · intro x hx
    rcases hU g hg with h | h
    · exact h (W.starProjection_apply_mem x)
    · have : x ∈ Wᗮ := (Submodule.mem_orthogonal W x).mpr fun w hw =>
        Submodule.inner_left_of_mem_orthogonal hx (h hw)
      change W.starProjection x ∈ U
      rw [(Submodule.starProjection_apply_eq_zero_iff W).mpr this]
      exact zero_mem _
  · intro x hx
    rcases hU g hg with h | h
    · have : x ∈ Wᗮ := Submodule.orthogonal_le h hx
      change W.starProjection x ∈ Uᗮ
      rw [(Submodule.starProjection_apply_eq_zero_iff W).mpr this]
      exact zero_mem _
    · exact h (W.starProjection_apply_mem x)

/-! ### Four-dimensional pieces -/

section Piece

variable {a b d : V}

/-- The span of `a, J a, b, J b`. -/
noncomputable def piece (J : QuaternionicStructure V) (a b : V) : Submodule ℂ V :=
  span ℂ {a, J a, b, J b}

theorem inner_map_left_map (x y : V) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ :=
  QuaternionicStructure.inner_map_map J x y

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem sum_vals {s₁ s₂ S : ℝ} (h : s₁ + s₂ = S) (hS : S ≤ 1)
    (h1 : s₁ = 0 ∨ s₁ = 1 / 2 ∨ s₁ = 1) (h2 : s₂ = 0 ∨ s₂ = 1 / 2 ∨ s₂ = 1) :
    S = 0 ∨ S = 1 ∨ (S = 1 / 2 ∧ s₁ ≠ s₂) := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> subst h1 h2 <;> subst h <;>
    revert hS <;> norm_num

/-- **Pieces of order-four reflections.** Let `a, b` be unit vectors with `|⟪a, b⟫_ℍ|² = 1/2`
and let `d` be a unit vector such that `|⟪b, d⟫_ℍ|²` and `|⟪b, d - 2 P_a d⟫_ℍ|²` lie in
`{0, 1/2, 1}` and `|⟪a, d⟫_ℍ|² ∈ {0, 1/2, 1}`. Then `d` lies in the span `U` of `a, J a, b, J b`
or in `Uᗮ`. -/
theorem mem_piece_or_mem_orthogonal (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (hab : qangle J a b = 1 / 2)
    (had : qangle J a d = 0 ∨ qangle J a d = 1 / 2 ∨ qangle J a d = 1)
    (h1 : qangle J b d = 0 ∨ qangle J b d = 1 / 2 ∨ qangle J b d = 1)
    (h2 : qangle J b (d - (2 * ⟪a, d⟫_ℂ) • a - (2 * ⟪J a, d⟫_ℂ) • J a) = 0 ∨
      qangle J b (d - (2 * ⟪a, d⟫_ℂ) • a - (2 * ⟪J a, d⟫_ℂ) • J a) = 1 / 2 ∨
      qangle J b (d - (2 * ⟪a, d⟫_ℂ) • a - (2 * ⟪J a, d⟫_ℂ) • J a) = 1) :
    d ∈ piece J a b ∨ d ∈ (piece J a b)ᗮ := by
  set β₁ := ⟪a, b⟫_ℂ
  set β₂ := ⟪J a, b⟫_ℂ
  set w := b - β₁ • a - β₂ • J a with hw
  have hbw : b = β₁ • a + β₂ • J a + w := by rw [hw]; abel
  have hJb : J b = conj β₁ • J a - conj β₂ • a + J w := by
    rw [hbw, J.map_add, J.map_add, J.map_smul, J.map_smul, QuaternionicStructure.map_map]
    simp only [smul_neg]; abel
  have hβ : Complex.normSq β₁ + Complex.normSq β₂ = 1 / 2 := by
    rw [← hab, qangle, Complex.sq_norm, Complex.sq_norm]
  -- inner products with `w`
  have haa := inner_self_of_norm ha
  have hJaJa := inner_map_self_map (J := J) ha
  have haJa := inner_self_map_eq_zero (J := J) a
  have hJaa := inner_map_self (J := J) a
  have haw : ⟪a, w⟫_ℂ = 0 := by
    simp only [hw, inner_sub_right, inner_smul_right, haa, haJa, β₁]; ring
  have hJaw : ⟪J a, w⟫_ℂ = 0 := by
    simp only [hw, inner_sub_right, inner_smul_right, hJaJa, hJaa, β₂]; ring
  have hwa : ⟪w, a⟫_ℂ = 0 := by rw [← inner_conj_symm, haw, map_zero]
  have hwJa : ⟪w, J a⟫_ℂ = 0 := by rw [← inner_conj_symm, hJaw, map_zero]
  have haJw : ⟪a, J w⟫_ℂ = 0 := by
    rw [QuaternionicStructure.inner_map_right, hJaw, map_zero, neg_zero]
  have hJaJw : ⟪J a, J w⟫_ℂ = 0 := by rw [inner_map_left_map, hwa]
  have hww : ⟪w, w⟫_ℂ = 1 / 2 := by
    have e : ⟪w, w⟫_ℂ = ⟪w, b⟫_ℂ := by
      conv_rhs => rw [hbw]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hwa, hwJa]; ring
    have e2 : ⟪w, b⟫_ℂ = 1 - β₁ * conj β₁ - β₂ * conj β₂ := by
      rw [hw, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
        inner_self_of_norm hb, show ⟪a, b⟫_ℂ = β₁ from rfl, show ⟪J a, b⟫_ℂ = β₂ from rfl]
      ring
    have hβ' : (Complex.normSq β₁ : ℂ) + Complex.normSq β₂ = 1 / 2 := by
      rw [← Complex.ofReal_add, hβ]; norm_num
    rw [e, e2, Complex.mul_conj, Complex.mul_conj]
    linear_combination -hβ'
  have hJwJw : ⟪J w, J w⟫_ℂ = 1 / 2 := by rw [inner_map_left_map, hww]
  have hwJw : ⟪w, J w⟫_ℂ = 0 := inner_self_map_eq_zero w
  have hJww : ⟪J w, w⟫_ℂ = 0 := inner_map_self w
  -- coordinates of `d`
  set x₁ := ⟪a, d⟫_ℂ
  set x₂ := ⟪J a, d⟫_ℂ
  set y₁ := ⟪w, d⟫_ℂ
  set y₂ := ⟪J w, d⟫_ℂ
  set A := conj β₁ * x₁ + conj β₂ * x₂
  set B := β₁ * x₂ - β₂ * x₁
  have hbd : ⟪b, d⟫_ℂ = A + y₁ := by
    rw [hbw, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
  have hJbd : ⟪J b, d⟫_ℂ = B + y₂ := by
    rw [hJb, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_conj,
      Complex.conj_conj]
  have hba : ⟪b, a⟫_ℂ = conj β₁ := by rw [← inner_conj_symm]
  have hbJa : ⟪b, J a⟫_ℂ = conj β₂ := by rw [← inner_conj_symm]
  have hJba : ⟪J b, a⟫_ℂ = -β₂ := by rw [inner_map_swap]
  have hJbJa : ⟪J b, J a⟫_ℂ = β₁ := by rw [inner_map_left_map]
  have hbD : ⟪b, d - (2 * x₁) • a - (2 * x₂) • J a⟫_ℂ = -A + y₁ := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hbd, hba, hbJa]
    simp only [A]; ring
  have hJbD : ⟪J b, d - (2 * x₁) • a - (2 * x₂) • J a⟫_ℂ = -B + y₂ := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hJbd, hJba, hJbJa]
    simp only [B]; ring
  have hs1 : qangle J b d = Complex.normSq (A + y₁) + Complex.normSq (B + y₂) := by
    rw [qangle, Complex.sq_norm, Complex.sq_norm, hbd, hJbd]
  have hs2 : qangle J b (d - (2 * x₁) • a - (2 * x₂) • J a) =
      Complex.normSq (-A + y₁) + Complex.normSq (-B + y₂) := by
    rw [qangle, Complex.sq_norm, Complex.sq_norm, hbD, hJbD]
  have hqa : qangle J a d = Complex.normSq x₁ + Complex.normSq x₂ := by
    rw [qangle, Complex.sq_norm, Complex.sq_norm]
  have hAB : Complex.normSq A + Complex.normSq B = 1 / 2 * qangle J a d := by
    rw [hqa, ← hβ]
    simp only [A, B, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have hsum : qangle J b d + qangle J b (d - (2 * x₁) • a - (2 * x₂) • J a) =
      qangle J a d + 2 * (Complex.normSq y₁ + Complex.normSq y₂) := by
    rw [hs1, hs2]
    have : Complex.normSq (A + y₁) + Complex.normSq (B + y₂) + Complex.normSq (-A + y₁) +
        Complex.normSq (-B + y₂) = 2 * (Complex.normSq A + Complex.normSq B) +
          2 * (Complex.normSq y₁ + Complex.normSq y₂) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im]; ring
    linarith
  -- the residual
  set r := d - x₁ • a - x₂ • J a - (2 * y₁) • w - (2 * y₂) • J w with hr
  have hrr : ⟪r, r⟫_ℂ = 1 - (Complex.normSq x₁ + Complex.normSq x₂) -
      2 * (Complex.normSq y₁ + Complex.normSq y₂) := by
    have hra : ⟪a, r⟫_ℂ = 0 := by
      simp only [hr, inner_sub_right, inner_smul_right, haa, haJa, haw, haJw]; ring
    have hrJa : ⟪J a, r⟫_ℂ = 0 := by
      simp only [hr, inner_sub_right, inner_smul_right, hJaa, hJaJa, hJaw, hJaJw]; ring
    have hrw : ⟪w, r⟫_ℂ = 0 := by
      simp only [hr, inner_sub_right, inner_smul_right, hwa, hwJa, hww, hwJw]; ring
    have hrJw : ⟪J w, r⟫_ℂ = 0 := by
      simp only [hr, inner_sub_right, inner_smul_right, hJww, hJwJw,
        show ⟪J w, a⟫_ℂ = 0 by rw [← inner_conj_symm, haJw, map_zero],
        show ⟪J w, J a⟫_ℂ = 0 by rw [← inner_conj_symm, hJaJw, map_zero]]; ring
    have hlin : ∀ z : V, ⟪r, z⟫_ℂ = ⟪d, z⟫_ℂ - conj x₁ * ⟪a, z⟫_ℂ - conj x₂ * ⟪J a, z⟫_ℂ -
        conj (2 * y₁) * ⟪w, z⟫_ℂ - conj (2 * y₂) * ⟪J w, z⟫_ℂ := fun z => by
      rw [hr]; simp only [inner_sub_left, inner_smul_left]
    rw [hlin r, hra, hrJa, hrw, hrJw]
    have hdr : ⟪d, r⟫_ℂ = 1 - x₁ * conj x₁ - x₂ * conj x₂ - 2 * y₁ * conj y₁ -
        2 * y₂ * conj y₂ := by
      rw [hr]
      simp only [inner_sub_right, inner_smul_right, inner_self_of_norm hd]
      rw [show ⟪d, a⟫_ℂ = conj x₁ from (inner_conj_symm _ _).symm,
        show ⟪d, J a⟫_ℂ = conj x₂ from (inner_conj_symm _ _).symm,
        show ⟪d, w⟫_ℂ = conj y₁ from (inner_conj_symm _ _).symm,
        show ⟪d, J w⟫_ℂ = conj y₂ from (inner_conj_symm _ _).symm]
    rw [hdr]
    linear_combination -(Complex.mul_conj x₁) - Complex.mul_conj x₂ - 2 * Complex.mul_conj y₁ -
      2 * Complex.mul_conj y₂
  have hS1 : qangle J a d + 2 * (Complex.normSq y₁ + Complex.normSq y₂) ≤ 1 := by
    have h0 : (0 : ℝ) ≤ (⟪r, r⟫_ℂ).re := by simpa using inner_self_nonneg (𝕜 := ℂ) (x := r)
    rw [hrr] at h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re] at h0
    norm_num at h0
    rw [hqa]; linarith
  have hy₁ := Complex.normSq_nonneg y₁
  have hy₂ := Complex.normSq_nonneg y₂
  have hx₁ := Complex.normSq_nonneg x₁
  have hx₂ := Complex.normSq_nonneg x₂
  -- membership in the piece and its complement
  have hwU : w ∈ piece J a b := by
    rw [hw]
    exact sub_mem (sub_mem (subset_span (by simp)) (smul_mem _ _ (subset_span (by simp))))
      (smul_mem _ _ (subset_span (by simp)))
  have hJwU : J w ∈ piece J a b := by
    have : J w = J b - conj β₁ • J a + conj β₂ • a := by rw [hJb]; abel
    rw [this]
    exact add_mem (sub_mem (subset_span (by simp)) (smul_mem _ _ (subset_span (by simp))))
      (smul_mem _ _ (subset_span (by simp)))
  have caseU : qangle J a d + 2 * (Complex.normSq y₁ + Complex.normSq y₂) = 1 →
      d ∈ piece J a b := by
    intro h1'
    rw [hqa] at h1'
    have : ⟪r, r⟫_ℂ = 0 := by
      rw [hrr]
      have : ((Complex.normSq x₁ : ℂ) + Complex.normSq x₂) +
          2 * ((Complex.normSq y₁ : ℂ) + Complex.normSq y₂) = 1 := by exact_mod_cast h1'
      linear_combination -this
    have hr0 : r = 0 := inner_self_eq_zero.mp this
    have hd' : d = x₁ • a + x₂ • J a + (2 * y₁) • w + (2 * y₂) • J w := by
      rw [← sub_eq_zero, ← hr0, hr]; abel
    rw [hd']
    exact add_mem (add_mem (add_mem (smul_mem _ _ (subset_span (by simp)))
      (smul_mem _ _ (subset_span (by simp)))) (smul_mem _ _ hwU)) (smul_mem _ _ hJwU)
  have caseO : qangle J a d + 2 * (Complex.normSq y₁ + Complex.normSq y₂) = 0 →
      d ∈ (piece J a b)ᗮ := by
    intro h0
    have ex₁ : x₁ = 0 := Complex.normSq_eq_zero.mp (by rw [hqa] at h0; linarith)
    have ex₂ : x₂ = 0 := Complex.normSq_eq_zero.mp (by rw [hqa] at h0; linarith)
    have ey₁ : y₁ = 0 := Complex.normSq_eq_zero.mp (by rw [hqa] at h0; linarith)
    have ey₂ : y₂ = 0 := Complex.normSq_eq_zero.mp (by rw [hqa] at h0; linarith)
    have hbd0 : ⟪b, d⟫_ℂ = 0 := by rw [hbd, ey₁]; simp [A, ex₁, ex₂]
    have hJbd0 : ⟪J b, d⟫_ℂ = 0 := by rw [hJbd, ey₂]; simp [B, ex₁, ex₂]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [ex₁, ex₂, hbd0, hJbd0]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul z x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hA0 := Complex.normSq_nonneg A
  have hB0 := Complex.normSq_nonneg B
  rcases sum_vals hsum hS1 h1 h2 with hS | hS | ⟨hS, hne⟩
  · exact Or.inr (caseO hS)
  · exact Or.inl (caseU hS)
  · exfalso
    apply hne
    rcases had with ha0 | ha0 | ha0
    · have eA : A = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
      have eB : B = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
      rw [hs1, hs2, eA, eB, neg_zero]
    · have ey₁ : y₁ = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have ey₂ : y₂ = 0 := Complex.normSq_eq_zero.mp (by linarith)
      rw [hs1, hs2, ey₁, ey₂, add_zero, add_zero, add_zero, add_zero, Complex.normSq_neg,
        Complex.normSq_neg]
    · linarith

end Piece

/-! ### No reflections of order four in rank at least three -/

theorem qangle_map_map {h : V ≃ₗᵢ[ℂ] V} (hJ : ∀ x, J (h x) = h (J x)) (x y : V) :
    qangle J (h x) (h y) = qangle J x y := by
  rw [qangle, qangle, hJ, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

/-- A unit vector `b` with `|⟪a, b⟫_ℍ|² = 1` lies on the quaternionic line of `a`. -/
theorem eq_of_qangle_eq_one {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : qangle J a b = 1) :
    b = ⟪a, b⟫_ℂ • a + ⟪J a, b⟫_ℂ • J a := by
  set r := b - ⟪a, b⟫_ℂ • a - ⟪J a, b⟫_ℂ • J a with hr
  have hra : ⟪a, r⟫_ℂ = 0 := by
    simp only [hr, inner_sub_right, inner_smul_right, inner_self_of_norm ha,
      inner_self_map_eq_zero]; ring
  have hrJa : ⟪J a, r⟫_ℂ = 0 := by
    simp only [hr, inner_sub_right, inner_smul_right, inner_map_self_map ha, inner_map_self]; ring
  have hrr : ⟪r, r⟫_ℂ = ⟪b, r⟫_ℂ := by
    have hlin : ∀ z : V, ⟪r, z⟫_ℂ = ⟪b, z⟫_ℂ - conj ⟪a, b⟫_ℂ * ⟪a, z⟫_ℂ -
        conj ⟪J a, b⟫_ℂ * ⟪J a, z⟫_ℂ := fun z => by
      rw [hr]; simp only [inner_sub_left, inner_smul_left]
    rw [hlin r, hra, hrJa]; ring
  have hbr : ⟪b, r⟫_ℂ = 0 := by
    rw [hr]
    simp only [inner_sub_right, inner_smul_right, inner_self_of_norm hb]
    rw [show ⟪b, a⟫_ℂ = conj ⟪a, b⟫_ℂ from (inner_conj_symm _ _).symm,
      show ⟪b, J a⟫_ℂ = conj ⟪J a, b⟫_ℂ from (inner_conj_symm _ _).symm]
    have h' : (Complex.normSq ⟪a, b⟫_ℂ : ℂ) + Complex.normSq ⟪J a, b⟫_ℂ = 1 := by
      rw [qangle, Complex.sq_norm, Complex.sq_norm] at h; exact_mod_cast h
    linear_combination -(Complex.mul_conj ⟪a, b⟫_ℂ) - Complex.mul_conj ⟪J a, b⟫_ℂ - h'
  have : r = 0 := inner_self_eq_zero.mp (by rw [hrr, hbr])
  rw [← sub_eq_zero, ← this, hr]; abel

/-- In a primitive group with `dim_ℂ V > 2`, every unit vector `a` has an image `g a` with
`|⟪a, g a⟫_ℍ|² ∉ {0, 1}`. -/
theorem exists_qangle_ne [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {a : V} (ha : ‖a‖ = 1) :
    ∃ g ∈ G, qangle J a (g a) ≠ 0 ∧ qangle J a (g a) ≠ 1 := by
  by_contra! hcon
  set U := span ℂ ({a, J a} : Set V)
  have hmap : ∀ g ∈ G, U.map (linMap g) = span ℂ {g a, J (g a)} := by
    intro g hg
    rw [Submodule.map_span, Set.image_pair, linMap_apply, linMap_apply, hGJ g hg]
  have hle : ∀ g ∈ G, U.map (linMap g) ≤ U ∨ U.map (linMap g) ≤ Uᗮ := by
    intro g hg
    have hga : ‖g a‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ha]
    rw [hmap g hg]
    by_cases h0 : qangle J a (g a) = 0
    · right
      have e1 : ⟪a, g a⟫_ℂ = 0 := by
        rw [qangle] at h0
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
          (by nlinarith [sq_nonneg ‖⟪a, g a⟫_ℂ‖, sq_nonneg ‖⟪J a, g a⟫_ℂ‖]))
      have e2 : ⟪J a, g a⟫_ℂ = 0 := by
        rw [qangle] at h0
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
          (by nlinarith [sq_nonneg ‖⟪a, g a⟫_ℂ‖, sq_nonneg ‖⟪J a, g a⟫_ℂ‖]))
      rw [span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      induction hu using Submodule.span_induction with
      | mem y hy =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact e1
        · exact e2
        · rw [QuaternionicStructure.inner_map_right, e2, map_zero, neg_zero]
        · rw [inner_map_left_map, ← inner_conj_symm, e1, map_zero]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul z x _ hx => rw [inner_smul_left, hx, mul_zero]
    · left
      have he := eq_of_qangle_eq_one ha hga (hcon g hg h0)
      have hgaU : g a ∈ U := by
        rw [he]; exact add_mem (smul_mem _ _ (subset_span (by simp)))
          (smul_mem _ _ (subset_span (by simp)))
      have hJgaU : J (g a) ∈ U := by
        rw [he, J.map_add, J.map_smul, J.map_smul, QuaternionicStructure.map_map]
        exact add_mem (smul_mem _ _ (subset_span (by simp)))
          (smul_mem _ _ (neg_mem (subset_span (by simp))))
      rw [span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [hgaU, hJgaU]
  rcases eq_bot_or_eq_top_of_le hG U hle with h | h
  · have : a ∈ U := subset_span (by simp)
    rw [h, Submodule.mem_bot] at this
    rw [this, norm_zero] at ha; exact zero_ne_one ha
  · classical
    have := finrank_span_finset_le_card (R := ℂ) ({a, J a} : Finset V)
    rw [Set.finrank, Finset.coe_insert, Finset.coe_singleton,
      show span ℂ ({a, J a} : Set V) = U from rfl, h, finrank_top] at this
    have h2 := Finset.card_le_two (a := a) (b := J a)
    omega

/-- If `Re ζ = 0`, then `p² v = v - 2 ⟪a, v⟫ a - 2 ⟪J a, v⟫ J a`. -/
theorem IsQRoot.apply_apply_of_re_eq_zero {p : V → V} {a : V} {ζ : ℂ} (h : IsQRoot J p a ζ)
    (hζ : ζ.re = 0) (v : V) :
    p (p v) = v - (2 * ⟪a, v⟫_ℂ) • a - (2 * ⟪J a, v⟫_ℂ) • J a := by
  obtain ⟨ha, hζn, hp⟩ := h
  have hsq : ζ * ζ = -1 := by
    have := Complex.sq_norm ζ
    rw [hζn, Complex.normSq_apply, hζ] at this
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hζ]; nlinarith
  have hsq' : conj ζ * conj ζ = -1 := by rw [← map_mul, hsq, map_neg, map_one]
  have e1 : ⟪a, p v⟫_ℂ = ζ * ⟪a, v⟫_ℂ := by
    rw [hp, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_of_norm ha, inner_self_map_eq_zero]; ring
  have e2 : ⟪J a, p v⟫_ℂ = conj ζ * ⟪J a, v⟫_ℂ := by
    rw [hp, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_map_self_map ha, inner_map_self]; ring
  rw [hp (p v), e1, e2, hp v]
  have k1 : (ζ - 1) * ⟪a, v⟫_ℂ + (ζ - 1) * (ζ * ⟪a, v⟫_ℂ) = -(2 * ⟪a, v⟫_ℂ) := by
    linear_combination ⟪a, v⟫_ℂ * hsq
  have k2 : (conj ζ - 1) * ⟪J a, v⟫_ℂ + (conj ζ - 1) * (conj ζ * ⟪J a, v⟫_ℂ) =
      -(2 * ⟪J a, v⟫_ℂ) := by
    linear_combination ⟪J a, v⟫_ℂ * hsq'
  linear_combination (norm := module) k1 • a + k2 • J a

/-- **No reflections of order four** (part of [Coh80, Proposition 4.1]). Let `G` be a finite
group of unitary maps commuting with `J` which acts primitively on `V` as a complex space, with
`dim_ℂ V > 4`. Then `G` contains no symplectic reflection whose eigenvalue `ζ` has `Re ζ = 0`,
that is, no reflection of order `4`.

The roots of the conjugates of such a reflection `p` have angles `0, 1/2, 1`
(`qangle_mem_of_re_eq_zero`). For an image `b = g a` of the root `a` with angle `1/2`, every
image of `a` lies in the span `U` of `a, J a, b, J b` or in `Uᗮ`
(`mem_piece_or_mem_orthogonal`, using also `p²`), so the translates of `U` form a system of
imprimitivity. -/
theorem false_of_isQRoot_re_eq_zero [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    [Finite G] (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a : V} {ζ : ℂ}
    (hpa : IsQRoot J p a ζ) (hζ : ζ.re = 0) : False := by
  have ha := hpa.1
  have hconj : ∀ h ∈ G, IsQRoot J (h * p * h⁻¹) (h a) ζ := fun h hh => hpa.conj (hGJ h hh)
  have hmemc : ∀ h ∈ G, h * p * h⁻¹ ∈ G := fun h hh => G.mul_mem (G.mul_mem hh hp) (G.inv_mem hh)
  -- angles between images of `a`
  have F1 : ∀ h₁ ∈ G, ∀ h₂ ∈ G, qangle J (h₁ a) (h₂ a) = 0 ∨ qangle J (h₁ a) (h₂ a) = 1 / 2 ∨
      qangle J (h₁ a) (h₂ a) = 1 := fun h₁ hh₁ h₂ hh₂ =>
    qangle_mem_of_re_eq_zero (hmemc h₂ hh₂) (hmemc h₁ hh₁) (hconj h₂ hh₂) (hconj h₁ hh₁)
      (hGJ _ (hmemc h₂ hh₂)) (hGJ _ (hmemc h₁ hh₁)) hζ hζ
  obtain ⟨g, hg, hg0, hg1⟩ := exists_qangle_ne hG (by omega) hGJ ha
  have hab : qangle J a (g a) = 1 / 2 := by
    have := F1 1 G.one_mem g hg
    simp only [LinearIsometryEquiv.coe_one, id_eq] at this
    tauto
  set b := g a with hb
  have hbn : ‖b‖ = 1 := by rw [hb, LinearIsometryEquiv.norm_map, ha]
  set U := piece J a b
  -- every image of `a` lies in `U` or `Uᗮ`
  have F5 : ∀ h ∈ G, h a ∈ U ∨ h a ∈ Uᗮ := by
    intro h hh
    have hd : ‖h a‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ha]
    have h2 := F1 g hg (p * p * h) (G.mul_mem (G.mul_mem hp hp) hh)
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at h2
    rw [hpa.apply_apply_of_re_eq_zero hζ] at h2
    have h0 := F1 1 G.one_mem h hh
    simp only [LinearIsometryEquiv.coe_one, id_eq] at h0
    exact mem_piece_or_mem_orthogonal ha hbn hd hab h0 (F1 g hg h hh) h2
  -- `U` and `Uᗮ` are stable under `J`
  have hUJ : ∀ x ∈ U, J x ∈ U := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact subset_span (by simp)
      · rw [QuaternionicStructure.map_map]; exact neg_mem (subset_span (by simp))
      · exact subset_span (by simp)
      · rw [QuaternionicStructure.map_map]; exact neg_mem (subset_span (by simp))
    | zero => simp
    | add x y _ _ hx hy => rw [J.map_add]; exact add_mem hx hy
    | smul z x _ hx => rw [J.map_smul]; exact smul_mem _ _ hx
  have hUJ' : ∀ x ∈ Uᗮ, J x ∈ Uᗮ := by
    intro x hx
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    rw [QuaternionicStructure.inner_map_right,
      Submodule.inner_right_of_mem_orthogonal (hUJ u hu) hx, map_zero, neg_zero]
  have hle : ∀ h ∈ G, U.map (linMap h) ≤ U ∨ U.map (linMap h) ≤ Uᗮ := by
    intro h hh
    have hmap : U.map (linMap h) = span ℂ {h a, J (h a), h b, J (h b)} := by
      simp only [U, piece, Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
        linMap_apply, hGJ h hh]
    have hhb : h b = (h * g) a := rfl
    have Fa := F5 h hh
    have Fb := F5 (h * g) (G.mul_mem hh hg)
    rw [← hhb] at Fb
    have hq : qangle J (h a) (h b) = 1 / 2 := by rw [qangle_map_map (hGJ h hh), hab]
    rw [hmap]
    rcases Fa with Fa | Fa <;> rcases Fb with Fb | Fb
    · left
      rw [span_le]; intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [Fa, hUJ _ Fa, Fb, hUJ _ Fb]
    · exfalso
      have e1 := Submodule.inner_right_of_mem_orthogonal Fa Fb
      have e2 := Submodule.inner_right_of_mem_orthogonal (hUJ _ Fa) Fb
      rw [qangle, e1, e2] at hq; norm_num at hq
    · exfalso
      have e1 := Submodule.inner_left_of_mem_orthogonal Fb Fa
      have e2 := Submodule.inner_left_of_mem_orthogonal Fb (hUJ' _ Fa)
      rw [qangle, e1, e2] at hq; norm_num at hq
    · right
      rw [span_le]; intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [Fa, hUJ' _ Fa, Fb, hUJ' _ Fb]
  rcases eq_bot_or_eq_top_of_le hG U hle with h | h
  · have : a ∈ U := subset_span (by simp)
    rw [h, Submodule.mem_bot] at this
    rw [this, norm_zero] at ha; exact zero_ne_one ha
  · classical
    have := finrank_span_finset_le_card (R := ℂ) ({a, J a, b, J b} : Finset V)
    rw [Set.finrank, Finset.coe_insert, Finset.coe_insert, Finset.coe_insert,
      Finset.coe_singleton, show span ℂ ({a, J a, b, J b} : Set V) = U from rfl, h,
      finrank_top] at this
    have h4 : ({a, J a, b, J b} : Finset V).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      exact Nat.succ_le_succ (Finset.card_le_two)
    omega

/-! ### Complex pairs -/

theorem IsQRoot.apply_sub_mem {r : V → V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) (v : V)
    {U : Submodule ℂ V} (ha : a ∈ U) (hJa : J a ∈ U) : r v - v ∈ U := by
  have : r v - v = ((ζ - 1) * ⟪a, v⟫_ℂ) • a + ((conj ζ - 1) * ⟪J a, v⟫_ℂ) • J a := by
    rw [h.2.2]; abel
  rw [this]
  exact add_mem (smul_mem _ _ ha) (smul_mem _ _ hJa)

theorem IsQRoot.apply_eq_self {r : V → V} {a : V} {ζ : ℂ} (h : IsQRoot J r a ζ) {v : V}
    (h1 : ⟪a, v⟫_ℂ = 0) (h2 : ⟪J a, v⟫_ℂ = 0) : r v = v := by
  rw [h.2.2, h1, h2]; simp

theorem finrank_piece_le (a b : V) : finrank ℂ (piece J a b) ≤ 4 := by
  classical
  have := finrank_span_finset_le_card (R := ℂ) ({a, J a, b, J b} : Finset V)
  rw [Set.finrank, Finset.coe_insert, Finset.coe_insert, Finset.coe_insert,
    Finset.coe_singleton] at this
  refine this.trans ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  exact Nat.succ_le_succ Finset.card_le_two

/-- **Complex pairs.** Let `p, q` be unitary maps commuting with `J` with roots `a, b` and
eigenvalues `ζ, ζ̄`, and `⟪J a, b⟫ = 0`. Then `p q + (p q)⁻¹ = τ` on the span of `a, J a, b, J b`,
where `τ = 2 Re ζ + |ζ - 1|² |⟪a, b⟫|²`. -/
theorem add_symm_of_complexPair {p q : V ≃ₗᵢ[ℂ] V} (hpJ : ∀ x, J (p x) = p (J x))
    (hqJ : ∀ x, J (q x) = q (J x)) {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ)
    (hqb : IsQRoot J q b (conj ζ)) (hab : ⟪J a, b⟫_ℂ = 0) :
    ∀ v ∈ piece J a b, (p * q) v + (p * q).symm v =
      ((2 * ζ.re + (2 - 2 * ζ.re) * ‖⟪a, b⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • v := by
  have ha := hpa.1
  have hb := hqb.1
  have hζ : conj ζ * ζ = 1 := by rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hpa.2.1]; simp
  set β := ⟪a, b⟫_ℂ
  set τ : ℂ := ζ + conj ζ + (conj ζ - 1) * (ζ - 1) * (conj β * β) with hτ
  have hτr : (τ : ℂ) = ((2 * ζ.re + (2 - 2 * ζ.re) * ‖β‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : ζ + conj ζ = ((2 * ζ.re : ℝ) : ℂ) := by rw [Complex.add_conj]
    have e2 : (conj ζ - 1) * (ζ - 1) = ((2 - 2 * ζ.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_ofNat, ← e1]; linear_combination hζ
    rw [hτ, e1, e2, mul_comm (conj β), Complex.mul_conj, ← Complex.sq_norm]
    push_cast; ring
  have hτc : conj τ = τ := by rw [hτr, Complex.conj_ofReal]
  -- inner products
  have haa := inner_self_of_norm ha
  have hbb := inner_self_of_norm hb
  have hJaa : ⟪J a, a⟫_ℂ = 0 := inner_map_self a
  have hJbb : ⟪J b, b⟫_ℂ = 0 := inner_map_self b
  have hba : ⟪b, a⟫_ℂ = conj β := (inner_conj_symm _ _).symm
  have hJba : ⟪J b, a⟫_ℂ = 0 := by rw [← neg_neg ⟪J b, a⟫_ℂ, ← inner_map_swap a b, hab, neg_zero]
  have hps := hpa.symm
  have hqs := hqb.symm
  rw [Complex.conj_conj] at hqs
  have pa : p a = ζ • a := by rw [hpa.2.2, haa, hJaa]; module
  have pb : p b = b + ((ζ - 1) * β) • a := by rw [hpa.2.2, hab]; simp [β]
  have psa : p.symm a = conj ζ • a := by rw [hps.2.2, haa, hJaa]; module
  have psb : p.symm b = b + ((conj ζ - 1) * β) • a := by rw [hps.2.2, hab]; simp [β]
  have qa : q a = a + ((conj ζ - 1) * conj β) • b := by rw [hqb.2.2, hba, hJba]; simp
  have qsa : q.symm a = a + ((ζ - 1) * conj β) • b := by rw [hqs.2.2, hba, hJba]; simp
  have qb : q b = conj ζ • b := by rw [hqb.2.2, hbb, hJbb]; module
  have qsb : q.symm b = ζ • b := by rw [hqs.2.2, hbb, hJbb]; module
  set u := p * q
  have hus : ∀ v, u.symm v = q.symm (p.symm v) := fun v => rfl
  have hu : ∀ v, u v = p (q v) := fun v => rfl
  have hsymmJ : ∀ {r : V ≃ₗᵢ[ℂ] V}, (∀ x, J (r x) = r (J x)) → ∀ x, J (r.symm x) = r.symm (J x) :=
    fun {r} hr x => r.injective (by rw [← hr]; simp)
  have hJ : ∀ x, u (J x) + u.symm (J x) = J (u x + u.symm x) := fun x => by
    rw [hu, hu, hus, hus, J.map_add, hpJ, hqJ, hsymmJ hqJ, hsymmJ hpJ]
  have key_a : u a + u.symm a = τ • a := by
    rw [hu, hus, qa, map_add, LinearIsometryEquiv.map_smul, pa, pb, psa,
      LinearIsometryEquiv.map_smul, qsa]
    have h0 : (conj ζ - 1) * conj β + conj ζ * ((ζ - 1) * conj β) = 0 := by
      linear_combination conj β * hζ
    linear_combination (norm := module) h0 • b
  have key_b : u b + u.symm b = τ • b := by
    rw [hu, hus, qb, LinearIsometryEquiv.map_smul, pb, psb, map_add, LinearIsometryEquiv.map_smul,
      qsb, qsa]
    have h0 : conj ζ * ((ζ - 1) * β) + (conj ζ - 1) * β = 0 := by
      linear_combination β * hζ
    linear_combination (norm := module) h0 • a
  have key_J : ∀ x, u x + u.symm x = τ • x → u (J x) + u.symm (J x) = τ • J x := fun x h => by
    rw [hJ, h, J.map_smul, hτc]
  set U := piece J a b
  have haU : a ∈ U := subset_span (by simp)
  have hJaU : J a ∈ U := subset_span (by simp)
  have hbU : b ∈ U := subset_span (by simp)
  have hJbU : J b ∈ U := subset_span (by simp)
  have hkey : ∀ v ∈ U, u v + u.symm v = τ • v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [key_a, key_J _ key_a, key_b, key_J _ key_b]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, smul_add, ← hx, ← hy]; abel
    | smul z x _ hx =>
      rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, ← smul_add, hx, smul_comm]
  rw [← hτr]
  exact hkey

/-- **Complex pairs in primitive groups.** Let `p, q ∈ G` have roots `a, b` and eigenvalues
`ζ, ζ̄` with `⟪J a, b⟫ = 0`. Then `τ = 2 Re ζ + |ζ - 1|² |⟪a, b⟫|²` is a root of `tracePoly` if `G`
is primitive and `dim_ℂ V > 4`: by `add_symm_of_complexPair` and
`tracePoly_eq_zero_of_add_inv`. -/
theorem tracePoly_of_complexPair [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    [Finite G] (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G) (hpJ : ∀ x, J (p x) = p (J x))
    (hqJ : ∀ x, J (q x) = q (J x)) {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ)
    (hqb : IsQRoot J q b (conj ζ)) (hab : ⟪J a, b⟫_ℂ = 0) :
    ComplexReflectionGroup.tracePoly
      (2 * ζ.re + (2 - 2 * ζ.re) * ‖⟪a, b⟫_ℂ‖ ^ 2) = 0 := by
  have ha := hpa.1
  have hb := hqb.1
  set u := p * q
  have hu : ∀ v, u v = p (q v) := fun v => rfl
  set U := piece J a b
  have haU : a ∈ U := subset_span (by simp)
  have hJaU : J a ∈ U := subset_span (by simp)
  have hbU : b ∈ U := subset_span (by simp)
  have hJbU : J b ∈ U := subset_span (by simp)
  have hkey := add_symm_of_complexPair hpJ hqJ hpa hqb hab
  have hrange : ∀ v, u v - v ∈ U := fun v => by
    have : u v - v = (p (q v) - q v) + (q v - v) := by rw [hu]; abel
    rw [this]
    exact add_mem (hpa.apply_sub_mem _ haU hJaU) (hqb.apply_sub_mem _ hbU hJbU)
  have hfix : ∀ v ∈ Uᗮ, u v = v := fun v hv => by
    rw [hu, hqb.apply_eq_self (Submodule.inner_right_of_mem_orthogonal hbU hv)
        (Submodule.inner_right_of_mem_orthogonal hJbU hv),
      hpa.apply_eq_self (Submodule.inner_right_of_mem_orthogonal haU hv)
        (Submodule.inner_right_of_mem_orthogonal hJaU hv)]
  have hU0 : U ≠ ⊥ := fun h => by
    have := haU
    rw [h, Submodule.mem_bot] at this
    rw [this, norm_zero] at ha; exact zero_ne_one ha
  have hUV : finrank ℂ U < finrank ℂ V := (finrank_piece_le a b).trans_lt hV
  have h := tracePoly_eq_zero_of_add_inv hG (G.mul_mem hp hq) U hU0 hUV hfix hrange hkey
  rw [← ComplexReflectionGroup.ofReal_tracePoly] at h
  exact_mod_cast h

end SymplecticReflectionGroup
