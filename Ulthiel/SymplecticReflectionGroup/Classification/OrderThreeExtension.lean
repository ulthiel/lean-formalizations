/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.OrderFiveLines

/-!
# No reflections of order three in dimension greater than four

Let `G` be a finite group of unitary maps commuting with the quaternionic structure `J`, acting
primitively on `V` with `dim_ℂ V > 4`. In [Coh80, Proposition 4.1] reflections of order three
are excluded in this case by [Huffman 1975, Theorem 2]. Here they are excluded directly from the
angles between roots.

Used for the classification of the primitive groups with `dim_ℂ V > 4`
(`SymplecticReflectionGroup.classification_high`). The argument is our own.

Let `ζ` be a primitive third root of unity and `R` the set of roots of the reflections of `G`
with eigenvalue `ζ`. By `SymplecticReflectionGroup.OrderThree.exists_pair_third_third`, `R`
contains roots `a, b` with `‖⟪a, b⟫‖² = ‖⟪J a, b⟫‖² = 1/3`. Let
`U = span {a, J a, b, J b}`, so `dim U ≤ 4`.

Let `d ∈ R` with `d ∉ U`, and let `p` be the reflection with root `a`. For a root `c ∈ U` the
value `‖⟪c, d⟫‖²` is `0` or `1/3`, since the value `1` would put `d` into `U`
(`SymplecticReflectionGroup.OrderThree.pair_mem`). Write `x₁ = ⟪a, d⟫`, `x₂ = ⟪J a, d⟫` and
`C = ⟪f, d⟫`, where `f` is the component of `b` orthogonal to `a` and `J a`. The inner products
of `d` with `b`, `p b` and `p⁻¹ b` are `C + A + B`, `C + ζ̄ A + ζ B` and `C + ζ A + ζ̄ B` with
`|A|² = |x₁|²/3`, `|B|² = |x₂|²/3`. By the orthogonality of the characters of a group of order
three, their squared norms add up to `|x₁|² + |x₂|² + 3 |C|²`; the same holds for `J b` with
`C' = ⟪J f, d⟫`. The vectors `a, J a, √3 f, √3 J f` are orthonormal, so Bessel's inequality
gives `|x₁|² + |x₂|² + 3 |C|² + 3 |C'|² < 1`, strictly since `d ∉ U`. A case analysis over these
finitely many values (`SymplecticReflectionGroup.OrderThree.ext_real`) leaves only
`x₁ = x₂ = C = C' = 0`, so `d` is orthogonal to `U`
(`SymplecticReflectionGroup.OrderThree.qorth_of_not_mem`).

Hence a root joined to a root in `U` lies in `U`. Since `R` is connected and spans `V`, `R` lies
in `U`, which contradicts `dim U ≤ 4 < dim V`
(`SymplecticReflectionGroup.OrderThree.false_of_isQRoot`). Together with the exclusion of the
orders four and five, every symplectic reflection in `G` has order two
(`SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two`).

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Huffman 1975] W. C. Huffman, *Linear groups containing an element with an eigenspace of
  codimension two*, J. Algebra 34 (1975), 260–287.
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

/-- Orthogonality of the characters of a group of order three. -/
theorem sum_three {w : ℂ} (h1 : w + conj w = -1) (h2 : w * conj w = 1) (A B C : ℂ) :
    ‖C + A + B‖ ^ 2 + ‖C + conj w * A + w * B‖ ^ 2 + ‖C + w * A + conj w * B‖ ^ 2 =
      3 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_add, map_mul, Complex.conj_conj]
  linear_combination (C * conj A + C * conj B + A * conj C + B * conj C +
      (A * conj B + B * conj A) * (w + conj w - 1)) * h1 +
    (2 * (A * conj A + B * conj B) - 2 * (A * conj B + B * conj A)) * h2

/-- The norm identity of a quaternion: `|ᾱ x + β̄ y|² + |-β x + α y|² = (|α|² + |β|²)(|x|² + |y|²)`. -/
theorem quat_norm (α β x y : ℂ) :
    ‖conj α * x + conj β * y‖ ^ 2 + ‖-(β * x) + α * y‖ ^ 2 =
      (‖α‖ ^ 2 + ‖β‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im]
  ring

/-- Sums of three values in `{0, 1/3}`. -/
theorem sum_third {v₀ v₁ v₂ : ℝ} (h₀ : v₀ = 0 ∨ v₀ = 1 / 3) (h₁ : v₁ = 0 ∨ v₁ = 1 / 3)
    (h₂ : v₂ = 0 ∨ v₂ = 1 / 3) :
    v₀ + v₁ + v₂ = 0 ∨ v₀ + v₁ + v₂ = 1 / 3 ∨ v₀ + v₁ + v₂ = 2 / 3 ∨ v₀ + v₁ + v₂ = 1 := by
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    · rw [h₀, h₁, h₂]; norm_num

/-- The real case analysis behind `qorth_of_not_mem`. -/
theorem ext_real {q₁ q₂ c c' v₀ v₁ v₂ w₀ w₁ w₂ : ℝ}
    (hq : (q₁ = 0 ∧ q₂ = 0) ∨ (q₁ = 1 / 3 ∧ q₂ = 0) ∨ (q₁ = 0 ∧ q₂ = 1 / 3) ∨
      (q₁ = 1 / 3 ∧ q₂ = 1 / 3))
    (hv₀ : v₀ = 0 ∨ v₀ = 1 / 3) (hv₁ : v₁ = 0 ∨ v₁ = 1 / 3) (hv₂ : v₂ = 0 ∨ v₂ = 1 / 3)
    (hw₀ : w₀ = 0 ∨ w₀ = 1 / 3) (hw₁ : w₁ = 0 ∨ w₁ = 1 / 3) (hw₂ : w₂ = 0 ∨ w₂ = 1 / 3)
    (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hS : v₀ + v₁ + v₂ = q₁ + q₂ + 3 * c) (hS' : w₀ + w₁ + w₂ = q₁ + q₂ + 3 * c')
    (hB : q₁ + q₂ + 3 * c + 3 * c' < 1)
    (hA : c = 0 → q₁ * q₂ = 0 → v₀ = (q₁ + q₂) / 3)
    (hA' : c' = 0 → q₁ * q₂ = 0 → w₀ = (q₁ + q₂) / 3)
    (hN : c = 0 → c' = 0 → v₀ + w₀ = 2 / 3 * (q₁ + q₂))
    (hZ : q₁ = 0 → q₂ = 0 → v₀ = c) (hZ' : q₁ = 0 → q₂ = 0 → w₀ = c') :
    q₁ = 0 ∧ q₂ = 0 ∧ c = 0 ∧ c' = 0 := by
  have hs := sum_third hv₀ hv₁ hv₂
  have hs' := sum_third hw₀ hw₁ hw₂
  rcases hq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> subst h₁ h₂
  · have e := hZ rfl rfl
    have e' := hZ' rfl rfl
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rcases hv₀ with h | h <;> [linarith; linarith]
    · rcases hw₀ with h | h <;> [linarith; linarith]
  all_goals exfalso
  · -- type `(1/3, 0)`
    have hc1 : 1 / 9 ≤ c := by
      by_contra h
      have h0 : c = 0 := by rcases hs with h' | h' | h' | h' <;> linarith
      have := hA h0 (by norm_num)
      rcases hv₀ with h'' | h'' <;> linarith
    have hc2 : 1 / 9 ≤ c' := by
      by_contra h
      have h0 : c' = 0 := by rcases hs' with h' | h' | h' | h' <;> linarith
      have := hA' h0 (by norm_num)
      rcases hw₀ with h'' | h'' <;> linarith
    linarith
  · -- type `(0, 1/3)`
    have hc1 : 1 / 9 ≤ c := by
      by_contra h
      have h0 : c = 0 := by rcases hs with h' | h' | h' | h' <;> linarith
      have := hA h0 (by norm_num)
      rcases hv₀ with h'' | h'' <;> linarith
    have hc2 : 1 / 9 ≤ c' := by
      by_contra h
      have h0 : c' = 0 := by rcases hs' with h' | h' | h' | h' <;> linarith
      have := hA' h0 (by norm_num)
      rcases hw₀ with h'' | h'' <;> linarith
    linarith
  · -- type `(1/3, 1/3)`
    have h0 : c = 0 := by rcases hs with h' | h' | h' | h' <;> linarith
    have h0' : c' = 0 := by rcases hs' with h' | h' | h' | h' <;> linarith
    have := hN h0 h0'
    rcases hv₀ with h | h <;> rcases hw₀ with h' | h' <;> linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- Bessel's identity for a finite orthonormal family. -/
theorem norm_sub_sum_sq {ι : Type*} {v : ι → V} (hv : Orthonormal ℂ v) (s : Finset ι) (x : V) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, ⟪v i, x⟫_ℂ * ⟪x, v j⟫_ℂ * ⟪v j, v i⟫_ℂ) =
      (∑ k ∈ s, ⟪v k, x⟫_ℂ * ⟪x, v k⟫_ℂ : ℂ) := hv.inner_left_right_finset
  have h₃ : ∀ z : ℂ, RCLike.re (z * conj z) = ‖z‖ ^ 2 := by
    intro z
    simp only [RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq ℂ, sub_add]
  simp only [@InnerProductSpace.norm_sq_eq_re_inner ℂ V, inner_sum, sum_inner]
  simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
    add_sub_cancel_right, sub_right_inj]
  simp only [map_sum, ← inner_conj_symm x, ← h₃]

/-- **Roots outside the plane of a `(1/3, 1/3)` pair.** Let `a, b` be roots of reflections of
order three with the same eigenvalue `ζ` and `‖⟪a, b⟫‖² = ‖⟪J a, b⟫‖² = 1/3`. Then every root
`d` with eigenvalue `ζ` outside `U = span {a, J a, b, J b}` is orthogonal to `U`. -/
theorem qorth_of_not_mem [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a b d : V} {ζ : ℂ}
    (hpa : IsQRoot J p a ζ) (hζ : ζ.re = -1 / 2) (hb : b ∈ roots J G ζ)
    (hd : d ∈ roots J G ζ) (hab : ‖⟪a, b⟫_ℂ‖ ^ 2 = 1 / 3) (hJab : ‖⟪J a, b⟫_ℂ‖ ^ 2 = 1 / 3)
    (hdU : d ∉ span ℂ ({a, J a, b, J b} : Set V)) :
    ⟪a, d⟫_ℂ = 0 ∧ ⟪J a, d⟫_ℂ = 0 ∧ ⟪b, d⟫_ℂ = 0 ∧ ⟪J b, d⟫_ℂ = 0 := by
  set U := span ℂ ({a, J a, b, J b} : Set V) with hU
  have haU : a ∈ U := subset_span (by simp)
  have hJaU : J a ∈ U := subset_span (by simp)
  have hbU : b ∈ U := subset_span (by simp)
  have hJbU : J b ∈ U := subset_span (by simp)
  have hpU : ∀ v ∈ U, p v ∈ U := fun v hv => by
    rw [hpa.2.2]
    exact add_mem (add_mem hv (smul_mem _ _ haU)) (smul_mem _ _ hJaU)
  have hpsU : ∀ v ∈ U, p.symm v ∈ U := fun v hv => by
    rw [hpa.symm.2.2]
    exact add_mem (add_mem hv (smul_mem _ _ haU)) (smul_mem _ _ hJaU)
  have ha1 : ‖a‖ = 1 := hpa.1
  have hpsG : p.symm ∈ G := G.inv_mem hp
  have hJJ : ∀ x y : V, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := fun x y =>
    QuaternionicStructure.inner_map_map J x y
  -- Values of roots in `U` against `d`.
  have hval : ∀ c ∈ roots J G ζ, c ∈ U → ‖⟪c, d⟫_ℂ‖ ^ 2 = 0 ∨ ‖⟪c, d⟫_ℂ‖ ^ 2 = 1 / 3 := by
    intro c hc hcU
    obtain ⟨q, hq, hqc⟩ := hc
    obtain ⟨q', hq', hqd⟩ := hd
    have hout : ‖⟪c, d⟫_ℂ‖ ^ 2 ≠ 1 := fun h =>
      hdU (eq_smul_of_sq_norm_inner hqc.1 hqd.1 h ▸ smul_mem _ _ hcU)
    rcases pair_mem hG hV hGJ hq hq' hqc hqd hζ with h | h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact absurd h.1 hout
    · exact Or.inl h.1
  -- The type of the pair `(a, d)`.
  have hq : (‖⟪a, d⟫_ℂ‖ ^ 2 = 0 ∧ ‖⟪J a, d⟫_ℂ‖ ^ 2 = 0) ∨
      (‖⟪a, d⟫_ℂ‖ ^ 2 = 1 / 3 ∧ ‖⟪J a, d⟫_ℂ‖ ^ 2 = 0) ∨
      (‖⟪a, d⟫_ℂ‖ ^ 2 = 0 ∧ ‖⟪J a, d⟫_ℂ‖ ^ 2 = 1 / 3) ∨
      (‖⟪a, d⟫_ℂ‖ ^ 2 = 1 / 3 ∧ ‖⟪J a, d⟫_ℂ‖ ^ 2 = 1 / 3) := by
    obtain ⟨q', hq', hqd⟩ := hd
    rcases pair_mem hG hV hGJ hp hq' hpa hqd hζ with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (eq_smul_of_sq_norm_inner ha1 hqd.1 h.1 ▸ smul_mem _ _ haU) hdU
    · exact absurd (eq_smul_of_sq_norm_inner (norm_map_of_norm ha1) hqd.1 h.2 ▸
        smul_mem _ _ hJaU) hdU
  -- Notation.
  set x₁ := ⟪a, d⟫_ℂ with hx₁
  set x₂ := ⟪J a, d⟫_ℂ with hx₂
  set α := ⟪a, b⟫_ℂ with hα
  set β := ⟪J a, b⟫_ℂ with hβ
  have hba : ⟪b, a⟫_ℂ = conj α := (inner_conj_symm b a).symm
  have hbJa : ⟪b, J a⟫_ℂ = conj β := (inner_conj_symm b (J a)).symm
  have hJba : ⟪J b, a⟫_ℂ = -β := by
    have := hJJ a (J b)
    rw [QuaternionicStructure.map_map, inner_neg_right] at this
    rw [← this]
  have hJbJa : ⟪J b, J a⟫_ℂ = α := hJJ b a
  set A := conj α * x₁ with hA
  set B := conj β * x₂ with hB
  set C := ⟪b, d⟫_ℂ - A - B with hC
  set A' := -β * x₁ with hA'
  set B' := α * x₂ with hB'
  set C' := ⟪J b, d⟫_ℂ - A' - B' with hC'
  have h1 : ζ + conj ζ = -1 := by
    apply Complex.ext <;> simp [hζ]
  have h2 : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj', hpa.2.1]
    simp
  -- The three translates of `b` and of `J b`.
  have e₁ : ⟪p b, d⟫_ℂ = C + conj ζ * A + ζ * B := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, inner_apply_of_isQRoot hpa.symm, Complex.conj_conj,
      hba, hbJa]
    simp only [hA, hB, hC, ← hx₁, ← hx₂]
    ring
  have e₂ : ⟪p.symm b, d⟫_ℂ = C + ζ * A + conj ζ * B := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
      inner_apply_of_isQRoot hpa, hba, hbJa]
    simp only [hA, hB, hC, ← hx₁, ← hx₂]
    ring
  have e₁' : ⟪p (J b), d⟫_ℂ = C' + conj ζ * A' + ζ * B' := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, inner_apply_of_isQRoot hpa.symm, Complex.conj_conj,
      hJba, hJbJa]
    simp only [hA', hB', hC', ← hx₁, ← hx₂]
    ring
  have e₂' : ⟪p.symm (J b), d⟫_ℂ = C' + ζ * A' + conj ζ * B' := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
      inner_apply_of_isQRoot hpa, hJba, hJbJa]
    simp only [hA', hB', hC', ← hx₁, ← hx₂]
    ring
  have e₀ : ⟪b, d⟫_ℂ = C + A + B := by simp only [hC]; ring
  have e₀' : ⟪J b, d⟫_ℂ = C' + A' + B' := by simp only [hC']; ring
  have nA : ‖A‖ ^ 2 = ‖x₁‖ ^ 2 / 3 := by
    rw [hA, norm_mul, mul_pow, Complex.norm_conj, hab]; ring
  have nB : ‖B‖ ^ 2 = ‖x₂‖ ^ 2 / 3 := by
    rw [hB, norm_mul, mul_pow, Complex.norm_conj, hJab]; ring
  have nA' : ‖A'‖ ^ 2 = ‖x₁‖ ^ 2 / 3 := by
    rw [hA', norm_mul, mul_pow, norm_neg, hJab]; ring
  have nB' : ‖B'‖ ^ 2 = ‖x₂‖ ^ 2 / 3 := by
    rw [hB', norm_mul, mul_pow, hab]; ring
  have hS : ‖⟪b, d⟫_ℂ‖ ^ 2 + ‖⟪p b, d⟫_ℂ‖ ^ 2 + ‖⟪p.symm b, d⟫_ℂ‖ ^ 2 =
      ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + 3 * ‖C‖ ^ 2 := by
    rw [e₀, e₁, e₂, sum_three h1 h2, nA, nB]; ring
  have hS' : ‖⟪J b, d⟫_ℂ‖ ^ 2 + ‖⟪p (J b), d⟫_ℂ‖ ^ 2 + ‖⟪p.symm (J b), d⟫_ℂ‖ ^ 2 =
      ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + 3 * ‖C'‖ ^ 2 := by
    rw [e₀', e₁', e₂', sum_three h1 h2, nA', nB']; ring
  -- Bessel's inequality for `a, J a, √3 f, √3 J f`.
  set f := b - α • a - β • J a with hf
  have haa : ⟪a, a⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ha1]; simp
  have hJaJa : ⟪J a, J a⟫_ℂ = 1 := inner_map_self_map ha1
  have haJa : ⟪a, J a⟫_ℂ = 0 := inner_self_map_eq_zero a
  have hJaa : ⟪J a, a⟫_ℂ = 0 := inner_map_self a
  have hbb : ⟪b, b⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_of_mem_roots hb]; simp
  have haf : ⟪a, f⟫_ℂ = 0 := by
    rw [hf, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, haa, haJa]
    ring
  have hJaf : ⟪J a, f⟫_ℂ = 0 := by
    rw [hf, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hJaa, hJaJa]
    ring
  have hfa : ⟪f, a⟫_ℂ = 0 := by rw [← inner_conj_symm, haf, map_zero]
  have hfJa : ⟪f, J a⟫_ℂ = 0 := by rw [← inner_conj_symm, hJaf, map_zero]
  have hcα : conj α * α = 1 / 3 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, hab]; norm_num
  have hcβ : conj β * β = 1 / 3 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, hJab]; norm_num
  have hff : ⟪f, f⟫_ℂ = 1 / 3 := by
    have e : ⟪f, f⟫_ℂ = ⟪f, b⟫_ℂ := by
      conv_lhs => rw [hf]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hfa, hfJa]
      ring
    rw [e, hf, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, hbb, ← hα, ← hβ,
      hcα, hcβ]
    norm_num
  have hJf : J f = J b - conj α • J a + conj β • a := by
    rw [hf, J.toLinearMap.map_sub, J.toLinearMap.map_sub]
    rw [QuaternionicStructure.map_smul, QuaternionicStructure.map_smul,
      QuaternionicStructure.map_map]
    module
  have haJf : ⟪a, J f⟫_ℂ = 0 := by
    have := hJJ (J a) f
    rw [QuaternionicStructure.map_map, inner_neg_left, hfJa, neg_eq_zero] at this
    exact this
  have hJaJf : ⟪J a, J f⟫_ℂ = 0 := by rw [hJJ, hfa]
  have hfJf : ⟪f, J f⟫_ℂ = 0 := inner_self_map_eq_zero f
  have hJff : ⟪J f, f⟫_ℂ = 0 := inner_map_self f
  have hJfa : ⟪J f, a⟫_ℂ = 0 := by rw [← inner_conj_symm, haJf, map_zero]
  have hJfJa : ⟪J f, J a⟫_ℂ = 0 := by rw [← inner_conj_symm, hJaJf, map_zero]
  have hJfJf : ⟪J f, J f⟫_ℂ = 1 / 3 := by rw [hJJ, hff]
  have hfd : ⟪f, d⟫_ℂ = C := by
    rw [hf, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
  have hJfd : ⟪J f, d⟫_ℂ = C' := by
    rw [hJf, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
      Complex.conj_conj, Complex.conj_conj]
    simp only [hC', hA', hB', ← hx₁, ← hx₂]
    ring
  have hs3 : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  set v : Fin 4 → V := ![a, J a, (Real.sqrt 3 : ℂ) • f, (Real.sqrt 3 : ℂ) • J f] with hv
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [hv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons,
        inner_smul_left, inner_smul_right, haa, hJaJa, haJa, hJaa, haf, hJaf, hfa, hfJa, hff,
        haJf, hJaJf, hfJf, hJff, hJfa, hJfJa, hJfJf, Complex.conj_ofReal, mul_zero,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    all_goals linear_combination (1 / 3 : ℂ) * hs3
  have hfU : f ∈ U := sub_mem (sub_mem hbU (smul_mem _ _ haU)) (smul_mem _ _ hJaU)
  have hJfU : J f ∈ U := by
    rw [hJf]; exact add_mem (sub_mem hJbU (smul_mem _ _ hJaU)) (smul_mem _ _ haU)
  have hvU : ∀ i, v i ∈ U := by
    intro i
    fin_cases i
    · exact haU
    · exact hJaU
    · exact smul_mem _ _ hfU
    · exact smul_mem _ _ hJfU
  have hnorm3 : ∀ z : ℂ, ‖(Real.sqrt 3 : ℂ) * z‖ ^ 2 = 3 * ‖z‖ ^ 2 := fun z => by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num)]
  have hlt : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + 3 * ‖C‖ ^ 2 + 3 * ‖C'‖ ^ 2 < 1 := by
    by_contra hle
    have hsum : ∑ i, ‖⟪v i, d⟫_ℂ‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + 3 * ‖C‖ ^ 2 + 3 * ‖C'‖ ^ 2 := by
      simp only [Fin.sum_univ_four, hv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        inner_smul_left, Complex.conj_ofReal, hfd, hJfd, hnorm3]
      ring
    have hbes := norm_sub_sum_sq hon Finset.univ d
    rw [hsum, norm_of_mem_roots hd] at hbes
    have h0 : ‖d - ∑ i, ⟪v i, d⟫_ℂ • v i‖ ^ 2 ≤ 0 := by rw [hbes]; linarith
    have h00 : d - ∑ i, ⟪v i, d⟫_ℂ • v i = 0 := by
      have := le_antisymm h0 (sq_nonneg _)
      simpa using this
    apply hdU
    rw [sub_eq_zero] at h00
    rw [h00]
    exact sum_mem fun i _ => smul_mem _ _ (hvU i)
  -- The real case analysis.
  have sq0 : ∀ z : ℂ, ‖z‖ ^ 2 = 0 → z = 0 := fun z h => by simpa using h
  have hA0 : x₁ = 0 → A = 0 := fun h => by rw [hA, h, mul_zero]
  have hB0 : x₂ = 0 → B = 0 := fun h => by rw [hB, h, mul_zero]
  have hA0' : x₁ = 0 → A' = 0 := fun h => by rw [hA', h, mul_zero]
  have hB0' : x₂ = 0 → B' = 0 := fun h => by rw [hB', h, mul_zero]
  have hAf : ‖C‖ ^ 2 = 0 → ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2 = 0 →
      ‖⟪b, d⟫_ℂ‖ ^ 2 = (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) / 3 := fun hc hq0 => by
    rw [e₀, sq0 C hc, zero_add]
    rcases mul_eq_zero.mp hq0 with h | h
    · rw [hA0 (sq0 _ h), zero_add, nB, h]; ring
    · rw [hB0 (sq0 _ h), add_zero, nA, h]; ring
  have hAf' : ‖C'‖ ^ 2 = 0 → ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2 = 0 →
      ‖⟪J b, d⟫_ℂ‖ ^ 2 = (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) / 3 := fun hc hq0 => by
    rw [e₀', sq0 C' hc, zero_add]
    rcases mul_eq_zero.mp hq0 with h | h
    · rw [hA0' (sq0 _ h), zero_add, nB', h]; ring
    · rw [hB0' (sq0 _ h), add_zero, nA', h]; ring
  have hNf : ‖C‖ ^ 2 = 0 → ‖C'‖ ^ 2 = 0 →
      ‖⟪b, d⟫_ℂ‖ ^ 2 + ‖⟪J b, d⟫_ℂ‖ ^ 2 = 2 / 3 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := fun hc hc' => by
    rw [e₀, e₀', sq0 C hc, sq0 C' hc', zero_add, zero_add]
    have e : A' = -(β * x₁) := by rw [hA', neg_mul]
    have hq := quat_norm α β x₁ x₂
    rw [hab, hJab] at hq
    rw [hA, hB, e, hB', hq]
    ring
  have hZf : ‖x₁‖ ^ 2 = 0 → ‖x₂‖ ^ 2 = 0 → ‖⟪b, d⟫_ℂ‖ ^ 2 = ‖C‖ ^ 2 := fun h h' => by
    rw [e₀, hA0 (sq0 _ h), hB0 (sq0 _ h'), add_zero, add_zero]
  have hZf' : ‖x₁‖ ^ 2 = 0 → ‖x₂‖ ^ 2 = 0 → ‖⟪J b, d⟫_ℂ‖ ^ 2 = ‖C'‖ ^ 2 := fun h h' => by
    rw [e₀', hA0' (sq0 _ h), hB0' (sq0 _ h'), add_zero, add_zero]
  obtain ⟨k₁, k₂, k₃, k₄⟩ := ext_real hq (hval b hb hbU)
    (hval _ (map_mem_roots hGJ hp hb) (hpU b hbU))
    (hval _ (map_mem_roots hGJ hpsG hb) (hpsU b hbU))
    (hval _ (J_mem_roots hb) hJbU)
    (hval _ (map_mem_roots hGJ hp (J_mem_roots hb)) (hpU _ hJbU))
    (hval _ (map_mem_roots hGJ hpsG (J_mem_roots hb)) (hpsU _ hJbU))
    (sq_nonneg _) (sq_nonneg _) hS hS' hlt hAf hAf' hNf hZf hZf'
  have hx₁0 := sq0 _ k₁
  have hx₂0 := sq0 _ k₂
  refine ⟨hx₁0, hx₂0, ?_, ?_⟩
  · rw [e₀, sq0 C k₃, hA0 hx₁0, hB0 hx₂0]; ring
  · rw [e₀', sq0 C' k₄, hA0' hx₁0, hB0' hx₂0]; ring

/-- **No reflections of order three.** A finite group of unitary maps commuting with `J` which
acts primitively on `V` with `dim_ℂ V > 4` contains no reflection with eigenvalue `ζ`,
`Re ζ = -1/2`. -/
theorem false_of_isQRoot [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a : V} {ζ : ℂ}
    (hpa : IsQRoot J p a ζ) (hζ : ζ.re = -1 / 2) : False := by
  classical
  obtain ⟨x, hx, y, hy, hxy, hJxy⟩ := exists_pair_third_third hG (by omega) hGJ hp hpa hζ
  have hxR := hx
  obtain ⟨q, hq, hqx⟩ := hx
  set R := roots J G ζ with hR
  set U := span ℂ ({x, J x, y, J y} : Set V) with hU
  have hR0 : ∀ z ∈ R, z ≠ 0 := fun z hz => ne_zero_of_mem_roots hz
  have hRG : ∀ g ∈ G, ∀ z ∈ R, g z ∈ R := fun g hg z hz => map_mem_roots hGJ hg hz
  -- Every root lies in `U`.
  have hall : ∀ z, Relation.ReflTransGen (Adj R) x z → z ∈ U := by
    intro z h
    induction h with
    | refl => exact subset_span (by simp)
    | tail _ hwz ih =>
      rename_i w z' _
      by_contra hz
      obtain ⟨h1, h2, h3, h4⟩ :=
        qorth_of_not_mem hG hV hGJ hq hqx hζ hy hwz.2.1 hxy hJxy hz
      have hle : U ≤ (ℂ ∙ z')ᗮ := by
        rw [hU, span_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
        rcases hg with rfl | rfl | rfl | rfl <;> assumption
      have := hle ih
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
      exact hwz.2.2 this
  have hRU : R ⊆ U := fun z hz => hall z (reflTransGen_of_isPrimitive hG hR0 hRG hxR hz)
  -- The roots span `V`.
  have hspan : span ℂ R = ⊤ := by
    by_contra hspan
    refine hG (isImprimitive_of_map_eq (span ℂ R) ?_ hspan fun g hg => ?_)
    · exact fun h => hR0 x hxR ((span_eq_bot.mp h) x hxR)
    · rw [Submodule.map_span]
      congr 1
      ext v
      refine ⟨?_, fun hv => ⟨g.symm v, ?_, g.apply_symm_apply v⟩⟩
      · rintro ⟨w, hw, rfl⟩
        exact hRG g hg w hw
      · have := hRG _ (G.inv_mem hg) v hv
        rwa [LinearIsometryEquiv.coe_inv] at this
  have hUtop : U = ⊤ := eq_top_iff.mpr (hspan ▸ span_le.mpr hRU)
  have h4 := finrank_span_finset_le_card (R := ℂ) ({x, J x, y, J y} : Finset V)
  rw [Set.finrank] at h4
  have hc : ({x, J x, y, J y} : Finset V).card ≤ 4 := Finset.card_le_four
  have hfin : finrank ℂ U ≤ 4 := by
    have e : ((({x, J x, y, J y} : Finset V)) : Set V) = ({x, J x, y, J y} : Set V) := by
      push_cast; rfl
    rw [e] at h4
    exact h4.trans hc
  rw [hUtop, finrank_top] at hfin
  omega


/-- **Orders of symplectic reflections** (replacing [Coh80, Proposition 4.1] for
`dim_ℂ V > 4`). Let `G` be a finite group of unitary maps commuting
with `J` which acts primitively on `V` as a complex space, with `dim_ℂ V > 4`. Then every
symplectic reflection in `G` has order `2`. -/
theorem _root_.SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two [FiniteDimensional ℂ V]
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 4 < finrank ℂ V) (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {r : V ≃ₗᵢ[ℂ] V}
    (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r)) : orderOf r = 2 := by
  obtain ⟨h2, h3⟩ := orderOf_isSymplecticReflection_le_three hG hV hGJ hrG hr
  obtain ⟨a, ha, ζ, hζ1, hζn, hra, hrJa, hfix⟩ :=
    exists_root_of_isSymplecticReflection (hGJ r hrG) hr
  have hq : IsQRoot J r a ζ := isQRoot_of_root ha hζn hra hrJa hfix
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  have hm : ζ ^ orderOf r = 1 := by
    have e := (hq.pow (orderOf r)).apply_root
    rw [pow_orderOf_eq_one] at e
    have : (ζ ^ orderOf r - 1) • a = 0 := by rw [sub_smul, ← e, one_smul]; simp
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right ha0)
  by_contra hne
  have hk : orderOf r = 3 := by omega
  rw [hk] at hm
  have hq3 : ζ ^ 2 + ζ + 1 = 0 := by
    have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hm
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ1)
  have hre : ζ.re = -1 / 2 := by
    have h1 := congrArg Complex.re hq3
    have h2 := congrArg Complex.im hq3
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
      Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at h1 h2
    have hy : ζ.im * (2 * ζ.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hy with h | h
    · rw [h] at h1; nlinarith [sq_nonneg (ζ.re + 1 / 2)]
    · linarith
  exact false_of_isQRoot hG hV hGJ hrG hq hre

end OrderThree

end SymplecticReflectionGroup
