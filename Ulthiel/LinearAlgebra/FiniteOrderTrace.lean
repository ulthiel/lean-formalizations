/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Ulthiel.LinearAlgebra.FiniteOrder

/-!
# Galois conjugates of traces

Let `g` be a linear map of finite order `m` on a finite-dimensional complex space. Its trace is a
sum of `m`-th roots of unity, so every Galois conjugate of the trace is the trace of a power of
`g` and has absolute value at most the dimension. We record this for quadratic irrationalities:
if `trace g = a + b √d` with `a, b, d` rational and `d` not a square, then `|a - b √d| ≤ dim V`.

For a root of unity `μ` and a rational polynomial `P` with `P(μ + μ⁻¹) = √d`, some power `μ^c`
gives `P(μ^c + μ^{-c}) = -√d` (`exists_pow_aeval_eq_neg`). The classification of the symplectic
reflection groups uses this to exclude angles between roots of reflections of order three
(`SymplecticReflectionGroup.OrderThree.complexPair_mem`).

Both statements rest on the standard fact that an automorphism of a cyclotomic field raises all
roots of unity to the same power; the arguments are our own.
-/

@[expose] public section

open Module Polynomial IntermediateField

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The trace of a power of a linear map of finite order has absolute value at most the
dimension. -/
theorem norm_trace_pow_le {g : End ℂ V} {m : ℕ} (hm : 0 < m) (hg : g ^ m = 1) (k : ℕ) :
    ‖LinearMap.trace ℂ V (g ^ k)‖ ≤ finrank ℂ V := by
  obtain ⟨S, n, hS, htr⟩ := exists_trace_pow_eq_sum hm hg
  have h0 := htr 0
  simp only [pow_zero, mul_one, LinearMap.trace_one] at h0
  rw [htr k]
  calc ‖∑ μ ∈ S, (n μ : ℂ) * μ ^ k‖ ≤ ∑ μ ∈ S, ‖(n μ : ℂ) * μ ^ k‖ := norm_sum_le _ _
    _ = ∑ μ ∈ S, (n μ : ℝ) := by
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [norm_mul, norm_pow, Complex.norm_eq_one_of_pow_eq_one (hS μ hμ) hm.ne', one_pow,
        mul_one, Complex.norm_natCast]
    _ = finrank ℂ V := by
      have := congrArg Complex.re h0
      simp only [Complex.natCast_re, Complex.re_sum] at this
      exact_mod_cast this.symm

/-- **Quadratic conjugates of traces.** Let `g` be a linear map of finite order on a
finite-dimensional complex space with `trace g = a + b s`, where `a, b, d ∈ ℚ`, `s² = d` and `d`
is not the square of a rational number. Then `|a - b s| ≤ dim V`: the Galois conjugate `a - b s`
of the trace is the trace of a power of `g`. -/
theorem norm_conj_trace_le {g : End ℂ V} {m : ℕ} (hm : 0 < m) (hg : g ^ m = 1) {a b d : ℚ}
    {s : ℂ} (hs : s ^ 2 = d) (hd : ∀ q : ℚ, q ^ 2 ≠ d)
    (htr : LinearMap.trace ℂ V g = a + b * s) : ‖(a : ℂ) - b * s‖ ≤ finrank ℂ V := by
  classical
  by_cases hb : b = 0
  · have := norm_trace_pow_le hm hg 1
    rw [pow_one, htr, hb] at this
    simpa [hb] using this
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨S, n, hS, htrk⟩ := exists_trace_pow_eq_sum hm hg
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  set F := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {m} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois (S := {m}) (K := ℚ) (L := F)
  have : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {m} ℚ F
  set ι := algebraMap F ℂ
  have hι : Function.Injective ι := ι.injective
  have hζK : ζ ∈ F := mem_adjoin_simple_self ℚ ζ
  set z : F := ⟨ζ, hζK⟩
  have hz : ι z = ζ := rfl
  -- every eigenvalue is a power of `ζ`
  choose e he using fun μ (hμ : μ ∈ S) => hζ.eq_pow_of_pow_eq_one (hS μ hμ)
  set T : F := ∑ μ ∈ S.attach, (n μ : F) * z ^ e μ.1 μ.2
  have hT : ι T = a + b * s := by
    rw [← htr, ← pow_one g, htrk 1, ← Finset.sum_attach S (fun μ => (n μ : ℂ) * μ ^ 1)]
    simp only [T, map_sum, map_mul, map_natCast, map_pow, hz]
    exact Finset.sum_congr rfl fun μ _ => by rw [(he μ.1 μ.2).2, pow_one]
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  set sK : F := (T - a) / b
  have hsK : ι sK = s := by
    simp only [sK, map_div₀, map_sub, hT, map_ratCast]
    have : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    field_simp; ring
  -- `sK` is not rational, so some automorphism moves it
  have hnot : sK ∉ (⊥ : IntermediateField ℚ F) := by
    intro h
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp h
    apply hd q
    have : ((q : ℂ)) = s := by rw [← hsK, ← hq]; simp
    have h2 : ((q ^ 2 : ℚ) : ℂ) = d := by push_cast; rw [this, hs]
    exact_mod_cast h2
  rw [IsGalois.mem_bot_iff_fixed] at hnot
  push Not at hnot
  obtain ⟨σ, hσ⟩ := hnot
  have hσs : σ sK = -sK := by
    have hsq : (σ sK) ^ 2 = sK ^ 2 := by
      have : sK ^ 2 = (d : F) := hι (by rw [map_pow, hsK, hs, map_ratCast])
      rw [← map_pow, this, map_ratCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact absurd h hσ
    · exact h
  -- `σ` acts on roots of unity by a power
  obtain ⟨c, -, hc⟩ := hζ.eq_pow_of_pow_eq_one (ξ := ι (σ z)) (by
    rw [← map_pow, ← map_pow]
    have : z ^ m = 1 := hι (by rw [map_pow, hz, hζ.pow_eq_one, map_one])
    rw [this, map_one, map_one])
  have hσz : σ z = z ^ c := hι (by rw [← hc, map_pow, hz])
  have hσT : ι (σ T) = LinearMap.trace ℂ V (g ^ c) := by
    rw [htrk c, ← Finset.sum_attach S (fun μ => (n μ : ℂ) * μ ^ c)]
    simp only [T, map_sum, map_mul, map_natCast, map_pow, hσz, hz]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← pow_mul, mul_comm c, pow_mul, (he μ.1 μ.2).2]
  have hσT' : ι (σ T) = a - b * s := by
    have hT' : T = a + b * sK := by simp only [sK]; field_simp; ring
    rw [hT', map_add, map_mul, map_ratCast, map_ratCast, hσs]
    simp only [map_add, map_mul, map_neg, map_ratCast, hsK]; ring
  rw [← hσT', hσT]
  exact norm_trace_pow_le hm hg c

/-- **Galois conjugation of `μ + μ⁻¹`.** Let `μ` be a root of unity and `P` a rational polynomial
with `P(μ + μ⁻¹) = s`, where `s² = d` for a rational non-square `d`. Then
`P(μ^c + μ^{-c}) = -s` for some `c`: an automorphism of the cyclotomic field moving `s` to `-s`
maps `μ` to a power `μ^c`. -/
theorem exists_pow_aeval_eq_neg {μ : ℂ} {m : ℕ} (hm : 0 < m) (hμ : μ ^ m = 1) (P : ℚ[X])
    {d : ℚ} {s : ℂ} (hs : s ^ 2 = d) (hd : ∀ q : ℚ, q ^ 2 ≠ d)
    (hP : aeval (μ + μ⁻¹) P = s) : ∃ c : ℕ, aeval (μ ^ c + (μ ^ c)⁻¹) P = -s := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  set F := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {m} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois (S := {m}) (K := ℚ) (L := F)
  have : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {m} ℚ F
  set ι := algebraMap F ℂ
  have hι : Function.Injective ι := ι.injective
  have hζK : ζ ∈ F := mem_adjoin_simple_self ℚ ζ
  set z : F := ⟨ζ, hζK⟩
  have hz : ι z = ζ := rfl
  obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one hμ
  set T : F := z ^ e + (z ^ e)⁻¹
  have hT : ι T = μ + μ⁻¹ := by simp only [T, map_add, map_inv₀, map_pow, hz, he]
  set sK : F := aeval T P
  have hsK : ι sK = s := by
    rw [← hP, ← hT, Polynomial.aeval_algebraMap_apply]
  have hnot : sK ∉ (⊥ : IntermediateField ℚ F) := by
    intro h
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp h
    apply hd q
    have : ((q : ℂ)) = s := by rw [← hsK, ← hq]; simp
    have h2 : ((q ^ 2 : ℚ) : ℂ) = d := by push_cast; rw [this, hs]
    exact_mod_cast h2
  rw [IsGalois.mem_bot_iff_fixed] at hnot
  push Not at hnot
  obtain ⟨σ, hσ⟩ := hnot
  have hσs : σ sK = -sK := by
    have hsq : (σ sK) ^ 2 = sK ^ 2 := by
      have : sK ^ 2 = (d : F) := hι (by rw [map_pow, hsK, hs, map_ratCast])
      rw [← map_pow, this, map_ratCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact absurd h hσ
    · exact h
  obtain ⟨c, -, hc⟩ := hζ.eq_pow_of_pow_eq_one (ξ := ι (σ z)) (by
    rw [← map_pow, ← map_pow]
    have : z ^ m = 1 := hι (by rw [map_pow, hz, hζ.pow_eq_one, map_one])
    rw [this, map_one, map_one])
  have hσz : σ z = z ^ c := hι (by rw [← hc, map_pow, hz])
  refine ⟨c, ?_⟩
  have hσT : ι (σ T) = μ ^ c + (μ ^ c)⁻¹ := by
    simp only [T, map_add, map_inv₀, map_pow, hσz, hz, ← he]
    rw [← pow_mul, ← pow_mul, mul_comm c e]
  rw [← hσT, ← hsK, ← map_neg, ← hσs]
  rw [Polynomial.aeval_algebraMap_apply]
  congr 1
  exact Polynomial.aeval_algHom_apply σ.toAlgHom T P

end Module.End
