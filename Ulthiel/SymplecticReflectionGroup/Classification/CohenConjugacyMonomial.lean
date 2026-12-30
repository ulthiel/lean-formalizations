/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyClasses

/-!
# The monomial groups `G_n(K, H)`: complex or proper

`G_n(K, H)` (`n ≥ 2`, `[K, K] ≤ H ≤ K`) is complex if and only if `K` is abelian. If `K` is
abelian, a conjugate of `K` consists of complex numbers (`isComplex_monomialGroup`). If `a, b ∈ K`
do not commute, they generate `ℍ` as an `ℝ`-algebra, and `aba⁻¹b⁻¹ ∈ H` is not `1`, so
`not_isComplex_monomialGroup_of_mem` applies.

This is part of [Coh80, Notation 2.8]. It separates the complex monomial groups from the proper ones
in the classification up to conjugacy (`SymplecticReflectionGroup.cohen_classification`). The
arguments are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

/-- **Two non-commuting quaternions generate `ℍ` as an `ℝ`-algebra.** With `a'`, `b'` the
imaginary parts, `1, a', b', a'b' - b'a'` are linearly independent: the last is twice the cross
product `a' × b' ≠ 0`. -/
theorem mem_adjoin_of_mul_ne {a b : ℍ} (hab : a * b ≠ b * a) (h : ℍ) :
    h ∈ Algebra.adjoin ℝ ({a, b} : Set ℍ) := by
  set S := Algebra.adjoin ℝ ({a, b} : Set ℍ)
  have ha : a ∈ S := Algebra.subset_adjoin (by simp)
  have hb : b ∈ S := Algebra.subset_adjoin (by simp)
  have ha' : a - algebraMap ℝ ℍ a.re ∈ S := S.sub_mem ha (S.algebraMap_mem _)
  have hb' : b - algebraMap ℝ ℍ b.re ∈ S := S.sub_mem hb (S.algebraMap_mem _)
  have hc : (a - algebraMap ℝ ℍ a.re) * (b - algebraMap ℝ ℍ b.re) -
      (b - algebraMap ℝ ℍ b.re) * (a - algebraMap ℝ ℍ a.re) ∈ S :=
    S.sub_mem (S.mul_mem ha' hb') (S.mul_mem hb' ha')
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = a.imJ * b.imK - a.imK * b.imJ := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = a.imK * b.imI - a.imI * b.imK := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = a.imI * b.imJ - a.imJ * b.imI := ⟨_, rfl⟩
  have hcn : c1 * c1 + c2 * c2 + c3 * c3 ≠ 0 := by
    intro h0
    have e1 : c1 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2, sq_nonneg c3]
    have e2 : c2 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2, sq_nonneg c3]
    have e3 : c3 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2, sq_nonneg c3]
    apply hab
    ext <;> simp
    · ring
    · linear_combination 2 * e1 - 2 * hc1
    · linear_combination 2 * e2 - 2 * hc2
    · linear_combination 2 * e3 - 2 * hc3
  set v : Fin 4 → ℍ := ![1, a - algebraMap ℝ ℍ a.re, b - algebraMap ℝ ℍ b.re,
    (a - algebraMap ℝ ℍ a.re) * (b - algebraMap ℝ ℍ b.re) -
      (b - algebraMap ℝ ℍ b.re) * (a - algebraMap ℝ ℍ a.re)] with hv
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun q : ℍ => q.re) hg
    have h1 := congrArg (fun q : ℍ => q.imI) hg
    have h2 := congrArg (fun q : ℍ => q.imJ) hg
    have h3 := congrArg (fun q : ℍ => q.imK) hg
    simp [Fin.sum_univ_four, v] at h0 h1 h2 h3
    subst hc1 hc2 hc3
    have g3 : g 3 * ((a.imJ * b.imK - a.imK * b.imJ) * (a.imJ * b.imK - a.imK * b.imJ) +
        (a.imK * b.imI - a.imI * b.imK) * (a.imK * b.imI - a.imI * b.imK) +
        (a.imI * b.imJ - a.imJ * b.imI) * (a.imI * b.imJ - a.imJ * b.imI)) = 0 := by
      linear_combination ((a.imJ * b.imK - a.imK * b.imJ) / 2) * h1 +
        ((a.imK * b.imI - a.imI * b.imK) / 2) * h2 + ((a.imI * b.imJ - a.imJ * b.imI) / 2) * h3
    have g1 : g 1 * ((a.imJ * b.imK - a.imK * b.imJ) * (a.imJ * b.imK - a.imK * b.imJ) +
        (a.imK * b.imI - a.imI * b.imK) * (a.imK * b.imI - a.imI * b.imK) +
        (a.imI * b.imJ - a.imJ * b.imI) * (a.imI * b.imJ - a.imJ * b.imI)) = 0 := by
      linear_combination
        (b.imJ * (a.imI * b.imJ - a.imJ * b.imI) - b.imK * (a.imK * b.imI - a.imI * b.imK)) * h1 +
        (b.imK * (a.imJ * b.imK - a.imK * b.imJ) - b.imI * (a.imI * b.imJ - a.imJ * b.imI)) * h2 +
        (b.imI * (a.imK * b.imI - a.imI * b.imK) - b.imJ * (a.imJ * b.imK - a.imK * b.imJ)) * h3
    have g2 : g 2 * ((a.imJ * b.imK - a.imK * b.imJ) * (a.imJ * b.imK - a.imK * b.imJ) +
        (a.imK * b.imI - a.imI * b.imK) * (a.imK * b.imI - a.imI * b.imK) +
        (a.imI * b.imJ - a.imJ * b.imI) * (a.imI * b.imJ - a.imJ * b.imI)) = 0 := by
      linear_combination
        ((a.imK * b.imI - a.imI * b.imK) * a.imK - (a.imI * b.imJ - a.imJ * b.imI) * a.imJ) * h1 +
        ((a.imI * b.imJ - a.imJ * b.imI) * a.imI - (a.imJ * b.imK - a.imK * b.imJ) * a.imK) * h2 +
        ((a.imJ * b.imK - a.imK * b.imJ) * a.imJ - (a.imK * b.imI - a.imI * b.imK) * a.imI) * h3
    have e3 := (mul_eq_zero.mp g3).resolve_right hcn
    have e1 := (mul_eq_zero.mp g1).resolve_right hcn
    have e2 := (mul_eq_zero.mp g2).resolve_right hcn
    have e0 : g 0 = 0 := by rw [e3] at h0; linarith
    intro i; fin_cases i <;> assumption
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp [Quaternion.finrank_eq_four])
  have hle : Submodule.span ℝ (Set.range v) ≤ Subalgebra.toSubmodule S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact S.one_mem
    · exact ha'
    · exact hb'
    · exact hc
  exact hle (htop ▸ Submodule.mem_top)

/-- **A finite abelian subgroup of `ℍˣ` is conjugate to a group of complex roots of unity.** If
`K` has a non-real element `t`, conjugate `t` into `ℂ`; the elements commuting with a non-real
complex number are complex. -/
theorem exists_map_conj_le_cyclicQ {K : Subgroup ℍˣ} [Finite K]
    (hK : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a) :
    ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom ≤ cyclicQ (Nat.card K) := by
  -- it suffices that all elements of a conjugate are complex
  have key : ∀ r : ℍˣ, (∀ k ∈ K, ∃ c : ℂ, ((r * k * r⁻¹ : ℍˣ) : ℍ) = c) →
      K.map (MulAut.conj r).toMonoidHom ≤ cyclicQ (Nat.card K) := by
    rintro r hr _ ⟨k, hk, rfl⟩
    obtain ⟨c, hc⟩ := hr k hk
    refine ⟨c, ?_, hc⟩
    have hk1 : k ^ Nat.card K = 1 := by
      have := pow_card_eq_one' (G := K) (x := ⟨k, hk⟩)
      exact congrArg Subtype.val this
    have : ((r * k * r⁻¹ : ℍˣ) : ℍ) ^ Nat.card K = 1 := by
      rw [← Units.val_pow_eq_pow_val, conj_pow, hk1, mul_one, mul_inv_cancel, Units.val_one]
    rw [hc, ← coe_ofComplex, ← map_pow, coe_ofComplex] at this
    exact coeComplex_inj (by rw [this]; simp)
  by_cases hreal : ∀ k ∈ K, (k : ℍ).imI = 0 ∧ (k : ℍ).imJ = 0 ∧ (k : ℍ).imK = 0
  · refine ⟨1, key 1 fun k hk => ⟨⟨(k : ℍ).re, 0⟩, ?_⟩⟩
    obtain ⟨h1, h2, h3⟩ := hreal k hk
    ext <;> simp [h1, h2, h3]
  push Not at hreal
  obtain ⟨t, htK, ht⟩ := hreal
  have ht' : (t : ℍ).imI ≠ 0 ∨ (t : ℍ).imJ ≠ 0 ∨ (t : ℍ).imK ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ht hc.1 hc.2.1 hc.2.2
  obtain ⟨u, t', hu, hut, hJ, hK', hI⟩ := exists_conj_complex ht'
  set r : ℍˣ := Units.mk0 u hu
  have ht'c : t' = ((⟨t'.re, t'.imI⟩ : ℂ) : ℍ) := by ext <;> simp [hJ, hK']
  refine ⟨r, key r fun k hk => ?_⟩
  have hcomm : ((r * k * r⁻¹ : ℍˣ) : ℍ) * ((⟨t'.re, t'.imI⟩ : ℂ) : ℍ) =
      ((⟨t'.re, t'.imI⟩ : ℂ) : ℍ) * ((r * k * r⁻¹ : ℍˣ) : ℍ) := by
    have e : ((⟨t'.re, t'.imI⟩ : ℂ) : ℍ) = u * t * u⁻¹ := by
      rw [← ht'c, hut, mul_assoc, mul_inv_cancel₀ hu, mul_one]
    have hkt : (k : ℍ) * t = t * k := by
      have := hK k hk t htK
      exact congrArg Units.val this
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, r, e]
    calc u * k * u⁻¹ * (u * t * u⁻¹) = u * (k * t) * u⁻¹ := by
          simp only [mul_assoc, inv_mul_cancel_left₀ hu]
      _ = u * (t * k) * u⁻¹ := by rw [hkt]
      _ = u * t * u⁻¹ * (u * k * u⁻¹) := by
          simp only [mul_assoc, inv_mul_cancel_left₀ hu]
  exact exists_coe_of_comm (x := ⟨t'.re, t'.imI⟩) hI hcomm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι] {K H : Subgroup ℍˣ}
  {e : ι → V} (he : J.IsFrame e)
include he

/-- **`G_n(K, H)` is complex if and only if `K` is abelian** (`n ≥ 2`, `[K, K] ≤ H ≤ K`)
[Coh80, Notation 2.8]. -/
theorem isComplex_monomialGroup_iff [Finite K] (hn : 2 ≤ Fintype.card ι) (hHK : H ≤ K)
    (hKH : ⁅K, K⁆ ≤ H) :
    IsComplex J (linMaps (monomialGroup J e K H : Set (V ≃ₗᵢ[ℂ] V))) ↔
      ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
  constructor
  · intro hc a ha b hb
    by_contra hab
    have hab' : (a : ℍ) * b ≠ b * a := fun e => hab (Units.ext (by simpa using e))
    have hcomm : a * b * a⁻¹ * b⁻¹ ∈ H :=
      hKH (Subgroup.commutator_mem_commutator ha hb)
    have hne : a * b * a⁻¹ * b⁻¹ ≠ 1 := fun e =>
      hab (commutatorElement_eq_one_iff_mul_comm.mp e)
    exact not_isComplex_monomialGroup_of_mem he hn hHK hcomm hne ha hb
      (mem_adjoin_of_mul_ne hab') hc
  · intro hK
    obtain ⟨r, hr⟩ := exists_map_conj_le_cyclicQ hK
    exact isComplex_monomialGroup he hr

omit [DecidableEq ι] in
/-- `G_n(K, H)` has the `J`-stable system of the lines of the frame. -/
theorem hasJSystem_monomialGroup (hn : 2 ≤ Fintype.card ι) :
    HasJSystem J (monomialGroup J e K H) := by
  refine ⟨_, isSystemOfImprimitivity_monomialGroup he hn, ?_⟩
  rintro _ ⟨i, rfl⟩ x hx
  exact QuaternionicStructure.IsFrame.map_mem_line (J := J) (e := e) hx

end SymplecticReflectionGroup
