/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.Primitive
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Blichfeldt's theorem

Let `G` be a finite group of unitary transformations of a finite-dimensional complex inner
product space `V` acting primitively. Blichfeldt's theorem [LT, Theorem 8.1] says: if `s ∈ G`
has an eigenvalue `λ` with `|λ - μ| ≤ 1` for every eigenvalue `μ` of `s`, then `s` is central in
`G`.

As a consequence, let `u ∈ G` have the eigenvalue `1`, and suppose that the eigenvalues of `u` are
among `1`, `μ` and `μ⁻¹`. Then `u` has order at most `5` (`UnitaryGroup.orderOf_le_five`).
Otherwise a power of `u` has the eigenvalues `1` and `exp(± 2πi/N)` with `N ≥ 6`, all within
distance `1` of `1`, so it is central, hence the identity.
Similarly, if the eigenvalues of `u` are exactly `μ` and `μ⁻¹`, then `μ` has order at most `6`,
or order `8` or `10` (`UnitaryGroup.orderOf_eigenvalue_of_two`). The first consequence is the
argument in the proofs of [LT, Theorems 8.3 and 8.5]; the second is our own.

These results bound the orders of reflections and of products of two reflections in primitive
groups, in the Shephard–Todd classification
(`ComplexReflectionGroup.orderOf_isReflection_le_three`) and in the Cohen classification
(`SymplecticReflectionGroup.orderOf_isSymplecticReflection_le_five`,
`SymplecticReflectionGroup.qangle_mem`, `SymplecticReflectionGroup.qangle_mem_weak`).

The proof of Blichfeldt's theorem follows [LT], who follow Robinson. Every conjugate `t` of `s`
satisfies `‖t v - λ v‖ ≤ ‖v‖`, since `t - λ` is normal with spectral radius at most `1`. If `s` is
not central, some conjugate of `s` moves the eigenspace `V_λ`. Among these, choose `t` with
`∑ ‖(t - λ) vᵢ‖` minimal, for an orthonormal basis `(vᵢ)` of `V_λ`. The conjugate `t⁻¹ s t`
also moves `V_λ`, and comparing it with `t` shows `t = λ` on `V_λ`, a contradiction.

## Comparison with the literature

[LT] obtain a conjugate of `s` moving `V_λ` as follows: otherwise `V_λ` is invariant under the
normal closure `H` of `s`, and [LT] state that the images of `V_λ` under `G` then form a system of
imprimitivity. They do not explain why these images are independent subspaces. We use instead
that the orthogonal projections onto the `g V_λ` commute pairwise and apply
`UnitaryGroup.eq_bot_or_eq_top_of_commute`.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule

namespace UnitaryGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- If every eigenvalue `μ` of a unitary `t` satisfies `‖μ - c‖ ≤ 1`, then
`‖t v - c v‖ ≤ ‖v‖` for all `v`. -/
theorem norm_apply_sub_smul_le (t : V ≃ₗᵢ[ℂ] V) (c : ℂ)
    (h : ∀ μ, (linMap t).HasEigenvalue μ → ‖μ - c‖ ≤ 1) (v : V) :
    ‖t v - c • v‖ ≤ ‖v‖ := by
  set T : V →L[ℂ] V := (t.toContinuousLinearEquiv : V →L[ℂ] V) - algebraMap ℂ _ c with hT
  have hstar : star (t.toContinuousLinearEquiv : V →L[ℂ] V) =
      (t.symm.toContinuousLinearEquiv : V →L[ℂ] V) := t.adjoint_eq_symm
  have hn : IsStarNormal T := by
    constructor
    rw [hT, star_sub, hstar, ← algebraMap_star_comm]
    refine Commute.sub_left (Commute.sub_right ?_ (Algebra.commutes _ _).symm)
      (Commute.sub_right (Algebra.commutes _ _) ((Commute.all _ _).map _))
    ext x
    simp
  have hnorm : ‖T‖₊ ≤ 1 := by
    rw [← ENNReal.coe_le_coe, ← IsStarNormal.spectralRadius_eq_nnNorm T]
    refine iSup₂_le fun k hk => ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hk
    rcases hk with hk | hk
    swap
    · simp_all
    rw [hT, ← spectrum.sub_singleton_eq] at hk
    obtain ⟨θ, hθ, _, rfl, rfl⟩ := hk
    rw [ContinuousLinearMap.spectrum_eq, ← hasEigenvalue_iff_mem_spectrum] at hθ
    exact ENNReal.coe_le_coe.mpr (h θ hθ)
  calc ‖t v - c • v‖ = ‖T v‖ := by simp [hT, Algebra.algebraMap_eq_smul_one]
    _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    _ ≤ 1 * ‖v‖ := by gcongr; exact_mod_cast hnorm
    _ = ‖v‖ := one_mul _

omit [FiniteDimensional ℂ V] in
/-- For a unit vector `v`, `‖x - z v‖² = ‖x - ⟨v, x⟩ v‖² + |⟨v, x⟩ - z|²`. -/
theorem norm_sub_smul_sq (x v : V) (hv : ‖v‖ = 1) (z : ℂ) :
    ‖x - z • v‖ ^ 2 = ‖x - inner ℂ v x • v‖ ^ 2 + ‖inner ℂ v x - z‖ ^ 2 := by
  have e : x - z • v = (x - inner ℂ v x • v) + (inner ℂ v x - z) • v := by
    rw [sub_smul]; abel
  have h0 : inner ℂ (x - inner ℂ v x • v) ((inner ℂ v x - z) • v) = 0 := by
    have hvv : inner ℂ v v = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hv]; simp
    rw [inner_smul_right, inner_sub_left, inner_smul_left, hvv, ← inner_conj_symm v x]
    simp
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [norm_smul, hv, mul_one] at this
  rw [e, sq, sq, sq, this]

/-- **Blichfeldt's theorem** [LT, Theorem 8.1]. -/
theorem blichfeldt {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {s : V ≃ₗᵢ[ℂ] V} (hs : s ∈ G) {c : ℂ}
    (hc : (linMap s).HasEigenvalue c) (h : ∀ μ, (linMap s).HasEigenvalue μ → ‖μ - c‖ ≤ 1) :
    ∀ g ∈ G, Commute g s := by
  classical
  set W := (linMap s).eigenspace c with hW
  have hmemW : ∀ v, v ∈ W ↔ s v = c • v := fun v => mem_eigenspace_iff
  have hc1 : ‖c‖ = 1 := norm_eq_one_of_hasEigenvalue s hc
  have hconj : ∀ (g : V ≃ₗᵢ[ℂ] V) v, ‖(g * s * g⁻¹) v - c • v‖ ≤ ‖v‖ := fun g =>
    norm_apply_sub_smul_le _ c fun μ hμ => h μ ((hasEigenvalue_conj_iff g s).mp hμ)
  have hs' : ∀ v, ‖s v - c • v‖ ≤ ‖v‖ := norm_apply_sub_smul_le s c h
  have hmap_eq : ∀ t : V ≃ₗᵢ[ℂ] V, W.map (linMap t) ≤ W → W.map (linMap t) = W := fun t hle =>
    Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq t.toLinearEquiv W)
  by_contra hcen
  push Not at hcen
  obtain ⟨g₀, hg₀, hnc⟩ := hcen
  have hWtop : W ≠ ⊤ := by
    intro htop
    apply hnc
    have h1 : ∀ w, s w = c • w := fun w => (hmemW w).mp (htop ▸ mem_top)
    ext v
    simp [h1]
  have hWbot : W ≠ ⊥ := hasEigenvalue_iff.mp hc
  -- Step 1: some conjugate of `s` moves `W`.
  have hstep1 : ∃ g ∈ G, W.map (linMap (g * s * g⁻¹)) ≠ W := by
    by_contra! H
    refine (eq_bot_or_eq_top_of_commute hG W fun k hk => ?_).elim hWbot hWtop
    have hinv : (W.map (linMap k)).map (linMap s) = W.map (linMap k) := by
      calc (W.map (linMap k)).map (linMap s) = W.map (linMap (s * k)) :=
            (map_linMap_mul W s k).symm
        _ = W.map (linMap (k * (k⁻¹ * s * k⁻¹⁻¹))) := by congr 2; group
        _ = (W.map (linMap (k⁻¹ * s * k⁻¹⁻¹))).map (linMap k) := map_linMap_mul _ _ _
        _ = W.map (linMap k) := by rw [H k⁻¹ (inv_mem hk)]
    have hc' : Commute (linMap s) ((W.map (linMap k)).starProjection : End ℂ V) :=
      commute_starProjection (fun x hx => by rw [← hinv]; exact mem_map_of_mem hx)
        (mapsTo_orthogonal_of_map_eq s hinv)
    have hPW : ∀ x ∈ W, (W.map (linMap k)).starProjection x ∈ W := by
      intro x hx
      rw [hmemW] at hx ⊢
      have := congrArg (fun f : End ℂ V => f x) hc'.eq
      simp only [mul_apply_eq_comp, linMap_apply, ContinuousLinearMap.coe_coe] at this
      rw [this, hx, map_smul]
    exact (commute_starProjection hPW
      (mapsTo_orthogonal_of_isSymmetric (starProjection_isSymmetric _) hPW)).symm
  -- Step 2: a conjugate `t` of `s` moving `W` with `∑ ‖(t - c) vᵢ‖` minimal.
  let ob := stdOrthonormalBasis ℂ W
  let f : (V ≃ₗᵢ[ℂ] V) → ℝ := fun t => ∑ i, ‖t (ob i : V) - c • (ob i : V)‖
  let C : Set (V ≃ₗᵢ[ℂ] V) := {t | (∃ g ∈ G, t = g * s * g⁻¹) ∧ W.map (linMap t) ≠ W}
  have hCfin : C.Finite := by
    refine ((Set.toFinite (G : Set (V ≃ₗᵢ[ℂ] V))).image fun g => g * s * g⁻¹).subset ?_
    rintro t ⟨⟨g, hg, rfl⟩, -⟩
    exact ⟨g, hg, rfl⟩
  obtain ⟨g₁, hg₁, hW₁⟩ := hstep1
  obtain ⟨t, ⟨⟨g, hg, htg⟩, ht⟩, hmin⟩ :=
    Set.exists_min_image C f hCfin ⟨_, ⟨g₁, hg₁, rfl⟩, hW₁⟩
  have htG : t ∈ G := htg ▸ G.mul_mem (G.mul_mem hg hs) (G.inv_mem hg)
  have ht_norm : ∀ v, ‖t v - c • v‖ ≤ ‖v‖ := htg ▸ hconj g
  -- Step 3: `t⁻¹ s t` also moves `W`.
  have hs'C : W.map (linMap (t⁻¹ * s * t)) ≠ W := by
    intro heq
    obtain ⟨v₀, hv₀, htv₀⟩ : ∃ v ∈ W, t v ∉ W := by
      by_contra! H'
      exact ht (hmap_eq t (by rintro _ ⟨v, hv, rfl⟩; exact H' v hv))
    have hres : ∀ x ∈ W, linMap (t⁻¹ * s * t) x ∈ W := fun x hx => by
      rw [← heq]; exact mem_map_of_mem hx
    let r : End ℂ W := (linMap (t⁻¹ * s * t)).restrict hres
    have hr : IsOfFinOrder r := by
      have hfin : IsOfFinOrder (linMap (t⁻¹ * s * t)) :=
        linMapHom.isOfFinOrder (G.subtype.isOfFinOrder (isOfFinOrder_of_finite
          (⟨t⁻¹ * s * t, G.mul_mem (G.mul_mem (G.inv_mem htG) hs) htG⟩ : G)))
      obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      rw [Module.End.pow_restrict]
      ext x
      simp [hpow]
    obtain ⟨μ, hμ, hμc⟩ : ∃ μ, r.HasEigenvalue μ ∧ μ ≠ c := by
      by_contra! H'
      apply htv₀
      have e : (t⁻¹ * s * t) v₀ = c • v₀ :=
        congrArg Subtype.val (apply_eq_smul_of_isOfFinOrder hr H' ⟨v₀, hv₀⟩)
      rw [hmemW]
      simpa [LinearIsometryEquiv.coe_inv] using congrArg t e
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have e : s (t w) = μ • t w := by
      have := congrArg (fun x => t (Subtype.val x)) (mem_eigenspace_iff.mp hw.1)
      simpa [r, LinearIsometryEquiv.coe_inv] using this
    have hwW : s w = c • w := (hmemW w).mp w.2
    have hcc : c * (starRingEnd ℂ) c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; simp
    have horth : inner ℂ (t w) (w : V) = 0 := by
      have h1 := s.inner_map_map (w : V) (t w)
      rw [hwW, e, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
      have hne : (starRingEnd ℂ) c * μ ≠ 1 := by
        intro h1'
        apply hμc
        calc μ = (c * (starRingEnd ℂ) c) * μ := by rw [hcc, one_mul]
          _ = c * ((starRingEnd ℂ) c * μ) := by ring
          _ = c := by rw [h1', mul_one]
      have : ((starRingEnd ℂ) c * μ - 1) * inner ℂ (w : V) (t w) = 0 := by
        rw [sub_mul, h1, one_mul, sub_self]
      rw [inner_eq_zero_symm]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (t w) (-(c • (w : V)))
      (by rw [inner_neg_right, inner_smul_right, horth, mul_zero, neg_zero])
    rw [← sub_eq_add_neg, norm_neg, norm_smul, hc1, one_mul, LinearIsometryEquiv.norm_map] at hsq
    have hle := ht_norm w
    have hw0 : ‖(w : V)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact fun h0 => hw.2 (Subtype.ext h0)
    have : ‖t w - c • (w : V)‖ ^ 2 ≤ ‖(w : V)‖ ^ 2 := by gcongr
    have : 0 < ‖(w : V)‖ ^ 2 := by positivity
    nlinarith
  -- Step 4: comparing `t` with `t⁻¹ s t` forces `t = c` on `W`.
  have hs'mem : t⁻¹ * s * t ∈ C := ⟨⟨t⁻¹, G.inv_mem htG, by rw [inv_inv]⟩, hs'C⟩
  have hft := hmin _ hs'mem
  have hunit : ∀ i, ‖(ob i : V)‖ = 1 := fun i => by
    rw [Submodule.norm_coe]; exact ob.orthonormal.1 i
  let μ : _ → ℂ := fun i => inner ℂ (ob i : V) (t (ob i : V))
  let a : _ → ℝ := fun i => ‖(t⁻¹ * s * t) (ob i : V) - c • (ob i : V)‖
  let b : _ → ℝ := fun i => ‖t (ob i : V) - μ i • (ob i : V)‖
  let d : _ → ℝ := fun i => ‖t (ob i : V) - c • (ob i : V)‖
  have hab : ∀ i, a i ≤ b i := by
    intro i
    have hv : s (ob i : V) = c • (ob i : V) := (hmemW _).mp (ob i).2
    have e : (t⁻¹ * s * t) (ob i : V) - c • (ob i : V) =
        t⁻¹ (s (t (ob i : V) - μ i • (ob i : V)) - c • (t (ob i : V) - μ i • (ob i : V))) := by
      simp only [map_sub, map_smul, hv, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
      module
    simp only [a, b, e, LinearIsometryEquiv.norm_map]
    exact hs' _
  have hsq : ∀ i, d i ^ 2 = b i ^ 2 + ‖μ i - c‖ ^ 2 := fun i =>
    norm_sub_smul_sq _ _ (hunit i) c
  have hbd : ∀ i, b i ≤ d i := by
    intro i
    have : b i ^ 2 ≤ d i ^ 2 := by rw [hsq]; nlinarith [norm_nonneg (μ i - c)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have hsum : ∑ i, b i = ∑ i, d i := by
    refine le_antisymm (Finset.sum_le_sum fun i _ => hbd i) ?_
    calc ∑ i, d i = f t := rfl
      _ ≤ f (t⁻¹ * s * t) := hft
      _ = ∑ i, a i := rfl
      _ ≤ ∑ i, b i := Finset.sum_le_sum fun i _ => hab i
  have heq : ∀ i, b i = d i := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => hbd i).mp hsum i (Finset.mem_univ _)
  have htc : ∀ i, t (ob i : V) = c • (ob i : V) := by
    intro i
    have h1 : ‖μ i - c‖ ^ 2 = 0 := by have := hsq i; rw [heq i] at this; linarith
    have hμ : μ i = c := by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h1; exact h1
    have h0 := norm_sub_smul_sq (t (ob i : V)) _ (hunit i) 0
    rw [zero_smul, sub_zero, LinearIsometryEquiv.norm_map, hunit i, sub_zero] at h0
    change 1 ^ 2 = b i ^ 2 + ‖μ i‖ ^ 2 at h0
    rw [hμ, hc1] at h0
    have hb : b i = 0 := by nlinarith [norm_nonneg (t (ob i : V) - μ i • (ob i : V))]
    have := norm_eq_zero.mp hb
    rw [sub_eq_zero, hμ] at this
    exact this
  apply ht
  refine hmap_eq t ?_
  rintro _ ⟨v, hv, rfl⟩
  have hext : (linMap t).comp W.subtype = c • W.subtype :=
    ob.toBasis.ext fun i => by simpa using htc i
  have := congrArg (fun F : W →ₗ[ℂ] V => F ⟨v, hv⟩) hext
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply] at this
  rw [this]
  exact W.smul_mem c hv

/-- For `m ≥ 6`, the root of unity `exp(2πi/m)` has distance at most `1` from `1`. -/
theorem norm_exp_two_pi_I_div_sub_one_le {m : ℕ} (hm6 : 6 ≤ m) :
    ‖Complex.exp (2 * Real.pi * Complex.I / m) - 1‖ ≤ 1 := by
  have he' : Complex.exp (2 * Real.pi * Complex.I / m) =
      Complex.exp (Complex.I * ((2 * Real.pi / m : ℝ) : ℂ)) := by
    push_cast; ring_nf
  rw [he', Complex.norm_exp_I_mul_ofReal_sub_one]
  have hx : 2 * Real.pi / m / 2 = Real.pi / m := by ring
  have hm6' : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  have hle : Real.pi / m ≤ Real.pi / 6 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm6'
  have hnn : 0 ≤ Real.pi / m := by positivity
  have hsin : Real.sin (Real.pi / m) ≤ Real.sin (Real.pi / 6) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hle
  rw [Real.sin_pi_div_six] at hsin
  rw [hx, Real.norm_eq_abs, abs_mul, abs_two,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))]
  linarith

/-- Let `G` be finite and primitive, and let `u ∈ G` have the eigenvalue `1`. If every
eigenvalue of `u` is `1`, `μ` or `μ⁻¹` for an eigenvalue `μ` of `u`, then `u` has order at most
`5`. -/
theorem orderOf_le_five {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {u : V ≃ₗᵢ[ℂ] V} (hu : u ∈ G)
    (h1 : (linMap u).HasEigenvalue 1) {μ : ℂ} (hμ : (linMap u).HasEigenvalue μ)
    (h : ∀ ρ, (linMap u).HasEigenvalue ρ → ρ = 1 ∨ ρ = μ ∨ ρ = μ⁻¹) : orderOf u ≤ 5 := by
  have hfin : IsOfFinOrder u := G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, hu⟩ : G))
  have hμfin : IsOfFinOrder μ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hfin.orderOf_pos, pow_orderOf_eq_one_of_hasEigenvalue u hμ⟩
  set N := orderOf μ
  have hN : 0 < N := hμfin.orderOf_pos
  have hprim : IsPrimitiveRoot μ N := IsPrimitiveRoot.orderOf μ
  by_cases hN5 : N ≤ 5
  · have : u ^ N = 1 := by
      refine eq_one_of_hasEigenvalue hfin.pow fun ν hν => ?_
      obtain ⟨ρ, hρ, rfl⟩ := exists_hasEigenvalue_of_hasEigenvalue_pow u hN hν
      rcases h ρ hρ with rfl | rfl | rfl
      · exact one_pow N
      · exact pow_orderOf_eq_one ρ
      · rw [inv_pow, pow_orderOf_eq_one, inv_one]
    exact (orderOf_le_of_pow_eq_one hN this).trans hN5
  · exfalso
    push Not at hN5
    have : NeZero N := ⟨hN.ne'⟩
    set e : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    have heprim : IsPrimitiveRoot e N := Complex.isPrimitiveRoot_exp N hN.ne'
    obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one heprim.pow_eq_one
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact heprim.ne_one (by omega) (by rw [← hj, pow_zero])
    have he : ‖e - 1‖ ≤ 1 := norm_exp_two_pi_I_div_sub_one_le hN5
    have he0 : e ≠ 0 := heprim.ne_zero hN.ne'
    have hei : ‖e⁻¹ - 1‖ ≤ 1 := by
      rw [show e⁻¹ - 1 = e⁻¹ * (1 - e) by rw [mul_sub, mul_one, inv_mul_cancel₀ he0],
        norm_mul, norm_inv, heprim.norm'_eq_one hN.ne', inv_one, one_mul, norm_sub_rev]
      exact he
    -- The eigenvalues of `u ^ j` are `1`, `e` and `e⁻¹`, all within distance `1` of `1`.
    have heig : ∀ ν, (linMap (u ^ j)).HasEigenvalue ν → ‖ν - 1‖ ≤ 1 := by
      intro ν hν
      obtain ⟨ρ, hρ, rfl⟩ := exists_hasEigenvalue_of_hasEigenvalue_pow u hj0 hν
      rcases h ρ hρ with rfl | rfl | rfl
      · simp
      · rwa [hj]
      · rwa [inv_pow, hj]
    have hlin : linMap (u ^ j) = linMap u ^ j := map_pow linMapHom u j
    have hc1 : (linMap (u ^ j)).HasEigenvalue 1 := by
      have := h1.pow j; rwa [one_pow, ← hlin] at this
    have hcent := blichfeldt hG (G.pow_mem hu j) hc1 heig
    have hscal := apply_eq_smul_of_commute hG hcent hc1
    have hμj : (linMap (u ^ j)).HasEigenvalue e := by rw [hlin, ← hj]; exact hμ.pow j
    exact heprim.ne_one (by omega) (eq_of_hasEigenvalue_of_apply_eq_smul hscal hμj)

/-- Let `G` be finite and primitive, and let the eigenvalues of `u ∈ G` be exactly `μ` and `μ⁻¹`.
Then `μ` has order at most `6`, or order `8` or `10`. Otherwise a power of `u` has the eigenvalues
`e = exp(iθ)` and `e⁻¹` with `|sin θ| ≤ 1/2` and `e² ≠ 1`: take `θ = 2π/N` for even `N ≥ 12`
and `θ = π - π/N` for odd `N ≥ 7`. Then `|e - e⁻¹| = 2 |sin θ| ≤ 1`, so this power is central by
Blichfeldt's theorem, hence a scalar, which contradicts `e ≠ e⁻¹`. -/
theorem orderOf_eigenvalue_of_two {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {u : V ≃ₗᵢ[ℂ] V} (hu : u ∈ G)
    {μ : ℂ} (hμ : (linMap u).HasEigenvalue μ) (hμ' : (linMap u).HasEigenvalue μ⁻¹)
    (h : ∀ ρ, (linMap u).HasEigenvalue ρ → ρ = μ ∨ ρ = μ⁻¹) :
    orderOf μ ≤ 6 ∨ orderOf μ = 8 ∨ orderOf μ = 10 := by
  have hfin : IsOfFinOrder u := G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, hu⟩ : G))
  have hμfin : IsOfFinOrder μ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hfin.orderOf_pos, pow_orderOf_eq_one_of_hasEigenvalue u hμ⟩
  set N := orderOf μ
  have hN : 0 < N := hμfin.orderOf_pos
  have hprim : IsPrimitiveRoot μ N := IsPrimitiveRoot.orderOf μ
  have : NeZero N := ⟨hN.ne'⟩
  -- A power of `u` with eigenvalues `e, e⁻¹`, `e = exp(iθ)`, is excluded if `|sin θ| ≤ 1/2`.
  have key : ∀ θ : ℝ, Complex.exp (Complex.I * θ) ^ N = 1 →
      Complex.exp (Complex.I * θ) ^ 2 ≠ 1 → |Real.sin θ| ≤ 1 / 2 → False := by
    intro θ heN he2 hsin
    set e := Complex.exp (Complex.I * θ) with he
    obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one heN
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact he2 (by rw [← hj, pow_zero, one_pow])
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have hnorm : ‖e - e⁻¹‖ ≤ 1 := by
      have e2 : e ^ 2 = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
        rw [he, ← Complex.exp_nat_mul]; push_cast; ring_nf
      have hinv : ‖e⁻¹‖ = 1 := by
        rw [norm_inv, he, Complex.norm_exp_I_mul_ofReal, inv_one]
      rw [show e - e⁻¹ = e⁻¹ * (e ^ 2 - 1) by field_simp, norm_mul, hinv, one_mul, e2,
        Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * θ / 2 = θ by ring, Real.norm_eq_abs,
        abs_mul, abs_two]
      linarith
    have hlin : linMap (u ^ j) = linMap u ^ j := map_pow linMapHom u j
    have hc : (linMap (u ^ j)).HasEigenvalue e := by rw [hlin, ← hj]; exact hμ.pow j
    have hc' : (linMap (u ^ j)).HasEigenvalue e⁻¹ := by
      rw [hlin, ← hj, ← inv_pow]; exact hμ'.pow j
    have heig : ∀ ν, (linMap (u ^ j)).HasEigenvalue ν → ‖ν - e‖ ≤ 1 := by
      intro ν hν
      obtain ⟨ρ, hρ, rfl⟩ := exists_hasEigenvalue_of_hasEigenvalue_pow u hj0 hν
      rcases h ρ hρ with rfl | rfl
      · rw [hj, sub_self, norm_zero]; exact zero_le_one
      · rw [inv_pow, hj, norm_sub_rev]; exact hnorm
    have hcent := blichfeldt hG (G.pow_mem hu j) hc heig
    have hscal := apply_eq_smul_of_commute hG hcent hc
    have := eq_of_hasEigenvalue_of_apply_eq_smul hscal hc'
    exact he2 (by rw [sq]; nth_rewrite 2 [← this]; exact mul_inv_cancel₀ he0)
  -- `exp(iθ)` with `θ = 2πk/N` is an `N`-th root of unity.
  have hpow : ∀ k : ℕ, Complex.exp (Complex.I * ((2 * Real.pi * k / N : ℝ) : ℂ)) ^ N = 1 := by
    intro k
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast; field_simp
  -- its square is `1` only if `N ∣ 2k`.
  have hsq : ∀ k : ℕ, Complex.exp (Complex.I * ((2 * Real.pi * k / N : ℝ) : ℂ)) ^ 2 = 1 →
      ∃ n : ℤ, (2 * k : ℤ) = n * N := by
    intro k h2
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h2
    obtain ⟨n, hn⟩ := h2
    refine ⟨n, ?_⟩
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have h' : ((2 * (2 * Real.pi * k / N) : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      have := congrArg (fun z => z / Complex.I) hn
      rw [mul_comm Complex.I, ← mul_assoc, mul_div_assoc, div_self Complex.I_ne_zero,
        mul_one] at this
      push_cast at this ⊢
      rw [this]; field_simp
    have h'' := Complex.ofReal_injective h'
    field_simp at h''
    have : (2 * k : ℝ) = n * N := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  by_contra hcon
  push Not at hcon
  obtain ⟨h6, h8, h10⟩ := hcon
  rcases Nat.even_or_odd N with ⟨M, hM⟩ | ⟨M, hM⟩
  · -- even `N ≥ 12`: `θ = 2π/N`
    have h12 : 12 ≤ N := by omega
    refine key (2 * Real.pi * (1 : ℕ) / N) (hpow 1) (fun h2 => ?_) ?_
    · obtain ⟨n, hn⟩ := hsq 1 h2
      have : (12 : ℤ) ≤ N := by exact_mod_cast h12
      push_cast at hn
      rcases le_or_gt n 0 with hn0 | hn0 <;> nlinarith
    · have hN12 : (12 : ℝ) ≤ N := by exact_mod_cast h12
      have hle : 2 * Real.pi * (1 : ℕ) / N ≤ Real.pi / 6 := by
        rw [Nat.cast_one, mul_one, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [Real.pi_pos]
      have hnn : 0 ≤ 2 * Real.pi * (1 : ℕ) / N := by positivity
      have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hle
      rw [Real.sin_pi_div_six] at hs
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))]
      exact hs
  · -- odd `N ≥ 7`: `θ = 2πM/N = π - π/N`
    have h7 : 7 ≤ N := by omega
    refine key _ (hpow M) (fun h2 => ?_) ?_
    · obtain ⟨n, hn⟩ := hsq M h2
      have hM' : (N : ℤ) = 2 * M + 1 := by exact_mod_cast hM
      rw [hM'] at hn
      rcases le_or_gt n 0 with hn0 | hn0 <;> nlinarith
    · have hN7 : (7 : ℝ) ≤ N := by exact_mod_cast h7
      have hM' : (M : ℝ) = (N - 1) / 2 := by
        have : (N : ℝ) = 2 * M + 1 := by exact_mod_cast hM
        linarith
      have hθ : 2 * Real.pi * M / N = Real.pi - Real.pi / N := by
        rw [hM']; field_simp
      rw [hθ, Real.sin_pi_sub]
      have hle : Real.pi / N ≤ Real.pi / 6 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      have hnn : 0 ≤ Real.pi / N := by positivity
      have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hle
      rw [Real.sin_pi_div_six] at hs
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))]
      exact hs

end UnitaryGroup
