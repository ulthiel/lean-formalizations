/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Quaternion algebras inside Hamilton's quaternions

Let `K` be a subfield of `ℂ` which consists of real numbers. A group of matrices over `ℍ` may have
all its entries in a smaller ring `D ⊆ ℍ` containing `K`. This file gives a criterion for `D` to
be a quaternion algebra over `K`. It is used for the symplectic reflection groups in
`Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.EntryRing`.

The criterion (`DefiniteQuaternionAlgebra.IsQuaternionForm`) is that `D` is a subring of `ℍ` which
contains `K`, is closed under conjugation and not commutative, and whose elements have their real
parts in `K`. Then

* `D` is the image of an injective homomorphism from a quaternion algebra `(a, b)` over `K` to `ℍ`,
  where `-a` and `-b` are norms of elements of `D`
  (`DefiniteQuaternionAlgebra.IsQuaternionForm.exists_ringHom`);
* there is an additive projection of `ℍ` onto `D` which is linear over `D` from the left and from
  the right (`DefiniteQuaternionAlgebra.IsQuaternionForm.exists_projection`).

The proofs are our own. The Gram–Schmidt process over `K` gives an orthogonal basis `1, i, j, ij`
of `ℍ` consisting of elements of `D`, in which the elements of `D` are those with coordinates
in `K`.
-/

@[expose] public section

open Module Quaternion

namespace DefiniteQuaternionAlgebra

variable {K : Subfield ℂ}

/-- The embedding into `ℝ` of a subfield of `ℂ` consisting of real numbers. -/
def reHom (hK : ∀ x ∈ K, x.im = 0) : K →+* ℝ where
  toFun x := (x : ℂ).re
  map_one' := by simp
  map_mul' x y := by simp [hK _ x.2]
  map_zero' := by simp
  map_add' x y := by simp

/-- The conditions on a subfield `K` of `ℂ` and a subring `D` of `ℍ` under which `D` is a quaternion
algebra over `K`: the elements of `K` are real and lie in `D`, and `D` is closed under conjugation,
has the real parts of its elements in `K` and is not commutative. -/
structure IsQuaternionForm (K : Subfield ℂ) (D : Subring ℍ) : Prop where
  im_eq_zero : ∀ x ∈ K, x.im = 0
  coe_mem : ∀ x ∈ K, ((x.re : ℝ) : ℍ) ∈ D
  star_mem : ∀ q ∈ D, star q ∈ D
  re_mem : ∀ q ∈ D, ((q.re : ℝ) : ℂ) ∈ K
  exists_not_commute : ∃ p ∈ D, ∃ q ∈ D, p * q ≠ q * p

theorem inner_eq_re (p q : ℍ) : inner ℝ p q = (p * star q).re := rfl

/-- The expansion of a quaternion in four nonzero pairwise orthogonal quaternions. -/
theorem eq_sum_of_orthogonal {e : Fin 4 → ℍ} (h0 : ∀ s, e s ≠ 0)
    (horth : ∀ s t, s ≠ t → (e s * star (e t)).re = 0) (q : ℍ) :
    q = ∑ s, (((q * star (e s)).re / normSq (e s) : ℝ) : ℍ) * e s := by
  have hli : LinearIndependent ℝ e := linearIndependent_of_ne_zero_of_inner_eq_zero h0 horth
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Quaternion.finrank_eq_four]; rfl)
  have hb : ∀ s, b s = e s := fun s => by simp [b]
  have hq := b.sum_repr q
  have hc : ∀ t, b.repr q t = (q * star (e t)).re / normSq (e t) := fun t => by
    rw [eq_div_iff (normSq_ne_zero.mpr (h0 t))]
    conv_rhs => rw [← hq]
    rw [← inner_eq_re, sum_inner, Finset.sum_eq_single t]
    · rw [hb, inner_smul_left, inner_eq_re, self_mul_star]; simp
    · intro s _ hs
      rw [hb, inner_smul_left, inner_eq_re, horth s t hs, mul_zero]
    · simp
  conv_lhs => rw [← hq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hc, hb, coe_mul_eq_smul]

variable {D : Subring ℍ}

namespace IsQuaternionForm

/-- The norms of the elements of `D` lie in `K`. -/
theorem normSq_mem (hD : IsQuaternionForm K D) {q : ℍ} (hq : q ∈ D) :
    ((normSq q : ℝ) : ℂ) ∈ K := by
  have h := hD.re_mem _ (D.mul_mem hq (hD.star_mem q hq))
  rwa [self_mul_star, re_coe] at h

theorem coe_mem_of_mem (hD : IsQuaternionForm K D) {r : ℝ} (hr : (r : ℂ) ∈ K) : (r : ℍ) ∈ D := by
  simpa using hD.coe_mem _ hr

/-- `D` contains two nonzero orthogonal quaternions with real part zero. -/
theorem exists_pure (hD : IsQuaternionForm K D) : ∃ i ∈ D, ∃ j ∈ D, i ≠ 0 ∧ j ≠ 0 ∧
    i.re = 0 ∧ j.re = 0 ∧ (i * star j).re = 0 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hD.exists_not_commute
  have hi : p - (p.re : ℍ) ∈ D := D.sub_mem hp (hD.coe_mem_of_mem (hD.re_mem p hp))
  have hj : q - (q.re : ℍ) ∈ D := D.sub_mem hq (hD.coe_mem_of_mem (hD.re_mem q hq))
  set i := p - (p.re : ℍ) with hidef
  set j₀ := q - (q.re : ℍ) with hjdef
  have hpi : p = i + (p.re : ℍ) := by rw [hidef]; abel
  have hqj : q = j₀ + (q.re : ℍ) := by rw [hjdef]; abel
  have hij : i * j₀ ≠ j₀ * i := fun h => hpq (by
    rw [hpi, hqj, add_mul, mul_add, mul_add, h, add_mul, mul_add, mul_add,
      (coe_commutes q.re i).symm, (coe_commutes p.re j₀), coe_commutes p.re (q.re : ℍ)]
    abel)
  have hi0 : i ≠ 0 := fun h => hij (by rw [h]; simp)
  have hn := normSq_ne_zero.mpr hi0
  set c : ℝ := (j₀ * star i).re / normSq i with hc
  have hcK : (c : ℂ) ∈ K := by
    rw [hc, Complex.ofReal_div]
    exact K.div_mem (hD.re_mem _ (D.mul_mem hj (hD.star_mem _ hi))) (hD.normSq_mem hi)
  have hire : i.re = 0 := by simp [hidef]
  have hjre : j₀.re = 0 := by simp [hjdef]
  refine ⟨i, hi, j₀ - c * i, D.sub_mem hj (D.mul_mem (hD.coe_mem_of_mem hcK) hi), hi0, ?_, hire,
    ?_, ?_⟩
  · intro h
    rw [sub_eq_zero] at h
    exact hij (by rw [h, ← mul_assoc, ← coe_commutes, mul_assoc])
  · rw [re_sub, hjre, coe_mul_eq_smul, re_smul, hire]; simp
  · rw [← inner_eq_re, inner_sub_right, coe_mul_eq_smul, inner_smul_right, real_inner_comm,
      inner_eq_re, inner_eq_re, self_mul_star, re_coe, hc]
    field_simp
    ring

/-- `D` contains an orthogonal basis of `ℍ` of the form `1, i, j, ij`, where `i` and `j` have real
part zero and anticommute. -/
theorem exists_orthogonal (hD : IsQuaternionForm K D) : ∃ i ∈ D, ∃ j ∈ D, i.re = 0 ∧ j.re = 0 ∧
    i * j = -(j * i) ∧ (∀ s, ![1, i, j, i * j] s ≠ 0) ∧ (∀ s, ![1, i, j, i * j] s ∈ D) ∧
    ∀ s t, s ≠ t → (![1, i, j, i * j] s * star (![1, i, j, i * j] t)).re = 0 := by
  obtain ⟨i, hi, j, hj, hi0, hj0, hire, hjre, hij⟩ := hD.exists_pure
  have h1 : i.imI * j.imI + i.imJ * j.imJ + i.imK * j.imK = 0 := by
    simp [hire, hjre] at hij; linarith
  refine ⟨i, hi, j, hj, hire, hjre, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [hire, hjre] <;> linarith
  · intro s; fin_cases s
    · exact one_ne_zero
    · exact hi0
    · exact hj0
    · exact mul_ne_zero hi0 hj0
  · intro s; fin_cases s
    · exact D.one_mem
    · exact hi
    · exact hj
    · exact D.mul_mem hi hj
  · intro s t hst
    fin_cases s <;> fin_cases t <;> try exact absurd rfl hst
    all_goals simp [hire, hjre]
    all_goals first | linear_combination h1 | linear_combination -h1 | ring

/-- There is an additive projection of `ℍ` onto `D` which is linear over `D` from both sides. -/
theorem exists_projection (hD : IsQuaternionForm K D) : ∃ l : ℍ →+ ℍ, (∀ h, l h ∈ D) ∧
    (∀ d ∈ D, l d = d) ∧ ∀ d ∈ D, ∀ h, l (h * d) = l h * d ∧ l (d * h) = d * l h := by
  obtain ⟨i, hi, j, hj, -, -, -, he0, heD, horth⟩ := hD.exists_orthogonal
  set e := ![1, i, j, i * j]
  have hnK : ∀ s, ((normSq (e s) : ℝ) : ℂ) ∈ K := fun s => hD.normSq_mem (heD s)
  -- A `K`-linear retraction `μ : ℝ → K`.
  let φ := reHom hD.im_eq_zero
  let : Module K ℝ := Module.compHom ℝ φ
  have hsm : ∀ (x : K) (r : ℝ), x • r = (x : ℂ).re * r := fun x r => rfl
  let φl : K →ₗ[K] ℝ :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := fun x y => by
        rw [hsm, smul_eq_mul, φ.map_mul]; rfl }
  obtain ⟨ν, hν⟩ := φl.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr φ.injective)
  have hcoe : ∀ x : K, (((x : ℂ).re : ℝ) : ℂ) = x := fun x => by
    apply Complex.ext <;> simp [hD.im_eq_zero _ x.2]
  let μ : ℝ →+ ℝ := φ.toAddMonoidHom.comp ν.toAddMonoidHom
  have hμK : ∀ r, ((μ r : ℝ) : ℂ) ∈ K := fun r => by
    change (((ν r : ℂ).re : ℝ) : ℂ) ∈ K; rw [hcoe]; exact (ν r).2
  have hμmul : ∀ x r : ℝ, (x : ℂ) ∈ K → μ (x * r) = x * μ r := fun x r hx => by
    have h1 := congrArg φ (ν.map_smul ⟨x, hx⟩ r)
    rw [hsm, smul_eq_mul, φ.map_mul] at h1
    exact h1
  have hμid : ∀ x : ℝ, (x : ℂ) ∈ K → μ x = x := fun x hx => by
    have h1 := congrArg φ (LinearMap.congr_fun hν ⟨x, hx⟩)
    exact h1
  let l : ℍ →+ ℍ :=
    { toFun := fun h => ∑ s, ((μ (h * star (e s)).re / normSq (e s) : ℝ) : ℍ) * e s
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [add_mul, re_add, map_add, add_div, coe_add, Finset.sum_add_distrib] }
  have hl : ∀ h, l h = ∑ s, ((μ (h * star (e s)).re / normSq (e s) : ℝ) : ℍ) * e s := fun h => rfl
  have hlD : ∀ h, l h ∈ D := fun h => by
    rw [hl]
    refine D.sum_mem fun s _ => D.mul_mem (hD.coe_mem_of_mem ?_) (heD s)
    rw [Complex.ofReal_div]
    exact K.div_mem (hμK _) (hnK s)
  -- `re (l h * d̄) = μ (re (h * d̄))` for `d ∈ D`.
  have key : ∀ h, ∀ d ∈ D, (l h * star d).re = μ (h * star d).re := by
    intro h d hd
    have hds := eq_sum_of_orthogonal he0 horth d
    set c : Fin 4 → ℝ := fun s => (d * star (e s)).re / normSq (e s) with hc
    have hcK : ∀ s, ((c s : ℝ) : ℂ) ∈ K := fun s => by
      rw [hc, Complex.ofReal_div]
      exact K.div_mem (hD.re_mem _ (D.mul_mem hd (hD.star_mem _ (heD s)))) (hnK s)
    have h2 : ∀ q : ℍ, (q * star d).re = ∑ s, c s * (q * star (e s)).re := fun q => by
      conv_lhs => rw [hds]
      rw [← inner_eq_re, inner_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coe_mul_eq_smul, inner_smul_right, inner_eq_re]
    have h3 : ∀ t, (l h * star (e t)).re = μ (h * star (e t)).re := fun t => by
      rw [hl, ← inner_eq_re, sum_inner, Finset.sum_eq_single t]
      · rw [coe_mul_eq_smul, inner_smul_left, inner_eq_re, self_mul_star, re_coe]
        simp [div_mul_cancel₀ _ (normSq_ne_zero.mpr (he0 t))]
      · intro s _ hs
        rw [coe_mul_eq_smul, inner_smul_left, inner_eq_re, horth s t hs, mul_zero]
      · simp
    rw [h2, h2, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [h3, hμmul _ _ (hcK s)]
  have hext : ∀ x ∈ D, ∀ y ∈ D, (∀ d ∈ D, (x * star d).re = (y * star d).re) → x = y := by
    intro x hx y hy h
    have h1 := h (x - y) (D.sub_mem hx hy)
    rw [← sub_eq_zero, ← re_sub, ← sub_mul, self_mul_star, re_coe, normSq_eq_zero] at h1
    exact sub_eq_zero.mp h1
  refine ⟨l, hlD, fun d hd => hext _ (hlD _) _ hd fun d' hd' => ?_, fun d hd h =>
    ⟨hext _ (hlD _) _ (D.mul_mem (hlD _) hd) fun d' hd' => ?_,
      hext _ (hlD _) _ (D.mul_mem hd (hlD _)) fun d' hd' => ?_⟩⟩
  · rw [key _ _ hd', hμid _ (hD.re_mem _ (D.mul_mem hd (hD.star_mem _ hd')))]
  · have h1 := key h (d' * star d) (D.mul_mem hd' (hD.star_mem _ hd))
    rw [star_mul, star_star, ← mul_assoc, ← mul_assoc] at h1
    rw [key _ _ hd', h1]
  · have h1 := key h (star d * d') (D.mul_mem (hD.star_mem _ hd) hd')
    have h2 : ∀ x : ℍ, (d * x * star d').re = (x * star (star d * d')).re := fun x => by
      rw [star_mul, star_star, ← mul_assoc, mul_assoc]; simp only [re_mul]; simp; ring
    rw [key _ _ hd', h2, h2, h1]

/-- **`D` is a quaternion algebra over `K`.** There are `a, b ∈ K` and an injective ring
homomorphism `f` from the quaternion algebra `(a, b)` over `K` to `ℍ` which is the inclusion on `K`
and has image `D`. Moreover `a = -|f(i)|²` and `b = -|f(j)|²`. -/
theorem exists_ringHom (hD : IsQuaternionForm K D) : ∃ (a b : K) (f : ℍ[K,a,b] →+* ℍ),
    (∀ x : K, f (algebraMap K _ x) = (((x : ℂ).re : ℝ) : ℍ)) ∧ Function.Injective f ∧
      f.range = D ∧ (a : ℂ) = ((-normSq (f ⟨0, 1, 0, 0⟩) : ℝ) : ℂ) ∧
      (b : ℂ) = ((-normSq (f ⟨0, 0, 1, 0⟩) : ℝ) : ℂ) := by
  obtain ⟨i, hi, j, hj, hire, hjre, hij, he0, heD, horth⟩ := hD.exists_orthogonal
  let φ := reHom hD.im_eq_zero
  have hφ : ∀ x : K, φ x = (x : ℂ).re := fun x => rfl
  let : Algebra K ℍ := ((algebraMap ℝ ℍ).comp φ).toAlgebra' fun c x => by
    exact Algebra.commutes (φ c) x
  have hsm : ∀ (x : K) (q : ℍ), x • q = ((φ x : ℝ) : ℍ) * q := fun x q => rfl
  have hsq : ∀ q : ℍ, q.re = 0 → q * q = ((-normSq q : ℝ) : ℍ) := fun q hq => by
    have h1 : star q = -q := by ext <;> simp [hq]
    have h2 := self_mul_star q
    rw [h1, mul_neg] at h2
    rw [coe_neg, ← h2, neg_neg]
  let a : K := ⟨((-normSq i : ℝ) : ℂ), by
    rw [Complex.ofReal_neg]; exact K.neg_mem (hD.normSq_mem hi)⟩
  let b : K := ⟨((-normSq j : ℝ) : ℂ), by
    rw [Complex.ofReal_neg]; exact K.neg_mem (hD.normSq_mem hj)⟩
  have ha : φ a = -normSq i := Complex.ofReal_re _
  have hb : φ b = -normSq j := Complex.ofReal_re _
  let B : QuaternionAlgebra.Basis ℍ a 0 b :=
    { i := i, j := j, k := i * j
      i_mul_i := by rw [hsm, ha, zero_smul, add_zero, mul_one, hsq i hire]
      j_mul_j := by rw [hsm, hb, mul_one, hsq j hjre]
      i_mul_j := rfl
      j_mul_i := by rw [zero_smul, zero_sub, hij, neg_neg] }
  have hB : ∀ x, B.liftHom x = ∑ s, ((φ (![x.re, x.imI, x.imJ, x.imK] s) : ℝ) : ℍ) *
      ![1, i, j, i * j] s := fun x => by
    rw [Fin.sum_univ_four]
    change ((φ x.re : ℝ) : ℍ) + _ * i + _ * j + _ * (i * j) = _ * 1 + _ * i + _ * j + _ * (i * j)
    rw [mul_one]
    rfl
  have hBi : B.liftHom ⟨0, 1, 0, 0⟩ = i := by rw [hB, Fin.sum_univ_four]; simp
  have hBj : B.liftHom ⟨0, 0, 1, 0⟩ = j := by rw [hB, Fin.sum_univ_four]; simp
  refine ⟨a, b, (B.liftHom : ℍ[K,a,b] →+* ℍ), fun x => B.liftHom.commutes x, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    change B.liftHom x = 0 at hx
    have h1 : ∀ t, ![x.re, x.imI, x.imJ, x.imK] t = 0 := fun t => by
      have h2 := congrArg (fun q => inner ℝ q (![1, i, j, i * j] t)) hx
      simp only [hB, sum_inner, inner_zero_left] at h2
      rw [Finset.sum_eq_single t, coe_mul_eq_smul, inner_smul_left, inner_eq_re, self_mul_star,
        re_coe, mul_eq_zero, or_iff_left (normSq_ne_zero.mpr (he0 t))] at h2
      · exact (map_eq_zero_iff φ φ.injective).mp h2
      · intro s _ hs
        rw [coe_mul_eq_smul, inner_smul_left, inner_eq_re, horth s t hs, mul_zero]
      · simp
    exact QuaternionAlgebra.ext (h1 0) (h1 1) (h1 2) (h1 3)
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      change B.liftHom x ∈ D
      rw [hB]
      exact D.sum_mem fun s _ => D.mul_mem (hD.coe_mem _ (Subtype.property _)) (heD s)
    · intro hq
      have hc : ∀ s, (((q * star (![1, i, j, i * j] s)).re / normSq (![1, i, j, i * j] s) : ℝ) : ℂ)
          ∈ K := fun s => by
        rw [Complex.ofReal_div]
        exact K.div_mem (hD.re_mem _ (D.mul_mem hq (hD.star_mem _ (heD s))))
          (hD.normSq_mem (heD s))
      refine ⟨⟨⟨_, hc 0⟩, ⟨_, hc 1⟩, ⟨_, hc 2⟩, ⟨_, hc 3⟩⟩, ?_⟩
      change B.liftHom _ = q
      rw [hB]
      conv_rhs => rw [eq_sum_of_orthogonal he0 horth q]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      rfl
  · change _ = ((-normSq (B.liftHom ⟨0, 1, 0, 0⟩) : ℝ) : ℂ); rw [hBi]
  · change _ = ((-normSq (B.liftHom ⟨0, 0, 1, 0⟩) : ℝ) : ℂ); rw [hBj]

end IsQuaternionForm

end DefiniteQuaternionAlgebra
