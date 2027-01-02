/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.RingTheory.EuclideanOrder
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MaximalOrderMonomial
public import Mathlib.FieldTheory.PrimeField

/-!
# Groups over a Euclidean order

Let `G` be a finite group such that the algebra spanned by `G` over its trace field `K` is the
algebra of `n × n` matrices over a quaternion algebra `D = (α, β)`. If `D` contains an order `O`
such that every element of `D` differs from an element of `O` by an element whose norm to `ℚ` has
absolute value less than one, then `G` is realized over a maximal order
(`HasQuaternionAlgebra.isDefinedOverMaximalOrder_of_euclidean`). This needs no knowledge of the
matrices of `G`: a maximal order containing `O` is Euclidean as well, and every finite group of
matrices over `D` can be conjugated into the matrices over it
(`Ulthiel/RingTheory/EuclideanOrder.lean`).

Over `ℚ`, the maximal orders in the definite quaternion algebras of discriminant 2, 3 and 5 are
Euclidean, and no others [Voi21, Exercise 25.6]. All three algebras occur for symplectic reflection
groups. We treat `(-1, -1)` of discriminant 2 and `(-1, -3)` of discriminant 3 here, and `(-2, -5)`
of discriminant 5 in `MaximalOrderFive.lean`.

## Reference

* [Voi21] J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021.
-/

@[expose] public section

open Module End UnitaryGroup Quaternion
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {u v : ℍ}

/-! ### Norms -/

/-- The norm of an integral quaternion is integral. -/
theorem isIntegral_normSq {q : ℍ} (hq : IsIntegral ℤ q) : IsIntegral ℤ (normSq q) := by
  -- `q` lies in a copy of `ℂ`
  obtain ⟨f, z, hz, hzq⟩ : ∃ (f : ℂ →ₐ[ℝ] ℍ) (z : ℂ), f z = q ∧
      Complex.normSq z = normSq q := by
    by_cases h0 : q.im = 0
    · have h1 := Quaternion.re_add_im q
      rw [h0, add_zero] at h1
      refine ⟨Quaternion.ofComplex, q.re, ?_, ?_⟩
      · conv_rhs => rw [← h1]
        ext <;> simp
      · rw [← h1, normSq_coe]; simp [Complex.normSq_apply, pow_two]
    · have hr : 0 < normSq q.im := lt_of_le_of_ne normSq_nonneg (Ne.symm (by simpa using h0))
      set r := √(normSq q.im) with hrdef
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      have hrr : r * r = normSq q.im := Real.mul_self_sqrt hr.le
      have h2 : q.im * q.im = ((-(r * r) : ℝ) : ℍ) := by
        rw [hrr, normSq_def']; ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe,
          Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_im, Quaternion.imI_im,
          Quaternion.imJ_im, Quaternion.imK_im] <;> ring
      let w : ℍ := ((r⁻¹ : ℝ) : ℍ) * q.im
      have hw : w * w = -1 := by
        have h3 : w * w = ((r⁻¹ * r⁻¹ : ℝ) : ℍ) * (q.im * q.im) := by
          rw [Quaternion.coe_mul]
          calc _ = ((r⁻¹ : ℝ) : ℍ) * (q.im * ((r⁻¹ : ℝ) : ℍ)) * q.im := by
                simp only [w, mul_assoc]
            _ = _ := by rw [← coe_commutes]; simp only [mul_assoc]
        rw [h3, h2, ← Quaternion.coe_mul, show r⁻¹ * r⁻¹ * -(r * r) = -1 by field_simp]
        ext <;> simp
      refine ⟨Complex.liftAux w hw, ⟨q.re, r⟩, ?_, ?_⟩
      swap
      · rw [Complex.normSq_mk, hrr, normSq_def', normSq_def']; simp; ring
      rw [Complex.liftAux_apply]
      have h4 : r • w = q.im := by
        rw [← Quaternion.coe_mul_eq_smul, ← mul_assoc, ← Quaternion.coe_mul, mul_inv_cancel₀ hr0]
        simp
      change algebraMap ℝ ℍ q.re + r • w = q
      rw [h4]; exact Quaternion.re_add_im q
  have hz' : IsIntegral ℤ z := by
    have h1 : Function.Injective (f.toRingHom.toIntAlgHom) := f.toRingHom.injective
    exact (isIntegral_algHom_iff _ h1).mp (show IsIntegral ℤ (f z) from hz ▸ hq)
  refine (isIntegral_algebraMap_iff (B := ℂ)).mp ?_
  change IsIntegral ℤ ((normSq q : ℝ) : ℂ)
  rw [← hzq, ← Complex.mul_conj]
  exact hz'.mul (hz'.map (starRingEnd ℂ).toIntAlgHom)

/-- The elements of the smallest subfield of `ℂ` are the rational numbers. -/
theorem exists_ratCast_eq_of_mem_bot {x : ℂ} (hx : x ∈ (⊥ : Subfield ℂ)) : ∃ q : ℚ, x = q := by
  rw [Subfield.bot_eq_of_charZero] at hx
  obtain ⟨q, hq⟩ := hx
  exact ⟨q, by rw [← hq]; simp⟩

/-- **Groups over a Euclidean order.** Suppose that the quaternion algebra `(α, β)` over `K` is
realized in `ℍ` and contains a subring `O` which is a finitely generated `ℤ`-module, such that every
element of it differs from an element of `O` by a quaternion whose reduced norm has a norm to `ℚ` of
absolute value less than one. Then every finite group with this quaternion algebra is realized over
a maximal order. -/
theorem HasQuaternionAlgebra.isDefinedOverMaximalOrder_of_euclidean [Finite G] {n : ℕ}
    {K : Subfield ℂ} {α β : K} (h : HasQuaternionAlgebra G n K α β)
    (hK : ∀ x ∈ K, x.im = 0) (hq : IsQuatPair α β u v)
    (hα : α ≠ 0) (hβ : β ≠ 0) {O : Subring ℍ} (hO : O.toIntSubmodule.FG) (hOR : O ≤ hq.ring hK)
    (hN : ∀ q ∈ hq.ring hK, normSq q ∈ realField K)
    (hE : ∀ q ∈ hq.ring hK, ∃ r ∈ O, ∀ x : K, (x : ℂ) = (normSq (q - r) : ℝ) →
      |Algebra.norm ℚ x| < 1) :
    IsDefinedOverMaximalOrder G n K α β := by
  obtain ⟨hKG, ⟨φ⟩⟩ := h
  have hinj := hq.injective_hom hK hα hβ
  have hfK : FiniteDimensional ℚ K := hKG ▸ finiteDimensional_traceField
  have hfin : FiniteDimensional ℚ ℍ[K,α,β] := Module.Finite.trans K _
  have : NoZeroDivisors ℍ[K,α,β] := hinj.noZeroDivisors _ (map_zero _) (map_mul _)
  have : IsStablyFiniteRing ℍ[K,α,β] := .of_injective _ hinj
  let f := hq.hom hK
  have hO' : (O.comap f).toIntSubmodule.FG := by
    refine Submodule.fg_of_fg_map_injective f.toAddMonoidHom.toIntLinearMap hinj ?_
    convert hO using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hOR hx
      exact ⟨y, hx, rfl⟩
  obtain ⟨M, hM, hOM⟩ := Subring.exists_isMaximalOrder_of_fg hO'
  -- the reduced norm
  let ν : ℍ[K,α,β] → K := fun x => ⟨(normSq (f x) : ℝ), hN (f x) ⟨x, rfl⟩⟩
  have hP : M.HasPrincipalLeftIdeals := by
    refine Subring.hasPrincipalLeftIdeals_of_norm hM.prop (fun x => |(Algebra.norm ℚ (ν x) : ℝ)|)
      (fun x y => ?_) (fun x hx => ?_) ?_ (fun x hx => ?_) (fun x => ?_)
    · have h1 : ν (x * y) = ν x * ν y := Subtype.ext (by simp [ν, map_mul])
      simp only [h1, map_mul, Rat.cast_mul, abs_mul]
    · have h1 : ν x ≠ 0 := fun h0 => by
        have h2 : normSq (f x) = 0 := Complex.ofReal_eq_zero.mp (congrArg Subtype.val h0)
        exact hx (hinj (by rw [map_zero]; exact normSq_eq_zero.mp h2))
      exact abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr h1)
    · have h1 : ν 0 = 0 := Subtype.ext (by simp [ν])
      simp [h1]
    · have h1 : IsIntegral ℤ x := IsIntegral.of_mem_of_fg (subalgebraOfSubring M) hM.prop.fg x hx
      have h2 := (isIntegral_normSq (h1.map f.toIntAlgHom)).map Complex.ofRealHom.toIntAlgHom
      have h3 : IsIntegral ℤ (ν x) :=
        (isIntegral_algHom_iff K.subtype.toIntAlgHom Subtype.val_injective).mp h2
      obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ h3)
      exact ⟨|k|, by rw [← hk]; simp⟩
    · obtain ⟨r, hr, h1⟩ := hE (f x) ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := hOR hr
      refine ⟨y, hOM hr, ?_⟩
      have h2 := h1 (ν (x - y)) (by simp only [ν, map_sub]; rfl)
      exact_mod_cast h2
  let ρ : G →* Matrix (Fin n) (Fin n) ℍ[K,α,β] :=
    { toFun := fun g => φ ⟨linMap g, linMap_mem_spanAlg g.2⟩
      map_one' := by rw [← map_one φ]; rfl
      map_mul' := fun g g' => by rw [← map_mul]; rfl }
  obtain ⟨P, hP'⟩ := hP.exists_conj_mem hM.prop.fg (MonoidHom.mrange ρ) (Set.finite_range ρ)
  refine ⟨M, φ.trans (MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct P)), hM,
    fun g hg i j => ?_⟩
  have h1 := hP' (ρ ⟨g, hg⟩) ⟨_, rfl⟩ i j
  rw [AlgEquiv.trans_apply, MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def]
  exact h1

/-- The criterion `isDefinedOverMaximalOrder_of_euclidean` for the field of rational numbers. -/
theorem HasQuaternionAlgebra.isDefinedOverMaximalOrder_of_euclidean_rat [Finite G] {n : ℕ}
    {α β : (⊥ : Subfield ℂ)} (h : HasQuaternionAlgebra G n ⊥ α β) (hq : IsQuatPair α β u v)
    (hα : α ≠ 0) (hβ : β ≠ 0) {O : Subring ℍ} (hO : O.toIntSubmodule.FG)
    (hOR : O ≤ hq.ring im_eq_zero_of_mem_bot)
    (hN : ∀ q ∈ hq.ring im_eq_zero_of_mem_bot, normSq q ∈ realField (⊥ : Subfield ℂ))
    (hE : ∀ q ∈ hq.ring im_eq_zero_of_mem_bot, ∃ r ∈ O, normSq (q - r) < 1) :
    IsDefinedOverMaximalOrder G n ⊥ α β := by
  refine h.isDefinedOverMaximalOrder_of_euclidean im_eq_zero_of_mem_bot hq hα hβ hO hOR hN
    fun q hq' => ?_
  obtain ⟨r, hr, h1⟩ := hE q hq'
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := exists_ratCast_eq_of_mem_bot x.2
  have h2 : x = algebraMap ℚ (⊥ : Subfield ℂ) t := Subtype.ext (by rw [ht]; simp)
  have h3 : normSq (q - r) = t := by rw [hx] at ht; exact_mod_cast ht
  have h4 : 0 ≤ t := by have := h3 ▸ (normSq_nonneg (a := q - r)); exact_mod_cast this
  have h5 : t < 1 := by rw [h3] at h1; exact_mod_cast h1
  have hf : FiniteDimensional ℚ (⊥ : Subfield ℂ) := h.1 ▸ finiteDimensional_traceField
  rw [h2, Algebra.norm_algebraMap, abs_pow, abs_of_nonneg h4]
  exact pow_lt_one₀ h4 h5 Module.finrank_pos.ne'

/-! ### The Hurwitz quaternions -/

/-- Every real number has distance at most `1/2` from an integer. -/
theorem exists_int_sub_sq_le (r : ℝ) : ∃ k : ℤ, |r - k| ≤ 1 / 2 := ⟨round r, abs_sub_round r⟩

/-- Every finite group with trace field `ℚ` and quaternion algebra `(-1, -1)` is realized over a
maximal order. The Euclidean order is the ring of Hurwitz quaternions [Voi21, Paragraph 11.3.1]. -/
theorem HasQuaternionAlgebra.isDefinedOverMaximalOrder_hurwitz [Finite G] {n : ℕ}
    (h : HasQuaternionAlgebra G n ⊥ (-1) (-1)) : IsDefinedOverMaximalOrder G n ⊥ (-1) (-1) := by
  let O := Subring.closure ((fun x : ℍˣ => (x : ℍ)) '' cohenT)
  have hT : ∀ t ∈ cohenT, (t : ℍ) ∈ O := fun t ht => Subring.subset_closure ⟨t, ht, rfl⟩
  have hunit : ∀ {q : ℍ}, IsHurwitz q → normSq q = 1 → q ∈ O := fun hq hn => by
    have h1 : cohenT = hurwitzUnits := by
      have := finite_hurwitzUnits
      exact Subgroup.eq_of_le_of_card_ge cohenT_le_hurwitzUnits
        (by rw [card_cohenT]; exact card_hurwitzUnits_le)
    have h2 := norm_eq_one_of_normSq hn
    exact hT (Units.mk0 _ (ne_zero_of_norm h2)) (h1 ▸ ⟨hq, h2⟩)
  have hint : ∀ a b c d : ℤ, (⟨a, b, c, d⟩ : ℍ) ∈ O := fun a b c d => by
    have hi := hunit (q := ⟨0, 1, 0, 0⟩) (isHurwitz_int ⟨0, 1, 0, 0, by ext <;> simp⟩)
      (by rw [normSq_def']; norm_num)
    have hj := hunit (q := ⟨0, 0, 1, 0⟩) (isHurwitz_int ⟨0, 0, 1, 0, by ext <;> simp⟩)
      (by rw [normSq_def']; norm_num)
    have hk := hunit (q := ⟨0, 0, 0, 1⟩) (isHurwitz_int ⟨0, 0, 0, 1, by ext <;> simp⟩)
      (by rw [normSq_def']; norm_num)
    have h1 := add_mem (add_mem (add_mem (intCast_mem O a) (mul_mem (intCast_mem O b) hi))
      (mul_mem (intCast_mem O c) hj)) (mul_mem (intCast_mem O d) hk)
    convert h1 using 1
    ext <;> simp
  refine h.isDefinedOverMaximalOrder_of_euclidean_rat isQuatPair_I_J neg_one_ne_zero'
    neg_one_ne_zero' (fg_closure_units cohenT) (Subring.closure_le.mpr ?_) (fun q hq => ?_)
    (fun q hq => ?_)
  · rintro _ ⟨t, ht, rfl⟩; exact mem_ring_of_mem_cohenT _ ht
  · obtain ⟨h1, h2, h3, h4⟩ := (mem_ring_I_J_iff _).mp hq
    rw [normSq_def']
    exact add_mem (add_mem (add_mem (pow_mem h1 2) (pow_mem h2 2)) (pow_mem h3 2)) (pow_mem h4 2)
  · obtain ⟨a, ha⟩ := exists_int_sub_sq_le q.re
    obtain ⟨b, hb⟩ := exists_int_sub_sq_le q.imI
    obtain ⟨c, hc⟩ := exists_int_sub_sq_le q.imJ
    obtain ⟨d, hd⟩ := exists_int_sub_sq_le q.imK
    have hsq : ∀ {x : ℝ}, |x| ≤ 1 / 2 → x ^ 2 ≤ 1 / 4 := fun hx => by
      rw [← sq_abs]; nlinarith [abs_nonneg ‹ℝ›]
    have e : normSq (q - ⟨a, b, c, d⟩) =
        (q.re - a) ^ 2 + (q.imI - b) ^ 2 + (q.imJ - c) ^ 2 + (q.imK - d) ^ 2 := by
      rw [normSq_def']; simp
    have ha := hsq ha; have hb := hsq hb; have hc := hsq hc; have hd := hsq hd
    rcases lt_or_ge (normSq (q - ⟨a, b, c, d⟩)) 1 with h1 | h1
    · exact ⟨_, hint a b c d, h1⟩
    · rw [e] at h1
      have hhalf : ∀ {x : ℝ}, x ^ 2 = 1 / 4 → ∃ s : ℤ, x = (2 * s + 1) / 2 := fun {x} hx => by
        have : (x - 1 / 2) * (x + 1 / 2) = 0 := by linear_combination hx
        rcases mul_eq_zero.mp this with h | h
        · exact ⟨0, by push_cast; linarith⟩
        · exact ⟨-1, by push_cast; linarith⟩
      obtain ⟨a', ha'⟩ := hhalf (le_antisymm ha (by linarith))
      obtain ⟨b', hb'⟩ := hhalf (le_antisymm hb (by linarith))
      obtain ⟨c', hc'⟩ := hhalf (le_antisymm hc (by linarith))
      obtain ⟨d', hd'⟩ := hhalf (le_antisymm hd (by linarith))
      have hh := hunit (q := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩) ⟨1, 0, 0, 0, 0, by ext <;> simp⟩
        (by rw [normSq_def']; norm_num)
      refine ⟨q, ?_, by simp⟩
      convert add_mem (hint (a + a') (b + b') (c + c') (d + d')) hh using 1
      ext
      · simp; linarith
      · simp; linarith
      · simp; linarith
      · simp; linarith

/-! ### The order generated by `ω` and `j` -/

/-- Every finite group with trace field `ℚ` and quaternion algebra `(-1, -3)` is realized over a
maximal order. The Euclidean order is generated by `j` and the sixth root of unity `(1 + √3 i)/2`.
-/
theorem HasQuaternionAlgebra.isDefinedOverMaximalOrder_eisenstein [Finite G] {n : ℕ}
    (h : HasQuaternionAlgebra G n ⊥ (-1) (-3)) : IsDefinedOverMaximalOrder G n ⊥ (-1) (-3) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hq := isQuatPair_J_sqrtThreeI (K := ⊥)
  let w : ℍ := ⟨1 / 2, √3 / 2, 0, 0⟩
  let O := Subring.closure {w, qJ}
  have hw : w ∈ O := Subring.subset_closure (by simp)
  have hJ : qJ ∈ O := Subring.subset_closure (by simp)
  have hO : O.toIntSubmodule.FG := by
    refine fg_closure_pair ?_ ?_ ?_ ?_ ?_
    · convert isIntegral_one using 1; simp [w]
    · convert isIntegral_zero using 1; simp [qJ]
    · convert isIntegral_zero using 1; simp [w, qJ]
    · convert isIntegral_one using 1; rw [normSq_def']; simp [w]; linear_combination h3 / 4
    · convert isIntegral_one using 1; rw [normSq_def']; simp [qJ]
  have hwR : w ∈ hq.ring im_eq_zero_of_mem_bot := by
    have h1 := mul_mem (half_mem_ring hq im_eq_zero_of_mem_bot)
      (add_mem (one_mem _) (hq.right_mem im_eq_zero_of_mem_bot))
    convert h1 using 1
    have e : w = ⟨1 / 2, 1 / 2 * √3, 0, 0⟩ := by ext <;> simp [w]; ring
    rw [e]
    generalize (1 / 2 : ℝ) = r
    ext <;> simp [sqrtThreeI]
  -- the coordinates
  have hcoord : ∀ q ∈ hq.ring im_eq_zero_of_mem_bot, ∃ a b c d : ℚ,
      q = ⟨a, c * √3, b, -(d * √3)⟩ := fun q hqR => by
    obtain ⟨a, b, c, d, rfl⟩ := (hq.mem_ring _).mp hqR
    have hr : ∀ x : (⊥ : Subfield ℂ), ∃ r : ℚ, (x : ℂ).re = r := fun x => by
      obtain ⟨r, hr⟩ := exists_ratCast_eq_of_mem_bot x.2
      exact ⟨r, by rw [hr]; simp⟩
    obtain ⟨a', ha⟩ := hr a; obtain ⟨b', hb⟩ := hr b
    obtain ⟨c', hc⟩ := hr c; obtain ⟨d', hd⟩ := hr d
    refine ⟨a', b', c', d', ?_⟩
    simp only [toQuat, ha, hb, hc, hd]
    ext <;> simp [qJ, sqrtThreeI]
  have hround : ∀ x y : ℝ, ∃ m k : ℤ, (x - (m + k / 2)) ^ 2 + 3 * (y - k / 2) ^ 2 < 1 / 2 := by
    intro x y
    obtain ⟨k, hk⟩ := exists_int_sub_sq_le (2 * y)
    obtain ⟨m, hm⟩ := exists_int_sub_sq_le (x - k / 2)
    refine ⟨m, k, ?_⟩
    rw [abs_le] at hk hm
    nlinarith
  refine h.isDefinedOverMaximalOrder_of_euclidean_rat hq neg_one_ne_zero' neg_three_ne_zero' hO
    (Subring.closure_le.mpr ?_) (fun q hqR => ?_) (fun q hqR => ?_)
  · rintro _ (rfl | rfl)
    exacts [hwR, hq.left_mem _]
  · obtain ⟨a, b, c, d, rfl⟩ := hcoord q hqR
    have h1 : normSq (⟨a, c * √3, b, -(d * √3)⟩ : ℍ) =
        ((a ^ 2 + 3 * c ^ 2 + b ^ 2 + 3 * d ^ 2 : ℚ) : ℝ) := by
      rw [normSq_def']; push_cast; linear_combination ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) * h3
    rw [h1]; exact ratCast_mem_field ⊥ _
  · obtain ⟨a, b, c, d, rfl⟩ := hcoord q hqR
    obtain ⟨m, k, h1⟩ := hround a c
    obtain ⟨m', k', h2⟩ := hround b d
    refine ⟨(m : ℍ) + (k : ℍ) * w + qJ * ((m' : ℍ) + (k' : ℍ) * w), add_mem (add_mem
      (intCast_mem O m) (mul_mem (intCast_mem O k) hw)) (mul_mem hJ (add_mem (intCast_mem O m')
        (mul_mem (intCast_mem O k') hw))), ?_⟩
    have h4 : normSq ((⟨a, c * √3, b, -(d * √3)⟩ : ℍ) -
        ((m : ℍ) + (k : ℍ) * w + qJ * ((m' : ℍ) + (k' : ℍ) * w))) =
        ((a - (m + k / 2)) ^ 2 + 3 * (c - k / 2) ^ 2) +
          ((b - (m' + k' / 2)) ^ 2 + 3 * (d - k' / 2) ^ 2) := by
      rw [normSq_def']
      simp [w, qJ]
      linear_combination (((c : ℝ) - k / 2) ^ 2 + ((d : ℝ) - k' / 2) ^ 2) * h3
    rw [h4]; linarith

end SymplecticReflectionGroup
