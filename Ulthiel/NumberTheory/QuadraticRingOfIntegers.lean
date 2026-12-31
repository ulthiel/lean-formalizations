/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.NumberTheory.QuadraticPID

/-!
# Rings of integers of quadratic and biquadratic fields

Let `K` be a number field of degree `2` with an element `α` of its ring of integers such that
`α² = a + b α`, where `d = b² + 4a` is a fundamental discriminant. Then the ring of integers of `K`
is `ℤ[α]` (`NumberField.adjoin_eq_top_of_sq_eq`). If `K` has degree `4` and contains two such
elements `α`, `β` whose discriminants are coprime, then the ring of integers of `K` is `ℤ[α, β]`
(`NumberField.adjoin_pair_eq_top_of_isCoprime`).

The first statement follows from Mathlib's identification of `QuadraticAlgebra ℤ a b` with the
ring of integers of `QuadraticAlgebra ℚ a b` for a fundamental discriminant. For the second, the
quadratic subfields `ℚ(α)` and `ℚ(β)` are linearly disjoint and their different ideals are
coprime, so Mathlib shows that the rings of integers of the two subfields generate that of `K`.
-/

public section

open NumberField Module IntermediateField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- A root of a monic integral quadratic polynomial is integral over `ℤ`. -/
theorem isIntegral_of_sq_eq {z : K} {a b : ℤ} (hz : z ^ 2 = a + b * z) : IsIntegral ℤ z := by
  refine ⟨Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-b) * Polynomial.X +
    Polynomial.C (-a), Polynomial.leadingCoeff_quadratic (R := ℤ) (b := -b) (c := -a)
    one_ne_zero, ?_⟩
  rw [← Polynomial.aeval_def, map_add, map_add, map_mul, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_C, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  simp only [eq_intCast, Int.cast_one, Int.cast_neg, hz]
  ring

/-- **The ring of integers of a quadratic field.** Let `K` be a number field of degree `2` and
`α` an element of its ring of integers with `α² = a + b α`, where `b² + 4a` is a fundamental
discriminant. Then the ring of integers of `K` is `ℤ[α]`. -/
theorem adjoin_eq_top_of_sq_eq (hK : finrank ℚ K = 2) {a b : ℤ}
    [Fact (Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b))]
    [Fact (¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ)))] {α : 𝓞 K}
    (hα : α ^ 2 = a + b * α) : Algebra.adjoin ℤ {α} = ⊤ := by
  have hz : (α : K) * α = (a : ℚ) • 1 + (b : ℚ) • (α : K) := by
    have := congrArg (algebraMap (𝓞 K) K) hα
    simp only [map_pow, map_add, map_mul, map_intCast] at this
    rw [← sq, this, Algebra.smul_def, Algebra.smul_def]
    simp
  let φ := QuadraticAlgebra.lift (R := ℚ) (a := a) (b := b) (A := K) ⟨α, hz⟩
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
      (by rw [QuadraticAlgebra.finrank_eq_two, hK])).mp hinj
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨w, hw⟩ := hsurj y
  have hwi : IsIntegral ℤ w :=
    (isIntegral_algHom_iff (φ.restrictScalars ℤ) hinj).mp (hw ▸ RingOfIntegers.isIntegral_coe y)
  obtain ⟨u, hu⟩ := (IsIntegralClosure.isIntegral_iff (A := QuadraticAlgebra ℤ a b)).mp hwi
  have hy : y = (u.re : 𝓞 K) + (u.im : 𝓞 K) * α := by
    apply RingOfIntegers.ext
    rw [← hw, ← hu]
    simp only [φ]
    simp [Rat.smul_def]
  rw [hy]
  exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) (Algebra.subset_adjoin rfl))

omit [NumberField K] in
/-- An element of the ring of integers of `K` that lies in an intermediate field `F` gives an
element of the ring of integers of `F`. -/
noncomputable def ringOfIntegersOfMem (F : IntermediateField ℚ K) (α : 𝓞 K) (h : (α : K) ∈ F) :
    𝓞 F :=
  ⟨⟨α, h⟩, (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K)
    (algebraMap F K).injective).mp (RingOfIntegers.isIntegral_coe α)⟩

theorem algebraMap_ringOfIntegersOfMem (F : IntermediateField ℚ K) (α : 𝓞 K)
    (h : (α : K) ∈ F) : algebraMap (𝓞 F) (𝓞 K) (ringOfIntegersOfMem F α h) = α :=
  RingOfIntegers.ext rfl

/-- **The ring of integers of a biquadratic field.** Let `K` be a number field of degree `4`, and
let `α`, `β` be elements of its ring of integers with `α² = a + b α` and `β² = c + d β`, where
`b² + 4a` and `d² + 4c` are coprime fundamental discriminants. Then the ring of integers of `K` is
`ℤ[α, β]`. -/
theorem adjoin_pair_eq_top_of_isCoprime (hK : finrank ℚ K = 4) {a b c d : ℤ}
    [Fact (Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b))]
    [Fact (¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ)))]
    [Fact (Int.IsFundamentalDiscr (QuadraticAlgebra.discr c d))]
    [Fact (¬ IsSquare (QuadraticAlgebra.discr (c : ℚ) (d : ℚ)))]
    (hcop : IsCoprime (QuadraticAlgebra.discr a b) (QuadraticAlgebra.discr c d))
    {α β : 𝓞 K} (hα : α ^ 2 = a + b * α) (hβ : β ^ 2 = c + d * β) :
    Algebra.adjoin ℤ {α, β} = ⊤ := by
  have hx : (α : K) ^ 2 = a + b * (α : K) := by
    simpa using congrArg (algebraMap (𝓞 K) K) hα
  have hy : (β : K) ^ 2 = c + d * (β : K) := by
    simpa using congrArg (algebraMap (𝓞 K) K) hβ
  set F₁ := ℚ⟮(α : K)⟯
  set F₂ := ℚ⟮(β : K)⟯
  have f₁ : finrank ℚ F₁ = 2 := finrank_adjoin_eq_two_of_not_isSquare Fact.out hx
  have f₂ : finrank ℚ F₂ = 2 := finrank_adjoin_eq_two_of_not_isSquare Fact.out hy
  have : Algebra.IsQuadraticExtension ℚ F₁ := ⟨f₁⟩
  have : IsGalois ℚ F₁ := ⟨⟩
  have hcop' : IsCoprime (discr F₁) (discr F₂) := by
    rw [discr_adjoin_eq hx, discr_adjoin_eq hy]; exact hcop
  have hld := linearDisjoint_of_isGalois_isCoprime_discr K F₁ F₂ hcop'
  have hsup : F₁ ⊔ F₂ = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [hld.finrank_sup, IntermediateField.finrank_top', hK, f₁, f₂]
  set α₁ := ringOfIntegersOfMem F₁ α (mem_adjoin_simple_self ℚ _)
  set β₂ := ringOfIntegersOfMem F₂ β (mem_adjoin_simple_self ℚ _)
  have hα₁ : algebraMap (𝓞 F₁) (𝓞 K) α₁ = α := algebraMap_ringOfIntegersOfMem _ _ _
  have hβ₂ : algebraMap (𝓞 F₂) (𝓞 K) β₂ = β := algebraMap_ringOfIntegersOfMem _ _ _
  have hs : Algebra.adjoin ℤ {α₁} = ⊤ := adjoin_eq_top_of_sq_eq f₁ (by
    apply FaithfulSMul.algebraMap_injective (𝓞 F₁) (𝓞 K)
    simp only [map_pow, map_add, map_mul, map_intCast, hα₁]
    exact hα)
  have ht : Algebra.adjoin ℤ {β₂} = ⊤ := adjoin_eq_top_of_sq_eq f₂ (by
    apply FaithfulSMul.algebraMap_injective (𝓞 F₂) (𝓞 K)
    simp only [map_pow, map_add, map_mul, map_intCast, hβ₂]
    exact hβ)
  have := IsDedekindDomain.adjoin_union_eq_top_of_isCoprime_differentialIdeal ℤ (𝓞 K) (𝓞 F₁)
    (𝓞 F₂) hld (by simp [← sup_toSubalgebra_of_left, hsup])
    (isCoprime_differentIdeal_of_isCoprime_discr _ hcop') hs ht
  rwa [Set.image_singleton, Set.image_singleton, Set.singleton_union, hα₁, hβ₂] at this

end NumberField
