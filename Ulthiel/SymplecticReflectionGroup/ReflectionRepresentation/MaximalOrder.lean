/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MaximalOrderCohenETwisted
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MaximalOrderFive
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MaximalOrderOThree
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MaximalOrderOctahedral
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.MaximalOrderPairs
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.QuadraticIntegersClassNumber

/-!
# Integral forms of the symplectic reflection groups which are not complex

Let `G` be a symplectic reflection group of rank `n` which is not complex. The algebra spanned by
`G` over its trace field `K` is the algebra of `n × n` matrices over a quaternion algebra `D` with
center `K` (`QuaternionAlgebraTable.lean`), so `G` can be written by matrices over `D`. For real and
complex reflection groups one asks for matrices over the ring of integers of the field of
definition. Here there are two analogues. Over `D`, the rings of integers are replaced by the
maximal orders. Over `ℂ`, the group `G` cannot be written by matrices over `K`, but it can over
quadratic extensions of `K`, and one asks for matrices over the ring of integers of such an
extension. We prove that both exist:

* `IsQRTypeOf.isDefinedOverMaximalOrder`: there are a maximal order `M` in `D` and an isomorphism of
  the algebra spanned by `G` with the algebra of `n × n` matrices over `D` which maps `G` to
  matrices with entries in `M`.
* `IsQRTypeOf.isDefinedOverQuadraticIntegers`: there are a quadratic extension `K(z)` of `K` and a
  basis of `V` in which the elements of `G` have their matrix entries in the ring of integers of
  `K(z)`.

Every finite group of matrices over `D` stabilizes a lattice over `M`, but this lattice need not be
free, and the same holds for the ring of integers of a splitting field of `D`, so that the theorems
do not follow from general principles. We do not know a reference for them. For most types there is
a Euclidean order in `D`, and then all lattices are free (`MaximalOrderEuclidean.lean`,
`MaximalOrderQuadratic.lean`, `MaximalOrderOctahedral.lean`, `MaximalOrderFive.lean`). For the
groups related to the dicyclic groups (`MaximalOrderMonomial.lean`, `MaximalOrderPairs.lean`),
Cohen's groups `E(H)` (`MaximalOrderCohenE.lean`, `MaximalOrderCohenETwisted.lean`) and the group
`O₃` (`MaximalOrderOThree.lean`) we give a basis. For the integers of a quadratic extension, we use
that the ring of integers is a principal ideal domain (`QuadraticIntegersClassNumber.lean`), or a
stable lattice in `ℍ` (`QuadraticIntegers.lean`).

Orders are taken over `ℤ`, and `D` is regarded as an algebra over `ℚ` [Voi21, Definition 10.2.1]. A
maximal order `M` contains the ring of integers of `K` (`Subring.IsMaximalOrder.mem_of_isIntegral`).

## Reference

* [Voi21] J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021.
-/

@[expose] public section

open Module End UnitaryGroup Quaternion
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- Every finite group with trace field `ℚ`, `ℚ(√2)` or `ℚ(√5)` and quaternion algebra `(-1, -1)` is
realized over a maximal order. -/
theorem HasQuaternionAlgebra.isDefinedOverMaximalOrder_neg_one [Finite G] {n : ℕ} {K : Subfield ℂ}
    {α β : K} (h : HasQuaternionAlgebra G n K α β) (hα : (α : ℂ) = (-1 : ℝ))
    (hβ : (β : ℂ) = (-1 : ℝ)) (hK : K = ⊥ ∨ K = realClosure {√2} ∨ K = realClosure {√5}) :
    IsDefinedOverMaximalOrder G n K α β := by
  obtain rfl : α = -1 := Subtype.ext (by rw [hα]; simp)
  obtain rfl : β = -1 := Subtype.ext (by rw [hβ]; simp)
  rcases hK with rfl | rfl | rfl
  · exact h.isDefinedOverMaximalOrder_hurwitz
  · exact h.isDefinedOverMaximalOrder_octahedral im_eq_zero_of_mem_realClosure
      (mem_realField_realClosure rfl) fun F hF => realClosure_le (by rintro _ rfl; exact hF)
  · exact h.isDefinedOverMaximalOrder_icosian im_eq_zero_of_mem_realClosure
      (mem_realField_realClosure rfl) fun F hF => realClosure_le (by rintro _ rfl; exact hF)

/-- The negative of a natural number in the smallest subfield of `ℂ`, as a complex number. -/
theorem ofNat_coe_bot (n : ℕ) [n.AtLeastTwo] :
    ((-(OfNat.ofNat n) : (⊥ : Subfield ℂ)) : ℂ) = ((-(OfNat.ofNat n) : ℝ) : ℂ) := by
  rw [NegMemClass.coe_neg, show (((OfNat.ofNat n : (⊥ : Subfield ℂ))) : ℂ) = OfNat.ofNat n from rfl]
  push_cast; rfl

/-- Every finite group with trace field `ℚ` and quaternion algebra `(-1, -3)` is realized over a
maximal order. -/
theorem HasQuaternionAlgebra.isDefinedOverMaximalOrder_neg_three [Finite G] {n : ℕ}
    {K : Subfield ℂ} {α β : K} (h : HasQuaternionAlgebra G n K α β) (hα : (α : ℂ) = (-1 : ℝ))
    (hβ : (β : ℂ) = (-3 : ℝ)) (hK : K = ⊥) : IsDefinedOverMaximalOrder G n K α β := by
  subst hK
  obtain rfl : α = -1 := Subtype.ext (by rw [hα]; simp)
  obtain rfl : β = -3 := Subtype.ext (by rw [hβ]; exact (ofNat_coe_bot 3).symm)
  exact h.isDefinedOverMaximalOrder_eisenstein

/-- Every finite group with trace field `ℚ` and quaternion algebra `(-2, -5)` is realized over a
maximal order. -/
theorem HasQuaternionAlgebra.isDefinedOverMaximalOrder_neg_five [Finite G] {n : ℕ}
    {K : Subfield ℂ} {α β : K} (h : HasQuaternionAlgebra G n K α β) (hα : (α : ℂ) = (-2 : ℝ))
    (hβ : (β : ℂ) = (-5 : ℝ)) (hK : K = ⊥) : IsDefinedOverMaximalOrder G n K α β := by
  subst hK
  obtain rfl : α = -2 := Subtype.ext (by rw [hα]; exact (ofNat_coe_bot 2).symm)
  obtain rfl : β = -5 := Subtype.ext (by rw [hβ]; exact (ofNat_coe_bot 5).symm)
  exact h.isDefinedOverMaximalOrder_five

/-- Every finite group with trace field `ℚ`, `ℚ(√2)` or `ℚ(√5)` and quaternion algebra `(-1, -1)` is
realized over a maximal order and over the integers of a quadratic extension. -/
theorem HasQuaternionAlgebra.hasIntegralForms_neg_one [Finite G] [Nontrivial V] {n : ℕ}
    {K : Subfield ℂ} {α β : K} (h : HasQuaternionAlgebra G n K α β) (hn : finrank ℂ V = 2 * n)
    (hα : (α : ℂ) = (-1 : ℝ)) (hβ : (β : ℂ) = (-1 : ℝ))
    (hK : K = ⊥ ∨ K = realClosure {√2} ∨ K = realClosure {√5}) : HasIntegralForms G n K α β :=
  ⟨h.isDefinedOverMaximalOrder_neg_one hα hβ hK, h.isDefinedOverQuadraticIntegers_neg_one hα
    (fun h0 => by rw [h0] at hβ; norm_num at hβ) hn
    (by rcases hK with h | h | h <;> simp only [h, true_or, or_true])⟩

/-- Every finite group with trace field `ℚ` and quaternion algebra `(-1, -3)` is realized over a
maximal order and over the integers of a quadratic extension. -/
theorem HasQuaternionAlgebra.hasIntegralForms_neg_three [Finite G] [Nontrivial V] {n : ℕ}
    {K : Subfield ℂ} {α β : K} (h : HasQuaternionAlgebra G n K α β) (hn : finrank ℂ V = 2 * n)
    (hα : (α : ℂ) = (-1 : ℝ)) (hβ : (β : ℂ) = (-3 : ℝ)) (hK : K = ⊥) : HasIntegralForms G n K α β :=
  ⟨h.isDefinedOverMaximalOrder_neg_three hα hβ hK, h.isDefinedOverQuadraticIntegers_neg_one hα
    (fun h0 => by rw [h0] at hβ; norm_num at hβ) hn (Or.inl hK)⟩

/-- Every finite group with trace field `ℚ` and quaternion algebra `(-2, -5)` is realized over a
maximal order and over the integers of a quadratic extension. -/
theorem HasQuaternionAlgebra.hasIntegralForms_neg_five [Finite G] [Nontrivial V] {n : ℕ}
    {K : Subfield ℂ} {α β : K} (h : HasQuaternionAlgebra G n K α β) (hn : finrank ℂ V = 2 * n)
    (hα : (α : ℂ) = (-2 : ℝ)) (hβ : (β : ℂ) = (-5 : ℝ)) (hK : K = ⊥) : HasIntegralForms G n K α β :=
  ⟨h.isDefinedOverMaximalOrder_neg_five hα hβ hK, h.isDefinedOverQuadraticIntegers_neg_two hα
    (fun h0 => by rw [h0] at hβ; norm_num at hβ) hn hK⟩

/-- Let `G` be a symplectic reflection group of a type `τ` which is not complex, with trace field
`K` and quaternion algebra `(α, β)` given by `QRType.quatParam τ`. Then `G` is realized over a
maximal order of `(α, β)` and over the ring of integers of a quadratic extension of `K`. -/
theorem IsQRTypeOf.hasIntegralForms {τ : QRType} (hτ : τ.Valid) (hp : τ.IsProper)
    (h : IsQRTypeOf J G τ) :
    ∃ α β : τ.traceField, (α : ℂ) = (τ.quatParam.1 : ℝ) ∧ (β : ℂ) = (τ.quatParam.2 : ℝ) ∧
      HasIntegralForms G τ.rank τ.traceField α β := by
  have := h.finite hτ
  have := h.nontrivial hτ
  have hdim : finrank ℂ V = 2 * τ.rank := h.1
  have hK : ∀ x ∈ τ.traceField, x.im = 0 := im_eq_zero_of_mem_realClosure
  have hS : ∀ {r : ℝ}, r ∈ τ.realGen → r ∈ realField τ.traceField := mem_realField_realClosure
  have hbot : τ.realGen = ∅ → τ.traceField = ⊥ := fun h => by
    rw [QRType.traceField, h, realClosure_empty]
  have hneg : ∀ {K : Subfield ℂ} {x : K}, (x : ℂ) = ((-1 : ℝ) : ℂ) → x = -1 := fun hx =>
    Subtype.ext (by rw [hx]; simp)
  obtain ⟨α, β, hα, hβ, hQ⟩ := h.hasQuaternionAlgebra hτ hp
  refine ⟨α, β, hα, hβ, ?_⟩
  have hsin : ∀ {m a : ℕ}, 0 < a → a < m → (α : ℂ) = ((cosR m a ^ 2 - 4 : ℝ) : ℂ) → α ≠ 0 :=
    fun ha0 ham hα' h0 => by
      rw [h0] at hα'
      exact (cosR_sq_sub_four_neg ha0 ham).ne (Complex.ofReal_eq_zero.mp hα'.symm)
  cases τ with
  | mono n κ =>
    cases κ with
    | cyc m p => exact hp.elim
    | dic m d =>
      obtain rfl := hneg hβ
      have hm : 0 < m := by have := hτ.1.1; omega
      exact h.hasIntegralForms_mono hτ trivial hK (isQuatPair_sin_K hα)
        (hsin one_pos (by have := hτ.1.1; omega) hα) neg_one_ne_zero'
        (fun x hx => mem_ring_of_mem_dicyclicQ hK hm hα (hS rfl) hx)
        (hasStableLattice_dicyclicQ hK hτ.1.1 (hS rfl))
    | tet b => exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inl (hbot rfl))
    | oct b => exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inl rfl))
    | ico => exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inr rfl))
  | dic m a b r =>
    by_cases hex : a * b = m ∧ r = 2 * m
    · have hg : (QRType.dic m a b r).realGen = {cosR m a, cosR m b} := ite_eq_left hex
      have hq : (QRType.dic m a b r).quatParam = (cosR m b ^ 2 - 4, cosR m a ^ 2 - 4) :=
        ite_eq_left hex
      rw [hq] at hα hβ
      exact h.hasIntegralForms_dic_of_eq hτ hex.1 hex.2 hK hα hβ
        (hS (by rw [hg]; exact Or.inl rfl)) (hS (by rw [hg]; exact Or.inr rfl))
    · have hg : (QRType.dic m a b r).realGen = {cosR m 1} := ite_eq_right hex
      have hq : (QRType.dic m a b r).quatParam = (cosR m 1 ^ 2 - 4, -1) := ite_eq_right hex
      rw [hq] at hα hβ
      obtain rfl := hneg hβ
      have hm2 := hτ.1.1
      have hm : 0 < m := by omega
      have := finite_dicyclicQ hm
      exact h.hasIntegralForms_of_pairs hτ trivial rfl trivial hK (isQuatPair_sin_K hα)
        (hsin one_pos (by omega) hα) neg_one_ne_zero' (dicyclicQ m)
        (fun x hx => mem_ring_of_mem_dicyclicQ hK hm hα (hS (by rw [hg]; rfl)) hx)
        (hasStableLattice_dicyclicQ hK hm2 (hS (by rw [hg]; rfl)))
        fun p hp => (mem_dicyclicQ_of_mem_dicPairs hm hp).1
  | pairs i =>
    fin_cases i
    · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inl (hbot rfl))
    · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inl rfl))
    · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inl rfl))
    · exact hQ.hasIntegralForms_neg_five hdim hα hβ (hbot rfl)
    · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inr rfl))
    · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inr rfl))
  | groupE t n tw =>
    rcases hτ.1.2 with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;>
      obtain rfl := hneg hα <;> obtain rfl := hneg hβ
    · exact h.hasIntegralForms_tetra hτ hK (hS rfl)
    · exact h.hasIntegralForms_octa hτ hK (hS (Or.inl rfl)) (hS (Or.inr rfl))
    · exact h.hasIntegralForms_octa_twisted hτ hK (hS rfl)
    · exact h.hasIntegralForms_ico hτ hK (hS (Or.inl rfl)) (hS (Or.inr rfl))
  | complex c n => exact hp.elim
  | primitive t =>
    cases t with
    | four i =>
      fin_cases i
      · exact hQ.hasIntegralForms_neg_three hdim hα hβ (hbot rfl)
      · exact hQ.hasIntegralForms_neg_three hdim hα hβ (hbot rfl)
      · obtain rfl := hneg hα
        obtain rfl := hneg hβ
        exact ⟨h.isDefinedOverMaximalOrder_O₃ hK (hS rfl) fun F hF =>
          realClosure_le (by rintro _ rfl; exact hF), hQ.isDefinedOverQuadraticIntegers_neg_one
            (by simp) neg_one_ne_zero' hdim (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inl rfl))
      · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inl (hbot rfl))
      · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inl (hbot rfl))
    | six i =>
      fin_cases i
      · exact hQ.hasIntegralForms_neg_three hdim hα hβ (hbot rfl)
      · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inr rfl))
    | eight i =>
      fin_cases i
      · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inl (hbot rfl))
      · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inl (hbot rfl))
      · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inl (hbot rfl))
      · exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inr (Or.inr rfl))
    | ten => exact hQ.hasIntegralForms_neg_one hdim hα hβ (Or.inl (hbot rfl))

/-- **Realization over a maximal order.** Let `G` be a symplectic reflection group of a type `τ`
which is not complex, with trace field `K` and quaternion algebra `(α, β)` given by
`QRType.quatParam τ`. Then there are a maximal order `M` in `(α, β)` and an isomorphism of the
`K`-algebra spanned by `G` with the algebra of `n × n` matrices over `(α, β)`, for the rank `n` of
`G`, which maps the elements of `G` to matrices with entries in `M`. -/
theorem IsQRTypeOf.isDefinedOverMaximalOrder {τ : QRType} (hτ : τ.Valid) (hp : τ.IsProper)
    (h : IsQRTypeOf J G τ) :
    ∃ α β : τ.traceField, (α : ℂ) = (τ.quatParam.1 : ℝ) ∧ (β : ℂ) = (τ.quatParam.2 : ℝ) ∧
      IsDefinedOverMaximalOrder G τ.rank τ.traceField α β := by
  obtain ⟨α, β, hα, hβ, h1⟩ := h.hasIntegralForms hτ hp
  exact ⟨α, β, hα, hβ, h1.maximalOrder⟩

/-- **Realization over the integers of a splitting field.** Let `G` be a symplectic reflection group
of a type `τ` which is not complex, with trace field `K`. There are a `z ∉ K` with `z² ∈ K` and a
basis of `V` in which the elements of `G` have their matrix entries in the ring of algebraic
integers of `K(z)`. -/
theorem IsQRTypeOf.isDefinedOverQuadraticIntegers {τ : QRType} (hτ : τ.Valid) (hp : τ.IsProper)
    (h : IsQRTypeOf J G τ) : IsDefinedOverQuadraticIntegers G τ.traceField := by
  obtain ⟨_, _, -, -, h1⟩ := h.hasIntegralForms hτ hp
  exact h1.quadraticIntegers

end SymplecticReflectionGroup
