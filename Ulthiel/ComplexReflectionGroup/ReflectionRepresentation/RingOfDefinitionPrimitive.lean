/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.RingOfDefinitionCyclotomic
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.FieldOfDefinitionMultiquadratic
public import Ulthiel.NumberTheory.QuadraticPID

/-!
# Primitive groups with a principal ring of definition

By [LT, Theorem 8.31], every finite unitary reflection group `G` of rank `n` can be represented by
`n × n` matrices over its ring of definition `Z(G)`. This file proves this for every group of the
classes `G₇, G₁₁, G₁₂, G₁₃, G₁₅, G₂₀, G₂₂, G₂₄, G₂₇, G₂₉, G₃₁, G₃₃, G₃₄` of the classification, on
any finite-dimensional complex inner product space
(`exists_basis_toMatrix_mem_ringOfDefinition_of_isOfClass`).

The field of definition of `G` is that of its matrix model: a cyclotomic field `ℚ(ζₙ)` with
`n ∈ {3, 4, 8, 12, 24}`, or one of `ℚ(√-2)`, `ℚ(√-7)`, `ℚ(i, τ)` and `ℚ(ω, τ)`, where
`τ = (1 + √5)/2` and `ω` is a primitive cube root of unity
(`ComplexReflectionGroup.fieldOfDefinition_g7`, `ComplexReflectionGroup.fieldOfDefinition_g12` and
the following theorems). In each case the ring of integers is a principal ideal domain, hence so is
`Z(G)`, and `exists_basis_toMatrix_mem_ringOfDefinition_of_isPrincipalIdealRing` applies, as in
[LT, proof of Theorem 8.31]. For the four non-cyclotomic fields, the class number one theorems of
`Ulthiel.NumberTheory.QuadraticPID` need the degree of the field as a subfield of `ℂ`: the
biquadratic fields are extensions of degree `2` of the real field `ℚ(τ)` by a non-real element.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End UnitaryGroup NumberField IntermediateField

namespace ComplexReflectionGroup

section Subfields

/-- The intermediate field `ℚ(τ)` of `ℂ` consists of real numbers. -/
theorem im_eq_zero_of_mem_adjoin_tau {z : ℂ} (hz : z ∈ ℚ⟮tau⟯) : z.im = 0 := by
  have hle : ℚ⟮tau⟯ ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange :=
    adjoin_simple_le_iff.mpr ⟨(1 + √5) / 2, rfl⟩
  obtain ⟨r, rfl⟩ := hle hz
  exact Complex.ofReal_im r

/-- `ℚ(τ)` has degree `2`. -/
theorem finrank_adjoin_tau : finrank ℚ ℚ⟮tau⟯ = 2 :=
  finrank_adjoin_eq_two_of_not_isSquare (a := 1) (b := 1)
    (by rw [QuadraticAlgebra.discr_def]; convert Rat.not_isSquare_five using 2; norm_num)
    (by rw [tau_sq]; push_cast; ring)

/-- Let `y ∈ ℂ` be non-real with `y² = a + b y` for integers `a`, `b`. Then `ℚ(y, τ)` has
degree `4`. -/
theorem finrank_adjoin_pair_tau {y : ℂ} {a b : ℤ} (hy : y ^ 2 = a + b * y) (him : y.im ≠ 0) :
    finrank ℚ (adjoin ℚ {y, tau}) = 4 := by
  set F := ℚ⟮tau⟯
  have hm : (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-(b : F)) * Polynomial.X +
      Polynomial.C (-(a : F))).Monic :=
    Polynomial.leadingCoeff_quadratic one_ne_zero
  have hroot : Polynomial.aeval y (Polynomial.C 1 * Polynomial.X ^ 2 +
      Polynomial.C (-(b : F)) * Polynomial.X + Polynomial.C (-(a : F))) = 0 := by
    simp [hy]
  have hint : IsIntegral F y := ⟨_, hm, by rwa [← Polynomial.aeval_def]⟩
  have hFy : finrank F F⟮y⟯ = 2 := by
    rw [adjoin.finrank hint]
    have hle : (minpoly F y).natDegree ≤ 2 := by
      rw [← Polynomial.natDegree_quadratic (R := F) (a := 1) (b := -(b : F)) (c := -(a : F))
        one_ne_zero]
      exact Polynomial.natDegree_le_natDegree (minpoly.min F y hm hroot)
    have h1 : (minpoly F y).natDegree ≠ 1 := by
      rw [ne_eq, minpoly.natDegree_eq_one_iff]
      rintro ⟨z, rfl⟩
      exact him (im_eq_zero_of_mem_adjoin_tau z.2)
    have := minpoly.natDegree_pos hint
    omega
  rw [Set.pair_comm, ← adjoin_simple_adjoin_simple]
  change finrank ℚ F⟮y⟯ = 4
  rw [← finrank_mul_finrank ℚ F F⟮y⟯, finrank_adjoin_tau, hFy]

end Subfields

section PrincipalIdealDomain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- Reduces an equation in an intermediate field of `ℂ` to the same equation in `ℂ`. -/
local macro "push_val" : tactic => `(tactic| (
    apply (algebraMap _ ℂ).injective
    simp only [map_pow, map_sub, map_add, map_mul, map_ofNat, map_one, map_neg, map_zero,
      AdjoinSimple.algebraMap_gen, AdjoinPair.algebraMap_gen₁, AdjoinPair.algebraMap_gen₂]))

/-- If the field of definition of `G` is `ℚ(√-2)`, its ring of definition is a principal ideal
domain. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_eq_closure_sqrt_neg_two
    (h : fieldOfDefinition G = Subfield.closure {Complex.I * ((√2 : ℝ) : ℂ)}) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  set x := Complex.I * ((√2 : ℝ) : ℂ)
  have hx : x ^ 2 = -2 := by
    simp only [x, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    push_cast; ring
  have hK : finrank ℚ ℚ⟮x⟯ = 2 := finrank_adjoin_eq_two_of_not_isSquare (a := -2) (b := 0)
    (Rat.not_isSquare_of_neg (by norm_num [QuadraticAlgebra.discr_def]))
    (by rw [hx]; push_cast; ring)
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := Module.finite_of_finrank_eq_succ hK }
  have : IsPrincipalIdealRing (𝓞 ℚ⟮x⟯) :=
    isPrincipalIdealRing_of_sq_eq_neg_two hK (x := AdjoinSimple.gen ℚ x) (by push_val; exact hx)
  exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure (S := {x}) h

/-- If the field of definition of `G` is `ℚ(λ)` with `λ = -(1 + √-7)/2`, its ring of definition
is a principal ideal domain. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_eq_closure_lam
    (h : fieldOfDefinition G = Subfield.closure {lam}) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  have hK : finrank ℚ ℚ⟮lam⟯ = 2 := finrank_adjoin_eq_two_of_not_isSquare (a := -2) (b := -1)
    (Rat.not_isSquare_of_neg (by norm_num [QuadraticAlgebra.discr_def]))
    (by rw [lam_sq]; push_cast; ring)
  have : NumberField ℚ⟮lam⟯ := { to_finiteDimensional := Module.finite_of_finrank_eq_succ hK }
  have : IsPrincipalIdealRing (𝓞 ℚ⟮lam⟯) :=
    isPrincipalIdealRing_of_sq_eq_neg_seven hK (x := 2 * AdjoinSimple.gen ℚ lam + 1)
      (by push_val; linear_combination 4 * lam_sq)
  exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure (S := {lam}) h

/-- If the field of definition of `G` is `ℚ(i, τ)`, its ring of definition is a principal ideal
domain. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_eq_closure_I_tau
    (h : fieldOfDefinition G = Subfield.closure {Complex.I, tau}) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  have hK : finrank ℚ ℚ⟮Complex.I, tau⟯ = 4 :=
    finrank_adjoin_pair_tau (a := -1) (b := 0) (by rw [Complex.I_sq]; push_cast; ring) (by simp)
  have : NumberField ℚ⟮Complex.I, tau⟯ :=
    { to_finiteDimensional := Module.finite_of_finrank_eq_succ hK }
  have : IsPrincipalIdealRing (𝓞 ℚ⟮Complex.I, tau⟯) :=
    isPrincipalIdealRing_of_sq_eq_neg_one_of_sq_eq_five hK
      (x := AdjoinPair.gen₁ ℚ Complex.I tau) (y := 2 * AdjoinPair.gen₂ ℚ Complex.I tau - 1)
      (by push_val; exact Complex.I_sq) (by push_val; linear_combination 4 * tau_sq)
  exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure h

/-- If the field of definition of `G` is `ℚ(ω, τ)`, its ring of definition is a principal ideal
domain. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_eq_closure_omega_tau
    (h : fieldOfDefinition G = Subfield.closure {omega, tau}) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  have hK : finrank ℚ ℚ⟮omega, tau⟯ = 4 :=
    finrank_adjoin_pair_tau (a := -1) (b := -1) (by rw [omega_sq]; push_cast; ring)
      (by simp [omega])
  have : NumberField ℚ⟮omega, tau⟯ :=
    { to_finiteDimensional := Module.finite_of_finrank_eq_succ hK }
  have : IsPrincipalIdealRing (𝓞 ℚ⟮omega, tau⟯) :=
    isPrincipalIdealRing_of_sq_add_add_one_of_sq_eq_five hK
      (x := AdjoinPair.gen₁ ℚ omega tau) (y := 2 * AdjoinPair.gen₂ ℚ omega tau - 1)
      (by push_val; linear_combination omega_sq) (by push_val; linear_combination 4 * tau_sq)
  exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure h

end PrincipalIdealDomain

section Main

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The field of definition of a group of class `c` is that of the matrix model of `c`. -/
theorem fieldOfDefinition_eq_of_isOfClass {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {c : STClass}
    (hc : c.Valid) (hG : IsOfClass G c) :
    fieldOfDefinition G =
      fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats c (finrank ℂ V)}) := by
  let σ := (stdOrthonormalBasis ℂ V).repr
  have hG' := isOfClass_map_semiConj σ (Or.inl rfl) hc hG
  have hM := isOfClass_stMats hc (fits_of_isOfClass hG)
  obtain ⟨u, hu⟩ := exists_conj_of_isOfClass hM hG'
  rw [← fieldOfDefinition_map_semiConj σ G, ← hu, fieldOfDefinition_map_conj]

/-- **Thirteen primitive groups have a principal ring of definition.** Let `G` be a group of one of
the classes `G₇, G₁₁, G₁₂, G₁₃, G₁₅, G₂₀, G₂₂, G₂₄, G₂₇, G₂₉, G₃₁, G₃₃, G₃₄` of the
classification. Then the ring of definition of `G` is a principal ideal domain. For
`G₂₄, G₂₇, G₂₉, G₃₁, G₃₃, G₃₄` this is part of [LT, Theorem 8.30]. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_isOfClass {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {c : STClass} (hc : c = .rankTwo 7 ∨ c = .rankTwo 11 ∨ c = .rankTwo 12 ∨ c = .rankTwo 13 ∨
      c = .rankTwo 15 ∨ c = .rankTwo 20 ∨ c = .rankTwo 22 ∨ c = .prim .J34 ∨ c = .prim .J35 ∨
      c = .prim .N4 ∨ c = .prim .O4 ∨ c = .prim .K5 ∨ c = .prim .K6) (hG : IsOfClass G c) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  have hval : c.Valid := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [STClass.Valid]
  have hfits := fits_of_isOfClass hG
  have hF := fieldOfDefinition_eq_of_isOfClass hval hG
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (change finrank ℂ V = 2 at hfits; rw [hfits] at hF)
    | (have hd : finrank ℂ V = _ := hfits.1 _ rfl; rw [hd] at hF)
  · rw [fieldOfDefinition_g7] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num) hF
  · rw [fieldOfDefinition_g11] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num) hF
  · rw [fieldOfDefinition_g12] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_sqrt_neg_two hF
  · rw [fieldOfDefinition_g13] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num) hF
  · rw [fieldOfDefinition_g15] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num) hF
  · rw [fieldOfDefinition_g20] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_omega_tau hF
  · rw [fieldOfDefinition_g22] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_I_tau hF
  · rw [fieldOfDefinition_j34] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_lam hF
  · rw [fieldOfDefinition_j35] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_omega_tau hF
  · rw [fieldOfDefinition_n4] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num) hF
  · rw [fieldOfDefinition_o4] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num) hF
  · rw [fieldOfDefinition_k5] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num) hF
  · rw [fieldOfDefinition_k6] at hF
    exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num) hF

/-- **Thirteen primitive groups are defined over their ring of definition.** Let `G` be a group of
one of the classes `G₇, G₁₁, G₁₂, G₁₃, G₁₅, G₂₀, G₂₂, G₂₄, G₂₇, G₂₉, G₃₁, G₃₃, G₃₄` of the
classification. Then `V` has a basis in which every element of `G` has its matrix entries in the
ring of definition of `G`. Case of [LT, Theorem 8.31], with the idea of
[LT, proof of Theorem 8.31]. -/
theorem exists_basis_toMatrix_mem_ringOfDefinition_of_isOfClass {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {c : STClass} (hc : c = .rankTwo 7 ∨ c = .rankTwo 11 ∨ c = .rankTwo 12 ∨ c = .rankTwo 13 ∨
      c = .rankTwo 15 ∨ c = .rankTwo 20 ∨ c = .rankTwo 22 ∨ c = .prim .J34 ∨ c = .prim .J35 ∨
      c = .prim .N4 ∨ c = .prim .O4 ∨ c = .prim .K5 ∨ c = .prim .K6) (hG : IsOfClass G c) :
    ∃ B : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g ∈ G, ∀ i j,
      LinearMap.toMatrix B B (linMap g) i j ∈ ringOfDefinition G := by
  have hval : c.Valid := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [STClass.Valid]
  obtain ⟨⟨hfin, hgen⟩, -⟩ := isOfClass_spec hval hG
  have := isPrincipalIdealRing_ringOfDefinition_of_isOfClass hc hG
  exact exists_basis_toMatrix_mem_ringOfDefinition_of_isPrincipalIdealRing hgen

end Main

end ComplexReflectionGroup
