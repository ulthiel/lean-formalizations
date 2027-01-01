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

[LT, Theorem 8.30] states that the ring of definition `Z(G)` of a primitive group `G` of rank at
least `3` is a principal ideal domain. This file proves this for every group of class `prim t`,
`t ≠ A`, and for the groups of the classes `G₇, G₁₁, G₁₂, G₁₃, G₁₅, G₂₀, G₂₂` of rank two, on any
finite-dimensional complex inner product space
(`isPrincipalIdealRing_ringOfDefinition_of_isOfClass_prim`,
`isPrincipalIdealRing_ringOfDefinition_of_isOfClass_rankTwo`).

The field of definition of `G` is that of its matrix model. For `G₇, …, G₂₂`, `G₂₄`, `G₂₇`,
`G₂₉`, `G₃₁`, `G₃₃` and `G₃₄` it is a cyclotomic field `ℚ(ζₙ)` with `n ∈ {3, 4, 8, 12, 24}`, or one
of `ℚ(√-2)`, `ℚ(√-7)`, `ℚ(i, τ)` and `ℚ(ω, τ)`, where `τ = (1 + √5)/2` and `ω` is a primitive cube
root of unity (`ComplexReflectionGroup.fieldOfDefinition_g7`,
`ComplexReflectionGroup.fieldOfDefinition_g12` and the following theorems). For the remaining types
an upper bound suffices: the generating reflections of the model have their entries in `ℚ`
(`E₈`, `F₄`), `ℚ(τ)` (`H₃`, `H₄`) or `ℚ(ω)` (`L₃`, `M₃`, `L₄`), or become rational after
conjugation by a diagonal matrix (`E₆`, `E₇`). A subfield of a quadratic field is the field itself
or `ℚ`. In each case the ring of integers of the field is a principal ideal domain, hence so is
`Z(G)`. For the four non-cyclotomic fields, the class number one theorems of
`Ulthiel.NumberTheory.QuadraticPID` need the degree of the field as a subfield of `ℂ`: the
biquadratic fields are extensions of degree `2` of the real field `ℚ(τ)` by a non-real element.

The arguments are our own; [LT, Theorem 8.30] lists the rings `Z(G)`.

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

/-- If the field of definition of `G` is `ℚ`, its ring of definition `ℤ` is a principal ideal
domain. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_le_bot (h : fieldOfDefinition G ≤ ⊥) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  have : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  refine isPrincipalIdealRing_ringOfDefinition (Rat.castHom ℂ) ?_
  rw [le_bot_iff.mp h]
  exact le_antisymm (fun _ ⟨q, hq⟩ => hq ▸ SubfieldClass.ratCast_mem _ q) bot_le

/-- Let `ℚ(x)` be a quadratic field whose ring of integers is a principal ideal domain. If the
field of definition of `G` lies in `ℚ(x)`, the ring of definition of `G` is a principal ideal
domain: the field of definition is `ℚ` or `ℚ(x)`. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_le_closure {x : ℂ} (hK : finrank ℚ ℚ⟮x⟯ = 2)
    [IsPrincipalIdealRing (𝓞 ℚ⟮x⟯)] (h : fieldOfDefinition G ≤ Subfield.closure {x}) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  set E : IntermediateField ℚ ℂ := (fieldOfDefinition G).toIntermediateField
    fun q => by simp
  have hE : E ≤ ℚ⟮x⟯ := fun y hy => by
    change y ∈ (ℚ⟮x⟯).toSubfield
    rw [toSubfield_adjoin]
    exact h hy
  have : FiniteDimensional ℚ ℚ⟮x⟯ := Module.finite_of_finrank_eq_succ hK
  have hd := finrank_dvd_of_le_right hE
  rw [hK] at hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · refine isPrincipalIdealRing_ringOfDefinition_of_le_bot fun y hy => ?_
    have hbot : E = ⊥ := finrank_eq_one_iff.mp h1
    have hyE : y ∈ E := hy
    rw [hbot] at hyE
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hyE
    simp
  · refine isPrincipalIdealRing_ringOfDefinition_of_eq_closure (S := {x}) ?_
    have hEx : E = ℚ⟮x⟯ := eq_of_le_of_finrank_eq hE (by rw [h2, hK])
    change E.toSubfield = _
    rw [hEx, toSubfield_adjoin]

/-- `ℚ(τ)` has class number one. -/
theorem isPrincipalIdealRing_adjoin_tau : IsPrincipalIdealRing (𝓞 ℚ⟮tau⟯) := by
  have : NumberField ℚ⟮tau⟯ :=
    { to_finiteDimensional := Module.finite_of_finrank_eq_succ finrank_adjoin_tau }
  have : Fact (Int.IsFundamentalDiscr (QuadraticAlgebra.discr 1 1)) := ⟨by
    rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_iff_squarefree]
    norm_num
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree⟩
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ))) :=
    ⟨by rw [QuadraticAlgebra.discr_def]; convert Rat.not_isSquare_five using 2; norm_num⟩
  refine isPrincipalIdealRing_of_finrank_eq_two finrank_adjoin_tau ?_
  rw [discr_eq_of_sq_eq finrank_adjoin_tau (a := 1) (b := 1) (z := AdjoinSimple.gen ℚ tau)
    (by push_cast; push_val; linear_combination tau_sq)]
  norm_num [QuadraticAlgebra.discr_def]

/-- `ℚ(ω)` has degree `2`. -/
theorem finrank_adjoin_omega : finrank ℚ ℚ⟮omega⟯ = 2 :=
  finrank_adjoin_eq_two_of_not_isSquare (a := -1) (b := -1)
    (Rat.not_isSquare_of_neg (by norm_num [QuadraticAlgebra.discr_def]))
    (by rw [omega_sq]; push_cast; ring)

/-- `ℚ(ω)` has class number one. -/
theorem isPrincipalIdealRing_adjoin_omega : IsPrincipalIdealRing (𝓞 ℚ⟮omega⟯) := by
  rw [← zetaT_three_eq_omega]
  have hζ := zetaT_isPrimitiveRoot (t := 3) (by norm_num)
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.numberField {3} ℚ ℚ⟮zetaT 3⟯
  exact IsCyclotomicExtension.Rat.three_pid _

/-- The ring of integers of `ℚ(√-2)` is a principal ideal domain. -/
theorem isPrincipalIdealRing_integers_of_eq_closure_sqrt_neg_two {E : Subfield ℂ}
    (h : E = Subfield.closure {Complex.I * ((√2 : ℝ) : ℂ)}) :
    IsPrincipalIdealRing E.integers := by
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
  exact isPrincipalIdealRing_integers_of_eq_closure (S := {x}) h

/-- If the field of definition of `G` is `ℚ(√-2)`, its ring of definition is a principal ideal
domain. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_eq_closure_sqrt_neg_two
    (h : fieldOfDefinition G = Subfield.closure {Complex.I * ((√2 : ℝ) : ℂ)}) :
    IsPrincipalIdealRing (ringOfDefinition G) :=
  isPrincipalIdealRing_integers_of_eq_closure_sqrt_neg_two h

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

/-- The ring of integers of `ℚ(i, τ)` is a principal ideal domain. -/
theorem isPrincipalIdealRing_integers_of_eq_closure_I_tau {E : Subfield ℂ}
    (h : E = Subfield.closure {Complex.I, tau}) : IsPrincipalIdealRing E.integers := by
  have hK : finrank ℚ ℚ⟮Complex.I, tau⟯ = 4 :=
    finrank_adjoin_pair_tau (a := -1) (b := 0) (by rw [Complex.I_sq]; push_cast; ring) (by simp)
  have : NumberField ℚ⟮Complex.I, tau⟯ :=
    { to_finiteDimensional := Module.finite_of_finrank_eq_succ hK }
  have : IsPrincipalIdealRing (𝓞 ℚ⟮Complex.I, tau⟯) :=
    isPrincipalIdealRing_of_sq_eq_neg_one_of_sq_eq_five hK
      (x := AdjoinPair.gen₁ ℚ Complex.I tau) (y := 2 * AdjoinPair.gen₂ ℚ Complex.I tau - 1)
      (by push_val; exact Complex.I_sq) (by push_val; linear_combination 4 * tau_sq)
  exact isPrincipalIdealRing_integers_of_eq_closure h

/-- If the field of definition of `G` is `ℚ(i, τ)`, its ring of definition is a principal ideal
domain. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_eq_closure_I_tau
    (h : fieldOfDefinition G = Subfield.closure {Complex.I, tau}) :
    IsPrincipalIdealRing (ringOfDefinition G) :=
  isPrincipalIdealRing_integers_of_eq_closure_I_tau h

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

section UpperBounds

/-! ### Upper bounds for the field of definition of further primitive groups -/

/-- Proves that the entries `(d i)⁻¹ a i` or `conj (a i) d i` of an explicit root `a` lie in a
subfield containing the coordinates of `a`. -/
local macro "root_entries_mem" i:ident : tactic => `(tactic| (
    fin_cases $i:ident <;>
      simp [stdVec, conj_tau, conj_omega, map_ofNat, h1Vec, h4Vec, onesVec] <;>
      repeat' (first | assumption | apply add_mem | apply sub_mem | apply neg_mem |
        exact one_mem _ | exact zero_mem _ | exact ofNat_mem _ _)))

/-- The field of definition of `W(E₈)` lies in `ℚ`, in the model of the classification. -/
theorem fieldOfDefinition_e8_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .E8) 8}) ≤ ⊥ := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_e8 (fun h => by cases h)).1.1
  refine fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [e8Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  refine isDefinedOver_reflMat (fun _ => one_ne_zero) (neg_mem (one_mem _)) (fun i => ?_)
    (fun i => ?_) <;> rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    root_entries_mem i

/-- The field of definition of `W(F₄)` lies in `ℚ`, in the model of the classification. -/
theorem fieldOfDefinition_f4_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .F4) 4}) ≤ ⊥ := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_f4 (fun h => by cases h)).1.1
  refine fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [f4Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  refine isDefinedOver_reflMat (fun _ => one_ne_zero) (neg_mem (one_mem _)) (fun i => ?_)
    (fun i => ?_) <;> rcases ha with rfl | rfl | rfl | rfl <;>
    root_entries_mem i

/-- The field of definition of `W(H₃)` lies in `ℚ(τ)`, in the model of the classification. -/
theorem fieldOfDefinition_h3_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .H3) 3}) ≤
      Subfield.closure {tau} := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_h3 (fun h => by cases h)).1.1
  have hτ : tau ∈ Subfield.closure {tau} := Subfield.subset_closure rfl
  refine fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [h3Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  refine isDefinedOver_reflMat (fun _ => one_ne_zero) (neg_mem (one_mem _)) (fun i => ?_)
    (fun i => ?_) <;> rcases ha with rfl | rfl | rfl <;>
    root_entries_mem i

/-- The field of definition of `W(H₄)` lies in `ℚ(τ)`, in the model of the classification. -/
theorem fieldOfDefinition_h4_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .H4) 4}) ≤
      Subfield.closure {tau} := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_h4 (fun h => by cases h)).1.1
  have hτ : tau ∈ Subfield.closure {tau} := Subfield.subset_closure rfl
  refine fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [h4Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  refine isDefinedOver_reflMat (fun _ => one_ne_zero) (neg_mem (one_mem _)) (fun i => ?_)
    (fun i => ?_) <;> rcases ha with rfl | rfl | rfl | rfl <;>
    root_entries_mem i

/-- The field of definition of `G₂₅` lies in `ℚ(ω)`, in the model of the classification. -/
theorem fieldOfDefinition_l3_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .L3) 3}) ≤
      Subfield.closure {omega} := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_l3 (fun h => by cases h)).1.1
  have hω : omega ∈ Subfield.closure {omega} := Subfield.subset_closure rfl
  refine fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [l3Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  refine isDefinedOver_reflMat (fun _ => one_ne_zero) hω (fun i => ?_)
    (fun i => ?_) <;> rcases ha with rfl | rfl | rfl <;>
    root_entries_mem i

/-- The field of definition of `G₃₂` lies in `ℚ(ω)`, in the model of the classification. -/
theorem fieldOfDefinition_l4_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .L4) 4}) ≤
      Subfield.closure {omega} := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_l4 (fun h => by cases h)).1.1
  have hω : omega ∈ Subfield.closure {omega} := Subfield.subset_closure rfl
  refine fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [l4Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  refine isDefinedOver_reflMat (fun _ => one_ne_zero) hω (fun i => ?_)
    (fun i => ?_) <;> rcases ha with rfl | rfl | rfl | rfl <;>
    root_entries_mem i

/-- The field of definition of `G₂₆` lies in `ℚ(ω)`, in the model of the classification. -/
theorem fieldOfDefinition_m3_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .M3) 3}) ≤
      Subfield.closure {omega} := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_m3 (fun h => by cases h)).1.1
  have hω : omega ∈ Subfield.closure {omega} := Subfield.subset_closure rfl
  refine fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_
  rintro _ (⟨a, ha, rfl⟩ | h)
  · simp only [m3Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    refine isDefinedOver_reflMat (fun _ => one_ne_zero) hω (fun i => ?_) (fun i => ?_) <;>
      rcases ha with rfl | rfl <;> root_entries_mem i
  · rw [Set.mem_singleton_iff.mp h]
    refine isDefinedOver_reflMat (fun _ => one_ne_zero) (neg_mem (one_mem _)) (fun i => ?_)
      (fun i => ?_) <;> root_entries_mem i

/-- The field of definition of `W(E₆)` lies in `ℚ`, in the model of the classification: the
diagonal matrix `diag(1, …, 1, √3)` conjugates the generators to rational matrices. -/
theorem fieldOfDefinition_e6_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .E6) 6}) ≤ ⊥ := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_e6 (fun h => by cases h)).1.1
  have hr : ((√3 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hrr : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
    rw [sqrt_mul_self_complex (by norm_num)]; norm_num
  set d : Fin 6 → ℂ := fun i => if i = 5 then ((√3 : ℝ) : ℂ) else 1
  have hd : ∀ i, d i ≠ 0 := fun i => by by_cases h : i = 5 <;> simp [d, h, hr]
  refine fieldOfDefinition_closure_le hd ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [e6Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  refine isDefinedOver_reflMat hd (neg_mem (one_mem _)) (fun i => ?_) (fun i => ?_) <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [d, stdVec, hr, hrr]

/-- The field of definition of `W(E₇)` lies in `ℚ`, in the model of the classification: the
diagonal matrix `diag(1, …, 1, √2)` conjugates the generators to rational matrices. -/
theorem fieldOfDefinition_e7_le :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .E7) 7}) ≤ ⊥ := by
  simp only [stMats, primMats, matsTo_self]
  have : Finite _ := (isPrimGroup_spec isPrimGroup_e7 (fun h => by cases h)).1.1
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hrr : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [sqrt_mul_self_complex (by norm_num)]; norm_num
  set d : Fin 7 → ℂ := fun i => if i = 6 then ((√2 : ℝ) : ℂ) else 1
  have hd : ∀ i, d i ≠ 0 := fun i => by by_cases h : i = 6 <;> simp [d, h, hr]
  refine fieldOfDefinition_closure_le hd ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [e7Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  refine isDefinedOver_reflMat hd (neg_mem (one_mem _)) (fun i => ?_) (fun i => ?_) <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [d, stdVec, hr, hrr]

end UpperBounds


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

/-- **Seven primitive groups of rank two have a principal ring of definition.** Let `G` be a group
of one of the classes `G₇, G₁₁, G₁₂, G₁₃, G₁₅, G₂₀, G₂₂` of the classification. Then the ring of
definition of `G` is a principal ideal domain. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_isOfClass_rankTwo {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {k : ℕ} (hk : k ∈ ({7, 11, 12, 13, 15, 20, 22} : Finset ℕ)) (hG : IsOfClass G (.rankTwo k)) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hF := fieldOfDefinition_eq_of_isOfClass (by simp only [STClass.Valid]; omega) hG
  have hd : finrank ℂ V = 2 := fits_of_isOfClass hG
  rw [hd] at hF
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- **The primitive groups of rank at least three other than the symmetric groups have a principal
ring of definition**: if `G` is a group of class `prim t`, `t ≠ A`, then the ring of definition of
`G` is a principal ideal domain. Part of [LT, Theorem 8.30]. -/
theorem isPrincipalIdealRing_ringOfDefinition_of_isOfClass_prim {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {t : PrimType} (ht : t ≠ .A) (hG : IsOfClass G (.prim t)) :
    IsPrincipalIdealRing (ringOfDefinition G) := by
  have hF := fieldOfDefinition_eq_of_isOfClass (c := .prim t) trivial hG
  have hfits := fits_of_isOfClass hG
  have := isPrincipalIdealRing_adjoin_tau
  have := isPrincipalIdealRing_adjoin_omega
  cases t with
  | A => exact absurd rfl ht
  | _ =>
    have hd : finrank ℂ V = _ := hfits.1 _ rfl
    rw [hd] at hF
    first
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_bot (hF ▸ fieldOfDefinition_e6_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_bot (hF ▸ fieldOfDefinition_e7_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_bot (hF ▸ fieldOfDefinition_e8_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_bot (hF ▸ fieldOfDefinition_f4_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_closure finrank_adjoin_tau
        (hF ▸ fieldOfDefinition_h3_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_closure finrank_adjoin_tau
        (hF ▸ fieldOfDefinition_h4_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_closure finrank_adjoin_omega
        (hF ▸ fieldOfDefinition_l3_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_closure finrank_adjoin_omega
        (hF ▸ fieldOfDefinition_m3_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_le_closure finrank_adjoin_omega
        (hF ▸ fieldOfDefinition_l4_le)
    | exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_lam
        (hF.trans fieldOfDefinition_j34)
    | exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_omega_tau
        (hF.trans fieldOfDefinition_j35)
    | exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num)
        (hF.trans fieldOfDefinition_n4)
    | exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num)
        (hF.trans fieldOfDefinition_o4)
    | exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num)
        (hF.trans fieldOfDefinition_k5)
    | exact isPrincipalIdealRing_ringOfDefinition_of_eq_closure_zetaT (by norm_num)
        (hF.trans fieldOfDefinition_k6)

end Main

end ComplexReflectionGroup
