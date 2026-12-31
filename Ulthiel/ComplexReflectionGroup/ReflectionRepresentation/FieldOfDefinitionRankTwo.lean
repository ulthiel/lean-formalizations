/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.FieldOfDefinitionMultiquadratic

/-!
# The fields of definition of the remaining primitive groups of rank two

For the primitive groups `G₄, G₅, G₆, G₈, G₉, G₁₀, G₁₄, G₁₆, G₁₇, G₁₈, G₁₉, G₂₁` in the matrix
models `stMats` of the classification, this file determines the field of definition: it is the
cyclotomic field `ℚ(ζₙ)` with `n = 3, 3, 12, 4, 8, 12, 5, 20, 15, 60` for the groups other than
`G₁₄` and `G₂₁`, it is `ℚ(ω, √-2)` for `G₁₄` and `ℚ(i, ω, τ)` for `G₂₁`, where `ω = exp(2πi/3)`
and `τ = (1 + √5)/2`. Together with
`Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.FieldOfDefinitionCyclotomic` and
`Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.FieldOfDefinitionMultiquadratic`, this
covers all primitive groups of rank two. The fields of fractions of the rings of definition in
[LT, Table D.1] are these fields.

Each equality consists of two bounds, as in those files. For the upper bound, the generating
matrices have their entries in the field, for `G₁₄` and `G₂₁` after conjugation by the matrices
used for `G₁₂` and `G₂₀`. For the lower bound, the traces of one generator and of a product of
two generators generate the field.

The proofs are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module Matrix UnitaryGroup

namespace ComplexReflectionGroup

/-! ### Traces in the models of rank two -/

/-- The trace of a generator of the model of `Gₖ` lies in its field of definition. -/
theorem trace_mem_fieldOfDefinition_rk2Mats {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ rk2Mats k) :
    M.trace ∈ fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats k}) := by
  obtain ⟨g, hg, rfl⟩ := exists_mem_closure_rk2Mats hk4 hk22 hM
  exact trace_eucMatrix_mem_fieldOfDefinition hg

/-- The trace of a product of two generators of the model of `Gₖ` lies in its field of
definition. -/
theorem trace_mul_mem_fieldOfDefinition_rk2Mats {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ rk2Mats k) (hN : N ∈ rk2Mats k) :
    (M * N).trace ∈ fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats k}) := by
  obtain ⟨g, hg, rfl⟩ := exists_mem_closure_rk2Mats hk4 hk22 hM
  obtain ⟨h, hh, rfl⟩ := exists_mem_closure_rk2Mats hk4 hk22 hN
  rw [← eucMatrix_mul]
  exact trace_eucMatrix_mem_fieldOfDefinition (mul_mem hg hh)

/-- If `diag(ζₜ, 1)` is a generator of the model of `Gₖ`, then `ζₜ` lies in its field of
definition. -/
theorem zetaT_mem_fieldOfDefinition_rk2Mats {k t : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    (h : rk2R₁ t ∈ rk2Mats k) :
    zetaT t ∈ fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats k}) := by
  have h' := trace_mem_fieldOfDefinition_rk2Mats hk4 hk22 h
  rw [rk2R₁_eq, Matrix.trace_fin_two] at h'
  simpa using sub_mem h' (one_mem _)

/-! ### The groups `G₄`, `G₅`, `G₆` -/

/-- The matrices `diag(ζ₃, 1)`, `diag(1, ζ₃)` and the reflection with root `(1, √2)` and
eigenvalue `ζ₃` are defined over `ℚ(ζ₃)` in the basis `e₁, √2 e₂`. -/
theorem isDefinedOver_rk2_three {K : Subfield ℂ} (hω : zetaT 3 ∈ K) :
    IsDefinedOver K ![1, √2] (rk2R₁ 3) ∧ IsDefinedOver K ![1, √2] (rk2R₂ 3) ∧
      IsDefinedOver K ![1, √2] rk2Q := by
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hss : ((√2 : ℝ) : ℂ) * √2 = 2 := by rw [← sq, sq_coe_sqrt_two]
  have hd : ∀ i, (![1, √2] : Fin 2 → ℂ) i ≠ 0 := fun i => by fin_cases i <;> simp [hs0]
  refine ⟨isDefinedOver_reflMat hd hω (fun i => by fin_cases i <;> simp [stdVec])
      (fun i => by fin_cases i <;> simp [stdVec]),
    isDefinedOver_reflMat hd hω (fun i => by fin_cases i <;> simp [rk2Root, hs0])
      (fun i => by fin_cases i <;> simp [rk2Root, hss]), ?_⟩
  rw [rk2Q, ← reflMat_smul _ hs0]
  exact isDefinedOver_reflMat hd hω (fun i => by fin_cases i <;> simp [stdVec, hs0])
    (fun i => by fin_cases i <;> simp [stdVec, hss])

/-- **The field of definition of `G₄` is `ℚ(ζ₃)`**, in the model of the classification. Its ring of
integers `ℤ[ω]` is the ring of definition given in [LT, Table D.1], see `ringOfDefinition_g4`. -/
theorem fieldOfDefinition_g4 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 4) 2}) =
      Subfield.closure {zetaT 3} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 4}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hd : ∀ i, (![1, √2] : Fin 2 → ℂ) i ≠ 0 := fun i => by fin_cases i <;> simp [hs0]
  obtain ⟨h1, h2, -⟩ := isDefinedOver_rk2_three (zetaT_mem_closure 3)
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact h1
    · exact h2
  · exact Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr
      (zetaT_mem_fieldOfDefinition_rk2Mats (by norm_num) (by norm_num) (by mem_rk2Mats)))

/-- **The field of definition of `G₅` is `ℚ(ζ₃)`**, in the model of the classification. Its ring of
integers `ℤ[ω]` is the ring of definition given in [LT, Table D.1], see `ringOfDefinition_g5`. -/
theorem fieldOfDefinition_g5 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 5) 2}) =
      Subfield.closure {zetaT 3} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 5}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hd : ∀ i, (![1, √2] : Fin 2 → ℂ) i ≠ 0 := fun i => by fin_cases i <;> simp [hs0]
  obtain ⟨-, h2, hq⟩ := isDefinedOver_rk2_three (zetaT_mem_closure 3)
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact hq
    · exact h2
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have h := trace_mem_fieldOfDefinition_rk2Mats (k := 5) (M := rk2Q) (by norm_num)
      (by norm_num) (by mem_rk2Mats)
    rw [rk2Q_eq, Matrix.trace_fin_two] at h
    simpa using sub_mem h (one_mem _)

/-- **The field of definition of `G₆` is `ℚ(ζ₁₂)`**, in the model of the classification. Its ring of
integers `ℤ[i, ω]` is the ring of definition given in [LT, Table D.1], see `ringOfDefinition_g6`. -/
theorem fieldOfDefinition_g6 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 6) 2}) =
      Subfield.closure {zetaT 12} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 6}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 12}
  have hI : Complex.I ∈ K := zetaT_four ▸ zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hd : ∀ i, (![1, √2] : Fin 2 → ℂ) i ≠ 0 := fun i => by fin_cases i <;> simp [hs0]
  obtain ⟨h1, h2, -⟩ :=
    isDefinedOver_rk2_three (K := K) (zetaT_mem_closure_of_dvd (by norm_num) (by norm_num))
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact (h1.mul hd (h2.pow hd 2)).smul hI
    · exact h1
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    set F := fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 6})
    have hωF : zetaT 3 ∈ F :=
      zetaT_mem_fieldOfDefinition_rk2Mats (by norm_num) (by norm_num) (by mem_rk2Mats)
    have hab := trace_mul_mem_fieldOfDefinition_rk2Mats (k := 6)
      (M := Complex.I • (rk2R₁ 3 * rk2R₂ 3 ^ 2)) (N := rk2R₁ 3) (by norm_num) (by norm_num)
      (by mem_rk2Mats) (by mem_rk2Mats)
    simp only [rk2R₁_eq, rk2R₂_three, pow_two] at hab
    simp [Matrix.trace_fin_two, Matrix.smul_of] at hab
    have hIω : Complex.I * zetaT 3 ^ 2 ∈ F := by
      convert hab using 1
      linear_combination
        (-(Complex.I * zetaT 3 ^ 4 / 9 - 2 * Complex.I * zetaT 3 ^ 3 / 9 +
          2 * Complex.I * zetaT 3 ^ 2 / 9 - 2 * Complex.I * zetaT 3 / 9 + Complex.I / 9)) *
          sq_coe_sqrt_two +
        (-(Complex.I * zetaT 3 ^ 2 / 3 - Complex.I * zetaT 3 / 3 + Complex.I / 3)) *
          zetaT_three_rel
    have hIF : Complex.I ∈ F := by
      rw [show Complex.I = Complex.I * zetaT 3 ^ 2 * zetaT 3 by
        linear_combination (-Complex.I) * zetaT_pow_self 3]
      exact mul_mem hIω hωF
    rw [zetaT_twelve, zetaT_four]
    exact mul_mem (pow_mem hIF 3) hωF

/-! ### The groups `G₈`, `G₉`, `G₁₀` -/

/-- **The field of definition of `G₈` is `ℚ(i)`**, in the model of the classification. Its ring of
integers `ℤ[i]` is the ring of definition given in [LT, Table D.1], see `ringOfDefinition_g8`. -/
theorem fieldOfDefinition_g8 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 8) 2}) =
      Subfield.closure {zetaT 4} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 8}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 4}
  have hI4 : zetaT 4 ∈ K := zetaT_mem_closure 4
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact isDefinedOver_reflMat hd hI4 (fun i => by fin_cases i <;> simp [stdVec])
        (fun i => by fin_cases i <;> simp [stdVec])
    · exact isDefinedOver_reflMat hd hI4 (fun i => by fin_cases i <;> simp [rk2Root])
        (fun i => by fin_cases i <;> simp [rk2Root])
  · exact Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr
      (zetaT_mem_fieldOfDefinition_rk2Mats (by norm_num) (by norm_num) (by mem_rk2Mats)))

/-- **The field of definition of `G₉` is `ℚ(ζ₈)`**, in the model of the classification. Its ring of
integers `ℤ[ζ₈]` is the ring of definition given in [LT, Table D.1], see `ringOfDefinition_g9`. -/
theorem fieldOfDefinition_g9 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 9) 2}) =
      Subfield.closure {zetaT 8} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 9}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 8}
  have hI4 : zetaT 4 ∈ K := zetaT_four_mem_closure_eight
  have hoC : oC ∈ K := oC_eq_pow ▸ pow_mem (zetaT_mem_closure 8) 7
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  have h1 : IsDefinedOver K (fun _ => 1) (rk2R₁ 4) :=
    isDefinedOver_reflMat hd hI4 (fun i => by fin_cases i <;> simp [stdVec])
      (fun i => by fin_cases i <;> simp [stdVec])
  have h2 : IsDefinedOver K (fun _ => 1) (rk2R₂ 4) :=
    isDefinedOver_reflMat hd hI4 (fun i => by fin_cases i <;> simp [rk2Root])
      (fun i => by fin_cases i <;> simp [rk2Root])
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact ((h1.mul hd h1).mul hd h2).smul hoC
    · exact h1
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have hab := trace_mul_mem_fieldOfDefinition_rk2Mats (k := 9)
      (M := oC • (rk2R₁ 4 * rk2R₁ 4 * rk2R₂ 4)) (N := rk2R₁ 4) (by norm_num) (by norm_num)
      (by mem_rk2Mats) (by mem_rk2Mats)
    simp only [rk2R₁_eq, rk2R₂_four, zetaT_four] at hab
    simp [Matrix.trace_fin_two, Matrix.smul_of] at hab
    have hoCF : oC ∈ fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 9}) := by
      convert hab using 1
      linear_combination (oC / 2) * Complex.I_sq
    rw [eq_inv_of_mul_eq_one_left zetaT_eight_mul_oC]
    exact inv_mem hoCF

/-- **The field of definition of `G₁₀` is `ℚ(ζ₁₂)`**, in the model of the classification. Its ring
of integers `ℤ[i, ω]` is the ring of definition given in [LT, Table D.1], see
`ringOfDefinition_g10`. -/
theorem fieldOfDefinition_g10 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 10) 2}) =
      Subfield.closure {zetaT 12} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 10}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 12}
  have hI4 : zetaT 4 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hI : Complex.I ∈ K := zetaT_four ▸ hI4
  have hω : zetaT 3 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  have h1 : IsDefinedOver K (fun _ => 1) (rk2R₁ 4) :=
    isDefinedOver_reflMat hd hI4 (fun i => by fin_cases i <;> simp [stdVec])
      (fun i => by fin_cases i <;> simp [stdVec])
  have h2 : IsDefinedOver K (fun _ => 1) (rk2R₂ 4) :=
    isDefinedOver_reflMat hd hI4 (fun i => by fin_cases i <;> simp [rk2Root])
      (fun i => by fin_cases i <;> simp [rk2Root])
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact (h1.mul hd h2).smul (mul_mem hI (pow_mem hω 2))
    · exact h1
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    set F := fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 10})
    have hIF : Complex.I ∈ F := zetaT_four ▸
      zetaT_mem_fieldOfDefinition_rk2Mats (by norm_num) (by norm_num) (by mem_rk2Mats)
    have ha := trace_mem_fieldOfDefinition_rk2Mats (k := 10)
      (M := (Complex.I * zetaT 3 ^ 2) • (rk2R₁ 4 * rk2R₂ 4)) (by norm_num) (by norm_num)
      (by mem_rk2Mats)
    simp only [rk2R₁_eq, rk2R₂_four, zetaT_four] at ha
    simp [Matrix.trace_fin_two, Matrix.smul_of] at ha
    have hω2 : -zetaT 3 ^ 2 ∈ F := by
      convert ha using 1
      linear_combination (-(Complex.I * zetaT 3 ^ 2 / 2 + zetaT 3 ^ 2)) * Complex.I_sq
    have hωF : zetaT 3 ∈ F := by
      rw [show zetaT 3 = -1 + -zetaT 3 ^ 2 by linear_combination zetaT_three_rel]
      exact add_mem (neg_mem (one_mem F)) hω2
    rw [zetaT_twelve, zetaT_four]
    exact mul_mem (pow_mem hIF 3) hωF

/-! ### The groups `G₁₆`, `G₁₇`, `G₁₈`, `G₁₉` -/

/-- `ζ₂₀ = i ζ₅⁴`. -/
theorem zetaT_twenty : zetaT 20 = zetaT 4 * zetaT 5 ^ 4 := by
  have h4 := zetaT_mul_pow 4 (k := 5) (by norm_num)
  have h5 := zetaT_mul_pow 5 (k := 4) (by norm_num)
  norm_num at h4 h5
  rw [← h4, ← h5]
  linear_combination (-zetaT 20) * zetaT_pow_self 20

/-- `ζ₁₅ = ζ₃² ζ₅²`. -/
theorem zetaT_fifteen : zetaT 15 = zetaT 3 ^ 2 * zetaT 5 ^ 2 := by
  have h3 := zetaT_mul_pow 3 (k := 5) (by norm_num)
  have h5 := zetaT_mul_pow 5 (k := 3) (by norm_num)
  norm_num at h3 h5
  rw [← h3, ← h5]
  linear_combination (-zetaT 15) * zetaT_pow_self 15

/-- `ζ₆₀ = i³ ζ₃² ζ₅³`. -/
theorem zetaT_sixty : zetaT 60 = zetaT 4 ^ 3 * zetaT 3 ^ 2 * zetaT 5 ^ 3 := by
  have h4 := zetaT_mul_pow 4 (k := 15) (by norm_num)
  have h3 := zetaT_mul_pow 3 (k := 20) (by norm_num)
  have h5 := zetaT_mul_pow 5 (k := 12) (by norm_num)
  norm_num at h4 h3 h5
  rw [← h4, ← h3, ← h5]
  linear_combination (-zetaT 60 * (zetaT 60 ^ 60 + 1)) * zetaT_pow_self 60

/-- `τ` lies in `ℚ(ζ₅)`. -/
theorem tau_mem_of_zetaT_five_mem {K : Subfield ℂ} (h : zetaT 5 ∈ K) : tau ∈ K :=
  tau_eq_zetaT ▸ add_mem (add_mem (one_mem K) h) (pow_mem h 4)

/-- The matrices `diag(ζ₅, 1)` and the reflection with root `(τ, 1)` and eigenvalue `ζ₅` are
defined over `ℚ(ζ₅)` in the standard basis. -/
theorem isDefinedOver_rk2_five {K : Subfield ℂ} (hζ : zetaT 5 ∈ K) :
    IsDefinedOver K (fun _ => 1) (rk2R₁ 5) ∧ IsDefinedOver K (fun _ => 1) (rk2R₂ 5) := by
  have hτ := tau_mem_of_zetaT_five_mem hζ
  have hr : rk2Root 5 = WithLp.toLp 2 ![tau, 1] := by
    simp only [rk2Root, Nat.reduceEqDiff, ↓reduceIte]; rfl
  refine ⟨isDefinedOver_reflMat (fun _ => one_ne_zero) hζ
    (fun i => by fin_cases i <;> simp [stdVec]) (fun i => by fin_cases i <;> simp [stdVec]), ?_⟩
  rw [rk2R₂, hr]
  exact isDefinedOver_reflMat (fun _ => one_ne_zero) hζ (fun i => by fin_cases i <;> simp [hτ])
    (fun i => by fin_cases i <;> simp [conj_tau, hτ])

/-- **The field of definition of `G₁₆` is `ℚ(ζ₅)`**, in the model of the classification. Its ring of
integers `ℤ[ζ₅]` is the ring of definition given in [LT, Table D.1], see `ringOfDefinition_g16`. -/
theorem fieldOfDefinition_g16 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 16) 2}) =
      Subfield.closure {zetaT 5} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 16}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := isDefinedOver_rk2_five (zetaT_mem_closure 5)
  refine le_antisymm (fieldOfDefinition_closure_le (fun _ => one_ne_zero) ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact h1
    · exact h2
  · exact Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr
      (zetaT_mem_fieldOfDefinition_rk2Mats (by norm_num) (by norm_num) (by mem_rk2Mats)))

set_option maxHeartbeats 1000000 in
/-- **The field of definition of `G₁₇` is `ℚ(ζ₂₀)`**, in the model of the classification. Its ring
of integers `ℤ[i, ζ₅]` is the ring of definition given in [LT, Table D.1], see
`ringOfDefinition_g17`. -/
theorem fieldOfDefinition_g17 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 17) 2}) =
      Subfield.closure {zetaT 20} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 17}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 20}
  have hζ : zetaT 5 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hI : Complex.I ∈ K := zetaT_four ▸ zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  obtain ⟨h1, h2⟩ := isDefinedOver_rk2_five hζ
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact h1
    · exact ((h1.mul hd h1).mul hd h2).smul (mul_mem hI hζ)
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    set F := fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 17})
    have hζF : zetaT 5 ∈ F :=
      zetaT_mem_fieldOfDefinition_rk2Mats (by norm_num) (by norm_num) (by mem_rk2Mats)
    have hab := trace_mul_mem_fieldOfDefinition_rk2Mats (k := 17) (M := rk2R₁ 5)
      (N := (Complex.I * zetaT 5) • (rk2R₁ 5 * rk2R₁ 5 * rk2R₂ 5)) (by norm_num) (by norm_num)
      (by mem_rk2Mats) (by mem_rk2Mats)
    rw [rk2R₁_eq, rk2R₂_five] at hab
    trace_entries hab
    cyc_norm_at hab
    have hx : Complex.I * zetaT 5 ^ 3 ∈ F := by convert neg_mem hab using 1; cyc_norm
    have hIF : Complex.I ∈ F := by
      rw [show Complex.I = Complex.I * zetaT 5 ^ 3 * zetaT 5 ^ 2 by
        linear_combination (-Complex.I) * zetaT_pow_self 5]
      exact mul_mem hx (pow_mem hζF 2)
    rw [zetaT_twenty, zetaT_four]
    exact mul_mem hIF (pow_mem hζF 4)

set_option maxHeartbeats 1000000 in
/-- **The field of definition of `G₁₈` is `ℚ(ζ₁₅)`**, in the model of the classification. Its ring
of integers `ℤ[ω, ζ₅]` is the ring of definition given in [LT, Table D.1], see
`ringOfDefinition_g18`. -/
theorem fieldOfDefinition_g18 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 18) 2}) =
      Subfield.closure {zetaT 15} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 18}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 15}
  have hζ : zetaT 5 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hω : zetaT 3 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  obtain ⟨h1, h2⟩ := isDefinedOver_rk2_five hζ
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact h1
    · exact (h1.mul hd h2).smul (neg_mem (mul_mem (pow_mem hω 2) (pow_mem hζ 4)))
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    set F := fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 18})
    have hζF : zetaT 5 ∈ F :=
      zetaT_mem_fieldOfDefinition_rk2Mats (by norm_num) (by norm_num) (by mem_rk2Mats)
    have ha := trace_mem_fieldOfDefinition_rk2Mats (k := 18)
      (M := (-(zetaT 3 ^ 2 * zetaT 5 ^ 4)) • (rk2R₁ 5 * rk2R₂ 5)) (by norm_num) (by norm_num)
      (by mem_rk2Mats)
    rw [rk2R₁_eq, rk2R₂_five] at ha
    trace_entries ha
    cyc_norm_at ha
    have hωF : zetaT 3 ∈ F := by simpa using sub_mem ha (one_mem F)
    rw [zetaT_fifteen]
    exact mul_mem (pow_mem hωF 2) (pow_mem hζF 2)

set_option maxHeartbeats 1000000 in
/-- **The field of definition of `G₁₉` is `ℚ(ζ₆₀)`**, in the model of the classification. Its ring
of integers `ℤ[i, ω, ζ₅]` is the ring of definition given in [LT, Table D.1], see
`ringOfDefinition_g19`. -/
theorem fieldOfDefinition_g19 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 19) 2}) =
      Subfield.closure {zetaT 60} := by
  simp only [stMats, matsTo_self]
  have : Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 19}) :=
    finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 60}
  have hζ : zetaT 5 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hω : zetaT 3 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hI : Complex.I ∈ K := zetaT_four ▸ zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  obtain ⟨h1, h2⟩ := isDefinedOver_rk2_five hζ
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl
    · exact ((h1.mul hd h1).mul hd h2).smul (mul_mem hI hζ)
    · exact (h1.mul hd h2).smul (neg_mem (mul_mem (pow_mem hω 2) (pow_mem hζ 4)))
    · exact h1
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    set F := fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ rk2Mats 19})
    have hζF : zetaT 5 ∈ F :=
      zetaT_mem_fieldOfDefinition_rk2Mats (by norm_num) (by norm_num) (by mem_rk2Mats)
    have hb := trace_mem_fieldOfDefinition_rk2Mats (k := 19)
      (M := (-(zetaT 3 ^ 2 * zetaT 5 ^ 4)) • (rk2R₁ 5 * rk2R₂ 5)) (by norm_num) (by norm_num)
      (by mem_rk2Mats)
    rw [rk2R₁_eq, rk2R₂_five] at hb
    trace_entries hb
    cyc_norm_at hb
    have hωF : zetaT 3 ∈ F := by simpa using sub_mem hb (one_mem F)
    have hac := trace_mul_mem_fieldOfDefinition_rk2Mats (k := 19)
      (M := (Complex.I * zetaT 5) • (rk2R₁ 5 * rk2R₁ 5 * rk2R₂ 5)) (N := rk2R₁ 5) (by norm_num)
      (by norm_num) (by mem_rk2Mats) (by mem_rk2Mats)
    rw [rk2R₁_eq, rk2R₂_five] at hac
    trace_entries hac
    cyc_norm_at hac
    have hx : Complex.I * zetaT 5 ^ 3 ∈ F := by convert neg_mem hac using 1; cyc_norm
    have hIF : Complex.I ∈ F := by
      rw [show Complex.I = Complex.I * zetaT 5 ^ 3 * zetaT 5 ^ 2 by
        linear_combination (-Complex.I) * zetaT_pow_self 5]
      exact mul_mem hx (pow_mem hζF 2)
    rw [zetaT_sixty, zetaT_four]
    exact mul_mem (mul_mem (pow_mem hIF 3) (pow_mem hωF 2)) (pow_mem hζF 3)

/-! ### The group `G₁₄` -/

set_option maxHeartbeats 1000000 in
/-- **The field of definition of `G₁₄` is `ℚ(ω, √-2)`**, in the model of the classification. Its
ring of integers `ℤ[ω, √-2]` is the ring of definition given in [LT, Table D.1], see
`ringOfDefinition_g14`. -/
theorem fieldOfDefinition_g14 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 14) 2}) =
      Subfield.closure {omega, Complex.I * ((√2 : ℝ) : ℂ)} := by
  simp only [stMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ rk2Mats 14}
  have : Finite G := finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {omega, Complex.I * ((√2 : ℝ) : ℂ)}
  have hω : zetaT 3 ∈ K := zetaT_three_eq_omega ▸ Subfield.subset_closure (by simp)
  have hx : Complex.I * ((√2 : ℝ) : ℂ) ∈ K := Subfield.subset_closure (by simp)
  refine le_antisymm (fieldOfDefinition_closure_le_of_mul_eq
    (P := !![1, 1 - ((√2 : ℝ) : ℂ); ((√2 : ℝ) : ℂ) - 1, 1])
    (Q := !![1 / 4 * ((√2 : ℝ) : ℂ) + 1 / 2, 1 / 4 * ((√2 : ℝ) : ℂ);
      -1 / 4 * ((√2 : ℝ) : ℂ), 1 / 4 * ((√2 : ℝ) : ℂ) + 1 / 2]) ?_ ?_) ?_
  · rw [Matrix.one_fin_two]; mat_eq
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · refine ⟨!![1 / 2 + 1 / 2 * zetaT 3 + 1 / 2 * (Complex.I * ((√2 : ℝ) : ℂ)) +
          1 / 2 * (zetaT 3 * (Complex.I * ((√2 : ℝ) : ℂ))), -1 / 2 - 1 / 2 * zetaT 3;
        1 / 2 + 1 / 2 * zetaT 3, 1 / 2 + 1 / 2 * zetaT 3 -
          1 / 2 * (Complex.I * ((√2 : ℝ) : ℂ)) -
          1 / 2 * (zetaT 3 * (Complex.I * ((√2 : ℝ) : ℂ)))], fun a b => ?_, ?_⟩
      · entry_mem
      · rw [rk2R₁_eq, rk2R₂_four, zetaT_four]; mat_eq
    · refine ⟨!![-1 / 2, 1 / 2 - 1 / 2 * (Complex.I * ((√2 : ℝ) : ℂ));
        1 / 2 + 1 / 2 * (Complex.I * ((√2 : ℝ) : ℂ)), 1 / 2], fun a b => ?_, ?_⟩
      · entry_mem
      · rw [rk2R₁_eq, rk2R₂_four, zetaT_four, oC_eq_mul]; mat_eq
  · set F := fieldOfDefinition G
    have ha := trace_mem_fieldOfDefinition_rk2Mats (k := 14)
      (M := (Complex.I * zetaT 3 ^ 2) • (rk2R₁ 4 * rk2R₂ 4)) (by norm_num) (by norm_num)
      (by mem_rk2Mats)
    rw [rk2R₁_eq, rk2R₂_four, zetaT_four] at ha
    trace_entries ha
    cyc_norm_at ha
    have hωF : zetaT 3 ∈ F := by simpa using sub_mem ha (one_mem F)
    have hab := trace_mul_mem_fieldOfDefinition_rk2Mats (k := 14)
      (M := (Complex.I * zetaT 3 ^ 2) • (rk2R₁ 4 * rk2R₂ 4))
      (N := oC • (rk2R₁ 4 * rk2R₁ 4 * rk2R₂ 4)) (by norm_num) (by norm_num) (by mem_rk2Mats)
      (by mem_rk2Mats)
    rw [rk2R₁_eq, rk2R₂_four, zetaT_four, oC_eq_mul] at hab
    trace_entries hab
    cyc_norm_at hab
    have hy : Complex.I * ((√2 : ℝ) : ℂ) * zetaT 3 ^ 2 ∈ F := by convert hab using 1; cyc_norm
    have hxF : Complex.I * ((√2 : ℝ) : ℂ) ∈ F := by
      rw [show Complex.I * ((√2 : ℝ) : ℂ) = Complex.I * ((√2 : ℝ) : ℂ) * zetaT 3 ^ 2 * zetaT 3 by
        linear_combination (-(Complex.I * ((√2 : ℝ) : ℂ))) * zetaT_pow_self 3]
      exact mul_mem hy hωF
    refine Subfield.closure_le.mpr fun y hy => ?_
    rcases hy with rfl | rfl
    · exact zetaT_three_eq_omega ▸ hωF
    · exact hxF

/-! ### The group `G₂₁` -/

set_option maxHeartbeats 2000000 in
/-- **The field of definition of `G₂₁` is `ℚ(i, ω, τ)`**, where `τ = (1 + √5)/2`, in the model of
the classification. Its ring of integers `ℤ[i, ω, τ]` is the ring of definition given in [LT,
Table D.1], see `ringOfDefinition_g21`. -/
theorem fieldOfDefinition_g21 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 21) 2}) =
      Subfield.closure {Complex.I, omega, tau} := by
  simp only [stMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ rk2Mats 21}
  have : Finite G := finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {Complex.I, omega, tau}
  have hI : Complex.I ∈ K := Subfield.subset_closure (by simp)
  have hω : zetaT 3 ∈ K := zetaT_three_eq_omega ▸ Subfield.subset_closure (by simp)
  have hτ : tau ∈ K := Subfield.subset_closure (by simp)
  refine le_antisymm (fieldOfDefinition_closure_le_of_mul_eq
    (P := !![-zetaT 5 * tau * zetaT 3 + tau * zetaT 3 + tau, zetaT 5 * tau * zetaT 3
      + zetaT 5 * tau + tau * zetaT 3 - zetaT 3 - 1; 1, -zetaT 5])
    (Q := !![-zetaT 5 * tau * zetaT 3 - 1 / 5 * zetaT 5 * tau + zetaT 5 * zetaT 3
      + 3 / 5 * zetaT 5 - tau * zetaT 3 - 4 / 5 * tau + zetaT 3 + 2 / 5,
      3 / 5 * zetaT 5 * tau - 4 / 5 * zetaT 5 + 2 / 5 * tau - 1 / 5;
      zetaT 5 * tau * zetaT 3 + 4 / 5 * zetaT 5 * tau - zetaT 5 * zetaT 3 - 2 / 5 * zetaT 5
      + 1 / 5 * tau - zetaT 3 - 3 / 5, -2 / 5 * zetaT 5 * tau + 6 / 5 * zetaT 5
      - 3 / 5 * tau + 4 / 5]) ?_ ?_) ?_
  · rw [Matrix.one_fin_two]; mat_eq
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · refine ⟨!![zetaT 3, -1 - zetaT 3 * tau; 0, 1], fun a b => ?_, ?_⟩
      · entry_mem
      · rw [rk2R₁_eq, rk2R₂_five]; mat_eq
    · refine ⟨!![-Complex.I - Complex.I * zetaT 3, Complex.I * tau;
        Complex.I + Complex.I * zetaT 3 - Complex.I * tau - Complex.I * zetaT 3 * tau,
        Complex.I + Complex.I * zetaT 3], fun a b => ?_, ?_⟩
      · entry_mem
      · rw [rk2R₁_eq, rk2R₂_five]; mat_eq
  · set F := fieldOfDefinition G
    have ha := trace_mem_fieldOfDefinition_rk2Mats (k := 21)
      (M := (-(zetaT 3 ^ 2 * zetaT 5 ^ 4)) • (rk2R₁ 5 * rk2R₂ 5)) (by norm_num) (by norm_num)
      (by mem_rk2Mats)
    rw [rk2R₁_eq, rk2R₂_five] at ha
    trace_entries ha
    cyc_norm_at ha
    have hωF : zetaT 3 ∈ F := by simpa using sub_mem ha (one_mem F)
    have hab := trace_mul_mem_fieldOfDefinition_rk2Mats (k := 21)
      (M := (-(zetaT 3 ^ 2 * zetaT 5 ^ 4)) • (rk2R₁ 5 * rk2R₂ 5))
      (N := (Complex.I * zetaT 5) • (rk2R₁ 5 * rk2R₁ 5 * rk2R₂ 5)) (by norm_num) (by norm_num)
      (by mem_rk2Mats) (by mem_rk2Mats)
    rw [rk2R₁_eq, rk2R₂_five] at hab
    trace_entries hab
    cyc_norm_at hab
    have hy : Complex.I * tau * zetaT 3 ^ 2 ∈ F := by convert neg_mem hab using 1; cyc_norm
    have hIτ : Complex.I * tau ∈ F := by
      rw [show Complex.I * tau = Complex.I * tau * zetaT 3 ^ 2 * zetaT 3 by
        linear_combination (-(Complex.I * tau)) * zetaT_pow_self 3]
      exact mul_mem hy hωF
    have hτF : tau ∈ F := by
      rw [show tau = -(Complex.I * tau) ^ 2 - 1 by
        linear_combination (-1 : ℂ) * tau_sq + tau ^ 2 * Complex.I_sq]
      exact sub_mem (neg_mem (pow_mem hIτ 2)) (one_mem F)
    have hτ0 : tau ≠ 0 := by rw [tau_eq_real]; norm_cast; positivity
    have hIF : Complex.I ∈ F := by
      rw [show Complex.I = Complex.I * tau / tau by field_simp]
      exact div_mem hIτ hτF
    refine Subfield.closure_le.mpr fun y hy => ?_
    rcases hy with rfl | rfl | rfl
    · exact hIF
    · exact zetaT_three_eq_omega ▸ hωF
    · exact hτF

end ComplexReflectionGroup
