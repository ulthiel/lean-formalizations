/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.RingOfDefinition
public import Ulthiel.ComplexReflectionGroup.Classification.MatrixModels

/-!
# Primitive groups whose field of definition is cyclotomic

For the primitive groups `G₇, G₁₁, G₁₃, G₁₅, G₂₉, G₃₁, G₃₃, G₃₄` in the matrix models `stMats` of
the classification, the field of definition is the cyclotomic field `ℚ(ζₙ)` with
`n = 12, 24, 8, 24, 4, 4, 3, 3`. The rings of integers of these fields are principal ideal domains
(`IsCyclotomicExtension.Rat.three_pid` and `Ulthiel.NumberTheory.CyclotomicPID`); this is what
`exists_basis_toMatrix_mem_ringOfDefinition_of_isPrincipalIdealRing` needs. [LT, Table D.1] and
[LT, Table D.2] give the rings of definition `Z(G)` of these groups, which are the rings of
integers of these fields.

Each equality consists of two bounds.

* If the generating matrices have their entries in a field `K` after conjugation with a diagonal
  matrix, then so have all elements of the group, and their traces lie in `K`
  (`fieldOfDefinition_closure_le`). For `G₇` the basis is `e₀, √2 e₁`, for `G₃₃` it is
  `e₀, …, e₃, i√2 e₄`; otherwise it is the standard basis.
* The field of definition contains the traces of the elements of the group and, for reflections
  `rₐ, r_b, r_c` of order `2`, the trace of `(1 - rₐ)(1 - r_b)(1 - r_c)`, which is a multiple of
  the cyclic product `⟨a, b⟩ ⟨b, c⟩ ⟨c, a⟩` (`cycle_mem_fieldOfDefinition_closure_reflMat`). For
  the groups of rank two, traces of products of at most three generators suffice; for the others,
  one cycle of roots.

The arguments are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module Matrix UnitaryGroup

namespace ComplexReflectionGroup

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a unitary transformation of `ℂ^ι` in the standard basis is `eucMatrix`. -/
theorem toMatrix_linMap_eq_eucMatrix (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    LinearMap.toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis (linMap g) = eucMatrix g := by
  ext i j
  rw [LinearMap.toMatrix_apply, eucMatrix_apply]
  simp

/-- The trace of a unitary transformation of `ℂ^ι` is the trace of its matrix. -/
theorem trace_linMap_eq_trace_eucMatrix (g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    LinearMap.trace ℂ _ (linMap g) = (eucMatrix g).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun ι ℂ).toBasis,
    toMatrix_linMap_eq_eucMatrix]

/-- `M` has its entries in `K` after conjugation with the diagonal matrix `diag d`, that is, the
matrix of `M` in the basis `d i • eᵢ` has its entries in `K`. -/
def IsDefinedOver (K : Subfield ℂ) (d : ι → ℂ) (M : Matrix ι ι ℂ) : Prop :=
  ∀ i j, (d i)⁻¹ * M i j * d j ∈ K

variable {K : Subfield ℂ} {d : ι → ℂ}

omit [Fintype ι] in
/-- The identity matrix is defined over `K`. -/
theorem IsDefinedOver.one (hd : ∀ i, d i ≠ 0) : IsDefinedOver K d 1 := fun i j => by
  by_cases h : i = j
  · subst h; rw [one_apply_eq, mul_one, inv_mul_cancel₀ (hd i)]; exact one_mem K
  · rw [one_apply_ne h, mul_zero, zero_mul]; exact zero_mem K

omit [DecidableEq ι] in
/-- Products of matrices defined over `K` are defined over `K`. -/
theorem IsDefinedOver.mul (hd : ∀ i, d i ≠ 0) {M N : Matrix ι ι ℂ} (hM : IsDefinedOver K d M)
    (hN : IsDefinedOver K d N) : IsDefinedOver K d (M * N) := fun i j => by
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Subfield.sum_mem _ fun k _ => ?_
  rw [show (d i)⁻¹ * (M i k * N k j) * d j =
      ((d i)⁻¹ * M i k * d k) * ((d k)⁻¹ * N k j * d j) by field_simp [hd k]]
  exact mul_mem (hM i k) (hN k j)

omit [Fintype ι] [DecidableEq ι] in
/-- Multiples by elements of `K` of matrices defined over `K` are defined over `K`. -/
theorem IsDefinedOver.smul {c : ℂ} (hc : c ∈ K) {M : Matrix ι ι ℂ} (hM : IsDefinedOver K d M) :
    IsDefinedOver K d (c • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul,
    show (d i)⁻¹ * (c * M i j) * d j = c * ((d i)⁻¹ * M i j * d j) by ring]
  exact mul_mem hc (hM i j)

/-- Powers of a matrix defined over `K` are defined over `K`. -/
theorem IsDefinedOver.pow (hd : ∀ i, d i ≠ 0) {M : Matrix ι ι ℂ} (hM : IsDefinedOver K d M)
    (n : ℕ) : IsDefinedOver K d (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one hd
  | succ n ih => rw [pow_succ]; exact ih.mul hd hM

omit [DecidableEq ι] in
/-- The squared norm of a vector of `ℂ^ι` as a complex number. -/
theorem ofReal_norm_sq_eq_sum (a : EuclideanSpace ℂ ι) :
    (‖a‖ : ℂ) ^ 2 = ∑ i, a i * starRingEnd ℂ (a i) := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- A reflection matrix `reflMat a ζ` with `ζ ∈ K` is defined over `K` in the basis `d i • eᵢ` if
the coordinates of `a` in this basis and those of `a*` in the dual basis lie in `K`. -/
theorem isDefinedOver_reflMat (hd : ∀ i, d i ≠ 0) {a : EuclideanSpace ℂ ι} {ζ : ℂ} (hζ : ζ ∈ K)
    (ha : ∀ i, (d i)⁻¹ * a i ∈ K) (ha' : ∀ j, starRingEnd ℂ (a j) * d j ∈ K) :
    IsDefinedOver K d (reflMat a ζ) := by
  have hn : (‖a‖ : ℂ) ^ 2 ∈ K := by
    rw [ofReal_norm_sq_eq_sum]
    refine Subfield.sum_mem _ fun i _ => ?_
    rw [show a i * starRingEnd ℂ (a i) = ((d i)⁻¹ * a i) * (starRingEnd ℂ (a i) * d i) by
      field_simp [hd i]]
    exact mul_mem (ha i) (ha' i)
  intro i j
  have h1 := IsDefinedOver.one (K := K) hd i j
  rw [reflMat, Matrix.sub_apply, mul_sub, sub_mul]
  refine sub_mem h1 ?_
  rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, show (d i)⁻¹ * ((1 - ζ) / (‖a‖ : ℂ) ^ 2 *
      (a i * starRingEnd ℂ (a j))) * d j = (1 - ζ) / (‖a‖ : ℂ) ^ 2 * ((d i)⁻¹ * a i) *
      (starRingEnd ℂ (a j) * d j) by ring]
  exact mul_mem (mul_mem (div_mem (sub_mem (one_mem K) hζ) hn) (ha i)) (ha' j)

/-- **An upper bound for the field of definition.** If every matrix of `S` is defined over `K` in
the basis `d i • eᵢ` and the group generated by `S` is finite, then its field of definition lies
in `K`. -/
theorem fieldOfDefinition_closure_le {S : Set (Matrix ι ι ℂ)}
    [Finite (Subgroup.closure {g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι |
      eucMatrix g ∈ S})]
    (hd : ∀ i, d i ≠ 0) (hS : ∀ M ∈ S, IsDefinedOver K d M) :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ S}) ≤ K := by
  refine Subfield.closure_le.mpr ?_
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  change LinearMap.trace ℂ _ (linMap g) ∈ K
  have hgK : IsDefinedOver K d (eucMatrix g) :=
    closure_induction_of_finite (P := fun g => IsDefinedOver K d (eucMatrix g))
      (fun s hs => hS _ hs) (by rw [eucMatrix_one]; exact .one hd)
      (fun x y hx hy => by rw [eucMatrix_mul]; exact hx.mul hd hy) hg
  rw [trace_linMap_eq_trace_eucMatrix, trace]
  refine Subfield.sum_mem _ fun i _ => ?_
  have := hgK i i
  rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ (hd i), one_mul] at this

/-- `1 - reflMat a ζ` is the rank-one matrix `(1 - ζ) / ‖a‖² · a a*`. -/
theorem one_sub_reflMat (a : EuclideanSpace ℂ ι) (ζ : ℂ) :
    1 - reflMat a ζ = ((1 - ζ) / (‖a‖ : ℂ) ^ 2) •
      vecMulVec (fun k => a k) (fun l => starRingEnd ℂ (a l)) := by
  rw [reflMat, sub_sub_cancel]

/-- **Traces of cycles of three reflections.** The trace of
`(1 - reflMat a ζ) (1 - reflMat b μ) (1 - reflMat c ν)` is the cyclic product
`⟨a, b⟩ ⟨b, c⟩ ⟨c, a⟩` times `(1 - ζ)(1 - μ)(1 - ν) / (‖a‖ ‖b‖ ‖c‖)²`. -/
theorem trace_one_sub_reflMat_mul_three (a b c : EuclideanSpace ℂ ι) (ζ μ ν : ℂ) :
    ((1 - reflMat a ζ) * (1 - reflMat b μ) * (1 - reflMat c ν)).trace =
      (1 - ζ) / (‖a‖ : ℂ) ^ 2 * ((1 - μ) / (‖b‖ : ℂ) ^ 2) * ((1 - ν) / (‖c‖ : ℂ) ^ 2) *
        (inner ℂ a b * inner ℂ b c * inner ℂ c a) := by
  rw [one_sub_reflMat, one_sub_reflMat, one_sub_reflMat, smul_mul_smul_comm, smul_mul_smul_comm,
    vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, trace_smul, trace_vecMulVec, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm (b _),
    mul_comm (c _)]

end Matrices

section Traces

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The trace of `(1 - g₁)(1 - g₂)(1 - g₃)` for elements `gᵢ` of a finite group `G` lies in the
field of definition of `G`. -/
theorem trace_one_sub_mul_three_mem_fieldOfDefinition {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    {g₁ g₂ g₃ : V ≃ₗᵢ[ℂ] V} (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G) (h₃ : g₃ ∈ G) :
    LinearMap.trace ℂ V ((1 - linMap g₁) * (1 - linMap g₂) * (1 - linMap g₃)) ∈
      fieldOfDefinition G := by
  have h : ∀ g ∈ G, 1 - linMap g ∈ Subring.closure (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) :=
    fun g hg => sub_mem (one_mem _) (Subring.subset_closure ⟨g, hg, rfl⟩)
  exact (trace_mem_ringOfDefinition_of_mem_closure
    (mul_mem (mul_mem (h _ h₁) (h _ h₂)) (h _ h₃))).1

/-- The trace of `(1 - g₁)(1 - g₂)(1 - g₃)` in matrix form, for elements `gᵢ` of a finite group of
unitary transformations of `ℂ^ι`. -/
theorem trace_one_sub_eucMatrix_mul_three_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)} [Finite G]
    {g₁ g₂ g₃ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G)
    (h₃ : g₃ ∈ G) :
    ((1 - eucMatrix g₁) * (1 - eucMatrix g₂) * (1 - eucMatrix g₃)).trace ∈
      fieldOfDefinition G := by
  have h := trace_one_sub_mul_three_mem_fieldOfDefinition h₁ h₂ h₃
  rwa [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun ι ℂ).toBasis,
    LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, map_sub, map_sub, map_sub,
    LinearMap.toMatrix_one, toMatrix_linMap_eq_eucMatrix, toMatrix_linMap_eq_eucMatrix,
    toMatrix_linMap_eq_eucMatrix] at h

/-- **Cycles of three roots.** For roots `a, b, c` of a finite group generated by the reflections
`reflMat r (-1)`, `r ∈ R`, the number `8 ⟨a, b⟩ ⟨b, c⟩ ⟨c, a⟩ / (‖a‖ ‖b‖ ‖c‖)²` lies in its field
of definition. -/
theorem cycle_mem_fieldOfDefinition_closure_reflMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Set (EuclideanSpace ℂ ι)}
    [Finite (Subgroup.closure {g | eucMatrix g ∈ (fun a => reflMat a (-1)) '' R})]
    {a b c : EuclideanSpace ℂ ι} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) :
    2 / (‖a‖ : ℂ) ^ 2 * (2 / (‖b‖ : ℂ) ^ 2) * (2 / (‖c‖ : ℂ) ^ 2) *
        (inner ℂ a b * inner ℂ b c * inner ℂ c a) ∈
      fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ (fun a => reflMat a (-1)) '' R}) := by
  have hmem : ∀ r ∈ R, lineReflection (ℂ ∙ r) ∈
      Subgroup.closure {g | eucMatrix g ∈ (fun a => reflMat a (-1)) '' R} := fun r hr =>
    Subgroup.subset_closure ⟨r, hr, (eucMatrix_lineReflection r).symm⟩
  have h := trace_one_sub_eucMatrix_mul_three_mem (hmem a ha) (hmem b hb) (hmem c hc)
  rwa [eucMatrix_lineReflection, eucMatrix_lineReflection, eucMatrix_lineReflection,
    trace_one_sub_reflMat_mul_three, sub_neg_eq_add, one_add_one_eq_two] at h

end Traces

/-! ### Roots of unity -/

/-- `exp(2πi/3) = ω`. -/
theorem zetaT_three_eq_omega : zetaT 3 = omega := by
  apply Complex.ext
  · rw [zetaT_re_three]; simp [omega]
  · rw [zetaT, Complex.exp_im]
    simp only [omega]
    have : (2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ)).re = 0 := by simp
    have h' : (2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ)).im = 2 * Real.pi / 3 := by
      simp [Complex.div_ofNat_im]
    rw [this, h', Real.exp_zero, one_mul,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- `ζₙ` lies in `ℚ(ζₙ)`. -/
theorem zetaT_mem_closure (n : ℕ) : zetaT n ∈ Subfield.closure {zetaT n} :=
  Subfield.subset_closure rfl

/-! ### `G₂₉` -/

/-- **The field of definition of `G₂₉` is `ℚ(i)`**, in the model of the classification. Its ring of
integers `ℤ[i]` is the ring of definition given in [LT, Table D.2], see `ringOfDefinition_n4`. -/
theorem fieldOfDefinition_n4 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .N4) 4}) =
      Subfield.closure {zetaT 4} := by
  simp only [stMats, primMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ (fun a => reflMat a (-1)) '' n4Roots}
  have : Finite G := (isPrimGroup_spec isPrimGroup_n4 (fun h => by cases h)).1.1
  set K := Subfield.closure {zetaT 4}
  have hI : Complex.I ∈ K := zetaT_four ▸ zetaT_mem_closure 4
  refine le_antisymm (fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    simp only [n4Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    refine isDefinedOver_reflMat (fun _ => one_ne_zero) (neg_mem (one_mem K)) (fun i => ?_)
      (fun i => ?_) <;> rcases ha with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [stdVec, hI]
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have h := cycle_mem_fieldOfDefinition_closure_reflMat (R := n4Roots)
      (a := stdVec 4 0 - stdVec 4 1) (b := stdVec 4 1 - stdVec 4 2)
      (c := stdVec 4 0 - Complex.I • stdVec 4 1) (by simp [n4Roots]) (by simp [n4Roots])
      (by simp [n4Roots])
    have hv : Complex.I + 1 ∈ fieldOfDefinition G := by
      convert h using 1
      simp only [ofReal_norm_sq_eq_sum, PiLp.inner_apply, Fin.sum_univ_four]
      simp [stdVec]
      linear_combination Complex.I_sq
    rw [zetaT_four, show Complex.I = Complex.I + 1 - 1 by ring]
    exact sub_mem hv (one_mem _)


/-! ### `G₃₁` -/

/-- **The field of definition of `G₃₁` is `ℚ(i)`**, in the model of the classification. Its ring of
integers `ℤ[i]` is the ring of definition given in [LT, Table D.2], see `ringOfDefinition_o4`. -/
theorem fieldOfDefinition_o4 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .O4) 4}) =
      Subfield.closure {zetaT 4} := by
  simp only [stMats, primMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ (fun a => reflMat a (-1)) '' o4Roots}
  have : Finite G := (isPrimGroup_spec isPrimGroup_o4 (fun h => by cases h)).1.1
  set K := Subfield.closure {zetaT 4}
  have hI : Complex.I ∈ K := zetaT_four ▸ zetaT_mem_closure 4
  refine le_antisymm (fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    simp only [o4Roots, n4Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    refine isDefinedOver_reflMat (fun _ => one_ne_zero) (neg_mem (one_mem K)) (fun i => ?_)
      (fun i => ?_) <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [stdVec, hI]
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have h := cycle_mem_fieldOfDefinition_closure_reflMat (R := o4Roots)
      (a := stdVec 4 0 - stdVec 4 1) (b := stdVec 4 1 - stdVec 4 2)
      (c := stdVec 4 0 - Complex.I • stdVec 4 1) (by simp [o4Roots, n4Roots])
      (by simp [o4Roots, n4Roots]) (by simp [o4Roots, n4Roots])
    have hv : Complex.I + 1 ∈ fieldOfDefinition G := by
      convert h using 1
      simp only [ofReal_norm_sq_eq_sum, PiLp.inner_apply, Fin.sum_univ_four]
      simp [stdVec]
      linear_combination Complex.I_sq
    rw [zetaT_four, show Complex.I = Complex.I + 1 - 1 by ring]
    exact sub_mem hv (one_mem _)

/-! ### `G₃₃` and `G₃₄` -/

/-- `ω` lies in `ℚ(ζ₃)`. -/
theorem omega_mem_closure : omega ∈ Subfield.closure {zetaT 3} :=
  zetaT_three_eq_omega ▸ zetaT_mem_closure 3

/-- **The field of definition of `G₃₃` is `ℚ(ω)`**, in the model of the classification. Its ring of
integers `ℤ[ω]` is the ring of definition given in [LT, Table D.2], see `ringOfDefinition_k5`. -/
theorem fieldOfDefinition_k5 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .K5) 5}) =
      Subfield.closure {zetaT 3} := by
  simp only [stMats, primMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ (fun a => reflMat a (-1)) '' k5Roots}
  have : Finite G := (isPrimGroup_spec isPrimGroup_k5 (fun h => by cases h)).1.1
  set K := Subfield.closure {zetaT 3}
  have hω : omega ∈ K := omega_mem_closure
  set d : Fin 5 → ℂ := ![1, 1, 1, 1, Complex.I * √2]
  have hd : ∀ i, d i ≠ 0 := fun i => by
    fin_cases i <;> simp [d]
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    simp only [k5Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    refine isDefinedOver_reflMat hd (neg_mem (one_mem K)) (fun i => ?_) (fun i => ?_) <;>
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [stdVec, d, hω, conj_omega]
    · rw [show ((√2 : ℝ) : ℂ)⁻¹ * Complex.I * (Complex.I * √2) = -1 by
        field_simp; rw [Complex.I_sq]]
      exact neg_mem (one_mem K)
    · exact add_mem hω (one_mem K)
    · rw [show Complex.I * ((√2 : ℝ) : ℂ) * (Complex.I * √2) = -2 by
        linear_combination (2 : ℂ) * Complex.I_sq + Complex.I ^ 2 * sq_coe_sqrt_two]
      exact neg_mem (ofNat_mem K 2)
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have h := cycle_mem_fieldOfDefinition_closure_reflMat (R := k5Roots)
      (a := stdVec 5 1 - stdVec 5 2) (b := stdVec 5 2 - stdVec 5 3)
      (c := stdVec 5 2 - omega • stdVec 5 3) (by simp [k5Roots]) (by simp [k5Roots])
      (by simp [k5Roots])
    have hv : 1 + omega ∈ fieldOfDefinition G := by
      convert h using 1
      simp only [ofReal_norm_sq_eq_sum, PiLp.inner_apply, Fin.sum_univ_five]
      simp [stdVec, conj_omega]
      rw [show (1 : ℂ) + -(omega * (omega + 1)) = 2 by linear_combination -omega_sq]
      norm_num
    rw [zetaT_three_eq_omega, show omega = 1 + omega - 1 by ring]
    exact sub_mem hv (one_mem _)

/-- **The field of definition of `G₃₄` is `ℚ(ω)`**, in the model of the classification. Its ring of
integers `ℤ[ω]` is the ring of definition given in [LT, Table D.2], see `ringOfDefinition_k6`. -/
theorem fieldOfDefinition_k6 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim .K6) 6}) =
      Subfield.closure {zetaT 3} := by
  simp only [stMats, primMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ (fun a => reflMat a (-1)) '' k6Roots}
  have : Finite G := (isPrimGroup_spec isPrimGroup_k6 (fun h => by cases h)).1.1
  set K := Subfield.closure {zetaT 3}
  have hω : omega ∈ K := omega_mem_closure
  refine le_antisymm (fieldOfDefinition_closure_le (d := fun _ => 1) (fun _ => one_ne_zero) ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    simp only [k6Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    refine isDefinedOver_reflMat (fun _ => one_ne_zero) (neg_mem (one_mem K)) (fun i => ?_)
      (fun i => ?_) <;> rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [stdVec, hω, conj_omega]
    exact add_mem hω (one_mem K)
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have h := cycle_mem_fieldOfDefinition_closure_reflMat (R := k6Roots)
      (a := stdVec 6 3 - stdVec 6 4) (b := stdVec 6 4 - stdVec 6 5)
      (c := stdVec 6 4 - omega • stdVec 6 5) (by simp [k6Roots]) (by simp [k6Roots])
      (by simp [k6Roots])
    have hv : 1 + omega ∈ fieldOfDefinition G := by
      convert h using 1
      simp only [ofReal_norm_sq_eq_sum, PiLp.inner_apply, Fin.sum_univ_six]
      simp [stdVec, conj_omega]
      rw [show (1 : ℂ) + -(omega * (omega + 1)) = 2 by linear_combination -omega_sq]
      norm_num
    rw [zetaT_three_eq_omega, show omega = 1 + omega - 1 by ring]
    exact sub_mem hv (one_mem _)

/-! ### The primitive groups of rank two -/

/-- `ζₙ^n = 1`. -/
theorem zetaT_pow_self (n : ℕ) : zetaT n ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
  · exact (zetaT_isPrimitiveRoot hn.ne').pow_eq_one

/-- `ζ_{mk}^k = ζ_m`. -/
theorem zetaT_mul_pow (m : ℕ) {k : ℕ} (hk : k ≠ 0) : zetaT (m * k) ^ k = zetaT m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [zetaT]
  · rw [zetaT, zetaT, ← Complex.exp_nat_mul]
    congr 1
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    push_cast
    field_simp

/-- `exp(2πi/8) = (1 + i)/√2`. -/
theorem zetaT_eight : zetaT 8 = (1 + Complex.I) / ((√2 : ℝ) : ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [eq_div_iff h2, zetaT, show 2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ) =
    ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  linear_combination (1 + Complex.I) / 2 * sq_coe_sqrt_two

/-- `ζ₈ · (1 - i)/√2 = 1`. -/
theorem zetaT_eight_mul_oC : zetaT 8 * oC = 1 := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [zetaT_eight, oC, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2 h2), ← sq,
    sq_coe_sqrt_two]
  linear_combination -Complex.I_sq

/-- `(1 - i)/√2 = ζ₈⁷`. -/
theorem oC_eq_pow : oC = zetaT 8 ^ 7 := by
  linear_combination zetaT 8 ^ 7 * zetaT_eight_mul_oC - oC * zetaT_pow_self 8

/-- The entries of a reflection matrix. -/
theorem reflMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (a : EuclideanSpace ℂ ι) (ζ : ℂ)
    (i j : ι) :
    reflMat a ζ i j =
      (1 : Matrix ι ι ℂ) i j - (1 - ζ) / (‖a‖ : ℂ) ^ 2 * (a i * starRingEnd ℂ (a j)) :=
  rfl

/-- The matrix `rk2R₁ t` is `diag(ζ_t, 1)`. -/
theorem rk2R₁_eq (t : ℕ) : rk2R₁ t = !![zetaT t, 0; 0, 1] := by
  have hn : (‖stdVec 2 0‖ : ℂ) ^ 2 = 1 := by rw [norm_stdVec2]; simp
  ext i j
  rw [rk2R₁, reflMat_apply, hn]
  fin_cases i <;> fin_cases j <;> simp [stdVec]

/-- The matrix `rk2Q` is `diag(1, ω)`. -/
theorem rk2Q_eq : rk2Q = !![1, 0; 0, zetaT 3] := by
  have hn : (‖stdVec 2 1‖ : ℂ) ^ 2 = 1 := by rw [norm_stdVec2]; simp
  ext i j
  rw [rk2Q, reflMat_apply, hn]
  fin_cases i <;> fin_cases j <;> simp [stdVec]

/-- The entries of `rk2R₂ 4`, the reflection with root `(1, 1)` and eigenvalue `i`. -/
theorem rk2R₂_four : rk2R₂ 4 =
    !![(1 + Complex.I) / 2, (Complex.I - 1) / 2; (Complex.I - 1) / 2, (1 + Complex.I) / 2] := by
  have hn : (‖rk2Root 4‖ : ℂ) ^ 2 = 2 := by
    rw [ofReal_norm_sq_eq_sum]; simp [rk2Root]; norm_num
  ext i j
  rw [rk2R₂, reflMat_apply, hn]
  fin_cases i <;> fin_cases j <;> simp [zetaT_four, rk2Root] <;> ring

/-- The entries of `rk2R₂ 3`, the reflection with root `(1, √2)` and eigenvalue `ω`. -/
theorem rk2R₂_three : rk2R₂ 3 =
    !![(2 + zetaT 3) / 3, (zetaT 3 - 1) * √2 / 3;
      (zetaT 3 - 1) * √2 / 3, (1 + 2 * zetaT 3) / 3] := by
  have hn : (‖rk2Root 3‖ : ℂ) ^ 2 = 3 := by
    rw [ofReal_norm_sq_eq_sum]; simp [rk2Root]
    linear_combination sq_coe_sqrt_two
  ext i j
  rw [rk2R₂, reflMat_apply, hn]
  fin_cases i <;> fin_cases j <;> simp [rk2Root] <;> ring_nf
  linear_combination (zetaT 3 - 1) / 3 * sq_coe_sqrt_two

/-- The inverse of `rk2R₁ 4 = diag(i, 1)`. -/
theorem rk2R₁_four_inv : (rk2R₁ 4)⁻¹ = !![-Complex.I, 0; 0, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [rk2R₁_eq, zetaT_four]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A matrix with entries in `K` is defined over `K` in the standard basis. -/
theorem isDefinedOver_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Subfield ℂ}
    {M : Matrix ι ι ℂ} (hM : ∀ i j, M i j ∈ K) : IsDefinedOver K (fun _ => 1) M := fun i j => by
  rw [inv_one, one_mul, mul_one]; exact hM i j

/-- The trace of the matrix of an element of `G` lies in the field of definition of `G`. -/
theorem trace_eucMatrix_mem_fieldOfDefinition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)}
    {g : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} (hg : g ∈ G) :
    (eucMatrix g).trace ∈ fieldOfDefinition G :=
  trace_linMap_eq_trace_eucMatrix g ▸ trace_mem_fieldOfDefinition hg

/-- Every matrix of `rk2Mats k` is the matrix of an element of the group it generates. -/
theorem exists_mem_closure_rk2Mats {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ rk2Mats k) :
    ∃ g ∈ Subgroup.closure {g | eucMatrix g ∈ rk2Mats k}, eucMatrix g = M := by
  have hM' := hM
  rw [rk2Mats_eq hk4 hk22] at hM'
  obtain ⟨g, -, rfl⟩ := hM'
  exact ⟨g, Subgroup.subset_closure hM, rfl⟩

/-- The group generated by `rk2Mats k`, `4 ≤ k ≤ 22`, is finite. -/
theorem finite_closure_rk2Mats {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    Finite (Subgroup.closure {g | eucMatrix g ∈ rk2Mats k}) := by
  have h := (isOfClass_spec (c := .rankTwo k) ⟨hk4, hk22⟩
    (isOfClass_stMats (c := .rankTwo k) (n := 2) ⟨hk4, hk22⟩ rfl)).1.1
  simpa only [stMats, matsTo_self] using h

/-- If `m ∣ n`, then `ζ_m` lies in `ℚ(ζₙ)`. -/
theorem zetaT_mem_closure_of_dvd {m n : ℕ} (hn : 0 < n) (h : m ∣ n) :
    zetaT m ∈ Subfield.closure {zetaT n} := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  exact zetaT_mul_pow m hk ▸ pow_mem (zetaT_mem_closure _) k

/-- `i` lies in `ℚ(ζ₈)`. -/
theorem zetaT_four_mem_closure_eight : zetaT 4 ∈ Subfield.closure {zetaT 8} :=
  zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)

/-- `ζ₁₂ = i³ ω`. -/
theorem zetaT_twelve : zetaT 12 = zetaT 4 ^ 3 * zetaT 3 := by
  have h4 := zetaT_mul_pow 4 (k := 3) (by norm_num)
  have h3 := zetaT_mul_pow 3 (k := 4) (by norm_num)
  norm_num at h4 h3
  rw [← h4, ← h3]
  linear_combination (-zetaT 12) * zetaT_pow_self 12

/-- `ζ₂₄ = ζ₈³ ω²`. -/
theorem zetaT_twentyFour : zetaT 24 = zetaT 8 ^ 3 * zetaT 3 ^ 2 := by
  have h8 := zetaT_mul_pow 8 (k := 3) (by norm_num)
  have h3 := zetaT_mul_pow 3 (k := 8) (by norm_num)
  norm_num at h8 h3
  rw [← h8, ← h3]
  linear_combination (-zetaT 24) * zetaT_pow_self 24

/-! ### `G₁₃` -/

/-- **The field of definition of `G₁₃` is `ℚ(ζ₈)`**, in the model of the classification. Its ring of
integers `ℤ[ζ₈]` is the ring of definition given in [LT, Table D.1], see `ringOfDefinition_g13`. -/
theorem fieldOfDefinition_g13 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 13) 2}) =
      Subfield.closure {zetaT 8} := by
  simp only [stMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ rk2Mats 13}
  have : Finite G := finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 8}
  have hI4 : zetaT 4 ∈ K := zetaT_four_mem_closure_eight
  have hI : Complex.I ∈ K := zetaT_four ▸ hI4
  have hoC : oC ∈ K := oC_eq_pow ▸ pow_mem (zetaT_mem_closure 8) 7
  have h1 : IsDefinedOver K (fun _ => 1) (rk2R₁ 4) :=
    isDefinedOver_reflMat (fun _ => one_ne_zero) hI4 (fun i => by fin_cases i <;> simp [stdVec])
      (fun i => by fin_cases i <;> simp [stdVec])
  have h2 : IsDefinedOver K (fun _ => 1) (rk2R₂ 4) :=
    isDefinedOver_reflMat (fun _ => one_ne_zero) hI4 (fun i => by fin_cases i <;> simp [rk2Root])
      (fun i => by fin_cases i <;> simp [rk2Root])
  have h1' : IsDefinedOver K (fun _ => 1) (rk2R₁ 4)⁻¹ := by
    rw [rk2R₁_four_inv]
    exact isDefinedOver_of_mem fun i j => by fin_cases i <;> fin_cases j <;> simp [hI]
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl
    · exact h1.mul hd h1
    · exact ((h1.mul hd h1).mul hd h2).smul hoC
    · exact (h1'.mul hd (((h1.mul hd h1).mul hd h2).smul hoC)).mul hd h1
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    obtain ⟨a, ha, hae⟩ := exists_mem_closure_rk2Mats (k := 13) (by norm_num) (by norm_num)
      (M := rk2R₁ 4 * rk2R₁ 4) (by simp [rk2Mats])
    obtain ⟨b, hb, hbe⟩ := exists_mem_closure_rk2Mats (k := 13) (by norm_num) (by norm_num)
      (M := oC • (rk2R₁ 4 * rk2R₁ 4 * rk2R₂ 4)) (by simp [rk2Mats])
    obtain ⟨c, hc, hce⟩ := exists_mem_closure_rk2Mats (k := 13) (by norm_num) (by norm_num)
      (M := (rk2R₁ 4)⁻¹ * (oC • (rk2R₁ 4 * rk2R₁ 4 * rk2R₂ 4)) * rk2R₁ 4) (by simp [rk2Mats])
    have hab := trace_eucMatrix_mem_fieldOfDefinition (mul_mem ha hb)
    have habc := trace_eucMatrix_mem_fieldOfDefinition (mul_mem (mul_mem ha hb) hc)
    rw [eucMatrix_mul, hae, hbe] at hab
    rw [eucMatrix_mul, eucMatrix_mul, hae, hbe, hce, rk2R₁_four_inv] at habc
    simp only [rk2R₁_eq, rk2R₂_four, zetaT_four] at hab habc
    simp [Matrix.trace_fin_two, Matrix.smul_of] at hab habc
    set F := fieldOfDefinition G
    have hIF : -Complex.I ∈ F := by
      convert habc using 1
      linear_combination
        (-(Complex.I ^ 4 / 4 + Complex.I ^ 3 - Complex.I ^ 2 / 2 + Complex.I + 1 / 4)) * oC_sq +
        (Complex.I ^ 3 / 4 + Complex.I ^ 2 - 3 * Complex.I / 4) * Complex.I_sq
    have hI : 1 + Complex.I ∈ F := add_mem (one_mem F) (by simpa using neg_mem hIF)
    have hx : oC * (1 + Complex.I) ∈ F := by convert hab using 1; ring
    have hI0 : (1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have hoCF : oC ∈ F := by
      rw [show oC = oC * (1 + Complex.I) / (1 + Complex.I) by field_simp]
      exact div_mem hx hI
    rw [eq_inv_of_mul_eq_one_left zetaT_eight_mul_oC]
    exact inv_mem hoCF

/-! ### `G₁₁` and `G₁₅` -/

/-- **The field of definition of `G₁₁` is `ℚ(ζ₂₄)`**, in the model of the classification. Its ring
of integers `ℤ[ζ₈, ω]` is the ring of definition given in [LT, Table D.1], see
`ringOfDefinition_g11`. -/
theorem fieldOfDefinition_g11 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 11) 2}) =
      Subfield.closure {zetaT 24} := by
  simp only [stMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ rk2Mats 11}
  have : Finite G := finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 24}
  have hI4 : zetaT 4 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hI : Complex.I ∈ K := zetaT_four ▸ hI4
  have hω : zetaT 3 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hoC : oC ∈ K :=
    oC_eq_pow ▸ pow_mem (zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)) 7
  have h1 : IsDefinedOver K (fun _ => 1) (rk2R₁ 4) :=
    isDefinedOver_reflMat (fun _ => one_ne_zero) hI4 (fun i => by fin_cases i <;> simp [stdVec])
      (fun i => by fin_cases i <;> simp [stdVec])
  have h2 : IsDefinedOver K (fun _ => 1) (rk2R₂ 4) :=
    isDefinedOver_reflMat (fun _ => one_ne_zero) hI4 (fun i => by fin_cases i <;> simp [rk2Root])
      (fun i => by fin_cases i <;> simp [rk2Root])
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl
    · exact (h1.mul hd h2).smul (mul_mem hI (pow_mem hω 2))
    · exact ((h1.mul hd h1).mul hd h2).smul hoC
    · exact h1
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    obtain ⟨a, ha, hae⟩ := exists_mem_closure_rk2Mats (k := 11) (by norm_num) (by norm_num)
      (M := (Complex.I * zetaT 3 ^ 2) • (rk2R₁ 4 * rk2R₂ 4)) (by simp [rk2Mats])
    obtain ⟨b, hb, hbe⟩ := exists_mem_closure_rk2Mats (k := 11) (by norm_num) (by norm_num)
      (M := oC • (rk2R₁ 4 * rk2R₁ 4 * rk2R₂ 4)) (by simp [rk2Mats])
    obtain ⟨c, hc, hce⟩ := exists_mem_closure_rk2Mats (k := 11) (by norm_num) (by norm_num)
      (M := rk2R₁ 4) (by simp [rk2Mats])
    have ha' := trace_eucMatrix_mem_fieldOfDefinition ha
    have hc' := trace_eucMatrix_mem_fieldOfDefinition hc
    have hbc := trace_eucMatrix_mem_fieldOfDefinition (mul_mem hb hc)
    rw [hae] at ha'
    rw [hce] at hc'
    rw [eucMatrix_mul, hbe, hce] at hbc
    simp only [rk2R₁_eq, rk2R₂_four, zetaT_four] at ha' hc' hbc
    simp [Matrix.trace_fin_two, Matrix.smul_of] at ha' hc' hbc
    set F := fieldOfDefinition G
    have hω2 : -zetaT 3 ^ 2 ∈ F := by
      convert ha' using 1
      linear_combination (-(Complex.I * zetaT 3 ^ 2 / 2 + zetaT 3 ^ 2)) * Complex.I_sq
    have hωF : zetaT 3 ∈ F := by
      rw [show zetaT 3 = -1 + -zetaT 3 ^ 2 by linear_combination zetaT_three_rel]
      exact add_mem (neg_mem (one_mem F)) hω2
    have hoCF : oC ∈ F := by
      convert hbc using 1
      linear_combination (oC / 2) * Complex.I_sq
    rw [zetaT_twentyFour, eq_inv_of_mul_eq_one_left zetaT_eight_mul_oC]
    exact mul_mem (pow_mem (inv_mem hoCF) 3) (pow_mem hωF 2)

/-- **The field of definition of `G₁₅` is `ℚ(ζ₂₄)`**, in the model of the classification. Its ring
of integers `ℤ[ζ₈, ω]` is the ring of definition given in [LT, Table D.1], see
`ringOfDefinition_g15`. -/
theorem fieldOfDefinition_g15 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 15) 2}) =
      Subfield.closure {zetaT 24} := by
  simp only [stMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ rk2Mats 15}
  have : Finite G := finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 24}
  have hI4 : zetaT 4 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hI : Complex.I ∈ K := zetaT_four ▸ hI4
  have hω : zetaT 3 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hoC : oC ∈ K :=
    oC_eq_pow ▸ pow_mem (zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)) 7
  have h1 : IsDefinedOver K (fun _ => 1) (rk2R₁ 4) :=
    isDefinedOver_reflMat (fun _ => one_ne_zero) hI4 (fun i => by fin_cases i <;> simp [stdVec])
      (fun i => by fin_cases i <;> simp [stdVec])
  have h2 : IsDefinedOver K (fun _ => 1) (rk2R₂ 4) :=
    isDefinedOver_reflMat (fun _ => one_ne_zero) hI4 (fun i => by fin_cases i <;> simp [rk2Root])
      (fun i => by fin_cases i <;> simp [rk2Root])
  have hd : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ≠ 0 := fun _ => one_ne_zero
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl
    · exact h1.mul hd h1
    · exact (h1.mul hd h2).smul (mul_mem hI (pow_mem hω 2))
    · exact ((h1.mul hd h1).mul hd h2).smul hoC
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    obtain ⟨a, ha, hae⟩ := exists_mem_closure_rk2Mats (k := 15) (by norm_num) (by norm_num)
      (M := rk2R₁ 4 * rk2R₁ 4) (by simp [rk2Mats])
    obtain ⟨b, hb, hbe⟩ := exists_mem_closure_rk2Mats (k := 15) (by norm_num) (by norm_num)
      (M := (Complex.I * zetaT 3 ^ 2) • (rk2R₁ 4 * rk2R₂ 4)) (by simp [rk2Mats])
    obtain ⟨c, hc, hce⟩ := exists_mem_closure_rk2Mats (k := 15) (by norm_num) (by norm_num)
      (M := oC • (rk2R₁ 4 * rk2R₁ 4 * rk2R₂ 4)) (by simp [rk2Mats])
    have hb' := trace_eucMatrix_mem_fieldOfDefinition hb
    have hab := trace_eucMatrix_mem_fieldOfDefinition (mul_mem ha hb)
    have hac := trace_eucMatrix_mem_fieldOfDefinition (mul_mem ha hc)
    rw [hbe] at hb'
    rw [eucMatrix_mul, hae, hbe] at hab
    rw [eucMatrix_mul, hae, hce] at hac
    simp only [rk2R₁_eq, rk2R₂_four, zetaT_four] at hb' hab hac
    simp [Matrix.trace_fin_two, Matrix.smul_of] at hb' hab hac
    set F := fieldOfDefinition G
    have hω2 : -zetaT 3 ^ 2 ∈ F := by
      convert hb' using 1
      linear_combination (-(Complex.I * zetaT 3 ^ 2 / 2 + zetaT 3 ^ 2)) * Complex.I_sq
    have hωF : zetaT 3 ∈ F := by
      rw [show zetaT 3 = -1 + -zetaT 3 ^ 2 by linear_combination zetaT_three_rel]
      exact add_mem (neg_mem (one_mem F)) hω2
    have hIω : Complex.I * zetaT 3 ^ 2 ∈ F := by
      convert hab using 1
      linear_combination (Complex.I * zetaT 3 ^ 2 / 2) * Complex.I_sq
    have hIF : Complex.I ∈ F := by
      rw [show Complex.I = Complex.I * zetaT 3 ^ 2 * zetaT 3 by
        linear_combination (-Complex.I) * zetaT_pow_self 3]
      exact mul_mem hIω hωF
    have hx : oC * (1 + Complex.I) ∈ F := by convert hac using 1; ring
    have hI0 : (1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have hoCF : oC ∈ F := by
      rw [show oC = oC * (1 + Complex.I) / (1 + Complex.I) by field_simp]
      exact div_mem hx (add_mem (one_mem F) hIF)
    rw [zetaT_twentyFour, eq_inv_of_mul_eq_one_left zetaT_eight_mul_oC]
    exact mul_mem (pow_mem (inv_mem hoCF) 3) (pow_mem hωF 2)

/-! ### `G₇` -/

/-- **The field of definition of `G₇` is `ℚ(ζ₁₂)`**, in the model of the classification. Its ring of
integers `ℤ[i, ω]` is the ring of definition given in [LT, Table D.1], see `ringOfDefinition_g7`. -/
theorem fieldOfDefinition_g7 :
    fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 7) 2}) =
      Subfield.closure {zetaT 12} := by
  simp only [stMats, matsTo_self]
  set G := Subgroup.closure {g | eucMatrix g ∈ rk2Mats 7}
  have : Finite G := finite_closure_rk2Mats (by norm_num) (by norm_num)
  set K := Subfield.closure {zetaT 12}
  have hI4 : zetaT 4 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hI : Complex.I ∈ K := zetaT_four ▸ hI4
  have hω : zetaT 3 ∈ K := zetaT_mem_closure_of_dvd (by norm_num) (by norm_num)
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hss : ((√2 : ℝ) : ℂ) * √2 = 2 := by rw [← sq, sq_coe_sqrt_two]
  set d : Fin 2 → ℂ := ![1, √2]
  have hd : ∀ i, d i ≠ 0 := fun i => by fin_cases i <;> simp [d, hs0]
  have h1 : IsDefinedOver K d (rk2R₁ 3) :=
    isDefinedOver_reflMat hd hω (fun i => by fin_cases i <;> simp [stdVec, d])
      (fun i => by fin_cases i <;> simp [stdVec, d])
  have h2 : IsDefinedOver K d (rk2R₂ 3) :=
    isDefinedOver_reflMat hd hω (fun i => by fin_cases i <;> simp [rk2Root, d, hs0])
      (fun i => by fin_cases i <;> simp [rk2Root, d, hss])
  have hq : IsDefinedOver K d rk2Q := by
    rw [rk2Q, ← reflMat_smul _ hs0]
    exact isDefinedOver_reflMat hd hω (fun i => by fin_cases i <;> simp [stdVec, d, hs0])
      (fun i => by fin_cases i <;> simp [stdVec, d, hss])
  refine le_antisymm (fieldOfDefinition_closure_le hd ?_) ?_
  · intro M hM
    simp only [rk2Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl
    · exact (h1.mul hd (h2.pow hd 2)).smul hI
    · exact h1
    · exact hq
  · refine Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    obtain ⟨a, ha, hae⟩ := exists_mem_closure_rk2Mats (k := 7) (by norm_num) (by norm_num)
      (M := Complex.I • (rk2R₁ 3 * rk2R₂ 3 ^ 2)) (by simp [rk2Mats])
    obtain ⟨b, hb, hbe⟩ := exists_mem_closure_rk2Mats (k := 7) (by norm_num) (by norm_num)
      (M := rk2R₁ 3) (by simp [rk2Mats])
    have hb' := trace_eucMatrix_mem_fieldOfDefinition hb
    have hab := trace_eucMatrix_mem_fieldOfDefinition (mul_mem ha hb)
    rw [hbe] at hb'
    rw [eucMatrix_mul, hae, hbe] at hab
    simp only [rk2R₁_eq, rk2R₂_three, pow_two] at hb' hab
    simp [Matrix.trace_fin_two, Matrix.smul_of] at hb' hab
    set F := fieldOfDefinition G
    have hωF : zetaT 3 ∈ F := by
      rw [show zetaT 3 = zetaT 3 + 1 - 1 by ring]
      exact sub_mem hb' (one_mem F)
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

end ComplexReflectionGroup
