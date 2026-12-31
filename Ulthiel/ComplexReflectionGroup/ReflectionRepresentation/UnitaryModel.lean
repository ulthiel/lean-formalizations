/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.FieldOfDefinition
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Unitary models

A group `G` of unitary transformations of `V` has a *unitary model* over a subfield `K` of `ℂ` if
some orthonormal basis of `V` gives every element of `G` a matrix with entries in `K`
(`ComplexReflectionGroup.HasUnitaryModel`). A unitary reflection group has a model over its field
of definition [LT, Corollary 1.40]. Over this field, a hermitian form need not have an orthonormal
basis [LT, p. 20], so the model need not be unitary. This file describes the obstruction by the
invariant hermitian form:

* the field of definition is closed under complex conjugation
  (`ComplexReflectionGroup.star_mem_fieldOfDefinition`);
* a finite group with a model over a field `K` closed under complex conjugation has a positive
  definite invariant hermitian form with values in `K`
  (`ComplexReflectionGroup.exists_posDef_invariant`), which generalizes the existence statement
  of [Fei74, Section 3]; in particular, so has a finite unitary reflection group over its field of
  definition (`ComplexReflectionGroup.exists_basis_posDef_invariant_mem_fieldOfDefinition`);
* for an irreducible group, every invariant form is a multiple of the inner product
  (`ComplexReflectionGroup.exists_eq_smul_gram`), and two positive definite invariant forms with
  values in `K` differ by a positive real factor in `K`
  (`ComplexReflectionGroup.exists_pos_mem_eq_smul_of_posDef`), which generalizes the uniqueness
  statement of [Neb99, Section 2];
* a finite irreducible group has a unitary model over `K` if and only if a positive multiple of
  the invariant form is isometric over `K` to the standard form
  (`ComplexReflectionGroup.hasUnitaryModel_iff`).

A form is given by its matrix `H` in a basis `b`. It is invariant if `Mᴴ * H * M = H` for the
matrix `M` of every element of `G` in `b`. The proofs are our own. The invariant form is the sum of
`Mᴴ * M` over `G`, and its uniqueness follows from Schur's lemma. For the criterion, let `B` be an
orthonormal basis in which `G` has matrices over `K`. The average of `g e g⁻¹` over `G`, for a map
`e` whose matrix from `B` to `b` has entries in `K` and whose trace is nonzero, is a nonzero
multiple `s` of the identity. So the vectors `s B j` have coordinates in `K` with respect to `b`,
and their Gram matrix is a positive multiple of the identity.

## References

* [Fei74] W. Feit, *On integral representations of finite groups*, Proc. London Math. Soc. (3)
  29 (1974), 633–683.
* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
* [Neb99] G. Nebe, *The root lattices of the complex reflection groups*, J. Group Theory 2
  (1999), 15–38.
-/

@[expose] public section

open Module End UnitaryGroup Matrix
open scoped ComplexOrder

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Gram matrices -/

omit [DecidableEq ι] in
/-- The Gram matrix of the vectors `∑ i, P i j • b i` is `Pᴴ * gram b * P`. -/
theorem gram_sum_smul (b : ι → V) (P : Matrix ι ι ℂ) :
    gram ℂ (fun j => ∑ i, P i j • b i) = Pᴴ * gram ℂ b * P := by
  ext i j
  simp only [gram_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
    RCLike.star_def]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq ι] in
/-- The image of a basis vector, expanded in a second basis. -/
theorem apply_basis_eq_sum_toMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (b₁ : Basis κ ℂ V)
    (b : Basis ι ℂ V) (f : End ℂ V) (j : κ) :
    f (b₁ j) = ∑ i, LinearMap.toMatrix b₁ b f i j • b i := by
  simp_rw [LinearMap.toMatrix_apply]
  exact (b.sum_repr _).symm

omit [DecidableEq ι] in
/-- Expanding `∑ j, X j l • u j` for `u j = ∑ i, P i j • b i`. -/
theorem sum_smul_sum_smul (b : ι → V) (P X : Matrix ι ι ℂ) (l : ι) :
    ∑ j, X j l • ∑ i, P i j • b i = ∑ i, (P * X) i l • b i := by
  simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- The Gram matrix of a basis is invariant under every unitary transformation: if `M` is the
matrix of `g` in `b`, then `Mᴴ * gram b * M = gram b`. -/
theorem conjTranspose_toMatrix_mul_gram_mul (b : Basis ι ℂ V) (g : V ≃ₗᵢ[ℂ] V) :
    (LinearMap.toMatrix b b (linMap g))ᴴ * gram ℂ b * LinearMap.toMatrix b b (linMap g) =
      gram ℂ b := by
  rw [← gram_sum_smul]
  have : (fun j => ∑ i, LinearMap.toMatrix b b (linMap g) i j • b i) = fun j => g (b j) :=
    funext fun j => (apply_basis_eq_sum_toMatrix b b (linMap g) j).symm
  rw [this]
  ext i j
  simp [gram_apply]

/-! ### Matrices with entries in a subfield -/

/-- If `P` has its entries in `K`, so has `P⁻¹`. -/
theorem inv_apply_mem {K : Subfield ℂ} {P : Matrix ι ι ℂ} (hP : ∀ i j, P i j ∈ K) (i j : ι) :
    P⁻¹ i j ∈ K := by
  set P₀ : Matrix ι ι K := fun i j => ⟨P i j, hP i j⟩
  have hP₀ : P = K.subtype.mapMatrix P₀ := by ext; rfl
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hP₀,
    ← RingHom.map_det, ← RingHom.map_adjugate]
  exact mul_mem (inv_mem (SetLike.coe_mem _)) (SetLike.coe_mem _)

omit [DecidableEq ι] in
/-- If `A` and `B` have their entries in `K`, so has `A * B`. -/
theorem mul_apply_mem {K : Subfield ℂ} {A B : Matrix ι ι ℂ} (hA : ∀ i j, A i j ∈ K)
    (hB : ∀ i j, B i j ∈ K) (i j : ι) : (A * B) i j ∈ K := by
  rw [Matrix.mul_apply]
  exact Subfield.sum_mem _ fun k _ => mul_mem (hA i k) (hB k j)

/-! ### The field of definition is closed under complex conjugation -/

section FieldOfDefinition

variable [FiniteDimensional ℂ V]

/-- The complex conjugate of the trace of a unitary transformation `g` is the trace of `g⁻¹`. -/
theorem star_trace_linMap (g : V ≃ₗᵢ[ℂ] V) :
    star (LinearMap.trace ℂ V (linMap g)) = LinearMap.trace ℂ V (linMap g⁻¹) := by
  set b := stdOrthonormalBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, LinearMap.trace_eq_matrix_trace ℂ b.toBasis,
    Matrix.trace, Matrix.trace, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, linMap_apply]
  rw [← inner_conj_symm, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  conv_lhs => rw [← LinearIsometryEquiv.inner_map_map g⁻¹]
  simp

/-- The field of definition of a group of unitary transformations is closed under complex
conjugation. -/
theorem star_mem_fieldOfDefinition {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {x : ℂ}
    (hx : x ∈ fieldOfDefinition G) : star x ∈ fieldOfDefinition G := by
  have : fieldOfDefinition G ≤ (fieldOfDefinition G).comap (starRingEnd ℂ) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Subfield.mem_comap, starRingEnd_apply]
    change star (LinearMap.trace ℂ V (linMap (g : V ≃ₗᵢ[ℂ] V))) ∈ _
    rw [star_trace_linMap]
    exact trace_mem_fieldOfDefinition (inv_mem g.2)
  exact this hx

omit [FiniteDimensional ℂ V] in
/-- A field over which `G` can be written by matrices contains the field of definition of
`G`. -/
theorem fieldOfDefinition_le {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (b : Basis ι ℂ V) {K : Subfield ℂ}
    (hb : ∀ g ∈ G, ∀ i j, LinearMap.toMatrix b b (linMap g) i j ∈ K) :
    fieldOfDefinition G ≤ K := by
  refine Subfield.closure_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  change LinearMap.trace ℂ V (linMap (g : V ≃ₗᵢ[ℂ] V)) ∈ K
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  exact Subfield.sum_mem _ fun i _ => hb g g.2 i i

end FieldOfDefinition

/-! ### Invariant hermitian forms -/

/-- **Invariant hermitian forms with values in a field.** Let `G` be a finite group of unitary
transformations and `b` a basis of `V` in which every element of `G` has its matrix entries in a
field `K` closed under complex conjugation. Then there is a positive definite matrix `H` with
entries in `K` such that `Mᴴ * H * M = H` for the matrix `M` of every element of `G`.
Generalizes the existence statement of [Fei74, Section 3]. -/
theorem exists_posDef_invariant {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] (b : Basis ι ℂ V)
    {K : Subfield ℂ} (hK : ∀ x ∈ K, star x ∈ K)
    (hb : ∀ g ∈ G, ∀ i j, LinearMap.toMatrix b b (linMap g) i j ∈ K) :
    ∃ H : Matrix ι ι ℂ, H.PosDef ∧ (∀ i j, H i j ∈ K) ∧ ∀ g ∈ G,
      (LinearMap.toMatrix b b (linMap g))ᴴ * H * LinearMap.toMatrix b b (linMap g) = H := by
  classical
  have := Fintype.ofFinite G
  set M : G → Matrix ι ι ℂ := fun g => LinearMap.toMatrix b b (linMap (g : V ≃ₗᵢ[ℂ] V))
  have hM : ∀ g h : G, M (g * h) = M g * M h := fun g h => LinearMap.toMatrix_mul b _ _
  have hM1 : M 1 = 1 := LinearMap.toMatrix_one b
  refine ⟨∑ g, (M g)ᴴ * M g, ?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), hM1, conjTranspose_one, mul_one]
    exact PosDef.one.add_posSemidef
      (posSemidef_sum _ fun g _ => posSemidef_conjTranspose_mul_self _)
  · intro i j
    rw [Matrix.sum_apply]
    refine Subfield.sum_mem _ fun g _ => mul_apply_mem (fun k l => ?_) (fun k l => hb g g.2 k l) i j
    exact hK _ (hb g g.2 l k)
  · intro h hh
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight ⟨h, hh⟩) _ _ fun g => ?_
    change _ = (M (g * ⟨h, hh⟩))ᴴ * M (g * ⟨h, hh⟩)
    rw [hM, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl

/-- **The invariant form of a reflection group over its field of definition.** A finite unitary
reflection group `G` has a basis in which every element of `G` has its matrix entries in the
field of definition of `G`, together with a positive definite matrix with entries in this field
which is invariant under these matrices. Combines [LT, Corollary 1.40] with the existence
statement of [Fei74, Section 3]. -/
theorem exists_basis_posDef_invariant_mem_fieldOfDefinition [FiniteDimensional ℂ V]
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsUnitaryReflectionGroup G) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
      (∀ g ∈ G, ∀ i j, LinearMap.toMatrix b b (linMap g) i j ∈ fieldOfDefinition G) ∧
      ∃ H : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ, H.PosDef ∧
        (∀ i j, H i j ∈ fieldOfDefinition G) ∧ ∀ g ∈ G,
          (LinearMap.toMatrix b b (linMap g))ᴴ * H * LinearMap.toMatrix b b (linMap g) = H := by
  have := hG.1
  obtain ⟨b, hb⟩ := exists_basis_toMatrix_mem_fieldOfDefinition hG.2
  exact ⟨b, hb, exists_posDef_invariant b (fun _ => star_mem_fieldOfDefinition) hb⟩

section Uniqueness

variable [FiniteDimensional ℂ V] [Nontrivial V]

/-- **Invariant forms of an irreducible group are multiples of the inner product.** Let `G` be a
group of unitary transformations acting irreducibly on `V`, `b` a basis of `V`, and `H` a matrix
with `Mᴴ * H * M = H` for the matrix `M` of every element of `G` in `b`. Then `H` is a multiple of
the Gram matrix of `b`. -/
theorem exists_eq_smul_gram {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (b : Basis ι ℂ V) {H : Matrix ι ι ℂ}
    (hH : ∀ g ∈ G,
      (LinearMap.toMatrix b b (linMap g))ᴴ * H * LinearMap.toMatrix b b (linMap g) = H) :
    ∃ c : ℂ, H = c • gram ℂ b := by
  set A := gram ℂ b
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (posDef_gram_of_linearIndependent b.linearIndependent).isUnit
  have hcomm : ∀ g ∈ G, LinearMap.toMatrix b b (linMap g) * (A⁻¹ * H) =
      A⁻¹ * H * LinearMap.toMatrix b b (linMap g) := by
    intro g hg
    set M := LinearMap.toMatrix b b (linMap g)
    set N := LinearMap.toMatrix b b (linMap g⁻¹)
    have hMN : M * N = 1 := by
      have : linMap g * linMap g⁻¹ = 1 := by ext v; simp
      rw [← LinearMap.toMatrix_mul, this, LinearMap.toMatrix_one]
    have key : ∀ X : Matrix ι ι ℂ, Mᴴ * X * M = X → X * M = Nᴴ * X := fun X hX =>
      calc X * M = (M * N)ᴴ * X * M := by rw [hMN, conjTranspose_one, one_mul]
        _ = Nᴴ * (Mᴴ * X * M) := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Nᴴ * X := by rw [hX]
    have h1 := key A (conjTranspose_toMatrix_mul_gram_mul b g)
    have h2 := key H (hH g hg)
    calc M * (A⁻¹ * H) = A⁻¹ * (A * M) * (A⁻¹ * H) := by
          simp only [Matrix.mul_assoc]
          rw [nonsing_inv_mul_cancel_left A _ hAdet]
      _ = A⁻¹ * H * M := by
          rw [h1]
          simp only [Matrix.mul_assoc]
          rw [mul_nonsing_inv_cancel_left A _ hAdet, ← h2]
  set f := Matrix.toLin b b (A⁻¹ * H)
  have hf : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), Commute f g := by
    rintro _ ⟨g, hg, rfl⟩
    apply (LinearMap.toMatrix b b).injective
    change LinearMap.toMatrix b b (f * linMap g) = LinearMap.toMatrix b b (linMap g * f)
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_toLin]
    exact (hcomm g hg).symm
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isIrreducible hG hf
  have hT : A⁻¹ * H = c • 1 := by
    have hf' : f = c • 1 := LinearMap.ext fun v => by simp [hc]
    rw [← LinearMap.toMatrix_toLin b b (A⁻¹ * H)]
    change LinearMap.toMatrix b b f = _
    rw [hf', map_smul, LinearMap.toMatrix_one]
  refine ⟨c, ?_⟩
  calc H = A * (A⁻¹ * H) := (mul_nonsing_inv_cancel_left A H hAdet).symm
    _ = c • A := by rw [hT, Matrix.mul_smul, Matrix.mul_one]

/-- **Positive definite invariant forms are positive multiples of the inner product.** In the
situation of `exists_eq_smul_gram`, if `H` is positive definite, then `H = c • gram b` for a real
number `c > 0`. -/
theorem exists_pos_eq_smul_gram {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (b : Basis ι ℂ V) {H : Matrix ι ι ℂ}
    (hHpos : H.PosDef) (hH : ∀ g ∈ G,
      (LinearMap.toMatrix b b (linMap g))ᴴ * H * LinearMap.toMatrix b b (linMap g) = H) :
    ∃ c : ℝ, 0 < c ∧ H = (c : ℂ) • gram ℂ b := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_gram hG b hH
  obtain ⟨i⟩ := b.index_nonempty
  have h1 := hHpos.diag_pos (i := i)
  have h2 := (posDef_gram_of_linearIndependent (𝕜 := ℂ) b.linearIndependent).diag_pos (i := i)
  rw [Matrix.smul_apply, smul_eq_mul] at h1
  rw [Complex.lt_def] at h1 h2
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im] at h1 h2
  rw [← h2.2] at h1
  simp only [mul_zero, sub_zero, zero_add] at h1
  have him : c.im = 0 := by
    rcases mul_eq_zero.mp h1.2.symm with h | h
    · exact h
    · exact absurd h h2.1.ne'
  refine ⟨c.re, (pos_iff_pos_of_mul_pos h1.1).mpr h2.1, ?_⟩
  congr 1
  exact Complex.ext rfl (by simp [him])

/-- **Uniqueness of the invariant form.** Let `G` act irreducibly on `V`, and let `H` and `H'` be
positive definite matrices with entries in a field `K`, both invariant under the matrices of `G`
in a basis `b`. Then `H' = c • H` for a real number `c > 0` in `K`. Generalizes the uniqueness
statement of [Neb99, Section 2]. -/
theorem exists_pos_mem_eq_smul_of_posDef {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (b : Basis ι ℂ V) {K : Subfield ℂ}
    {H H' : Matrix ι ι ℂ} (hHpos : H.PosDef) (hH'pos : H'.PosDef)
    (hH : ∀ g ∈ G,
      (LinearMap.toMatrix b b (linMap g))ᴴ * H * LinearMap.toMatrix b b (linMap g) = H)
    (hH' : ∀ g ∈ G,
      (LinearMap.toMatrix b b (linMap g))ᴴ * H' * LinearMap.toMatrix b b (linMap g) = H')
    (hK : ∀ i j, H i j ∈ K) (hK' : ∀ i j, H' i j ∈ K) :
    ∃ c : ℝ, 0 < c ∧ (c : ℂ) ∈ K ∧ H' = (c : ℂ) • H := by
  obtain ⟨a, ha, hHa⟩ := exists_pos_eq_smul_gram hG b hHpos hH
  obtain ⟨a', ha', hHa'⟩ := exists_pos_eq_smul_gram hG b hH'pos hH'
  have hc : H' = ((a' / a : ℝ) : ℂ) • H := by
    rw [hHa, hHa', smul_smul]
    congr 1
    push_cast
    field_simp
  refine ⟨a' / a, div_pos ha' ha, ?_, hc⟩
  obtain ⟨i⟩ := b.index_nonempty
  have : ((a' / a : ℝ) : ℂ) = H' i i / H i i := by
    rw [hc, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hHpos.diag_pos.ne']
  rw [this]
  exact div_mem (hK' i i) (hK i i)

end Uniqueness

/-! ### Unitary models -/

/-- A group `G` of unitary transformations has a *unitary model* over a field `K` if some
orthonormal basis of `V` gives every element of `G` a matrix with entries in `K`. The basis is
indexed by `Fin (finrank ℂ V)`; `hasUnitaryModel_iff_exists` allows any index type. -/
def HasUnitaryModel (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (K : Subfield ℂ) : Prop :=
  ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V, ∀ g ∈ G, ∀ i j,
    LinearMap.toMatrix b.toBasis b.toBasis (linMap g) i j ∈ K

/-- A unitary model over `K` is one over every larger field. -/
theorem HasUnitaryModel.mono {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {K L : Subfield ℂ}
    (h : HasUnitaryModel G K) (hKL : K ≤ L) : HasUnitaryModel G L := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun g hg i j => hKL (hb g hg i j)⟩

omit [DecidableEq ι] in
/-- Reindexing a basis keeps the matrix entries of a map in `K`. -/
theorem toMatrix_reindex_mem {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (B : Basis κ ℂ V) (e : κ ≃ κ') {K : Subfield ℂ} {f : End ℂ V}
    (h : ∀ i j, LinearMap.toMatrix B B f i j ∈ K) (i j : κ') :
    LinearMap.toMatrix (B.reindex e) (B.reindex e) f i j ∈ K := by
  rw [LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
    ← LinearMap.toMatrix_apply]
  exact h _ _

/-- A unitary model can be indexed by the index type of any basis of `V`. -/
theorem hasUnitaryModel_iff_exists [FiniteDimensional ℂ V] (b : Basis ι ℂ V)
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {K : Subfield ℂ} :
    HasUnitaryModel G K ↔ ∃ B : OrthonormalBasis ι ℂ V, ∀ g ∈ G, ∀ i j,
      LinearMap.toMatrix B.toBasis B.toBasis (linMap g) i j ∈ K := by
  have e : ι ≃ Fin (finrank ℂ V) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B.reindex e.symm, fun g hg i j => ?_⟩
    rw [OrthonormalBasis.reindex_toBasis]
    exact toMatrix_reindex_mem _ _ (hB g hg) i j
  · rintro ⟨B, hB⟩
    refine ⟨B.reindex e, fun g hg i j => ?_⟩
    rw [OrthonormalBasis.reindex_toBasis]
    exact toMatrix_reindex_mem _ _ (hB g hg) i j

section Criterion

variable [FiniteDimensional ℂ V] [Nontrivial V]

/-- The sufficient condition of `hasUnitaryModel_iff`: if `Pᴴ * H * P = c • 1` for an invertible
matrix `P` with entries in `K` and a real number `c > 0`, then `G` has a unitary model over
`K`. -/
theorem hasUnitaryModel_of_conjTranspose_mul_mul_eq {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (b : Basis ι ℂ V) {K : Subfield ℂ}
    (hb : ∀ g ∈ G, ∀ i j, LinearMap.toMatrix b b (linMap g) i j ∈ K) {H : Matrix ι ι ℂ}
    (hHpos : H.PosDef) (hH : ∀ g ∈ G,
      (LinearMap.toMatrix b b (linMap g))ᴴ * H * LinearMap.toMatrix b b (linMap g) = H)
    {P : Matrix ι ι ℂ} (hPK : ∀ i j, P i j ∈ K) (hP : IsUnit P.det) {c : ℝ} (hc : 0 < c)
    (hPHP : Pᴴ * H * P = (c : ℂ) • 1) : HasUnitaryModel G K := by
  obtain ⟨a, ha, hHa⟩ := exists_pos_eq_smul_gram hG b hHpos hH
  set u : ι → V := fun j => ∑ i, P i j • b i with hu
  have hgu : gram ℂ u = ((c / a : ℝ) : ℂ) • 1 := by
    rw [hu, gram_sum_smul]
    rw [hHa, Matrix.mul_smul, Matrix.smul_mul] at hPHP
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    calc Pᴴ * gram ℂ b * P = (a : ℂ)⁻¹ • ((a : ℂ) • (Pᴴ * gram ℂ b * P)) := by
          rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
      _ = _ := by
          rw [hPHP, smul_smul]
          congr 1
          push_cast
          field_simp
  set r : ℝ := (Real.sqrt (c / a))⁻¹
  have hr : r * (r * (c / a)) = 1 := by
    have hca : 0 < c / a := div_pos hc ha
    simp only [r, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hca.le]
    exact inv_mul_cancel₀ hca.ne'
  set w : ι → V := fun j => (r : ℂ) • u j with hw_def
  have hw : Orthonormal ℂ w := by
    rw [← gram_eq_one_iff_orthonormal]
    ext i j
    have h := congrFun (congrFun hgu i) j
    rw [gram_apply] at h ⊢
    rw [hw_def, inner_smul_left, inner_smul_right, h, Complex.conj_ofReal, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, mul_one]
      exact_mod_cast hr
    · simp [Matrix.one_apply_ne hij]
  have hcard : Fintype.card ι = finrank ℂ V := (finrank_eq_card_basis b).symm
  set bw := basisOfLinearIndependentOfCardEqFinrank' w hw.linearIndependent hcard
  have hbw : ⇑bw = w := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  rw [hasUnitaryModel_iff_exists b]
  refine ⟨bw.toOrthonormalBasis (by rw [hbw]; exact hw), fun g hg i j => ?_⟩
  rw [Basis.toBasis_toOrthonormalBasis]
  set M := LinearMap.toMatrix b b (linMap g)
  set X := P⁻¹ * M * P
  have hgw : g (w j) = ∑ k, X k j • bw k := by
    have h1 : g (u j) = ∑ i, (M * P) i j • b i := by
      rw [hu, map_sum]
      simp_rw [map_smul]
      rw [← sum_smul_sum_smul b M P j]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (P i j • ·) (apply_basis_eq_sum_toMatrix b b (linMap g) i)
    have h3 : P * X = M * P := by
      simp only [X, ← Matrix.mul_assoc]
      rw [mul_nonsing_inv P hP, Matrix.one_mul]
    calc g (w j) = (r : ℂ) • g (u j) := map_smul _ _ _
      _ = (r : ℂ) • ∑ k, X k j • u k := by rw [h1, sum_smul_sum_smul b P X j, h3]
      _ = ∑ k, X k j • bw k := by
          rw [Finset.smul_sum, hbw]
          exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  rw [LinearMap.toMatrix_apply, hbw, linMap_apply, hgw, bw.repr_sum_self]
  exact mul_apply_mem (mul_apply_mem (inv_apply_mem hPK) (hb g hg)) hPK i j

/-- The necessary condition of `hasUnitaryModel_iff`: if `G` has a unitary model over `K`, then
`Pᴴ * H * P = c • 1` for an invertible matrix `P` with entries in `K` and a real number
`c > 0`. -/
theorem exists_conjTranspose_mul_mul_eq_of_hasUnitaryModel {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    [Finite G] (hG : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (b : Basis ι ℂ V)
    {K : Subfield ℂ} (hb : ∀ g ∈ G, ∀ i j, LinearMap.toMatrix b b (linMap g) i j ∈ K)
    {H : Matrix ι ι ℂ} (hHpos : H.PosDef) (hH : ∀ g ∈ G,
      (LinearMap.toMatrix b b (linMap g))ᴴ * H * LinearMap.toMatrix b b (linMap g) = H)
    (hU : HasUnitaryModel G K) :
    ∃ P : Matrix ι ι ℂ, (∀ i j, P i j ∈ K) ∧ IsUnit P.det ∧
      ∃ c : ℝ, 0 < c ∧ Pᴴ * H * P = (c : ℂ) • 1 := by
  classical
  obtain ⟨B, hB⟩ := (hasUnitaryModel_iff_exists b).mp hU
  have := Fintype.ofFinite G
  have hlm : ∀ x y : V ≃ₗᵢ[ℂ] V, linMap (x * y) = linMap x * linMap y := fun _ _ => rfl
  have hinv : ∀ x : V ≃ₗᵢ[ℂ] V, linMap x⁻¹ * linMap x = 1 := fun x => by ext v; simp
  -- the average of `g e g⁻¹` over `G` commutes with `G`
  set avg : End ℂ V → End ℂ V := fun e =>
    ∑ g : G, linMap (g : V ≃ₗᵢ[ℂ] V) * e * linMap (g : V ≃ₗᵢ[ℂ] V)⁻¹ with havg_def
  have hcomm : ∀ e, ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), Commute (avg e) f := by
    rintro e _ ⟨h, hh, rfl⟩
    change avg e * linMap h = linMap h * avg e
    simp only [havg_def, Finset.sum_mul, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft ⟨h, hh⟩) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, _root_.mul_inv_rev, hlm]
    simp only [mul_assoc, hinv, mul_one]
  have htrace : ∀ e, LinearMap.trace ℂ V (avg e) = Fintype.card G * LinearMap.trace ℂ V e := by
    intro e
    simp only [havg_def, map_sum]
    rw [Finset.sum_congr rfl fun g _ => by
      rw [LinearMap.trace_mul_comm, ← mul_assoc, hinv, one_mul]]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- a map `e` with entries in `K` and nonzero trace
  have hι : Nonempty ι := b.index_nonempty
  set Q := LinearMap.toMatrix b B.toBasis 1
  obtain ⟨i₀, j₀, hQ⟩ : ∃ i j, Q j i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hQ0 : Q = 0 := by ext j i; exact hcon i j
    have h1 : Q * LinearMap.toMatrix B.toBasis b 1 = 1 := by
      rw [← LinearMap.toMatrix_comp]
      change LinearMap.toMatrix _ _ ((1 : End ℂ V) * 1) = 1
      rw [mul_one, LinearMap.toMatrix_one]
    rw [hQ0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  set e := Matrix.toLin B.toBasis b (Matrix.single i₀ j₀ 1)
  have hetr : LinearMap.trace ℂ V e = Q j₀ i₀ := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B.toBasis,
      show e = (1 : End ℂ V) ∘ₗ e from (LinearMap.id_comp e).symm,
      LinearMap.toMatrix_comp B.toBasis b B.toBasis, LinearMap.toMatrix_toLin, trace_mul_single,
      MulOpposite.op_one, one_smul]
  obtain ⟨s, hs⟩ := exists_eq_smul_of_isIrreducible hG (hcomm e)
  have havg : avg e = s • 1 := LinearMap.ext fun v => by simp [hs]
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := htrace e
    rw [havg, zero_smul, map_zero, hetr] at this
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hQ this.symm
  -- the matrix of `avg e` from `B` to `b`
  set P := LinearMap.toMatrix B.toBasis b (avg e)
  have hPK : ∀ i j, P i j ∈ K := by
    intro i j
    simp only [P, havg_def, map_sum, Matrix.sum_apply]
    refine Subfield.sum_mem _ fun g _ => ?_
    change LinearMap.toMatrix B.toBasis b
      ((linMap (g : V ≃ₗᵢ[ℂ] V) ∘ₗ e) ∘ₗ linMap (g : V ≃ₗᵢ[ℂ] V)⁻¹) i j ∈ K
    rw [LinearMap.toMatrix_comp B.toBasis B.toBasis b, LinearMap.toMatrix_comp B.toBasis b b,
      LinearMap.toMatrix_toLin]
    refine mul_apply_mem (mul_apply_mem (hb g g.2) (fun k l => ?_)) (hB _ (inv_mem g.2)) i j
    rw [Matrix.single_apply]
    split_ifs
    · exact one_mem K
    · exact zero_mem K
  have hPdet : IsUnit P.det := by
    refine Matrix.isUnit_det_of_right_inverse
      (B := LinearMap.toMatrix b B.toBasis (s⁻¹ • 1)) ?_
    have h1 : avg e * (s⁻¹ • 1) = 1 := by
      rw [havg]
      ext v
      simp [smul_smul, hs0]
    rw [← LinearMap.toMatrix_comp]
    change LinearMap.toMatrix b b (avg e * (s⁻¹ • 1)) = 1
    rw [h1, LinearMap.toMatrix_one]
  obtain ⟨a, ha, hHa⟩ := exists_pos_eq_smul_gram hG b hHpos hH
  refine ⟨P, hPK, hPdet, a * ‖s‖ ^ 2, mul_pos ha (pow_pos (norm_pos_iff.mpr hs0) 2), ?_⟩
  have hPu : (fun l => ∑ k, P k l • b k) = fun l => s • B l := by
    funext l
    rw [← apply_basis_eq_sum_toMatrix B.toBasis b (avg e) l, havg]
    simp
  rw [hHa, Matrix.mul_smul, Matrix.smul_mul, ← gram_sum_smul, hPu]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, gram_apply, inner_smul_left, inner_smul_right,
    ← mul_assoc, Complex.conj_mul', orthonormal_iff_ite.mp B.orthonormal i j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Matrix.one_apply_ne hij]

/-- **Criterion for unitary models.** Let `G` be a finite group of unitary
transformations acting irreducibly on `V`, `b` a basis of `V` in which every element of `G` has
its matrix entries in a field `K`, and `H` a positive definite matrix invariant under these
matrices. Then `G` has a unitary model over `K` if and only if `Pᴴ * H * P = c • 1` for an
invertible matrix `P` with entries in `K` and a real number `c > 0`, that is, if and only if a
positive multiple of the form `H` is isometric over `K` to the standard form. -/
theorem hasUnitaryModel_iff {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (b : Basis ι ℂ V) {K : Subfield ℂ}
    (hb : ∀ g ∈ G, ∀ i j, LinearMap.toMatrix b b (linMap g) i j ∈ K) {H : Matrix ι ι ℂ}
    (hHpos : H.PosDef) (hH : ∀ g ∈ G,
      (LinearMap.toMatrix b b (linMap g))ᴴ * H * LinearMap.toMatrix b b (linMap g) = H) :
    HasUnitaryModel G K ↔ ∃ P : Matrix ι ι ℂ, (∀ i j, P i j ∈ K) ∧ IsUnit P.det ∧
      ∃ c : ℝ, 0 < c ∧ Pᴴ * H * P = (c : ℂ) • 1 := by
  refine ⟨exists_conjTranspose_mul_mul_eq_of_hasUnitaryModel hG b hb hHpos hH, ?_⟩
  rintro ⟨P, hPK, hP, c, hc, hPHP⟩
  exact hasUnitaryModel_of_conjTranspose_mul_mul_eq hG b hb hHpos hH hPK hP hc hPHP

end Criterion

end ComplexReflectionGroup
