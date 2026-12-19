/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Extension

/-!
# Quaternionic frames

Let `J` be a quaternionic structure on `V`. A quaternion `q = z + w j` with `z w : ℂ` acts on `V`
as `q • v = z v + w J v` (`QuaternionicStructure.qsmul`); this is the scalar multiplication of the
quaternionic module `QuaternionicStructure.toModule`, written as a function to avoid a second
module structure on `V`. Complex-linear maps commuting with `J` commute with it, and
`‖q • v‖ = ‖q‖ ‖v‖`.

A *quaternionic frame* is a family `e` such that the vectors `e i` and `J (e i)` together form an
orthonormal basis of `V` over `ℂ`; it is an orthonormal basis of `V` over the quaternions. Every
vector is `∑ i, q i • e i` for unique quaternions `q i` (`QuaternionicStructure.frameCoeff`),
and a complex-linear map commuting with `J` is determined by its values on a frame.

Frames are used throughout the classification: for the monomial groups, for the groups of rank two
and for the coordinates of roots. A frame identifies `V` with `ℍⁿ` and its standard inner product,
as in [Coh80, §1]. The material is elementary linear algebra.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Submodule Quaternion
open scoped InnerProductSpace ComplexConjugate

namespace QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : QuaternionicStructure V)

/-! ### Quaternionic scalar multiplication -/

/-- The quaternion `q = z + w j` acts on `V` as `z + w J`. -/
noncomputable def qsmul (q : ℍ) (v : V) : V := fst q • v + snd q • J v

theorem qsmul_def (q : ℍ) (v : V) : J.qsmul q v = fst q • v + snd q • J v := rfl

@[simp] theorem qsmul_add (q : ℍ) (v w : V) : J.qsmul q (v + w) = J.qsmul q v + J.qsmul q w := by
  simp only [qsmul_def, J.map_add, smul_add]; abel

@[simp] theorem add_qsmul (p q : ℍ) (v : V) : J.qsmul (p + q) v = J.qsmul p v + J.qsmul q v := by
  simp only [qsmul_def, fst_add, snd_add, add_smul]; abel

@[simp] theorem qsmul_zero (q : ℍ) : J.qsmul q 0 = 0 := by simp [qsmul_def]

@[simp] theorem zero_qsmul (v : V) : J.qsmul 0 v = 0 := by simp [qsmul_def]

@[simp] theorem one_qsmul (v : V) : J.qsmul 1 v = v := by simp [qsmul_def]

@[simp] theorem qsmul_neg (q : ℍ) (v : V) : J.qsmul q (-v) = -J.qsmul q v := by
  simp only [qsmul_def, J.map_neg, smul_neg]; abel

@[simp] theorem neg_qsmul (q : ℍ) (v : V) : J.qsmul (-q) v = -J.qsmul q v := by
  have : fst (-q) = -fst q := by apply Complex.ext <;> simp [fst]
  have h2 : snd (-q) = -snd q := by apply Complex.ext <;> simp [snd]
  simp only [qsmul_def, this, h2, neg_smul]; abel

theorem qsmul_sub (q : ℍ) (v w : V) : J.qsmul q (v - w) = J.qsmul q v - J.qsmul q w := by
  rw [sub_eq_add_neg, qsmul_add, qsmul_neg, ← sub_eq_add_neg]

theorem sub_qsmul (p q : ℍ) (v : V) : J.qsmul (p - q) v = J.qsmul p v - J.qsmul q v := by
  rw [sub_eq_add_neg, add_qsmul, neg_qsmul, ← sub_eq_add_neg]

/-- `(p q) • v = p • (q • v)`. -/
theorem mul_qsmul (p q : ℍ) (v : V) : J.qsmul (p * q) v = J.qsmul p (J.qsmul q v) := by
  simp only [qsmul_def]
  rw [fst_mul, snd_mul, J.map_add, J.map_smul, J.map_smul, J.map_map]
  simp only [smul_add, smul_smul, smul_neg, sub_smul, add_smul]
  abel_nf

theorem coe_qsmul (z : ℂ) (v : V) : J.qsmul z v = z • v := by simp [qsmul_def]

/-- A complex-linear map commuting with `J` commutes with the quaternionic scalars. -/
theorem map_qsmul {F : Type*} [FunLike F V V] [LinearMapClass F ℂ V V] (g : F)
    (hg : ∀ x, J (g x) = g (J x)) (q : ℍ) (v : V) : g (J.qsmul q v) = J.qsmul q (g v) := by
  simp only [qsmul_def, _root_.map_add, _root_.map_smul, hg]

theorem inner_self_map (v : V) : ⟪v, J v⟫_ℂ = 0 := by
  have := J.symplecticForm_isAlt v
  simp only [symplecticForm_apply] at this
  rw [← inner_conj_symm, this, _root_.map_zero]

theorem norm_map (v : V) : ‖J v‖ = ‖v‖ := by
  have := J.inner_map_map v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have h : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem normSq_eq (q : ℍ) : normSq q = Complex.normSq (fst q) + Complex.normSq (snd q) := by
  simp [normSq_def', fst, snd, Complex.normSq_apply]; ring

/-- `‖q • v‖ = ‖q‖ ‖v‖`. -/
theorem norm_qsmul (q : ℍ) (v : V) : ‖J.qsmul q v‖ = ‖q‖ * ‖v‖ := by
  have h0 : ⟪fst q • v, snd q • J v⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, J.inner_self_map, mul_zero, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [norm_smul, norm_smul, J.norm_map] at h
  have hq : ‖q‖ * ‖q‖ = ‖fst q‖ * ‖fst q‖ + ‖snd q‖ * ‖snd q‖ := by
    rw [← normSq_eq_norm_mul_self, normSq_eq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    ring
  have : ‖J.qsmul q v‖ * ‖J.qsmul q v‖ = (‖q‖ * ‖v‖) * (‖q‖ * ‖v‖) := by
    rw [qsmul_def, h]; linear_combination (-(‖v‖ * ‖v‖)) * hq
  exact (mul_self_inj (norm_nonneg _) (by positivity)).mp this

/-! ### Frames -/

variable {ι : Type*}

/-- The family `e i, J (e i)` indexed by `ι ⊕ ι`. -/
def frameVec (e : ι → V) : ι ⊕ ι → V := Sum.elim e (fun i => J (e i))

/-- The quaternionic coordinate `⟪e i, v⟫ + ⟪J (e i), v⟫ j` of `v` with respect to `e`. -/
noncomputable def frameCoeff (e : ι → V) (i : ι) (v : V) : ℍ :=
  ⟨(⟪e i, v⟫_ℂ).re, (⟪e i, v⟫_ℂ).im, (⟪J (e i), v⟫_ℂ).re, (⟪J (e i), v⟫_ℂ).im⟩

/-- A *quaternionic frame*: the vectors `e i` and `J (e i)` form an orthonormal basis of `V`. -/
structure IsFrame (e : ι → V) : Prop where
  orthonormal : Orthonormal ℂ (J.frameVec e)
  span_eq : ⊤ ≤ span ℂ (Set.range (J.frameVec e))

namespace IsFrame

variable {J} {e : ι → V} (he : J.IsFrame e)
include he

theorem inner_self (i : ι) : ⟪e i, e i⟫_ℂ = 1 := by
  classical
  have := (orthonormal_iff_ite.mp he.orthonormal) (Sum.inl i) (Sum.inl i)
  simpa [frameVec] using this

theorem inner_ne {i j : ι} (h : i ≠ j) : ⟪e i, e j⟫_ℂ = 0 := by
  classical
  have := (orthonormal_iff_ite.mp he.orthonormal) (Sum.inl i) (Sum.inl j)
  simpa [frameVec, h] using this

theorem inner_map (i j : ι) : ⟪J (e i), e j⟫_ℂ = 0 := by
  classical
  have := (orthonormal_iff_ite.mp he.orthonormal) (Sum.inr i) (Sum.inl j)
  simpa [frameVec] using this

theorem norm_eq (i : ι) : ‖e i‖ = 1 := by
  have := he.orthonormal.1 (Sum.inl i)
  simpa [frameVec] using this

omit he in
theorem fst_coeff (i : ι) (v : V) : fst (J.frameCoeff e i v) = ⟪e i, v⟫_ℂ := by
  apply Complex.ext <;> rfl

omit he in
theorem snd_coeff (i : ι) (v : V) : snd (J.frameCoeff e i v) = ⟪J (e i), v⟫_ℂ := by
  apply Complex.ext <;> rfl

section Decidable

variable [DecidableEq ι]

/-- The inner products of `e i` and `J (e i)` with `q • e j`. -/
theorem inner_qsmul (i j : ι) (q : ℍ) :
    ⟪e i, J.qsmul q (e j)⟫_ℂ = if i = j then fst q else 0 := by
  rw [qsmul_def, inner_add_right, inner_smul_right, inner_smul_right]
  have h1 : ⟪e i, J (e j)⟫_ℂ = 0 := by rw [← inner_conj_symm, he.inner_map, _root_.map_zero]
  rw [h1, mul_zero, add_zero]
  split_ifs with h
  · subst h; rw [he.inner_self, mul_one]
  · rw [he.inner_ne h, mul_zero]

theorem inner_map_qsmul (i j : ι) (q : ℍ) :
    ⟪J (e i), J.qsmul q (e j)⟫_ℂ = if i = j then snd q else 0 := by
  rw [qsmul_def, inner_add_right, inner_smul_right, inner_smul_right, he.inner_map, mul_zero,
    zero_add, J.inner_map_map]
  split_ifs with h
  · subst h; rw [he.inner_self, mul_one]
  · rw [he.inner_ne (Ne.symm h), mul_zero]

omit he [DecidableEq ι] in
theorem coeff_add (i : ι) (v w : V) :
    J.frameCoeff e i (v + w) = J.frameCoeff e i v + J.frameCoeff e i w := by
  ext <;> simp [frameCoeff, inner_add_right]

omit he [DecidableEq ι] in
@[simp] theorem coeff_zero (i : ι) : J.frameCoeff e i 0 = 0 := by
  ext <;> simp [frameCoeff]

omit he [DecidableEq ι] in
theorem coeff_neg (i : ι) (v : V) : J.frameCoeff e i (-v) = -J.frameCoeff e i v := by
  ext <;> simp [frameCoeff, inner_neg_right]

omit he [DecidableEq ι] in
theorem coeff_sub (i : ι) (v w : V) :
    J.frameCoeff e i (v - w) = J.frameCoeff e i v - J.frameCoeff e i w := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, ← sub_eq_add_neg]

/-- The coordinates of `q • e j`. -/
theorem coeff_qsmul (i j : ι) (q : ℍ) :
    J.frameCoeff e i (J.qsmul q (e j)) = if i = j then q else 0 := by
  have h1 := he.inner_qsmul i j q
  have h2 := he.inner_map_qsmul i j q
  split_ifs at h1 h2 ⊢ with h
  · ext
    · exact congrArg Complex.re h1
    · exact congrArg Complex.im h1
    · exact congrArg Complex.re h2
    · exact congrArg Complex.im h2
  · ext
    · exact congrArg Complex.re h1
    · exact congrArg Complex.im h1
    · exact congrArg Complex.re h2
    · exact congrArg Complex.im h2

/-- The coordinates of a frame vector. -/
theorem coeff_frame (i j : ι) : J.frameCoeff e i (e j) = if i = j then 1 else 0 := by
  rw [← he.coeff_qsmul i j 1, J.one_qsmul]

/-- Quaternionic multiples of a frame vector are equal only for equal quaternions. -/
theorem qsmul_left_injective (i : ι) {p q : ℍ} (h : J.qsmul p (e i) = J.qsmul q (e i)) :
    p = q := by
  have := congrArg (J.frameCoeff e i) h
  simpa [he.coeff_qsmul] using this

end Decidable

variable [Fintype ι]

/-- The frame as an orthonormal basis of `V` over `ℂ`. -/
noncomputable def basis : OrthonormalBasis (ι ⊕ ι) ℂ V :=
  OrthonormalBasis.mk he.orthonormal he.span_eq

theorem coe_basis : ⇑he.basis = J.frameVec e := OrthonormalBasis.coe_mk _ _

/-- Every vector is the sum of its quaternionic coordinates times the frame vectors. -/
theorem sum_coeff_qsmul (v : V) : ∑ i, J.qsmul (J.frameCoeff e i v) (e i) = v := by
  conv_rhs => rw [← he.basis.sum_repr' v]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [qsmul_def, fst_coeff, snd_coeff, coe_basis, frameVec]

theorem coeff_sum [DecidableEq ι] (q : ι → ℍ) (j : ι) :
    J.frameCoeff e j (∑ i, J.qsmul (q i) (e i)) = q j := by
  have h1 : fst (J.frameCoeff e j (∑ i, J.qsmul (q i) (e i))) = fst (q j) := by
    rw [fst_coeff, inner_sum]
    simp [he.inner_qsmul]
  have h2 : snd (J.frameCoeff e j (∑ i, J.qsmul (q i) (e i))) = snd (q j) := by
    rw [snd_coeff, inner_sum]
    simp [he.inner_map_qsmul]
  ext
  · exact congrArg Complex.re h1
  · exact congrArg Complex.im h1
  · exact congrArg Complex.re h2
  · exact congrArg Complex.im h2

/-- Two complex-linear maps commuting with `J` which agree on a frame are equal. -/
theorem ext_of_comm {F : Type*} [FunLike F V V] [LinearMapClass F ℂ V V] {g h : F}
    (hg : ∀ x, J (g x) = g (J x)) (hh : ∀ x, J (h x) = h (J x)) (hgh : ∀ i, g (e i) = h (e i))
    (v : V) : g v = h v := by
  rw [← he.sum_coeff_qsmul v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [J.map_qsmul g hg, J.map_qsmul h hh, hgh]

omit [Fintype ι] in
/-- The quaternionic lines of a frame are pairwise orthogonal. -/
theorem isOrtho_line {a b : ι} (hab : a ≠ b) :
    span ℂ {e a, J (e a)} ⟂ span ℂ {e b, J (e b)} := by
  classical
  rw [Submodule.isOrtho_span]
  rintro u (rfl | rfl) v (rfl | rfl)
  · exact he.inner_ne hab
  · rw [← inner_conj_symm, he.inner_map, _root_.map_zero]
  · exact he.inner_map a b
  · rw [J.inner_map_map]; exact he.inner_ne (Ne.symm hab)

omit [Fintype ι] he in
theorem qsmul_mem_line (q : ℍ) (a : ι) : J.qsmul q (e a) ∈ span ℂ {e a, J (e a)} := by
  rw [J.qsmul_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

omit [Fintype ι] he in
theorem map_mem_line {v : V} {a : ι} (hv : v ∈ span ℂ {e a, J (e a)}) :
    J v ∈ span ℂ {e a, J (e a)} := by
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp hv
  rw [J.map_add, J.map_smul, J.map_smul, J.map_map, smul_neg]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

omit [Fintype ι] in
/-- The quaternionic line of a frame vector has complex dimension `2`. -/
theorem finrank_line (i : ι) : finrank ℂ (span ℂ {e i, J (e i)}) = 2 := by
  have hon : Orthonormal ℂ ![e i, J (e i)] := by
    have := he.orthonormal.comp ![Sum.inl i, Sum.inr i] (by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all)
    convert this using 1
    funext k; fin_cases k <;> rfl
  have h2 : finrank ℂ (span ℂ (Set.range ![e i, J (e i)])) = 2 :=
    finrank_span_eq_card hon.linearIndependent
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h2

omit [Fintype ι] in
/-- Permuting a frame and multiplying by unit quaternions gives a frame. -/
theorem qsmul_perm (π : Equiv.Perm ι) {d : ι → ℍ} (hd : ∀ i, ‖d i‖ = 1) :
    J.IsFrame (fun i => J.qsmul (d i) (e (π i))) := by
  classical
  set f : ι → V := fun i => J.qsmul (d i) (e (π i))
  have hfL : ∀ i, f i ∈ span ℂ {e (π i), J (e (π i))} := fun i =>
    IsFrame.qsmul_mem_line (J := J) (e := e) _ _
  have hf1 : ∀ i, ‖f i‖ = 1 := fun i => by simp [f, J.norm_qsmul, hd, he.norm_eq]
  have horth : ∀ i j, i ≠ j → ∀ u ∈ span ℂ {e (π i), J (e (π i))},
      ∀ v ∈ span ℂ {e (π j), J (e (π j))}, ⟪u, v⟫_ℂ = 0 := fun i j h u hu v hv =>
    Submodule.isOrtho_iff_inner_eq.mp (he.isOrtho_line (π.injective.ne h)) u hu v hv
  refine ⟨?_, ?_⟩
  · rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · by_cases h : i = j
      · subst h; simp [frameVec, inner_self_eq_norm_sq_to_K, hf1]
      · simp [frameVec, h, horth i j h _ (hfL i) _ (hfL j)]
    · by_cases h : i = j
      · subst h; simp [frameVec, J.inner_self_map]
      · simp [frameVec, horth i j h _ (hfL i) _ (IsFrame.map_mem_line (J := J) (e := e) (hfL j))]
    · by_cases h : i = j
      · subst h
        simp only [frameVec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        rw [← inner_conj_symm, J.inner_self_map, _root_.map_zero]
      · simp [frameVec, horth i j h _ (IsFrame.map_mem_line (J := J) (e := e) (hfL i)) _ (hfL j)]
    · by_cases h : i = j
      · subst h; simp [frameVec, inner_self_eq_norm_sq_to_K, hf1, J.norm_map]
      · simp [frameVec, h, horth i j h _ (IsFrame.map_mem_line (J := J) (e := e) (hfL i)) _
          (IsFrame.map_mem_line (J := J) (e := e) (hfL j))]
  · have hmem : ∀ i, f i ∈ span ℂ (Set.range (J.frameVec f)) ∧
        J (f i) ∈ span ℂ (Set.range (J.frameVec f)) := fun i =>
      ⟨Submodule.subset_span ⟨Sum.inl i, rfl⟩, Submodule.subset_span ⟨Sum.inr i, rfl⟩⟩
    have hsub : ∀ a, e a ∈ span ℂ (Set.range (J.frameVec f)) ∧
        J (e a) ∈ span ℂ (Set.range (J.frameVec f)) := by
      intro a
      set i := π.symm a
      have hi : π i = a := π.apply_symm_apply a
      have hd0 : d i ≠ 0 := fun h => by have := hd i; rw [h, norm_zero] at this; simp at this
      have he' : e a = J.qsmul (d i)⁻¹ (f i) := by
        simp only [f, ← J.mul_qsmul, inv_mul_cancel₀ hd0, J.one_qsmul, hi]
      rw [he', J.qsmul_def]
      refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem i).1)
        (Submodule.smul_mem _ _ (hmem i).2), ?_⟩
      rw [J.map_add, J.map_smul, J.map_smul, J.map_map, smul_neg]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem i).2)
        (Submodule.neg_mem _ (Submodule.smul_mem _ _ (hmem i).1))
    refine le_trans he.span_eq (Submodule.span_le.mpr ?_)
    rintro _ ⟨i | i, rfl⟩
    · exact (hsub i).1
    · exact (hsub i).2

/-- The unitary transformation mapping a frame `e` to a frame `f`; it commutes with `J`. -/
noncomputable def map {f : ι → V} (hf : J.IsFrame f) : V ≃ₗᵢ[ℂ] V :=
  he.basis.equiv hf.basis (Equiv.refl _)

theorem map_apply {f : ι → V} (hf : J.IsFrame f) (i : ι) : he.map hf (e i) = f i := by
  have := he.basis.equiv_apply_basis hf.basis (Equiv.refl _) (Sum.inl i)
  simpa [map, coe_basis, frameVec] using this

theorem map_apply_J {f : ι → V} (hf : J.IsFrame f) (i : ι) : he.map hf (J (e i)) = J (f i) := by
  have := he.basis.equiv_apply_basis hf.basis (Equiv.refl _) (Sum.inr i)
  simpa [map, coe_basis, frameVec] using this

theorem map_comm {f : ι → V} (hf : J.IsFrame f) (x : V) :
    J (he.map hf x) = he.map hf (J x) := by
  let A : V →ₗ⋆[ℂ] V := J.toLinearMap.comp (he.map hf).toLinearEquiv.toLinearMap
  let B : V →ₗ⋆[ℂ] V := (he.map hf).toLinearEquiv.toLinearMap.comp J.toLinearMap
  have : A = B := by
    refine he.basis.toBasis.ext fun k => ?_
    rcases k with k | k
    · simp [A, B, OrthonormalBasis.coe_toBasis, coe_basis, frameVec, map_apply, map_apply_J]
    · simp [A, B, OrthonormalBasis.coe_toBasis, coe_basis, frameVec, map_apply, map_apply_J,
        J.map_map]
  exact LinearMap.congr_fun this x

omit [Fintype ι] in
/-- Reindexing a frame along a bijection gives a frame. -/
theorem comp_equiv {ι' : Type*} (σ : ι' ≃ ι) : J.IsFrame (e ∘ σ) := by
  have hv : J.frameVec (e ∘ σ) = J.frameVec e ∘ Sum.map σ σ := by
    funext k; rcases k with k | k <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hv]
    exact he.orthonormal.comp _ (Sum.map_injective.mpr ⟨σ.injective, σ.injective⟩)
  · rw [hv, Set.range_comp, Set.range_eq_univ.mpr
      (Sum.map_surjective.mpr ⟨σ.surjective, σ.surjective⟩), Set.image_univ]
    exact he.span_eq

end IsFrame

end QuaternionicStructure
