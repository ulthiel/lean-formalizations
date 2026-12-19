/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.S3Group
public import Ulthiel.SymplecticReflectionGroup.Classification.CoordOcta

/-!
# The symplectic reflection group of the system `S₂`

Every vector of the coordinate system `S₂` of [Coh80, Table II] lies in `S₃`
(`SymplecticReflectionGroup.s2Set_subset_s3Set`). The only point is that conjugation by an
element of the binary octahedral group maps `{±i, ±j, ±k}` to itself: the conjugate is a pure
unit and a Hurwitz quaternion. Hence the reflections in the vectors with coordinates in `S₂`
generate a symplectic reflection group (`SymplecticReflectionGroup.isSymplecticReflectionGroup_s2Set`).

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the group of the
system `S₂` exists. The construction is our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-! ### Pure Hurwitz units -/

theorem mem_phQ8_of_int {p q r : ℤ} (h : p ^ 2 + q ^ 2 + r ^ 2 = 1) :
    (⟨0, p, q, r⟩ : ℍ) ∈ phQ8 := by
  have h1 : -1 ≤ p ∧ p ≤ 1 := by constructor <;> nlinarith [sq_nonneg q, sq_nonneg r]
  have h2 : -1 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith [sq_nonneg p, sq_nonneg r]
  have h3 : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
  obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2; obtain ⟨h3, h3'⟩ := h3
  interval_cases p <;> interval_cases q <;> interval_cases r <;>
    simp_all [phQ8, qI, qJ, qK, Quaternion.ext_iff]

/-- A pure Hurwitz quaternion of norm one is `±i`, `±j` or `±k`. -/
theorem mem_phQ8_of_isHurwitz {x : ℍ} (h : IsHurwitz x) (hre : x.re = 0) (hn : normSq x = 1) :
    x ∈ phQ8 := by
  obtain ⟨e, a, b, c, d, rfl⟩ := h
  have he : (e : ℝ) = -2 * a := by
    have : ((2 * a + e : ℤ) : ℝ) / 2 = 0 := hre
    push_cast at this; linarith
  have ex : (⟨((2 * a + e : ℤ) : ℝ) / 2, ((2 * b + e : ℤ) : ℝ) / 2, ((2 * c + e : ℤ) : ℝ) / 2,
      ((2 * d + e : ℤ) : ℝ) / 2⟩ : ℍ) =
      ⟨0, ((b - a : ℤ) : ℝ), ((c - a : ℤ) : ℝ), ((d - a : ℤ) : ℝ)⟩ := by
    ext <;> simp only [] <;> push_cast <;> rw [he] <;> ring
  rw [ex] at hn ⊢
  refine mem_phQ8_of_int ?_
  have : ((b - a : ℤ) : ℝ) ^ 2 + ((c - a : ℤ) : ℝ) ^ 2 + ((d - a : ℤ) : ℝ) ^ 2 = 1 := by
    rw [normSq_def'] at hn; simp only [] at hn; linarith
  exact_mod_cast this

/-! ### Conjugation by the binary octahedral group -/

theorem exists_int_of_sq {x : ℝ} (h : x ^ 2 = 0 ∨ x ^ 2 = 1) : ∃ n : ℤ, x = n := by
  rcases h with h | h
  · exact ⟨0, by simpa using h⟩
  · rcases (sq_eq_sq_iff_eq_or_eq_neg (a := x) (b := 1)).mp (by rw [h]; norm_num) with h' | h'
    · exact ⟨1, by simp [h']⟩
    · exact ⟨-1, by simp [h']⟩

theorem exists_int_of_sq_quarter {x : ℝ} (h : x ^ 2 = 1 / 4) : ∃ n : ℤ, x = (2 * n + 1 : ℤ) / 2 := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg (a := x) (b := 1 / 2)).mp (by rw [h]; norm_num) with h' | h'
  · exact ⟨0, by rw [h']; norm_num⟩
  · exact ⟨-1, by rw [h']; norm_num⟩

theorem isHurwitz_of_int {c : ℍ} (h : ∀ a, ∃ n : ℤ, qcomp c a = n) : IsHurwitz c := by
  obtain ⟨n0, h0⟩ := h 0; obtain ⟨n1, h1⟩ := h 1; obtain ⟨n2, h2⟩ := h 2; obtain ⟨n3, h3⟩ := h 3
  simp [qcomp] at h0 h1 h2 h3
  refine ⟨0, n0, n1, n2, n3, ?_⟩
  ext <;> simp [h0, h1, h2, h3]

theorem isHurwitz_of_quarter {c : ℍ} (h : ∀ a, qcomp c a ^ 2 = 1 / 4) : IsHurwitz c := by
  obtain ⟨n0, h0⟩ := exists_int_of_sq_quarter (h 0)
  obtain ⟨n1, h1⟩ := exists_int_of_sq_quarter (h 1)
  obtain ⟨n2, h2⟩ := exists_int_of_sq_quarter (h 2)
  obtain ⟨n3, h3⟩ := exists_int_of_sq_quarter (h 3)
  simp [qcomp] at h0 h1 h2 h3
  exact ⟨1, n0, n1, n2, n3, by ext <;> simp [h0, h1, h2, h3]⟩

/-- Half the conjugate of a basis quaternion by an integral quaternion of even norm is a Hurwitz
quaternion. -/
theorem isHurwitz_half_conj_int (a b c d k : ℤ) (hk : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * k)
    (l : Fin 4) :
    IsHurwitz (((1 / 2 : ℝ) : ℍ) * ((⟨a, b, c, d⟩ : ℍ) * qbasis l * star ⟨a, b, c, d⟩)) := by
  have hk' : (a : ℝ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * k := by exact_mod_cast hk
  rw [Quaternion.coe_mul_eq_smul]
  fin_cases l
  · refine ⟨0, k, 0, 0, 0, ?_⟩
    ext <;> simp [qbasis] <;> first | linear_combination (1 / 2 : ℝ) * hk' | ring
  · refine ⟨0, 0, k - c ^ 2 - d ^ 2, a * d + b * c, b * d - a * c, ?_⟩
    ext <;> simp [qbasis, qI] <;> first | linear_combination (1 / 2 : ℝ) * hk' | ring
  · refine ⟨0, 0, b * c - a * d, k - b ^ 2 - d ^ 2, a * b + c * d, ?_⟩
    ext <;> simp [qbasis, qJ] <;> first | linear_combination (1 / 2 : ℝ) * hk' | ring
  · refine ⟨0, 0, a * c + b * d, c * d - a * b, k - b ^ 2 - c ^ 2, ?_⟩
    ext <;> simp [qbasis, qK] <;> first | linear_combination (1 / 2 : ℝ) * hk' | ring

/-- Conjugating a basis quaternion by an element of the binary octahedral group gives a Hurwitz
quaternion. -/
theorem isHurwitz_conj_octa {c : ℍ} (hc : c ∈ octa) (l : Fin 4) :
    IsHurwitz (c * qbasis l * star c) := by
  have hq : IsHurwitz (qbasis l) := isHurwitz_qbasis l
  rcases hc with ⟨a, ha⟩ | ⟨a, b, hab, ha⟩ | ha
  · have hc : IsHurwitz c := isHurwitz_of_int fun e =>
      exists_int_of_sq (by rw [ha]; split_ifs <;> simp)
    exact (hc.mul hq).mul hc.star
  · have hn : ∀ e, ∃ n : ℤ, Real.sqrt 2 * qcomp c e = n := fun e => exists_int_of_sq (by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ha]; split_ifs <;> norm_num)
    obtain ⟨n0, h0⟩ := hn 0; obtain ⟨n1, h1⟩ := hn 1
    obtain ⟨n2, h2⟩ := hn 2; obtain ⟨n3, h3⟩ := hn 3
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have ec : c = (((Real.sqrt 2)⁻¹ : ℝ) : ℍ) * ⟨n0, n1, n2, n3⟩ := by
      rw [Quaternion.coe_mul_eq_smul]
      simp [qcomp] at h0 h1 h2 h3
      ext <;> simp [← h0, ← h1, ← h2, ← h3, hs]
    have hsum : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 2 * 1 := by
      have e2 := sum_sq_qcomp c
      rw [normSq_of_octa (Or.inr (Or.inl ⟨a, b, hab, ha⟩)), Fin.sum_univ_four] at e2
      have : ((n0 : ℝ) ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2) = 2 := by
        rw [← h0, ← h1, ← h2, ← h3]
        simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]; linarith
      have h' : ((n0 ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 : ℤ) : ℝ) = ((2 * 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h'
    have := isHurwitz_half_conj_int n0 n1 n2 n3 1 hsum l
    convert this using 1
    rw [ec, star_mul, Quaternion.star_coe]
    have hc2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, hc2]
  · have hc : IsHurwitz c := isHurwitz_of_quarter ha
    exact (hc.mul hq).mul hc.star

/-- Conjugation by the binary octahedral group maps `i`, `j`, `k` into `Q₈`. -/
theorem conj_mem_phQ8 {c : ℍ} (hc : c ∈ octa) {l : Fin 4} (hl : l ≠ 0) :
    c * qbasis l * star c ∈ phQ8 := by
  have hn := normSq_of_octa hc
  refine mem_phQ8_of_isHurwitz (isHurwitz_conj_octa hc l) ?_ ?_
  · rw [re_conj_unit hn]; fin_cases l <;> simp_all [qbasis, qI, qJ, qK]
  · rw [normSq_conj hn, normSq_qb]

/-! ### `S₂` lies in `S₃` -/

theorem mem_phQ8_of_mem_phC2 {u : ℍ} (hu : u ∈ phC2) : u ∈ phQ8 := by
  rcases hu with rfl | rfl <;> simp [phQ8]

theorem mul_mem_phC2 {u v : ℍ} (hu : u ∈ phC2) (hv : v ∈ phC2) : u * v ∈ phC2 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [phC2]

theorem s2Set_subset_s3Set : s2Set ⊆ s3Set := by
  rintro w ⟨q, hq, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, hβ0, hβ, rfl⟩ |
    ⟨β, c, hc, hβ0, hβ, rfl⟩⟩
  · exact ⟨q, hq, Or.inl ⟨i, rfl⟩⟩
  · exact ⟨q, hq, Or.inr (Or.inl ⟨l, m, u, hlm, mem_phQ8_of_mem_phC2 hu, rfl⟩)⟩
  · exact ⟨q, hq, Or.inr (Or.inr ⟨β, hβ0, fun i => mem_phQ8_of_mem_phC2 (hβ i),
      mul_mem_phC2 (mul_mem_phC2 (hβ 3) (hβ 1)) (hβ 2), rfl⟩)⟩
  · have hn := normSq_of_octa hc
    have hmem : ∀ i, β i ∈ phQ8 := fun i => by
      by_cases hi : i = 0
      · subst hi; rw [hβ0]; simp [phQ8]
      · rcases hβ i with h | h <;> rw [h]
        · exact conj_mem_phQ8 hc hi
        · exact neg_mem_phQ8 (conj_mem_phQ8 hc hi)
    have hP : c * qbasis 3 * star c * (c * qbasis 1 * star c) * (c * qbasis 2 * star c) = -1 := by
      rw [conj_mul_conj hn, conj_mul_conj hn]
      have : qbasis 3 * qbasis 1 * qbasis 2 = -1 := by
        simp [qbasis, qI, qJ, qK, Quaternion.ext_iff]
      rw [this, mul_neg, mul_one, neg_mul, self_mul_star, hn, Quaternion.coe_one]
    refine ⟨q, hq, Or.inr (Or.inr ⟨β, hβ0, hmem, ?_, rfl⟩)⟩
    rcases hβ 3 with h3 | h3 <;> rcases hβ 1 with h1 | h1 <;> rcases hβ 2 with h2 | h2 <;>
      rw [h1, h2, h3] <;> simp only [neg_mul, mul_neg, neg_neg, hP] <;> simp [phC2]

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **The group of `S₂`.** Let `f` be an orthonormal frame of four vectors spanning `V`. The
reflections in the vectors with coordinates in the system `S₂` of [Coh80, Table II] generate a
symplectic reflection group, and these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_s2Set {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' s2Set)) ∧
      fcomb J f '' s2Set ⊆ roots2 J (reflClosure J (fcomb J f '' s2Set)) :=
  isSymplecticReflectionGroup_of_integral (O := hurwitzRing) hf hspan (finite_hurwitzRing 4)
    (p := qbasis 2) (isHurwitz_qbasis 2) (by simp [qbasis, qJ, QuaternionicStructure.snd,
      Complex.ext_iff]) (normSq_qb 2) (fun i => Or.inl ⟨i, rfl⟩) (fun _ hb => sum_normSq_s3Base hb)
    (fun _ ha _ hc => isHurwitz_s3Base ha hc) fun _ hw => by
      obtain ⟨q, hq, h⟩ := exists_unit_mem_s3Base (s2Set_subset_s3Set hw)
      exact ReflGen.of_lsmul_mem hq h

end Group

end SymplecticReflectionGroup
