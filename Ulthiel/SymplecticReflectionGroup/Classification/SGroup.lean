/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.HurwitzLattice
public import Ulthiel.SymplecticReflectionGroup.Classification.ThreeSystemsS

/-!
# The symplectic reflection group of the system `S₁`

The reflections in the vectors whose coordinates with respect to an orthonormal frame of four
vectors are, up to units, a frame vector or a sign change of one of the four types
`SymplecticReflectionGroup.sType` generate a symplectic reflection group
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_sSet`). These are the lines of the system
`S₁` of [Coh80, Table II]. Twice the coordinates of a type are units of `Q₈`, and twice the inner
products of the representatives are Hurwitz quaternions.

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the group of the
system `S₁` exists. The construction is our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-- Twice the four types of lines of `S₁`. -/
def sx : Fin 4 → Fin 4 → ℍ :=
  ![![-1, -1, qJ, qK], ![-1, -qI, -qI, qI], ![-1, qK, 1, qJ], ![-1, qJ, -qK, 1]]

theorem sx_mem (t i : Fin 4) : sx t i ∈ phQ8 := by
  fin_cases t <;> fin_cases i <;> simp [sx, phQ8]

theorem sType_eq (t i : Fin 4) : sType t i = ((1 / 2 : ℝ) : ℍ) * sx t i := by
  rw [Quaternion.coe_mul_eq_smul]
  fin_cases t <;> fin_cases i <;> ext <;> simp [sType, sx, qI, qJ, qK] <;> norm_num

/-- The sum of `x - 1` over the coordinates `x` of a type is `i - 1` modulo `2`. -/
theorem hCong_sx (t : Fin 4) : HCong (∑ j, (sx t j - 1)) (qI - 1) := by
  unfold HCong
  rw [Quaternion.coe_mul_eq_smul, Fin.sum_univ_four]
  fin_cases t
  · refine ⟨1, -3, -1, 0, 0, ?_⟩; ext <;> simp [sx, qI, qJ, qK] <;> norm_num
  · refine ⟨0, -2, -1, 0, 0, ?_⟩; ext <;> simp [sx, qI, qJ, qK] <;> norm_num
  · refine ⟨1, -2, -1, 0, 0, ?_⟩; ext <;> simp [sx, qI, qJ, qK] <;> norm_num
  · refine ⟨1, -2, -1, 0, -1, ?_⟩; ext <;> simp [sx, qI, qJ, qK] <;> norm_num

theorem hCong_neg_sub_one {x : ℍ} (hx : IsHurwitz x) : HCong (-x - 1) (x - 1) := by
  have := hCong_two_mul hx.neg (x - 1)
  convert this using 2; noncomm_ring

/-- The sign changes of a type. -/
def IsSChange (t : Fin 4) (z : Fin 4 → ℍ) : Prop := ∀ i, z i = sType t i ∨ z i = -sType t i

/-- The representatives of the lines of `S₁`. -/
def sBase : Set (Fin 4 → ℍ) := {w | (∃ i, w = cbasis i) ∨ ∃ t, IsSChange t w}

/-- The coordinate system `S₁`: up to units, the frame vectors and the sign changes of the four
types. -/
def sSet : Set (Fin 4 → ℍ) :=
  {w | ∃ q : ℍ, normSq q = 1 ∧ ∃ b ∈ sBase, w = fun j => q * b j}

theorem two_mul_mem_of_isSChange {t : Fin 4} {z : Fin 4 → ℍ} (hz : IsSChange t z) (i : Fin 4) :
    2 * z i ∈ phQ8 ∧ HCong (2 * z i - 1) (sx t i - 1) := by
  have e : (2 : ℍ) * ((1 / 2 : ℝ) : ℍ) = 1 := by
    rw [two_eq_coe, ← Quaternion.coe_mul]; norm_num
  rcases hz i with h | h
  · rw [h, sType_eq, ← mul_assoc, e, one_mul]; exact ⟨sx_mem t i, hCong_refl _⟩
  · rw [h, sType_eq, mul_neg, ← mul_assoc, e, one_mul]
    exact ⟨neg_mem_phQ8 (sx_mem t i), hCong_neg_sub_one (isHurwitz_of_mem_phQ8 (sx_mem t i))⟩

theorem sum_normSq_sBase {w : Fin 4 → ℍ} (hw : w ∈ sBase) : ∑ i, normSq (w i) = 1 := by
  rcases hw with ⟨i, rfl⟩ | ⟨t, hz⟩
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [cbasis, hj]) (by simp)]; simp [cbasis]
  · have : ∀ i, normSq (w i) = 1 / 4 := fun i => by
      rcases hz i with h | h <;> rw [h] <;> simp [sType_normSq]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num

theorem isHurwitz_sChange_sChange {t t' : Fin 4} {z z' : Fin 4 → ℍ} (hz : IsSChange t z)
    (hz' : IsSChange t' z') : IsHurwitz (2 * cinner z z') := by
  have e : 2 * cinner z z' =
      ((1 / 2 : ℝ) : ℍ) * ∑ j, (2 * z' j) * star (2 * z j) := by
    simp only [cinner, Finset.mul_sum, star_mul, show star (2 : ℍ) = 2 by
      rw [two_eq_coe, Quaternion.star_coe]]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [two_eq_coe, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    norm_num
  rw [e, Fin.sum_univ_four]
  have hx : ∀ j, (2 * z' j) * star (2 * z j) ∈ phQ8 := fun j =>
    mul_mem_phQ8 (two_mul_mem_of_isSChange hz' j).1
      (star_mem_phQ8 (two_mul_mem_of_isSChange hz j).1)
  refine isHurwitz_half_sum' (hx 0) (hx 1) (hx 2) (hx 3) ?_
  have hj : ∀ j, HCong ((2 * z' j) * star (2 * z j) - 1) ((sx t' j - 1) + (sx t j - 1)) :=
    fun j => (hCong_mul_sub_one (two_mul_mem_of_isSChange hz' j).1
      (star_mem_phQ8 (two_mul_mem_of_isSChange hz j).1)).trans
      ((two_mul_mem_of_isSChange hz' j).2.add
        ((hCong_star_sub_one (two_mul_mem_of_isSChange hz j).1).trans
          (two_mul_mem_of_isSChange hz j).2))
  have h := (((hj 0).add (hj 1)).add (hj 2)).add (hj 3)
  refine h.trans ?_
  have hs := (hCong_sx t').add (hCong_sx t)
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hs
  have hi : IsHurwitz (qI - 1) := by
    have := (isHurwitz_qbasis 1).add isHurwitz_one.neg
    rwa [← sub_eq_add_neg] at this
  have h2 := hs.trans (show HCong ((qI - 1) + (qI - 1)) 0 by
    rw [← two_mul]; exact hCong_two_mul_zero hi)
  convert h2 using 1; noncomm_ring


theorem isHurwitz_two_mul_coord_sBase {w : Fin 4 → ℍ} (hw : w ∈ sBase) (j : Fin 4) :
    IsHurwitz (2 * w j) := by
  rcases hw with ⟨i, rfl⟩ | ⟨t, hz⟩
  · have h2 : IsHurwitz (2 : ℍ) := by
      have := isHurwitz_one.add isHurwitz_one; rwa [one_add_one_eq_two] at this
    by_cases h : j = i <;> simp [cbasis, h, h2, isHurwitz_zero]
  · exact isHurwitz_of_mem_phQ8 (two_mul_mem_of_isSChange hz j).1

/-- **Integrality of `S₁`.** Twice the inner products of the representatives of `S₁` are Hurwitz
quaternions. -/
theorem isHurwitz_sBase {a c : Fin 4 → ℍ} (ha : a ∈ sBase) (hc : c ∈ sBase) :
    IsHurwitz (2 * cinner c a) := by
  rcases hc with ⟨i, rfl⟩ | ⟨t, hc⟩
  · rw [cinner_cbasis]; exact isHurwitz_two_mul_coord_sBase ha i
  rcases ha with ⟨i, rfl⟩ | ⟨t', ha⟩
  · rw [cinner_comm, cinner_cbasis]
    exact isHurwitz_two_star (isHurwitz_two_mul_coord_sBase (Or.inr ⟨t, hc⟩) i)
  · exact isHurwitz_sChange_sChange hc ha

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **The group of `S₁`.** Let `f` be an orthonormal frame of four vectors spanning `V`. The
reflections in the vectors with coordinates in the system `S₁` of [Coh80, Table II] generate a
symplectic reflection group, and these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_sSet {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' sSet)) ∧
      fcomb J f '' sSet ⊆ roots2 J (reflClosure J (fcomb J f '' sSet)) := by
  refine isSymplecticReflectionGroup_of_integral (O := hurwitzRing) hf hspan (finite_hurwitzRing 4)
    (p := qbasis 2) (isHurwitz_qbasis 2) (by simp [qbasis, qJ, QuaternionicStructure.snd,
      Complex.ext_iff]) (normSq_qb 2) (fun i => Or.inl ⟨i, rfl⟩) (fun _ hb => sum_normSq_sBase hb)
    (fun _ ha _ hc => isHurwitz_sBase ha hc) fun w hw => ?_
  obtain ⟨q, hq, b, hb, rfl⟩ := hw
  exact ReflGen.lsmul q hq (ReflGen.base hb)

end Group

end SymplecticReflectionGroup
