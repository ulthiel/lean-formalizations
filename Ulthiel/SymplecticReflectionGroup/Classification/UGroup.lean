/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.SGroup
public import Ulthiel.SymplecticReflectionGroup.Classification.ThreeSystemsU

/-!
# The symplectic reflection group of the system `U`

In coordinates with respect to an orthonormal frame `f₀, …, f₄`, the lines of the system `U` of
[Coh80, Table II] are, up to units, the frame vectors, the lines `(z, 0)` of `S₁` with `z` a sign
change of one of the four types `SymplecticReflectionGroup.sType`, and the vectors `(z, 1/2)` with
`z` a sign change of one of the sixteen classes `SymplecticReflectionGroup.uD`. The reflections in
these vectors generate a symplectic reflection group
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_uSet`).

Only one of the sixteen classes needs to be checked for integrality: the reflections in fifteen
lines of `S₁` connect the classes (`SymplecticReflectionGroup.edge_eq`), and the reflections in
the frame vectors change signs. The class `uD 0 0` is orthogonal to the four types, and twice its
coordinates are Hurwitz quaternions.

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the group of the
system `U` exists. The construction is our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-! ### Coordinates in `ℍ⁵` -/

/-- The vector `(z, x) ∈ ℍ⁵`. -/
def ext5 (z : Fin 4 → ℍ) (x : ℍ) : Fin 5 → ℍ := Fin.snoc (α := fun _ => ℍ) z x

@[simp] theorem ext5_castSucc (z : Fin 4 → ℍ) (x : ℍ) (i : Fin 4) :
    ext5 z x (Fin.castSucc i) = z i := Fin.snoc_castSucc (α := fun _ => ℍ) ..

@[simp] theorem ext5_last (z : Fin 4 → ℍ) (x : ℍ) : ext5 z x (Fin.last 4) = x :=
  Fin.snoc_last (α := fun _ => ℍ) ..

theorem cinner_ext5 (a b : Fin 4 → ℍ) (x y : ℍ) :
    cinner (ext5 a x) (ext5 b y) = cinner a b + y * star x := by
  simp only [cinner, Fin.sum_univ_castSucc, ext5_castSucc, ext5_last]

theorem sum_normSq_ext5 (z : Fin 4 → ℍ) (x : ℍ) :
    ∑ i, normSq (ext5 z x i) = ∑ i, normSq (z i) + normSq x := by
  simp only [Fin.sum_univ_castSucc, ext5_castSucc, ext5_last]

theorem crefl_ext5 (a b : Fin 4 → ℍ) (x y : ℍ) :
    crefl (ext5 a x) (ext5 b y) =
      ext5 (fun i => b i - 2 * cinner (ext5 a x) (ext5 b y) * a i)
        (y - 2 * cinner (ext5 a x) (ext5 b y) * x) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [crefl, ext5_last]
  | cast i => simp only [crefl, ext5_castSucc]

/-- `1/2 ∈ ℍ`. -/
noncomputable def half : ℍ := ((1 / 2 : ℝ) : ℍ)

/-! ### The system -/

/-- The sign changes of a class. -/
def IsUChange (l t : Fin 4) (z : Fin 4 → ℍ) : Prop := ∀ i, z i = uD l t i ∨ z i = -uD l t i

/-- The vectors from which the lines of `U` are obtained: the frame vectors, the sign changes of
the types of `S₁`, and one class. -/
def uBase : Set (Fin 5 → ℍ) :=
  {w | (∃ i, w = cbasis i) ∨ (∃ t z, IsSChange t z ∧ w = ext5 z 0) ∨ w = ext5 (uD 0 0) half}

/-- The coordinate system `U`: up to units, the frame vectors, the lines `(z, 0)` of `S₁`, and the
vectors `(z, 1/2)` with `z` a sign change of one of the sixteen classes. -/
def uSet : Set (Fin 5 → ℍ) :=
  {w | ∃ q : ℍ, normSq q = 1 ∧ ((∃ i, w = fun j => q * cbasis i j) ∨
    (∃ t z, IsSChange t z ∧ w = fun j => q * ext5 z 0 j) ∨
    (∃ l t z, IsUChange l t z ∧ w = fun j => q * ext5 z half j))}

theorem cbasis_mem_uBase (i : Fin 5) : cbasis i ∈ uBase := Or.inl ⟨i, rfl⟩

theorem sum_normSq_uBase {w : Fin 5 → ℍ} (hw : w ∈ uBase) : ∑ i, normSq (w i) = 1 := by
  rcases hw with ⟨i, rfl⟩ | ⟨t, z, hz, rfl⟩ | rfl
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [cbasis, hj]) (by simp)]; simp [cbasis]
  · rw [sum_normSq_ext5, sum_normSq_sBase (Or.inr ⟨t, hz⟩), map_zero, add_zero]
  · rw [sum_normSq_ext5, half, normSq_half, Fin.sum_univ_four, uD_zero,
      uD_normSq 0 0 1 (by decide), uD_normSq 0 0 2 (by decide), uD_normSq 0 0 3 (by decide)]
    norm_num

/-! ### Integrality -/

theorem isHurwitz_two : IsHurwitz (2 : ℍ) := by
  have := isHurwitz_one.add isHurwitz_one; rwa [one_add_one_eq_two] at this

theorem isHurwitz_two_mul_uD (j : Fin 4) : IsHurwitz (2 * uD 0 0 j) := by
  rw [two_eq_coe, Quaternion.coe_mul_eq_smul]
  fin_cases j
  · refine ⟨0, 0, 0, 0, 0, ?_⟩; ext <;> simp [uD]
  · refine ⟨0, 1, 0, 0, 0, ?_⟩; ext <;> simp [uD]
  · refine ⟨1, -1, -1, 0, 0, ?_⟩; ext <;> simp [uD] <;> norm_num
  · refine ⟨1, 0, -1, 0, 0, ?_⟩; ext <;> simp [uD] <;> norm_num

/-- The class `uD 0 0` is orthogonal to the four types. -/
theorem sum_two_uD_mul_sx (t : Fin 4) : ∑ j, (2 * uD 0 0 j) * star (sx t j) = 0 := by
  rw [Fin.sum_univ_four, two_eq_coe]
  simp only [Quaternion.coe_mul_eq_smul]
  fin_cases t <;> ext <;> simp [uD, sx, qI, qJ, qK] <;> norm_num

theorem two_cinner_eq_half_sum (z z' : Fin 4 → ℍ) :
    2 * cinner z z' = ((1 / 2 : ℝ) : ℍ) * ∑ j, (2 * z' j) * star (2 * z j) := by
  simp only [cinner, Finset.mul_sum, star_mul, show star (2 : ℍ) = 2 by
    rw [two_eq_coe, Quaternion.star_coe]]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [two_eq_coe, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  norm_num

theorem hCong_of_eq_or_neg {a c : ℍ} (ha : IsHurwitz a) (h : c = a ∨ c = -a) : HCong c a := by
  rcases h with rfl | rfl
  · exact hCong_refl _
  · have := hCong_two_mul ha.neg a
    convert this using 2; noncomm_ring

theorem isHurwitz_sChange_uD {t : Fin 4} {z : Fin 4 → ℍ} (hz : IsSChange t z) :
    IsHurwitz (2 * cinner z (uD 0 0)) := by
  rw [two_cinner_eq_half_sum]
  refine isHurwitz_half_of_hCong ?_
  have e2 : (2 : ℍ) * ((1 / 2 : ℝ) : ℍ) = 1 := by rw [two_eq_coe, ← Quaternion.coe_mul]; norm_num
  have hj : ∀ j, HCong ((2 * uD 0 0 j) * star (2 * z j)) ((2 * uD 0 0 j) * star (sx t j)) :=
    fun j => by
      refine hCong_of_eq_or_neg ((isHurwitz_two_mul_uD j).mul
        (isHurwitz_of_mem_phQ8 (star_mem_phQ8 (sx_mem t j)))) ?_
      rcases hz j with h | h
      · left; rw [h, sType_eq, ← mul_assoc, e2, one_mul]
      · right; rw [h, sType_eq, mul_neg, ← mul_assoc, e2, one_mul, star_neg, mul_neg]
  have := (((hj 0).add (hj 1)).add (hj 2)).add (hj 3)
  have hs := sum_two_uD_mul_sx t
  rw [Fin.sum_univ_four] at hs
  rw [Fin.sum_univ_four]
  rwa [hs] at this

theorem isHurwitz_two_mul_coord_uBase {w : Fin 5 → ℍ} (hw : w ∈ uBase) (j : Fin 5) :
    IsHurwitz (2 * w j) := by
  rcases hw with ⟨i, rfl⟩ | ⟨t, z, hz, rfl⟩ | rfl
  · by_cases h : j = i <;> simp [cbasis, h, isHurwitz_two, isHurwitz_zero]
  · induction j using Fin.lastCases with
    | last => rw [ext5_last, mul_zero]; exact isHurwitz_zero
    | cast i => rw [ext5_castSucc]; exact isHurwitz_two_mul_coord_sBase (Or.inr ⟨t, hz⟩) i
  · induction j using Fin.lastCases with
    | last =>
      rw [ext5_last, half, two_eq_coe, ← Quaternion.coe_mul]; norm_num; exact isHurwitz_one
    | cast i => rw [ext5_castSucc]; exact isHurwitz_two_mul_uD i

/-- **Integrality of `U`.** -/
theorem isHurwitz_uBase {a c : Fin 5 → ℍ} (ha : a ∈ uBase) (hc : c ∈ uBase) :
    IsHurwitz (2 * cinner c a) := by
  rcases hc with ⟨i, rfl⟩ | hc
  · rw [cinner_cbasis]; exact isHurwitz_two_mul_coord_uBase ha i
  rcases ha with ⟨i, rfl⟩ | ha
  · rw [cinner_comm, cinner_cbasis]
    exact isHurwitz_two_star (isHurwitz_two_mul_coord_uBase (Or.inr hc) i)
  rcases hc with ⟨t, z, hz, rfl⟩ | rfl <;> rcases ha with ⟨t', z', hz', rfl⟩ | rfl
  · rw [cinner_ext5, star_zero, mul_zero, add_zero]; exact isHurwitz_sChange_sChange hz hz'
  · rw [cinner_ext5, star_zero, mul_zero, add_zero]; exact isHurwitz_sChange_uD hz
  · rw [cinner_ext5, zero_mul, add_zero, cinner_comm]
    exact isHurwitz_two_star (isHurwitz_sChange_uD hz')
  · rw [cinner_self_eq_coe, sum_normSq_uBase (Or.inr (Or.inr rfl)), Quaternion.coe_one, mul_one]
    exact isHurwitz_two

/-! ### The sixteen classes -/

theorem uD_edge (e : Fin 15) (h : ReflGen uBase (ext5 (uD (eSrc e).1 (eSrc e).2) half)) :
    ReflGen uBase (ext5 (uD (eDst e).1 (eDst e).2) half) := by
  set s : Fin 4 → ℍ := fun j => eSg e j * sType (eTy e) j
  have hs : ext5 s 0 ∈ uBase :=
    Or.inr (Or.inl ⟨eTy e, s, fun j => by rcases eSg_sign e j with h | h <;> simp [s, h], rfl⟩)
  have key : crefl (ext5 s 0) (ext5 (uD (eSrc e).1 (eSrc e).2) half) =
      ext5 (fun i => eEps e i * uD (eDst e).1 (eDst e).2 i) half := by
    rw [crefl_ext5, cinner_ext5, star_zero, mul_zero, add_zero, mul_zero, sub_zero]
    congr 1
    funext i
    rw [← edge_eq e i]
    rfl
  have := ReflGen.refl (ReflGen.base hs) h
  rw [key] at this
  refine ReflGen.signs cbasis_mem_uBase this fun j => ?_
  induction j using Fin.lastCases with
  | last => left; simp only [ext5_last]
  | cast i => rcases eEps_sign e i with h | h <;> simp [h]

theorem uD_reflGen (l t : Fin 4) : ReflGen uBase (ext5 (uD l t) half) := by
  have h00 : ReflGen uBase (ext5 (uD 0 0) half) := ReflGen.base (Or.inr (Or.inr rfl))
  have h32 : ReflGen uBase (ext5 (uD 3 2) half) := uD_edge 0 h00
  fin_cases l <;> fin_cases t
  exacts [h00, uD_edge 12 h32, uD_edge 14 h32, uD_edge 13 h32, uD_edge 11 h00, uD_edge 5 h00,
    uD_edge 2 h00, uD_edge 8 h00, uD_edge 10 h00, uD_edge 1 h00, uD_edge 4 h00, uD_edge 7 h00,
    uD_edge 9 h00, uD_edge 3 h00, h32, uD_edge 6 h00]

theorem reflGen_of_mem_uSet {w : Fin 5 → ℍ} (hw : w ∈ uSet) : ReflGen uBase w := by
  obtain ⟨q, hq, ⟨i, rfl⟩ | ⟨t, z, hz, rfl⟩ | ⟨l, t, z, hz, rfl⟩⟩ := hw
  · exact ReflGen.lsmul q hq (ReflGen.base (cbasis_mem_uBase i))
  · exact ReflGen.lsmul q hq (ReflGen.base (Or.inr (Or.inl ⟨t, z, hz, rfl⟩)))
  · refine ReflGen.lsmul q hq (ReflGen.signs cbasis_mem_uBase (uD_reflGen l t) fun j => ?_)
    induction j using Fin.lastCases with
    | last => left; simp only [ext5_last]
    | cast i => simpa using hz i

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **The group of `U`.** Let `f` be an orthonormal frame of five vectors spanning `V`. The
reflections in the vectors with coordinates in the system `U` of [Coh80, Table II] generate a
symplectic reflection group, and these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_uSet {f : Fin 5 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' uSet)) ∧
      fcomb J f '' uSet ⊆ roots2 J (reflClosure J (fcomb J f '' uSet)) :=
  isSymplecticReflectionGroup_of_integral (O := hurwitzRing) hf hspan (finite_hurwitzRing 4)
    (p := qbasis 2) (isHurwitz_qbasis 2) (by simp [qbasis, qJ, QuaternionicStructure.snd,
      Complex.ext_iff]) (normSq_qb 2) cbasis_mem_uBase (fun _ hb => sum_normSq_uBase hb)
    (fun _ ha _ hc => isHurwitz_uBase ha hc) fun _ hw => reflGen_of_mem_uSet hw

end Group

end SymplecticReflectionGroup
