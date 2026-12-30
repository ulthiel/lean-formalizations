/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwo

/-!
# Comparison with Cohen's Table II: the system `U`

The reflections in Cohen's root lines of `U` [Coh80, Table II] generate the group of the
coordinate system `U` in a suitable frame. The frame permutes the coordinates and multiplies them
by units.

This is the row `U` of the comparison with Cohen's table (`CohenTableTwo`). The verification is
our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {k : ℕ}


theorem ReflGen.trans' {B B' : Set (Fin k → ℍ)} (h : ∀ b ∈ B, ReflGen B' b) {w : Fin k → ℍ}
    (hw : ReflGen B w) : ReflGen B' w := by
  induction hw with
  | base hb => exact h _ hb
  | lsmul q hq _ ih => exact .lsmul q hq ih
  | refl _ _ iha ihc => exact .refl iha ihc

/-- `ω = (-1 + i + j + k)/2` [Coh80, Example 1.1]. -/
noncomputable def cohenOmega : ℍ := ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- The printed vectors `(0, 1, ω, ω, 1)`, `(0, 1, ωⁱ, ωᵏ, i)`, `(0, 1, ωʲ, ωⁱ, j)` and
`(0, 1, ωᵏ, ωʲ, k)` of `U` in [Coh80, Table II], where `xʸ = y x y⁻¹`. -/
noncomputable def cohenURow : Fin 4 → Fin 5 → ℍ :=
  ![![0, 1, cohenOmega, cohenOmega, 1],
    ![0, 1, qI * cohenOmega * star qI, qK * cohenOmega * star qK, qI],
    ![0, 1, qJ * cohenOmega * star qJ, qI * cohenOmega * star qI, qJ],
    ![0, 1, qK * cohenOmega * star qK, qJ * cohenOmega * star qJ, qK]]

/-- The root lines of `U` in [Coh80, Table II], spanned by `(2, 0, 0, 0, 0)` and the printed
vectors `cohenURow`, with arbitrary sign changes and cyclic permutations of the coordinates, each
divided by its norm `2`, in Cohen's coordinates. -/
def cohenU : Set (Fin 5 → ℍ) :=
  {w | (∃ s, w = cbasis s) ∨ ∃ m : Fin 4, ∃ c : Fin 5, ∃ ε : Fin 5 → ℍ, (∀ i, ε i ∈ phC2) ∧
    w = fun j => ε j * (half * cohenURow m (j + c))}

/-- The permutation of the coordinates in the frame used for `U`. -/
def uPi : Fin 5 → Fin 5 := ![0, 4, 3, 2, 1]

/-- The units in the frame used for `U`. -/
noncomputable def uUnit : Fin 5 → ℍ :=
  ![1, ⟨1 / 2, -1 / 2, -1 / 2, -1 / 2⟩, ⟨-1 / 2, -1 / 2, -1 / 2, 1 / 2⟩, qK, ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩]

/-- The monomial matrix of the change of frame for `U`. -/
noncomputable def uA : Fin 5 → Fin 5 → ℍ := fun j ν => if j = uPi ν then uUnit ν else 0

theorem coordChange_uA (w : Fin 5 → ℍ) : coordChange uA w = fun ν => w (uPi ν) * uUnit ν := by
  funext ν; simp [coordChange, uA]

theorem uA_row (j l : Fin 5) : ∑ ν, uA j ν * star (uA l ν) = if j = l then 1 else 0 := by
  fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_five, uA, uPi] <;> ext <;>
    simp [uUnit, qK] <;> norm_num

theorem uA_col (ν μ : Fin 5) : ∑ l, star (uA l μ) * uA l ν = if ν = μ then 1 else 0 := by
  fin_cases ν <;> fin_cases μ <;> simp [Fin.sum_univ_five, uA, uPi] <;> ext <;>
    simp [uUnit, qK] <;> norm_num



theorem half_eq_two (y : ℍ) : 2 * y * half = y := by
  rw [(Commute.ofNat_left 2 y).eq, mul_assoc, half, two_coe, ← Quaternion.coe_mul]; norm_num

theorem normSq_two_mul_quarter {y : ℍ} (hn : normSq y = 1 / 4) : normSq (2 * y) = 1 := by
  rw [map_mul, two_coe, normSq_coe, hn]; norm_num

theorem star_two_mul_self {y : ℍ} (hn : normSq y = 1 / 4) : star (2 * y) * y = half := by
  rw [star_mul, show star (2 : ℍ) = 2 from star_ofNat 2, (Commute.ofNat_right (star y) 2).eq,
    mul_assoc, star_mul_self, hn, two_coe, ← Quaternion.coe_mul, half]; norm_num

/-- A vector `y` with `|y₄|² = 1/4` lies in `U` if `(2 ȳ₄ yᵢ)ᵢ` is a sign change of a class. -/
theorem mem_uSet_half {y : Fin 5 → ℍ} (hn : normSq (y 4) = 1 / 4) (l t : Fin 4)
    (h : IsUChange l t fun i => star (2 * y 4) * y i.castSucc) : y ∈ uSet := by
  have hq := normSq_two_mul_quarter hn
  refine ⟨2 * y 4, hq, Or.inr (Or.inr ⟨l, t, _, h, funext fun j => ?_⟩)⟩
  induction j using Fin.lastCases with
  | last => rw [ext5_last]; exact (half_eq_two (y 4)).symm
  | cast i =>
    rw [ext5_castSucc, ← mul_assoc, self_mul_star, hq, Quaternion.coe_one, one_mul]

/-- A vector `y` with `y₄ = 0` and `|y₀|² = 1/4` lies in `U` if `(-2 ȳ₀ yᵢ)ᵢ` is a sign change of
a type of `S₁`. -/
theorem mem_uSet_zero {y : Fin 5 → ℍ} (hn : normSq (y 0) = 1 / 4) (h4 : y 4 = 0) (t : Fin 4)
    (h : IsSChange t fun i => star (-(2 * y 0)) * y i.castSucc) : y ∈ uSet := by
  have hq : normSq (-(2 * y 0)) = 1 := by rw [normSq_neg]; exact normSq_two_mul_quarter hn
  refine ⟨-(2 * y 0), hq, Or.inr (Or.inl ⟨t, _, h, funext fun j => ?_⟩)⟩
  induction j using Fin.lastCases with
  | last => rw [ext5_last, mul_zero]; exact h4
  | cast i =>
    rw [ext5_castSucc, ← mul_assoc, self_mul_star, hq, Quaternion.coe_one, one_mul]

theorem mem_unitHull_half {y : Fin 5 → ℍ} {Y : Set (Fin 5 → ℍ)} (hn : normSq (y 4) = 1 / 4)
    (hy : y ∈ Y) : ext5 (fun i => star (2 * y 4) * y i.castSucc) half ∈ unitHull Y := by
  refine ⟨star (2 * y 4), by rw [normSq_star, normSq_two_mul_quarter hn], y, hy,
    funext fun j => ?_⟩
  induction j using Fin.lastCases with
  | last => rw [ext5_last]; exact (star_two_mul_self hn).symm
  | cast i => rw [ext5_castSucc]

theorem mem_unitHull_zero {y : Fin 5 → ℍ} {Y : Set (Fin 5 → ℍ)} (hn : normSq (y 0) = 1 / 4)
    (h4 : y 4 = 0) (hy : y ∈ Y) :
    ext5 (fun i => star (-(2 * y 0)) * y i.castSucc) 0 ∈ unitHull Y := by
  refine ⟨star (-(2 * y 0)), by rw [normSq_star, normSq_neg, normSq_two_mul_quarter hn], y, hy,
    funext fun j => ?_⟩
  induction j using Fin.lastCases with
  | last => rw [ext5_last]; exact (by rw [show y (Fin.last 4) = y 4 from rfl, h4, mul_zero])
  | cast i => rw [ext5_castSucc]

/-- The image of the printed vector `m` of `U`, cyclically permuted by `c`. -/
noncomputable def uImg (m : Fin 4) (c : Fin 5) : Fin 5 → ℍ :=
  coordChange uA (cconj fun j => half * cohenURow m (j + c))

/-- The image of the printed vector `m` of `U`, cyclically permuted by `c` and with signs `ε`. -/
noncomputable def uImgS (m : Fin 4) (c : Fin 5) (ε : Fin 5 → ℍ) : Fin 5 → ℍ :=
  coordChange uA (cconj fun j => ε j * (half * cohenURow m (j + c)))

/-- Decides an identity of explicit quaternions with rational coordinates. -/
local macro "unum" : tactic => `(tactic| ((simp [uImg, coordChange_uA, cconj, cohenURow,
  uImgS, cbasis, cohenOmega, half, uPi, uUnit, uD, sType, qI, qJ, qK, Quaternion.ext_iff, normSq_def',
  Quaternion.coe_mul_eq_smul, two_mul, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat,
  QuaternionAlgebra.imK_ofNat, -Quaternion.coe_inv, -Quaternion.coe_div] <;> norm_num) <;>
  done))

local macro "uchk" : tactic => `(tactic| (intro i; fin_cases i <;> first | (left; unum) | (right; unum)))

set_option maxHeartbeats 40000000 in
/-- The images of the printed vectors of `U` lie in `U`; the class or type of each is given. -/
theorem uImg_mem (m : Fin 4) (c : Fin 5) : uImg m c ∈ uSet := by
  fin_cases m <;> fin_cases c
  · exact mem_uSet_half (l := 0) (t := 0) (by unum) (by uchk)
  · exact mem_uSet_half (l := 1) (t := 2) (by unum) (by uchk)
  · exact mem_uSet_half (l := 2) (t := 1) (by unum) (by uchk)
  · exact mem_uSet_half (l := 3) (t := 2) (by unum) (by uchk)
  · exact mem_uSet_zero (t := 0) (by unum) (by unum) (by uchk)
  · exact mem_uSet_half (l := 0) (t := 1) (by unum) (by uchk)
  · exact mem_uSet_half (l := 1) (t := 3) (by unum) (by uchk)
  · exact mem_uSet_half (l := 2) (t := 2) (by unum) (by uchk)
  · exact mem_uSet_half (l := 3) (t := 1) (by unum) (by uchk)
  · exact mem_uSet_zero (t := 2) (by unum) (by unum) (by uchk)
  · exact mem_uSet_half (l := 0) (t := 2) (by unum) (by uchk)
  · exact mem_uSet_half (l := 1) (t := 1) (by unum) (by uchk)
  · exact mem_uSet_half (l := 2) (t := 0) (by unum) (by uchk)
  · exact mem_uSet_half (l := 3) (t := 0) (by unum) (by uchk)
  · exact mem_uSet_zero (t := 1) (by unum) (by unum) (by uchk)
  · exact mem_uSet_half (l := 0) (t := 3) (by unum) (by uchk)
  · exact mem_uSet_half (l := 1) (t := 0) (by unum) (by uchk)
  · exact mem_uSet_half (l := 2) (t := 3) (by unum) (by uchk)
  · exact mem_uSet_half (l := 3) (t := 3) (by unum) (by uchk)
  · exact mem_uSet_zero (t := 3) (by unum) (by unum) (by uchk)


/-- The vectors from which the lines of `U` are obtained in the comparison: the frame vectors, the
four types of `S₁` and one class. -/
def u1Base : Set (Fin 5 → ℍ) :=
  {w | (∃ i, w = cbasis i) ∨ (∃ t, w = ext5 (sType t) 0) ∨ w = ext5 (uD 0 0) half}

theorem u1Base_subset_uBase : u1Base ⊆ uBase := by
  rintro _ (⟨i, rfl⟩ | ⟨t, rfl⟩ | rfl)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨t, _, isSChange_sType t, rfl⟩)
  · exact Or.inr (Or.inr rfl)

theorem reflGen_u1Base_of_uBase {w : Fin 5 → ℍ} (hw : w ∈ uBase) : ReflGen u1Base w := by
  have hc : ∀ i, cbasis i ∈ u1Base := fun i => Or.inl ⟨i, rfl⟩
  rcases hw with ⟨i, rfl⟩ | ⟨t, z, hz, rfl⟩ | rfl
  · exact .base (hc i)
  · refine ReflGen.signs hc (.base (Or.inr (Or.inl ⟨t, rfl⟩))) fun j => ?_
    induction j using Fin.lastCases with
    | last => left; simp only [ext5_last]
    | cast i => simpa using hz i
  · exact .base (Or.inr (Or.inr rfl))

theorem reflGen_u1Base {w : Fin 5 → ℍ} (hw : w ∈ uSet) : ReflGen u1Base w :=
  ReflGen.trans' (fun _ hb => reflGen_u1Base_of_uBase hb) (reflGen_of_mem_uSet hw)

theorem u1Base_subset_unitHull_uSet : u1Base ⊆ unitHull uSet := by
  intro b hb
  refine ⟨1, map_one _, b, ⟨1, map_one _, ?_⟩, by simp⟩
  rcases hb with ⟨i, rfl⟩ | ⟨t, rfl⟩ | rfl
  · exact Or.inl ⟨i, by simp⟩
  · exact Or.inr (Or.inl ⟨t, _, isSChange_sType t, by simp⟩)
  · exact Or.inr (Or.inr ⟨0, 0, _, fun _ => Or.inl rfl, by simp⟩)

theorem uImgS_mem (m : Fin 4) (c : Fin 5) (ε : Fin 5 → ℍ) (hε : ∀ i, ε i ∈ phC2) :
    uImgS m c ε ∈ coordChange uA '' (cconj '' cohenU) :=
  ⟨_, ⟨_, Or.inr ⟨m, c, ε, hε, rfl⟩, rfl⟩, rfl⟩

theorem cohenU_reflGen {w : Fin 5 → ℍ} (hw : w ∈ coordChange uA '' (cconj '' cohenU)) :
    ReflGen u1Base w := by
  obtain ⟨_, ⟨_, ⟨s, rfl⟩ | ⟨m, c, ε, hε, rfl⟩, rfl⟩, rfl⟩ := hw
  · refine reflGen_u1Base ⟨uUnit (uPi s), ?_, Or.inl ⟨uPi s, funext fun ν => ?_⟩⟩
    all_goals fin_cases s
    all_goals try fin_cases ν
    all_goals unum
  · refine ReflGen.signs (fun i => Or.inl ⟨i, rfl⟩) (reflGen_u1Base (uImg_mem m c)) fun ν => ?_
    rcases mem_phC2_iff.mp (hε (uPi ν)) with h | h <;> simp [uImg, coordChange_uA, cconj, h]

theorem ext5_congr {a b : Fin 4 → ℍ} {x y : ℍ} (h : ∀ i, a i = b i) (hxy : x = y) :
    ext5 a x = ext5 b y := by rw [funext h, hxy]

set_option maxHeartbeats 4000000 in
theorem u1Base_subset_image : u1Base ⊆ unitHull (coordChange uA '' (cconj '' cohenU)) := by
  have h1 : (1 : ℍ) ∈ phC2 := Or.inl rfl
  have hm : (-1 : ℍ) ∈ phC2 := Or.inr rfl
  rintro _ (⟨i, rfl⟩ | ⟨t, rfl⟩ | rfl)
  · refine ⟨star (uUnit i), ?_, _, ⟨_, ⟨cbasis (uPi i), Or.inl ⟨_, rfl⟩, rfl⟩, rfl⟩,
      funext fun ν => ?_⟩
    all_goals fin_cases i
    all_goals try fin_cases ν
    all_goals unum
  · fin_cases t
    · have := mem_unitHull_zero (y := uImgS 0 4 ![1, 1, -1, -1, -1]) (by unum) (by unum)
        (uImgS_mem _ _ _ fun i => by fin_cases i <;> simp [h1, hm])
      convert this using 1; exact ext5_congr (fun i => by fin_cases i <;> unum) rfl
    · have := mem_unitHull_zero (y := uImgS 2 4 ![1, 1, -1, -1, 1]) (by unum) (by unum)
        (uImgS_mem _ _ _ fun i => by fin_cases i <;> simp [h1, hm])
      convert this using 1; exact ext5_congr (fun i => by fin_cases i <;> unum) rfl
    · have := mem_unitHull_zero (y := uImgS 1 4 ![1, 1, 1, 1, -1]) (by unum) (by unum)
        (uImgS_mem _ _ _ fun i => by fin_cases i <;> simp [h1, hm])
      convert this using 1; exact ext5_congr (fun i => by fin_cases i <;> unum) rfl
    · have := mem_unitHull_zero (y := uImgS 3 4 ![1, 1, 1, 1, -1]) (by unum) (by unum)
        (uImgS_mem _ _ _ fun i => by fin_cases i <;> simp [h1, hm])
      convert this using 1; exact ext5_congr (fun i => by fin_cases i <;> unum) rfl
  · have := mem_unitHull_half (y := uImgS 0 0 ![1, 1, -1, -1, -1]) (by unum)
      (uImgS_mem _ _ _ fun i => by fin_cases i <;> simp [h1, hm])
    convert this using 1; exact ext5_congr (fun i => by fin_cases i <;> unum) rfl

section GroupU

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **Cohen's `U`.** Let `f` be an orthonormal frame of five vectors spanning `V`. There is an
orthonormal frame `g` spanning `V` such that the reflections in the vectors with coordinates in
Cohen's root lines of `U` [Coh80, Table II] with respect to `f` generate the group of the
coordinate system `U` with respect to `g`. -/
theorem reflClosure_cohenU {f : Fin 5 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    ∃ g : Fin 5 → V, (∀ i j, J.qinner (g i) (g j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J g v = v) ∧
      reflClosure J (fcomb J f '' (cconj '' cohenU)) = reflClosure J (fcomb J g '' uSet) :=
  ⟨_, frameChange_orthonormal hf uA_col, frameChange_span uA_row hf hspan uA_col,
    reflClosure_eq_of_frameChange' uA_row hf hspan uA_col
      (fun _ hb => sum_normSq_uBase (u1Base_subset_uBase hb)) (fun _ hw => reflGen_u1Base hw)
      u1Base_subset_unitHull_uSet (fun _ hw => cohenU_reflGen hw) u1Base_subset_image⟩

end GroupU

end SymplecticReflectionGroup
