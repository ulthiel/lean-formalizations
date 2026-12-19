/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.HalfAnglePrimitive
public import Ulthiel.SymplecticReflectionGroup.Classification.FrameArith

/-!
# Roots at angle `1/2`: a spanning `B`-frame

Let `G` be a primitive symplectic reflection group on `V` with `dim_ℂ V > 4`, and suppose that
two of its roots have angle `1/2`. By `SymplecticReflectionGroup.hasB3_of_half` the roots contain
a `B₃`-frame. This file shows that a maximal `B`-frame of roots has three or four vectors and
spans `V`; in particular `dim_ℂ V ≤ 8` (`SymplecticReflectionGroup.finrank_le_eight`).

The tool is the following observation. Let `f` be an orthonormal family of roots and `x` a root
with coordinates `xᵢ = ⟨fᵢ, x⟩`. For a finite set `S` of indices, the product of the reflections
in the `fᵢ`, `i ∈ S`, maps `x` to `x - 2 ∑_{i ∈ S} xᵢ fᵢ`, whose inner product with `x` is the
real number `1 - 2 ∑_{i ∈ S} |xᵢ|²`. So the square of this number is an angle
(`SymplecticReflectionGroup.isAngle_partial`). This is the quaternionic form of an observation
used by Lehrer and Taylor for line systems.

Take a maximal `B`-frame of roots `f₀, …, f_{k-1}`, so `k ≥ 3`. Since also `(xₗ ± xⱼ)/√2` are
coordinates of `x` with respect to roots, a coordinate next to a zero coordinate has squared norm
`0, 1/2` or `1`. If every coordinate of every root is of this form, maximality leaves only roots
orthogonal to the frame, multiples of an `fₗ` and roots `a fₗ + b fₘ` with `|a|² = |b|² = 1/2`;
then `G` would be imprimitive. Hence some root has a coordinate of another squared norm; all its
coordinates are nonzero, and the arithmetic of `SymplecticReflectionGroup.false_of_five` gives
`k ≤ 4`. By `SymplecticReflectionGroup.triple_cases`, a root with all coordinates nonzero lies in
the span `W` of the frame unless `k = 3` and all its coordinates have squared norm `1/4`
(`SymplecticReflectionGroup.IsBFrame.trichotomy`).

Such a root `z` does not exist. By the diagonal roots, with `zᵢ = ⟨fᵢ, z⟩`, `Re(z₀ z̄₂)` is `0` or `±1/4`. In the
second case `z₂ = ±z₀`, and the reflection of `(f₀ ± f₂)/√2` in `z` is a root whose only nonzero
coordinate is the middle one, of squared norm `1/2`; it would extend the frame. In the first
case three reflections in `f₀`, `(f₀ + f₂)/√2` and `f₁` produce such a root as well
(`SymplecticReflectionGroup.false_of_mixed`). Hence every root lies in `W` or is orthogonal to
it, and `W = V` (`SymplecticReflectionGroup.exists_bFrame_of_half`).

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). Apart from the observation above,
the arguments are our own.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure Submodule UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup


/-- If `1/4 + t` and `1/4 - t` are angles, then `t ∈ {0, ±1/4}`. -/
theorem quarter_pm_cases {t : ℝ} (h1 : IsAngle (1 / 4 + t)) (h2 : IsAngle (1 / 4 - t)) :
    t = 0 ∨ t = 1 / 4 ∨ t = -1 / 4 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases h1 with h | h | h | h | h | h <;>
  rcases isAngle_cases h2 with h' | h' | h' | h' | h' | h' <;>
  first
  | (left; linarith) | (right; left; linarith) | (right; right; linarith)

theorem re_mul_star_comm (a b : ℍ) : (a * star b).re = (b * star a).re := by
  rw [← Quaternion.re_star, star_mul, star_star]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
variable {R : Set V} {ι : Type*} [DecidableEq ι]

theorem qsmul_two (v : V) : J.qsmul 2 v = v + v := by
  rw [show (2 : ℍ) = 1 + 1 by norm_num, add_qsmul, one_qsmul]

theorem qrefl_isq_minus {a b : V} (hbb : J.qinner b b = 1) (hba : J.qinner b a = 0) :
    qrefl J b (J.qsmul isq (a + b)) = J.qsmul isq (a - b) := by
  rw [qrefl, qinner_qsmul_right, qinner_add_right, hba, hbb, zero_add, mul_one, mul_qsmul,
    qsmul_two, qsmul_add, qsmul_sub]
  abel

/-- The three roots of `HasB3` form a `B`-frame. -/
theorem HasB3.bFrame (hR : IsRootSystem J R) (h : HasB3 J R) :
    ∃ f : Fin 3 → V, IsBFrame J R f ∧ ∀ i, f i ∈ R := by
  obtain ⟨g, hgR, horth, hplus⟩ := h
  have horth' : ∀ i j, J.qinner (g i) (g j) = if i = j then 1 else 0 := fun i j => by
    split_ifs with hij
    · subst hij; exact hR.qinner_self (hgR i)
    · exact horth i j hij
  refine ⟨g, ⟨horth', fun i j hij => hplus i j hij, fun i j hij => ?_⟩, hgR⟩
  rw [← qrefl_isq_minus (hR.qinner_self (hgR j)) (horth j i (Ne.symm hij))]
  exact hR.qrefl_mem _ (hgR j) _ (hplus i j hij)

theorem sum_eq_of_fproj [Fintype ι] {f : ι → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hR : IsRootSystem J R) {x : V}
    (hx : x ∈ R) (h : fproj J f x = x) : ∑ i, normSq (J.qinner (f i) x) = 1 := by
  have := norm_sub_fproj_sq hf x
  rw [h, sub_self, norm_zero, hR.norm_eq x hx] at this
  linarith

/-- The vector `x - 2 ∑_{i ∈ S} ⟨fᵢ, x⟩ fᵢ`. -/
noncomputable def signFlip (J : QuaternionicStructure V) (f : ι → V) (S : Finset ι) (x : V) : V :=
  x - ∑ i ∈ S, J.qsmul (2 * J.qinner (f i) x) (f i)

theorem coe_finset_sum (S : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ S, g i : ℝ) : ℍ) = ∑ i ∈ S, ((g i : ℝ) : ℍ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Quaternion.coe_add, ih]

section Flip

variable {f : ι → V}

variable (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

theorem qinner_signFlip_of_notMem {S : Finset ι} {j : ι} (hj : j ∉ S) (x : V) :
    J.qinner (f j) (signFlip J f S x) = J.qinner (f j) x := by
  rw [signFlip, qinner_sub_right, qinner_sum_right]
  rw [Finset.sum_eq_zero fun i hi => by
    rw [qinner_qsmul_right, hf, ite_eq_right (fun h => hj (by rw [h]; exact hi)), mul_zero],
    sub_zero]

/-- **Sign changes.** The product of the reflections in the `fᵢ`, `i ∈ S`, maps a root `x` to
the root `x - 2 ∑_{i ∈ S} xᵢ fᵢ`. -/
theorem signFlip_mem (hR : IsRootSystem J R) (hfR : ∀ i, f i ∈ R) (S : Finset ι) {x : V}
    (hx : x ∈ R) : signFlip J f S x ∈ R := by
  induction S using Finset.induction_on with
  | empty => simpa [signFlip] using hx
  | insert j S hj ih =>
    have e : signFlip J f (insert j S) x = qrefl J (f j) (signFlip J f S x) := by
      rw [qrefl, qinner_signFlip_of_notMem hf hj, signFlip, signFlip, Finset.sum_insert hj]
      abel
    rw [e]
    exact hR.qrefl_mem _ (hfR j) _ ih

omit hf in
theorem qinner_signFlip (hR : IsRootSystem J R) (S : Finset ι) {x : V} (hx : x ∈ R) :
    J.qinner x (signFlip J f S x) =
      ((1 - 2 * ∑ i ∈ S, normSq (J.qinner (f i) x) : ℝ) : ℍ) := by
  rw [signFlip, qinner_sub_right, hR.qinner_self hx, qinner_sum_right]
  rw [show ∑ i ∈ S, J.qinner x (J.qsmul (2 * J.qinner (f i) x) (f i)) =
      ((2 * ∑ i ∈ S, normSq (J.qinner (f i) x) : ℝ) : ℍ) by
    rw [Finset.mul_sum, coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [qinner_qsmul_right, J.qinner_comm (f i) x, mul_assoc, Quaternion.self_mul_star]
      rw [Quaternion.coe_mul, ← two_eq_coe]]
  push_cast; ring_nf

/-- **Partial sums.** For a root `x` and a finite set `S` of indices, the square of
`1 - 2 ∑_{i ∈ S} |⟨fᵢ, x⟩|²` is an angle. -/
theorem isAngle_partial (hR : IsRootSystem J R) (hfR : ∀ i, f i ∈ R) (S : Finset ι) {x : V}
    (hx : x ∈ R) : IsAngle ((1 - 2 * ∑ i ∈ S, normSq (J.qinner (f i) x)) ^ 2) := by
  have h := hR.angle x hx _ (signFlip_mem hf hR hfR S hx)
  rwa [qinner_signFlip (f := f) hR S hx, Quaternion.normSq_coe] at h

end Flip

/-! ### Roots and a `B`-frame of roots -/

section BFrame

variable {k : ℕ} {f : Fin k → V}

theorem IsBFrame.isAngle_diag (hR : IsRootSystem J R) (hf : IsBFrame J R f) {l j : Fin k}
    (hlj : l ≠ j) {x : V} (hx : x ∈ R) :
    IsAngle (normSq (J.qinner (f l) x + J.qinner (f j) x) / 2) := by
  have := hR.angle _ (hf.plus hlj) x hx
  rwa [qinner_isq_left, normSq_mul_isq] at this

theorem IsBFrame.isAngle_diag_sub (hR : IsRootSystem J R) (hf : IsBFrame J R f) {l j : Fin k}
    (hlj : l ≠ j) {x : V} (hx : x ∈ R) :
    IsAngle (normSq (J.qinner (f l) x - J.qinner (f j) x) / 2) := by
  have := hR.angle _ (hf.minus hlj) x hx
  rwa [qinner_isq_left_sub, normSq_mul_isq] at this

/-- A coordinate of a root next to a zero coordinate has squared norm `0`, `1/2` or `1`. -/
theorem IsBFrame.coord_of_zero (hR : IsRootSystem J R) (hf : IsBFrame J R f)
    (hfR : ∀ i, f i ∈ R) {l j : Fin k} (hlj : l ≠ j) {x : V} (hx : x ∈ R)
    (hj : J.qinner (f j) x = 0) :
    normSq (J.qinner (f l) x) = 0 ∨ normSq (J.qinner (f l) x) = 1 / 2 ∨
      normSq (J.qinner (f l) x) = 1 := by
  have h := hf.isAngle_diag hR hlj hx
  rw [hj, add_zero] at h
  exact half_cases (hR.angle _ (hfR l) x hx) h

/-- A `B`-frame of roots extends by a root with a single nonzero coordinate, of squared norm
`1/2`. -/
theorem IsBFrame.extend_mem (hR : IsRootSystem J R) (hf : IsBFrame J R f) (hfR : ∀ i, f i ∈ R)
    (hk : 2 ≤ k) {x : V} (hx : x ∈ R) (i : Fin k) (hxi : normSq (J.qinner (f i) x) = 1 / 2)
    (hxl : ∀ l, l ≠ i → J.qinner (f l) x = 0) :
    ∃ f' : Fin (k + 1) → V, IsBFrame J R f' ∧ ∀ j, f' j ∈ R := by
  obtain ⟨y, hyd, hf'⟩ := hf.extend hR hk hx i hxi hxl
  have hiy : J.qinner (f i) y = 0 := by
    have := hf'.orth (Fin.castSucc i) (Fin.last k)
    simpa [(Fin.castSucc_lt_last i).ne] using this
  have hny : -y ∈ R := by
    rw [← qrefl_plus_left (hf.qinner_self i) hiy]
    exact hR.qrefl_mem _ (hyd i) _ (hfR i)
  refine ⟨_, hf', fun j => Fin.lastCases ?_ (fun j => by simpa using hfR j) j⟩
  have := hR.qsmul_mem _ hny (-1) (by simp)
  simpa [neg_qsmul] using this

theorem sum_five_le {k : ℕ} (hk : 5 ≤ k) {m : Fin k → ℝ} (hm : ∀ i, 0 ≤ m i) :
    m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ + m ⟨3, by omega⟩ + m ⟨4, by omega⟩ ≤
      ∑ i, m i := by
  have e : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} :
      Finset (Fin k)), m i =
      m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ + m ⟨3, by omega⟩ + m ⟨4, by omega⟩ := by
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff])]
    ring
  rw [← e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hm i

variable (hR : IsRootSystem J R) (hf : IsBFrame J R f) (hfR : ∀ i, f i ∈ R)
include hR hf hfR

theorem IsBFrame.isAngle_pair {x : V} (hx : x ∈ R) {a b : Fin k} (hab : a ≠ b) :
    IsAngle ((1 - 2 * (normSq (J.qinner (f a) x) + normSq (J.qinner (f b) x))) ^ 2) := by
  have := isAngle_partial hf.orth hR hfR {a, b} hx
  rwa [Finset.sum_pair hab] at this

omit hfR in
theorem IsBFrame.sum_le {x : V} (hx : x ∈ R) : ∑ i, normSq (J.qinner (f i) x) ≤ 1 := by
  have := sum_normSq_le hf.orth x
  rwa [hR.norm_eq x hx, one_pow] at this

/-- **Full support.** If a coordinate of a root has squared norm other than `0, 1/2, 1`, then
all coordinates are nonzero and the frame has at most four vectors. -/
theorem IsBFrame.full {x : V} (hx : x ∈ R) {l : Fin k}
    (hl : ¬ (normSq (J.qinner (f l) x) = 0 ∨ normSq (J.qinner (f l) x) = 1 / 2 ∨
      normSq (J.qinner (f l) x) = 1)) :
    (∀ j, J.qinner (f j) x ≠ 0) ∧ k ≤ 4 := by
  have hne : ∀ j, J.qinner (f j) x ≠ 0 := by
    intro j hj
    by_cases hjl : j = l
    · subst hjl; exact hl (Or.inl (by rw [hj, _root_.map_zero]))
    · exact hl (hf.coord_of_zero hR hfR (Ne.symm hjl) hx hj)
  refine ⟨hne, ?_⟩
  by_contra hk
  push Not at hk
  have hpos : ∀ j, 0 < normSq (J.qinner (f j) x) := fun j =>
    lt_of_le_of_ne normSq_nonneg fun h => hne j (normSq_eq_zero.mp h.symm)
  have hA : ∀ j, IsAngle (normSq (J.qinner (f j) x)) := fun j => hR.angle _ (hfR j) x hx
  have hp := fun a b (h : a ≠ b) => hf.isAngle_pair hR hfR hx h
  have h5 := (sum_five_le hk fun j => normSq_nonneg (a := J.qinner (f j) x)).trans
    (hf.sum_le hR hx)
  exact false_of_five (hA _) (hA _) (hA _) (hA _) (hA _) (hpos _) (hpos _) (hpos _) (hpos _)
    (hpos _) (hp _ _ (by simp [Fin.ext_iff])) (hp _ _ (by simp [Fin.ext_iff]))
    (hp _ _ (by simp [Fin.ext_iff])) (hp _ _ (by simp [Fin.ext_iff]))
    (hp _ _ (by simp [Fin.ext_iff])) (hp _ _ (by simp [Fin.ext_iff]))
    (hp _ _ (by simp [Fin.ext_iff])) (hp _ _ (by simp [Fin.ext_iff]))
    (hp _ _ (by simp [Fin.ext_iff])) (hp _ _ (by simp [Fin.ext_iff])) h5

omit hfR in
theorem IsBFrame.fproj_of_sum {x : V} (hx : x ∈ R) (h : ∑ i, normSq (J.qinner (f i) x) = 1) :
    fproj J f x = x := by
  have := norm_sub_fproj_sq hf.orth x
  rw [hR.norm_eq x hx, one_pow, h, sub_self] at this
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))).symm

/-- **Roots without large coordinates.** For a maximal `B`-frame of roots, a root all of whose
coordinates have squared norm `0, 1/2, 1` is orthogonal to the frame, or a multiple of a frame
vector, or of the form `a fₗ + b fₘ` with `|a|² = |b|² = 1/2`. -/
theorem IsBFrame.small_cases (hk : 2 ≤ k)
    (hmax : ¬ ∃ f' : Fin (k + 1) → V, IsBFrame J R f' ∧ ∀ j, f' j ∈ R) {x : V} (hx : x ∈ R)
    (hs : ∀ l, normSq (J.qinner (f l) x) = 0 ∨ normSq (J.qinner (f l) x) = 1 / 2 ∨
      normSq (J.qinner (f l) x) = 1) :
    (∀ i, J.qinner (f i) x = 0) ∨ (fproj J f x = x ∧
      ((∃ l, normSq (J.qinner (f l) x) = 1 ∧ ∀ i, i ≠ l → J.qinner (f i) x = 0) ∨
        ∃ l m, l ≠ m ∧ normSq (J.qinner (f l) x) = 1 / 2 ∧ normSq (J.qinner (f m) x) = 1 / 2 ∧
          ∀ i, i ≠ l → i ≠ m → J.qinner (f i) x = 0)) := by
  set m : Fin k → ℝ := fun i => normSq (J.qinner (f i) x) with hmdef
  have hm0 : ∀ i, 0 ≤ m i := fun i => normSq_nonneg
  have hsum : ∑ i, m i ≤ 1 := hf.sum_le hR hx
  have hzero : ∀ i, m i = 0 → J.qinner (f i) x = 0 := fun i h => normSq_eq_zero.mp h
  by_cases hall : ∀ i, m i = 0
  · exact Or.inl fun i => hzero i (hall i)
  right
  push Not at hall
  obtain ⟨l, hl⟩ := hall
  have hle1 : ∀ j, j ≠ l → m l + m j ≤ 1 := fun j hj => (sum_two_le hm0 hj.symm).trans hsum
  rcases hs l with h | h | h
  · exact absurd h hl
  · by_cases hj : ∃ j, j ≠ l ∧ m j ≠ 0
    · obtain ⟨j, hjl, hj0⟩ := hj
      have hjh : m j = 1 / 2 := by
        rcases hs j with h' | h' | h'
        · exact absurd h' hj0
        · exact h'
        · linarith [hle1 j hjl]
      have hrest : ∀ i, i ≠ l → i ≠ j → m i = 0 := fun i hil hij => by
        have := (sum_three_le hm0 hjl.symm hil.symm hij.symm).trans hsum
        linarith [hm0 i]
      have hs1 : ∑ i, m i = 1 := by
        rw [show (1 : ℝ) = m l + m j by rw [show m l = 1 / 2 from h, hjh]; norm_num,
          ← Finset.sum_pair hjl.symm]
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hrest i hi.1 hi.2
      exact ⟨hf.fproj_of_sum hR hx hs1, Or.inr ⟨l, j, hjl.symm, h, hjh,
        fun i hil hij => hzero i (hrest i hil hij)⟩⟩
    · push Not at hj
      exact (hmax (hf.extend_mem hR hfR hk hx l h fun i hi => hzero i (hj i hi))).elim
  · have hrest : ∀ i, i ≠ l → m i = 0 := fun i hi => by linarith [hle1 i hi, hm0 i]
    have hs1 : ∑ i, m i = 1 := by
      rw [Finset.sum_eq_single l (fun i _ hi => hrest i hi) (by simp)]; exact h
    exact ⟨hf.fproj_of_sum hR hx hs1, Or.inl ⟨l, h, fun i hi => hzero i (hrest i hi)⟩⟩

/-- **Roots with full support.** A root with all coordinates nonzero lies in the span of the
frame, unless the frame has three vectors and all coordinates have squared norm `1/4`. -/
theorem IsBFrame.full_sum (hk3 : 3 ≤ k) (hk4 : k ≤ 4) {x : V} (hx : x ∈ R)
    (hne : ∀ j, J.qinner (f j) x ≠ 0) :
    ∑ i, normSq (J.qinner (f i) x) = 1 ∨ (k = 3 ∧ ∀ i, normSq (J.qinner (f i) x) = 1 / 4) := by
  have hpos : ∀ j, 0 < normSq (J.qinner (f j) x) := fun j =>
    lt_of_le_of_ne normSq_nonneg fun h => hne j (normSq_eq_zero.mp h.symm)
  have hA : ∀ j, IsAngle (normSq (J.qinner (f j) x)) := fun j => hR.angle _ (hfR j) x hx
  have hp := fun a b (h : a ≠ b) => hf.isAngle_pair hR hfR hx h
  have hsum := hf.sum_le hR hx
  have htri : ∀ a b c : Fin k, a ≠ b → a ≠ c → b ≠ c → IsAngle ((1 - 2 *
      (normSq (J.qinner (f a) x) + normSq (J.qinner (f b) x) + normSq (J.qinner (f c) x))) ^ 2) := by
    intro a b c hab hac hbc
    have := isAngle_partial hf.orth hR hfR {a, b, c} hx
    rwa [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc] at this
  have hlt : ∀ a, normSq (J.qinner (f a) x) < 1 := fun a => by
    obtain ⟨b, hb⟩ := exists_third (k := k) hk3 a a
    linarith [sum_two_le (fun j => normSq_nonneg (a := J.qinner (f j) x)) hb.1.symm, hpos b]
  rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
  · rw [Fin.sum_univ_three]
    rcases triple_cases (hA 0) (hA 1) (hA 2) (hpos 0) (hpos 1) (hpos 2) (hlt 0) (hlt 1) (hlt 2)
      (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 1 2 (by decide))
      (htri 0 1 2 (by decide) (by decide) (by decide)) (by rwa [Fin.sum_univ_three] at hsum)
      with h | ⟨h0, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, fun i => by fin_cases i <;> assumption⟩
  · left
    rw [Fin.sum_univ_four] at hsum ⊢
    rcases triple_cases (hA 0) (hA 1) (hA 2) (hpos 0) (hpos 1) (hpos 2) (hlt 0) (hlt 1) (hlt 2)
      (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 1 2 (by decide))
      (htri 0 1 2 (by decide) (by decide) (by decide)) (by linarith [hpos 3])
      with h | ⟨h0, h1, h2⟩
    · linarith [hpos 3]
    rcases triple_cases (hA 1) (hA 2) (hA 3) (hpos 1) (hpos 2) (hpos 3) (hlt 1) (hlt 2) (hlt 3)
      (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide))
      (htri 1 2 3 (by decide) (by decide) (by decide)) (by linarith [hpos 0])
      with h | ⟨-, -, h3⟩
    · linarith
    · linarith

/-- **Roots relative to a maximal `B`-frame.** For a maximal `B`-frame of three or four roots,
every root is orthogonal to the frame, or lies in its span, or the frame has three vectors and
all coordinates of the root have squared norm `1/4`. -/
theorem IsBFrame.trichotomy (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (hmax : ¬ ∃ f' : Fin (k + 1) → V, IsBFrame J R f' ∧ ∀ j, f' j ∈ R) {x : V} (hx : x ∈ R) :
    (∀ i, J.qinner (f i) x = 0) ∨ fproj J f x = x ∨
      (k = 3 ∧ ∀ i, normSq (J.qinner (f i) x) = 1 / 4) := by
  by_cases hs : ∀ l, normSq (J.qinner (f l) x) = 0 ∨ normSq (J.qinner (f l) x) = 1 / 2 ∨
      normSq (J.qinner (f l) x) = 1
  · rcases hf.small_cases hR hfR (by omega) hmax hx hs with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨l, hl⟩ := not_forall.mp hs
    rcases hf.full_sum hR hfR hk3 hk4 hx (hf.full hR hfR hx hl).1 with h | h
    · exact Or.inr (Or.inl (hf.fproj_of_sum hR hx h))
    · exact Or.inr (Or.inr h)

end BFrame

/-! ### No mixed roots for a frame of three roots -/

section Three

variable {f : Fin 3 → V} (hR : IsRootSystem J R) (hf : IsBFrame J R f) (hfR : ∀ i, f i ∈ R)
  (hmax : ¬ ∃ f' : Fin (3 + 1) → V, IsBFrame J R f' ∧ ∀ j, f' j ∈ R)
include hR hf hfR hmax

/-- A root whose only nonzero coordinate is the middle one would extend the frame. -/
theorem false_of_middle {x : V} (hx : x ∈ R) (h0 : J.qinner (f 0) x = 0)
    (h2 : J.qinner (f 2) x = 0) (h1 : normSq (J.qinner (f 1) x) = 1 / 2) : False :=
  hmax (hf.extend_mem hR hfR (by norm_num) hx 1 h1 fun l hl => by
    fin_cases l
    exacts [h0, absurd rfl hl, h2])

omit hR hfR hmax in
theorem coord_qrefl_frame (x : V) (i j : Fin 3) :
    J.qinner (f i) (qrefl J (f j) x) =
      J.qinner (f i) x - 2 * J.qinner (f j) x * (if i = j then 1 else 0) := by
  rw [qinner_qrefl, hf.orth]

/-- A root with all coordinates of squared norm `1/4` and `z₂ = z₀` does not exist. -/
theorem false_of_mixed_eq {z : V} (hz : z ∈ R) (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4)
    (e : J.qinner (f 2) z = J.qinner (f 0) z) : False := by
  have hy := hf.plus (show (0 : Fin 3) ≠ 2 by decide)
  set y := J.qsmul isq (f 0 + f 2)
  have hzy : J.qinner z y = isq * (2 * star (J.qinner (f 0) z)) := by
    rw [qinner_qsmul_right, qinner_add_right, J.qinner_comm (f 0) z, J.qinner_comm (f 2) z, e,
      two_mul]
  have hfy : ∀ i, J.qinner (f i) y = isq * ((if i = 0 then 1 else 0) + if i = 2 then 1 else 0) :=
    fun i => by rw [qinner_qsmul_right, qinner_add_right, hf.orth, hf.orth]
  have h00 : star (J.qinner (f 0) z) * J.qinner (f 0) z = ((1 / 4 : ℝ) : ℍ) := by
    rw [Quaternion.star_mul_self, hz4]
  have hc : ∀ q : ℍ, isq - 2 * (isq * (2 * star (J.qinner (f 0) z))) * q =
      isq * (1 - 4 * (star (J.qinner (f 0) z) * q)) := fun q => by
    noncomm_ring
  refine false_of_middle hR hf hfR hmax (hR.qrefl_mem _ hz _ hy) ?_ ?_ ?_
  · rw [qinner_qrefl, hfy, hzy, ite_eq_left rfl, ite_eq_right (by decide), add_zero, mul_one, hc, h00,
      show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]
    norm_num
  · rw [qinner_qrefl, hfy, hzy, ite_eq_right (by decide), ite_eq_left rfl, zero_add, mul_one, e, hc, h00,
      show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]
    norm_num
  · rw [qinner_qrefl, hfy, hzy, ite_eq_right (by decide), ite_eq_right (by decide), add_zero, mul_zero,
      zero_sub]
    simp only [Quaternion.normSq_neg, normSq.map_mul, Quaternion.normSq_star, hz4, normSq_isq]
    rw [two_eq_coe, Quaternion.normSq_coe]
    norm_num

omit hR hf hfR hmax in
theorem mul_star_mul (x y : ℍ) :
    x * star y * x = (2 * (x * star y).re) • x - normSq x • y := by
  ext <;> simp [Quaternion.normSq_def'] <;> ring

/-- A root with all coordinates of squared norm `1/4` and `Re(z₀ z̄₂) = 0` does not exist. -/
theorem false_of_mixed_perp {z : V} (hz : z ∈ R) (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4)
    (ht : (J.qinner (f 0) z * star (J.qinner (f 2) z)).re = 0) : False := by
  set a0 := J.qinner (f 0) z
  set a1 := J.qinner (f 1) z
  set a2 := J.qinner (f 2) z
  have hy := hf.plus (show (0 : Fin 3) ≠ 2 by decide)
  set y := J.qsmul isq (f 0 + f 2)
  set x1 := qrefl J (f 0) z
  set x2 := qrefl J y z
  set x3 := qrefl J (f 1) x2
  have hx1 : x1 ∈ R := hR.qrefl_mem _ (hfR 0) _ hz
  have hx2 : x2 ∈ R := hR.qrefl_mem _ hy _ hz
  have hx3 : x3 ∈ R := hR.qrefl_mem _ (hfR 1) _ hx2
  have hyz : J.qinner y z = (a0 + a2) * isq := qinner_isq_left _ _ _
  have hfy : ∀ i, J.qinner (f i) y = isq * ((if i = 0 then 1 else 0) + if i = 2 then 1 else 0) :=
    fun i => by rw [qinner_qsmul_right, qinner_add_right, hf.orth, hf.orth]
  have hii : ∀ q p : ℍ, 2 * (q * isq) * (isq * p) = q * p := fun q p => by
    rw [show 2 * (q * isq) * (isq * p) = q * (2 * (isq * isq)) * p by noncomm_ring, two_isq_isq,
      mul_one]
  -- coordinates
  have c10 : J.qinner (f 0) x1 = -a0 := by
    rw [coord_qrefl_frame hf, ite_eq_left rfl]; noncomm_ring
  have c11 : J.qinner (f 1) x1 = a1 := by
    rw [coord_qrefl_frame hf, ite_eq_right (by decide), mul_zero, sub_zero]
  have c12 : J.qinner (f 2) x1 = a2 := by
    rw [coord_qrefl_frame hf, ite_eq_right (by decide), mul_zero, sub_zero]
  have c20 : J.qinner (f 0) x2 = -a2 := by
    rw [qinner_qrefl, hfy, hyz, ite_eq_left rfl, ite_eq_right (by decide), add_zero, hii, mul_one]
    noncomm_ring
  have c21 : J.qinner (f 1) x2 = a1 := by
    rw [qinner_qrefl, hfy, ite_eq_right (by decide), ite_eq_right (by decide), add_zero, mul_zero, mul_zero,
      sub_zero]
  have c22 : J.qinner (f 2) x2 = -a0 := by
    rw [qinner_qrefl, hfy, hyz, ite_eq_right (by decide), ite_eq_left rfl, zero_add, hii, mul_one]
    noncomm_ring
  have c30 : J.qinner (f 0) x3 = -a2 := by
    rw [coord_qrefl_frame hf, ite_eq_right (by decide), mul_zero, sub_zero, c20]
  have c31 : J.qinner (f 1) x3 = -a1 := by
    rw [coord_qrefl_frame hf, ite_eq_left rfl, c21]; noncomm_ring
  have c32 : J.qinner (f 2) x3 = -a0 := by
    rw [coord_qrefl_frame hf, ite_eq_right (by decide), mul_zero, sub_zero, c22]
  -- the inner product of `x₁` and `x₃`
  have hzz : J.qinner z z = 1 := hR.qinner_self hz
  have hN : ((normSq (a0 + a2) : ℝ) : ℍ) = (a0 + a2) * star (a0 + a2) :=
    (Quaternion.self_mul_star _).symm
  have hs : normSq (a0 + a2) = 1 / 2 := by
    rw [Quaternion.normSq_add, hz4, hz4, ht]; norm_num
  have h11 : a1 * star a1 = ((1 / 4 : ℝ) : ℍ) := by rw [Quaternion.self_mul_star, hz4]
  have e2 : x2 = z - J.qsmul (2 * ((a0 + a2) * isq)) y := by rw [← hyz]; rfl
  have e3 : x3 = x2 - J.qsmul (2 * a1) (f 1) := by rw [← c21]; rfl
  have hzy : J.qinner z y = isq * (star a0 + star a2) := by
    rw [J.qinner_comm y z, hyz, star_mul, star_isq, star_add]
  have hz3 : J.qinner z x3 = 0 := by
    rw [e3, qinner_sub_right, qinner_qsmul_right, e2, qinner_sub_right, qinner_qsmul_right, hzz,
      hzy, J.qinner_comm (f 1) z, hii, ← star_add, Quaternion.self_mul_star,
      show 2 * a1 * star a1 = 2 * (a1 * star a1) by noncomm_ring, Quaternion.self_mul_star, hs,
      hz4, two_eq_coe, ← Quaternion.coe_mul, ← Quaternion.coe_one, ← Quaternion.coe_sub,
      ← Quaternion.coe_sub]
    norm_num
  have hc : J.qinner x1 x3 = 2 * (a2 * star a0) := by
    have e1 : x1 = z - J.qsmul (2 * a0) (f 0) := rfl
    rw [e1, qinner_sub_left, qinner_qsmul_left, c30, hz3, star_mul,
      show star (2 : ℍ) = 2 by simp]
    noncomm_ring
  have hm := mul_star_mul a2 a0
  rw [re_mul_star_comm, ht, hz4] at hm
  have ht' : (a2 * star a0).re = 0 := by rw [re_mul_star_comm]; exact ht
  refine false_of_middle hR hf hfR hmax (hR.qrefl_mem _ hx1 _ hx3) ?_ ?_ ?_
  · rw [qinner_qrefl, hc, c30, c10, show -a2 - 2 * (2 * (a2 * star a0)) * -a0 =
      -a2 + 4 * (a2 * (star a0 * a0)) by noncomm_ring, Quaternion.star_mul_self, hz4,
      show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_commutes, ← mul_assoc,
      ← Quaternion.coe_mul]
    norm_num
  · rw [qinner_qrefl, hc, c32, c12, show -a0 - 2 * (2 * (a2 * star a0)) * a2 =
      -a0 - 4 * (a2 * star a0 * a2) by noncomm_ring, hm, show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast]
    ext <;> simp
  · rw [qinner_qrefl, hc, c31, c11, show -a1 - 2 * (2 * (a2 * star a0)) * a1 =
      -((1 + 4 * (a2 * star a0)) * a1) by noncomm_ring, Quaternion.normSq_neg, normSq.map_mul, hz4,
      Quaternion.normSq_add, map_one, one_mul, Quaternion.re_star]
    have e4 : (4 : ℍ) * (a2 * star a0) = (4 : ℝ) • (a2 * star a0) := by
      rw [Algebra.smul_def]; rfl
    rw [e4, Quaternion.re_smul, ht', normSq_smul, normSq.map_mul, Quaternion.normSq_star, hz4, hz4]
    norm_num

/-- **No mixed roots.** For a maximal `B`-frame of three roots, no root has all coordinates of
squared norm `1/4`. -/
theorem false_of_mixed {z : V} (hz : z ∈ R) (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4) :
    False := by
  have hp := hf.isAngle_diag hR (show (0 : Fin 3) ≠ 2 by decide) hz
  have hm := hf.isAngle_diag_sub hR (show (0 : Fin 3) ≠ 2 by decide) hz
  set t := (J.qinner (f 0) z * star (J.qinner (f 2) z)).re with htdef
  rw [Quaternion.normSq_add, hz4, hz4, ← htdef,
    show (1 / 4 + 1 / 4 + 2 * t) / 2 = 1 / 4 + t by ring] at hp
  rw [sub_eq_add_neg, Quaternion.normSq_add, Quaternion.normSq_neg, hz4, hz4, star_neg, mul_neg,
    Quaternion.re_neg, ← htdef, show (1 / 4 + 1 / 4 + 2 * -t) / 2 = 1 / 4 - t by ring] at hm
  have hsq : normSq (J.qinner (f 0) z * star (J.qinner (f 2) z)) = 1 / 16 := by
    rw [normSq.map_mul, Quaternion.normSq_star, hz4, hz4]; norm_num
  rcases quarter_pm_cases hp hm with h | h | h
  · exact false_of_mixed_perp hR hf hfR hmax hz hz4 h
  · refine false_of_mixed_eq hR hf hfR hmax hz hz4 ?_
    have : normSq (J.qinner (f 2) z - J.qinner (f 0) z) = 0 := by
      rw [sub_eq_add_neg, Quaternion.normSq_add, Quaternion.normSq_neg, hz4, hz4, star_neg, mul_neg,
        Quaternion.re_neg, re_mul_star_comm, ← htdef, h]; norm_num
    exact sub_eq_zero.mp (normSq_eq_zero.mp this)
  · -- flip the sign of the last coordinate
    have hw := hR.qrefl_mem _ (hfR 2) _ hz
    refine false_of_mixed_eq hR hf hfR hmax hw (fun i => ?_) ?_
    · rw [coord_qrefl_frame hf]
      split_ifs with hi
      · subst hi; rw [show J.qinner (f 2) z - 2 * J.qinner (f 2) z * 1 = -J.qinner (f 2) z by
          noncomm_ring, Quaternion.normSq_neg, hz4]
      · rw [mul_zero, sub_zero, hz4]
    · rw [coord_qrefl_frame hf, coord_qrefl_frame hf, ite_eq_left rfl, ite_eq_right (by decide),
        mul_zero, sub_zero, mul_one]
      have : normSq (J.qinner (f 2) z + J.qinner (f 0) z) = 0 := by
        rw [Quaternion.normSq_add, hz4, hz4, re_mul_star_comm, ← htdef, h]; norm_num
      rw [eq_neg_of_add_eq_zero_left (normSq_eq_zero.mp this)]; noncomm_ring

end Three

/-! ### The frame spans `V` -/

/-- **Roots at angle `1/2` give a spanning `B`-frame.** If `G` acts primitively with
`dim_ℂ V > 4` and two roots have angle `1/2`, then the roots contain a maximal `B`-frame of three
or four vectors, and it spans `V`. -/
theorem exists_bFrame_of_half [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = 1 / 2) :
    ∃ k, (k = 3 ∨ k = 4) ∧ ∃ f : Fin k → V, IsBFrame J (roots2 J G) f ∧
      (∀ i, f i ∈ roots2 J G) ∧
      (¬ ∃ f' : Fin (k + 1) → V, IsBFrame J (roots2 J G) f' ∧ ∀ j, f' j ∈ roots2 J G) ∧
      ∀ v, fproj J f v = v := by
  classical
  have hR := isRootSystem_roots2 hG hprim hV
  set R := roots2 J G
  obtain ⟨f₃, hf₃, hf₃R⟩ := (hasB3_of_half hG hprim hV ha hb hab).bFrame hR
  -- a maximal `B`-frame of roots
  let p : ℕ → Prop := fun k => ∃ f : Fin k → V, IsBFrame J R f ∧ ∀ i, f i ∈ R
  have hbound : ∀ k, p k → 2 * k ≤ finrank ℂ V := fun k ⟨f, hf, _⟩ => by
    simpa using card_le_finrank hf.orth
  have h3N : 3 ≤ finrank ℂ V := by have := hbound 3 ⟨f₃, hf₃, hf₃R⟩; omega
  obtain ⟨K, hK, f, hf, hfR, hmax⟩ : ∃ K, 3 ≤ K ∧ ∃ f : Fin K → V, IsBFrame J R f ∧
      (∀ i, f i ∈ R) ∧ ¬ ∃ f' : Fin (K + 1) → V, IsBFrame J R f' ∧ ∀ j, f' j ∈ R := by
    refine ⟨Nat.findGreatest p (finrank ℂ V), Nat.le_findGreatest h3N ⟨f₃, hf₃, hf₃R⟩, ?_⟩
    obtain ⟨f, hf, hfR⟩ : p (Nat.findGreatest p (finrank ℂ V)) :=
      Nat.findGreatest_spec (P := p) h3N ⟨f₃, hf₃, hf₃R⟩
    exact ⟨f, hf, hfR, fun h => Nat.findGreatest_is_greatest (P := p) (n := finrank ℂ V)
      (Nat.lt_succ_self _) (by have := hbound _ h; omega) h⟩
  -- it has at most four vectors
  have hK4 : K ≤ 4 := by
    by_contra hK4
    refine false_of_monomial_roots hG hprim hV (by omega) hf.orth fun x hx =>
      hf.small_cases hR hfR (by omega) hmax hx fun l => ?_
    by_contra hl
    exact hK4 (hf.full hR hfR hx hl).2
  refine ⟨K, by omega, f, hf, hfR, hmax, ?_⟩
  -- every root is orthogonal to the frame or lies in its span
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  rcases fproj_eq_or_mixed hG hprim hV hf.orth with h | ⟨x, hx, h0, h1⟩
  · exact h
  · exfalso
    rcases hf.trichotomy hR hfR hK hK4 hmax hx with h | h | ⟨rfl, h4⟩
    · simp [h] at h0
    · linarith [sum_eq_of_fproj hf.orth hR hx h]
    · exact false_of_mixed hR hf hfR hmax hx h4

/-- **Roots at angle `1/2` bound the dimension.** If `G` acts primitively with `dim_ℂ V > 4`
and two roots have angle `1/2`, then `dim_ℂ V ≤ 8`. -/
theorem finrank_le_eight [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = 1 / 2) : finrank ℂ V ≤ 8 := by
  obtain ⟨k, hk, f, -, -, -, h⟩ := exists_bFrame_of_half hG hprim hV ha hb hab
  have := finrank_le_of_fproj h
  simp only [Fintype.card_fin] at this
  omega

end SymplecticReflectionGroup
