module

public import Ulthiel.SymplecticReflectionGroup.HalfAnglePrimitive
public import Ulthiel.SymplecticReflectionGroup.FrameArith

/-!
# Roots at angle `1/2`: the dimension bound

Let `G` be a primitive symplectic reflection group on `V` with `dim_ℂ V > 4`, and suppose that
two of its roots have angle `1/2`. By `SymplecticReflectionGroup.hasB3_of_half` the roots contain
a `B₃`-frame. This file shows `dim_ℂ V ≤ 8` (`SymplecticReflectionGroup.finrank_le_eight`).

The tool is the following observation. Let `f` be an orthonormal family of roots and `x` a root
with coordinates `xᵢ = ⟨fᵢ, x⟩`. For a finite set `S` of indices, the product of the reflections
in the `fᵢ`, `i ∈ S`, maps `x` to `x - 2 ∑_{i ∈ S} xᵢ fᵢ`, whose inner product with `x` is the
real number `1 - 2 ∑_{i ∈ S} |xᵢ|²`. So the square of this number is an angle
(`SymplecticReflectionGroup.isAngle_partial`).

Take a maximal `B`-frame of roots `f₁, …, f_k`, so `k ≥ 3`. Since also `(xₗ ± xⱼ)/√2` are
coordinates of `x` with respect to roots, a coordinate next to a zero coordinate has squared norm
`0, 1/2` or `1`. If every coordinate of every root is of this form, maximality leaves only roots
orthogonal to the frame, multiples of an `fₗ` and roots `a fₗ + b fₘ` with `|a|² = |b|² = 1/2`;
then `G` would be imprimitive. Hence some root has a coordinate of another squared norm; all its
coordinates are nonzero, and the arithmetic of `SymplecticReflectionGroup.false_of_five` gives
`k ≤ 4`. By `SymplecticReflectionGroup.triple_cases`, a root with all coordinates nonzero lies in
the span `W` of the frame unless `k = 3` and all its coordinates have squared norm `1/4`
(`SymplecticReflectionGroup.IsBFrame.trichotomy`).

For such a root `z`, the vector `e = 2(z - P z)`, with `P` the projection to `W`, is a root
orthogonal to `W`. For two such roots `z, z'` the components orthogonal to `W` are not
orthogonal (`SymplecticReflectionGroup.false_of_compat`): otherwise the reflection of `z'` in `z`
and in a sign change of `z` gives two values of `⟨z, z'⟩` whose difference has squared norm
`1/16`, while both must vanish. It follows that every root lies in `W ⊕ ℍe` or is orthogonal to
it (`SymplecticReflectionGroup.perp_line`). Since no root is mixed, `W ⊕ ℍe = V`.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure Submodule UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup


/-- If `m` and `m/4` are angles, then `m ∈ {0, 1}`. -/
theorem quarter_cases {m : ℝ} (hm : IsAngle m) (h4 : IsAngle (m / 4)) : m = 0 ∨ m = 1 := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases isAngle_cases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (left; rfl) | (right; rfl)
  | (exfalso; rcases isAngle_cases h4 with h | h | h | h | h | h <;> nlinarith)

theorem two_ne_zero' : (2 : ℍ) ≠ 0 := fun h => by
  have := congrArg (fun q : ℍ => q.re) h
  rw [two_eq_coe, Quaternion.re_coe] at this
  norm_num at this

theorem normSq_sum_three_le {t : Fin 3 → ℍ} (ht : ∀ i, normSq (t i) = 1 / 16) :
    normSq (∑ i, t i) ≤ 9 / 16 := by
  have key : ∀ a b c : ℍ, normSq (a + b + c) + normSq (a - b) + normSq (a - c) + normSq (b - c) =
      3 * (normSq a + normSq b + normSq c) := fun a b c => by
    simp [Quaternion.normSq_def']; ring
  rw [Fin.sum_univ_three]
  have := key (t 0) (t 1) (t 2)
  rw [ht, ht, ht] at this
  linarith [normSq_nonneg (a := t 0 - t 1), normSq_nonneg (a := t 0 - t 2),
    normSq_nonneg (a := t 1 - t 2)]

theorem normSq_sub_two_mul (b c a : ℍ) :
    normSq (b - 2 * c * a) =
      normSq b + 4 * normSq c * normSq a - 4 * (b * star a * star c).re := by
  rw [two_eq_coe]
  simp [Quaternion.normSq_def']; ring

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

theorem fproj_eq_of_sum [Fintype ι] {f : ι → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hR : IsRootSystem J R) {x : V}
    (hx : x ∈ R) (h : ∑ i, normSq (J.qinner (f i) x) = 1) : fproj J f x = x := by
  have := norm_sub_fproj_sq hf x
  rw [hR.norm_eq x hx, one_pow, h, sub_self] at this
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))).symm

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

/-! ### A frame of three roots with a mixed root -/

section Three

variable {f : Fin 3 → V} (hR : IsRootSystem J R) (hf : IsBFrame J R f) (hfR : ∀ i, f i ∈ R)
include hR hf hfR

/-- For a root `z` with all coordinates of squared norm `1/4`, twice its component orthogonal to
the frame is a root. -/
theorem perp_mem {z : V} (hz : z ∈ R) (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4) :
    J.qsmul 2 (z - fproj J f z) ∈ R := by
  have hzs := qinner_signFlip (f := f) hR Finset.univ hz
  rw [Fin.sum_univ_three, hz4, hz4, hz4] at hzs
  have hsf : signFlip J f Finset.univ z = z - J.qsmul 2 (fproj J f z) := by
    simp only [signFlip, fproj, fcomb, qsmul_sum, ← mul_qsmul]
  have e : qrefl J z (signFlip J f Finset.univ z) = J.qsmul 2 (z - fproj J f z) := by
    rw [qrefl, hzs, hsf, qsmul_sub, show (2 : ℍ) * ((1 - 2 * (1 / 4 + 1 / 4 + 1 / 4) : ℝ) : ℍ) = -1
      by rw [two_eq_coe, ← Quaternion.coe_mul]; norm_num, neg_qsmul, one_qsmul]
    simp only [qsmul_two]
    abel
  rw [← e]
  exact hR.qrefl_mem _ hz _ (signFlip_mem hf.orth hR hfR _ hz)

omit hR hfR in
theorem qinner_perp_frame (z : V) (i : Fin 3) : J.qinner (f i) (J.qsmul 2 (z - fproj J f z)) = 0 := by
  rw [qinner_qsmul_right, qinner_sub_right, qinner_fproj hf.orth, sub_self, mul_zero]

omit hR hf hfR in
/-- A vector orthogonal to the frame is orthogonal to the projection of every vector. -/
theorem qinner_fproj_of_perp {e : V} (he : ∀ i, J.qinner (f i) e = 0) (x : V) :
    J.qinner e (fproj J f x) = 0 := by
  rw [fproj, qinner_fcomb_right]
  simp [qinner_ba (he _)]

/-- **Roots orthogonal to the frame.** With `z` and `e = 2(z - P z)` as in `perp_mem`, every root
`b` orthogonal to the frame has `|⟨e, b⟩|² ∈ {0, 1}`. -/
theorem perp_angle {z : V} (hz : z ∈ R) (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4) {b : V}
    (hb : b ∈ R) (hbf : ∀ i, J.qinner (f i) b = 0) :
    normSq (J.qinner (J.qsmul 2 (z - fproj J f z)) b) = 0 ∨
      normSq (J.qinner (J.qsmul 2 (z - fproj J f z)) b) = 1 := by
  have hzb : J.qinner z b = J.qinner (z - fproj J f z) b := by
    rw [qinner_sub_left, fproj, qinner_fcomb_left]; simp [hbf]
  have h4 : normSq (J.qinner z b) = normSq (J.qinner (J.qsmul 2 (z - fproj J f z)) b) / 4 := by
    rw [hzb, qinner_qsmul_left, normSq.map_mul, show star (2 : ℍ) = 2 by simp, two_eq_coe,
      Quaternion.normSq_coe]; ring
  refine quarter_cases (hR.angle _ (perp_mem hR hf hfR hz hz4) b hb) ?_
  rw [← h4]; exact hR.angle z hz b hb

omit hR hf hfR in
theorem qinner_fproj_left (z z' : V) :
    J.qinner (fproj J f z) z' = ∑ i, J.qinner (f i) z' * star (J.qinner (f i) z) :=
  qinner_fcomb_left _ _ _

omit hR hf hfR in
/-- The coordinates of `r_z z'` for roots `z, z'` with all coordinates of squared norm `1/4`
whose components orthogonal to the frame are orthogonal. -/
theorem sum_coord_qrefl {z z' : V} (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4)
    (hz'4 : ∀ i, normSq (J.qinner (f i) z') = 1 / 4)
    (hc : J.qinner z z' = J.qinner (fproj J f z) z') :
    ∑ i, normSq (J.qinner (f i) (qrefl J z z')) = 3 / 4 - normSq (J.qinner z z') := by
  have e : ∀ i, J.qinner (f i) (qrefl J z z') =
      J.qinner (f i) z' - 2 * J.qinner z z' * J.qinner (f i) z := fun i => by
    rw [qrefl, qinner_sub_right, qinner_qsmul_right]
  have hre : (J.qinner (fproj J f z) z' * star (J.qinner z z')).re = normSq (J.qinner z z') := by
    rw [← hc, Quaternion.self_mul_star, Quaternion.re_coe]
  rw [qinner_fproj_left, Fin.sum_univ_three, add_mul, add_mul, Quaternion.re_add,
    Quaternion.re_add] at hre
  simp only [Fin.sum_univ_three, e, normSq_sub_two_mul, hz4, hz'4]
  linarith

theorem qinner_eq_zero_of_compat
    (hmax : ¬ ∃ f' : Fin (3 + 1) → V, IsBFrame J R f' ∧ ∀ j, f' j ∈ R) {z z' : V} (hz : z ∈ R)
    (hz' : z' ∈ R) (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4)
    (hz'4 : ∀ i, normSq (J.qinner (f i) z') = 1 / 4)
    (hc : J.qinner z z' = J.qinner (fproj J f z) z') : J.qinner z z' = 0 := by
  have hs := sum_coord_qrefl hz4 hz'4 hc
  have hy := hR.qrefl_mem _ hz _ hz'
  have hbound : normSq (J.qinner z z') ≤ 9 / 16 := by
    rw [hc, qinner_fproj_left]
    exact normSq_sum_three_le fun i => by
      rw [normSq.map_mul, Quaternion.normSq_star, hz4, hz'4]; norm_num
  rcases hf.trichotomy hR hfR le_rfl (by norm_num) hmax hy with h | h | ⟨-, h⟩
  · simp only [h, _root_.map_zero, Finset.sum_const_zero] at hs
    linarith
  · have := sum_eq_of_fproj hf.orth hR hy h
    linarith [normSq_nonneg (a := J.qinner z z')]
  · simp only [h, Fin.sum_univ_three] at hs
    exact normSq_eq_zero.mp (by linarith [normSq_nonneg (a := J.qinner z z')])

/-- **Mixed roots are not orthogonal off the frame.** Two roots with all coordinates of squared
norm `1/4` cannot have orthogonal components orthogonal to the frame. -/
theorem false_of_compat
    (hmax : ¬ ∃ f' : Fin (3 + 1) → V, IsBFrame J R f' ∧ ∀ j, f' j ∈ R) {z z' : V} (hz : z ∈ R)
    (hz' : z' ∈ R) (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4)
    (hz'4 : ∀ i, normSq (J.qinner (f i) z') = 1 / 4)
    (hc : J.qinner z z' = J.qinner (fproj J f z) z') : False := by
  set w := signFlip J f {0} z with hw
  have hw' : w = z - J.qsmul (2 * J.qinner (f 0) z) (f 0) := by
    rw [hw, signFlip, Finset.sum_singleton]
  have hwR : w ∈ R := signFlip_mem hf.orth hR hfR _ hz
  have hcoord : ∀ i, J.qinner (f i) w =
      J.qinner (f i) z - (if i = 0 then 2 * J.qinner (f 0) z else 0) := fun i => by
    rw [hw', qinner_sub_right, qinner_qsmul_right, hf.orth]
    split_ifs <;> simp
  have hw0 : J.qinner (f 0) w = -J.qinner (f 0) z := by
    rw [hcoord, ite_eq_left rfl]; noncomm_ring
  have hw1 : J.qinner (f 1) w = J.qinner (f 1) z := by rw [hcoord, ite_eq_right (by decide), sub_zero]
  have hw2 : J.qinner (f 2) w = J.qinner (f 2) z := by rw [hcoord, ite_eq_right (by decide), sub_zero]
  have hw4 : ∀ i, normSq (J.qinner (f i) w) = 1 / 4 := fun i => by
    rw [hcoord]
    split_ifs with h
    · subst h
      rw [show J.qinner (f 0) z - 2 * J.qinner (f 0) z = -J.qinner (f 0) z by noncomm_ring,
        Quaternion.normSq_neg]
      exact hz4 0
    · rw [sub_zero]; exact hz4 i
  have hcw : J.qinner w z' =
      J.qinner z z' - J.qinner (f 0) z' * star (J.qinner (f 0) z) * 2 := by
    rw [hw', qinner_sub_left, qinner_qsmul_left, star_mul, show star (2 : ℍ) = 2 by simp,
      ← mul_assoc]
  have hPw : J.qinner (fproj J f w) z' =
      J.qinner (fproj J f z) z' - J.qinner (f 0) z' * star (J.qinner (f 0) z) * 2 := by
    rw [qinner_fproj_left, qinner_fproj_left, Fin.sum_univ_three, Fin.sum_univ_three, hw0, hw1,
      hw2, star_neg]
    noncomm_ring
  have h1 := qinner_eq_zero_of_compat hR hf hfR hmax hz hz' hz4 hz'4 hc
  have h2 := qinner_eq_zero_of_compat hR hf hfR hmax hwR hz' hw4 hz'4 (by rw [hcw, hPw, hc])
  rw [hcw, h1, zero_sub, neg_eq_zero] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · have := congrArg Quaternion.normSq h
    rw [normSq.map_mul, Quaternion.normSq_star, hz4, hz'4, _root_.map_zero] at this
    norm_num at this
  · exact two_ne_zero' h

/-- **One more line.** Let `z` be a root with all coordinates of squared norm `1/4`, and
`e = 2(z - P z)`. Then the frame together with `e` is orthonormal, and every root is orthogonal
to it or lies in its span. -/
theorem perp_line (hmax : ¬ ∃ f' : Fin (3 + 1) → V, IsBFrame J R f' ∧ ∀ j, f' j ∈ R) {z : V}
    (hz : z ∈ R) (hz4 : ∀ i, normSq (J.qinner (f i) z) = 1 / 4) (e : V)
    (he : e = J.qsmul 2 (z - fproj J f z)) :
    (∀ i j, J.qinner (Fin.snoc (α := fun _ => V) f e i) (Fin.snoc (α := fun _ => V) f e j) =
      if i = j then 1 else 0) ∧
    ∀ x ∈ R, (∀ i, J.qinner (Fin.snoc (α := fun _ => V) f e i) x = 0) ∨
      fproj J (Fin.snoc (α := fun _ => V) f e) x = x := by
  have heR : e ∈ R := by rw [he]; exact perp_mem hR hf hfR hz hz4
  have hfe : ∀ i, J.qinner (f i) e = 0 := fun i => by rw [he]; exact qinner_perp_frame hf z i
  have hef : ∀ i, J.qinner e (f i) = 0 := fun i => qinner_ba (hfe i)
  have hee : J.qinner e e = 1 := hR.qinner_self heR
  have horth : ∀ i j, J.qinner (Fin.snoc (α := fun _ => V) f e i)
      (Fin.snoc (α := fun _ => V) f e j) = if i = j then 1 else 0 := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last _).ne,
        (Fin.castSucc_lt_last _).ne', Fin.castSucc_inj, ↓reduceIte] <;>
      simp [hf.orth, hfe, hef, hee]
  have hsum : ∀ x, ∑ i, normSq (J.qinner (Fin.snoc (α := fun _ => V) f e i) x) =
      ∑ i, normSq (J.qinner (f i) x) + normSq (J.qinner e x) := fun x => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨horth, fun x hx => ?_⟩
  rcases hf.trichotomy hR hfR le_rfl (by norm_num) hmax hx with h | h | ⟨-, h⟩
  · have hpa := perp_angle hR hf hfR hz hz4 hx h
    rw [← he] at hpa
    rcases hpa with h' | h'
    · left
      refine fun i => Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; exact normSq_eq_zero.mp h'
      · simp only [Fin.snoc_castSucc]; exact h i
    · right
      refine fproj_eq_of_sum horth hR hx ?_
      rw [hsum, h']; simp [h]
  · right
    refine fproj_eq_of_sum horth hR hx ?_
    rw [hsum, sum_eq_of_fproj hf.orth hR hx h, ← h, qinner_fproj_of_perp hfe,
      _root_.map_zero, add_zero]
  · right
    have hxR := perp_mem hR hf hfR hx h
    have hpa := perp_angle hR hf hfR hz hz4 hxR (qinner_perp_frame hf x)
    rw [← he, qinner_qsmul_right, qinner_sub_right, qinner_fproj_of_perp hfe, sub_zero,
      normSq.map_mul, two_eq_coe, Quaternion.normSq_coe] at hpa
    have hd : normSq (J.qinner e x) = 1 / 4 := by
      rcases hpa with h' | h'
      · exfalso
        have h0 : J.qinner e x = 0 :=
          normSq_eq_zero.mp (by nlinarith [normSq_nonneg (a := J.qinner e x)])
        rw [he, qinner_qsmul_left, qinner_sub_left] at h0
        rcases mul_eq_zero.mp h0 with h0 | h0
        · exact false_of_compat hR hf hfR hmax hz hx hz4 h (sub_eq_zero.mp h0)
        · exact two_ne_zero' (by rwa [show star (2 : ℍ) = 2 by simp] at h0)
      · linarith
    refine fproj_eq_of_sum horth hR hx ?_
    rw [hsum, Fin.sum_univ_three, h, h, h, hd]; norm_num

end Three

/-! ### The dimension bound -/

/-- **Roots at angle `1/2` bound the dimension.** If `G` acts primitively with `dim_ℂ V > 4`
and two roots have angle `1/2`, then `dim_ℂ V ≤ 8`. -/
theorem finrank_le_eight [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = 1 / 2) : finrank ℂ V ≤ 8 := by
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
  -- an orthonormal family such that no root is mixed spans `V`
  have key : ∀ {n : ℕ} [NeZero n] {g : Fin n → V},
      (∀ i j, J.qinner (g i) (g j) = if i = j then 1 else 0) →
      (∀ x ∈ R, (∀ i, J.qinner (g i) x = 0) ∨ fproj J g x = x) → finrank ℂ V ≤ 2 * n := by
    intro n _ g hg hc
    rcases fproj_eq_or_mixed hG hprim hV hg with h | ⟨x, hx, h0, h1⟩
    · simpa using finrank_le_of_fproj h
    · exfalso
      rcases hc x hx with h | h
      · simp [h] at h0
      · linarith [sum_eq_of_fproj hg hR hx h]
  have : NeZero K := ⟨by omega⟩
  by_cases hmix : ∃ z ∈ R, K = 3 ∧ ∀ i, normSq (J.qinner (f i) z) = 1 / 4
  · obtain ⟨z, hz, rfl, hz4⟩ := hmix
    obtain ⟨horth, hc⟩ := perp_line hR hf hfR hmax hz hz4 _ rfl
    exact key horth hc
  · have := key hf.orth fun x hx => by
      rcases hf.trichotomy hR hfR hK hK4 hmax hx with h | h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (hmix ⟨x, hx, h3, h4⟩).elim
    omega

end SymplecticReflectionGroup
