/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.TSystemBasic
public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionGroups
public import Ulthiel.SymplecticReflectionGroup.Classification.CoordPhases

/-!
# The system `T` in coordinates

Let `S ⊆ ℍ⁴` be a set of unit vectors that is stable under left multiplication by units and under
the reflections `b ↦ b - 2 ⟨a, b⟩ a`, with all squared angles in `{0, 1/4, (3 ± √5)/8, 1}`.
Suppose that `S` contains the basis vectors, the real vectors of the fifteen lines of `H₃` in the
last three coordinates, and a real vector `x` with `x₀² = (3 ± √5)/8`; suppose that the roots
orthogonal to the first basis vector are unit multiples of real vectors, and that not every root
is (`SymplecticReflectionGroup.IsTSystem`). Then, after multiplying all coordinates from the right
by a common unit, `S` is the system `T` of [Coh80, Table II]: the unit multiples of the real
vectors `rv h`, the proper vectors `pvec h` and the improper vectors `ivec h` for `h` in a binary
icosahedral group `I'` (`SymplecticReflectionGroup.IsTSystem.eq_tSet`).

The proof has three steps.

1. The real quaternions `H = {h | rv h ∈ S}` are stable under `(x, y) ↦ x ȳ x`. With the golden
   root this gives the Hurwitz units `½(±1 ± i ± j ± k)` in `H`.
2. Call a quaternion `r` good if every root orthogonal to `rv r` is a unit multiple of a real
   vector. The quaternion `1` is good, and goodness is preserved by `r ↦ g r̄ g` for `g ∈ H`; so
   the twelve lines of the Hurwitz units are good. For a root `y` that is not a unit multiple of a
   real vector, the squared angles with these lines are nonzero and sum to `1` and `2`. Since
   they lie in `{1/4, (3 ± √5)/8, 1}`, they all equal `1/4`, and `y` has Gram matrix `I/4`. By
   `SymplecticReflectionGroup.exists_of_gram`, `y` is a unit multiple of a proper or improper
   vector.
3. The reflection formulas of `Ulthiel.SymplecticReflectionGroup.Classification.TSystemBasic` show that `H` is a
   group and that the proper and improper vectors in `S` are those of `H p₀` for a unit `p₀`. The
   group `H` is finite and contains `I'`, so `H = I'`.

Used for the case of a golden angle `(3 ± √5)/8` without the angle `1/2` in the classification of
the primitive groups with `dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which
leads to the system `T`. The arguments are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-- A unit multiple of a real vector. -/
def IsRealType (y : Fin 4 → ℍ) : Prop :=
  ∃ q h : ℍ, normSq q = 1 ∧ normSq h = 1 ∧ y = lsmul q (rv h)

/-- The hypotheses on a set of coordinate vectors that lead to the system `T`. -/
structure IsTSystem (S : Set (Fin 4 → ℍ)) : Prop where
  norm_eq : ∀ w ∈ S, ∑ μ, normSq (w μ) = 1
  smul_mem : ∀ w ∈ S, ∀ q : ℍ, normSq q = 1 → lsmul q w ∈ S
  refl_mem : ∀ a ∈ S, ∀ b ∈ S, crefl a b ∈ S
  angle : ∀ a ∈ S, ∀ b ∈ S, IsGAngle (normSq (cinner a b))
  basis_mem : ∀ μ, rv (qbasis μ) ∈ S
  h3_mem : ∀ x y z, IsH3Vec x y z → rv ⟨0, x, y, z⟩ ∈ S
  gold_mem : ∃ x : ℍ, rv x ∈ S ∧
    (x.re ^ 2 = (3 - Real.sqrt 5) / 8 ∨ x.re ^ 2 = (3 + Real.sqrt 5) / 8)
  perp_real : ∀ y ∈ S, y 0 = 0 → IsRealType y
  not_real : ∃ y ∈ S, ¬ IsRealType y

/-! ### Reflections are isometric involutions -/

section Refl

variable {k : ℕ}

theorem cinner_crefl_right (c a b : Fin k → ℍ) :
    cinner c (crefl a b) = cinner c b - 2 * cinner a b * cinner c a := by
  unfold crefl
  generalize cinner a b = β
  simp only [cinner, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem cinner_crefl_left (a b c : Fin k → ℍ) :
    cinner (crefl a b) c = cinner b c - cinner a c * star (2 * cinner a b) := by
  unfold crefl
  generalize cinner a b = β
  simp only [cinner, star_sub, star_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
    mul_assoc]

theorem cinner_self_eq_one {a : Fin k → ℍ} (ha : ∑ μ, normSq (a μ) = 1) : cinner a a = 1 := by
  simp only [cinner, Quaternion.self_mul_star]
  rw [show (∑ μ, ((normSq (a μ) : ℝ) : ℍ)) = ((∑ μ, normSq (a μ) : ℝ) : ℍ) by
    rw [← Quaternion.algebraMap_def, map_sum], ha,
    Quaternion.coe_one]

theorem cinner_crefl_crefl {a : Fin k → ℍ} (ha : ∑ μ, normSq (a μ) = 1) (b c : Fin k → ℍ) :
    cinner (crefl a b) (crefl a c) = cinner b c := by
  have hs2 : star (2 * cinner a b) = 2 * star (cinner a b) := by
    rw [star_mul, show star (2 : ℍ) = 2 by rw [two_eq_coe, Quaternion.star_coe],
      (Commute.ofNat_right (star (cinner a b)) 2).eq]
  rw [cinner_crefl_left, cinner_crefl_right, cinner_crefl_right, cinner_self_eq_one ha,
    cinner_comm b a, hs2]
  noncomm_ring

end Refl

/-! ### Elementary facts -/

theorem rv_neg (h : ℍ) : rv (-h) = lsmul (-1) (rv h) := by
  funext μ; fin_cases μ <;> simp [rv, qcomp, lsmul]

theorem lsmul_neg_one_neg_one (w : Fin 4 → ℍ) : lsmul (-1) (lsmul (-1) w) = w := by
  rw [lsmul_lsmul]; norm_num [lsmul_one]

theorem normSq_neg_one : normSq (-1 : ℍ) = 1 := by simp

theorem cinner_rv_left (h : ℍ) (y : Fin 4 → ℍ) : cinner (rv h) y = ∑ μ, (qcomp h μ : ℍ) * y μ := by
  simp only [cinner, rv, Quaternion.star_coe]
  exact Finset.sum_congr rfl fun μ _ => (Quaternion.coe_commutes _ _).symm

theorem cinner_rv_one (y : Fin 4 → ℍ) : cinner (rv 1) y = y 0 := by
  simp [cinner, rv, qcomp, Fin.sum_univ_four]

theorem normSq_cinner_rv_rv (x y : ℍ) : normSq (cinner (rv x) (rv y)) = qdot x y ^ 2 := by
  rw [cinner_rv_rv, Quaternion.normSq_coe]

theorem rv_qb (μ : Fin 4) : rv (qbasis μ) = cbasis μ := by
  funext ν; fin_cases μ <;> fin_cases ν <;> simp [rv, qcomp, qbasis, qI, qJ, qK, cbasis]

/-- The squares of the golden constants. -/
theorem gl_sq : gl ^ 2 = (3 - Real.sqrt 5) / 8 := by simp only [gl]; ring5

theorem gh_sq : gh ^ 2 = (3 + Real.sqrt 5) / 8 := by simp only [gh]; ring5

theorem gh_pos : 0 < gh := by simp only [gh]; positivity

theorem eq_of_sq_eq {v c : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (h : v ^ 2 = c ^ 2) : v = c :=
  (pow_left_inj₀ hv hc two_ne_zero).mp h

theorem exists_abs_eq_mul (v : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |v| = s * v := by
  rcases le_or_gt 0 v with h | h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩

/-- Closes an identity in `ℚ(√5)` or fails. -/
macro "ring5c" : tactic =>
  `(tactic| (ring_nf <;> (try simp only [sqrt5_sq, sqrt5_cube]) <;> ring1))

theorem abs_z {v : ℝ} (h : v ^ 2 = (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 8) :
    |v| = 0 := by
  simp only [Int.cast_zero, zero_mul, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff] at h
  simp [h]

theorem abs_h {v : ℝ} (h : v ^ 2 = (((2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) / 8) :
    |v| = 1 / 2 :=
  eq_of_sq_eq (abs_nonneg v) (by norm_num) (by rw [sq_abs, h]; push_cast; ring)

theorem abs_g {v : ℝ} (h : v ^ 2 = (((3 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 5) / 8) :
    |v| = gh :=
  eq_of_sq_eq (abs_nonneg v) gh_pos.le (by rw [sq_abs, h, gh_sq]; push_cast; ring)

/-- **Counting angles.** Nonzero squared angles other than `1/2` whose sum is `n/4` all equal
`1/4`. -/
theorem quarter_of_sum_gangle {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, IsGAngle (v i)) (h0 : ∀ i, v i ≠ 0)
    (hs : ∑ i, v i = n / 4) : ∀ i, v i = 1 / 4 := by
  choose A B hd he using fun i => (hv i).exists_int
  have h8 : ∑ i, (A i : ℝ) + (∑ i, (B i : ℝ)) * Real.sqrt 5 = 2 * n := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have : ∑ i, v i = (∑ i, ((A i : ℝ) + B i * Real.sqrt 5)) / 8 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => he i
    rw [this] at hs
    linarith
  obtain ⟨hA, -⟩ := int_add_mul_sqrt5_eq_zero (p := ∑ i, A i - 2 * n) (r := ∑ i, B i)
    (by push_cast; linarith)
  have hge : ∀ i, 2 ≤ A i := fun i => by
    rcases hd i with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd (by rw [he i, h1, h2]; simp) (h0 i)
    all_goals omega
  have hz : ∀ i ∈ Finset.univ, A i - 2 = 0 := by
    rw [← Finset.sum_eq_zero_iff_of_nonneg fun i _ => by linarith [hge i]]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  intro i
  have hAi : A i = 2 := by linarith [hz i (Finset.mem_univ _)]
  rcases hd i with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · omega
  · rw [he i, hAi, h2]; norm_num
  all_goals omega

theorem normSq_sum_coe_mul (c : Fin 4 → ℝ) (y : Fin 4 → ℍ) :
    normSq (∑ μ, (c μ : ℍ) * y μ) = ∑ μ, ∑ ν, c μ * c ν * (y μ * star (y ν)).re := by
  simp only [Fin.sum_univ_four, normSq_def', Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe,
    Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem cinner_rv_qb (μ : Fin 4) (y : Fin 4 → ℍ) : cinner (rv (qbasis μ)) y = y μ := by
  fin_cases μ <;> simp [cinner, rv, qcomp, qbasis, qI, qJ, qK, Fin.sum_univ_four]

/-! ### The binary icosahedral group in the coordinates of `H₃` -/

/-- The unit `(j - k)/√2`. It conjugates `i, j, k` to `-i, -k, -j`. -/
noncomputable def qsj : ℍ := ⟨0, 0, s2, -s2⟩

theorem normSq_qsj : normSq qsj = 1 := by
  rw [normSq_def']; simp only [qsj]; linear_combination 2 * s2_sq

/-- `(j - k)/√2` as a unit. -/
noncomputable def sju : ℍˣ := Units.mk0 qsj (ne_zero_of_norm (norm_eq_one_of_normSq normSq_qsj))

theorem conj_qsj (v : ℍ) : qsj * v * star qsj = ⟨v.re, -v.imI, -v.imK, -v.imJ⟩ := by
  ext
  · simp [qsj]; linear_combination (2 * v.re) * s2_sq
  · simp [qsj]; linear_combination (-2 * v.imI) * s2_sq
  · simp [qsj]; linear_combination (-2 * v.imK) * s2_sq
  · simp [qsj]; linear_combination (-2 * v.imJ) * s2_sq

theorem val_conj_sju (x : ℍˣ) :
    (((MulAut.conj sju).toMonoidHom x : ℍˣ) : ℍ) = qsj * x * star qsj := by
  simp [MulAut.conj_apply, sju, Units.val_inv_eq_inv_val, inv_eq_star_of_normSq normSq_qsj]

/-- Cohen's binary icosahedral group `I` [Coh80, Example 1.1], conjugated by `(j - k)/√2`. It
contains the pure units `½(φ i + j + φ⁻¹ k)` with even permutations of the coordinates, which
span the lines of `H₃` (`SymplecticReflectionGroup.IsH3Vec`). -/
noncomputable def icoT : Subgroup ℍˣ := cohenI.map (MulAut.conj sju).toMonoidHom

theorem card_icoT : Nat.card icoT = 120 := by
  rw [icoT, Subgroup.card_map_of_injective (MulEquiv.injective _), card_cohenI]

/-- **The system `T`** [Coh80, Table II]: the unit multiples of the real, proper and improper
vectors of the elements of `I'`. -/
def tSet : Set (Fin 4 → ℍ) :=
  {w | ∃ q : ℍ, normSq q = 1 ∧ ∃ h ∈ icoT,
    w = lsmul q (rv h) ∨ w = lsmul q (pvec h) ∨ w = lsmul q (ivec h)}

variable {S : Set (Fin 4 → ℍ)} (hS : IsTSystem S)
include hS

theorem IsTSystem.normSq_of_rv_mem {h : ℍ} (hh : rv h ∈ S) : normSq h = 1 := by
  rw [← sum_normSq_rv]; exact hS.norm_eq _ hh

theorem IsTSystem.rv_neg_mem {h : ℍ} (hh : rv h ∈ S) : rv (-h) ∈ S := by
  rw [rv_neg]; exact hS.smul_mem _ hh _ normSq_neg_one

theorem IsTSystem.rv_one_mem : rv 1 ∈ S := hS.basis_mem 0

/-- `H` is stable under `(x, y) ↦ x ȳ x`. -/
theorem IsTSystem.rv_conj_mem {x y : ℍ} (hx : rv x ∈ S) (hy : rv y ∈ S) :
    rv (x * star y * x) ∈ S := by
  have h := hS.smul_mem _ (hS.refl_mem _ hx _ hy) (-1) normSq_neg_one
  rwa [refl_rv_rv (hS.normSq_of_rv_mem hx), lsmul_neg_one_neg_one] at h

theorem IsTSystem.rv_star_mem {y : ℍ} (hy : rv y ∈ S) : rv (star y) ∈ S := by
  simpa using hS.rv_conj_mem hS.rv_one_mem hy

theorem IsTSystem.rv_sq_mem {x : ℍ} (hx : rv x ∈ S) : rv (x * x) ∈ S := by
  simpa using hS.rv_conj_mem hx hS.rv_one_mem

/-- Changing the signs of the coordinates. -/
theorem IsTSystem.rv_flip_mem {x : ℍ} (hx : rv x ∈ S) {s0 s1 s2 s3 : ℝ}
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1) : rv ⟨s0 * x.re, s1 * x.imI, s2 * x.imJ, s3 * x.imK⟩ ∈ S := by
  have fi : ∀ x : ℍ, rv x ∈ S → rv ⟨x.re, -x.imI, x.imJ, x.imK⟩ ∈ S := fun x hx => by
    convert hS.rv_neg_mem (hS.rv_conj_mem (hS.basis_mem 1) hx) using 2
    ext <;> simp [qbasis, qI]
  have fj : ∀ x : ℍ, rv x ∈ S → rv ⟨x.re, x.imI, -x.imJ, x.imK⟩ ∈ S := fun x hx => by
    convert hS.rv_neg_mem (hS.rv_conj_mem (hS.basis_mem 2) hx) using 2
    ext <;> simp [qbasis, qJ]
  have fk : ∀ x : ℍ, rv x ∈ S → rv ⟨x.re, x.imI, x.imJ, -x.imK⟩ ∈ S := fun x hx => by
    convert hS.rv_neg_mem (hS.rv_conj_mem (hS.basis_mem 3) hx) using 2
    ext <;> simp [qbasis, qK]
  have f0 : ∀ x : ℍ, rv x ∈ S → rv ⟨-x.re, x.imI, x.imJ, x.imK⟩ ∈ S := fun x hx => by
    convert hS.rv_neg_mem (hS.rv_star_mem hx) using 2
    ext <;> simp
  have a0 : rv ⟨s0 * x.re, x.imI, x.imJ, x.imK⟩ ∈ S := by
    rcases h0 with rfl | rfl
    · simpa using hx
    · simpa using f0 x hx
  have a1 : rv ⟨s0 * x.re, s1 * x.imI, x.imJ, x.imK⟩ ∈ S := by
    rcases h1 with rfl | rfl
    · simpa using a0
    · simpa using fi _ a0
  have a2 : rv ⟨s0 * x.re, s1 * x.imI, s2 * x.imJ, x.imK⟩ ∈ S := by
    rcases h2 with rfl | rfl
    · simpa using a1
    · simpa using fj _ a1
  rcases h3 with rfl | rfl
  · simpa using a2
  · simpa using fk _ a2

/-- The squared coordinates of a real root are squared angles. -/
theorem IsTSystem.isGAngle_coord {x : ℍ} (hx : rv x ∈ S) (μ : Fin 4) :
    IsGAngle (qcomp x μ ^ 2) := by
  have h := hS.angle _ (hS.basis_mem μ) _ hx
  rw [normSq_cinner_rv_rv] at h
  convert h using 2
  fin_cases μ <;> simp [qdot, qcomp, qbasis, qI, qJ, qK]

/-! ### The golden root gives the Hurwitz units -/

/-- A golden root with first coordinate `(√5 - 1)/4`. -/
theorem IsTSystem.exists_gold : ∃ x : ℍ, rv x ∈ S ∧ x.re = gl := by
  obtain ⟨x, hx, hre⟩ := hS.gold_mem
  have hn := hS.normSq_of_rv_mem hx
  rw [normSq_def'] at hn
  rcases hre with h | h
  · rw [← gl_sq] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h' | h'
    · exact ⟨x, hx, h'⟩
    · exact ⟨-x, hS.rv_neg_mem hx, by simp [h']⟩
  · refine ⟨x * x, hS.rv_sq_mem hx, ?_⟩
    simp only [Quaternion.re_mul, gl]
    nlinarith

/-- **The Hurwitz unit `½(1 + i + j + k)` is a root.** -/
theorem IsTSystem.half_mem : rv ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ ∈ S := by
  obtain ⟨x, hx, hre⟩ := hS.exists_gold
  have hn := hS.normSq_of_rv_mem hx
  rw [normSq_def', hre, gl_sq] at hn
  -- the coordinates up to sign
  have g1 := hS.isGAngle_coord hx 1
  have g2 := hS.isGAngle_coord hx 2
  have g3 := hS.isGAngle_coord hx 3
  simp only [qcomp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three] at g1 g2 g3
  set y : ℍ := ⟨gl, |x.imI|, |x.imJ|, |x.imK|⟩ with hy_def
  have hy : rv y ∈ S := by
    obtain ⟨s1, h1, e1⟩ := exists_abs_eq_mul x.imI
    obtain ⟨s2, h2, e2⟩ := exists_abs_eq_mul x.imJ
    obtain ⟨s3, h3, e3⟩ := exists_abs_eq_mul x.imK
    convert hS.rv_flip_mem hx (Or.inl rfl) h1 h2 h3 using 2
    ext <;> simp [hre, y, e1, e2, e3]
  -- the squared coordinates are `0, 1/4, (3 + √5)/8` in some order
  obtain ⟨A1, B1, d1, e1⟩ := g1.exists_int
  obtain ⟨A2, B2, d2, e2⟩ := g2.exists_int
  obtain ⟨A3, B3, d3, e3⟩ := g3.exists_int
  obtain ⟨hA, hB⟩ := int_add_mul_sqrt5_eq_zero (p := A1 + A2 + A3 - 5) (r := B1 + B2 + B3 - 1)
    (by push_cast; linear_combination 8 * hn - 8 * e1 - 8 * e2 - 8 * e3)
  rcases d1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases d2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases d3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  (try (exfalso; omega)) <;>
  · have r1 := by first | exact abs_z e1 | exact abs_h e1 | exact abs_g e1
    have r2 := by first | exact abs_z e2 | exact abs_h e2 | exact abs_g e2
    have r3 := by first | exact abs_z e3 | exact abs_h e3 | exact abs_g e3
    rw [hy_def, r1, r2, r3] at hy
    first
    | (exfalso
       have ht := hS.angle _ (hS.h3_mem gl (1 / 2) (-gh) (by simp [IsH3Vec])) _ hy
       rw [normSq_cinner_rv_rv] at ht
       simp only [qdot] at ht
       rcases ht with h | h | h | h | h <;> (simp only [gl, gh] at h; sqrt5_refute h))
    | (convert hS.rv_neg_mem (hS.rv_conj_mem hy (hS.h3_mem (1 / 2) (-gh) (-gl)
          (by simp [IsH3Vec]))) using 2
       ext <;> simp [gl, gh] <;> ring5c)
    | (convert hS.rv_neg_mem (hS.rv_conj_mem hy (hS.h3_mem (-gl) (1 / 2) (-gh)
          (by simp [IsH3Vec]))) using 2
       ext <;> simp [gl, gh] <;> ring5c)
    | (convert hS.rv_neg_mem (hS.rv_conj_mem hy (hS.h3_mem (-gh) (-gl) (1 / 2)
          (by simp [IsH3Vec]))) using 2
       ext <;> simp [gl, gh] <;> ring5c)

/-- **The Hurwitz units are roots.** -/
theorem IsTSystem.hurwitz_mem {s1 s2 s3 : ℝ} (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1) : rv ⟨1 / 2, s1 / 2, s2 / 2, s3 / 2⟩ ∈ S := by
  convert hS.rv_flip_mem hS.half_mem (Or.inl rfl) h1 h2 h3 using 2
  ext <;> simp <;> ring

/-! ### Good lines -/

/-- `r` is good if every root orthogonal to `rv r` is a unit multiple of a real vector. -/
def IsGood (S : Set (Fin 4 → ℍ)) (r : ℍ) : Prop :=
  ∀ y ∈ S, cinner (rv r) y = 0 → IsRealType y

omit hS in
theorem isGood_neg {r : ℍ} (hr : IsGood S r) : IsGood S (-r) := fun y hy h0 => by
  refine hr y hy ?_
  rw [rv_neg, cinner_lsmul_left] at h0
  simpa using h0

theorem IsTSystem.isGood_one : IsGood S 1 := fun y hy h0 => by
  rw [cinner_rv_one] at h0
  exact hS.perp_real y hy h0

/-- **Goodness is preserved by `r ↦ g r̄ g`.** -/
theorem IsTSystem.isGood_conj {g r : ℍ} (hg : rv g ∈ S) (hr : IsGood S r) :
    IsGood S (g * star r * g) := fun y hy h0 => by
  have hgn := hS.normSq_of_rv_mem hg
  have ha := hS.norm_eq _ hg
  obtain ⟨q, h, hq, hh, hy'⟩ := hr _ (hS.refl_mem _ hg _ hy) (by
    rw [← crefl_crefl (cinner_self_eq_one ha) (rv r), cinner_crefl_crefl ha, refl_rv_rv hgn,
      cinner_lsmul_left, h0,
      zero_mul])
  refine ⟨q * -1, g * star h * g, ?_, ?_, ?_⟩
  · rw [normSq.map_mul, hq, normSq_neg_one, one_mul]
  · rw [normSq.map_mul, normSq.map_mul, normSq_star, hgn, hh]; ring
  · rw [← crefl_crefl (cinner_self_eq_one ha) y, hy', crefl_lsmul_right, refl_rv_rv hgn,
      lsmul_lsmul]

theorem IsTSystem.isGood_hurwitz {s1 s2 s3 : ℝ} (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1) : IsGood S ⟨1 / 2, s1 / 2, s2 / 2, s3 / 2⟩ := by
  have hn : ∀ s : ℝ, s = 1 ∨ s = -1 → -s = 1 ∨ -s = -1 := fun s hs => by
    rcases hs with rfl | rfl <;> norm_num
  have := isGood_neg (hS.isGood_conj (hS.hurwitz_mem (hn _ h1) (hn _ h2) (hn _ h3)) hS.isGood_one)
  have q1 : s1 ^ 2 = 1 := by rcases h1 with rfl | rfl <;> norm_num
  have q2 : s2 ^ 2 = 1 := by rcases h2 with rfl | rfl <;> norm_num
  have q3 : s3 ^ 2 = 1 := by rcases h3 with rfl | rfl <;> norm_num
  convert this using 1
  ext <;> simp <;> first | ring1 | linear_combination (1 / 4 : ℝ) * q1 + 1 / 4 * q2 + 1 / 4 * q3 |
    linear_combination (-1 / 4 : ℝ) * q1 - 1 / 4 * q2 - 1 / 4 * q3

theorem IsTSystem.isGood_qb (μ : Fin 4) : IsGood S (qbasis μ) := by
  have hr := hS.isGood_hurwitz (s1 := -1) (s2 := -1) (s3 := -1) (Or.inr rfl) (Or.inr rfl)
    (Or.inr rfl)
  fin_cases μ
  · exact hS.isGood_one
  · convert hS.isGood_conj (hS.hurwitz_mem (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)) hr using 1
    ext <;> simp [qbasis, qI] <;> norm_num
  · convert hS.isGood_conj (hS.hurwitz_mem (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)) hr using 1
    ext <;> simp [qbasis, qJ] <;> norm_num
  · convert hS.isGood_conj (hS.hurwitz_mem (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)) hr using 1
    ext <;> simp [qbasis, qK] <;> norm_num

/-- **The dichotomy.** A root that is not a unit multiple of a real vector has Gram matrix
`I/4`. -/
theorem IsTSystem.gram_of_not_real {y : Fin 4 → ℍ} (hy : y ∈ S) (hn : ¬ IsRealType y) :
    ∀ μ ν, (y μ * star (y ν)).re = if μ = ν then 1 / 4 else 0 := by
  -- the squared angles with good lines are nonzero
  have hval : ∀ r : ℍ, rv r ∈ S → IsGood S r →
      IsGAngle (normSq (cinner (rv r) y)) ∧ normSq (cinner (rv r) y) ≠ 0 := fun r hr hg =>
    ⟨hS.angle _ hr _ hy, fun h0 => hn (hg y hy (normSq_eq_zero.mp h0))⟩
  set G : Fin 4 → Fin 4 → ℝ := fun μ ν => (y μ * star (y ν)).re with hG
  have hsym : ∀ μ ν, G ν μ = G μ ν := fun μ ν => by
    simp only [G]
    rw [← Quaternion.re_star, star_mul, star_star]
  have hdiag : ∀ μ, G μ μ = normSq (y μ) := fun μ => by
    simp only [G, Quaternion.self_mul_star, Quaternion.re_coe]
  -- the basis lines
  have hb : ∀ μ, G μ μ = 1 / 4 := by
    have := quarter_of_sum_gangle (n := 4) (fun μ => G μ μ)
      (fun μ => by
        have := (hval _ (hS.basis_mem μ) (hS.isGood_qb μ)).1
        rwa [cinner_rv_qb, ← hdiag] at this)
      (fun μ => by
        have := (hval _ (hS.basis_mem μ) (hS.isGood_qb μ)).2
        rwa [cinner_rv_qb, ← hdiag] at this)
      (by simp only [hdiag]; rw [hS.norm_eq _ hy]; norm_num)
    exact this
  -- the half lines
  have hl : ∀ s1 s2 s3 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
      normSq (cinner (rv ⟨1 / 2, s1 / 2, s2 / 2, s3 / 2⟩) y) =
        1 / 4 * (1 + 2 * (s1 * G 0 1 + s2 * G 0 2 + s3 * G 0 3 + s1 * s2 * G 1 2 +
          s1 * s3 * G 1 3 + s2 * s3 * G 2 3)) := fun s1 s2 s3 h1 h2 h3 => by
    have q1 : s1 ^ 2 = 1 := by rcases h1 with rfl | rfl <;> norm_num
    have q2 : s2 ^ 2 = 1 := by rcases h2 with rfl | rfl <;> norm_num
    have q3 : s3 ^ 2 = 1 := by rcases h3 with rfl | rfl <;> norm_num
    rw [cinner_rv_left, normSq_sum_coe_mul]
    simp only [Fin.sum_univ_four, qcomp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    have e10 := hsym 0 1
    have e20 := hsym 0 2
    have e30 := hsym 0 3
    have e21 := hsym 1 2
    have e31 := hsym 1 3
    have e32 := hsym 2 3
    have b0 := hb 0
    have b1 := hb 1
    have b2 := hb 2
    have b3 := hb 3
    simp only [G] at e10 e20 e30 e21 e31 e32 b0 b1 b2 b3 ⊢
    rw [e10, e20, e30, e21, e31, e32, b0, b1, b2, b3]
    linear_combination (1 / 16 : ℝ) * q1 + 1 / 16 * q2 + 1 / 16 * q3
  have hq : ∀ s1 s2 s3 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
      IsGAngle (1 / 4 * (1 + 2 * (s1 * G 0 1 + s2 * G 0 2 + s3 * G 0 3 + s1 * s2 * G 1 2 +
          s1 * s3 * G 1 3 + s2 * s3 * G 2 3))) ∧
      1 / 4 * (1 + 2 * (s1 * G 0 1 + s2 * G 0 2 + s3 * G 0 3 + s1 * s2 * G 1 2 +
          s1 * s3 * G 1 3 + s2 * s3 * G 2 3)) ≠ 0 := fun s1 s2 s3 h1 h2 h3 => by
    rw [← hl s1 s2 s3 h1 h2 h3]
    exact hval _ (hS.hurwitz_mem h1 h2 h3) (hS.isGood_hurwitz h1 h2 h3)
  set L : ℝ → ℝ → ℝ → ℝ := fun s1 s2 s3 => 1 / 4 * (1 + 2 * (s1 * G 0 1 + s2 * G 0 2 +
    s3 * G 0 3 + s1 * s2 * G 1 2 + s1 * s3 * G 1 3 + s2 * s3 * G 2 3)) with hL
  have p : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have m : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have h8 := quarter_of_sum_gangle (n := 8)
    ![L 1 1 1, L 1 1 (-1), L 1 (-1) 1, L 1 (-1) (-1), L (-1) 1 1, L (-1) 1 (-1), L (-1) (-1) 1,
      L (-1) (-1) (-1)]
    (fun i => by
      fin_cases i
      exacts [(hq _ _ _ p p p).1, (hq _ _ _ p p m).1, (hq _ _ _ p m p).1, (hq _ _ _ p m m).1,
        (hq _ _ _ m p p).1, (hq _ _ _ m p m).1, (hq _ _ _ m m p).1, (hq _ _ _ m m m).1])
    (fun i => by
      fin_cases i
      exacts [(hq _ _ _ p p p).2, (hq _ _ _ p p m).2, (hq _ _ _ p m p).2, (hq _ _ _ p m m).2,
        (hq _ _ _ m p p).2, (hq _ _ _ m p m).2, (hq _ _ _ m m p).2, (hq _ _ _ m m m).2])
    (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, L]; simp; ring)
  have v0 := h8 0
  have v1 := h8 1
  have v2 := h8 2
  have v3 := h8 3
  have v4 := h8 4
  have v5 := h8 5
  have v6 := h8 6
  have v7 := h8 7
  simp only [L, Matrix.cons_val, Fin.isValue] at v0 v1 v2 v3 v4 v5 v6 v7
  have o01 : G 0 1 = 0 := by linarith
  have o02 : G 0 2 = 0 := by linarith
  have o03 : G 0 3 = 0 := by linarith
  have o12 : G 1 2 = 0 := by linarith
  have o13 : G 1 3 = 0 := by linarith
  have o23 : G 2 3 = 0 := by linarith
  intro μ ν
  change G μ ν = _
  fin_cases μ <;> fin_cases ν <;>
    simp [hb, o01, o02, o03, o12, o13, o23, hsym 0 1 ▸ o01, hsym 0 2 ▸ o02, hsym 0 3 ▸ o03,
      hsym 1 2 ▸ o12, hsym 1 3 ▸ o13, hsym 2 3 ▸ o23]

/-! ### The group `H` -/

theorem IsTSystem.mem_of_lsmul_mem {q : ℍ} (hq : normSq q = 1) {w : Fin 4 → ℍ}
    (hw : lsmul q w ∈ S) : w ∈ S := by
  have := hS.smul_mem _ hw (star q) (by rw [normSq_star, hq])
  rwa [lsmul_lsmul, star_mul_self_eq_one hq, lsmul_one] at this

theorem IsTSystem.normSq_of_pvec_mem {p : ℍ} (hp : pvec p ∈ S) : normSq p = 1 := by
  rw [← sum_normSq_pvec]; exact hS.norm_eq _ hp

theorem IsTSystem.ivec_mem {h p : ℍ} (hh : rv h ∈ S) (hp : pvec p ∈ S) : ivec (h * p) ∈ S := by
  have hn := hS.normSq_of_rv_mem hh
  have := hS.refl_mem _ hh _ hp
  rw [refl_rv_pvec hn] at this
  exact hS.mem_of_lsmul_mem (by rw [normSq_neg, hn]) this

theorem IsTSystem.pvec_mem {h p : ℍ} (hh : rv h ∈ S) (hp : ivec p ∈ S) :
    pvec (star h * p) ∈ S := by
  have hn := hS.normSq_of_rv_mem hh
  have := hS.refl_mem _ hh _ hp
  rw [refl_rv_ivec hn] at this
  exact hS.mem_of_lsmul_mem (by rw [normSq_neg, normSq_star, hn]) this

theorem IsTSystem.pvec_of_ivec {p : ℍ} (hp : ivec p ∈ S) : pvec p ∈ S := by
  simpa using hS.pvec_mem hS.rv_one_mem hp

theorem IsTSystem.ivec_of_pvec {p : ℍ} (hp : pvec p ∈ S) : ivec p ∈ S := by
  simpa using hS.ivec_mem hS.rv_one_mem hp

theorem IsTSystem.rv_mem_of {p q : ℍ} (hp : pvec p ∈ S) (hq : ivec q ∈ S) :
    rv (q * star p) ∈ S := by
  have := hS.refl_mem _ hp _ hq
  rw [refl_pvec_ivec (hS.normSq_of_pvec_mem hp)] at this
  exact hS.mem_of_lsmul_mem (hS.normSq_of_pvec_mem hp) this

/-- Some proper vector is a root. -/
theorem IsTSystem.exists_pvec_mem : ∃ p : ℍ, pvec p ∈ S := by
  obtain ⟨y, hy, hn⟩ := hS.not_real
  obtain ⟨q, p, hq, -, h | h⟩ := exists_of_gram (hS.gram_of_not_real hy hn)
  · exact ⟨p, hS.mem_of_lsmul_mem hq (h ▸ hy)⟩
  · exact ⟨p, hS.pvec_of_ivec (hS.mem_of_lsmul_mem hq (h ▸ hy))⟩

theorem IsTSystem.rv_mul_mem {x y : ℍ} (hx : rv x ∈ S) (hy : rv y ∈ S) : rv (x * y) ∈ S := by
  obtain ⟨p, hp⟩ := hS.exists_pvec_mem
  have h1 := hS.ivec_mem hx (hS.pvec_of_ivec (hS.ivec_mem hy hp))
  have := hS.rv_mem_of hp h1
  rwa [← mul_assoc x, mul_assoc (x * y), mul_star_self_eq_one (hS.normSq_of_pvec_mem hp),
    mul_one] at this

/-- The group `H` of the quaternions `h` with `rv h ∈ S`. -/
noncomputable def IsTSystem.group : Subgroup ℍˣ where
  carrier := {u | rv (u : ℍ) ∈ S}
  mul_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    exact hS.rv_mul_mem hx hy
  one_mem' := hS.rv_one_mem
  inv_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Units.val_inv_eq_inv_val, inv_eq_star_of_normSq (hS.normSq_of_rv_mem hu)]
    exact hS.rv_star_mem hu

theorem IsTSystem.mem_group {u : ℍˣ} : u ∈ hS.group ↔ rv (u : ℍ) ∈ S := Iff.rfl

omit hS in
/-- The coordinates of an element of `H` take finitely many values. -/
theorem coord_mem_of_isGAngle {c : ℝ} (h : IsGAngle (c ^ 2)) :
    c ∈ ({0, 1 / 2, -1 / 2, gl, -gl, gh, -gh, 1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h with h | h | h | h | h
  · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.mp h)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show c ^ 2 = (1 / 2) ^ 2 by rw [h]; norm_num) with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl (by rw [h']; norm_num)))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans gl_sq.symm) with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans gh_sq.symm) with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show c ^ 2 = 1 ^ 2 by rw [h]; norm_num) with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))

theorem IsTSystem.finite_group : Finite hS.group := by
  set V : Finset ℝ := {0, 1 / 2, -1 / 2, gl, -gl, gh, -gh, 1, -1}
  have hQ : {q : ℍ | q.re ∈ V ∧ q.imI ∈ V ∧ q.imJ ∈ V ∧ q.imK ∈ V}.Finite := by
    refine ((V ×ˢ V ×ˢ V ×ˢ V : Finset _).finite_toSet.image
      (fun t : ℝ × ℝ × ℝ × ℝ => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : ℍ))).subset ?_
    rintro q ⟨h0, h1, h2, h3⟩
    exact ⟨(q.re, q.imI, q.imJ, q.imK), by simp [h0, h1, h2, h3], rfl⟩
  have hsub : (hS.group : Set ℍˣ) ⊆ Units.val ⁻¹' {q : ℍ | q.re ∈ V ∧ q.imI ∈ V ∧ q.imJ ∈ V ∧
      q.imK ∈ V} := fun u hu => by
    have hu' : rv (u : ℍ) ∈ S := hu
    have g := fun μ => coord_mem_of_isGAngle (hS.isGAngle_coord hu' μ)
    exact ⟨g 0, g 1, g 2, g 3⟩
  exact ((hQ.preimage Units.val_injective.injOn).subset hsub).to_subtype

theorem IsTSystem.icoT_le_group : icoT ≤ hS.group := by
  rw [icoT, Subgroup.map_le_iff_le_comap, cohenI, Subgroup.closure_le]
  rintro x (⟨c, hc, hx | hx⟩ | hx) <;>
    simp only [SetLike.mem_coe, Subgroup.mem_comap, hS.mem_group, val_conj_sju, conj_qsj]
  · rw [show ((x : ℍˣ) : ℍ) = (x : ℍ) from rfl] at hx
    rw [hx]
    rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl
    · convert hS.basis_mem 0 using 2; ext <;> simp [qbasis]
    · convert hS.rv_neg_mem (hS.basis_mem 0) using 2; ext <;> simp [qbasis]
    · convert hS.rv_neg_mem (hS.basis_mem 1) using 2; ext <;> simp [qbasis, qI]
    · convert hS.basis_mem 1 using 2; ext <;> simp [qbasis, qI]
  · rw [show ((x : ℍˣ) : ℍ) = (x : ℍ) from rfl] at hx
    rw [hx]
    rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl
    · convert hS.rv_neg_mem (hS.basis_mem 2) using 2; ext <;> simp [qbasis, qJ, qk]
    · convert hS.basis_mem 2 using 2; ext <;> simp [qbasis, qJ, qk]
    · convert hS.basis_mem 3 using 2; ext <;> simp [qbasis, qK, qk]
    · convert hS.rv_neg_mem (hS.basis_mem 3) using 2; ext <;> simp [qbasis, qK, qk]
  · rw [Set.mem_singleton_iff.mp hx]
    convert hS.rv_mul_mem (hS.h3_mem (1 / 2) (-gh) (-gl) (by simp [IsH3Vec])) (hS.basis_mem 2)
      using 2
    ext <;> simp [σu, qσ, gr, gh, gl, qbasis, qJ] <;> ring

/-- **`H = I'`.** -/
theorem IsTSystem.group_eq : hS.group = icoT := by
  have hle := hS.icoT_le_group
  have := hS.finite_group
  set φ := (MulAut.conj sju).toMonoidHom
  have hφ : Function.Injective φ := MulEquiv.injective _
  have hx : φ σu ∈ hS.group := hle (Subgroup.mem_map_of_mem _ σu_mem_cohenI)
  have hy : φ (iu * σu * iu⁻¹) ∈ hS.group := hle (Subgroup.mem_map_of_mem _
    (cohenI.mul_mem (cohenI.mul_mem iu_mem_cohenI σu_mem_cohenI) (cohenI.inv_mem iu_mem_cohenI)))
  have hxy : φ σu ^ 2 * φ (iu * σu * iu⁻¹) ^ 2 ≠ φ (iu * σu * iu⁻¹) ^ 2 * φ σu ^ 2 := fun h =>
    cohenI_sq_ne (hφ (by simpa only [map_mul, map_pow] using h))
  have hdvd : 120 ∣ Nat.card hS.group := card_icoT ▸ Subgroup.card_dvd_of_le hle
  have hcard : Nat.card hS.group ≤ Nat.card icoT := by
    rw [card_icoT]
    rcases card_of_not_conj (not_conj_of_sq_ne hx hy hxy) with h | h | h <;>
      rw [h] at hdvd ⊢ <;> omega
  exact (Subgroup.eq_of_le_of_card_ge hle hcard).symm

theorem IsTSystem.rv_mem_iff {h : ℍ} (hh : normSq h = 1) :
    rv h ∈ S ↔ Units.mk0 h (fun h0 => by simp [h0] at hh) ∈ icoT := by
  rw [← hS.group_eq, hS.mem_group]; rfl

/-! ### The main theorem -/

omit hS in
theorem lsmul_rv_mul (q h c : ℍ) :
    (fun μ => lsmul q (rv h) μ * c) = lsmul (q * c) (rv h) := by
  funext μ
  simp only [lsmul, rv, mul_assoc, Quaternion.coe_commutes]

omit hS in
theorem lsmul_pvec_mul (q p c : ℍ) :
    (fun μ => lsmul q (pvec p) μ * c) = lsmul q (pvec (p * c)) := by
  funext μ; simp only [lsmul, pvec, mul_assoc]

omit hS in
theorem lsmul_ivec_mul (q p c : ℍ) :
    (fun μ => lsmul q (ivec p) μ * c) = lsmul q (ivec (p * c)) := by
  funext μ; simp only [lsmul, ivec, mul_assoc]

/-- **The system `T` in coordinates.** After multiplying all coordinates from the right by a
common unit, `S` is the system `T` of [Coh80, Table II]. -/
theorem IsTSystem.eq_tSet : ∃ c : ℍ, normSq c = 1 ∧ rmulSet S (fun _ => c) = tSet := by
  obtain ⟨p, hp⟩ := hS.exists_pvec_mem
  have hpn := hS.normSq_of_pvec_mem hp
  have hpp : ∀ x : ℍ, x * p * star p = x := fun x => by
    rw [mul_assoc, mul_star_self_eq_one hpn, mul_one]
  have hmem : ∀ h : ℍ, rv h ∈ S → ∃ u ∈ icoT, (u : ℍ) = h := fun h hh =>
    ⟨_, (hS.rv_mem_iff (hS.normSq_of_rv_mem hh)).mp hh, rfl⟩
  refine ⟨p, hpn, Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · change (fun μ => w μ * p) ∈ S at hw
    set W : Fin 4 → ℍ := fun μ => w μ * p with hW
    have hw' : w = fun μ => W μ * star p := by funext μ; simp only [W]; rw [hpp]
    by_cases hr : IsRealType W
    · obtain ⟨q, h, hq, -, he⟩ := hr
      obtain ⟨u, hu, rfl⟩ := hmem h (hS.mem_of_lsmul_mem hq (he ▸ hw))
      refine ⟨q * star p, by rw [normSq.map_mul, normSq_star, hq, hpn, one_mul], u, hu,
        Or.inl ?_⟩
      rw [hw', he, lsmul_rv_mul]
    · obtain ⟨q, p', hq, -, he | he⟩ := exists_of_gram (hS.gram_of_not_real hw hr)
      · have h1 := hS.mem_of_lsmul_mem hq (he ▸ hw)
        obtain ⟨u, hu, hu'⟩ := hmem _ (hS.rv_mem_of hp (hS.ivec_of_pvec h1))
        refine ⟨q, hq, u, hu, Or.inr (Or.inl ?_)⟩
        rw [hw', he, lsmul_pvec_mul, hu']
      · have h1 := hS.mem_of_lsmul_mem hq (he ▸ hw)
        obtain ⟨u, hu, hu'⟩ := hmem _ (hS.rv_mem_of hp h1)
        refine ⟨q, hq, u, hu, Or.inr (Or.inr ?_)⟩
        rw [hw', he, lsmul_ivec_mul, hu']
  · obtain ⟨q, hq, u, hu, he | he | he⟩ := hw <;> change (fun μ => w μ * p) ∈ S <;>
      rw [← hS.group_eq] at hu <;> rw [he]
    · rw [lsmul_rv_mul]
      exact hS.smul_mem _ hu _ (by rw [normSq.map_mul, hq, hpn, one_mul])
    · rw [lsmul_pvec_mul]
      exact hS.smul_mem _ (hS.pvec_of_ivec (hS.ivec_mem hu hp)) _ hq
    · rw [lsmul_ivec_mul]
      exact hS.smul_mem _ (hS.ivec_mem hu hp) _ hq

end SymplecticReflectionGroup
