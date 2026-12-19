/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.S3Group
public import Ulthiel.SymplecticReflectionGroup.Classification.CoordQ

/-!
# The symplectic reflection group of the system `Q`

Let `ω = (i + (√6/2)(j + k))/2`. Then `ω² = -1` and `ω i + i ω = -1`, so the integral combinations
of `1, i, ω, iω` form a discrete subring `O` of `ℍ` (`SymplecticReflectionGroup.qOrder`). With
respect to `O`, the frame vectors, the vectors `w (eₗ + u eₘ)` with `w = (1 + i)/2` and
`u ∈ {±1, ±i}`, and the vector `(1/2, 1/2, y₀)` with `y₀ = (1 + i + √6 j)/4` have integral doubled
inner products. The reflections in the vectors `(eₗ + u eₘ)/√2` permute the coordinates and multiply
them by phases; they carry `(1/2, 1/2, y₀)` to all vectors of the third kind of the system `Q` of
[Coh80, Table II]. Hence the reflections in the vectors of `Q` generate a symplectic reflection
group (`SymplecticReflectionGroup.isSymplecticReflectionGroup_qSet`).

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the group of the
system `Q` exists. The construction is our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-! ### The order -/

/-- `a + b i + c ω + d iω` with `ω = (i + (√6/2)(j + k))/2`, so `iω = (-1 + (√6/2)(k - j))/2`. -/
noncomputable def qint (a b c d : ℤ) : ℍ :=
  ⟨a - d / 2, b + c / 2, (c - d) * (Real.sqrt 6 / 4), (c + d) * (Real.sqrt 6 / 4)⟩

theorem sqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

theorem qint_mul (a b c d e f g h : ℤ) :
    qint a b c d * qint e f g h =
      qint (a * e - b * f - c * g - c * f - d * h) (a * f + b * e + c * h - d * f - d * g)
        (a * g + c * e - b * h - c * h + d * f) (a * h + d * e + b * g - c * f - d * h) := by
  ext <;> simp [qint] <;> ring_nf <;> simp only [sqrt6_sq] <;> ring

theorem qint_add (a b c d e f g h : ℤ) :
    qint a b c d + qint e f g h = qint (a + e) (b + f) (c + g) (d + h) := by
  ext <;> simp [qint] <;> ring

theorem qint_neg (a b c d : ℤ) : -qint a b c d = qint (-a) (-b) (-c) (-d) := by
  ext <;> simp [qint] <;> ring

theorem qint_star (a b c d : ℤ) : star (qint a b c d) = qint (a - d) (-b) (-c) (-d) := by
  ext <;> simp [qint] <;> ring

/-- The order `ℤ⟨1, i, ω, iω⟩`. -/
noncomputable def qOrder : Subring ℍ where
  carrier := {x | ∃ a b c d : ℤ, x = qint a b c d}
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    exact ⟨_, _, _, _, qint_mul a b c d e f g h⟩
  one_mem' := ⟨1, 0, 0, 0, by ext <;> simp [qint]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    exact ⟨_, _, _, _, qint_add a b c d e f g h⟩
  zero_mem' := ⟨0, 0, 0, 0, by ext <;> simp [qint]⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d, rfl⟩
    exact ⟨_, _, _, _, qint_neg a b c d⟩

theorem qint_mem (a b c d : ℤ) : qint a b c d ∈ qOrder := ⟨a, b, c, d, rfl⟩

theorem star_mem_qOrder {x : ℍ} (hx : x ∈ qOrder) : star x ∈ qOrder := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  rw [qint_star]; exact qint_mem _ _ _ _

theorem finite_qOrder (C : ℝ) : {q : ℍ | q ∈ qOrder ∧ normSq q ≤ C}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * C + 4)
  set I : Set ℤ := Set.Icc (-(N : ℤ)) N
  have hI : (I ×ˢ I ×ˢ I ×ˢ I).Finite :=
    (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
      (Set.finite_Icc _ _)))
  refine (hI.image fun t : ℤ × ℤ × ℤ × ℤ => qint t.1 t.2.1 t.2.2.1 t.2.2.2).subset ?_
  rintro _ ⟨⟨a, b, c, d, rfl⟩, hle⟩
  rw [normSq_def'] at hle
  simp only [qint] at hle
  have e : ((c : ℝ) - d) ^ 2 * (Real.sqrt 6 / 4) ^ 2 + ((c : ℝ) + d) ^ 2 * (Real.sqrt 6 / 4) ^ 2 =
      3 / 4 * ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) := by
    rw [div_pow, sqrt6_sq]; ring
  have h1 := sq_nonneg ((a : ℝ) - d / 2)
  have h2 := sq_nonneg ((b : ℝ) + c / 2)
  have hcd : 3 / 4 * ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) ≤ C := by nlinarith
  have hC : 0 ≤ C := by nlinarith [sq_nonneg (c : ℝ), sq_nonneg (d : ℝ)]
  have hN' : (4 * C + 4 : ℝ) ≤ N := hN
  have bound : ∀ x : ℤ, (x : ℝ) ^ 2 ≤ 4 * C + 4 → x ∈ I := fun x hx => by
    have h2 : |(x : ℝ)| ≤ N := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((x : ℝ) ^ 2) ≤ Real.sqrt ((N : ℝ) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [sq_nonneg ((N : ℝ) - 1)]
        _ = N := Real.sqrt_sq (Nat.cast_nonneg _)
    rw [abs_le] at h2
    exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  refine ⟨(a, b, c, d), ⟨bound _ ?_, bound _ ?_, bound _ ?_, bound _ ?_⟩, rfl⟩
  · nlinarith [sq_nonneg ((a : ℝ) + d / 2), sq_nonneg (c : ℝ), sq_nonneg (d : ℝ)]
  · nlinarith [sq_nonneg ((b : ℝ) - c / 2), sq_nonneg (c : ℝ), sq_nonneg (d : ℝ)]
  · nlinarith [sq_nonneg (d : ℝ)]
  · nlinarith [sq_nonneg (c : ℝ)]

theorem mem_qOrder_of_phC4 {u : ℍ} (hu : u ∈ phC4) : u ∈ qOrder := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact qOrder.one_mem
  · exact qOrder.neg_mem qOrder.one_mem
  · exact ⟨0, 1, 0, 0, by ext <;> simp [qint, qI]⟩
  · exact qOrder.neg_mem ⟨0, 1, 0, 0, by ext <;> simp [qint, qI]⟩

theorem two_mem_qOrder : (2 : ℍ) ∈ qOrder := by
  have := qOrder.add_mem qOrder.one_mem qOrder.one_mem; rwa [one_add_one_eq_two] at this

theorem two_mul_wq_mem : 2 * wq ∈ qOrder :=
  ⟨1, 1, 0, 0, by rw [two_eq_coe, Quaternion.coe_mul_eq_smul]; ext <;> simp [qint, wq]⟩

theorem two_mul_qy_mem : 2 * qy ∈ qOrder :=
  ⟨0, 0, 1, -1, by rw [two_eq_coe, Quaternion.coe_mul_eq_smul]; ext <;> simp [qint, qy] <;> ring⟩

theorem two_mul_half : (2 : ℍ) * ((1 / 2 : ℝ) : ℍ) = 1 := by
  rw [two_eq_coe, ← Quaternion.coe_mul]; norm_num

/-! ### Complex quaternions commute with `w` -/

/-- A quaternion in `ℂ = ℝ + ℝi`. -/
def IsCplx (x : ℍ) : Prop := x.imJ = 0 ∧ x.imK = 0

theorem IsCplx.mul {x y : ℍ} (hx : IsCplx x) (hy : IsCplx y) : IsCplx (x * y) := by
  constructor <;> simp [hx.1, hx.2, hy.1, hy.2]

theorem IsCplx.add {x y : ℍ} (hx : IsCplx x) (hy : IsCplx y) : IsCplx (x + y) := by
  constructor <;> simp [hx.1, hx.2, hy.1, hy.2]

theorem IsCplx.star {x : ℍ} (hx : IsCplx x) : IsCplx (star x) := by
  constructor <;> simp [hx.1, hx.2]

theorem isCplx_of_phC4 {u : ℍ} (hu : u ∈ phC4) : IsCplx u := by
  rcases hu with rfl | rfl | rfl | rfl <;> constructor <;> simp [qI]

theorem isCplx_cbasis {k : ℕ} (i j : Fin k) : IsCplx (cbasis i j) := by
  unfold cbasis; split_ifs <;> constructor <;> simp

theorem wq_comm {z : ℍ} (hz : IsCplx z) : wq * z = z * wq := by
  ext <;> simp [wq, hz.1, hz.2] <;> ring

/-! ### The vectors -/

/-- `w (eₗ + u eₘ)` in `ℍ³`. -/
noncomputable def pw3 (l m : Fin 3) (u : ℍ) : Fin 3 → ℍ :=
  fun j => wq * (cbasis l j + u * cbasis m j)

/-- The vector `(1/2, 1/2, y₀)`. -/
noncomputable def t0 : Fin 3 → ℍ := ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), qy]

/-- The vectors `eᵢ`, `w (eₗ + u eₘ)` with `u ∈ P`, and `(1/2, 1/2, y₀)`. -/
def cBase (P : Set ℍ) (y₀ : ℍ) : Set (Fin 3 → ℍ) :=
  {w | (∃ i, w = cbasis i) ∨ (∃ l m u, l ≠ m ∧ u ∈ P ∧ w = pw3 l m u) ∨
    w = ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y₀]}

/-- The vectors from which the lines of `Q` are obtained. -/
noncomputable abbrev qBase : Set (Fin 3 → ℍ) := cBase phC4 qy

theorem sum_normSq_cBase {P : Set ℍ} {y₀ : ℍ} (hP : ∀ u ∈ P, normSq u = 1)
    (hy₀ : normSq y₀ = 1 / 2) {w : Fin 3 → ℍ} (hw : w ∈ cBase P y₀) : ∑ i, normSq (w i) = 1 := by
  rcases hw with ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | rfl
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [cbasis, hj]) (by simp)]; simp [cbasis]
  · have hu1 : normSq u = 1 := hP u hu
    have : ∀ j, normSq (pw3 l m u j) =
        (if j = l then 1 / 2 else 0) + (if j = m then 1 / 2 else 0) := by
      intro j
      by_cases hl : j = l <;> by_cases hm : j = m
      · exact absurd (hl.symm.trans hm) hlm
      · rw [hl]; simp [pw3, cbasis, hlm, normSq_wq]
      · rw [hm]; simp [pw3, cbasis, hlm.symm, normSq_wq, hu1]
      · simp [pw3, cbasis, hl, hm]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  · rw [Fin.sum_univ_three]
    show normSq ((1 / 2 : ℝ) : ℍ) + normSq ((1 / 2 : ℝ) : ℍ) + normSq y₀ = 1
    rw [normSq_coe, hy₀]; norm_num

theorem sum_normSq_qBase {w : Fin 3 → ℍ} (hw : w ∈ qBase) : ∑ i, normSq (w i) = 1 :=
  sum_normSq_cBase (fun u hu => by rcases hu with rfl | rfl | rfl | rfl <;> simp [qI, normSq_def'])
    normSq_qy hw

theorem two_mul_coord_qBase {w : Fin 3 → ℍ} (hw : w ∈ qBase) (j : Fin 3) : 2 * w j ∈ qOrder := by
  rcases hw with ⟨i, rfl⟩ | ⟨l, m, u, -, hu, rfl⟩ | rfl
  · unfold cbasis; split_ifs
    · rw [mul_one]; exact two_mem_qOrder
    · rw [mul_zero]; exact qOrder.zero_mem
  · have hc : ∀ i : Fin 3, cbasis i j ∈ qOrder := fun i => by
      unfold cbasis; split_ifs
      · exact qOrder.one_mem
      · exact qOrder.zero_mem
    rw [pw3, ← mul_assoc]
    exact qOrder.mul_mem two_mul_wq_mem
      (qOrder.add_mem (hc l) (qOrder.mul_mem (mem_qOrder_of_phC4 hu) (hc m)))
  · fin_cases j
    · show 2 * ((1 / 2 : ℝ) : ℍ) ∈ qOrder
      rw [two_mul_half]; exact qOrder.one_mem
    · show 2 * ((1 / 2 : ℝ) : ℍ) ∈ qOrder
      rw [two_mul_half]; exact qOrder.one_mem
    · exact two_mul_qy_mem

theorem two_cinner_pw3_pw3 {l m l' m' : Fin 3} {u u' : ℍ} (hu : u ∈ phC4) (hu' : u' ∈ phC4) :
    2 * cinner (pw3 l' m' u') (pw3 l m u) ∈ qOrder := by
  set y : Fin 3 → ℍ := fun j => cbasis l j + u * cbasis m j
  set y' : Fin 3 → ℍ := fun j => cbasis l' j + u' * cbasis m' j
  have hy : ∀ j, IsCplx (y j) ∧ y j ∈ qOrder := fun j =>
    ⟨(isCplx_cbasis l j).add ((isCplx_of_phC4 hu).mul (isCplx_cbasis m j)),
      qOrder.add_mem (by unfold cbasis; split_ifs <;> simp [qOrder.one_mem, qOrder.zero_mem])
        (qOrder.mul_mem (mem_qOrder_of_phC4 hu)
          (by unfold cbasis; split_ifs <;> simp [qOrder.one_mem, qOrder.zero_mem]))⟩
  have hy' : ∀ j, IsCplx (y' j) ∧ y' j ∈ qOrder := fun j =>
    ⟨(isCplx_cbasis l' j).add ((isCplx_of_phC4 hu').mul (isCplx_cbasis m' j)),
      qOrder.add_mem (by unfold cbasis; split_ifs <;> simp [qOrder.one_mem, qOrder.zero_mem])
        (qOrder.mul_mem (mem_qOrder_of_phC4 hu')
          (by unfold cbasis; split_ifs <;> simp [qOrder.one_mem, qOrder.zero_mem]))⟩
  have e : 2 * cinner (pw3 l' m' u') (pw3 l m u) = ∑ j, y j * star (y' j) := by
    simp only [cinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show 2 * (wq * y j * star (wq * y' j)) = _
    rw [star_mul, show wq * y j * (star (y' j) * star wq) = wq * (y j * star (y' j)) * star wq by
        noncomm_ring, wq_comm ((hy j).1.mul (hy' j).1.star), mul_assoc, self_mul_star, normSq_wq,
      Quaternion.mul_coe_eq_smul, two_eq_coe, Quaternion.coe_mul_eq_smul, smul_smul]
    norm_num
  rw [e]
  exact Subring.sum_mem _ fun j _ => qOrder.mul_mem (hy j).2 (star_mem_qOrder (hy' j).2)

theorem sum_mul_cbasis {k : ℕ} (a : Fin k → ℍ) (l : Fin k) : ∑ j, a j * cbasis l j = a l := by
  have := cinner_cbasis l a
  simp only [cinner] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cbasis; split_ifs <;> simp

theorem cinner_pw3 (l m : Fin 3) (u : ℍ) (a : Fin 3 → ℍ) :
    cinner (pw3 l m u) a = (a l + a m * star u) * star wq := by
  have e : ∀ j, a j * star (pw3 l m u j) =
      (a j * cbasis l j + a j * cbasis m j * star u) * star wq := fun j => by
    have hc : ∀ i : Fin 3, star (cbasis i j) = cbasis i j := fun i => by
      unfold cbasis; split_ifs <;> simp
    rw [pw3, star_mul, star_add, star_mul, hc, hc]; noncomm_ring
  simp only [cinner, e, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_mul_cbasis]

theorem qS1 {u : ℍ} (hu : u ∈ phC4) : (1 + 1 * star u) * star wq ∈ qOrder := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨1, -1, 0, 0, by ext <;> simp [qint, wq] <;> norm_num⟩
  · exact ⟨0, 0, 0, 0, by ext <;> simp [qint, wq]⟩
  · exact ⟨0, -1, 0, 0, by ext <;> simp [qint, wq, qI]; norm_num⟩
  · exact ⟨1, 0, 0, 0, by ext <;> simp [qint, wq, qI]; norm_num⟩

theorem qS2 {u : ℍ} (hu : u ∈ phC4) : (1 + 2 * qy * star u) * star wq ∈ qOrder := by
  rw [two_eq_coe, Quaternion.coe_mul_eq_smul]
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨1, -1, 1, 0, by ext <;> simp [qint, wq, qy] <;> ring⟩
  · exact ⟨0, 0, -1, 0, by ext <;> simp [qint, wq, qy] <;> ring⟩
  · exact ⟨1, -1, 0, 1, by ext <;> simp [qint, wq, qy, qI] <;> ring⟩
  · exact ⟨0, 0, 0, -1, by ext <;> simp [qint, wq, qy, qI] <;> ring⟩

theorem qS3 {u : ℍ} (hu : u ∈ phC4) : (2 * qy + 1 * star u) * star wq ∈ qOrder := by
  rw [two_eq_coe, Quaternion.coe_mul_eq_smul]
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨1, -1, 1, 0, by ext <;> simp [qint, wq, qy] <;> ring⟩
  · exact ⟨0, 0, 1, 0, by ext <;> simp [qint, wq, qy] <;> ring⟩
  · exact ⟨0, -1, 1, 0, by ext <;> simp [qint, wq, qy, qI] <;> ring⟩
  · exact ⟨1, 0, 1, 0, by ext <;> simp [qint, wq, qy, qI] <;> ring⟩

theorem two_mul_t0_of_ne {j : Fin 3} (hj : j ≠ 2) : 2 * t0 j = 1 := by
  fin_cases j
  · exact two_mul_half
  · exact two_mul_half
  · exact absurd rfl hj

theorem two_cinner_pw3_t0 {l m : Fin 3} (hlm : l ≠ m) {u : ℍ} (hu : u ∈ phC4) :
    2 * cinner (pw3 l m u) t0 ∈ qOrder := by
  rw [cinner_pw3, ← mul_assoc, mul_add, ← mul_assoc]
  have h3 : (2 : ℍ) * t0 2 = 2 * qy := rfl
  by_cases hl : l = 2
  · subst hl
    rw [h3, two_mul_t0_of_ne (Ne.symm hlm)]; exact qS3 hu
  · by_cases hm : m = 2
    · subst hm
      rw [h3, two_mul_t0_of_ne hl]; exact qS2 hu
    · rw [two_mul_t0_of_ne hl, two_mul_t0_of_ne hm]; exact qS1 hu

/-- **Integrality of `Q`.** -/
theorem two_cinner_qBase {a c : Fin 3 → ℍ} (ha : a ∈ qBase) (hc : c ∈ qBase) :
    2 * cinner c a ∈ qOrder := by
  have hstar : ∀ x : ℍ, 2 * x ∈ qOrder → 2 * star x ∈ qOrder := fun x hx => by
    have := star_mem_qOrder hx
    rwa [star_mul, show star (2 : ℍ) = 2 by rw [two_eq_coe, Quaternion.star_coe],
      (Commute.ofNat_right (star x) 2).eq] at this
  rcases hc with ⟨i, rfl⟩ | hc
  · rw [cinner_cbasis]; exact two_mul_coord_qBase ha i
  rcases ha with ⟨i, rfl⟩ | ha
  · rw [cinner_cbasis_right]; exact hstar _ (two_mul_coord_qBase (Or.inr hc) i)
  rcases hc with ⟨l', m', u', hlm', hu', rfl⟩ | rfl <;>
    rcases ha with ⟨l, m, u, hlm, hu, rfl⟩ | rfl
  · exact two_cinner_pw3_pw3 hu hu'
  · exact two_cinner_pw3_t0 hlm' hu'
  · rw [cinner_comm]; exact hstar _ (two_cinner_pw3_t0 hlm hu)
  · rw [cinner_self_eq_coe, sum_normSq_qBase (Or.inr (Or.inr rfl)), Quaternion.coe_one, mul_one]
    exact two_mem_qOrder

/-! ### Permutations and phases by reflections -/

section Moves

variable {k : ℕ}

/-- The reflection in `(eₗ + u eₘ)/√2` exchanges the coordinates `l` and `m` up to phases. -/
theorem crefl_pv_eq {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (hu : normSq u = 1) (w : Fin k → ℍ) :
    crefl (pv l m u) w = fun j => if j = l then -(w m * star u) else
      if j = m then -(w l * u) else w j :=
  crefl_pv hlm (by rw [star_mul_self, hu, Quaternion.coe_one]) w

/-- The reflection in `(eₗ - eₘ)/√2` exchanges the coordinates `l` and `m`. -/
theorem crefl_pv_neg_one {l m : Fin k} (hlm : l ≠ m) (w : Fin k → ℍ) :
    crefl (pv l m (-1)) w = fun j => w (Equiv.swap l m j) := by
  rw [crefl_pv_eq hlm (by simp)]
  funext j
  by_cases hl : j = l
  · subst hl; simp
  · by_cases hm : j = m
    · subst hm; simp [hl]
    · simp [hl, hm, Equiv.swap_apply_of_ne_of_ne hl hm]

/-- Two reflections multiply the coordinates `l` and `m` by `c` and `c̄`. -/
theorem crefl_pv_one_pv {l m : Fin k} (hlm : l ≠ m) {c : ℍ} (hc : normSq c = 1)
    (w : Fin k → ℍ) :
    crefl (pv l m 1) (crefl (pv l m c) w) = fun j => if j = l then w l * c else
      if j = m then w m * star c else w j := by
  rw [crefl_pv_eq hlm hc, crefl_pv_eq hlm (by simp)]
  funext j
  by_cases hl : j = l
  · subst hl; simp [Ne.symm hlm]
  · by_cases hm : j = m
    · subst hm; simp [hl]
    · simp [hl, hm]

variable {B : Set (Fin k → ℍ)}

/-- Coordinate permutations preserve `ReflGen B` if the vectors `(eₗ - eₘ)/√2` are obtained. -/
theorem ReflGen.perm (hswap : ∀ l m : Fin k, l ≠ m → ReflGen B (pv l m (-1)))
    (σ : Equiv.Perm (Fin k)) : ∀ {w : Fin k → ℍ}, ReflGen B w → ReflGen B (fun j => w (σ j)) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro w hw; exact hw
  | swap_mul f x y hxy ih =>
    intro w hw
    have := ih (ReflGen.refl (hswap x y hxy) hw)
    rw [crefl_pv_neg_one hxy] at this
    exact this

end Moves

/-! ### The lines from the base vectors -/

/-- A group of unit quaternions containing `-1` whose elements square to `±1`. -/
structure IsPhaseGroup (P : Set ℍ) : Prop where
  one_mem : 1 ∈ P
  neg_one_mem : -1 ∈ P
  normSq_eq : ∀ v ∈ P, normSq v = 1
  sq : ∀ v ∈ P, v * v = 1 ∨ v * v = -1
  star_mem : ∀ v ∈ P, star v ∈ P
  mul_mem : ∀ u ∈ P, ∀ v ∈ P, u * v ∈ P

variable {P : Set ℍ} {y₀ : ℍ}

theorem IsPhaseGroup.mul_star (hP : IsPhaseGroup P) {v : ℍ} (hv : v ∈ P) : v * star v = 1 := by
  rw [self_mul_star, hP.normSq_eq v hv, Quaternion.coe_one]

theorem cbasis_mem_cBase (i : Fin 3) : cbasis i ∈ cBase P y₀ := Or.inl ⟨i, rfl⟩

theorem pv_reflGen {l m : Fin 3} (hlm : l ≠ m) {u : ℍ} (hu : u ∈ P) :
    ReflGen (cBase P y₀) (pv l m u) := by
  set s : ℍ := ((Real.sqrt 2 : ℝ) : ℍ) * wq
  have hs : normSq s = 1 := by
    rw [map_mul, normSq_coe, normSq_wq, Real.sq_sqrt (by norm_num)]; norm_num
  have hsi : s * isq = wq := by
    rw [isq, mul_assoc, ← (Quaternion.coe_commute _ wq).eq, ← mul_assoc, ← Quaternion.coe_mul,
      mul_inv_cancel₀ (by positivity), Quaternion.coe_one, one_mul]
  refine ReflGen.of_lsmul_mem hs (Or.inr (Or.inl ⟨l, m, u, hlm, hu, funext fun j => ?_⟩))
  rw [pv, pw3, mul_assoc isq u, ← mul_add, ← mul_assoc, hsi]

/-- The vectors `(1/2, u/2, v y₀ ū)` are obtained from `(1/2, 1/2, y₀)`. -/
theorem base_reflGen (hP : IsPhaseGroup P) {u v : ℍ} (hu : u ∈ P) (hv : v ∈ P) :
    ReflGen (cBase P y₀) ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * u, v * y₀ * star u] := by
  have hv1 := hP.normSq_eq v hv
  have hvv := hP.mul_star hv
  have hvv' : ∀ x, v * (star v * x) = x := fun x => by rw [← mul_assoc, hvv, one_mul]
  have hsv := hP.star_mem v hv
  have hd : star v * star v * u ∈ P := hP.mul_mem _ (hP.mul_mem _ hsv _ hsv) _ hu
  have h1 := ReflGen.refl (pv_reflGen (l := 0) (m := 1) (by decide) hP.one_mem)
    (ReflGen.refl (pv_reflGen (l := 0) (m := 1) (by decide) hsv)
      (ReflGen.base (Or.inr (Or.inr rfl) :
        ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y₀] ∈ cBase P y₀)))
  rw [crefl_pv_one_pv (by decide) (hP.normSq_eq _ hsv)] at h1
  have h2 := ReflGen.refl (pv_reflGen (l := 1) (m := 2) (by decide) hP.one_mem)
    (ReflGen.refl (pv_reflGen (l := 1) (m := 2) (by decide) hd) h1)
  rw [crefl_pv_one_pv (by decide) (hP.normSq_eq _ hd)] at h2
  have h3 := ReflGen.lsmul v hv1 h2
  refine ReflGen.signs cbasis_mem_cBase h3 fun j => ?_
  fin_cases j
  · left
    show ((1 / 2 : ℝ) : ℍ) = v * (((1 / 2 : ℝ) : ℍ) * star v)
    rw [Quaternion.coe_mul_eq_smul, mul_smul_comm, hvv]
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  · left
    show ((1 / 2 : ℝ) : ℍ) * u = v * (((1 / 2 : ℝ) : ℍ) * star (star v) * (star v * star v * u))
    simp only [Quaternion.coe_mul_eq_smul, smul_mul_assoc, mul_smul_comm, star_star, mul_assoc,
      hvv']
  · show v * y₀ * star u = v * (y₀ * star (star v * star v * u)) ∨
      v * y₀ * star u = -(v * (y₀ * star (star v * star v * u)))
    have e : v * (y₀ * star (star v * star v * u)) = v * y₀ * star u * (v * v) := by
      simp only [star_mul, star_star]; noncomm_ring
    rw [e]
    rcases hP.sq v hv with h | h
    · left; rw [h, mul_one]
    · right; rw [h, mul_neg_one, neg_neg]

/-- **The lines of `coordSet3 P y₀` are obtained from the base vectors.** -/
theorem reflGen_of_mem_coordSet3 (hP : IsPhaseGroup P) {w : Fin 3 → ℍ}
    (hw : w ∈ coordSet3 P y₀) : ReflGen (cBase P y₀) w := by
  obtain ⟨q, hq, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨σ, u, hu, v, hv, rfl⟩⟩ := hw
  · exact ReflGen.lsmul q hq (ReflGen.base (cbasis_mem_cBase i))
  · exact ReflGen.lsmul q hq (pv_reflGen hlm hu)
  · exact ReflGen.lsmul q hq (ReflGen.perm (fun l m hlm => pv_reflGen hlm hP.neg_one_mem)
      σ (base_reflGen hP hu hv))

theorem isPhaseGroup_phC4 : IsPhaseGroup phC4 where
  one_mem := Or.inl rfl
  neg_one_mem := Or.inr (Or.inl rfl)
  normSq_eq v hv := by rcases hv with rfl | rfl | rfl | rfl <;> simp [qI, normSq_def']
  sq v hv := by rcases hv with rfl | rfl | rfl | rfl <;> simp [qI, Quaternion.ext_iff]
  star_mem v hv := by rcases hv with rfl | rfl | rfl | rfl <;> simp [phC4, qI, Quaternion.ext_iff]
  mul_mem u hu v hv := by
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [phC4, qI, Quaternion.ext_iff]

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **The group of `Q`.** Let `f` be an orthonormal frame of three vectors spanning `V`. The
reflections in the vectors with coordinates in the system `Q` of [Coh80, Table II] generate a
symplectic reflection group, and these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_qSet {f : Fin 3 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' qSet)) ∧
      fcomb J f '' qSet ⊆ roots2 J (reflClosure J (fcomb J f '' qSet)) := by
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  refine isSymplecticReflectionGroup_of_integral (O := qOrder) hf hspan (finite_qOrder 4)
    (p := qint 0 0 1 0) (qint_mem 0 0 1 0) ?_ ?_ cbasis_mem_cBase
    (fun _ hb => sum_normSq_qBase hb)
    (fun _ ha _ hc => two_cinner_qBase ha hc) fun _ hw =>
      reflGen_of_mem_coordSet3 isPhaseGroup_phC4 hw
  · simp [qint, QuaternionicStructure.snd, Complex.ext_iff, h6]
  · rw [normSq_def']; simp only [qint]; push_cast; ring_nf; rw [sqrt6_sq]; norm_num

end Group

end SymplecticReflectionGroup
