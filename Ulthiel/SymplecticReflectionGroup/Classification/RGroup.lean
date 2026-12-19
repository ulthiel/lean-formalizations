/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.GaloisRoots
public import Ulthiel.SymplecticReflectionGroup.Classification.QGroup
public import Ulthiel.SymplecticReflectionGroup.Classification.CoordR
public import Ulthiel.SymplecticReflectionGroup.Classification.UGroup

/-!
# The symplectic reflection group of the system `R`

Let `ρ = (1 + √5)/2`. Both `t = ρ` and its conjugate `t = 1 - ρ` satisfy `t² = t + 1`. Let
`ω = (-1 + i + j + k)/2` and `τ_t = (i + (t - 1) j + t k)/2`. The products of two of the quaternions
`1, i, ω, τ_t` are combinations of them with coefficients `m + n t`, where the integers `m, n` do
not depend on `t` (`SymplecticReflectionGroup.rbas_mul`). Hence the pairs of combinations of
`1, i, ω, τ_ρ` and `1, i, ω, τ_{1-ρ}` with the same integer coefficients form a subring `O` of
`ℍ × ℍ` (`SymplecticReflectionGroup.rOrder`). Only finitely many of its elements have both
components of norm at most `2` (`SymplecticReflectionGroup.finite_rOrder`).

The system `R` of [Coh80, Table II] consists of the vectors of `coordSet3 Q₈ y₀` with
`y₀ = (√5 + i + j + k)/4` and of their reflections in each other. Its lines are obtained from the
frame vectors, the vectors `w (eₗ + u eₘ)` with `w = (1 + i)/2` and `u ∈ Q₈`, and the vector
`(1/2, 1/2, y₀)`. Paired with their conjugates under `√5 ↦ -√5`, these vectors have doubled inner
products in `O`. Hence the reflections in the vectors of `R` generate a symplectic reflection
group (`SymplecticReflectionGroup.isSymplecticReflectionGroup_rSet`).

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the group of the
system `R` exists. The construction is our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-! ### Coefficients in `ℤ[t]` -/

/-- `m + n t` for `z = (m, n)`. -/
def zt (t : ℝ) (z : ℤ × ℤ) : ℝ := z.1 + z.2 * t

/-- The product in `ℤ[t]` for `t² = t + 1`. -/
def zmul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

variable {t : ℝ}

theorem zt_add (t : ℝ) (x y : ℤ × ℤ) : zt t (x + y) = zt t x + zt t y := by
  simp only [zt, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem zt_neg (t : ℝ) (x : ℤ × ℤ) : zt t (-x) = -zt t x := by
  simp only [zt, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem zt_sum (t : ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) :
    zt t (∑ i ∈ s, f i) = ∑ i ∈ s, zt t (f i) := by
  simp only [zt, Prod.fst_sum, Prod.snd_sum]; push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]

theorem zt_mul (ht : t * t = t + 1) (x y : ℤ × ℤ) : zt t (zmul x y) = zt t x * zt t y := by
  simp only [zt, zmul]; push_cast; linear_combination (-(x.2 * y.2 : ℝ)) * ht

/-! ### The order -/

/-- `τ_t = (i + (t - 1) j + t k)/2`. -/
noncomputable def rtau (t : ℝ) : ℍ := ⟨0, 1 / 2, (t - 1) / 2, t / 2⟩

/-- The quaternions `1, i, ω, τ_t`. -/
noncomputable def rbas (t : ℝ) : Fin 4 → ℍ := ![1, qI, qω, rtau t]

/-- The combination of `1, i, ω, τ_t` with coefficients `zt t (A p)`. -/
noncomputable def rint (t : ℝ) (A : Fin 4 → ℤ × ℤ) : ℍ := ∑ p, zt t (A p) • rbas t p

theorem rint_eq (t : ℝ) (A : Fin 4 → ℤ × ℤ) : rint t A =
    ⟨zt t (A 0) - zt t (A 2) / 2, zt t (A 1) + zt t (A 2) / 2 + zt t (A 3) / 2,
      zt t (A 2) / 2 + (t - 1) * zt t (A 3) / 2, zt t (A 2) / 2 + t * zt t (A 3) / 2⟩ := by
  ext <;> simp [rint, Fin.sum_univ_four, rbas, qI, qω, rtau] <;> ring

theorem rint_add (t : ℝ) (A B : Fin 4 → ℤ × ℤ) : rint t (A + B) = rint t A + rint t B := by
  simp only [rint, Pi.add_apply, zt_add, add_smul, Finset.sum_add_distrib]

theorem rint_neg (t : ℝ) (A : Fin 4 → ℤ × ℤ) : rint t (-A) = -rint t A := by
  simp only [rint, Pi.neg_apply, zt_neg, neg_smul, Finset.sum_neg_distrib]

theorem rint_star (t : ℝ) (A : Fin 4 → ℤ × ℤ) :
    star (rint t A) = rint t ![A 0 - A 2, -A 1, -A 2, -A 3] := by
  rw [rint_eq, rint_eq]
  ext <;> simp [zt] <;> ring

/-- The coefficients of the products of `1, i, ω, τ_t`. -/
def rtab : Fin 4 → Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![![(1, 0), 0, 0, 0], ![0, (1, 0), 0, 0], ![0, 0, (1, 0), 0], ![0, 0, 0, (1, 0)]],
    ![![0, (1, 0), 0, 0], ![(-1, 0), 0, 0, 0], ![(0, -1), (-2, 1), (1, -2), (2, 0)],
      ![(-2, 0), (2, -1), (-3, 0), (-1, 2)]],
    ![![0, 0, (1, 0), 0], ![(-1, 1), (1, -1), (-1, 2), (-2, 0)], ![(-1, 0), 0, (-1, 0), 0],
      ![(-1, 0), (2, -1), (-2, 1), (-2, 1)]],
    ![![0, 0, 0, (1, 0)], ![(1, 0), (-2, 1), (3, 0), (1, -2)],
      ![(1, -1), (-2, 1), (2, -1), (1, -1)], ![(-1, 0), 0, 0, 0]]]

set_option hygiene false in
/-- Closes an identity of real polynomials in `t` modulo `t² = t + 1`. -/
local macro "golden_lc" : tactic => `(tactic| first
  | linear_combination (0 : ℝ) * ht | linear_combination (1 / 2 : ℝ) * ht
  | linear_combination (-1 / 2 : ℝ) * ht | linear_combination ht | linear_combination -ht
  | linear_combination (3 / 2 : ℝ) * ht | linear_combination (-3 / 2 : ℝ) * ht
  | linear_combination (2 : ℝ) * ht | linear_combination (-2 : ℝ) * ht)

/-- **The multiplication table.** -/
theorem rbas_mul (ht : t * t = t + 1) (p q : Fin 4) : rbas t p * rbas t q = rint t (rtab p q) := by
  rw [rint_eq]
  fin_cases p <;> fin_cases q <;> ext <;> simp [rbas, rtab, zt, qI, qω, rtau] <;> golden_lc

/-- The coefficients of a product. -/
def rmulData (A B : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ :=
  fun r => ∑ p, ∑ q, zmul (zmul (A p) (B q)) (rtab p q r)

theorem rint_mul (ht : t * t = t + 1) (A B : Fin 4 → ℤ × ℤ) :
    rint t (rmulData A B) = rint t A * rint t B := by
  have h : rint t A * rint t B = ∑ p, ∑ q, ∑ r,
      (zt t (A p) * zt t (B q) * zt t (rtab p q r)) • rbas t r := by
    simp only [rint, Finset.sum_mul_sum, smul_mul_smul_comm, rbas_mul ht, Finset.smul_sum,
      smul_smul]
  rw [h]
  simp only [rint, rmulData, zt_sum, zt_mul ht, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

theorem gr_mul_self : gr * gr = gr + 1 := by rw [← sq]; exact gr_sq

theorem gr'_mul_self : (1 - gr) * (1 - gr) = (1 - gr) + 1 := by linear_combination gr_mul_self

/-- The pairs of combinations of `1, i, ω, τ_ρ` and `1, i, ω, τ_{1-ρ}` with the same coefficients
`m + n t`. -/
noncomputable def rOrder : Subring (ℍ × ℍ) where
  carrier := {x | ∃ A, x = (rint gr A, rint (1 - gr) A)}
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨rmulData A B, by rw [rint_mul gr_mul_self, rint_mul gr'_mul_self]; rfl⟩
  one_mem' := ⟨![(1, 0), 0, 0, 0], by ext <;> simp [rint_eq, zt]⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A + B, by rw [rint_add, rint_add]; rfl⟩
  zero_mem' := ⟨0, by ext <;> simp [rint_eq, zt]⟩
  neg_mem' := by
    rintro _ ⟨A, rfl⟩
    exact ⟨-A, by rw [rint_neg, rint_neg]; rfl⟩

/-! ### Finiteness -/

theorem abs_le_two_of_normSq {x : ℍ} (hx : normSq x ≤ 4) :
    |x.re| ≤ 2 ∧ |x.imI| ≤ 2 ∧ |x.imJ| ≤ 2 ∧ |x.imK| ≤ 2 := by
  rw [normSq_def'] at hx
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

theorem abs_zt_le (ht1 : |t - 1| ≤ 2) {A : Fin 4 → ℤ × ℤ} (h : normSq (rint t A) ≤ 4)
    (p : Fin 4) : |zt t (A p)| ≤ 20 := by
  obtain ⟨h0, h1, h2, h3⟩ := abs_le_two_of_normSq h
  rw [rint_eq] at h0 h1 h2 h3
  simp only at h0 h1 h2 h3
  set a := zt t (A 0)
  set b := zt t (A 1)
  set c := zt t (A 2)
  set d := zt t (A 3)
  have hd : |d| ≤ 8 := by
    rw [abs_le] at h2 h3 ⊢; constructor <;> nlinarith
  have htd : |(t - 1) * d| ≤ 16 := by
    rw [abs_mul]; nlinarith [abs_nonneg (t - 1), abs_nonneg d]
  rw [abs_le] at h0 h1 h2 h3 hd htd
  have hc : |c| ≤ 20 := by rw [abs_le]; constructor <;> linarith
  rw [abs_le] at hc
  fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [abs_le] <;>
    constructor <;> linarith

theorem sqrt5_bounds : 2 ≤ √5 ∧ √5 ≤ 3 := by
  have h := sqrt5_sq
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

theorem abs_int_le {z : ℤ × ℤ} (h1 : |zt gr z| ≤ 20) (h2 : |zt (1 - gr) z| ≤ 20) :
    |z.1| ≤ 40 ∧ |z.2| ≤ 20 := by
  obtain ⟨hs2, hs3⟩ := sqrt5_bounds
  have e : zt gr z - zt (1 - gr) z = z.2 * √5 := by simp only [zt, gr]; ring
  have hn : |(z.2 : ℝ)| ≤ 20 := by
    have : |(z.2 : ℝ)| * √5 ≤ 40 := by
      rw [← abs_of_nonneg (Real.sqrt_nonneg 5), ← abs_mul, ← e]
      exact (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg (z.2 : ℝ)]
  have hgr : |1 - gr| ≤ 1 := by rw [abs_le, gr]; constructor <;> linarith
  have hm : |(z.1 : ℝ)| ≤ 40 := by
    have e' : (z.1 : ℝ) = zt (1 - gr) z - z.2 * (1 - gr) := by simp only [zt]; ring
    rw [e']
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg (z.2 : ℝ), abs_nonneg (1 - gr)]
  constructor
  · exact_mod_cast hm
  · exact_mod_cast hn

theorem finite_rOrder :
    {x : ℍ × ℍ | x ∈ rOrder ∧ normSq x.1 ≤ 4 ∧ normSq x.2 ≤ 4}.Finite := by
  obtain ⟨hs2, hs3⟩ := sqrt5_bounds
  have hbox : (Set.pi Set.univ fun _ : Fin 4 =>
      (Set.Icc (-40 : ℤ) 40 ×ˢ Set.Icc (-40 : ℤ) 40)).Finite :=
    Set.Finite.pi fun _ => (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (hbox.image fun A => (rint gr A, rint (1 - gr) A)).subset ?_
  rintro _ ⟨⟨A, rfl⟩, h1, h2⟩
  refine ⟨A, fun p _ => ?_, rfl⟩
  have hg1 : |gr - 1| ≤ 2 := by rw [abs_le, gr]; constructor <;> linarith
  have hg2 : |1 - gr - 1| ≤ 2 := by rw [abs_le, gr]; constructor <;> linarith
  obtain ⟨hm, hn⟩ := abs_int_le (abs_zt_le hg1 h1 p) (abs_zt_le hg2 h2 p)
  rw [abs_le] at hm hn
  exact ⟨⟨by linarith, hm.2⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Families with the same coefficients -/

/-- A family of quaternions given by the same integer coefficients for every `t` with
`t² = t + 1`. -/
def IsRInt (f : ℝ → ℍ) : Prop := ∃ A, ∀ t : ℝ, t * t = t + 1 → f t = rint t A

variable {f g : ℝ → ℍ}

theorem IsRInt.mem (hf : IsRInt f) : (f gr, f (1 - gr)) ∈ rOrder := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, by rw [hA _ gr_mul_self, hA _ gr'_mul_self]⟩

theorem IsRInt.congr (h : ∀ t, t * t = t + 1 → f t = g t) (hg : IsRInt g) : IsRInt f := by
  obtain ⟨A, hA⟩ := hg
  exact ⟨A, fun t ht => by rw [h t ht, hA t ht]⟩

theorem IsRInt.add (hf : IsRInt f) (hg : IsRInt g) : IsRInt fun t => f t + g t := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun t ht => by beta_reduce; rw [hA t ht, hB t ht, rint_add]⟩

theorem IsRInt.sub (hf : IsRInt f) (hg : IsRInt g) : IsRInt fun t => f t - g t := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + -B, fun t ht => by
    beta_reduce; rw [hA t ht, hB t ht, rint_add, rint_neg, sub_eq_add_neg]⟩

theorem IsRInt.mul (hf : IsRInt f) (hg : IsRInt g) : IsRInt fun t => f t * g t := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨rmulData A B, fun t ht => by beta_reduce; rw [hA t ht, hB t ht, rint_mul ht]⟩

theorem IsRInt.conj (hf : IsRInt f) : IsRInt fun t => star (f t) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨_, fun t ht => by beta_reduce; rw [hA t ht, rint_star]⟩

theorem IsRInt.two_star (hf : IsRInt fun t => 2 * f t) : IsRInt fun t => 2 * star (f t) := by
  convert hf.conj using 2 with t
  rw [star_mul, show star (2 : ℍ) = 2 by rw [two_eq_coe, Quaternion.star_coe],
    (Commute.ofNat_right (star (f t)) 2).eq]

theorem isRInt_of_isHurwitz {h : ℍ} (hh : IsHurwitz h) : IsRInt fun _ => h := by
  obtain ⟨e, a, b, c, d, rfl⟩ := hh
  refine ⟨![(a + d + e, c - d), (b + c - 2 * d, d - c), (2 * d + e, 2 * c - 2 * d),
    (2 * d - 2 * c, 0)], fun t _ => ?_⟩
  rw [rint_eq]
  ext <;> simp [zt] <;> ring

/-! ### The base vectors -/

/-- `y_t = ((2t - 1) + i + j + k)/4`, so `y_ρ = y₀`. -/
noncomputable def rvt (t : ℝ) : ℍ := ⟨(2 * t - 1) / 4, 1 / 4, 1 / 4, 1 / 4⟩

theorem rv_gr : rvt gr = ry := by ext <;> simp [rvt, ry, gr]; ring

theorem normSq_rv (ht : t * t = t + 1) : normSq (rvt t) = 1 / 2 := by
  simp only [rvt, normSq_def']; linear_combination (1 / 4 : ℝ) * ht

theorem isRInt_two_rv : IsRInt fun t => 2 * rvt t :=
  ⟨![(0, 1), 0, (1, 0), 0], fun t _ => by
    beta_reduce; rw [rint_eq, two_eq_coe, Quaternion.coe_mul_eq_smul]
    ext <;> simp [rvt, zt] <;> ring⟩

/-- The vector `(1/2, 1/2, y_t)`. -/
noncomputable def rt0 (t : ℝ) : Fin 3 → ℍ := ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), rvt t]

/-- The families of base vectors: `eᵢ`, `w (eₗ + u eₘ)` with `u ∈ Q₈`, and `(1/2, 1/2, y_t)`. -/
def rFam : Set (ℝ → Fin 3 → ℍ) :=
  {f | (∃ i, f = fun _ => cbasis i) ∨ (∃ l m u, l ≠ m ∧ u ∈ phQ8 ∧ f = fun _ => pw3 l m u) ∨
    f = rt0}

theorem isPhaseGroup_phQ8 : IsPhaseGroup phQ8 where
  one_mem := Or.inl rfl
  neg_one_mem := Or.inr (Or.inl rfl)
  normSq_eq v hv := by
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [qI, qJ, qK, normSq_def']
  sq v hv := by
    rcases sq_of_mem_phQ8 hv with rfl | rfl | h
    · left; rw [mul_one]
    · left; rw [neg_mul_neg, mul_one]
    · right; exact h
  star_mem _ hv := star_mem_phQ8 hv
  mul_mem _ hu _ hv := mul_mem_phQ8 hu hv

theorem mem_cBase_of_mem_rFam {f : ℝ → Fin 3 → ℍ} (hf : f ∈ rFam) (t : ℝ) :
    f t ∈ cBase phQ8 (rvt t) := by
  rcases hf with ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | rfl
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨l, m, u, hlm, hu, rfl⟩)
  · exact Or.inr (Or.inr rfl)

theorem isHurwitz_cbasis {k : ℕ} (i j : Fin k) : IsHurwitz (cbasis i j) := by
  unfold cbasis; split_ifs
  · exact isHurwitz_one
  · exact isHurwitz_zero

theorem two_mul_rt0_of_ne {j : Fin 3} (hj : j ≠ 2) (t : ℝ) : 2 * rt0 t j = 1 := by
  fin_cases j
  · exact two_mul_half
  · exact two_mul_half
  · exact absurd rfl hj

theorem isRInt_two_mul_coord {f : ℝ → Fin 3 → ℍ} (hf : f ∈ rFam) (j : Fin 3) :
    IsRInt fun t => 2 * f t j := by
  rcases hf with ⟨i, rfl⟩ | ⟨l, m, u, -, hu, rfl⟩ | rfl
  · exact isRInt_of_isHurwitz (isHurwitz_two.mul (isHurwitz_cbasis i j))
  · refine isRInt_of_isHurwitz ?_
    show IsHurwitz (2 * (wq * (cbasis l j + u * cbasis m j)))
    rw [← mul_assoc]
    exact isHurwitz_two_wq.mul ((isHurwitz_cbasis l j).add
      ((isHurwitz_of_mem_phQ8 hu).mul (isHurwitz_cbasis m j)))
  · fin_cases j
    · exact IsRInt.congr (g := fun _ => 1) (fun t _ => two_mul_rt0_of_ne (by decide) t)
        (isRInt_of_isHurwitz isHurwitz_one)
    · exact IsRInt.congr (g := fun _ => 1) (fun t _ => two_mul_rt0_of_ne (by decide) t)
        (isRInt_of_isHurwitz isHurwitz_one)
    · exact isRInt_two_rv

/-! ### Inner products of the base vectors -/

theorem isHurwitz_two_cinner_pw3 {l m l' m' : Fin 3} {u u' : ℍ} (hu : u ∈ phQ8)
    (hu' : u' ∈ phQ8) : IsHurwitz (2 * cinner (pw3 l' m' u') (pw3 l m u)) := by
  set y : Fin 3 → ℍ := fun j => cbasis l j + u * cbasis m j
  set y' : Fin 3 → ℍ := fun j => cbasis l' j + u' * cbasis m' j
  have hy : ∀ j, IsHurwitz (y j) := fun j =>
    (isHurwitz_cbasis l j).add ((isHurwitz_of_mem_phQ8 hu).mul (isHurwitz_cbasis m j))
  have hy' : ∀ j, IsHurwitz (y' j) := fun j =>
    (isHurwitz_cbasis l' j).add ((isHurwitz_of_mem_phQ8 hu').mul (isHurwitz_cbasis m' j))
  set h := ∑ j, y j * star (y' j)
  have hh : IsHurwitz h := hurwitzRing.sum_mem fun j _ => (hy j).mul (hy' j).star
  have e : 2 * cinner (pw3 l' m' u') (pw3 l m u) = 2 * (wq * h * star wq) := by
    simp only [h, cinner, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    show 2 * (wq * y j * star (wq * y' j)) = _
    rw [star_mul]; noncomm_ring
  rw [e]
  exact isHurwitz_two_wq_conj hh

/-- Replacing `u` by `-u` changes `(x + y ū) w̄` by `y ū (1 - i)`. -/
theorem IsRInt.neg_phase {x y : ℝ → ℍ} (hy : IsRInt y) {v : ℍ} (hv : v ∈ phQ8)
    (h : IsRInt fun t => (x t + y t * star v) * star wq) :
    IsRInt fun t => (x t + y t * star (-v)) * star wq := by
  have h2 : (1 : ℍ) - qI = 2 * star wq := by
    rw [two_eq_coe, Quaternion.coe_mul_eq_smul]; ext <;> simp [wq, qI]
  have hc : IsHurwitz (star v * (1 - qI)) :=
    (isHurwitz_of_mem_phQ8 hv).star.mul (isHurwitz_one.add
      (isHurwitz_of_mem_phQ8 (Or.inr (Or.inr (Or.inl rfl)))).neg)
  convert h.sub (hy.mul (isRInt_of_isHurwitz hc)) using 2 with t
  rw [h2, star_neg]; noncomm_ring

set_option hygiene false in
/-- Checks a coefficient vector. -/
local macro "rwit" : tactic => `(tactic|
  (beta_reduce; rw [rint_eq]; try simp only [two_eq_coe, Quaternion.coe_mul_eq_smul, smul_mul_assoc]
   ext <;> simp [rvt, wq, qI, qJ, qK, zt] <;> golden_lc))

/-- It suffices to check `(x + y ū) w̄` for `u ∈ {1, i, j, k}`. -/
theorem IsRInt.phases {x y : ℝ → ℍ} (hy : IsRInt y)
    (h1 : IsRInt fun t => (x t + y t * star 1) * star wq)
    (hi : IsRInt fun t => (x t + y t * star qI) * star wq)
    (hj : IsRInt fun t => (x t + y t * star qJ) * star wq)
    (hk : IsRInt fun t => (x t + y t * star qK) * star wq) {u : ℍ} (hu : u ∈ phQ8) :
    IsRInt fun t => (x t + y t * star u) * star wq := by
  have mI : qI ∈ phQ8 := Or.inr (Or.inr (Or.inl rfl))
  have mJ : qJ ∈ phQ8 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have mK : qK ∈ phQ8 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact hy.neg_phase (Or.inl rfl) h1
  · exact hi
  · exact hy.neg_phase mI hi
  · exact hj
  · exact hy.neg_phase mJ hj
  · exact hk
  · exact hy.neg_phase mK hk

theorem isRInt_S1 {u : ℍ} (hu : u ∈ phQ8) : IsRInt fun _ => (1 + 1 * star u) * star wq :=
  IsRInt.phases (x := fun _ => 1) (y := fun _ => 1) (isRInt_of_isHurwitz isHurwitz_one)
    ⟨![(1, 0), (-1, 0), 0, 0], fun t ht => by rwit⟩
    ⟨![0, (-1, 0), 0, 0], fun t ht => by rwit⟩
    ⟨![0, 0, (-1, 0), 0], fun t ht => by rwit⟩
    ⟨![(0, 1), (1, -1), (-1, 2), (-2, 0)], fun t ht => by rwit⟩ hu

theorem isRInt_S2 {u : ℍ} (hu : u ∈ phQ8) : IsRInt fun t => (1 + 2 * rvt t * star u) * star wq :=
  IsRInt.phases (x := fun _ => 1) (y := fun t => 2 * rvt t) isRInt_two_rv
    ⟨![(1, 0), (-1, 0), (1, -1), (1, 0)], fun t ht => by rwit⟩
    ⟨![(1, -1), (-1, 0), (0, -1), (1, 0)], fun t ht => by rwit⟩
    ⟨![(1, 0), 0, 0, (-1, 0)], fun t ht => by rwit⟩
    ⟨![(2, 0), (-3, 1), (3, 0), (1, -2)], fun t ht => by rwit⟩ hu

theorem isRInt_S3 {u : ℍ} (hu : u ∈ phQ8) : IsRInt fun t => (2 * rvt t + 1 * star u) * star wq :=
  IsRInt.phases (x := fun t => 2 * rvt t) (y := fun _ => 1) (isRInt_of_isHurwitz isHurwitz_one)
    ⟨![(1, 0), (-1, 0), (1, -1), (1, 0)], fun t ht => by rwit⟩
    ⟨![0, (-1, 0), (1, -1), (1, 0)], fun t ht => by rwit⟩
    ⟨![0, 0, (0, -1), (1, 0)], fun t ht => by rwit⟩
    ⟨![(0, 1), (1, -1), (0, 1), (-1, 0)], fun t ht => by rwit⟩ hu

theorem isRInt_pw3_rt0 {l m : Fin 3} (hlm : l ≠ m) {u : ℍ} (hu : u ∈ phQ8) :
    IsRInt fun t => 2 * cinner (pw3 l m u) (rt0 t) := by
  have e : ∀ t, 2 * cinner (pw3 l m u) (rt0 t) = (2 * rt0 t l + 2 * rt0 t m * star u) * star wq :=
    fun t => by rw [cinner_pw3, ← mul_assoc, mul_add, ← mul_assoc]
  by_cases hl : l = 2
  · subst hl
    refine IsRInt.congr (fun t _ => ?_) (isRInt_S3 hu)
    rw [e, two_mul_rt0_of_ne (Ne.symm hlm)]; rfl
  · by_cases hm : m = 2
    · subst hm
      refine IsRInt.congr (fun t _ => ?_) (isRInt_S2 hu)
      rw [e, two_mul_rt0_of_ne hl]; rfl
    · exact IsRInt.congr (fun t _ => by rw [e, two_mul_rt0_of_ne hl, two_mul_rt0_of_ne hm])
        (isRInt_S1 hu)

/-- **Integrality of `R`.** -/
theorem isRInt_two_cinner {a c : ℝ → Fin 3 → ℍ} (ha : a ∈ rFam) (hc : c ∈ rFam) :
    IsRInt fun t => 2 * cinner (c t) (a t) := by
  rcases hc with ⟨i, rfl⟩ | hc
  · exact IsRInt.congr (fun t _ => by simp only [cinner_cbasis]) (isRInt_two_mul_coord ha i)
  rcases ha with ⟨i, rfl⟩ | ha
  · exact IsRInt.congr (fun t _ => by simp only [cinner_cbasis_right])
      (isRInt_two_mul_coord (Or.inr hc) i).two_star
  rcases hc with ⟨l', m', u', hlm', hu', rfl⟩ | rfl <;>
    rcases ha with ⟨l, m, u, hlm, hu, rfl⟩ | rfl
  · exact isRInt_of_isHurwitz (isHurwitz_two_cinner_pw3 hu hu')
  · exact isRInt_pw3_rt0 hlm' hu'
  · exact IsRInt.congr (fun t _ => by rw [cinner_comm]) (isRInt_pw3_rt0 hlm hu).two_star
  · refine IsRInt.congr (g := fun _ => 2) (fun t ht => ?_) (isRInt_of_isHurwitz isHurwitz_two)
    rw [cinner_self_eq_coe, sum_normSq_cBase isPhaseGroup_phQ8.normSq_eq (normSq_rv ht)
      (mem_cBase_of_mem_rFam (Or.inr (Or.inr rfl)) t), Quaternion.coe_one, mul_one]

/-! ### The group of `R` -/

/-- The base vectors paired with their conjugates. -/
noncomputable def rBase : Set ((Fin 3 → ℍ) × (Fin 3 → ℍ)) := (fun g => (g gr, g (1 - gr))) '' rFam

theorem cBase_subset_rBase : cBase phQ8 ry ⊆ Prod.fst '' rBase := by
  intro w hw
  rw [← rv_gr] at hw
  have key : ∃ g ∈ rFam, g gr = w := by
    rcases hw with ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | rfl
    · exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨l, m, u, hlm, hu, rfl⟩), rfl⟩
    · exact ⟨rt0, Or.inr (Or.inr rfl), rfl⟩
  obtain ⟨g, hg, rfl⟩ := key
  exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **The group of `R`.** Let `f` be an orthonormal frame of three vectors spanning `V`. The
reflections in the vectors with coordinates in the system `R` of [Coh80, Table II] generate a
symplectic reflection group, and these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_rSet {f : Fin 3 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' rSet)) ∧
      fcomb J f '' rSet ⊆ roots2 J (reflClosure J (fcomb J f '' rSet)) := by
  have hJ : IsHurwitz qJ := isHurwitz_of_mem_phQ8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hJ1 : normSq qJ = 1 := by simp [qJ, normSq_def']
  refine isSymplecticReflectionGroup_of_pair (O := rOrder) (B := rBase) hf hspan finite_rOrder
    (p := (qJ, qJ)) (isRInt_of_isHurwitz hJ).mem ?_ hJ1 hJ1
    (fun i => ⟨fun _ => cbasis i, Or.inl ⟨i, rfl⟩, rfl⟩) ?_ ?_ fun w hw => ?_
  · simp [qJ, QuaternionicStructure.snd, Complex.ext_iff]
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨sum_normSq_cBase isPhaseGroup_phQ8.normSq_eq (normSq_rv gr_mul_self)
        (mem_cBase_of_mem_rFam hg gr),
      sum_normSq_cBase isPhaseGroup_phQ8.normSq_eq (normSq_rv gr'_mul_self)
        (mem_cBase_of_mem_rFam hg (1 - gr))⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
    exact (isRInt_two_cinner ha hc).mem
  · refine ReflGen.mono cBase_subset_rBase ?_
    rcases hw with hw | ⟨a, ha, b, hb, rfl⟩
    · exact reflGen_of_mem_coordSet3 isPhaseGroup_phQ8 hw
    · exact .refl (reflGen_of_mem_coordSet3 isPhaseGroup_phQ8 ha)
        (reflGen_of_mem_coordSet3 isPhaseGroup_phQ8 hb)

end Group

end SymplecticReflectionGroup
