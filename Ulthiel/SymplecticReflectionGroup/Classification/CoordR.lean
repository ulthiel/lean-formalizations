/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordQ

/-!
# Coordinate systems in rank 3 with phases `Q₈`

Let `S` be a coordinate system in `ℍ³` whose phases are `±1, ±i, ±j, ±k`. We show that after a
change of frame by a common unit, `S` is the system `R`.

The roots of `R` with a zero coordinate are, up to units, the vectors `eᵢ` and `(eₗ + u eₘ)/√2`
with `u ∈ Q₈`. The roots of pattern `(1/4, 1/4, 1/2)` are the permutations of `(1/2, u/2, v ry ū)`
with `u, v ∈ Q₈` and `ry = (√5 + i + j + k)/4`, up to units. Every golden root `w` is the reflection
of a root with a zero coordinate in a root of pattern `(1/4, 1/4, 1/2)`.

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

namespace SymplecticReflectionGroup

open Quaternion

/-- The reflection of `b` in `a`. -/
noncomputable def crefl {k : ℕ} (a b : Fin k → ℍ) : Fin k → ℍ := fun i => b i - 2 * cinner a b * a i

theorem cinner_smul_right {k : ℕ} (a b : Fin k → ℍ) (q : ℍ) :
    cinner a (fun i => q * b i) = q * cinner a b := by
  simp only [cinner, Finset.mul_sum, mul_assoc]

theorem cinner_comp {k : ℕ} (a b : Fin k → ℍ) (σ : Equiv.Perm (Fin k)) :
    cinner (a ∘ σ) (b ∘ σ) = cinner a b := by
  simp only [cinner, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => b i * star (a i))

theorem crefl_smul {k : ℕ} (a b : Fin k → ℍ) (q : ℍ) :
    crefl a (fun i => q * b i) = fun i => q * crefl a b i := by
  funext i; simp only [crefl, cinner_smul_right]; noncomm_ring

theorem crefl_comp {k : ℕ} (a b : Fin k → ℍ) (σ : Equiv.Perm (Fin k)) :
    crefl (a ∘ σ) (b ∘ σ) = crefl a b ∘ σ := by
  funext i; simp [crefl, cinner_comp]

theorem cinner_crefl {k : ℕ} {a : Fin k → ℍ} (ha : cinner a a = 1) (b : Fin k → ℍ) :
    cinner a (crefl a b) = -cinner a b := by
  simp only [crefl, cinner, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [cinner] at ha
  rw [ha]; noncomm_ring

theorem crefl_crefl {k : ℕ} {a : Fin k → ℍ} (ha : cinner a a = 1) (b : Fin k → ℍ) :
    crefl a (crefl a b) = b := by
  funext i
  rw [crefl, cinner_crefl ha]
  simp only [crefl]; noncomm_ring

theorem cinner_golden {z₀ z₂ : ℍ} {ε : ℝ} (hε : ε ^ 2 = 1) (h0 : normSq z₀ = (3 - Real.sqrt 5) / 8)
    (h2 : normSq z₂ = (3 + Real.sqrt 5) / 8) (hre : z₂.re = -ε * (1 + Real.sqrt 5) / 8) :
    cinner ![(((1 + Real.sqrt 5) / 2 : ℝ) : ℍ) * z₀, (ε : ℍ) * z₂ - (((1 - Real.sqrt 5) / 4 : ℝ) : ℍ),
      ((ε / 2 : ℝ) : ℍ) - (((1 - Real.sqrt 5) / 2 : ℝ) : ℍ) * z₂] ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] =
      (((Real.sqrt 5 - 1) / 4 : ℝ) : ℍ) := by
  have h5 := sqrt5_sq
  rw [normSq_def'] at h0 h2
  simp only [cinner, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ext <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div]
  · linear_combination (1 + Real.sqrt 5) / 2 * h0 - (1 - Real.sqrt 5) / 2 * h2 + ε * hre +
      (-(1 + Real.sqrt 5) / 8) * hε
  all_goals ring

/-- The quaternion `(√5 + i + j + k)/4`. -/
noncomputable def ry : ℍ := ⟨Real.sqrt 5 / 4, 1 / 4, 1 / 4, 1 / 4⟩

theorem normSq_ry : normSq ry = 1 / 2 := by
  have := sqrt5_sq
  simp only [ry, normSq_def']; nlinarith

/-- `c` maps `Q₈` into itself under `u ↦ c̄ u c`. -/
def NormQ8 (c : ℍ) : Prop := ∀ u ∈ phQ8, star c * u * c ∈ phQ8

theorem NormQ8.mul {c d : ℍ} (hc : NormQ8 c) (hd : NormQ8 d) : NormQ8 (c * d) := fun u hu => by
  rw [star_mul, show star d * star c * u * (c * d) = star d * (star c * u * c) * d by noncomm_ring]
  exact hd _ (hc u hu)

theorem NormQ8.neg {c : ℍ} (hc : NormQ8 c) : NormQ8 (-c) := fun u hu => by
  rw [star_neg, neg_mul, mul_neg, neg_mul, neg_neg]; exact hc u hu

theorem normQ8_one : NormQ8 1 := fun u hu => by simpa using hu

theorem normQ8_qi : NormQ8 qI := fun u hu => by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply mem_phQ8 <;>
    simp [qI, qJ, qK, normSq_def']

theorem normQ8_qj : NormQ8 qJ := fun u hu => by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply mem_phQ8 <;>
    simp [qI, qJ, qK, normSq_def']

theorem normQ8_qk : NormQ8 qK := fun u hu => by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply mem_phQ8 <;>
    simp [qI, qJ, qK, normSq_def']

/-- The unit `(j + k)/√2`. -/
noncomputable def qJK : ℍ := ⟨0, 0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩

theorem normQ8_qjk : NormQ8 qJK := fun u hu => by
  have h : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [sq]; exact inv_sqrt_two_sq
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply mem_phQ8 <;>
    simp [qI, qJ, qK, qJK, normSq_def'] <;> ring_nf <;> simp [h]

theorem NormQ8.star_of_re {c : ℍ} (hc : NormQ8 c) (h : c.re = 0) : NormQ8 (star c) := by
  rw [show star c = -c by ext <;> simp [h]]; exact hc.neg

theorem normSq_qjk : normSq qJK = 1 := by
  simp only [qJK, normSq_def']
  have := inv_sqrt_two_sq
  linarith

/-- **Normalizing the signs.** A quaternion `(√5 ± i ± j ± k)/4` is conjugate to `ry` by a unit
normalizing `Q₈`. -/
theorem exists_conj_ry {y : ℍ} (h0 : y.re = Real.sqrt 5 / 4) (h1 : y.imI = 1 / 4 ∨ y.imI = -1 / 4)
    (h2 : y.imJ = 1 / 4 ∨ y.imJ = -1 / 4) (h3 : y.imK = 1 / 4 ∨ y.imK = -1 / 4) :
    ∃ c : ℍ, normSq c = 1 ∧ NormQ8 c ∧ NormQ8 (star c) ∧ c * y * star c = ry := by
  have h : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [sq]; exact inv_sqrt_two_sq
  have nI := normQ8_qi.star_of_re rfl
  have nJ := normQ8_qj.star_of_re rfl
  have nK := normQ8_qk.star_of_re rfl
  have nJK := normQ8_qjk.star_of_re rfl
  have prod : ∀ q, normSq q = 1 → NormQ8 q → NormQ8 (star q) → ∃ c : ℍ, normSq c = 1 ∧
      NormQ8 c ∧ NormQ8 (star c) ∧ c = q * qJK := fun q hq h1 h2 =>
    ⟨q * qJK, by rw [map_mul, hq, normSq_qjk, one_mul], h1.mul normQ8_qjk,
      by rw [star_mul]; exact nJK.mul h2, rfl⟩
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only at h0 h1 h2 h3
  subst h0
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · exact ⟨1, by simp, normQ8_one, by simpa using normQ8_one, by simp [ry]⟩
  · obtain ⟨c, hc, n1, n2, rfl⟩ := prod qK (by simp [normSq_def', qK]) normQ8_qk nK
    refine ⟨_, hc, n1, n2, ?_⟩
    ext <;> simp [qK, qJK, ry] <;> ring_nf <;> simp [h] <;> ring
  · obtain ⟨c, hc, n1, n2, rfl⟩ := prod qJ normSq_qj normQ8_qj nJ
    refine ⟨_, hc, n1, n2, ?_⟩
    ext <;> simp [qJ, qJK, ry] <;> ring_nf <;> simp [h] <;> ring
  · exact ⟨qI, normSq_qi, normQ8_qi, nI, by ext <;> simp [qI, ry] <;> ring⟩
  · obtain ⟨c, hc, n1, n2, rfl⟩ := prod 1 (by simp) normQ8_one (by simpa using normQ8_one)
    refine ⟨_, hc, n1, n2, ?_⟩
    ext <;> simp [qJK, ry] <;> ring_nf <;> simp [h] <;> ring
  · exact ⟨qJ, normSq_qj, normQ8_qj, nJ, by ext <;> simp [qJ, ry] <;> ring⟩
  · exact ⟨qK, by simp [normSq_def', qK], normQ8_qk, nK, by ext <;> simp [qK, ry] <;> ring⟩
  · obtain ⟨c, hc, n1, n2, rfl⟩ := prod qI normSq_qi normQ8_qi nI
    refine ⟨_, hc, n1, n2, ?_⟩
    ext <;> simp [qI, qJK, ry] <;> ring_nf <;> simp [h] <;> ring

/-- The coordinate system `R`: the set `coordSet3 Q₈ ry` together with the reflections of its
members in each other. -/
noncomputable def rSet : Set (Fin 3 → ℍ) :=
  {w | w ∈ coordSet3 phQ8 ry ∨ ∃ a ∈ coordSet3 phQ8 ry, ∃ b ∈ coordSet3 phQ8 ry, w = crefl a b}

theorem sq_of_mem_phQ8 {v : ℍ} (hv : v ∈ phQ8) : v = 1 ∨ v = -1 ∨ v * v = -1 := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  all_goals (right; right; ext <;> simp [qI, qJ, qK])

theorem fin3_cover {a b e : Fin 3} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (x : Fin 3) :
    x = a ∨ x = b ∨ x = e := by
  fin_cases a <;> fin_cases b <;> fin_cases e <;> fin_cases x <;> simp_all

variable {S : Set (Fin 3 → ℍ)} (hS : IsCoordSystem 3 S)
include hS

/-- **Golden roots are reflections.** A golden root `(z₀, 1/2, z₂)` is the reflection of a root `p`
with `p₀ = 0` in a root `r` of pattern `(1/4, 1/2, 1/4)`. -/
theorem IsCoordSystem.golden_pair {z₀ z₂ : ℍ} (h0 : normSq z₀ = (3 - Real.sqrt 5) / 8)
    (h2 : normSq z₂ = (3 + Real.sqrt 5) / 8) (hz : ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] ∈ S) :
    ∃ r p : Fin 3 → ℍ, r ∈ S ∧ p ∈ S ∧ normSq (r 0) = 1 / 4 ∧ normSq (r 1) = 1 / 2 ∧
      normSq (r 2) = 1 / 4 ∧ p 0 = 0 ∧ ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] = crefl r p := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  obtain ⟨ε, hε, hr, n0, n1, n2⟩ := hS.golden_refl h0 h2 hz
  obtain ⟨r, hrd⟩ : ∃ r : Fin 3 → ℍ, r = ![(((1 + Real.sqrt 5) / 2 : ℝ) : ℍ) * z₀,
      (ε : ℍ) * z₂ - (((1 - Real.sqrt 5) / 4 : ℝ) : ℍ),
      ((ε / 2 : ℝ) : ℍ) - (((1 - Real.sqrt 5) / 2 : ℝ) : ℍ) * z₂] := ⟨_, rfl⟩
  have e0 : r 0 = (((1 + Real.sqrt 5) / 2 : ℝ) : ℍ) * z₀ := by rw [hrd]; rfl
  have e1 : r 1 = (ε : ℍ) * z₂ - (((1 - Real.sqrt 5) / 4 : ℝ) : ℍ) := by rw [hrd]; rfl
  have e2 : r 2 = ((ε / 2 : ℝ) : ℍ) - (((1 - Real.sqrt 5) / 2 : ℝ) : ℍ) * z₂ := by rw [hrd]; rfl
  rw [← hrd] at hr
  rw [← e0] at n0
  rw [← e1] at n1
  rw [← e2] at n2
  have hrr : cinner r r = 1 := by
    simp only [cinner, Fin.sum_univ_three, self_mul_star, n0, n1, n2]
    rw [← coe_add, ← coe_add]; norm_num
  -- the real part of `z₂`
  have hre : z₂.re = -ε * (1 + Real.sqrt 5) / 8 := by
    rw [e1, normSq_def'] at n1
    simp only [normSq_def'] at h2
    simp [-Quaternion.coe_div, -Quaternion.coe_inv, -one_div] at n1
    rcases hε with rfl | rfl <;> nlinarith
  have hc : cinner r ![z₀, ((1 / 2 : ℝ) : ℍ), z₂] = (((Real.sqrt 5 - 1) / 4 : ℝ) : ℍ) := by
    rw [hrd]
    exact cinner_golden (by rcases hε with rfl | rfl <;> norm_num) h0 h2 hre
  refine ⟨r, crefl r ![z₀, ((1 / 2 : ℝ) : ℍ), z₂], hr, hS.refl_mem _ hr _ hz, n0, n1, n2, ?_,
    (crefl_crefl hrr _).symm⟩
  simp only [crefl, hc, e0, Matrix.cons_val_zero]
  rw [two_coe, ← mul_assoc, ← coe_mul, ← coe_mul]
  rw [show 2 * ((Real.sqrt 5 - 1) / 4) * ((1 + Real.sqrt 5) / 2) = 1 by nlinarith]
  simp

/-- The `j`- and `k`-components of `y` in a root `(1/2, x, y)` with `|y|² = 1/2`. -/
theorem IsCoordSystem.half_comps_jk {x y : ℍ} (hw : ![((1 / 2 : ℝ) : ℍ), x, y] ∈ S)
    (hy : normSq y = 1 / 2) (hj : IsPhase S qJ) (hk : IsPhase S qK) :
    (y.imJ = 1 / 4 ∨ y.imJ = -1 / 4 ∨ y.imJ = Real.sqrt 5 / 4 ∨ y.imJ = -Real.sqrt 5 / 4) ∧
    (y.imK = 1 / 4 ∨ y.imK = -1 / 4 ∨ y.imK = Real.sqrt 5 / 4 ∨ y.imK = -Real.sqrt 5 / 4) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hy' := hy
  rw [normSq_def'] at hy'
  have a1 := hS.isAngle_phase hw h02 hj
  have a2 := hS.isAngle_phase hw h02 hk
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    normSq_coe, hy] at a1 a2
  constructor
  · refine half_comp_cases ?_ (by nlinarith)
    convert a1 using 1; simp [qJ, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div]; ring
  · refine half_comp_cases ?_ (by nlinarith)
    convert a2 using 1; simp [qK, -Quaternion.coe_div, -Quaternion.coe_inv, -one_div]; ring

/-- **A normalized root.** With phases `Q₈` there is a root `(1/2, 1/2, y)` with `Re y = √5/4` and
`(Im y)ᵢ, (Im y)ⱼ, (Im y)ₖ = ±1/4`. -/
theorem IsCoordSystem.exists_half_root8 (hP : ∀ u, IsPhase S u ↔ u ∈ phQ8) :
    ∃ y : ℍ, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S ∧ y.re = Real.sqrt 5 / 4 ∧
      (y.imI = 1 / 4 ∨ y.imI = -1 / 4) ∧ (y.imJ = 1 / 4 ∨ y.imJ = -1 / 4) ∧
      (y.imK = 1 / 4 ∨ y.imK = -1 / 4) := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hsq : ∀ v, IsPhase S v → v = 1 ∨ v = -1 ∨ v * v = -1 := fun v hv =>
    sq_of_mem_phQ8 ((hP v).mp hv)
  have hi : IsPhase S qI := (hP _).mpr (by simp [phQ8])
  have hj : IsPhase S qJ := (hP _).mpr (by simp [phQ8])
  have hk : IsPhase S qK := (hP _).mpr (by simp [phQ8])
  -- a root `(1/2, 1/2, y)`
  obtain ⟨y, hy, hyn⟩ : ∃ y : ℍ, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S ∧
      normSq y = 1 / 2 := by
    have half : ∀ w ∈ S, ∀ a b p : Fin 3, a ≠ b → a ≠ p → b ≠ p → normSq (w a) = 1 / 4 →
        normSq (w p) = 1 / 2 → ∃ y : ℍ, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S ∧
          normSq y = 1 / 2 := fun w hw a b p hab hap hbp ha hp => by
      obtain ⟨-, hun, hn⟩ := hS.half_normal_phase hw hab hap hbp ha hp
      refine ⟨_, hn, ?_⟩
      rw [map_mul, hun, mul_one, map_mul, map_mul, normSq_star, ha, hp, two_coe, normSq_coe]
      norm_num
    obtain ⟨v, hv, hne⟩ := hS.full_mem
    rcases hS.pattern_three hv hne with ⟨p, hp, hq⟩ | ⟨a, b, e, hab, hae, hbe, ha, hb, he⟩
    · obtain ⟨a, b, hab, hap, hbp⟩ := exists_others_three p
      exact half v hv a b p hab hap hbp (hq a hap) hp
    · have hz := hS.golden_normal hv hab hae hbe hb
      obtain ⟨r, -, hr, -, n0, n1, n2, -, -⟩ := hS.golden_pair (by
        rw [map_mul, map_mul, normSq_star, hb, ha, two_coe, normSq_coe]; ring) (by
        rw [map_mul, map_mul, normSq_star, hb, he, two_coe, normSq_coe]; ring) hz
      exact half r hr 0 2 1 (by decide) h01 (by decide) n0 n1
  -- the components of such roots
  have comps : ∀ y : ℍ, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S → normSq y = 1 / 2 →
      ∀ t ∈ [y.re, y.imI, y.imJ, y.imK],
        t = 1 / 4 ∨ t = -1 / 4 ∨ t = Real.sqrt 5 / 4 ∨ t = -Real.sqrt 5 / 4 := by
    intro y hy hyn t ht
    obtain ⟨c0, c1⟩ := hS.half_comps hy hyn hi
    obtain ⟨c2, c3⟩ := hS.half_comps_jk hy hyn hj hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have small : ∀ t : ℝ, (t = 1 / 4 ∨ t = -1 / 4 ∨ t = Real.sqrt 5 / 4 ∨ t = -Real.sqrt 5 / 4) →
      ¬(t = Real.sqrt 5 / 4 ∨ t = -Real.sqrt 5 / 4) → t = 1 / 4 ∨ t = -1 / 4 := by
    intro t h hn; tauto
  have sqv : ∀ t : ℝ, (t = 1 / 4 ∨ t = -1 / 4 ∨ t = Real.sqrt 5 / 4 ∨ t = -Real.sqrt 5 / 4) →
      t ^ 2 = 1 / 16 ∨ t ^ 2 = 5 / 16 := fun t ht => by
    rcases ht with h | h | h | h <;> rw [h] <;> norm_num [div_pow, neg_div, h5]
  -- `Re y = √5/4` determines the other components
  have fin : ∀ y : ℍ, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S → normSq y = 1 / 2 →
      y.re = Real.sqrt 5 / 4 → ∃ y : ℍ, ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S ∧
        y.re = Real.sqrt 5 / 4 ∧ (y.imI = 1 / 4 ∨ y.imI = -1 / 4) ∧
        (y.imJ = 1 / 4 ∨ y.imJ = -1 / 4) ∧ (y.imK = 1 / 4 ∨ y.imK = -1 / 4) := by
    intro y hy hyn h0
    have c := comps y hy hyn
    have hn := hyn
    rw [normSq_def', h0] at hn
    have ne : ∀ t : ℝ, t ^ 2 ≤ 3 / 16 → ¬(t = Real.sqrt 5 / 4 ∨ t = -Real.sqrt 5 / 4) := by
      rintro t ht (rfl | rfl) <;> nlinarith
    refine ⟨y, hy, h0, small _ (c _ (by simp)) (ne _ ?_), small _ (c _ (by simp)) (ne _ ?_),
      small _ (c _ (by simp)) (ne _ ?_)⟩ <;> nlinarith [sq_nonneg y.imI, sq_nonneg y.imJ,
        sq_nonneg y.imK]
  have key : ∀ v ∈ phQ8, (v * y).re = Real.sqrt 5 / 4 → ∃ y : ℍ,
      ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), y] ∈ S ∧
        y.re = Real.sqrt 5 / 4 ∧ (y.imI = 1 / 4 ∨ y.imI = -1 / 4) ∧
        (y.imJ = 1 / 4 ∨ y.imJ = -1 / 4) ∧ (y.imK = 1 / 4 ∨ y.imK = -1 / 4) := fun v hv h => by
    have hvp := (hP v).mpr hv
    refine fin _ (hS.half_lmul_phase hsq hy hvp) ?_ h
    rw [map_mul, hS.normSq_of_pv h01 (hvp 0 1 h01), one_mul, hyn]
  have c := comps y hy hyn
  have big : (y.re = Real.sqrt 5 / 4 ∨ y.re = -Real.sqrt 5 / 4) ∨
      (y.imI = Real.sqrt 5 / 4 ∨ y.imI = -Real.sqrt 5 / 4) ∨
      (y.imJ = Real.sqrt 5 / 4 ∨ y.imJ = -Real.sqrt 5 / 4) ∨
      (y.imK = Real.sqrt 5 / 4 ∨ y.imK = -Real.sqrt 5 / 4) := by
    by_contra hc
    simp only [not_or] at hc
    have s0 := small _ (c y.re (by simp)) (by tauto)
    have s1 := small _ (c y.imI (by simp)) (by tauto)
    have s2 := small _ (c y.imJ (by simp)) (by tauto)
    have s3 := small _ (c y.imK (by simp)) (by tauto)
    have hn := hyn
    rw [normSq_def'] at hn
    rcases s0 with h0 | h0 <;> rcases s1 with h1 | h1 <;> rcases s2 with h2 | h2 <;>
      rcases s3 with h3 | h3 <;> rw [h0, h1, h2, h3] at hn <;> norm_num at hn
  rcases big with (h | h) | (h | h) | (h | h) | (h | h)
  · exact key 1 (by simp [phQ8]) (by simp [h])
  · exact key (-1) (by simp [phQ8]) (by simp [h]; ring)
  · exact key (-qI) (by simp [phQ8]) (by simp [qI, h])
  · exact key qI (by simp [phQ8]) (by simp [qI, h]; ring)
  · exact key (-qJ) (by simp [phQ8]) (by simp [qJ, h])
  · exact key qJ (by simp [phQ8]) (by simp [qJ, h]; ring)
  · exact key (-qK) (by simp [phQ8]) (by simp [qK, h])
  · exact key qK (by simp [phQ8]) (by simp [qK, h]; ring)

/-- **Identification with `R`.** If the phases are `Q₈` and `(1/2, 1/2, ry)` is a root, then
`S = R`. -/
theorem IsCoordSystem.eq_rSet_of_mem (hP : ∀ u, IsPhase S u ↔ u ∈ phQ8)
    (hq : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), ry] ∈ S) : S = rSet := by
  have h5 := sqrt5_sq
  have hl := sqrt5_lo
  have hsub := hS.coordSet3_subset hP (fun v hv => sq_of_mem_phQ8 ((hP v).mp hv)) hq
  refine subset_antisymm (fun w hw => ?_) ?_
  · rcases hS.mem_coordSet3_or_golden hP hq normSq_ry hw with h | ⟨a, b, e, hab, hae, hbe, ha, hb, he⟩
    · exact Or.inl h
    right
    -- roots that are not golden
    have notg : ∀ x ∈ S, (∀ j, normSq (x j) ≠ (3 - Real.sqrt 5) / 8) → x ∈ coordSet3 phQ8 ry :=
      fun x hx hn => by
        rcases hS.mem_coordSet3_or_golden hP hq normSq_ry hx with h | ⟨a', -, -, -, -, -, ha', -⟩
        · exact h
        · exact absurd ha' (hn a')
    have notg0 : ∀ x ∈ S, ∀ j, x j = 0 → x ∈ coordSet3 phQ8 ry := fun x hx j hj => by
      rcases hS.mem_coordSet3_or_golden hP hq normSq_ry hx with h | ⟨a', b', e', hab', hae', hbe',
        ha', hb', he'⟩
      · exact h
      · exfalso
        rcases fin3_cover hab' hae' hbe' j with rfl | rfl | rfl
        · rw [hj, map_zero] at ha'; nlinarith
        · rw [hj, map_zero] at hb'; norm_num at hb'
        · rw [hj, map_zero] at he'; nlinarith
    have hz := hS.golden_normal hw hab hae hbe hb
    obtain ⟨r, p, hr, hp, n0, n1, n2, hp0, heq⟩ := hS.golden_pair (by
      rw [map_mul, map_mul, normSq_star, hb, ha, two_coe, normSq_coe]; ring) (by
      rw [map_mul, map_mul, normSq_star, hb, he, two_coe, normSq_coe]; ring) hz
    have hf : Function.Injective ![a, b, e] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    set π := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf)
    have hbb : w b * star (w b) = ((1 / 4 : ℝ) : ℍ) := by rw [self_mul_star, hb]
    have hqb : normSq (2 * w b) = 1 := by rw [map_mul, hb, two_coe, normSq_coe]; norm_num
    have hw' : w = fun j => 2 * w b *
        ![2 * star (w b) * w a, ((1 / 2 : ℝ) : ℍ), 2 * star (w b) * w e] (π.symm j) := by
      funext j
      obtain ⟨i, rfl⟩ := π.surjective j
      rw [Equiv.symm_apply_apply]
      show w (![a, b, e] i) = _
      fin_cases i
      · show w a = 2 * w b * (2 * star (w b) * w a)
        rw [show 2 * w b * (2 * star (w b) * w a) = 4 * (w b * star (w b)) * w a by noncomm_ring,
          hbb, four_coe, ← coe_mul]; norm_num
      · show w b = 2 * w b * ((1 / 2 : ℝ) : ℍ)
        rw [mul_assoc, ← coe_commutes, ← mul_assoc, two_coe, ← coe_mul]; norm_num
      · show w e = 2 * w b * (2 * star (w b) * w e)
        rw [show 2 * w b * (2 * star (w b) * w e) = 4 * (w b * star (w b)) * w e by noncomm_ring,
          hbb, four_coe, ← coe_mul]; norm_num
    rw [heq] at hw'
    refine ⟨r ∘ π.symm, notg _ (hS.perm_mem hr _) ?_, fun j => 2 * w b * (p ∘ π.symm) j,
      notg0 _ (hS.smul_mem _ (hS.perm_mem hp _) _ hqb) a ?_, ?_⟩
    · intro j
      simp only [Function.comp_apply]
      generalize π.symm j = i
      fin_cases i
      · show normSq (r 0) ≠ _
        rw [n0]; nlinarith
      · show normSq (r 1) ≠ _
        rw [n1]; nlinarith
      · show normSq (r 2) ≠ _
        rw [n2]; nlinarith
    · have : π.symm a = 0 := π.symm_apply_eq.mpr rfl
      simp [this, hp0]
    · rw [crefl_smul, crefl_comp]; exact hw'
  · rintro w (h | ⟨a, ha, b, hb, rfl⟩)
    · exact hsub h
    · exact hS.refl_mem _ (hsub ha) _ (hsub hb)

/-- **The system `R`.** A coordinate system in `ℍ³` whose phases are `±1, ±i, ±j, ±k` is, after a
change of frame by a common unit, the system `R`. -/
theorem IsCoordSystem.eq_rSet (hP : {u | IsPhase S u} = phQ8) :
    ∃ c : ℍ, normSq c = 1 ∧ rmulSet S (fun _ => c) = rSet := by
  have hP' : ∀ u, IsPhase S u ↔ u ∈ phQ8 := fun u => by rw [← hP]; rfl
  obtain ⟨y, hy, h0, h1, h2, h3⟩ := hS.exists_half_root8 hP'
  obtain ⟨c, hc, n1, n2, hcy⟩ := exists_conj_ry h0 h1 h2 h3
  have hS' := hS.rmul (d := fun _ => c) (fun _ => hc) fun l m _ => by
    rw [star_mul_self, hc, coe_one]; exact hS.isPhase_one
  have hcc : star c * c = 1 := by rw [star_mul_self, hc, coe_one]
  have hcs : c * star c = 1 := by rw [self_mul_star, hc, coe_one]
  have hP'' : ∀ u, IsPhase (rmulSet S fun _ => c) u ↔ u ∈ phQ8 := fun u => by
    rw [hS.isPhase_rmul_iff hc (by norm_num), hP']
    refine ⟨fun h => ?_, n1 u⟩
    have := n2 _ h
    rwa [star_star, show c * (star c * u * c) * star c = (c * star c) * u * (c * star c) by
      noncomm_ring, hcs, one_mul, mul_one] at this
  refine ⟨c, hc, hS'.eq_rSet_of_mem hP'' ?_⟩
  change (fun i => ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), ry] i * c) ∈ S
  convert hS.smul_mem _ hy c hc using 1
  funext i; fin_cases i
  · show ((1 / 2 : ℝ) : ℍ) * c = c * ((1 / 2 : ℝ) : ℍ)
    exact coe_commutes _ _
  · show ((1 / 2 : ℝ) : ℍ) * c = c * ((1 / 2 : ℝ) : ℍ)
    exact coe_commutes _ _
  · show ry * c = c * y
    rw [← hcy, mul_assoc, hcc, mul_one]

end SymplecticReflectionGroup
