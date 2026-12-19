/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordS2

/-!
# The orthogonal roots of a coordinate system with phases `{±1}`

Let `S ⊆ ℍ⁴` be a coordinate system with phases `±1` containing `x₀ = (1, i, j, k)/2`. For a unit
`c` write `x₀ c̄` for the vector with coordinates `x₀ₗ c̄`. Then `⟨x₀ ḡ, x₀ c̄⟩ = Re (c̄ g)`, so the
set `C` of units `c` with `x₀ c̄ ∈ S` is a set of unit vectors of `ℍ = ℝ⁴` closed under the
reflections in its own elements, with all angles in the admissible set. It contains the binary
octahedral group (`SymplecticReflectionGroup.octa`): the elements `(1 + i)/√2`, `(1 + j)/√2`,
`(1 + k)/√2` and `(1 + i + j + k)/2` lie in `C` because the corresponding roots are signed
permutations of `x₀`, and reflections generate the rest. Conversely the angles of `c ∈ C` with
`1, i, j, k` and `(qₐ + q_b)/√2` force the coordinates of `c` into the pattern of the binary
octahedral group.

Together with the roots `(1, ±1, ±1, ±1)/2`, which arise by one reflection, this determines the
system completely (`SymplecticReflectionGroup.IsCoordSystem.eq_s2Set`).

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-! ### Arithmetic -/

theorem mid_bounds {m : ℝ} (hm : IsAngle m) (h0 : 0 < m) (h1 : m < 1) :
    m = 1 / 4 ∨ m = 1 / 2 ∨ (9 / 100 < m ∧ m < 1 / 10) ∨ (65 / 100 < m ∧ m < 66 / 100) := by
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases mid_cases hm h0 h1 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right; left; constructor <;> linarith
  · right; right; right; constructor <;> linarith

/-- Four positive admissible angles with sum `1` are all `1/4`. -/
theorem quarter_of_sum {a b c d : ℝ} (ha : IsAngle a) (hb : IsAngle b) (hc : IsAngle c)
    (hd : IsAngle d) (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d)
    (hs : a + b + c + d = 1) : a = 1 / 4 ∧ b = 1 / 4 ∧ c = 1 / 4 ∧ d = 1 / 4 := by
  have e1 := mid_bounds ha ha0 (by linarith)
  have e2 := mid_bounds hb hb0 (by linarith)
  have e3 := mid_bounds hc hc0 (by linarith)
  have e4 := mid_bounds hd hd0 (by linarith)
  clear ha hb hc hd
  rcases e1 with h1 | h1 | h1 | h1 <;> rcases e2 with h2 | h2 | h2 | h2 <;>
    rcases e3 with h3 | h3 | h3 | h3 <;> rcases e4 with h4 | h4 | h4 | h4 <;>
    first | exact ⟨h1, h2, h3, h4⟩ | (exfalso; linarith)

/-! ### The set `C` -/

/-- `x₀ c̄`, the vector with coordinates `x₀ₗ c̄` for `x₀ = (1, i, j, k)/2`. -/
noncomputable def x0v (c : ℍ) : Fin 4 → ℍ := fun i => dv ![1, qI, qJ, qK] i * star c

/-- `⟨x₀ ḡ, x₀ c̄⟩ = Re (c̄ g)`. -/
theorem cinner_x0v (c g : ℍ) : cinner (x0v g) (x0v c) = (((star c * g).re : ℝ) : ℍ) := by
  simp only [cinner, x0v, dv, coe_mul_eq_smul]
  ext <;> simp [Fin.sum_univ_four, qI, qJ, qK] <;> ring

theorem x0v_sub (c g : ℍ) (r : ℝ) : (fun i => x0v c i - 2 * (r : ℍ) * x0v g i) =
    x0v (c - (2 * r : ℝ) • g) := by
  funext i
  simp only [x0v, dv, coe_mul_eq_smul, two_coe]
  fin_cases i <;> ext <;> simp [qI, qJ, qK] <;> ring

/-- The four real coordinates of a quaternion. -/
def qcomp (c : ℍ) : Fin 4 → ℝ := ![c.re, c.imI, c.imJ, c.imK]

/-- The basis `1, i, j, k` of `ℍ`. -/
def qbasis : Fin 4 → ℍ := ![1, qI, qJ, qK]

theorem re_star_mul_qbasis (c : ℍ) (a : Fin 4) : (star c * qbasis a).re = qcomp c a := by
  fin_cases a <;> simp [qbasis, qcomp, qI, qJ, qK]

theorem qcomp_ext {c d : ℍ} (h : ∀ a, qcomp c a = qcomp d a) : c = d := by
  ext
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3

theorem sum_sq_qcomp (c : ℍ) : ∑ a, qcomp c a ^ 2 = normSq c := by
  simp [Fin.sum_univ_four, qcomp, normSq_def', sq]

/-- The binary octahedral group: the quaternions whose squared coordinates are `1, 0, 0, 0`,
`1/2, 1/2, 0, 0` or `1/4, 1/4, 1/4, 1/4` in some order. -/
def octa : Set ℍ := {c | (∃ a, ∀ e, qcomp c e ^ 2 = if e = a then 1 else 0) ∨
  (∃ a b, a ≠ b ∧ ∀ e, qcomp c e ^ 2 = if e = a ∨ e = b then 1 / 2 else 0) ∨
  (∀ e, qcomp c e ^ 2 = 1 / 4)}

/-- `(qₐ + q_b)/√2`. -/
noncomputable def pairgen (a b : Fin 4) : ℍ := isq * (qbasis a + qbasis b)

theorem qcomp_flip (c : ℍ) (a b : Fin 4) :
    qcomp (c - (2 * qcomp c a : ℝ) • qbasis a) b = if b = a then -qcomp c a else qcomp c b := by
  fin_cases a <;> fin_cases b <;> simp [qcomp, qbasis, qI, qJ, qK] <;> ring

theorem re_star_mul_pairgen (c : ℍ) (a b : Fin 4) :
    (star c * pairgen a b).re = (Real.sqrt 2)⁻¹ * (qcomp c a + qcomp c b) := by
  simp only [pairgen, isq, coe_mul_eq_smul, mul_smul_comm, Quaternion.re_smul, mul_add,
    Quaternion.re_add, re_star_mul_qbasis, smul_eq_mul]

/-- **The pattern of the coordinates.** -/
theorem mem_octa {c : ℍ} (hn : normSq c = 1) (h1 : ∀ a, IsAngle (qcomp c a ^ 2))
    (h2 : ∀ a b, a ≠ b → IsAngle ((qcomp c a + qcomp c b) ^ 2 / 2)) : c ∈ octa := by
  set t : Fin 4 → ℝ := fun a => qcomp c a ^ 2 with ht_def
  have hs : ∑ a, t a = 1 := by rw [← hn, ← sum_sq_qcomp]
  have hnn : ∀ a, 0 ≤ t a := fun a => sq_nonneg _
  -- the coordinates other than `a` sum to `1 - t a`
  have herase : ∀ a, ∑ e ∈ Finset.univ.erase a, t e = 1 - t a := fun a => by
    rw [← hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; ring
  have hzero : ∀ (T : Finset (Fin 4)), ∑ e ∈ T, t e = 0 → ∀ e ∈ T, t e = 0 := fun T hT =>
    (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hnn e).mp hT
  by_cases hz : ∃ b, qcomp c b = 0
  · obtain ⟨b, hb⟩ := hz
    have ht : ∀ a, t a = 0 ∨ t a = 1 / 2 ∨ t a = 1 := fun a => by
      by_cases hab : a = b
      · left; simp [ht_def, hab, hb]
      · refine half_cases (h1 a) ?_
        have := h2 a b hab
        rwa [hb, add_zero] at this
    by_cases hone : ∃ a, t a = 1
    · obtain ⟨a, ha⟩ := hone
      left
      refine ⟨a, fun e => ?_⟩
      by_cases hea : e = a
      · simp only [hea, ↓reduceIte]; exact ha
      · simp only [hea, ↓reduceIte]
        exact hzero _ (by rw [herase, ha]; ring) e (Finset.mem_erase.mpr ⟨hea, Finset.mem_univ e⟩)
    · push Not at hone
      have ht' : ∀ a, t a = 0 ∨ t a = 1 / 2 := fun a => by
        rcases ht a with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (hone a)
      obtain ⟨a, ha⟩ : ∃ a, t a = 1 / 2 := by
        by_contra hcon
        push Not at hcon
        have : ∑ a, t a = 0 := Finset.sum_eq_zero fun a _ => (ht' a).resolve_right (hcon a)
        linarith
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ Finset.univ.erase a, t b = 1 / 2 := by
        by_contra hcon
        push Not at hcon
        have : ∑ e ∈ Finset.univ.erase a, t e = 0 :=
          Finset.sum_eq_zero fun e he => (ht' e).resolve_right (hcon e he)
        rw [herase, ha] at this; linarith
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      right; left
      refine ⟨a, b, Ne.symm hba, fun e => ?_⟩
      by_cases he : e = a ∨ e = b
      · simp only [he, ↓reduceIte]; rcases he with rfl | rfl
        · exact ha
        · exact hb'
      · simp only [he, ↓reduceIte]
        push Not at he
        have hsum : ∑ e ∈ (Finset.univ.erase a).erase b, t e = 0 := by
          have := Finset.add_sum_erase _ t hb
          rw [herase, ha, hb'] at this; linarith
        exact hzero _ hsum e (Finset.mem_erase.mpr ⟨he.2, Finset.mem_erase.mpr ⟨he.1,
          Finset.mem_univ e⟩⟩)
  · push Not at hz
    have hpos : ∀ a, 0 < t a := fun a =>
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hz a)))
    rw [Fin.sum_univ_four] at hs
    obtain ⟨e0, e1, e2, e3⟩ := quarter_of_sum (h1 0) (h1 1) (h1 2) (h1 3) (hpos 0) (hpos 1)
      (hpos 2) (hpos 3) hs
    right; right
    intro e; fin_cases e
    · exact e0
    · exact e1
    · exact e2
    · exact e3

theorem normSq_of_octa {c : ℍ} (hc : c ∈ octa) : normSq c = 1 := by
  rw [← sum_sq_qcomp, Fin.sum_univ_four]
  rcases hc with ⟨a, ha⟩ | ⟨a, b, hab, ha⟩ | ha <;> simp only [ha]
  · fin_cases a <;> simp
  · fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
  · norm_num

/-- An orthogonal quadruple `(1, β₁, β₂, β₃)` of units is `(1, ±c i c̄, ±c j c̄, ±c k c̄)` for a
unit `c`. -/
theorem exists_conj_of_orth {β : Fin 4 → ℍ} (hβ : ∀ i, normSq (β i) = 1) (hβ0 : β 0 = 1)
    (horth : ∀ l m, l ≠ m → (star (β l) * β m).re = 0) :
    ∃ c : ℍ, normSq c = 1 ∧ ∀ l, β l = c * qbasis l * star c ∨ β l = -(c * qbasis l * star c) := by
  have hre : ∀ i, i ≠ 0 → (β i).re = 0 := fun i hi => by
    have := horth 0 i (Ne.symm hi); rwa [hβ0, star_one, one_mul] at this
  have hmul : ∀ l m, l ≠ 0 → l ≠ m → (β l * β m).re = 0 := fun l m hl hlm => by
    have hst : star (β l) = -β l := by ext <;> simp [hre l hl]
    have := horth l m hlm
    rwa [hst, neg_mul, Quaternion.re_neg, neg_eq_zero] at this
  obtain ⟨d, hd, h1, h2⟩ := exists_conj_qI_qJ (hre 1 (by decide)) (hre 2 (by decide)) (hβ 1)
    (hβ 2) (hmul 1 2 (by decide) (by decide))
  have h3 : d * β 3 * star d = qK ∨ d * β 3 * star d = -qK := by
    refine eq_pm_qK (by rw [re_conj_unit hd, hre 3 (by decide)]) (by rw [normSq_conj hd, hβ]) ?_ ?_
    · rw [← h1, conj_mul_conj hd, re_conj_unit hd, hmul 1 3 (by decide) (by decide)]
    · rw [← h2, conj_mul_conj hd, re_conj_unit hd, hmul 2 3 (by decide) (by decide)]
  have hsd : star d * d = 1 := by rw [star_mul_self, hd, coe_one]
  -- `β l = d̄ (d βₗ d̄) d`
  have back : ∀ l, β l = star d * (d * β l * star d) * star (star d) := fun l => by
    rw [star_star, show star d * (d * β l * star d) * d = (star d * d) * β l * (star d * d) by
      noncomm_ring, hsd, one_mul, mul_one]
  refine ⟨star d, by rw [normSq_star, hd], fun l => ?_⟩
  rw [back l]
  fin_cases l
  · left; simp [hβ0, self_mul_star, hd, qbasis]
  · left; simp [h1, qbasis]
  · left; simp [h2, qbasis]
  · rcases h3 with h3 | h3
    · left; simp [h3, qbasis]
    · right; simp [h3, qbasis]

theorem x0v_one : x0v 1 = dv ![1, qI, qJ, qK] := by
  funext i; simp [x0v]

/-- The closure properties of a set `S` of coordinate vectors used to show that the vectors
`x₀ c̄` with `c` in the binary octahedral group lie in `S`: unit multiples, reflections,
coordinate permutations and sign changes. -/
structure IsOctaClosed (S : Set (Fin 4 → ℍ)) : Prop where
  smul_mem : ∀ w ∈ S, ∀ q : ℍ, normSq q = 1 → (fun i => q * w i) ∈ S
  refl_mem : ∀ a ∈ S, ∀ b ∈ S, (fun i => b i - 2 * cinner a b * a i) ∈ S
  perm_mem : ∀ w ∈ S, ∀ σ : Equiv.Perm (Fin 4), (fun i => w (σ i)) ∈ S
  pm_mem : ∀ β β' : Fin 4 → ℍ, dv β ∈ S → (∀ i, β' i = β i ∨ β' i = -β i) → dv β' ∈ S

theorem IsCoordSystem.isOctaClosed {S : Set (Fin 4 → ℍ)} (hS : IsCoordSystem 4 S) :
    IsOctaClosed S :=
  ⟨hS.smul_mem, hS.refl_mem, fun _ hw σ => hS.perm_mem hw σ, fun _ _ h hs => hS.dv_mem_of_pm h hs⟩

section OctaClosed

variable {S : Set (Fin 4 → ℍ)} (hS : IsOctaClosed S)
include hS

theorem IsOctaClosed.smul_mem_iff {w : Fin 4 → ℍ} {q : ℍ} (hq : normSq q = 1) :
    (fun i => q * w i) ∈ S ↔ w ∈ S := by
  refine ⟨fun h => ?_, fun h => hS.smul_mem _ h q hq⟩
  convert hS.smul_mem _ h (star q) (by rw [normSq_star, hq]) using 1
  funext i; rw [← mul_assoc, star_mul_self, hq, coe_one, one_mul]

theorem IsOctaClosed.dv_mem_of_pm {β β' : Fin 4 → ℍ} (h : dv β ∈ S)
    (hs : ∀ i, β' i = β i ∨ β' i = -β i) : dv β' ∈ S := hS.pm_mem β β' h hs

theorem IsOctaClosed.perm_mem' {w : Fin 4 → ℍ} (hw : w ∈ S) (σ : Equiv.Perm (Fin 4)) :
    (fun i => w (σ i)) ∈ S := hS.perm_mem w hw σ


/-- `C` is closed under the reflection in its elements. -/
theorem IsOctaClosed.x0v_refl {c g : ℍ} (hc : x0v c ∈ S) (hg : x0v g ∈ S) :
    x0v (c - (2 * (star c * g).re : ℝ) • g) ∈ S := by
  have := hS.refl_mem _ hg _ hc
  rwa [cinner_x0v, x0v_sub] at this

theorem IsOctaClosed.x0v_neg {c : ℍ} (hc : x0v c ∈ S) : x0v (-c) ∈ S := by
  convert hS.smul_mem _ hc (-1) (by simp) using 1
  funext i; simp [x0v]

/-- `x₀ d̄ ∈ S` iff `(d eₗ d̄)ₗ / 2 ∈ S`. -/
theorem IsOctaClosed.x0v_mem_iff {d : ℍ} (hd : normSq d = 1) :
    x0v d ∈ S ↔ dv (fun l => d * ![1, qI, qJ, qK] l * star d) ∈ S := by
  rw [← hS.smul_mem_iff hd]
  have e : (fun i => d * x0v d i) = dv (fun l => d * ![1, qI, qJ, qK] l * star d) := by
    funext i; simp only [x0v, dv]
    rw [← mul_assoc, ← mul_assoc, ← coe_commutes, mul_assoc, mul_assoc, mul_assoc]
  rw [e]

section explicit

variable (hx0 : dv ![1, qI, qJ, qK] ∈ S)
include hx0

theorem IsOctaClosed.x0_signed {σ : Equiv.Perm (Fin 4)} {β : Fin 4 → ℍ}
    (hβ : ∀ i, β i = ![1, qI, qJ, qK] (σ i) ∨ β i = -![1, qI, qJ, qK] (σ i)) : dv β ∈ S :=
  hS.dv_mem_of_pm (hS.perm_mem' hx0 σ) hβ

/-- `(1 + i)/√2 ∈ C`: after left multiplication by `(1 + i)/√2`, the vector `x₀ d̄` is a signed
permutation of `x₀`. The same holds for `j`, `k` and `(1 + i + j + k)/2`. -/
theorem IsOctaClosed.x0v_dI : x0v (isq * (1 + qI)) ∈ S := by
  rw [hS.x0v_mem_iff (normSq_isq_one_add ⟨by simp [qI], by simp [normSq_def', qI]⟩)]
  refine hS.x0_signed hx0 (σ := Equiv.swap 2 3) fun l => ?_
  have h2 := inv_sqrt_two_sq
  simp only [isq, coe_mul_eq_smul, smul_mul_assoc]
  fin_cases l <;> simp [Equiv.swap_apply_def, Quaternion.ext_iff, qI, qJ, qK] <;>
    first | (left; nlinarith [h2]) | (right; nlinarith [h2])

theorem IsOctaClosed.x0v_dJ : x0v (isq * (1 + qJ)) ∈ S := by
  rw [hS.x0v_mem_iff (normSq_isq_one_add ⟨by simp [qJ], by simp [normSq_def', qJ]⟩)]
  refine hS.x0_signed hx0 (σ := Equiv.swap 1 3) fun l => ?_
  have h2 := inv_sqrt_two_sq
  simp only [isq, coe_mul_eq_smul, smul_mul_assoc]
  fin_cases l <;> simp [Equiv.swap_apply_def, Quaternion.ext_iff, qI, qJ, qK] <;>
    first | (left; nlinarith [h2]) | (right; nlinarith [h2])

theorem IsOctaClosed.x0v_dK : x0v (isq * (1 + qK)) ∈ S := by
  rw [hS.x0v_mem_iff (normSq_isq_one_add ⟨by simp [qK], by simp [normSq_def', qK]⟩)]
  refine hS.x0_signed hx0 (σ := Equiv.swap 1 2) fun l => ?_
  have h2 := inv_sqrt_two_sq
  simp only [isq, coe_mul_eq_smul, smul_mul_assoc]
  fin_cases l <;> simp [Equiv.swap_apply_def, Quaternion.ext_iff, qI, qJ, qK] <;>
    first | (left; nlinarith [h2]) | (right; nlinarith [h2])

theorem IsOctaClosed.x0v_dH : x0v (((1 / 2 : ℝ) : ℍ) * (1 + qI + qJ + qK)) ∈ S := by
  rw [hS.x0v_mem_iff (by rw [map_mul, normSq_coe]; simp [normSq_def', qI, qJ, qK]; norm_num)]
  refine hS.x0_signed hx0 (σ := Equiv.swap 1 2 * Equiv.swap 2 3) fun l => ?_
  simp only [coe_mul_eq_smul, smul_mul_assoc]
  fin_cases l <;> simp [Equiv.swap_apply_def, Quaternion.ext_iff, qI, qJ, qK] <;> norm_num

omit hx0 in
/-- The reflection of `1` in `(1 + e)/√2` is `-e`. -/
theorem IsOctaClosed.x0v_neg_of {e : ℍ} (he0 : e.re = 0) (h1 : x0v 1 ∈ S)
    (he : x0v (isq * (1 + e)) ∈ S) : x0v (-e) ∈ S := by
  convert hS.x0v_refl h1 he using 2
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [isq, coe_mul_eq_smul, star_one, one_mul]
  ext <;> simp [he0] <;> ring_nf <;> simp only [h2] <;> ring

theorem IsOctaClosed.x0v_qbasis (a : Fin 4) : x0v (qbasis a) ∈ S := by
  have h1 : x0v 1 ∈ S := by rw [x0v_one]; exact hx0
  fin_cases a
  · simpa [qbasis] using h1
  · simpa [qbasis] using hS.x0v_neg (hS.x0v_neg_of (by simp [qI]) h1 (hS.x0v_dI hx0))
  · simpa [qbasis] using hS.x0v_neg (hS.x0v_neg_of (by simp [qJ]) h1 (hS.x0v_dJ hx0))
  · simpa [qbasis] using hS.x0v_neg (hS.x0v_neg_of (by simp [qK]) h1 (hS.x0v_dK hx0))

theorem IsOctaClosed.x0v_flip {c : ℍ} (hc : x0v c ∈ S) (a : Fin 4) :
    x0v (c - (2 * qcomp c a : ℝ) • qbasis a) ∈ S := by
  have := hS.x0v_refl hc (hS.x0v_qbasis hx0 a)
  rwa [re_star_mul_qbasis] at this

theorem IsOctaClosed.x0v_adjust {c : ℍ} (hc : x0v c ∈ S) (a : Fin 4) {s : ℝ}
    (hs : s = qcomp c a ∨ s = -qcomp c a) :
    ∃ d, x0v d ∈ S ∧ qcomp d a = s ∧ ∀ b, b ≠ a → qcomp d b = qcomp c b := by
  rcases hs with rfl | rfl
  · exact ⟨c, hc, rfl, fun _ _ => rfl⟩
  · refine ⟨_, hS.x0v_flip hx0 hc a, by rw [qcomp_flip]; simp, fun b hb => ?_⟩
    rw [qcomp_flip]; simp [hb]

/-- Sign changes of the coordinates of elements of `C` stay in `C`. -/
theorem IsOctaClosed.x0v_pm {c c' : ℍ} (hc : x0v c ∈ S)
    (h : ∀ a, qcomp c' a = qcomp c a ∨ qcomp c' a = -qcomp c a) : x0v c' ∈ S := by
  obtain ⟨d0, h0, e0, f0⟩ := hS.x0v_adjust hx0 hc 0 (h 0)
  obtain ⟨d1, h1, e1, f1⟩ := hS.x0v_adjust hx0 h0 1 (by rw [f0 1 (by decide)]; exact h 1)
  obtain ⟨d2, h2, e2, f2⟩ := hS.x0v_adjust hx0 h1 2
    (by rw [f1 2 (by decide), f0 2 (by decide)]; exact h 2)
  obtain ⟨d3, h3, e3, f3⟩ := hS.x0v_adjust hx0 h2 3
    (by rw [f2 3 (by decide), f1 3 (by decide), f0 3 (by decide)]; exact h 3)
  convert h3 using 2
  refine qcomp_ext fun a => ?_
  fin_cases a
  · show qcomp c' 0 = qcomp d3 0
    rw [f3 0 (by decide), f2 0 (by decide), f1 0 (by decide), e0]
  · show qcomp c' 1 = qcomp d3 1
    rw [f3 1 (by decide), f2 1 (by decide), e1]
  · show qcomp c' 2 = qcomp d3 2
    rw [f3 2 (by decide), e2]
  · show qcomp c' 3 = qcomp d3 3
    rw [e3]

omit hx0 in
theorem IsOctaClosed.x0v_pair_of {e f : ℍ} (he : x0v (isq * (1 + e)) ∈ S)
    (hf : x0v (isq * (1 + f)) ∈ S) (he0 : e.re = 0) (hf0 : f.re = 0) (hef : (star f * e).re = 0)
    {g : ℍ} (hg : ∀ a, qcomp g a = qcomp (isq * (f - e)) a ∨ qcomp g a = -qcomp (isq * (f - e)) a)
    (hx0 : dv ![1, qI, qJ, qK] ∈ S) : x0v g ∈ S := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr := hS.x0v_refl hf he
  have e1 : isq * (1 + f) - (2 * (star (isq * (1 + f)) * (isq * (1 + e))).re : ℝ) •
      (isq * (1 + e)) = isq * (f - e) := by
    have hre : (star (isq * (1 + f)) * (isq * (1 + e))).re = 1 / 2 := by
      have e2 : star (isq * (1 + f)) * (isq * (1 + e)) =
          ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) • (star (1 + f) * (1 + e)) := by
        simp only [isq, coe_mul_eq_smul, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm,
          smul_smul]
      have h1 : (star (1 + f) * (1 + e)).re = 1 := by
        rw [star_add, star_one, add_mul, mul_add, mul_add, one_mul, mul_one]
        simp only [Quaternion.re_add, hef, Quaternion.re_star, hf0]; simp [he0]
      rw [e2, Quaternion.re_smul, smul_eq_mul, h1, mul_one, ← sq, h2]
    rw [hre]
    simp only [isq, coe_mul_eq_smul]
    module
  rw [e1] at hr
  exact hS.x0v_pm hx0 hr hg

theorem IsOctaClosed.x0v_pairgen {a b : Fin 4} (hab : a ≠ b) : x0v (pairgen a b) ∈ S := by
  have h1 := hS.x0v_dI hx0
  have h2 := hS.x0v_dJ hx0
  have h3 := hS.x0v_dK hx0
  have hsym : ∀ a b, pairgen a b = pairgen b a := fun a b => by simp only [pairgen, add_comm]
  have key : ∀ a b : Fin 4, a < b → x0v (pairgen a b) ∈ S := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab
    · exact h1
    · exact h2
    · exact h3
    · exact hS.x0v_pair_of h1 h2 (by simp [qI]) (by simp [qJ]) (by simp [qI, qJ])
        (fun a => by
          simp only [pairgen, qbasis, isq, coe_mul_eq_smul]
          fin_cases a <;> simp [qcomp, qI, qJ]) hx0
    · exact hS.x0v_pair_of h1 h3 (by simp [qI]) (by simp [qK]) (by simp [qI, qK])
        (fun a => by
          simp only [pairgen, qbasis, isq, coe_mul_eq_smul]
          fin_cases a <;> simp [qcomp, qI, qK]) hx0
    · exact hS.x0v_pair_of h2 h3 (by simp [qJ]) (by simp [qK]) (by simp [qJ, qK])
        (fun a => by
          simp only [pairgen, qbasis, isq, coe_mul_eq_smul]
          fin_cases a <;> simp [qcomp, qJ, qK]) hx0
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · rw [hsym]; exact key b a h

theorem IsOctaClosed.x0v_sq {c g : ℍ} (hg : x0v g ∈ S) (h : ∀ e, qcomp c e ^ 2 = qcomp g e ^ 2) :
    x0v c ∈ S :=
  hS.x0v_pm hx0 hg fun e => sq_eq_sq_iff_eq_or_eq_neg.mp (h e)

/-- **The binary octahedral group lies in `C`.** -/
theorem IsOctaClosed.x0v_octa {c : ℍ} (hc : c ∈ octa) : x0v c ∈ S := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases hc with ⟨a, ha⟩ | ⟨a, b, hab, ha⟩ | ha
  · refine hS.x0v_sq hx0 (hS.x0v_qbasis hx0 a) fun e => ?_
    rw [ha]; fin_cases a <;> fin_cases e <;> simp [qcomp, qbasis, qI, qJ, qK]
  · refine hS.x0v_sq hx0 (hS.x0v_pairgen hx0 hab) fun e => ?_
    rw [ha]
    simp only [pairgen, isq, coe_mul_eq_smul]
    fin_cases a <;> fin_cases b <;> simp at hab <;> fin_cases e <;>
      simp [qcomp, qbasis, qI, qJ, qK, h2]
  · refine hS.x0v_sq hx0 (hS.x0v_dH hx0) fun e => ?_
    rw [ha]
    simp only [coe_mul_eq_smul]
    fin_cases e <;> simp [qcomp, qI, qJ, qK] <;> norm_num

end explicit

end OctaClosed

variable {S : Set (Fin 4 → ℍ)} (hS : IsCoordSystem 4 S)
include hS

theorem IsCoordSystem.x0v_angle {c g : ℍ} (hc : x0v c ∈ S) (hg : x0v g ∈ S) :
    IsAngle ((star c * g).re ^ 2) := by
  have := hS.angle _ hg _ hc
  rwa [cinner_x0v, normSq_coe] at this

section explicit

variable (hx0 : dv ![1, qI, qJ, qK] ∈ S)
include hx0

/-- **`C` lies in the binary octahedral group.** -/
theorem IsCoordSystem.octa_of_x0v {c : ℍ} (hc : x0v c ∈ S) : c ∈ octa := by
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hn : normSq c = 1 := by
    have := hS.norm_eq _ hc
    simp only [x0v, dv, Fin.sum_univ_four, map_mul, normSq_coe, normSq_star] at this
    simp [normSq_def', qI, qJ, qK] at this
    rw [normSq_def']; norm_num at this; linarith
  refine mem_octa hn (fun a => ?_) (fun a b hab => ?_)
  · have := hS.x0v_angle hc (hS.isOctaClosed.x0v_qbasis hx0 a)
    rwa [re_star_mul_qbasis] at this
  · have := hS.x0v_angle hc (hS.isOctaClosed.x0v_pairgen hx0 hab)
    rw [re_star_mul_pairgen, mul_pow, h2] at this
    convert this using 1; ring

/-- A real root: the reflection of `(1, j, -k, i)/2` in `x₀` is a unit multiple of
`(1, -1, 1, 1)/2`. -/
theorem IsCoordSystem.par_mem : dv ![1, -1, 1, 1] ∈ S := by
  have hz : dv ![1, qJ, -qK, qI] ∈ S :=
    hS.isOctaClosed.x0_signed hx0 (σ := Equiv.swap 1 2 * Equiv.swap 2 3) fun l => by
      fin_cases l <;> simp [Equiv.swap_apply_def]
  have hr := hS.refl_mem _ hx0 _ hz
  set q : ℍ := ((1 / 2 : ℝ) : ℍ) * (1 + qI - qJ - qK)
  have hq : normSq q = 1 := by rw [map_mul, normSq_coe]; simp [normSq_def', qI, qJ, qK]; norm_num
  refine (hS.smul_mem_iff hq).mp ?_
  convert hr using 1
  funext i
  simp only [q, cinner, dv, Fin.sum_univ_four, coe_mul_eq_smul, two_coe]
  fin_cases i <;> ext <;> simp [qI, qJ, qK] <;> norm_num

/-- The orthogonal roots: `dv (±c qₗ c̄) ∈ S` exactly for `c` in the binary octahedral group. -/
theorem IsCoordSystem.orth_mem_iff {c : ℍ} (hc : normSq c = 1) {β : Fin 4 → ℍ}
    (hβ : ∀ l, β l = c * qbasis l * star c ∨ β l = -(c * qbasis l * star c)) :
    dv β ∈ S ↔ c ∈ octa := by
  have e : dv (fun l => c * ![1, qI, qJ, qK] l * star c) ∈ S ↔ dv β ∈ S :=
    ⟨fun h => hS.dv_mem_of_pm h hβ, fun h => hS.dv_mem_of_pm h fun l => by
      rcases hβ l with h' | h'
      · left; exact h'.symm
      · right; rw [h', neg_neg]; rfl⟩
  rw [← e, ← hS.isOctaClosed.x0v_mem_iff hc]
  exact ⟨hS.octa_of_x0v hx0, hS.isOctaClosed.x0v_octa hx0⟩

end explicit

/-- The coordinate system `S₂`: up to units, the vectors `eᵢ`, `(eₗ ± eₘ)/√2`,
`(1, ±1, ±1, ±1)/2`, and `(1, ±c i c̄, ±c j c̄, ±c k c̄)/2` with `c` in the binary octahedral
group. -/
def s2Set : Set (Fin 4 → ℍ) :=
  {w | ∃ q : ℍ, normSq q = 1 ∧ ((∃ i, w = fun j => q * cbasis i j) ∨
    (∃ l m u, l ≠ m ∧ u ∈ phC2 ∧ w = fun j => q * pv l m u j) ∨
    (∃ β : Fin 4 → ℍ, β 0 = 1 ∧ (∀ i, β i ∈ phC2) ∧ w = fun j => q * dv β j) ∨
    (∃ β : Fin 4 → ℍ, ∃ c ∈ octa, β 0 = 1 ∧
      (∀ l, β l = c * qbasis l * star c ∨ β l = -(c * qbasis l * star c)) ∧
      w = fun j => q * dv β j))}

/-- The real roots `(1, ±1, ±1, ±1)/2` lie in `S`. -/
theorem IsCoordSystem.par_mem_of (hx0 : dv ![1, qI, qJ, qK] ∈ S) {β : Fin 4 → ℍ}
    (hβ : ∀ i, β i ∈ phC2) : dv β ∈ S :=
  hS.dv_mem_of_pm (hS.par_mem hx0) fun i => by
    rcases hβ i with h | h
    · rw [h]; fin_cases i <;> simp
    · rw [Set.mem_singleton_iff.mp h]; fin_cases i <;> simp

/-- **The system `S₂`.** A coordinate system in `ℍ⁴` whose phases are `±1` is, after changing
all frame vectors by a common unit, the system `SymplecticReflectionGroup.s2Set`. -/
theorem IsCoordSystem.eq_s2Set (hP : {u | IsPhase S u} = phC2) :
    ∃ c : ℍ, normSq c = 1 ∧ rmulSet S (fun _ => c) = s2Set := by
  have hP' : ∀ u, IsPhase S u ↔ u ∈ phC2 := fun u => by rw [← hP]; rfl
  obtain ⟨γ, hγ, hγ0, hγS, horth⟩ := hS.exists_orth hP'
  obtain ⟨c, hc, hx0⟩ := hS.exists_x0 hγ hγ0 hγS horth
  obtain ⟨hS', hP''⟩ := hS.rmul_const hP' hc
  refine ⟨c, hc, ?_⟩
  ext w
  constructor
  · intro hw
    rcases hS'.support w hw with hne | ⟨l, hl, hrest⟩ | ⟨l, m, hlm, hl, hm, hrest⟩
    · have h4 := hS'.quarter_of_ne_zero rfl hw hne
      set β : Fin 4 → ℍ := fun i => 4 * star (w 0) * w i
      have hβn : ∀ i, normSq (β i) = 1 := fun i => by
        simp only [β]; rw [map_mul, map_mul, normSq_star, h4, h4, four_coe, normSq_coe]; norm_num
      have hβ0 : β 0 = 1 := four_star_mul_self (h4 0)
      have hx : dv β ∈ rmulSet S (fun _ => c) := hS'.dv_mem hw (h4 0)
      refine ⟨2 * w 0, normSq_two_mul_of_quarter (h4 0), Or.inr (Or.inr ?_)⟩
      rcases hS'.type_cases hP'' hβn hβ0 hx with hpar | ⟨m, n, p, hmn, hmp, hnp, h0m, h0n, h0p,
        hm, hn, hc'⟩ | horth'
      · exact Or.inl ⟨β, hβ0, hpar, eq_smul_dv (h4 0)⟩
      · exact (hS'.false_of_twoPair hP'' hx0 hn (hβn n)
          (hS'.twoPair_normal hβn hβ0 hx hmn hmp hnp h0m h0n h0p hm hn hc')).elim
      · obtain ⟨d, hd, hβd⟩ := exists_conj_of_orth hβn hβ0 horth'
        exact Or.inr ⟨β, d, (hS'.orth_mem_iff hx0 hd hβd).mp hx, hβ0, hβd, eq_smul_dv (h4 0)⟩
    · exact ⟨w l, hl, Or.inl ⟨l, eq_smul_cbasis hrest⟩⟩
    · have hu := hS'.isPhase_of_pair hw hlm hl hrest
      exact ⟨_, normSq_two_isq_mul hl, Or.inr (Or.inl
        ⟨l, m, _, hlm, (hP'' _).mp hu, eq_smul_pv hlm hl hrest⟩)⟩
  · rintro ⟨q, hq, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, -, hβ, rfl⟩ |
      ⟨β, d, hd, -, hβd, rfl⟩⟩
    · exact hS'.smul_mem _ (hS'.basis_mem i) q hq
    · exact hS'.smul_mem _ ((hP'' u).mpr hu l m hlm) q hq
    · exact hS'.smul_mem _ (hS'.par_mem_of hx0 hβ) q hq
    · exact hS'.smul_mem _ ((hS'.orth_mem_iff hx0 (normSq_of_octa hd) hβd).mpr hd) q hq

end SymplecticReflectionGroup
