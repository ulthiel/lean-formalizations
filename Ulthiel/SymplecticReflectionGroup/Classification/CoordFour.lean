/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordS3

/-!
# Coordinate systems with four coordinates: the phase group `{±1, ±i}`

Let `S ⊆ ℍ⁴` be a coordinate system and `x = (β₀, …, β₃)/2 ∈ S` with `β₀ = 1` and unit `βᵢ`.
The quotients `φₗₘ = β̄ₗ βₘ` satisfy `Re (φₗₘ u) ∈ {0, ±1}` for all phases `u`
(`SymplecticReflectionGroup.IsCoordSystem.re_phi`), and if `φₗₘ` is a phase, so is `φₙₚ` for the
complementary pair (`SymplecticReflectionGroup.IsCoordSystem.complement`): the reflection in `x`
maps `(eₗ + φₗₘ eₘ)/√2` to a root supported on `n, p`.

If the phases are `±1, ±i`, every `φₗₘ` lies in `{±1, ±i}` or in `ℝj + ℝk`. Since `S` is not
complex, some root has a coordinate quotient in `ℝj + ℝk`, and then twists and one reflection
produce a root `(1 + i, 0, (i - 1) b, 0)/2` (up to the order of coordinates) whose phase `i b`
lies in `ℝj + ℝk`: a contradiction (`SymplecticReflectionGroup.IsCoordSystem.false_of_phC4`).

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

theorem univ_fin4 {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  rfl

theorem sum_fin4 {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (f : Fin 4 → ℍ) : ∑ i, f i = f a + f b + f c + f d := by
  rw [univ_fin4 hab hac had hbc hbd hcd, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
  abel

theorem cover_fin4 {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (i : Fin 4) : i = a ∨ i = b ∨ i = c ∨ i = d := by
  have := Finset.mem_univ i
  rw [univ_fin4 hab hac had hbc hbd hcd] at this
  simpa using this

theorem cinner_comm {k : ℕ} (a b : Fin k → ℍ) : cinner a b = star (cinner b a) := by
  simp only [cinner, star_sum, star_mul, star_star]

/-- `q ∈ ℝj + ℝk`. -/
def IsJK (q : ℍ) : Prop := q.re = 0 ∧ q.imI = 0

theorem not_isJK_of_mem_phC4 {q : ℍ} (hq : q ∈ phC4) : ¬ IsJK q := by
  rintro ⟨h0, h1⟩
  rcases hq with rfl | rfl | rfl | rfl <;> simp [qI] at h0 h1

theorem isJK_mul_of_mem_phC4 {b c : ℍ} (hb : IsJK b) (hc : c ∈ phC4) : IsJK (b * c) := by
  obtain ⟨h0, h1⟩ := hb
  rcases hc with rfl | rfl | rfl | rfl <;> constructor <;> simp [qI, h0, h1]

theorem isJK_qi_mul {b : ℍ} (hb : IsJK b) : IsJK (qI * b) := by
  obtain ⟨h0, h1⟩ := hb
  constructor <;> simp [qI, h0, h1]

theorem isCx_star_mul_of_isJK {b c : ℍ} (hb : IsJK b) (hc : IsJK c) : IsCx (star b * c) := by
  obtain ⟨h0, h1⟩ := hb
  obtain ⟨h0', h1'⟩ := hc
  constructor <;> simp [h0, h1, h0', h1']

theorem isCx_of_mem_phC4 {c : ℍ} (hc : c ∈ phC4) : IsCx c := by
  rcases hc with rfl | rfl | rfl | rfl <;> constructor <;> simp [qI]

theorem IsCx.real_mul {c : ℍ} (hc : IsCx c) (r : ℝ) : IsCx ((r : ℍ) * c) := by
  obtain ⟨h1, h2⟩ := hc
  constructor <;> simp [h1, h2]

theorem mem_phC4_of_isCx {c : ℍ} (hc : IsCx c) (h : c ∈ phC4 ∨ IsJK c) (hn : normSq c = 1) :
    c ∈ phC4 := by
  rcases h with h | ⟨h0, h1⟩
  · exact h
  · exfalso
    rw [normSq_def', h0, h1, hc.1, hc.2] at hn
    norm_num at hn

theorem mul_qi_star_of_mem_phC4 {c : ℍ} (hc : c ∈ phC4) : c * qI * star c = qI := by
  rcases hc with rfl | rfl | rfl | rfl <;> ext <;> simp [qI]

theorem star_qi : star qI = -qI := by ext <;> simp [qI]

theorem qi_mul_comm_of_mem_phC4 {c : ℍ} (hc : c ∈ phC4) : qI * c = c * qI := by
  rcases hc with rfl | rfl | rfl | rfl <;> ext <;> simp [qI]

theorem qi_mul_anticomm_of_isJK {b : ℍ} (hb : IsJK b) : qI * b = -(b * qI) := by
  obtain ⟨h0, h1⟩ := hb
  ext <;> simp [qI, h0, h1]

theorem exists_others {n : Fin 4} (hn : n ≠ 0) :
    ∃ a b : Fin 4, a ≠ b ∧ (0 : Fin 4) ≠ a ∧ (0 : Fin 4) ≠ b ∧ n ≠ a ∧ n ≠ b := by
  fin_cases n
  · exact absurd rfl hn
  · exact ⟨2, 3, by decide⟩
  · exact ⟨1, 3, by decide⟩
  · exact ⟨1, 2, by decide⟩

variable {S : Set (Fin 4 → ℍ)} (hS : IsCoordSystem 4 S)
include hS

/-- For `x = β/2 ∈ S` with unit coordinates and `l ≠ m`, `Re (β̄ₗ βₘ u) ∈ {0, ±1}` for every
phase `u`. -/
theorem IsCoordSystem.re_phi {β : Fin 4 → ℍ} (hβ : ∀ i, normSq (β i) = 1) (h : dv β ∈ S)
    {l m : Fin 4} (hlm : l ≠ m) {u : ℍ} (hu : IsPhase S u) :
    (star (β l) * β m * u).re = 0 ∨ (star (β l) * β m * u).re = 1 ∨
      (star (β l) * β m * u).re = -1 := by
  have hq : ∀ i, normSq (dv β i) = 1 / 4 := fun i => by
    simp only [dv, map_mul, normSq_coe, hβ]; norm_num
  have e : (star (β l) * β m * u).re = 4 * (dv β m * u * star (dv β l)).re := by
    simp only [dv, star_mul, Quaternion.star_coe, coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
      smul_mul_assoc, Quaternion.re_smul, smul_eq_mul, Quaternion.star_smul, mul_smul_comm]
    rw [re_mul_comm_q (β m * u) (star (β l))]; simp only [mul_assoc]; ring
  rw [e]
  rcases hS.diag_re h hlm.symm (hq m) (hq l) hu with h | h | h <;> rw [h] <;> norm_num

/-- **The complementary pair.** For `x = β/2 ∈ S` with unit coordinates and distinct
`l, m, n, p`, if `β̄ₗ βₘ` is a phase then so is `β̄ₙ βₚ`. -/
theorem IsCoordSystem.complement {β : Fin 4 → ℍ} (hβ : ∀ i, normSq (β i) = 1) (h : dv β ∈ S)
    {l m n p : Fin 4} (hlm : l ≠ m) (hln : l ≠ n) (hlp : l ≠ p) (hmn : m ≠ n) (hmp : m ≠ p)
    (hnp : n ≠ p) (hu : IsPhase S (star (β l) * β m)) : IsPhase S (star (β n) * β p) := by
  have hun : ∀ i, β i * star (β i) = 1 := fun i => by rw [self_mul_star, hβ, coe_one]
  have hsu : ∀ i, star (β i) * β i = 1 := fun i => by rw [star_mul_self, hβ, coe_one]
  set u := star (β l) * β m
  have hr := hS.refl_mem _ h _ (hu l m hlm)
  have hc : cinner (dv β) (pv l m u) = star (β l) * isq := by
    rw [cinner_comm, cinner_pv l m hlm, star_mul, star_isq, star_add, star_mul]
    simp only [u, dv, star_mul, star_star, Quaternion.star_coe]
    rw [mul_assoc (star (β l)) (β m), ← mul_assoc (β m), hun, one_mul, ← mul_add, ← coe_add]
    norm_num
  rw [hc] at hr
  have hr' : ∀ i, pv l m u i - 2 * (star (β l) * isq) * dv β i =
      pv l m u i - isq * (star (β l) * β i) := fun i => by
    congr 1
    simp only [dv, isq, two_coe, coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    congr 1; ring
  simp only [hr'] at hr
  have hpn : n ≠ p := hnp
  have key := hS.isPhase_of_pair hr hnp ?_ ?_
  · convert key using 1
    simp only [pv, cbasis, hln.symm, hmn.symm, hlp.symm, hmp.symm, ↓reduceIte, mul_zero,
      add_zero, zero_sub, star_neg, star_mul, star_isq, star_star]
    have e1 : star (β n) * β l * (star (β l) * β p) = star (β n) * β p := by
      rw [mul_assoc, ← mul_assoc (β l), hun, one_mul]
    simp only [isq, two_coe, coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, neg_mul, mul_neg, neg_neg, e1]
    rw [smul_neg, neg_neg, smul_smul, show (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 2) = 1 by
      rw [← mul_assoc, inv_sqrt_two_sq]; norm_num, one_smul]
  · simp only [pv, cbasis, hln.symm, hmn.symm, ↓reduceIte, mul_zero, add_zero, zero_sub,
      normSq_neg, map_mul, normSq_isq, normSq_star, hβ, mul_one]
  · intro i hin hip
    rcases cover_fin4 hlm hln hlp hmn hmp hnp i with rfl | rfl | rfl | rfl
    · simp only [pv, cbasis, hlm, ↓reduceIte, mul_one, mul_zero, add_zero, hsu, sub_self]
    · simp only [pv, cbasis, hlm.symm, ↓reduceIte, mul_one, mul_zero, zero_add, u, sub_self]
    · exact absurd rfl hin
    · exact absurd rfl hip

/-- With phases `±1, ±i`, a quotient `β̄ₗ βₘ` lies in `{±1, ±i}` or in `ℝj + ℝk`. -/
theorem IsCoordSystem.phi_cases_phC4 (hP : ∀ u, IsPhase S u ↔ u ∈ phC4) {β : Fin 4 → ℍ}
    (hβ : ∀ i, normSq (β i) = 1) (h : dv β ∈ S) {l m : Fin 4} (hlm : l ≠ m) :
    star (β l) * β m ∈ phC4 ∨ IsJK (star (β l) * β m) := by
  set φ := star (β l) * β m
  have hn : normSq φ = 1 := by rw [map_mul, normSq_star, hβ, hβ, one_mul]
  have h1 := hS.re_phi hβ h hlm hS.isPhase_one
  have hI := hS.re_phi hβ h hlm ((hP qI).mpr (by simp [phC4]))
  rw [mul_one] at h1
  change φ.re = 0 ∨ φ.re = 1 ∨ φ.re = -1 at h1
  change (φ * qI).re = 0 ∨ (φ * qI).re = 1 ∨ (φ * qI).re = -1 at hI
  have hφI : (φ * qI).re = -φ.imI := by simp [qI]
  rw [hφI] at hI
  rcases h1 with h0 | h0 | h0
  · rcases hI with hI | hI | hI
    · exact Or.inr ⟨h0, by linarith⟩
    all_goals
      left
      have hI' : φ.imI = 1 ∨ φ.imI = -1 := by
        first | (right; linarith) | (left; linarith)
      rw [normSq_def'] at hn
      have hJK : φ.imJ = 0 ∧ φ.imK = 0 := by
        rcases hI' with hI' | hI' <;> rw [h0, hI'] at hn <;>
          exact ⟨by nlinarith [sq_nonneg φ.imJ, sq_nonneg φ.imK],
            by nlinarith [sq_nonneg φ.imJ, sq_nonneg φ.imK]⟩
      rcases hI' with hI' | hI'
      · have : φ = qI := by ext <;> simp [qI, h0, hI', hJK.1, hJK.2]
        simp [phC4, this]
      · have : φ = -qI := by ext <;> simp [qI, h0, hI', hJK.1, hJK.2]
        simp [phC4, this]
  all_goals
    left
    rcases eq_pm_one_of_re hn (by tauto) with h' | h' <;> simp [phC4, h']

/-- **No phase group `{±1, ±i}` for four coordinates.** -/
theorem IsCoordSystem.false_of_phC4 (hP : {u | IsPhase S u} = phC4) : False := by
  have hP' : ∀ u, IsPhase S u ↔ u ∈ phC4 := fun u => by rw [← hP]; rfl
  -- some root has a coordinate quotient in `ℝj + ℝk`, since `S` is not complex
  obtain ⟨w, hw, hne, n, hn⟩ : ∃ w ∈ S, (∀ i, w i ≠ 0) ∧ ∃ n, 4 * star (w 0) * w n ∉ phC4 := by
    by_contra hcon
    push Not at hcon
    apply hS.not_complex
    refine ⟨fun _ => 1, fun _ => map_one _, fun w hw => ?_⟩
    simp only [mul_one]
    rcases hS.support w hw with hne | ⟨l, hl, hrest⟩ | ⟨l, m, hlm, hl, hm, hrest⟩
    · have h4 := hS.quarter_of_ne_zero rfl hw hne
      refine ⟨2 * star (w 0), by rw [map_mul, normSq_star, h4, two_coe, normSq_coe]; norm_num,
        fun i => ?_⟩
      have := (isCx_of_mem_phC4 (hcon w hw hne i)).real_mul (1 / 2)
      convert this using 1
      rw [four_coe, two_coe, ← mul_assoc, ← mul_assoc, ← coe_mul]; norm_num
    · refine ⟨star (w l), by rw [normSq_star, hl], fun i => ?_⟩
      by_cases hi : i = l
      · subst hi; rw [star_mul_self]; exact ⟨by simp, by simp⟩
      · rw [hrest i hi, mul_zero]; exact ⟨by simp, by simp⟩
    · refine ⟨((Real.sqrt 2 : ℝ) : ℍ) * star (w l), by
        rw [map_mul, normSq_star, hl, normSq_coe, Real.sq_sqrt (by norm_num)]; norm_num,
        fun i => ?_⟩
      by_cases hil : i = l
      · subst hil
        rw [mul_assoc, star_mul_self, hl, ← coe_mul]
        exact ⟨Quaternion.imJ_coe _, Quaternion.imK_coe _⟩
      · by_cases him : i = m
        · subst him
          have hu := (hP' _).mp (hS.isPhase_of_pair hw hlm hl hrest)
          have := (isCx_of_mem_phC4 hu).real_mul (Real.sqrt 2 / 2)
          convert this using 1
          rw [two_coe, ← mul_assoc, ← mul_assoc, ← coe_mul]
          congr 3; ring
        · rw [hrest i hil him, mul_zero]; exact ⟨by simp, by simp⟩
  have h4 := hS.quarter_of_ne_zero rfl hw hne
  set β : Fin 4 → ℍ := fun i => 4 * star (w 0) * w i
  have hβn : ∀ i, normSq (β i) = 1 := fun i => by
    simp only [β]
    rw [map_mul, map_mul, normSq_star, h4, h4, four_coe, normSq_coe]; norm_num
  have hβ0 : β 0 = 1 := four_star_mul_self (h4 0)
  have hx : dv β ∈ S := hS.dv_mem hw (h4 0)
  have hun : ∀ i, β i * star (β i) = 1 := fun i => by rw [self_mul_star, hβn, coe_one]
  have hsu : ∀ i, star (β i) * β i = 1 := fun i => by rw [star_mul_self, hβn, coe_one]
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by rw [four_star_mul_self (h4 0)]; simp [phC4])
  have hphi : ∀ {l m : Fin 4}, l ≠ m → star (β l) * β m ∈ phC4 ∨ IsJK (star (β l) * β m) :=
    fun hlm => hS.phi_cases_phC4 hP' hβn hx hlm
  have hβ0' : ∀ i, star (β 0) * β i = β i := fun i => by rw [hβ0, star_one, one_mul]
  have hnJK : IsJK (β n) := by
    rcases hphi hn0.symm with h | h <;> rw [hβ0'] at h
    · exact absurd h hn
    · exact h
  -- an index `m` with `βₘ ∈ {±1, ±i}`
  obtain ⟨a, b, hab, h0a, h0b, hna, hnb⟩ := exists_others hn0
  obtain ⟨m, p, hmp, h0m, h0p, hnm, hnp, hm⟩ : ∃ m p : Fin 4, m ≠ p ∧ (0 : Fin 4) ≠ m ∧
      (0 : Fin 4) ≠ p ∧ n ≠ m ∧ n ≠ p ∧ β m ∈ phC4 := by
    rcases hphi h0a with ha | ha <;> rw [hβ0'] at ha
    · exact ⟨a, b, hab, h0a, h0b, hna, hnb, ha⟩
    rcases hphi h0b with hb | hb <;> rw [hβ0'] at hb
    · exact ⟨b, a, hab.symm, h0b, h0a, hnb, hna, hb⟩
    exfalso
    have hab' := mem_phC4_of_isCx (isCx_star_mul_of_isJK ha hb) (hphi hab)
      (by rw [map_mul, normSq_star, hβn, hβn, one_mul])
    have := hS.complement hβn hx hab h0a.symm hna.symm h0b.symm hnb.symm hn0.symm
      ((hP' _).mpr hab')
    rw [hβ0'] at this
    exact hn ((hP' _).mp this)
  have hpJK : IsJK (β p) := by
    have hc := (hP' _).mp (hS.complement hβn hx h0m hn0.symm h0p hnm.symm hmp hnp
      ((hP' _).mpr (by rw [hβ0']; exact hm)))
    have : β p = β n * (star (β n) * β p) := by rw [← mul_assoc, hun, one_mul]
    rw [this]
    exact isJK_mul_of_mem_phC4 hnJK hc
  -- twist `m, p` by `-i` and negate coordinate `n`
  have h0n : (0 : Fin 4) ≠ n := hn0.symm
  have hmn : m ≠ n := hnm.symm
  set β' : Fin 4 → ℍ := fun i =>
    if i = m then -(β i * qI) else if i = p then β i * qI else if i = n then -β i else β i
  have hz : dv β' ∈ S := by
    have := hS.flip_mem (hS.twist_mem hx hmp ((hP' (-qI)).mpr (by simp [phC4]))) {n}
    convert this using 1
    funext i
    rcases cover_fin4 h0m h0n h0p hmn hmp hnp i with rfl | rfl | rfl | rfl <;>
      simp [β', dv, h0m, h0n, h0p, hmn, hmp, hnp, h0m.symm, h0n.symm, h0p.symm, hmn.symm,
        hmp.symm, hnp.symm, star_qi, mul_assoc]
  have hcin : cinner β β' = -(qI + qI) := by
    simp only [cinner]
    rw [sum_fin4 h0m h0n h0p hmn hmp hnp]
    simp only [β', h0m, h0n, h0p, hmn, hmp, hnp, h0m.symm, h0n.symm, h0p.symm, hmn.symm,
      hmp.symm, hnp.symm, ↓reduceIte]
    have hp' : β p * qI * star (β p) = -qI := by
      rw [← neg_neg (β p * qI), ← qi_mul_anticomm_of_isJK hpJK, neg_mul, mul_assoc, hun p,
        mul_one]
    rw [hun 0, neg_mul, mul_qi_star_of_mem_phC4 hm, neg_mul, hun n, hp']
    abel
  have hr := hS.refl_mem _ hx _ hz
  set γ : Fin 4 → ℍ := fun i => β' i + qI * β i
  have hrγ : (fun i => dv β' i - 2 * cinner (dv β) (dv β') * dv β i) = dv γ := by
    funext i
    rw [cinner_dv, hcin]
    simp only [dv, γ, two_coe, coe_mul_eq_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      neg_mul, add_mul, smul_neg, smul_add, mul_add]
    module
  rw [hrγ] at hr
  have hγ0 : dv γ 0 = ((1 / 2 : ℝ) : ℍ) * (1 + qI) := by
    simp [dv, γ, β', h0m, h0n, h0p, hβ0]
  have hγn : dv γ n = ((1 / 2 : ℝ) : ℍ) * (-β n + qI * β n) := by
    simp [dv, γ, β', hmn.symm, hnp]
  have hrest : ∀ i, i ≠ 0 → i ≠ n → dv γ i = 0 := by
    intro i hi0 hin
    rcases cover_fin4 h0m h0n h0p hmn hmp hnp i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi0
    · simp [dv, γ, β', qi_mul_comm_of_mem_phC4 hm]
    · exact absurd rfl hin
    · simp [dv, γ, β', hmp.symm, qi_mul_anticomm_of_isJK hpJK]
  have hl : normSq (dv γ 0) = 1 / 2 := by
    rw [hγ0, map_mul, normSq_coe, normSq_def']; simp [qI]; norm_num
  have hph := (hP' _).mp (hS.isPhase_of_pair hr h0n hl hrest)
  apply not_isJK_of_mem_phC4 hph
  have hq2 : qI * qI = -1 := by ext <;> simp [qI]
  have e : (1 + -qI) * (-β n + qI * β n) = ((2 : ℝ) : ℍ) * (qI * β n) := by
    calc _ = -β n + qI * β n + qI * β n - (qI * qI) * β n := by noncomm_ring
      _ = _ := by rw [hq2, ← two_coe]; noncomm_ring
  rw [hγ0, hγn, star_mul, Quaternion.star_coe, star_add, star_one, star_qi]
  simp only [two_coe, coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, one_mul]
  rw [e, coe_mul_eq_smul, smul_smul]
  norm_num
  exact isJK_qi_mul hnJK

end SymplecticReflectionGroup
