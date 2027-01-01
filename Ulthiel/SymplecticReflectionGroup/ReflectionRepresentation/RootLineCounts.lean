/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.RootFrames
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoLinesT

/-!
# The numbers of root lines of the systems `S₁`, `S₃`, `Q` and `U`

We list representatives of the quaternionic lines spanned by the vectors of the systems `S₁`, `S₃`,
`Q` and `U` of [Coh80, Table II], each line once (`SymplecticReflectionGroup.IsRepSystem`). There
are `36`, `180`, `63` and `165` lines.

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

/-! ### Systems of representatives -/

/-- `φ` lists the vectors of `Y` up to quaternionic multiples, each once. -/
structure IsRepSystem {k : ℕ} {ι : Type*} (φ : ι → Fin k → ℍ) (Y : Set (Fin k → ℍ)) : Prop where
  mem : ∀ i, φ i ∈ Y
  exists_eq : ∀ w ∈ Y, ∃ i, ∃ q : ℍ, q ≠ 0 ∧ w = fun l => q * φ i l
  inj : ∀ i j, ∀ q : ℍ, (φ i = fun l => q * φ j l) → i = j

/-- Representatives of the vectors orthogonal to `A`. -/
theorem IsRepSystem.orthogonal {k : ℕ} {ι ι' : Type*} {φ : ι → Fin k → ℍ} {Y : Set (Fin k → ℍ)}
    (h : IsRepSystem φ Y) (A : Set (Fin k → ℍ)) (ε : ι' → ι) (hε : Function.Injective ε)
    (h1 : ∀ i, ∀ a ∈ A, cinner a (φ (ε i)) = 0)
    (h2 : ∀ i, (∀ a ∈ A, cinner a (φ i) = 0) → ∃ i', ε i' = i) :
    IsRepSystem (φ ∘ ε) {w ∈ Y | ∀ a ∈ A, cinner a w = 0} := by
  refine ⟨fun i => ⟨h.mem _, h1 i⟩, fun w hw => ?_, fun i j q hq => hε (h.inj _ _ q hq)⟩
  obtain ⟨i, q, hq, rfl⟩ := h.exists_eq w hw.1
  obtain ⟨i', rfl⟩ := h2 i fun a ha => by
    have := hw.2 a ha
    rw [cinner_smul_right] at this
    exact (mul_eq_zero.mp this).resolve_left hq
  exact ⟨i', q, hq, rfl⟩

/-- A multiple of `w` which agrees with `w` in a nonzero coordinate is `w`. -/
theorem eq_one_of_mul_eq {q c : ℍ} (hc : c ≠ 0) (h : c = q * c) : q = 1 := by
  have : (q - 1) * c = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hc)

/-- The factor between two unit vectors has norm one. -/
theorem normSq_eq_one_of_smul {k : ℕ} {a b : Fin k → ℍ} {q : ℍ} (ha : ∑ i, normSq (a i) = 1)
    (hb : ∑ i, normSq (b i) = 1) (h : a = fun l => q * b l) : normSq q = 1 := by
  subst h
  simpa only [map_mul, ← Finset.mul_sum, hb, mul_one] using ha

/-! ### Signs -/

/-- The sign `±1`. -/
def usign (b : Bool) : ℍ := if b then 1 else -1

theorem usign_eq_or (b : Bool) : usign b = 1 ∨ usign b = -1 := by cases b <;> simp [usign]

theorem usign_ne_zero (b : Bool) : usign b ≠ 0 := by cases b <;> simp [usign]

theorem usign_mul_inj {b c : Bool} {x : ℍ} (hx : x ≠ 0) (h : usign b * x = usign c * x)
    : b = c := by
  have h1 := mul_right_cancel₀ hx h
  cases b <;> cases c <;> simp [usign] at h1 ⊢
  · have := congrArg (fun x : ℍ => x.re) h1; norm_num at this
  · have := congrArg (fun x : ℍ => x.re) h1; norm_num at this

theorem normSq_usign (b : Bool) : normSq (usign b) = 1 := by cases b <;> simp [usign]

/-! ### The phases -/

theorem natCard_phQ8 : Nat.card phQ8 = 8 := by
  have hi : ∀ {x y : ℍ}, x ≠ y ↔ ¬ (x.re = y.re ∧ x.imI = y.imI ∧ x.imJ = y.imJ ∧ x.imK = y.imK) :=
    fun {x y} => not_congr Quaternion.ext_iff
  rw [Nat.card_coe_set_eq, phQ8]
  repeat rw [Set.ncard_insert_of_notMem _ (Set.toFinite _)]
  · rw [Set.ncard_singleton]
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, hi]
    norm_num [qI, qJ, qK]

theorem natCard_phC4 : Nat.card phC4 = 4 := by
  have hi : ∀ {x y : ℍ}, x ≠ y ↔ ¬ (x.re = y.re ∧ x.imI = y.imI ∧ x.imJ = y.imJ ∧ x.imK = y.imK) :=
    fun {x y} => not_congr Quaternion.ext_iff
  rw [Nat.card_coe_set_eq, phC4]
  repeat rw [Set.ncard_insert_of_notMem _ (Set.toFinite _)]
  · rw [Set.ncard_singleton]
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, hi]
    norm_num [qI]

theorem natCard_phC2 : Nat.card phC2 = 2 := by
  have hi : ∀ {x y : ℍ}, x ≠ y ↔ ¬ (x.re = y.re ∧ x.imI = y.imI ∧ x.imJ = y.imJ ∧ x.imK = y.imK) :=
    fun {x y} => not_congr Quaternion.ext_iff
  rw [Nat.card_coe_set_eq, phC2]
  repeat rw [Set.ncard_insert_of_notMem _ (Set.toFinite _)]
  · rw [Set.ncard_singleton]
  · simp only [Set.mem_singleton_iff, hi]
    norm_num

/-! ### The system `S₁` -/

/-- The sign change of the type `t` with the signs `s` in the last three coordinates. -/
noncomputable def sRep (t : Fin 4) (s : Fin 3 → Bool) : Fin 4 → ℍ :=
  Fin.cons (sType t 0) fun i => usign (s i) * sType t i.succ

theorem isSChange_sRep (t : Fin 4) (s : Fin 3 → Bool) : IsSChange t (sRep t s) := by
  intro i
  refine Fin.cases (Or.inl rfl) (fun i => ?_) i
  simp only [sRep, Fin.cons_succ]
  rcases usign_eq_or (s i) with h | h <;> rw [h] <;> simp

theorem sType_ne_zero (t i : Fin 4) : sType t i ≠ 0 := by
  rw [sType_eq]
  refine mul_ne_zero half_ne_zero_q fun h => ?_
  have := normSq_of_mem_phQ8 (sx_mem t i)
  rw [h, _root_.map_zero] at this; exact zero_ne_one this

theorem sType_zero_right (t : Fin 4) : sType t 0 = ⟨-1/2, 0, 0, 0⟩ := by fin_cases t <;> rfl

/-- Every sign change of the type `t` is, up to sign, one of the vectors `sRep t s`. -/
theorem exists_sRep_of_isSChange {t : Fin 4} {z : Fin 4 → ℍ} (hz : IsSChange t z) :
    ∃ s, z = sRep t s ∨ z = fun l => -1 * sRep t s l := by
  classical
  have key : ∀ y : Fin 4 → ℍ, IsSChange t y → y 0 = sType t 0 → ∃ s, y = sRep t s := by
    intro y hy h0
    refine ⟨fun i => decide (y i.succ = sType t i.succ), funext fun i => ?_⟩
    refine Fin.cases (by simp [sRep, h0]) (fun i => ?_) i
    simp only [sRep, Fin.cons_succ, usign]
    by_cases h : y i.succ = sType t i.succ
    · simp [h]
    · simp [(hy i.succ).resolve_left h]
  rcases hz 0 with h0 | h0
  · obtain ⟨s, hs⟩ := key z hz h0
    exact ⟨s, Or.inl hs⟩
  · obtain ⟨s, hs⟩ := key (fun l => -z l) (fun i => by
      rcases hz i with h | h <;> simp [h]) (by simp [h0])
    exact ⟨s, Or.inr (funext fun l => by rw [← hs]; simp)⟩

/-- The vectors `sRep t s` span different lines. -/
theorem sRep_inj {t t' : Fin 4} {s s' : Fin 3 → Bool} {q : ℍ}
    (h : sRep t s = fun l => q * sRep t' s' l) : t = t' ∧ s = s' := by
  have h0 := congrFun h 0
  simp only [sRep, Fin.cons_zero] at h0
  rw [sType_zero_right, sType_zero_right] at h0
  have hq : q = 1 := eq_one_of_mul_eq (fun h => by
    have := congrArg (fun x : ℍ => x.re) h; norm_num at this) h0
  subst hq
  simp only [one_mul] at h
  have ht : t = t' := by
    have h1 := congrFun h 1
    have e : (1 : Fin 4) = Fin.succ 0 := rfl
    rw [e] at h1
    simp only [sRep, Fin.cons_succ] at h1
    rw [← e] at h1
    revert h1
    rcases usign_eq_or (s 0) with h2 | h2 <;> rcases usign_eq_or (s' 0) with h3 | h3 <;>
      rw [h2, h3] <;> fin_cases t <;> fin_cases t' <;> simp [sType]
  subst ht
  refine ⟨rfl, funext fun i => ?_⟩
  have h1 := congrFun h i.succ
  simp only [sRep, Fin.cons_succ] at h1
  exact usign_mul_inj (sType_ne_zero _ _) h1

/-- Representatives of the lines of `S₁`. -/
noncomputable def s1LineRep : Fin 4 ⊕ (Fin 4 × (Fin 3 → Bool)) → Fin 4 → ℍ
  | .inl i => cbasis i
  | .inr (t, s) => sRep t s

/-- The vectors `s1LineRep` represent the lines of `S₁`, each once. -/
theorem isRepSystem_s1LineRep : IsRepSystem s1LineRep sSet := by
  have hne : ∀ t s i, sRep t s i ≠ 0 := fun t s i h => by
    rcases isSChange_sRep t s i with e | e <;> rw [e] at h
    · exact sType_ne_zero _ _ h
    · exact sType_ne_zero _ _ (neg_eq_zero.mp h)
  have hz : ∀ i : Fin 4, ∃ j, cbasis i j = 0 := fun i => by
    obtain ⟨j, hj⟩ := _root_.exists_ne i
    exact ⟨j, by simp [cbasis, hj]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | ⟨t, s⟩)
    · exact ⟨1, normSq.map_one, _, Or.inl ⟨i, rfl⟩, by simp [s1LineRep]⟩
    · exact ⟨1, normSq.map_one, _, Or.inr ⟨t, isSChange_sRep t s⟩, by simp [s1LineRep]⟩
  · rintro w ⟨q, hq, b, ⟨i, rfl⟩ | ⟨t, hb⟩, rfl⟩
    · exact ⟨.inl i, q, fun h => by simp [h] at hq, rfl⟩
    · have hq0 : q ≠ 0 := fun h => by simp [h] at hq
      obtain ⟨s, rfl | rfl⟩ := exists_sRep_of_isSChange hb
      · exact ⟨.inr (t, s), q, hq0, rfl⟩
      · exact ⟨.inr (t, s), -q, neg_ne_zero.mpr hq0, by simp [s1LineRep]⟩
  · rintro (i | ⟨t, s⟩) (j | ⟨t', s'⟩) q h
    · have := congrFun h i
      by_contra hij
      have hij' : i ≠ j := fun e => hij (by rw [e])
      simp [s1LineRep, cbasis, hij'] at this
    · obtain ⟨j, hj⟩ := hz i
      have h1 := congrFun h j
      simp only [s1LineRep, hj] at h1
      have hq0 := (mul_eq_zero.mp h1.symm).resolve_right (hne _ _ _)
      have h2 := congrFun h i
      simp [s1LineRep, cbasis, hq0] at h2
    · obtain ⟨l, hl⟩ := hz j
      have h1 := congrFun h l
      simp only [s1LineRep, hl, mul_zero] at h1
      exact absurd h1 (hne _ _ _)
    · obtain ⟨rfl, rfl⟩ := sRep_inj h
      rfl

/-! ### The system `S₃` -/

section Frame

variable {k : ℕ}

theorem cbasis_ne_zero_iff (i l : Fin k) : cbasis i l ≠ 0 ↔ l = i := by simp [cbasis]

theorem pv_self {l m : Fin k} (hlm : l ≠ m) (u : ℍ) : pv l m u l = isq := by
  simp [pv, cbasis, hlm]

theorem pv_right {l m : Fin k} (hlm : l ≠ m) (u : ℍ) : pv l m u m = isq * u := by
  simp [pv, cbasis, hlm.symm]

theorem pv_ne_zero_iff {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (hu : u ≠ 0) (j : Fin k) :
    pv l m u j ≠ 0 ↔ j = l ∨ j = m := by
  by_cases h1 : j = l
  · subst h1; simp [pv_self hlm, isq_ne_zero]
  by_cases h2 : j = m
  · subst h2; simp [pv_right hlm, isq_ne_zero, hu]
  · simp [pv, cbasis, h1, h2]

theorem pv_comm {l m : Fin k} (u : ℍ) (hu : normSq u = 1) :
    pv l m u = fun j => u * pv m l (star u) j := by
  have h1 : u * star u = 1 := by rw [self_mul_star, hu, Quaternion.coe_one]
  have h2 : ∀ x : ℍ, u * (isq * x) = isq * (u * x) := fun x => by
    rw [isq, ← mul_assoc, ← mul_assoc, Quaternion.coe_commutes]
  funext j
  simp only [pv, mul_add, mul_assoc, h2]
  rw [← mul_assoc u (star u), h1, one_mul, add_comm]

/-- Multiples of each other have the same support. -/
theorem ne_zero_iff_of_smul {a b : Fin k → ℍ} {q : ℍ} (ha : ∃ l, a l ≠ 0)
    (h : a = fun l => q * b l) (l : Fin k) : a l ≠ 0 ↔ b l ≠ 0 := by
  have hq : q ≠ 0 := fun h0 => by
    obtain ⟨l, hl⟩ := ha
    exact hl (by rw [h]; simp only [h0, zero_mul])
  rw [h]; simp [hq]

/-- The representatives `eᵢ` and `(eₗ + u eₘ)/√2`, `l < m`. -/
noncomputable def frameRep (k : ℕ) (P : Set ℍ) :
    Fin k ⊕ ({p : Fin k × Fin k // p.1 < p.2} × P) → Fin k → ℍ
  | .inl i => cbasis i
  | .inr (p, u) => pv p.1.1 p.1.2 u

/-- The vectors `frameRep` span different lines. -/
theorem frameRep_inj {P : Set ℍ} (hP : ∀ u ∈ P, u ≠ 0)
    {i j : Fin k ⊕ ({p : Fin k × Fin k // p.1 < p.2} × P)} {q : ℍ}
    (h : frameRep k P i = fun l => q * frameRep k P j l) : i = j := by
  rcases i with i | ⟨⟨⟨l, m⟩, hlm⟩, u⟩ <;> rcases j with j | ⟨⟨⟨l', m'⟩, hlm'⟩, u'⟩
  · have := (ne_zero_iff_of_smul ⟨i, (cbasis_ne_zero_iff i i).mpr rfl⟩ h i).mp
      ((cbasis_ne_zero_iff i i).mpr rfl)
    rw [frameRep, cbasis_ne_zero_iff] at this
    rw [this]
  · have key := fun x => ne_zero_iff_of_smul ⟨i, (cbasis_ne_zero_iff i i).mpr rfl⟩ h x
    simp only [frameRep, cbasis_ne_zero_iff, pv_ne_zero_iff hlm'.ne (hP _ u'.2)] at key
    exact absurd (((key l').mpr (Or.inl rfl)).trans ((key m').mpr (Or.inr rfl)).symm) hlm'.ne
  · have key := fun x => ne_zero_iff_of_smul
      ⟨l, (pv_ne_zero_iff hlm.ne (hP _ u.2) l).mpr (Or.inl rfl)⟩ h x
    simp only [frameRep, cbasis_ne_zero_iff, pv_ne_zero_iff hlm.ne (hP _ u.2)] at key
    exact absurd (((key l).mp (Or.inl rfl)).trans ((key m).mp (Or.inr rfl)).symm) hlm.ne
  · have key := fun x => ne_zero_iff_of_smul
      ⟨l, (pv_ne_zero_iff hlm.ne (hP _ u.2) l).mpr (Or.inl rfl)⟩ h x
    simp only [frameRep, pv_ne_zero_iff hlm.ne (hP _ u.2),
      pv_ne_zero_iff hlm'.ne (hP _ u'.2)] at key
    have h1 := (key l).mp (Or.inl rfl)
    have h2 := (key m).mp (Or.inr rfl)
    have h3 := (key l').mpr (Or.inl rfl)
    simp only at hlm hlm'
    have hl : l = l' := by
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · subst h1; subst h2; exact absurd hlm hlm'.le.not_gt
        · exact absurd (h1.trans h2.symm) hlm.ne
    subst hl
    have hm : m = m' := h2.resolve_left hlm.ne'
    subst hm
    have h4 := congrFun h l
    simp only [frameRep, pv_self hlm.ne] at h4
    have hq := eq_one_of_mul_eq isq_ne_zero h4
    subst hq
    have h5 := congrFun h m
    simp only [frameRep, pv_right hlm.ne, one_mul] at h5
    rw [Subtype.ext (mul_left_cancel₀ isq_ne_zero h5)]

/-- Every vector `eᵢ` or `(eₗ + u eₘ)/√2` is a multiple of a representative. -/
theorem exists_frameRep_pv {P : Set ℍ} (hP : ∀ u ∈ P, normSq u = 1) (hPs : ∀ u ∈ P, star u ∈ P)
    {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (hu : u ∈ P) :
    ∃ i, ∃ q : ℍ, q ≠ 0 ∧ pv l m u = fun j => q * frameRep k P i j := by
  rcases lt_or_gt_of_ne hlm with h | h
  · exact ⟨.inr (⟨(l, m), h⟩, ⟨u, hu⟩), 1, one_ne_zero, by simp [frameRep]⟩
  · refine ⟨.inr (⟨(m, l), h⟩, ⟨star u, hPs u hu⟩), u, fun h0 => ?_, pv_comm u (hP u hu)⟩
    have := hP u hu
    rw [h0, _root_.map_zero] at this; exact zero_ne_one this

end Frame

/-- Representatives of the lines of `S₃`. -/
noncomputable def s3LineRep : (Fin 4 ⊕ ({p : Fin 4 × Fin 4 // p.1 < p.2} × phQ8)) ⊕
    (phQ8 × phQ8 × phC2) → Fin 4 → ℍ
  | .inl i => frameRep 4 phQ8 i
  | .inr (a, b, c) => dv ![1, a, b, (c : ℍ) * star ((a : ℍ) * b)]

theorem star_mem_phQ8' {u : ℍ} (hu : u ∈ phQ8) : star u ∈ phQ8 := isPhaseGroup_phQ8.star_mem _ hu

theorem mul_mem_phQ8' {u v : ℍ} (hu : u ∈ phQ8) (hv : v ∈ phQ8) : u * v ∈ phQ8 :=
  isPhaseGroup_phQ8.mul_mem _ hu _ hv

theorem phC2_subset_phQ8 {u : ℍ} (hu : u ∈ phC2) : u ∈ phQ8 := by
  rcases hu with rfl | rfl <;> simp [phQ8]

/-- The vectors `s3LineRep` represent the lines of `S₃`, each once. -/
theorem isRepSystem_s3LineRep : IsRepSystem s3LineRep s3Set := by
  have hdv : ∀ β : Fin 4 → ℍ, (∀ i, β i ≠ 0) → ∀ i, dv β i ≠ 0 := fun β h i =>
    mul_ne_zero half_ne_zero_q (h i)
  have hβ : ∀ a b : phQ8, ∀ c : phC2, ∀ i,
      (![1, (a : ℍ), b, (c : ℍ) * star ((a : ℍ) * b)] : Fin 4 → ℍ) i ∈ phQ8 := by
    intro a b c i
    fin_cases i
    · simp [phQ8]
    · exact a.2
    · exact b.2
    · exact mul_mem_phQ8' (phC2_subset_phQ8 c.2) (star_mem_phQ8' (mul_mem_phQ8' a.2 b.2))
  have hzero : ∀ i, ∃ l, frameRep 4 phQ8 i l = 0 := by
    rintro (i | ⟨⟨⟨l, m⟩, hlm⟩, u⟩)
    · obtain ⟨j, hj⟩ := _root_.exists_ne i
      exact ⟨j, by simp [frameRep, cbasis, hj]⟩
    · obtain ⟨j, h1, h2⟩ : ∃ j : Fin 4, j ≠ l ∧ j ≠ m := by
        revert l m; decide
      refine ⟨j, ?_⟩
      by_contra h
      rcases (pv_ne_zero_iff hlm.ne (ne_zero_of_mem_phQ8 u.2) j).mp h with h | h
      exacts [h1 h, h2 h]
  have hex : ∀ i, ∃ l, frameRep 4 phQ8 i l ≠ 0 := by
    rintro (i | ⟨⟨⟨l, m⟩, hlm⟩, u⟩)
    · exact ⟨i, (cbasis_ne_zero_iff i i).mpr rfl⟩
    · exact ⟨l, (pv_ne_zero_iff hlm.ne (ne_zero_of_mem_phQ8 u.2) l).mpr (Or.inl rfl)⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ((i | ⟨⟨⟨l, m⟩, hlm⟩, u⟩) | ⟨a, b, c⟩)
    · exact cbasis_mem_s3Set i
    · exact pv_mem_s3Set hlm.ne u.2
    · refine dv_mem_s3Set rfl (hβ a b c) ?_
      change (c : ℍ) * star ((a : ℍ) * b) * a * b ∈ phC2
      rw [mul_assoc, mul_assoc, star_mul_self, normSq_of_mem_phQ8 (mul_mem_phQ8' a.2 b.2),
        Quaternion.coe_one, mul_one]
      exact c.2
  · rintro w ⟨q, hq, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, h0, hβ8, h3, rfl⟩⟩
    all_goals have hq0 : q ≠ 0 := fun h => by simp [h] at hq
    · exact ⟨.inl (.inl i), q, hq0, rfl⟩
    · obtain ⟨i, r, hr, e⟩ := exists_frameRep_pv (fun _ => normSq_of_mem_phQ8)
        (fun _ => star_mem_phQ8') hlm hu
      exact ⟨.inl i, q * r, mul_ne_zero hq0 hr, by simp only [e, s3LineRep, mul_assoc]⟩
    · refine ⟨.inr (⟨β 1, hβ8 1⟩, ⟨β 2, hβ8 2⟩, ⟨_, h3⟩), q, hq0, ?_⟩
      have e : β = ![1, β 1, β 2, β 3 * β 1 * β 2 * star (β 1 * β 2)] := by
        funext i
        fin_cases i
        · exact h0
        · rfl
        · rfl
        · change β 3 = β 3 * β 1 * β 2 * star (β 1 * β 2)
          rw [mul_assoc (β 3), mul_assoc, self_mul_star,
            normSq_of_mem_phQ8 (mul_mem_phQ8' (hβ8 1) (hβ8 2)), Quaternion.coe_one, mul_one]
      funext j
      simp only [s3LineRep]
      rw [← e]
  · rintro (i | ⟨a, b, c⟩) (j | ⟨a', b', c'⟩) q h
    · rw [frameRep_inj (fun _ => ne_zero_of_mem_phQ8) h]
    · obtain ⟨l, hl⟩ := hzero i
      exact absurd hl ((ne_zero_iff_of_smul (hex i) h l).mpr
        (hdv _ (fun i => ne_zero_of_mem_phQ8 (hβ a' b' c' i)) l))
    · obtain ⟨l, hl⟩ := hzero j
      have hall := hdv _ (fun i => ne_zero_of_mem_phQ8 (hβ a b c i))
      exact absurd hl ((ne_zero_iff_of_smul ⟨0, hall 0⟩ h l).mp (hall l))
    · have h0 := congrFun h 0
      simp only [s3LineRep, dv, Matrix.cons_val_zero] at h0
      have hq := eq_one_of_mul_eq (mul_ne_zero half_ne_zero_q one_ne_zero) h0
      subst hq
      have key := fun l => congrFun h l
      simp only [s3LineRep, dv, one_mul] at key
      have ea : a = a' := Subtype.ext (mul_left_cancel₀ half_ne_zero_q (key 1))
      have eb : b = b' := Subtype.ext (mul_left_cancel₀ half_ne_zero_q (key 2))
      subst ea; subst eb
      have ec : (c : ℍ) * star ((a : ℍ) * b) = c' * star ((a : ℍ) * b) :=
        mul_left_cancel₀ half_ne_zero_q (key 3)
      rw [Subtype.ext (mul_right_cancel₀
        (ne_zero_of_mem_phQ8 (star_mem_phQ8' (mul_mem_phQ8' a.2 b.2))) ec)]

/-! ### The system `Q` -/

/-- The vector with the coordinates `1/2, u/2` and, in the position `p`, `v y₀ ū`. -/
noncomputable def triVec (p : Fin 3) (u v : ℍ) : Fin 3 → ℍ :=
  ![![v * qy * star u, ((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * u],
    ![((1 / 2 : ℝ) : ℍ), v * qy * star u, ((1 / 2 : ℝ) : ℍ) * u],
    ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * u, v * qy * star u]] p

/-- Representatives of the lines of `Q`. -/
noncomputable def qLineRep : (Fin 3 ⊕ ({p : Fin 3 × Fin 3 // p.1 < p.2} × phC4)) ⊕
    (Fin 3 × phC4 × phC4) → Fin 3 → ℍ
  | .inl i => frameRep 3 phC4 i
  | .inr (p, u, v) => triVec p u v

theorem normSq_triVec (p : Fin 3) {u v : ℍ} (hu : u ∈ phC4) (hv : v ∈ phC4) (l : Fin 3) :
    normSq (triVec p u v l) = if l = p then 1 / 2 else 1 / 4 := by
  have h1 := isPhaseGroup_phC4.normSq_eq _ hu
  have h2 := isPhaseGroup_phC4.normSq_eq _ hv
  have h3 := normSq_half
  unfold triVec
  generalize ((1 / 2 : ℝ) : ℍ) = c at h3 ⊢
  fin_cases p <;> fin_cases l <;> simp [h1, h2, h3, normSq_qy, normSq_star]

theorem triVec_ne_zero (p : Fin 3) {u v : ℍ} (hu : u ∈ phC4) (hv : v ∈ phC4) (l : Fin 3) :
    triVec p u v l ≠ 0 := fun h => by
  have := normSq_triVec p hu hv l
  rw [h, _root_.map_zero] at this
  split_ifs at this <;> norm_num at this

theorem sum_normSq_triVec (p : Fin 3) {u v : ℍ} (hu : u ∈ phC4) (hv : v ∈ phC4) :
    ∑ l, normSq (triVec p u v l) = 1 := by
  simp only [normSq_triVec p hu hv, Fin.sum_univ_three]
  fin_cases p <;> norm_num

/-- The vectors `triVec p u v` span different lines. -/
theorem triVec_inj {p p' : Fin 3} {u v u' v' : ℍ} (hu : u ∈ phC4) (hv : v ∈ phC4)
    (hu' : u' ∈ phC4) (hv' : v' ∈ phC4) {q : ℍ}
    (h : triVec p u v = fun l => q * triVec p' u' v' l) : p = p' ∧ u = u' ∧ v = v' := by
  have hq := normSq_eq_one_of_smul (sum_normSq_triVec p hu hv) (sum_normSq_triVec p' hu' hv') h
  have hp : p = p' := by
    have h1 := congrArg normSq (congrFun h p)
    rw [map_mul, hq, one_mul, normSq_triVec p hu hv, normSq_triVec p' hu' hv',
        ite_eq_left rfl] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1; norm_num at h1
  subst hp
  have key : ∀ {x y : ℍ}, x ≠ 0 → x = q * x → q = 1 := eq_one_of_mul_eq
  have hqy : qy ≠ 0 := fun h => by
    have := normSq_qy
    rw [h, _root_.map_zero] at this; norm_num at this
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have fin : ∀ {x : ℍ}, v * qy * star x = v' * qy * star x → x ∈ phC4 → v = v' :=
    fun e hx => mul_right_cancel₀ hqy (mul_right_cancel₀
      (star_ne_zero.mpr (ne_zero_of_mem_phC4 hx)) e)
  fin_cases p <;> simp only [triVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  · obtain rfl := eq_one_of_mul_eq half_ne_zero_q h1
    rw [one_mul] at h0 h2
    obtain rfl := mul_left_cancel₀ half_ne_zero_q h2
    exact ⟨rfl, rfl, fin h0 hu⟩
  · obtain rfl := eq_one_of_mul_eq half_ne_zero_q h0
    rw [one_mul] at h1 h2
    obtain rfl := mul_left_cancel₀ half_ne_zero_q h2
    exact ⟨rfl, rfl, fin h1 hu⟩
  · obtain rfl := eq_one_of_mul_eq half_ne_zero_q h0
    rw [one_mul] at h1 h2
    obtain rfl := mul_left_cancel₀ half_ne_zero_q h1
    exact ⟨rfl, rfl, fin h2 hu⟩

/-- Interchanging the coordinates `1/2` and `u/2`. -/
theorem exists_triVec_swap {u v : ℍ} (hu : u ∈ phC4) (hv : v ∈ phC4) :
    ∃ v' ∈ phC4, u * (((1 / 2 : ℝ) : ℍ) * star u) = ((1 / 2 : ℝ) : ℍ) ∧
      u * ((1 / 2 : ℝ) : ℍ) = ((1 / 2 : ℝ) : ℍ) * u ∧
      u * (v' * qy * star (star u)) = v * qy * star u := by
  have h1 : u * star u = 1 := by
    rw [self_mul_star, isPhaseGroup_phC4.normSq_eq _ hu, Quaternion.coe_one]
  have h1' : star u * u = 1 := by
    rw [star_mul_self, isPhaseGroup_phC4.normSq_eq _ hu, Quaternion.coe_one]
  have hs := isPhaseGroup_phC4.star_mem _ hu
  have h2 : u * ((1 / 2 : ℝ) : ℍ) = ((1 / 2 : ℝ) : ℍ) * u := (Quaternion.coe_commutes _ _).symm
  have h3 : u * (((1 / 2 : ℝ) : ℍ) * star u) = ((1 / 2 : ℝ) : ℍ) := by
    rw [← mul_assoc, h2, mul_assoc, h1, mul_one]
  rcases isPhaseGroup_phC4.sq _ hu with h | h
  · have hsu : star u = u := by
      calc star u = star u * (u * u) := by rw [h, mul_one]
        _ = u := by rw [← mul_assoc, h1', one_mul]
    refine ⟨star u * v, isPhaseGroup_phC4.mul_mem _ hs _ hv, h3, h2, ?_⟩
    rw [star_star]; simp only [← mul_assoc]; rw [h1, one_mul, hsu]
  · have hsu : star u = -u := by
      calc star u = -(star u * (u * u)) := by rw [h]; simp
        _ = -u := by rw [← mul_assoc, h1', one_mul]
    refine ⟨-1 * (star u * v), isPhaseGroup_phC4.mul_mem _ isPhaseGroup_phC4.neg_one_mem _
      (isPhaseGroup_phC4.mul_mem _ hs _ hv), h3, h2, ?_⟩
    have : u * (-1 * (star u * v) * qy * star (star u)) = -((u * star u) * v * qy * u) := by
      rw [star_star]; noncomm_ring
    rw [this, h1, one_mul]
    rw [hsu, mul_neg]

theorem triVec_mem_qSet (p : Fin 3) {u v : ℍ} (hu : u ∈ phC4) (hv : v ∈ phC4) :
    triVec p u v ∈ qSet := by
  refine ⟨1, normSq.map_one, Or.inr (Or.inr ⟨![(finRotate 3)⁻¹, Equiv.swap 1 2, 1] p, u, hu, v, hv,
    funext fun l => ?_⟩)⟩
  rw [one_mul]
  fin_cases p <;> fin_cases l <;> rfl

/-- The vectors `qLineRep` represent the lines of `Q`, each once. -/
theorem isRepSystem_qLineRep : IsRepSystem qLineRep qSet := by
  have hzero : ∀ i, ∃ l, frameRep 3 phC4 i l = 0 := by
    rintro (i | ⟨⟨⟨l, m⟩, hlm⟩, u⟩)
    · obtain ⟨j, hj⟩ := _root_.exists_ne i
      exact ⟨j, by simp [frameRep, cbasis, hj]⟩
    · obtain ⟨j, h1, h2⟩ : ∃ j : Fin 3, j ≠ l ∧ j ≠ m := by
        revert l m; decide
      refine ⟨j, ?_⟩
      by_contra h
      rcases (pv_ne_zero_iff hlm.ne (ne_zero_of_mem_phC4 u.2) j).mp h with h | h
      exacts [h1 h, h2 h]
  have hex : ∀ i, ∃ l, frameRep 3 phC4 i l ≠ 0 := by
    rintro (i | ⟨⟨⟨l, m⟩, hlm⟩, u⟩)
    · exact ⟨i, (cbasis_ne_zero_iff i i).mpr rfl⟩
    · exact ⟨l, (pv_ne_zero_iff hlm.ne (ne_zero_of_mem_phC4 u.2) l).mpr (Or.inl rfl)⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ((i | ⟨⟨⟨l, m⟩, hlm⟩, u⟩) | ⟨p, u, v⟩)
    · exact ⟨1, normSq.map_one, Or.inl ⟨i, by simp [qLineRep, frameRep]⟩⟩
    · exact ⟨1, normSq.map_one, Or.inr (Or.inl ⟨l, m, u, hlm.ne, u.2, by simp [qLineRep,
          frameRep]⟩)⟩
    · exact triVec_mem_qSet p u.2 v.2
  · rintro w ⟨q, hq, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨σ, u, hu, v, hv, rfl⟩⟩
    all_goals have hq0 : q ≠ 0 := fun h => by simp [h] at hq
    · exact ⟨.inl (.inl i), q, hq0, rfl⟩
    · obtain ⟨i, r, hr, e⟩ := exists_frameRep_pv isPhaseGroup_phC4.normSq_eq
        isPhaseGroup_phC4.star_mem hlm hu
      exact ⟨.inl i, q * r, mul_ne_zero hq0 hr, by simp only [e, qLineRep, mul_assoc]⟩
    · obtain ⟨v', hv', e1, e2, e3⟩ := exists_triVec_swap hu hv
      have hs := isPhaseGroup_phC4.star_mem _ hu
      have hσ : (∃ p, σ = ![(finRotate 3)⁻¹, Equiv.swap 1 2, 1] p) ∨
          ∃ p, σ = Equiv.swap 0 1 * ![(finRotate 3)⁻¹, Equiv.swap 1 2, 1] p := by
        revert σ; decide
      rcases hσ with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · refine ⟨.inr (p, ⟨u, hu⟩, ⟨v, hv⟩), q, hq0, funext fun l => ?_⟩
        fin_cases p <;> fin_cases l <;> rfl
      · refine ⟨.inr (p, ⟨star u, hs⟩, ⟨v', hv'⟩), q * u,
          mul_ne_zero hq0 (ne_zero_of_mem_phC4 hu), funext fun l => ?_⟩
        change q * _ = q * u * _
        rw [mul_assoc q u]
        congr 1
        fin_cases p <;> fin_cases l
        all_goals first | exact e1.symm | exact e2.symm | exact e3.symm
  · rintro (i | ⟨p, u, v⟩) (j | ⟨p', u', v'⟩) q h
    · rw [frameRep_inj (fun _ => ne_zero_of_mem_phC4) h]
    · obtain ⟨l, hl⟩ := hzero i
      exact absurd hl ((ne_zero_iff_of_smul (hex i) h l).mpr (triVec_ne_zero p' u'.2 v'.2 l))
    · obtain ⟨l, hl⟩ := hzero j
      exact absurd hl ((ne_zero_iff_of_smul ⟨0, triVec_ne_zero p u.2 v.2 0⟩ h l).mp
        (triVec_ne_zero p u.2 v.2 l))
    · obtain ⟨rfl, hu, hv⟩ := triVec_inj u.2 v.2 u'.2 v'.2 h
      rw [Subtype.ext hu, Subtype.ext hv]

/-! ### The system `U` -/

/-- The sign change of the class `(l, t)` with the signs `s`. -/
noncomputable def uSignRep (l t : Fin 4) (s : Fin 3 → Bool) : Fin 4 → ℍ :=
  l.insertNth (0 : ℍ) fun i => usign (s i) * uD l t (l.succAbove i)

theorem uSignRep_self (l t : Fin 4) (s : Fin 3 → Bool) : uSignRep l t s l = 0 := by
  simp [uSignRep]

theorem uSignRep_succAbove (l t : Fin 4) (s : Fin 3 → Bool) (i : Fin 3) :
    uSignRep l t s (l.succAbove i) = usign (s i) * uD l t (l.succAbove i) := by
  simp [uSignRep]

theorem uD_ne_zero (l t : Fin 4) (i : Fin 3) : uD l t (l.succAbove i) ≠ 0 := fun h => by
  have := uD_normSq l t _ (Fin.succAbove_ne l i)
  rw [h, _root_.map_zero] at this; norm_num at this

theorem uSignRep_ne_zero (l t : Fin 4) (s : Fin 3 → Bool) (i : Fin 3) :
    uSignRep l t s (l.succAbove i) ≠ 0 := by
  rw [uSignRep_succAbove]; exact mul_ne_zero (usign_ne_zero _) (uD_ne_zero _ _ _)

theorem isUChange_uSignRep (l t : Fin 4) (s : Fin 3 → Bool) : IsUChange l t (uSignRep l t s) := by
  intro i
  refine Fin.succAboveCases l ?_ (fun i => ?_) i
  · exact Or.inl (by rw [uSignRep_self, uD_zero])
  · rw [uSignRep_succAbove]
    rcases usign_eq_or (s i) with h | h <;> rw [h] <;> simp

/-- Every sign change of the class `(l, t)` is one of the vectors `uSignRep l t s`. -/
theorem exists_uSignRep_of_isUChange {l t : Fin 4} {z : Fin 4 → ℍ} (hz : IsUChange l t z) :
    ∃ s, z = uSignRep l t s := by
  classical
  refine ⟨fun i => decide (z (l.succAbove i) = uD l t (l.succAbove i)), funext fun i => ?_⟩
  refine Fin.succAboveCases l ?_ (fun i => ?_) i
  · rw [uSignRep_self]
    rcases hz l with h | h <;> rw [h, uD_zero]
    exact neg_zero
  · rw [uSignRep_succAbove]
    by_cases h : z (l.succAbove i) = uD l t (l.succAbove i)
    · simp [h, usign]
    · simp [usign, (hz _).resolve_left h]

theorem uD_injective (l : Fin 4) {t t' : Fin 4}
    (h : uD l t (l.succAbove 0) = uD l t' (l.succAbove 0) ∨
      uD l t (l.succAbove 0) = -uD l t' (l.succAbove 0)) : t = t' := by
  revert h
  fin_cases l <;> fin_cases t <;> fin_cases t' <;>
    simp [uD, Fin.succAbove] <;> norm_num

/-- The vectors `uSignRep l t s` are distinct. -/
theorem uSignRep_inj {l t l' t' : Fin 4} {s s' : Fin 3 → Bool} (h
    : uSignRep l t s = uSignRep l' t' s') :
    l = l' ∧ t = t' ∧ s = s' := by
  have hl : l = l' := by
    by_contra hne
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have h1 := uSignRep_ne_zero l t s i
    rw [hi, h, uSignRep_self] at h1
    exact h1 rfl
  subst hl
  have h1 := fun i => congrFun h (l.succAbove i)
  simp only [uSignRep_succAbove] at h1
  have ht : t = t' := by
    refine uD_injective l ?_
    have h2 := h1 0
    rcases usign_eq_or (s 0) with e | e <;> rcases usign_eq_or (s' 0) with e' | e' <;>
      rw [e, e'] at h2
    · exact Or.inl (by simpa using h2)
    · exact Or.inr (by simpa using h2)
    · exact Or.inr (by rw [← neg_eq_iff_eq_neg]; simpa using h2)
    · exact Or.inl (by simpa using h2)
  subst ht
  exact ⟨rfl, rfl, funext fun i => usign_mul_inj (uD_ne_zero l t i) (h1 i)⟩

/-- Representatives of the lines of `U`. -/
noncomputable def uLineRep : (Fin 5 ⊕ (Fin 4 × (Fin 3 → Bool))) ⊕ (Fin 4 × Fin 4 × (Fin 3 → Bool)) →
    Fin 5 → ℍ
  | .inl (.inl i) => cbasis i
  | .inl (.inr (t, s)) => ext5 (sRep t s) 0
  | .inr (l, t, s) => ext5 (uSignRep l t s) half

theorem sRep_ne_zero (t : Fin 4) (s : Fin 3 → Bool) (i : Fin 4) : sRep t s i ≠ 0 := fun h => by
  rcases isSChange_sRep t s i with e | e <;> rw [e] at h
  · exact sType_ne_zero _ _ h
  · exact sType_ne_zero _ _ (neg_eq_zero.mp h)

/-- The vectors `uLineRep` represent the lines of `U`, each once. -/
theorem isRepSystem_uLineRep : IsRepSystem uLineRep uSet := by
  have hc : ∀ i : Fin 5, cbasis i i ≠ 0 := fun i => (cbasis_ne_zero_iff i i).mpr rfl
  have hhalf : half ≠ 0 := half_ne_zero_q
  refine ⟨?_, ?_, ?_⟩
  · rintro ((i | ⟨t, s⟩) | ⟨l, t, s⟩)
    · exact cbasis_mem_uSet i
    · exact ext5_mem_uSet (isSChange_sRep t s)
    · exact ext5_half_mem_uSet (isUChange_uSignRep l t s)
  · rintro w ⟨q, hq, ⟨i, rfl⟩ | ⟨t, z, hz, rfl⟩ | ⟨l, t, z, hz, rfl⟩⟩
    all_goals have hq0 : q ≠ 0 := fun h => by simp [h] at hq
    · exact ⟨.inl (.inl i), q, hq0, rfl⟩
    · obtain ⟨s, rfl | rfl⟩ := exists_sRep_of_isSChange hz
      · exact ⟨.inl (.inr (t, s)), q, hq0, rfl⟩
      · refine ⟨.inl (.inr (t, s)), -q, neg_ne_zero.mpr hq0, funext fun j => ?_⟩
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [uLineRep, ext5_last, mul_zero]
        · simp [uLineRep]
    · obtain ⟨s, rfl⟩ := exists_uSignRep_of_isUChange hz
      exact ⟨.inr (l, t, s), q, hq0, rfl⟩
  · have one : ∀ (i : Fin 5) (z : Fin 4 → ℍ) (x q : ℍ), (∃ a b, a ≠ b ∧ z a ≠ 0 ∧ z b ≠ 0) →
        (∀ a, cbasis i a ≠ 0 ↔ ext5 z x a ≠ 0) → False := by
      rintro i z x q ⟨a, b, hab, ha, hb⟩ key
      have h1 := (key a.castSucc).mpr (by rwa [ext5_castSucc])
      have h2 := (key b.castSucc).mpr (by rwa [ext5_castSucc])
      rw [cbasis_ne_zero_iff] at h1 h2
      exact hab (Fin.castSucc_injective _ (h1.trans h2.symm))
    have hS : ∀ t s, ∃ a b, a ≠ b ∧ sRep t s a ≠ 0 ∧ sRep t s b ≠ 0 := fun t s =>
      ⟨0, 1, by decide, sRep_ne_zero _ _ _, sRep_ne_zero _ _ _⟩
    have hD : ∀ l t s, ∃ a b, a ≠ b ∧ uSignRep l t s a ≠ 0 ∧ uSignRep l t s b ≠ 0 := fun l t s =>
      ⟨_, _, fun h => absurd (Fin.succAbove_right_injective h) (by decide : (0 : Fin 3) ≠ 1),
        uSignRep_ne_zero l t s 0, uSignRep_ne_zero l t s 1⟩
    rintro ((i | ⟨t, s⟩) | ⟨l, t, s⟩) ((j | ⟨t', s'⟩) | ⟨l', t', s'⟩) q h
    · have := (ne_zero_iff_of_smul ⟨i, hc i⟩ h i).mp (hc i)
      rw [uLineRep, cbasis_ne_zero_iff] at this
      rw [this]
    · exact (one i _ _ q (hS t' s') (ne_zero_iff_of_smul ⟨i, hc i⟩ h)).elim
    · exact (one i _ _ q (hD l' t' s') (ne_zero_iff_of_smul ⟨i, hc i⟩ h)).elim
    · exact (one j _ _ q (hS t s) fun a => (ne_zero_iff_of_smul
        ⟨Fin.castSucc 0, by rw [uLineRep, ext5_castSucc]; exact sRep_ne_zero _ _ _⟩ h a).symm).elim
    · obtain ⟨rfl, rfl⟩ := sRep_inj (t := t) (t' := t') (s := s) (s' := s') (q := q)
        (funext fun a => by
          have := congrFun h a.castSucc
          simpa only [uLineRep, ext5_castSucc] using this)
      rfl
    · have := (ne_zero_iff_of_smul
        ⟨Fin.castSucc 0, by rw [uLineRep, ext5_castSucc]; exact sRep_ne_zero _ _ _⟩ h
            (Fin.last 4)).mpr
        (by rw [uLineRep, ext5_last]; exact hhalf)
      rw [uLineRep, ext5_last] at this
      exact absurd rfl this
    · exact (one j _ _ q (hD l t s) fun a => (ne_zero_iff_of_smul
        ⟨Fin.last 4, by rw [uLineRep, ext5_last]; exact hhalf⟩ h a).symm).elim
    · have := (ne_zero_iff_of_smul
        ⟨Fin.last 4, by rw [uLineRep, ext5_last]; exact hhalf⟩ h (Fin.last 4)).mp
        (by rw [uLineRep, ext5_last]; exact hhalf)
      rw [uLineRep, ext5_last] at this
      exact absurd rfl this
    · have h0 := congrFun h (Fin.last 4)
      simp only [uLineRep, ext5_last] at h0
      obtain rfl := eq_one_of_mul_eq hhalf h0
      obtain ⟨rfl, rfl, rfl⟩ := uSignRep_inj (funext fun a => by
        have := congrFun h a.castSucc
        simpa only [uLineRep, ext5_castSucc, one_mul] using this)
      rfl

/-! ### The numbers -/

theorem natCard_lt_pairs {k : ℕ} : Nat.card {p : Fin k × Fin k // p.1 < p.2} =
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} := Nat.card_eq_fintype_card

/-- The system `S₁` has `36` root lines. -/
theorem natCard_s1LineRep : Nat.card (Fin 4 ⊕ (Fin 4 × (Fin 3 → Bool))) = 36 := by
  rw [Nat.card_eq_fintype_card]; rfl

instance : Finite phQ8 := Nat.finite_of_card_ne_zero (by rw [natCard_phQ8]; norm_num)
instance : Finite phC4 := Nat.finite_of_card_ne_zero (by rw [natCard_phC4]; norm_num)
instance : Finite phC2 := Nat.finite_of_card_ne_zero (by rw [natCard_phC2]; norm_num)

/-- The system `S₃` has `180` root lines. -/
theorem natCard_s3LineRep : Nat.card ((Fin 4 ⊕ ({p : Fin 4 × Fin 4 // p.1 < p.2} × phQ8)) ⊕
    (phQ8 × phQ8 × phC2)) = 180 := by
  simp only [Nat.card_sum, Nat.card_prod, natCard_phQ8, natCard_phC2, Nat.card_fin]
  rw [natCard_lt_pairs, show Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2} = 6 from rfl]

/-- The system `Q` has `63` root lines. -/
theorem natCard_qLineRep : Nat.card ((Fin 3 ⊕ ({p : Fin 3 × Fin 3 // p.1 < p.2} × phC4)) ⊕
    (Fin 3 × phC4 × phC4)) = 63 := by
  simp only [Nat.card_sum, Nat.card_prod, natCard_phC4, Nat.card_fin]
  rw [natCard_lt_pairs, show Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3 from rfl]

/-- The system `U` has `165` root lines. -/
theorem natCard_uLineRep : Nat.card ((Fin 5 ⊕ (Fin 4 × (Fin 3 → Bool))) ⊕
    (Fin 4 × Fin 4 × (Fin 3 → Bool))) = 165 := by
  rw [Nat.card_eq_fintype_card]; rfl

end SymplecticReflectionGroup
