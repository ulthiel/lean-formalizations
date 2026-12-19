/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoLines
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoU

/-!
# The number of root lines in Cohen's Table II: rank at least three

To count the lines `xℍ` of a root system, we give a list of representatives `f i` and show that
every line of the system is the line of some `f i`, that every `f i` spans a line of the system,
and that different indices give different lines. For the last point two invariants of a line
suffice: the set of coordinates that vanish, and, if two vectors of a line agree in a nonzero
coordinate, they are equal.

This checks the column "lines" of Cohen's table (`CohenTableTwoLines`) for `Q`, `S₁`, `S₂`, `S₃`
and `U`. The counts are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/
@[expose] public section

open Module Equiv Quaternion Matrix

namespace SymplecticReflectionGroup

variable {n : ℕ}

/-! ### General tools -/

theorem qline_rmul (x : Fin n → ℍ) {t : ℍ} (ht : t ≠ 0) : qline (fun i => x i * t) = qline x := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨t * s, by funext i; simp [mul_assoc]⟩
  · rintro ⟨s, rfl⟩; exact ⟨t⁻¹ * s, by funext i; simp [mul_assoc, mul_inv_cancel_left₀ ht]⟩

theorem exists_rmul_of_qline_eq {x y : Fin n → ℍ} (h : qline x = qline y) :
    ∃ t, y = fun i => x i * t := by
  have : y ∈ qline x := h ▸ ⟨1, by simp⟩
  obtain ⟨t, rfl⟩ := this
  exact ⟨t, rfl⟩

/-- The coordinates that vanish depend only on the line. -/
theorem eq_zero_iff_of_qline_eq {x y : Fin n → ℍ} (h : qline x = qline y) (hy : y ≠ 0) (l : Fin n) :
    x l = 0 ↔ y l = 0 := by
  obtain ⟨t, rfl⟩ := exists_rmul_of_qline_eq h
  have ht : t ≠ 0 := by rintro rfl; exact hy (by funext i; simp)
  simp [ht]

/-- Two vectors of a line that agree in a nonzero coordinate are equal. -/
theorem eq_of_qline_eq {x y : Fin n → ℍ} (h : qline x = qline y) {k : Fin n} (hk : x k = y k)
    (h0 : x k ≠ 0) : x = y := by
  obtain ⟨t, rfl⟩ := exists_rmul_of_qline_eq h
  have h1 : x k * (t - 1) = 0 := by rw [mul_sub, mul_one]; exact sub_eq_zero.mpr hk.symm
  have ht : t = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h0)
  subst ht
  funext i; simp

/-- **Counting lines by representatives.** -/
theorem ncard_qline_eq_card {ι : Type*} [Fintype ι] {P : Set (Fin n → ℍ)} (f : ι → Fin n → ℍ)
    (hcov : ∀ x ∈ P, ∃ i, qline x = qline (f i)) (hmem : ∀ i, ∃ x ∈ P, qline x = qline (f i))
    (hinj : ∀ i j, qline (f i) = qline (f j) → i = j) : (qline '' P).ncard = Fintype.card ι := by
  have e : qline '' P = Set.range fun i => qline (f i) := by
    ext L
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hcov x hx
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx, e⟩ := hmem i
      exact ⟨x, hx, e⟩
  rw [e, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

/-! ### Signs -/

/-- A sign `±1` as a quaternion. -/
noncomputable def qsg (b : Bool) : ℍ := ((sgn b : ℝ) : ℍ)

@[simp] theorem qsg_true : qsg true = 1 := by simp [qsg, sgn]
@[simp] theorem qsg_false : qsg false = -1 := by simp [qsg, sgn]

theorem qsg_mul_qsg (a b : Bool) : qsg a * qsg b = qsg (a == b) := by
  cases a <;> cases b <;> simp

theorem qsg_comm (b : Bool) (x : ℍ) : qsg b * x = x * qsg b := Quaternion.coe_commutes _ x

theorem qsg_injective : Function.Injective qsg := by
  intro a b h
  have := congrArg (fun z : ℍ => z.re) h
  cases a <;> cases b <;> norm_num [qsg, sgn] at this <;> rfl

theorem qsg_ne_zero (b : Bool) : qsg b ≠ 0 := by cases b <;> simp

theorem qsg_mem_phC2 (b : Bool) : qsg b ∈ phC2 := by cases b <;> simp [phC2]

theorem exists_qsg {e : ℍ} (he : e ∈ phC2) : ∃ b, e = qsg b := by
  rcases he with rfl | rfl
  · exact ⟨true, by simp⟩
  · exact ⟨false, by simp⟩

/-! ### The vectors `(eₛ + u eₜ)/√2` -/

theorem coe_ne_zero' {r : ℝ} (hr : r ≠ 0) : (r : ℍ) ≠ 0 := fun h =>
  hr (Quaternion.coe_injective (h.trans Quaternion.coe_zero.symm))

theorem isq_ne_zero : isq ≠ 0 := coe_ne_zero' sqrt2_inv_pos.ne'

theorem pv_apply_of_ne {s t l : Fin n} (hs : l ≠ s) (ht : l ≠ t) (u : ℍ) : pv s t u l = 0 := by
  simp [pv, cbasis, hs, ht]

theorem pv_apply_left {s t : Fin n} (hst : s ≠ t) (u : ℍ) : pv s t u s = isq := by
  simp [pv, cbasis, hst]

theorem pv_apply_right {s t : Fin n} (hst : s ≠ t) (u : ℍ) : pv s t u t = isq * u := by
  simp [pv, cbasis, hst.symm]

theorem pv_eq_zero_iff {s t l : Fin n} (hst : s ≠ t) {u : ℍ} (hu : u ≠ 0) :
    pv s t u l = 0 ↔ l ≠ s ∧ l ≠ t := by
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; rw [pv_apply_left hst] at h; exact isq_ne_zero h
    · subst e; rw [pv_apply_right hst] at h; exact mul_ne_zero isq_ne_zero hu h
  · rintro ⟨h1, h2⟩; exact pv_apply_of_ne h1 h2 u

theorem pv_swap_qsg (s t : Fin n) (b : Bool) : pv s t (qsg b) = fun j => pv t s (qsg b) j * qsg b := by
  funext j
  simp only [pv, add_mul, mul_assoc]
  rw [← qsg_comm b (cbasis s j), ← mul_assoc (qsg b), qsg_mul_qsg, ← qsg_comm b (cbasis t j)]
  simp [add_comm]

theorem qline_pv_swap_qsg (s t : Fin n) (b : Bool) : qline (pv s t (qsg b)) = qline (pv t s (qsg b)) := by
  rw [pv_swap_qsg s t b, qline_rmul _ (qsg_ne_zero b)]

/-- The ordered pairs `s < t` of indices. -/
abbrev OPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem opair_eq_of_zero {p q : OPair n}
    (h : ∀ l, (l ≠ p.1.1 ∧ l ≠ p.1.2) ↔ (l ≠ q.1.1 ∧ l ≠ q.1.2)) : p = q := by
  obtain ⟨⟨s, t⟩, hst⟩ := p
  obtain ⟨⟨s', t'⟩, hst'⟩ := q
  simp only at h hst hst'
  have h1 := h s
  have h2 := h t
  have h3 := h s'
  have h4 := h t'
  simp only [ne_eq, not_true_eq_false, false_and, iff_false, false_iff,
    not_and, not_not] at h1 h2 h3 h4
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  rw [Fin.lt_def] at hst hst'
  rw [Fin.ext_iff, Fin.ext_iff]
  by_cases a1 : s = s' <;> by_cases a2 : s = t' <;> by_cases a3 : t = s' <;> by_cases a4 : t = t' <;>
    simp_all [Fin.ext_iff]; omega

/-! ### `S₁` -/

/-- Representatives of the `36` lines of `S₁`: `(eₛ ± eₜ)/√2` for `s < t`, and
`½(1, a σ₀, b σ₁, ab σ₂)` with signs `a, b` and `σ` a permutation of `i, j, k`. -/
noncomputable def s1Rep : (OPair 4 × Bool) ⊕ (Perm (Fin 3) × Bool × Bool) → Fin 4 → ℍ
  | .inl (p, b) => pv p.1.1 p.1.2 (qsg b)
  | .inr (σ, a, b) =>
    dv ![1, qsg a * qijk (σ 0), qsg b * qijk (σ 1), qsg a * qsg b * qijk (σ 2)]

theorem s1Rep_inr_ne_zero (σ : Perm (Fin 3)) (a b : Bool) (l : Fin 4) :
    s1Rep (.inr (σ, a, b)) l ≠ 0 := by
  have hq : ∀ m, qijk m ≠ 0 := fun m => by
    fin_cases m <;> simp [qijk, qI, qJ, qK, Quaternion.ext_iff]
  have h2 : ((2 : ℝ) : ℍ) ≠ 0 := coe_ne_zero' two_ne_zero
  fin_cases l <;> simp [s1Rep, dv, qsg_ne_zero, hq, h2]

theorem qsg_qijk_inj {a a' : Bool} {m m' : Fin 3} (h : qsg a * qijk m = qsg a' * qijk m') :
    a = a' ∧ m = m' := by
  revert h
  cases a <;> cases a' <;> fin_cases m <;> fin_cases m' <;>
    norm_num [qijk, qI, qJ, qK, Quaternion.ext_iff]

theorem perm3_ext {σ τ : Perm (Fin 3)} (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) : σ = τ := by
  revert h0 h1
  revert σ τ
  decide

theorem card_s1Idx : Fintype.card ((OPair 4 × Bool) ⊕ (Perm (Fin 3) × Bool × Bool)) = 36 := by
  rfl

/-- **The root system `S₁` has `36` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenS1 : (qline '' cohenS1).ncard = 36 := by
  have hm : (-1 : ℍ) ≠ 1 := fun h => by
    have := congrArg (fun z : ℍ => z.re) h; norm_num at this
  have hc : isq * (1 - qI) ≠ 0 := mul_ne_zero isq_ne_zero (by
    intro h; have := congrArg (fun z : ℍ => z.re) h; simp [qI] at this)
  have hfree : ∀ s t : Fin 4, ∃ l, l ≠ s ∧ l ≠ t := by decide
  have h12 : ((1 / 2 : ℝ) : ℍ) ≠ 0 := coe_ne_zero' (by norm_num)
  rw [← card_s1Idx]
  refine ncard_qline_eq_card s1Rep ?_ ?_ ?_
  · rintro x (⟨s, t, ε, hst, hε, rfl⟩ | ⟨σ, ε, hε, hprod, rfl⟩)
    · obtain ⟨b, rfl⟩ := exists_qsg hε
      rw [qline_rmul _ hc]
      rcases lt_or_gt_of_ne hst with h | h
      · exact ⟨.inl (⟨(s, t), h⟩, b), rfl⟩
      · exact ⟨.inl (⟨(t, s), h⟩, b), qline_pv_swap_qsg s t b⟩
    · obtain ⟨e0, h0⟩ := exists_qsg (hε 0)
      obtain ⟨e1, h1⟩ := exists_qsg (hε 1)
      obtain ⟨e2, h2⟩ := exists_qsg (hε 2)
      obtain ⟨e3, h3⟩ := exists_qsg (hε 3)
      refine ⟨.inr (σ, e0 == e1, e0 == e2), ?_⟩
      rw [← qline_rmul _ (qsg_ne_zero e0)]
      congr 1
      rw [h0, h1, h2, h3] at hprod ⊢
      revert hprod
      cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> intro hprod <;> norm_num at hprod <;>
        (try exact absurd hprod hm) <;> funext j <;> fin_cases j <;> simp [s1Rep, dv]
  · rintro (⟨⟨⟨s, t⟩, hst⟩, b⟩ | ⟨σ, a, b⟩)
    · exact ⟨_, Or.inl ⟨s, t, qsg b, hst.ne, qsg_mem_phC2 b, rfl⟩, qline_rmul _ hc⟩
    · refine ⟨_, Or.inr ⟨σ, ![1, qsg a, qsg b, qsg a * qsg b], ?_, ?_, rfl⟩, rfl⟩
      · intro i
        fin_cases i
        · simp [phC2]
        · exact qsg_mem_phC2 a
        · exact qsg_mem_phC2 b
        · exact (qsg_mul_qsg a b) ▸ qsg_mem_phC2 _
      · cases a <;> cases b <;> norm_num
  · rintro (⟨p, b⟩ | ⟨σ, a, b⟩) (⟨p', b'⟩ | ⟨σ', a', b'⟩) h
    · have hz := eq_zero_iff_of_qline_eq h
      have hne : s1Rep (.inl (p', b')) ≠ 0 := fun h0 => by
        have := congrFun h0 p'.1.1
        simp only [s1Rep, Pi.zero_apply] at this
        rw [pv_apply_left p'.2.ne] at this
        exact isq_ne_zero this
      have hp : p = p' := opair_eq_of_zero fun l => by
        have := hz hne l
        simp only [s1Rep] at this
        rwa [pv_eq_zero_iff p.2.ne (qsg_ne_zero b), pv_eq_zero_iff p'.2.ne (qsg_ne_zero b')] at this
      subst hp
      have e := eq_of_qline_eq h (k := p.1.1)
        (by simp only [s1Rep]; rw [pv_apply_left p.2.ne, pv_apply_left p.2.ne])
        (by simp only [s1Rep]; rw [pv_apply_left p.2.ne]; exact isq_ne_zero)
      have := congrFun e p.1.2
      simp only [s1Rep] at this
      rw [pv_apply_right p.2.ne, pv_apply_right p.2.ne] at this
      have hb := mul_left_cancel₀ isq_ne_zero this
      rw [qsg_injective hb]
    · exfalso
      obtain ⟨⟨s, t⟩, hst⟩ := p
      obtain ⟨l, hl1, hl2⟩ := hfree s t
      have := (eq_zero_iff_of_qline_eq h (fun h0 => s1Rep_inr_ne_zero σ' a' b' 0
        (congrFun h0 0)) l).mp (pv_apply_of_ne hl1 hl2 _)
      exact s1Rep_inr_ne_zero σ' a' b' l this
    · exfalso
      obtain ⟨⟨s, t⟩, hst⟩ := p'
      obtain ⟨l, hl1, hl2⟩ := hfree s t
      have hne : s1Rep (.inl (⟨(s, t), hst⟩, b')) ≠ 0 := fun h0 => by
        have := congrFun h0 s
        simp only [s1Rep, Pi.zero_apply] at this
        rw [pv_apply_left hst.ne] at this
        exact isq_ne_zero this
      have := (eq_zero_iff_of_qline_eq h hne l).mpr (pv_apply_of_ne hl1 hl2 _)
      exact s1Rep_inr_ne_zero σ a b l this
    · have e := eq_of_qline_eq h (k := 0) (by simp [s1Rep, dv]) (s1Rep_inr_ne_zero σ a b 0)
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      simp only [s1Rep, dv, Matrix.cons_val] at e1 e2
      obtain ⟨ha, hσ0⟩ := qsg_qijk_inj (mul_left_cancel₀ h12 e1)
      obtain ⟨hb, hσ1⟩ := qsg_qijk_inj (mul_left_cancel₀ h12 e2)
      rw [ha, hb, perm3_ext hσ0 hσ1]

/-! ### Families of representatives in `ℍ⁴` -/

theorem qline_ne_of_zero {x y : Fin n → ℍ} {l : Fin n} (hx : x l = 0) (hy : y l ≠ 0) :
    qline x ≠ qline y := fun h =>
  hy ((eq_zero_iff_of_qline_eq h (fun h0 => hy (by rw [h0]; rfl)) l).mp hx)

theorem half_ne_zero' : ((1 / 2 : ℝ) : ℍ) ≠ 0 := coe_ne_zero' (by norm_num)

theorem coe_two_ne_zero' : ((2 : ℝ) : ℍ) ≠ 0 := coe_ne_zero' two_ne_zero

/-- The vector `½(1, x₀, x₁, x₂)`. -/
noncomputable def dRep (x : Fin 3 → ℍ) : Fin 4 → ℍ := dv ![1, x 0, x 1, x 2]

theorem dRep_ne_zero {x : Fin 3 → ℍ} (hx : ∀ m, x m ≠ 0) (l : Fin 4) : dRep x l ≠ 0 := by
  fin_cases l <;> simp [dRep, dv, coe_two_ne_zero', hx]

theorem dRep_inj {x y : Fin 3 → ℍ} (h : qline (dRep x) = qline (dRep y)) : x = y := by
  have e := eq_of_qline_eq h (k := 0) rfl (by simp [dRep, dv, coe_two_ne_zero'])
  funext m
  have := congrFun e m.succ
  fin_cases m <;> exact mul_left_cancel₀ half_ne_zero' this

theorem cbasis_self (s : Fin n) : cbasis s s = 1 := by simp [cbasis]

theorem cbasis_of_ne {s l : Fin n} (h : l ≠ s) : cbasis s l = 0 := by simp [cbasis, h]

theorem cbasis_inj {s s' : Fin n} (h : qline (cbasis s) = qline (cbasis s')) : s = s' := by
  by_contra hne
  exact qline_ne_of_zero (cbasis_of_ne (Ne.symm hne)) (by rw [cbasis_self]; exact one_ne_zero) h

theorem pv_inj {p p' : OPair n} {u u' : ℍ} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : qline (pv p.1.1 p.1.2 u) = qline (pv p'.1.1 p'.1.2 u')) : p = p' ∧ u = u' := by
  have hne : pv p'.1.1 p'.1.2 u' ≠ 0 := fun h0 => by
    have := congrFun h0 p'.1.1
    rw [Pi.zero_apply, pv_apply_left p'.2.ne] at this
    exact isq_ne_zero this
  have hp : p = p' := opair_eq_of_zero fun l => by
    have := eq_zero_iff_of_qline_eq h hne l
    rwa [pv_eq_zero_iff p.2.ne hu, pv_eq_zero_iff p'.2.ne hu'] at this
  subst hp
  refine ⟨rfl, ?_⟩
  have e := eq_of_qline_eq h (k := p.1.1) (by rw [pv_apply_left p.2.ne, pv_apply_left p.2.ne])
    (by rw [pv_apply_left p.2.ne]; exact isq_ne_zero)
  have := congrFun e p.1.2
  rw [pv_apply_right p.2.ne, pv_apply_right p.2.ne] at this
  exact mul_left_cancel₀ isq_ne_zero this

theorem cbasis_ne_pv (s : Fin n) (p : OPair n) {u : ℍ} (hu : u ≠ 0) :
    qline (cbasis s) ≠ qline (pv p.1.1 p.1.2 u) := by
  by_cases hs : p.1.1 = s
  · refine qline_ne_of_zero (l := p.1.2) (cbasis_of_ne ?_) ?_
    · rw [← hs]; exact p.2.ne'
    · rw [pv_apply_right p.2.ne]; exact mul_ne_zero isq_ne_zero hu
  · exact qline_ne_of_zero (l := p.1.1) (cbasis_of_ne hs)
      (by rw [pv_apply_left p.2.ne]; exact isq_ne_zero)

theorem cbasis_ne_dRep (s : Fin 4) {x : Fin 3 → ℍ} (hx : ∀ m, x m ≠ 0) :
    qline (cbasis s) ≠ qline (dRep x) :=
  qline_ne_of_zero (l := s + 1) (cbasis_of_ne (by revert s; decide)) (dRep_ne_zero hx _)

theorem pv_ne_dRep (p : OPair 4) (u : ℍ) {x : Fin 3 → ℍ} (hx : ∀ m, x m ≠ 0) :
    qline (pv p.1.1 p.1.2 u) ≠ qline (dRep x) := by
  obtain ⟨l, h1, h2⟩ : ∃ l : Fin 4, l ≠ p.1.1 ∧ l ≠ p.1.2 := by
    have : ∀ s t : Fin 4, ∃ l, l ≠ s ∧ l ≠ t := by decide
    exact this _ _
  exact qline_ne_of_zero (pv_apply_of_ne h1 h2 u) (dRep_ne_zero hx l)

theorem qijk_ne_zero (m : Fin 3) : qijk m ≠ 0 := by
  fin_cases m <;> simp [qijk, qI, qJ, qK, Quaternion.ext_iff]

theorem qsg_ne_qsg_mul_qijk (a b : Bool) (m : Fin 3) : qsg a ≠ qsg b * qijk m := by
  intro h
  have := congrArg (fun z : ℍ => z.re) h
  cases a <;> cases b <;> fin_cases m <;> norm_num [qijk, qI, qJ, qK] at this

theorem dv_eq_dRep {b : Fin 4 → ℍ} (hb : b 0 = 1) : dv b = dRep ![b 1, b 2, b 3] := by
  funext j; fin_cases j <;> simp [dRep, dv, hb]

theorem cohen_pv_cover {s t : Fin 4} (hst : s ≠ t) (b : Bool) :
    ∃ p : OPair 4, qline (pv s t (qsg b)) = qline (pv p.1.1 p.1.2 (qsg b)) := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact ⟨⟨(s, t), h⟩, rfl⟩
  · exact ⟨⟨(t, s), h⟩, qline_pv_swap_qsg s t b⟩

/-! ### `S₂` -/

/-- Representatives of the `72` lines of `S₂`: `eₛ`, `(eₛ ± eₜ)/√2` for `s < t`,
`½(1, ±1, ±1, ±1)`, and `½(1, ±σ₀, ±σ₁, ±σ₂)` with `σ` a permutation of `i, j, k`. -/
noncomputable def s2Rep :
    Fin 4 ⊕ (OPair 4 × Bool) ⊕ (Bool × Bool × Bool) ⊕ (Perm (Fin 3) × Bool × Bool × Bool) →
      Fin 4 → ℍ
  | .inl s => cbasis s
  | .inr (.inl (p, b)) => pv p.1.1 p.1.2 (qsg b)
  | .inr (.inr (.inl (a, b, c))) => dRep ![qsg a, qsg b, qsg c]
  | .inr (.inr (.inr (σ, a, b, c))) =>
    dRep ![qsg a * qijk (σ 0), qsg b * qijk (σ 1), qsg c * qijk (σ 2)]

theorem card_s2Idx : Fintype.card
    (Fin 4 ⊕ (OPair 4 × Bool) ⊕ (Bool × Bool × Bool) ⊕ (Perm (Fin 3) × Bool × Bool × Bool)) =
      72 := by
  rfl

theorem s2_hx (a b c : Bool) : ∀ m, (![qsg a, qsg b, qsg c] : Fin 3 → ℍ) m ≠ 0 := by
  intro m; fin_cases m <;> exact qsg_ne_zero _

theorem s2_hy (σ : Perm (Fin 3)) (a b c : Bool) :
    ∀ m, (![qsg a * qijk (σ 0), qsg b * qijk (σ 1), qsg c * qijk (σ 2)] : Fin 3 → ℍ) m ≠ 0 := by
  intro m; fin_cases m <;> exact mul_ne_zero (qsg_ne_zero _) (qijk_ne_zero _)

/-- **The root system `S₂` has `72` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenS2 : (qline '' cohenS2).ncard = 72 := by
  have hc : isq * (1 - qI) ≠ 0 := mul_ne_zero isq_ne_zero (by
    intro h; have := congrArg (fun z : ℍ => z.re) h; simp [qI] at this)
  rw [← card_s2Idx]
  refine ncard_qline_eq_card s2Rep ?_ ?_ ?_
  · rintro x (⟨s, rfl⟩ | ⟨s, t, u, hst, hu, rfl⟩ | ⟨b, hb0, hb, rfl⟩ | ⟨b, σ, hb0, hb, rfl⟩)
    · exact ⟨.inl s, rfl⟩
    · obtain ⟨e, rfl⟩ := exists_qsg hu
      obtain ⟨p, hp⟩ := cohen_pv_cover hst e
      exact ⟨.inr (.inl (p, e)), by rw [qline_rmul _ hc, hp]; rfl⟩
    · obtain ⟨e1, h1⟩ := exists_qsg (hb 1)
      obtain ⟨e2, h2⟩ := exists_qsg (hb 2)
      obtain ⟨e3, h3⟩ := exists_qsg (hb 3)
      refine ⟨.inr (.inr (.inl (e1, e2, e3))), ?_⟩
      rw [dv_eq_dRep hb0, h1, h2, h3]; rfl
    · have he : ∀ m, ∃ e, b m.succ = qsg e * qijk (σ m) := fun m => by
        rcases hb m with h | h
        · exact ⟨true, by simp [h]⟩
        · exact ⟨false, by simp [h]⟩
      obtain ⟨e1, h1⟩ := he 0
      obtain ⟨e2, h2⟩ := he 1
      obtain ⟨e3, h3⟩ := he 2
      refine ⟨.inr (.inr (.inr (σ, e1, e2, e3))), ?_⟩
      rw [dv_eq_dRep hb0]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1 h2
      rw [h1, h2, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, h3]; rfl
  · rintro (s | ⟨⟨⟨s, t⟩, hst⟩, b⟩ | ⟨a, b, c⟩ | ⟨σ, a, b, c⟩)
    · exact ⟨_, Or.inl ⟨s, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨s, t, qsg b, hst.ne, qsg_mem_phC2 b, rfl⟩), qline_rmul _ hc⟩
    · refine ⟨_, Or.inr (Or.inr (Or.inl ⟨![1, qsg a, qsg b, qsg c], rfl, ?_, rfl⟩)), rfl⟩
      intro i; fin_cases i
      · simp [phC2]
      all_goals exact qsg_mem_phC2 _
    · refine ⟨_, Or.inr (Or.inr (Or.inr ⟨![1, qsg a * qijk (σ 0), qsg b * qijk (σ 1),
        qsg c * qijk (σ 2)], σ, rfl, ?_, rfl⟩)), rfl⟩
      intro m
      fin_cases m <;> [cases a; cases b; cases c] <;> simp
  · rintro (s | ⟨p, b⟩ | ⟨a, b, c⟩ | ⟨σ, a, b, c⟩) (s' | ⟨p', b'⟩ | ⟨a', b', c'⟩ | ⟨σ', a', b', c'⟩) h
    · rw [cbasis_inj h]
    · exact absurd h (cbasis_ne_pv s p' (qsg_ne_zero b'))
    · exact absurd h (cbasis_ne_dRep s (s2_hx a' b' c'))
    · exact absurd h (cbasis_ne_dRep s (s2_hy σ' a' b' c'))
    · exact absurd h.symm (cbasis_ne_pv s' p (qsg_ne_zero b))
    · obtain ⟨rfl, e⟩ := pv_inj (qsg_ne_zero b) (qsg_ne_zero b') h
      rw [qsg_injective e]
    · exact absurd h (pv_ne_dRep p _ (s2_hx a' b' c'))
    · exact absurd h (pv_ne_dRep p _ (s2_hy σ' a' b' c'))
    · exact absurd h.symm (cbasis_ne_dRep s' (s2_hx a b c))
    · exact absurd h.symm (pv_ne_dRep p' _ (s2_hx a b c))
    · have e := dRep_inj h
      rw [qsg_injective (congrFun e 0), qsg_injective (congrFun e 1),
        qsg_injective (congrFun e 2)]
    · exact absurd (congrFun (dRep_inj h) 0) (qsg_ne_qsg_mul_qijk a a' (σ' 0))
    · exact absurd h.symm (cbasis_ne_dRep s' (s2_hy σ a b c))
    · exact absurd h.symm (pv_ne_dRep p' _ (s2_hy σ a b c))
    · exact absurd (congrFun (dRep_inj h) 0).symm (qsg_ne_qsg_mul_qijk a' a (σ 0))
    · have e := dRep_inj h
      obtain ⟨ha, h0⟩ := qsg_qijk_inj (congrFun e 0)
      obtain ⟨hb, h1⟩ := qsg_qijk_inj (congrFun e 1)
      obtain ⟨hc, -⟩ := qsg_qijk_inj (congrFun e 2)
      rw [ha, hb, hc, perm3_ext h0 h1]

/-! ### `S₃` -/

/-- The eight elements of `Q₈`. -/
def q8 : Fin 8 → ℍ := ![1, -1, qI, -qI, qJ, -qJ, qK, -qK]

theorem q8_mem (i : Fin 8) : q8 i ∈ phQ8 := by
  fin_cases i <;> simp [q8, phQ8]

theorem exists_q8 {u : ℍ} (hu : u ∈ phQ8) : ∃ i, u = q8 i := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]

theorem q8_injective : Function.Injective q8 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q8, qI, qJ, qK, Quaternion.ext_iff] at h

theorem ne_zero_of_mem_phQ8 {u : ℍ} (hu : u ∈ phQ8) : u ≠ 0 := fun h0 => by
  have := isPhaseGroup_phQ8.normSq_eq u hu
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem pv_swap_star {s t : Fin n} {p : ℍ} (hp : normSq p = 1) :
    pv s t p = fun j => pv t s (star p) j * p := by
  funext j
  have hp' : star p * p = 1 := by rw [Quaternion.star_mul_self, hp, Quaternion.coe_one]
  simp only [pv, cbasis, add_mul, mul_assoc]
  split_ifs <;> simp [hp', add_comm]

/-- The third coordinate of `½(1, b₁, b₂, b₃)` with `b₁ b₂ b₃ = ±1`. -/
noncomputable def s3c (i j : Fin 8) (e : Bool) : ℍ := qsg e * star (q8 i * q8 j)

theorem s3c_mem (i j : Fin 8) (e : Bool) : s3c i j e ∈ phQ8 := by
  have := isPhaseGroup_phQ8.star_mem _ (isPhaseGroup_phQ8.mul_mem _ (q8_mem i) _ (q8_mem j))
  cases e
  · simpa [s3c] using neg_mem_phQ8 this
  · simpa [s3c] using this

theorem s3c_prod (i j : Fin 8) (e : Bool) : q8 i * q8 j * s3c i j e = qsg e := by
  have hn : normSq (q8 i * q8 j) = 1 :=
    isPhaseGroup_phQ8.normSq_eq _ (isPhaseGroup_phQ8.mul_mem _ (q8_mem i) _ (q8_mem j))
  rw [s3c, qsg_comm, ← mul_assoc, Quaternion.self_mul_star, hn, Quaternion.coe_one, one_mul]

/-- Representatives of the `180` lines of `S₃`: `eₛ`, `(eₛ + u eₜ)/√2` for `s < t` and
`u ∈ Q₈`, and `½(1, b₁, b₂, b₃)` with `bᵢ ∈ Q₈` and `b₁ b₂ b₃ = ±1`. -/
noncomputable def s3Rep : Fin 4 ⊕ (OPair 4 × Fin 8) ⊕ (Fin 8 × Fin 8 × Bool) → Fin 4 → ℍ
  | .inl s => cbasis s
  | .inr (.inl (p, i)) => pv p.1.1 p.1.2 (q8 i)
  | .inr (.inr (i, j, e)) => dRep ![q8 i, q8 j, s3c i j e]

theorem card_s3Idx : Fintype.card (Fin 4 ⊕ (OPair 4 × Fin 8) ⊕ (Fin 8 × Fin 8 × Bool)) = 180 := by
  rfl

theorem s3_hx (i j : Fin 8) (e : Bool) : ∀ m, (![q8 i, q8 j, s3c i j e] : Fin 3 → ℍ) m ≠ 0 := by
  intro m
  fin_cases m
  · exact ne_zero_of_mem_phQ8 (q8_mem i)
  · exact ne_zero_of_mem_phQ8 (q8_mem j)
  · exact ne_zero_of_mem_phQ8 (s3c_mem i j e)

/-- **The root system `S₃` has `180` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenS3 : (qline '' cohenS3).ncard = 180 := by
  have hc : isq * (1 - qI) ≠ 0 := mul_ne_zero isq_ne_zero (by
    intro h; have := congrArg (fun z : ℍ => z.re) h; simp [qI] at this)
  rw [← card_s3Idx]
  refine ncard_qline_eq_card s3Rep ?_ ?_ ?_
  · rintro x (⟨s, rfl⟩ | ⟨s, t, u, hst, hu, rfl⟩ | ⟨b, hb0, hb, h3, rfl⟩)
    · exact ⟨.inl s, rfl⟩
    · rw [qline_rmul _ hc]
      rcases lt_or_gt_of_ne hst with h | h
      · obtain ⟨i, rfl⟩ := exists_q8 hu
        exact ⟨.inr (.inl (⟨(s, t), h⟩, i)), rfl⟩
      · obtain ⟨i, hi⟩ := exists_q8 (isPhaseGroup_phQ8.star_mem u hu)
        refine ⟨.inr (.inl (⟨(t, s), h⟩, i)), ?_⟩
        rw [pv_swap_star (isPhaseGroup_phQ8.normSq_eq u hu),
          qline_rmul _ (ne_zero_of_mem_phQ8 hu), hi]
        rfl
    · obtain ⟨i, hi⟩ := exists_q8 (hb 1)
      obtain ⟨j, hj⟩ := exists_q8 (hb 2)
      obtain ⟨e, he⟩ := exists_qsg h3
      refine ⟨.inr (.inr (i, j, e)), ?_⟩
      have hb3 : b 3 = s3c i j e := by
        have hn : normSq (q8 i * q8 j) = 1 :=
          isPhaseGroup_phQ8.normSq_eq _ (isPhaseGroup_phQ8.mul_mem _ (q8_mem i) _ (q8_mem j))
        have he' : q8 i * q8 j * b 3 = qsg e := by rw [← hi, ← hj]; exact he
        calc b 3 = star (q8 i * q8 j) * (q8 i * q8 j * b 3) := by
              rw [← mul_assoc, Quaternion.star_mul_self, hn, Quaternion.coe_one, one_mul]
          _ = s3c i j e := by rw [he', s3c, qsg_comm]
      rw [dv_eq_dRep hb0, hi, hj, hb3]
      rfl
  · rintro (s | ⟨⟨⟨s, t⟩, hst⟩, i⟩ | ⟨i, j, e⟩)
    · exact ⟨_, Or.inl ⟨s, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨s, t, q8 i, hst.ne, q8_mem i, rfl⟩), qline_rmul _ hc⟩
    · refine ⟨_, Or.inr (Or.inr ⟨![1, q8 i, q8 j, s3c i j e], rfl, ?_, ?_, rfl⟩), rfl⟩
      · intro m
        fin_cases m
        · simp [phQ8]
        · exact q8_mem i
        · exact q8_mem j
        · exact s3c_mem i j e
      · change q8 i * q8 j * s3c i j e ∈ phC2
        rw [s3c_prod]; exact qsg_mem_phC2 e
  · rintro (s | ⟨p, i⟩ | ⟨i, j, e⟩) (s' | ⟨p', i'⟩ | ⟨i', j', e'⟩) h
    · rw [cbasis_inj h]
    · exact absurd h (cbasis_ne_pv s p' (ne_zero_of_mem_phQ8 (q8_mem i')))
    · exact absurd h (cbasis_ne_dRep s (s3_hx i' j' e'))
    · exact absurd h.symm (cbasis_ne_pv s' p (ne_zero_of_mem_phQ8 (q8_mem i)))
    · obtain ⟨rfl, e⟩ := pv_inj (ne_zero_of_mem_phQ8 (q8_mem i))
        (ne_zero_of_mem_phQ8 (q8_mem i')) h
      rw [q8_injective e]
    · exact absurd h (pv_ne_dRep p _ (s3_hx i' j' e'))
    · exact absurd h.symm (cbasis_ne_dRep s' (s3_hx i j e))
    · exact absurd h.symm (pv_ne_dRep p' _ (s3_hx i j e))
    · have e0 := dRep_inj h
      have hi := q8_injective (congrFun e0 0)
      have hj := q8_injective (congrFun e0 1)
      subst hi hj
      have h2 : s3c i j e = s3c i j e' := congrFun e0 2
      have hst : star (q8 i * q8 j) ≠ 0 :=
        star_ne_zero.mpr (mul_ne_zero (ne_zero_of_mem_phQ8 (q8_mem i)) (ne_zero_of_mem_phQ8 (q8_mem j)))
      rw [qsg_injective (mul_right_cancel₀ hst h2)]

/-! ### Moduli of coordinates -/

/-- The squared moduli of the coordinates of two vectors of a line are proportional. -/
theorem exists_normSq_of_qline_eq {x y : Fin n → ℍ} (h : qline x = qline y) :
    ∃ c : ℝ, ∀ i, normSq (y i) = c * normSq (x i) := by
  obtain ⟨t, rfl⟩ := exists_rmul_of_qline_eq h
  exact ⟨normSq t, fun i => by rw [map_mul, mul_comm]⟩

theorem qline_ne_of_nonzero {x y : Fin n → ℍ} (hy : ∀ l, y l ≠ 0) {l : Fin n} (hx : x l = 0) :
    qline x ≠ qline y :=
  qline_ne_of_zero hx (hy l)

/-! ### `Q` -/

/-- The four elements of `C₄`. -/
def c4 : Fin 4 → ℍ := ![1, -1, qI, -qI]

theorem c4_mem (i : Fin 4) : c4 i ∈ phC4 := by
  fin_cases i <;> simp [c4, phC4]

theorem exists_c4 {u : ℍ} (hu : u ∈ phC4) : ∃ i, u = c4 i := by
  rcases hu with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem c4_injective : Function.Injective c4 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [c4, qI, Quaternion.ext_iff] at h

theorem phC4_comm {a b : ℍ} (ha : a ∈ phC4) (hb : b ∈ phC4) : a * b = b * a := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp

theorem phC4_sq {a : ℍ} (ha : a ∈ phC4) : ∃ e, a * a = qsg e := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨true, by simp⟩
  · exact ⟨true, by simp⟩
  · exact ⟨false, by ext <;> simp [qI]⟩
  · exact ⟨false, by ext <;> simp [qI]⟩

theorem ne_zero_of_mem_phC4 {u : ℍ} (hu : u ∈ phC4) : u ≠ 0 := fun h0 => by
  have := isPhaseGroup_phC4.normSq_eq u hu
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem star_mul_self_of_mem {P : Set ℍ} (hP : IsPhaseGroup P) {u : ℍ} (hu : u ∈ P) :
    star u * u = 1 := by
  rw [Quaternion.star_mul_self, hP.normSq_eq u hu, Quaternion.coe_one]

theorem mul_star_self_of_mem {P : Set ℍ} (hP : IsPhaseGroup P) {u : ℍ} (hu : u ∈ P) :
    u * star u = 1 := by
  rw [Quaternion.self_mul_star, hP.normSq_eq u hu, Quaternion.coe_one]

/-- The permutation that moves the coordinate `k` to the last place and keeps the order of the
other two. -/
def tauQ : Fin 3 → Perm (Fin 3) := ![Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 1 2, 1]

theorem tauQ_cases (σ : Perm (Fin 3)) : ∃ k, σ = tauQ k ∨ σ = Equiv.swap 0 1 * tauQ k := by
  revert σ; decide

/-- The vector `½(1, x, x̄ α u)`, with its entries in the order given by `tauQ k`. -/
noncomputable def qRep3 (k : Fin 3) (x u : Fin 4) : Fin 3 → ℍ := fun j =>
  ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * c4 x,
    ((1 / 2 : ℝ) : ℍ) * (star (c4 x) * cohenAlpha * c4 u)] (tauQ k j)

theorem normSq_qRep3 (k : Fin 3) (x u : Fin 4) (l : Fin 3) :
    normSq (qRep3 k x u l) = if l = k then 1 / 2 else 1 / 4 := by
  have hx := isPhaseGroup_phC4.normSq_eq _ (c4_mem x)
  have hu := isPhaseGroup_phC4.normSq_eq _ (c4_mem u)
  have hα := normSq_cohenAlpha
  fin_cases k <;> fin_cases l <;>
    simp [qRep3, tauQ, Equiv.swap_apply_def, hx, hu, hα, Quaternion.normSq_coe] <;> norm_num

theorem qRep3_ne_zero (k : Fin 3) (x u : Fin 4) (l : Fin 3) : qRep3 k x u l ≠ 0 := by
  intro h0
  have := normSq_qRep3 k x u l
  rw [h0, map_zero] at this
  split_ifs at this <;> norm_num at this

/-- Representatives of the `63` lines of `Q`: `eₛ`, `(eₛ + u eₜ)/√2` for `s < t` and
`u ∈ C₄`, and `½(1, x, x̄ α u)` in three orders, with `x, u ∈ C₄`. -/
noncomputable def qRep : Fin 3 ⊕ (OPair 3 × Fin 4) ⊕ (Fin 3 × Fin 4 × Fin 4) → Fin 3 → ℍ
  | .inl s => cbasis s
  | .inr (.inl (p, i)) => pv p.1.1 p.1.2 (c4 i)
  | .inr (.inr (k, x, u)) => qRep3 k x u

theorem card_qIdx : Fintype.card (Fin 3 ⊕ (OPair 3 × Fin 4) ⊕ (Fin 3 × Fin 4 × Fin 4)) = 63 := by
  rfl

theorem qsg_mem_phC4 (e : Bool) : qsg e ∈ phC4 := by cases e <;> simp [phC4]

theorem qfam_identity {p q : ℍ} (hp : p ∈ phC4) (hq : q ∈ phC4) (e c : Bool)
    (hc : star p * star p = qsg c) :
    qsg e * (star q * star p) * cohenAlpha * star p =
      star (q * star p) * cohenAlpha * (qsg e * (star p * star p) * star p) := by
  have hP := isPhaseGroup_phC4
  have h1 : star q * star p = qsg c * (p * star q) := by
    rw [phC4_comm (hP.star_mem q hq) (hP.star_mem p hp), ← hc]
    calc star p * star q = star p * (star p * p) * star q := by
          rw [star_mul_self_of_mem hP hp, mul_one]
      _ = star p * star p * (p * star q) := by noncomm_ring
  rw [h1, hc, star_mul, star_star]
  simp only [qsg, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc]

/-- The third family of `Q` in the order of `tauQ k`, up to a unit. -/
theorem qline_qfam (k : Fin 3) {p q r ε : ℍ} (hp : p ∈ phC4) (hq : q ∈ phC4)
    (hε : ε ∈ phC2) (h : p * q * r = ε) :
    ∃ x u, qline (fun j => ![((1 / 2 : ℝ) : ℍ) * p, ((1 / 2 : ℝ) : ℍ) * q,
      ((1 / 2 : ℝ) : ℍ) * (r * cohenAlpha)] (tauQ k j)) = qline (qRep3 k x u) := by
  have hP := isPhaseGroup_phC4
  obtain ⟨e, rfl⟩ := exists_qsg hε
  obtain ⟨c, hc⟩ := phC4_sq (hP.star_mem p hp)
  obtain ⟨x, hx⟩ := exists_c4 (hP.mul_mem q hq _ (hP.star_mem p hp))
  obtain ⟨u, hu⟩ := exists_c4 (hP.mul_mem _ (hP.mul_mem _ (qsg_mem_phC4 e) _ (hP.mul_mem _
    (hP.star_mem p hp) _ (hP.star_mem p hp))) _ (hP.star_mem p hp))
  refine ⟨x, u, ?_⟩
  have hr' : r = qsg e * (star q * star p) := by
    have : star q * star p * (p * q * r) = r := by
      rw [show star q * star p * (p * q * r) = star q * (star p * p) * q * r by noncomm_ring,
        star_mul_self_of_mem hP hp, mul_one, star_mul_self_of_mem hP hq, one_mul]
    rw [← this, h, qsg_comm]
  have e' : qRep3 k x u = fun j => ![((1 / 2 : ℝ) : ℍ) * p, ((1 / 2 : ℝ) : ℍ) * q,
      ((1 / 2 : ℝ) : ℍ) * (r * cohenAlpha)] (tauQ k j) * star p := by
    funext j
    simp only [qRep3]
    generalize tauQ k j = m
    fin_cases m
    · simp [mul_assoc, mul_star_self_of_mem hP hp]
    · simp [mul_assoc, hx]
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [mul_assoc ((1 / 2 : ℝ) : ℍ) (r * cohenAlpha) (star p), hr', qfam_identity hp hq e c hc,
        hx, hu]
  rw [e', qline_rmul _ (star_ne_zero.mpr (ne_zero_of_mem_phC4 hp))]

theorem qRep3_symm (k : Fin 3) (x u : Fin 4) (m : Fin 3) :
    qRep3 k x u ((tauQ k).symm m) = ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * c4 x,
      ((1 / 2 : ℝ) : ℍ) * (star (c4 x) * cohenAlpha * c4 u)] m := by
  simp [qRep3]

theorem phC4_prod {a b : ℍ} (ha : a ∈ phC4) (hb : b ∈ phC4) : star b * (a * star b) * star a ∈ phC2 := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    norm_num [phC2, qI, Quaternion.ext_iff]

theorem cohenAlpha_ne_zero : cohenAlpha ≠ 0 := fun h => by
  have := normSq_cohenAlpha
  rw [h, map_zero] at this
  norm_num at this

/-- **The root system `Q` has `63` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenQ : (qline '' cohenQ).ncard = 63 := by
  have hP := isPhaseGroup_phC4
  have hc : isq * star cohenAlpha ≠ 0 :=
    mul_ne_zero isq_ne_zero (star_ne_zero.mpr cohenAlpha_ne_zero)
  have hfree : ∀ s t : Fin 3, ∃ l, l ≠ s ∧ l ≠ t := by decide
  have hs1 : ∀ s : Fin 3, s + 1 ≠ s := by decide
  rw [← card_qIdx]
  refine ncard_qline_eq_card qRep ?_ ?_ ?_
  · rintro x (⟨s, rfl⟩ | ⟨s, t, u, hst, hu, rfl⟩ | ⟨σ, p, q, r, hp, hq, hr, h3, rfl⟩)
    · exact ⟨.inl s, rfl⟩
    · rw [qline_rmul _ hc]
      rcases lt_or_gt_of_ne hst with h | h
      · obtain ⟨i, rfl⟩ := exists_c4 hu
        exact ⟨.inr (.inl (⟨(s, t), h⟩, i)), rfl⟩
      · obtain ⟨i, hi⟩ := exists_c4 (hP.star_mem u hu)
        refine ⟨.inr (.inl (⟨(t, s), h⟩, i)), ?_⟩
        rw [pv_swap_star (hP.normSq_eq u hu), qline_rmul _ (ne_zero_of_mem_phC4 hu), hi]
        rfl
    · obtain ⟨k, rfl | rfl⟩ := tauQ_cases σ
      · obtain ⟨a, b, e⟩ := qline_qfam k hp hq h3 rfl
        exact ⟨.inr (.inr (k, a, b)), e⟩
      · have hw : (fun j => ![((1 / 2 : ℝ) : ℍ) * p, ((1 / 2 : ℝ) : ℍ) * q,
            ((1 / 2 : ℝ) : ℍ) * (r * cohenAlpha)] ((Equiv.swap (0 : Fin 3) 1 * tauQ k : Perm (Fin 3)) j)) =
            fun j => ![((1 / 2 : ℝ) : ℍ) * q, ((1 / 2 : ℝ) : ℍ) * p,
              ((1 / 2 : ℝ) : ℍ) * (r * cohenAlpha)] (tauQ k j) := by
          funext j
          simp only [Perm.mul_apply]
          generalize tauQ k j = m
          fin_cases m <;> simp [Equiv.swap_apply_def]
        rw [hw]
        obtain ⟨a, b, e⟩ := qline_qfam k hq hp h3 (by rw [phC4_comm hq hp])
        exact ⟨.inr (.inr (k, a, b)), e⟩
  · rintro (s | ⟨⟨⟨s, t⟩, hst⟩, i⟩ | ⟨k, x, u⟩)
    · exact ⟨_, Or.inl ⟨s, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨s, t, c4 i, hst.ne, c4_mem i, rfl⟩), qline_rmul _ hc⟩
    · refine ⟨_, Or.inr (Or.inr ⟨tauQ k, star (c4 u), c4 x * star (c4 u), star (c4 x),
        hP.star_mem _ (c4_mem u), hP.mul_mem _ (c4_mem x) _ (hP.star_mem _ (c4_mem u)),
        hP.star_mem _ (c4_mem x), phC4_prod (c4_mem x) (c4_mem u), rfl⟩), ?_⟩
      have e : qRep3 k x u = fun j => ![((1 / 2 : ℝ) : ℍ) * star (c4 u),
          ((1 / 2 : ℝ) : ℍ) * (c4 x * star (c4 u)),
          ((1 / 2 : ℝ) : ℍ) * (star (c4 x) * cohenAlpha)] (tauQ k j) * c4 u := by
        funext j
        simp only [qRep3]
        generalize tauQ k j = m
        fin_cases m <;> simp [mul_assoc, star_mul_self_of_mem hP (c4_mem u)]
      change _ = qline (qRep3 k x u)
      rw [e, qline_rmul _ (ne_zero_of_mem_phC4 (c4_mem u))]
  · rintro (s | ⟨p, i⟩ | ⟨k, x, u⟩) (s' | ⟨p', i'⟩ | ⟨k', x', u'⟩) h
    · rw [cbasis_inj h]
    · exact absurd h (cbasis_ne_pv s p' (ne_zero_of_mem_phC4 (c4_mem i')))
    · exact absurd h (qline_ne_of_nonzero (qRep3_ne_zero k' x' u') (cbasis_of_ne (l := s + 1) (hs1 s)))
    · exact absurd h.symm (cbasis_ne_pv s' p (ne_zero_of_mem_phC4 (c4_mem i)))
    · obtain ⟨rfl, e⟩ := pv_inj (ne_zero_of_mem_phC4 (c4_mem i))
        (ne_zero_of_mem_phC4 (c4_mem i')) h
      rw [c4_injective e]
    · obtain ⟨l, h1, h2⟩ := hfree p.1.1 p.1.2
      exact absurd h (qline_ne_of_nonzero (qRep3_ne_zero k' x' u') (pv_apply_of_ne h1 h2 _))
    · exact absurd h.symm (qline_ne_of_nonzero (qRep3_ne_zero k x u) (cbasis_of_ne (l := s' + 1) (hs1 s')))
    · obtain ⟨l, h1, h2⟩ := hfree p'.1.1 p'.1.2
      exact absurd h.symm (qline_ne_of_nonzero (qRep3_ne_zero k x u) (pv_apply_of_ne h1 h2 _))
    · change qline (qRep3 k x u) = qline (qRep3 k' x' u') at h
      by_cases hk : k = k'
      · subst hk
        have e := eq_of_qline_eq h (k := (tauQ k).symm 0) (by rw [qRep3_symm, qRep3_symm]; rfl)
          (by rw [qRep3_symm]; exact half_ne_zero')
        have e1 := congrFun e ((tauQ k).symm 1)
        have e2 := congrFun e ((tauQ k).symm 2)
        simp only [qRep3_symm, Matrix.cons_val] at e1 e2
        have hx := c4_injective (mul_left_cancel₀ half_ne_zero' e1)
        subst hx
        have hu := c4_injective (mul_left_cancel₀ (mul_ne_zero (star_ne_zero.mpr
          (ne_zero_of_mem_phC4 (c4_mem x))) cohenAlpha_ne_zero) (mul_left_cancel₀ half_ne_zero' e2))
        rw [hu]
      · exfalso
        obtain ⟨c, hc⟩ := exists_normSq_of_qline_eq h
        have h1 := hc k
        have h2 := hc k'
        rw [normSq_qRep3, normSq_qRep3] at h1 h2
        simp only [hk, Ne.symm hk, ↓reduceIte] at h1 h2
        linarith

/-! ### `U` -/

theorem cohenURow_zero (m : Fin 4) : cohenURow m 0 = 0 := by fin_cases m <;> rfl

theorem cohenURow_one (m : Fin 4) : cohenURow m 1 = 1 := by fin_cases m <;> rfl

theorem cohenURow_ne_zero (m : Fin 4) {r : Fin 5} (hr : r ≠ 0) : cohenURow m r ≠ 0 := by
  fin_cases m <;> fin_cases r <;> first | exact absurd rfl hr |
    norm_num [cohenURow, cohenOmega, qI, qJ, qK, Quaternion.ext_iff]

theorem qsg_unit_inj {d d' : Bool} {m m' : Fin 4}
    (h : qsg d * cohenURow m 4 = qsg d' * cohenURow m' 4) : d = d' ∧ m = m' := by
  revert h
  cases d <;> cases d' <;> fin_cases m <;> fin_cases m' <;>
    norm_num [cohenURow, qI, qJ, qK, Quaternion.ext_iff]

theorem qsg_mul_mul_qsg (a b : Bool) (x : ℍ) : qsg a * x * qsg b = qsg (a == b) * x := by
  rw [mul_assoc, ← qsg_comm b x, ← mul_assoc, qsg_mul_qsg]

/-- The signs of a representative of `U`: `+` on the coordinates `0` and `1` of the row. -/
def uSg (a b d : Bool) : Fin 5 → Bool := ![true, true, a, b, d]

/-- Representatives of the `165` lines of `U`: `eₛ`, and the signed rows, cyclically shifted
by `c`, with the sign `+` at the entry `1`. -/
noncomputable def uRep : Fin 5 ⊕ (Fin 4 × Fin 5 × Bool × Bool × Bool) → Fin 5 → ℍ
  | .inl s => cbasis s
  | .inr (m, c, a, b, d) => fun j => qsg (uSg a b d (j + c)) * (half * cohenURow m (j + c))

theorem card_uIdx : Fintype.card (Fin 5 ⊕ (Fin 4 × Fin 5 × Bool × Bool × Bool)) = 165 := by
  rfl

theorem half_ne_zero'' : half ≠ 0 := half_ne_zero'

theorem uRep_eq_zero_iff (m : Fin 4) (c : Fin 5) (a b d : Bool) (j : Fin 5) :
    uRep (.inr (m, c, a, b, d)) j = 0 ↔ j + c = 0 := by
  constructor
  · intro h
    by_contra hne
    exact mul_ne_zero (qsg_ne_zero _) (mul_ne_zero half_ne_zero'' (cohenURow_ne_zero m hne)) h
  · intro h
    simp only [uRep, h, cohenURow_zero, mul_zero]

/-- **The root system `U` has `165` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenU : (qline '' cohenU).ncard = 165 := by
  have hfree : ∀ s t : Fin 5, ∃ l, l ≠ s ∧ l ≠ t := by decide
  rw [← card_uIdx]
  refine ncard_qline_eq_card uRep ?_ ?_ ?_
  · rintro x (⟨s, rfl⟩ | ⟨m, c, ε, hε, rfl⟩)
    · exact ⟨.inl s, rfl⟩
    · choose e he using fun j => exists_qsg (hε j)
      refine ⟨.inr (m, c, e (2 - c) == e (1 - c), e (3 - c) == e (1 - c),
        e (4 - c) == e (1 - c)), ?_⟩
      rw [← qline_rmul _ (qsg_ne_zero (e (1 - c)))]
      congr 1
      funext j
      obtain ⟨r, rfl⟩ : ∃ r, j = r - c := ⟨j + c, by simp⟩
      simp only [uRep, sub_add_cancel, he]
      rw [qsg_mul_mul_qsg]
      fin_cases r
      · simp [cohenURow_zero]
      · simp [uSg]
      all_goals rfl
  · rintro (s | ⟨m, c, a, b, d⟩)
    · exact ⟨_, Or.inl ⟨s, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨m, c, fun j => qsg (uSg a b d (j + c)), fun j => qsg_mem_phC2 _, rfl⟩,
        rfl⟩
  · rintro (s | ⟨m, c, a, b, d⟩) (s' | ⟨m', c', a', b', d'⟩) h
    · rw [cbasis_inj h]
    · exfalso
      obtain ⟨l, h1, h2⟩ := hfree s (0 - c')
      refine qline_ne_of_zero (cbasis_of_ne h1) ?_ h
      rw [Ne, uRep_eq_zero_iff]
      intro h0; exact h2 (by rw [← h0]; simp)
    · exfalso
      obtain ⟨l, h1, h2⟩ := hfree s' (0 - c)
      refine qline_ne_of_zero (cbasis_of_ne h1) ?_ h.symm
      rw [Ne, uRep_eq_zero_iff]
      intro h0; exact h2 (by rw [← h0]; simp)
    · have hc : c = c' := by
        have hne : uRep (.inr (m', c', a', b', d')) ≠ 0 := fun h0 => by
          have := congrFun h0 (1 - c')
          rw [Pi.zero_apply, uRep_eq_zero_iff] at this
          simp at this
        have := (eq_zero_iff_of_qline_eq h hne (0 - c)).mp ((uRep_eq_zero_iff ..).mpr (by simp))
        rw [uRep_eq_zero_iff] at this
        have key : ∀ c c' : Fin 5, 0 - c + c' = 0 → c = c' := by decide
        exact key c c' this
      subst hc
      have e := eq_of_qline_eq h (k := 1 - c) (by simp [uRep, uSg, cohenURow_one])
        (by rw [Ne, uRep_eq_zero_iff]; simp)
      have e4 := congrFun e (4 - c)
      have e2 := congrFun e (2 - c)
      have e3 := congrFun e (3 - c)
      simp only [uRep, sub_add_cancel, uSg, Matrix.cons_val] at e2 e3 e4
      have e4' : half * (qsg d * cohenURow m 4) = half * (qsg d' * cohenURow m' 4) := by
        simpa only [← mul_assoc, qsg_comm _ half] using e4
      obtain ⟨hd, hm⟩ := qsg_unit_inj (mul_left_cancel₀ half_ne_zero'' e4')
      subst hd hm
      have ha := qsg_injective (mul_right_cancel₀ (mul_ne_zero half_ne_zero''
        (cohenURow_ne_zero m (by decide))) e2)
      have hb := qsg_injective (mul_right_cancel₀ (mul_ne_zero half_ne_zero''
        (cohenURow_ne_zero m (by decide))) e3)
      rw [ha, hb]

end SymplecticReflectionGroup
