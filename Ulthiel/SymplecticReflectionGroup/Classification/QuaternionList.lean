/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyFinal

/-!
# The finite subgroups of `ℍˣ` and the pairs `(K, H)` up to conjugacy

Every finite subgroup of `ℍˣ` is conjugate to exactly one of `C_m` (`m ≥ 1`), `D_m` (`m ≥ 2`),
`T`, `O`, `I` (`QGroup`). These are the parameters `K` of the rank-one groups `Q(K)` and of the
monomial groups `G_n(K, H)`.

The pairs `(K, H)` with `[K, K] ≤ H ≤ K`, up to simultaneous conjugacy, are listed in the same way
(`QPair`); the possible `H` come from the normal subgroups of `T`, `O`, `I`
(`Ulthiel.SymplecticReflectionGroup.Classification.QuaternionNormal`). These lists parametrize the
list of all groups (`SymplecticReflectionGroup.cohen_classification`).

The groups are Cohen's representatives [Coh80, Example 1.1]. The proofs here are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-- The finite subgroups of `ℍˣ` up to conjugacy: `C_m`, `D_m`, `T`, `O`, `I`. -/
inductive QGroup
  | cyc (m : ℕ)
  | dic (m : ℕ)
  | tet
  | oct
  | ico
  deriving DecidableEq

namespace QGroup

/-- The subgroup of `ℍˣ` of a `QGroup`. -/
noncomputable def sub : QGroup → Subgroup ℍˣ
  | cyc m => cyclicQ m
  | dic m => dicyclicQ m
  | tet => cohenT
  | oct => cohenO
  | ico => cohenI

/-- The admissible parameters: `C_m` with `m ≥ 1` and `D_m` with `m ≥ 2`. -/
def Valid : QGroup → Prop
  | cyc m => 1 ≤ m
  | dic m => 2 ≤ m
  | _ => True

/-- The order of the group. -/
def card : QGroup → ℕ
  | cyc m => m
  | dic m => 4 * m
  | tet => 24
  | oct => 48
  | ico => 120

/-- Whether the group is abelian. -/
def IsCyc : QGroup → Prop
  | cyc _ => True
  | _ => False

theorem card_sub {q : QGroup} (hq : q.Valid) : Nat.card q.sub = q.card := by
  cases q with
  | cyc m => have : NeZero m := ⟨by simp [Valid] at hq; omega⟩; exact card_cyclicQ m
  | dic m => exact card_dicyclicQ (by simp [Valid] at hq; omega)
  | tet => exact card_cohenT
  | oct => exact card_cohenO
  | ico => exact card_cohenI

theorem finite_sub {q : QGroup} (hq : q.Valid) : Finite q.sub :=
  Nat.finite_of_card_ne_zero (by rw [card_sub hq]; cases q <;> simp_all [card, Valid] <;> omega)

theorem ωD_sq_ne_one {m : ℕ} (hm : 2 ≤ m) : ωD m ^ 2 ≠ 1 := by
  intro h
  have h1 : ωc m ^ 2 = 1 := by
    have := congrArg (fun q : ℍˣ => (q : ℍ)) h
    simp only [pow_two, Units.val_mul, val_ωD, Units.val_one, ← coeComplex_mul] at this
    rw [pow_two]
    exact coeComplex_inj (this.trans coeComplex_one.symm)
  rw [ωc, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have him := congrArg Complex.im hk
  simp at him
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hkm : (k : ℝ) * m = 1 := by
    field_simp at him
    nlinarith [him, Real.pi_pos]
  have hkm' : k * (m : ℤ) = 1 := by exact_mod_cast hkm
  have : (m : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have := Int.le_of_dvd one_pos this
  omega

/-- The non-cyclic groups are not abelian. -/
theorem not_comm {q : QGroup} (hq : q.Valid) (hc : ¬ q.IsCyc) :
    ¬ ∀ a ∈ q.sub, ∀ b ∈ q.sub, a * b = b * a := by
  intro h
  cases q with
  | cyc m => exact hc trivial
  | dic m =>
    have hm : 2 ≤ m := hq
    have := h _ (kD_mem m) _ (ωD_mem (by omega))
    have h1 := kD_mul_ωD_zpow (m := m) (by omega) 1
    rw [zpow_one, this, zpow_neg, zpow_one] at h1
    have h2 := mul_right_cancel h1
    apply ωD_sq_ne_one hm
    rw [pow_two]
    nth_rw 2 [h2]
    simp
  | tet => exact cohenT_not_sq_comm fun a ha b hb => h _ (pow_mem ha 2) _ (pow_mem hb 2)
  | oct => exact cohenO_not_sq_comm fun a ha b hb => h _ (pow_mem ha 2) _ (pow_mem hb 2)
  | ico => exact cohenI_not_sq_comm fun a ha b hb => h _ (pow_mem ha 2) _ (pow_mem hb 2)

theorem comm_cyclicQ (m : ℕ) : ∀ a ∈ cyclicQ m, ∀ b ∈ cyclicQ m, a * b = b * a := by
  rintro a ⟨c, -, hc⟩ b ⟨d, -, hd⟩
  exact Units.ext (by rw [Units.val_mul, Units.val_mul, hc, hd, ← coeComplex_mul,
    ← coeComplex_mul, mul_comm])

theorem comm_map_conj {K : Subgroup ℍˣ} (r : ℍˣ) :
    (∀ a ∈ K.map (MulAut.conj r).toMonoidHom, ∀ b ∈ K.map (MulAut.conj r).toMonoidHom,
      a * b = b * a) ↔ ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
  constructor
  · intro h a ha b hb
    have := h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
    have := congrArg (fun x => r⁻¹ * x * r) this
    simpa [mul_assoc] using this
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [show r * a * r⁻¹ * (r * b * r⁻¹) = r * (a * b) * r⁻¹ by group, h a ha b hb]
    group

/-- **Distinct groups of the list are not conjugate.** -/
theorem eq_of_conj {q q' : QGroup} (hq : q.Valid) (hq' : q'.Valid) {r : ℍˣ}
    (h : q.sub.map (MulAut.conj r).toMonoidHom = q'.sub) : q = q' := by
  have hcard : q.card = q'.card := by
    rw [← card_sub hq, ← card_sub hq', ← h, card_map_conj]
  have hcomm : (∀ a ∈ q.sub, ∀ b ∈ q.sub, a * b = b * a) ↔
      ∀ a ∈ q'.sub, ∀ b ∈ q'.sub, a * b = b * a := by
    rw [← comm_map_conj r, h]
  have h' : q'.sub.map (MulAut.conj r⁻¹).toMonoidHom = q.sub := by
    rw [← h, Subgroup.map_map]
    convert Subgroup.map_id q.sub
    exact MonoidHom.ext fun x => by simp [mul_assoc]
  cases q <;> cases q' <;> simp only [card, sub, cyc.injEq, dic.injEq] at hcard h h' ⊢ <;> try omega
  all_goals first
    | exact absurd (hcomm.mp (comm_cyclicQ _)) (not_comm hq' id)
    | exact absurd (hcomm.mpr (comm_cyclicQ _)) (not_comm hq id)
    | exact absurd h (cohenT_not_conj r _).2
    | exact absurd h (cohenO_not_conj r _).2
    | exact absurd h (cohenI_not_conj r _).2
    | exact absurd h' (cohenT_not_conj r⁻¹ _).2
    | exact absurd h' (cohenO_not_conj r⁻¹ _).2
    | exact absurd h' (cohenI_not_conj r⁻¹ _).2

theorem not_finite_cyclicQ_zero : ¬ Finite (cyclicQ 0) := by
  intro h
  have hne : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ) : ℍ) ≠ 0 := fun n h0 => by
    have := congrArg (fun q : ℍ => q.re) h0
    simp at this
    exact absurd this (by positivity)
  let f : ℕ → cyclicQ 0 := fun n => ⟨Units.mk0 _ (hne n), ((n + 1 : ℕ) : ℂ), pow_zero _, rfl⟩
  have hinj : Function.Injective f := fun a b hab => by
    have := congrArg (fun x : cyclicQ 0 => ((x : ℍˣ) : ℍ).re) hab
    simp [f] at this
    exact_mod_cast this
  have : Finite ℕ := Finite.of_injective f hinj
  exact not_finite ℕ

theorem card_eq_of_conj {K K' : Subgroup ℍˣ} {r : ℍˣ} (h : K.map (MulAut.conj r).toMonoidHom = K') :
    Nat.card K = Nat.card K' := by rw [← h, card_map_conj]

theorem finite_of_conj {K K' : Subgroup ℍˣ} [Finite K] {r : ℍˣ}
    (h : K.map (MulAut.conj r).toMonoidHom = K') : Finite K' :=
  Nat.finite_of_card_ne_zero (by rw [← card_eq_of_conj h]; exact Nat.card_pos.ne')

/-- **Every finite subgroup of `ℍˣ` is conjugate to a group of the list** [Coh80, Example 1.1]. -/
theorem exists_conj (K : Subgroup ℍˣ) [Finite K] :
    ∃ q : QGroup, q.Valid ∧ ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = q.sub := by
  have hpos : 0 < Nat.card K := Nat.card_pos
  rcases finite_subgroup_quaternion K with ⟨r, h⟩ | ⟨r, m, hm, h⟩ | hc
  · exact ⟨cyc _, hpos, r, h⟩
  · exact ⟨dic m, hm, r, h⟩
  · rcases cohen_finite_subgroup K with ⟨r, m, h⟩ | ⟨r, m, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩
    · refine ⟨cyc m, ?_, r, h⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd (finite_of_conj h) not_finite_cyclicQ_zero
      · exact hm
    · refine ⟨dic m, ?_, r, h⟩
      have hfin := finite_of_conj h
      rcases Nat.lt_or_ge m 2 with hm | hm
      · exfalso
        interval_cases m
        · exact not_finite_cyclicQ_zero
            (Finite.of_injective _ (Subgroup.inclusion_injective (cyclicQ_le_dicyclicQ 0)))
        · have := card_eq_of_conj h
          rw [card_dicyclicQ one_pos] at this
          omega
      · exact hm
    · exact ⟨tet, trivial, r, h⟩
    · exact ⟨oct, trivial, r, h⟩
    · exact ⟨ico, trivial, r, h⟩

end QGroup

/-! ### The pairs `(K, H)` -/

/-- The subgroups `H` of `D_m` containing `[D_m, D_m] = C_m`, up to conjugacy:
`C_m`, `C_{2m}`, `D_{m/2}` (`m` even), `D_m`. -/
inductive DicSub
  | cm
  | c2m
  | half
  | full
  deriving DecidableEq

/-- The pairs `(K, H)` of a finite subgroup `K` of `ℍˣ` and a subgroup `H ⊇ [K, K]`, up to
simultaneous conjugacy:
* `cyc m p`: `(C_m, C_{m/p})`, `p ∣ m`;
* `dic m h`: `(D_m, H)` with `H = C_m, C_{2m}, D_{m/2}, D_m`;
* `tet b`: `(T, D₂)`, `(T, T)`;
* `oct b`: `(O, T)`, `(O, O)`;
* `ico`: `(I, I)`. -/
inductive QPair
  | cyc (m p : ℕ)
  | dic (m : ℕ) (h : DicSub)
  | tet (full : Bool)
  | oct (full : Bool)
  | ico
  deriving DecidableEq

namespace QPair

/-- The group `K`. -/
def qgroup : QPair → QGroup
  | cyc m _ => .cyc m
  | dic m _ => .dic m
  | tet _ => .tet
  | oct _ => .oct
  | ico => .ico

/-- The group `K`. -/
noncomputable def K (κ : QPair) : Subgroup ℍˣ := κ.qgroup.sub

/-- The group `H`. -/
noncomputable def H : QPair → Subgroup ℍˣ
  | cyc m p => cyclicQ (m / p)
  | dic m .cm => cyclicQ m
  | dic m .c2m => cyclicQ (2 * m)
  | dic m .half => dicyclicQ (m / 2)
  | dic m .full => dicyclicQ m
  | tet false => dicyclicQ 2
  | tet true => cohenT
  | oct false => cohenT
  | oct true => cohenO
  | ico => cohenI

/-- The admissible parameters. -/
def Valid : QPair → Prop
  | cyc m p => 1 ≤ m ∧ p ∣ m
  | dic m h => 2 ≤ m ∧ (h = .half → Even m) ∧ (h = .c2m → m ≠ 2)
  | _ => True

/-- `H = K`. -/
def IsFull : QPair → Prop
  | cyc _ p => p = 1
  | dic _ h => h = .full
  | tet b => b = true
  | oct b => b = true
  | ico => True

theorem qgroup_valid {κ : QPair} (hκ : κ.Valid) : κ.qgroup.Valid := by
  cases κ with
  | cyc m p => exact hκ.1
  | dic m h => exact hκ.1
  | _ => trivial

theorem finite_K {κ : QPair} (hκ : κ.Valid) : Finite κ.K := QGroup.finite_sub (qgroup_valid hκ)

theorem cyclicQ_le_of_dvd {a b : ℕ} (h : a ∣ b) : cyclicQ a ≤ cyclicQ b := by
  rintro x ⟨c, hc, hx⟩
  obtain ⟨k, rfl⟩ := h
  exact ⟨c, by rw [pow_mul, hc, one_pow], hx⟩

theorem H_le_K {κ : QPair} (hκ : κ.Valid) : κ.H ≤ κ.K := by
  cases κ with
  | cyc m p => exact cyclicQ_le_of_dvd (Nat.div_dvd_of_dvd hκ.2)
  | dic m h =>
    have hm : 0 < m := by have := hκ.1; omega
    cases h with
    | cm => exact fun x hx => cyclicQ_le_dicyclicQ m (cyclicQ_le_two_mul hx)
    | c2m => exact cyclicQ_le_dicyclicQ m
    | half => exact dicyclicQ_half_le (hκ.2.1 rfl)
    | full => exact le_rfl
  | tet b => cases b with
    | false => exact dicyclicQ_two_le_cohenT
    | true => exact le_rfl
  | oct b => cases b with
    | false => exact cohenT_le_cohenO
    | true => exact le_rfl
  | ico => exact le_rfl

theorem commutator_le_H {κ : QPair} (hκ : κ.Valid) : ⁅κ.K, κ.K⁆ ≤ κ.H := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [commutatorElement_def]
  cases κ with
  | cyc m p =>
    rw [QGroup.comm_cyclicQ m x hx y hy, show y * x * x⁻¹ * y⁻¹ = 1 by group]
    exact one_mem _
  | dic m h =>
    have hm : 0 < m := by have := hκ.1; omega
    have hc := commutator_mem_cyclicQ hm hx hy
    cases h with
    | cm => exact hc
    | c2m => exact cyclicQ_le_two_mul hc
    | half =>
      have he := hκ.2.1 rfl
      have : cyclicQ m ≤ dicyclicQ (m / 2) := by
        have := cyclicQ_le_dicyclicQ (m / 2)
        rwa [Nat.two_mul_div_two_of_even he] at this
      exact this hc
    | full => exact cyclicQ_le_dicyclicQ m (cyclicQ_le_two_mul hc)
  | tet b =>
    have hc := commutator_mem_dicyclicQ_two hx hy
    cases b with
    | false => exact hc
    | true => exact dicyclicQ_two_le_cohenT hc
  | oct b =>
    have hc := commutator_mem_cohenT hx hy
    cases b with
    | false => exact hc
    | true => exact cohenT_le_cohenO hc
  | ico =>
    exact cohenI.mul_mem (cohenI.mul_mem (cohenI.mul_mem hx hy) (cohenI.inv_mem hx))
      (cohenI.inv_mem hy)

/-! #### Auxiliary facts -/

theorem map_conj_eq_of_iff {K K' : Subgroup ℍˣ} {r : ℍˣ} (h : ∀ z, r * z * r⁻¹ ∈ K' ↔ z ∈ K) :
    K.map (MulAut.conj r).toMonoidHom = K' := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h z).mpr hz
  · intro hx
    refine ⟨r⁻¹ * x * r, (h _).mp (by simpa [mul_assoc] using hx), ?_⟩
    simp [mul_assoc]

theorem eq_cyclicQ_card {H : Subgroup ℍˣ} {m : ℕ} (hm : 0 < m) (hH : H ≤ cyclicQ m) :
    H = cyclicQ (Nat.card H) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hfin : Finite (cyclicQ m) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hH)
  have hpos : 0 < Nat.card H := Nat.card_pos
  have : NeZero (Nat.card H) := ⟨hpos.ne'⟩
  have hle : H ≤ cyclicQ (Nat.card H) := by
    intro x hx
    obtain ⟨c, -, hxc⟩ := hH hx
    refine ⟨c, ?_, hxc⟩
    have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    have h2 : x ^ Nat.card H = 1 := by
      have := congrArg Subtype.val h1
      rwa [Subgroup.coe_pow] at this
    have h3 := congrArg (fun q : ℍˣ => (q : ℍ)) h2
    simp only [Units.val_pow_eq_pow_val, hxc, Units.val_one] at h3
    refine coeComplex_inj ?_
    rw [coeComplex_one, ← h3]
    clear h3 h2 h1
    induction Nat.card H with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ← ih, coeComplex_mul]
  have : Finite (cyclicQ (Nat.card H)) :=
    Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_cyclicQ])

theorem normal_of_commutator_le {K H : Subgroup ℍˣ} (hHK : H ≤ K) (hKH : ⁅K, K⁆ ≤ H) :
    ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H := by
  intro k hk h hh
  have hc := hKH (Subgroup.commutator_mem_commutator hk (hHK hh))
  rw [commutatorElement_def] at hc
  have := H.mul_mem hc hh
  simpa [mul_assoc] using this

theorem cyclicQ_le_commutator {m : ℕ} (hm : 0 < m) :
    cyclicQ m ≤ ⁅dicyclicQ m, dicyclicQ m⁆ := by
  have hz : Subgroup.zpowers (ωD m ^ 2) = cyclicQ m := by
    have : NeZero m := ⟨hm.ne'⟩
    have : Finite (cyclicQ m) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ?_) ?_
    · exact ⟨ωc m ^ 2, by rw [← pow_mul, ωc_pow hm], by
        rw [Units.val_pow_eq_pow_val, val_ωD, pow_two, pow_two, coe_mul_coe]⟩
    · rw [card_cyclicQ, card_zpowers_ωD_pow hm two_pos (dvd_mul_right 2 m)]
      omega
  rw [← hz, Subgroup.zpowers_le]
  have hc := Subgroup.commutator_mem_commutator (kD_mem m) (ωD_mem hm)
  rw [commutatorElement_def] at hc
  have h1 := kD_mul_ωD_zpow (m := m) hm 1
  rw [zpow_one, zpow_neg, zpow_one] at h1
  have : kD * ωD m * kD⁻¹ * (ωD m)⁻¹ = (ωD m ^ 2)⁻¹ := by
    rw [h1]; group
  rw [this] at hc
  simpa using Subgroup.inv_mem _ hc

theorem cyclicQ_cases {m : ℕ} (hm : 0 < m) {H : Subgroup ℍˣ} (hmH : cyclicQ m ≤ H)
    (hH : H ≤ cyclicQ (2 * m)) : H = cyclicQ m ∨ H = cyclicQ (2 * m) := by
  by_cases hω : ωD m ∈ H
  · right
    refine le_antisymm hH fun t ht => ?_
    obtain ⟨c, hc, rfl | rfl⟩ := cyclicQ_two_mul_cases hm ht
    · exact hmH hc
    · exact H.mul_mem (hmH hc) hω
  · left
    refine le_antisymm (fun t ht => ?_) hmH
    obtain ⟨c, hc, rfl | rfl⟩ := cyclicQ_two_mul_cases hm (hH ht)
    · exact hc
    · exact absurd (by simpa using H.mul_mem (H.inv_mem (hmH hc)) ht) hω

theorem conj_ωu_kD : ωu⁻¹ * kD * ωu⁻¹⁻¹ = iu := by
  apply Units.ext
  rw [inv_inv, Units.val_mul, Units.val_mul, val_ωu_inv, val_kD, val_ωu, val_iu]
  ext <;> simp [qk] <;> norm_num

theorem finite_dicyclicQ_two : Finite (dicyclicQ 2) :=
  Nat.finite_of_card_ne_zero (by rw [card_dicyclicQ_two]; omega)

theorem map_ωu_dicyclicQ_two :
    (dicyclicQ 2).map (MulAut.conj ωu⁻¹).toMonoidHom = dicyclicQ 2 := by
  have := finite_dicyclicQ_two
  refine (Subgroup.eq_of_le_of_card_ge ?_ (by rw [card_map_conj])).symm |>.symm
  rintro _ ⟨x, hx, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine mem_dicyclicQ_two_of_re ?_ ?_
  · exact cohenT.mul_mem (cohenT.mul_mem (cohenT.inv_mem ωu_mem_cohenT)
      (dicyclicQ_two_le_cohenT hx)) (cohenT.inv_mem (cohenT.inv_mem ωu_mem_cohenT))
  · rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val (ωu⁻¹), re_conj _ _ (ωu⁻¹).ne_zero]
    exact re_of_mem_dicyclicQ_two hx

theorem cyclicQ_four_eq : cyclicQ 4 = Subgroup.zpowers iu := by
  have : Finite (cyclicQ 4) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
  refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ?_) ?_).symm
  · rw [← ωD_two_eq_iu]; exact ωD_mem_cyclicQ two_pos
  · rw [card_cyclicQ, ← ωD_two_eq_iu, ← pow_one (ωD 2),
      card_zpowers_ωD_pow two_pos one_pos (by norm_num)]
    norm_num

theorem map_ωu_dicyclicQ_one :
    (dicyclicQ 1).map (MulAut.conj ωu⁻¹).toMonoidHom = cyclicQ (2 * 2) := by
  rw [dicyclicQ_one_eq, MonoidHom.map_zpowers, show 2 * 2 = 4 from rfl, cyclicQ_four_eq]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [conj_ωu_kD]

theorem not_commutator_cohenO_le : ¬ ⁅cohenO, cohenO⁆ ≤ dicyclicQ 2 := by
  intro h
  have hη : ηu ∈ cohenO := Subgroup.subset_closure (Or.inr rfl)
  have hω : ωu ∈ cohenO := cohenT_le_cohenO ωu_mem_cohenT
  have hc := h (Subgroup.commutator_mem_commutator hη hω)
  rw [commutatorElement_def, ηu_conj_ωu] at hc
  have hre := re_of_mem_dicyclicQ_two hc
  have : ((ωu ^ 2 * iu⁻¹ * ωu⁻¹ : ℍˣ) : ℍ).re = 1 / 2 := by
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, val_ωu_inv,
      Units.val_inv_eq_inv_val, val_ωu, val_iu]
    simp [pow_two, Quaternion.inv_def, Quaternion.normSq_def']
    norm_num
  rw [this] at hre
  norm_num at hre

theorem map_conj_one (K : Subgroup ℍˣ) : K.map (MulAut.conj (1 : ℍˣ)).toMonoidHom = K :=
  map_conj_eq_of_iff fun z => by simp

theorem map_conj_mul (K : Subgroup ℍˣ) (a b : ℍˣ) :
    K.map (MulAut.conj (a * b)).toMonoidHom =
      (K.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  exact MonoidHom.ext fun x => by simp [mul_assoc]

theorem not_commutator_le_cyclicQ_two {K : Subgroup ℍˣ}
    (hK : ¬ ∀ a ∈ K, ∀ b ∈ K, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2) : ¬ ⁅K, K⁆ ≤ cyclicQ 2 :=
  fun h => hK fun _ ha _ hb => sq_comm_of_commutator_le h ha hb

/-- The pairs over a fixed group `K` of the list. -/
theorem exists_aux {q : QGroup} (hq : q.Valid) {H : Subgroup ℍˣ} (hH : H ≤ q.sub)
    (hc : ⁅q.sub, q.sub⁆ ≤ H) :
    ∃ κ : QPair, κ.Valid ∧ ∃ s : ℍˣ, q.sub.map (MulAut.conj s).toMonoidHom = κ.K ∧
      H.map (MulAut.conj s).toMonoidHom = κ.H := by
  cases q with
  | cyc m =>
    have hm : 0 < m := hq
    have : NeZero m := ⟨hm.ne'⟩
    have hH' := eq_cyclicQ_card hm hH
    have hdvd : Nat.card H ∣ m := by
      have : Finite (cyclicQ m) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
      have : Nat.card H ∣ Nat.card (cyclicQ m) := Subgroup.card_dvd_of_le hH
      rwa [card_cyclicQ] at this
    refine ⟨.cyc m (m / Nat.card H), ⟨hm, Nat.div_dvd_of_dvd hdvd⟩, 1, map_conj_one _, ?_⟩
    rw [map_conj_one]
    change H = cyclicQ (m / (m / Nat.card H))
    rw [Nat.div_div_self hdvd hm.ne']
    exact hH'
  | dic m =>
    have hm2 : 2 ≤ m := hq
    have hm : 0 < m := by omega
    have hmH : cyclicQ m ≤ H := (cyclicQ_le_commutator hm).trans hc
    have hω : ∀ X : Subgroup ℍˣ, (X.map (MulAut.conj ωu⁻¹).toMonoidHom).map
        (MulAut.conj ωu).toMonoidHom = X := fun X => by
      rw [← map_conj_mul, mul_inv_cancel, map_conj_one]
    by_cases hHC : H ≤ cyclicQ (2 * m)
    · rcases cyclicQ_cases hm hmH hHC with rfl | rfl
      · exact ⟨.dic m .cm, ⟨hm2, by simp, by simp⟩, 1, map_conj_one _, map_conj_one _⟩
      · by_cases h2 : m = 2
        · subst h2
          refine ⟨.dic 2 .half, ⟨le_rfl, fun _ => even_two, by simp⟩, ωu, ?_, ?_⟩
          · change (dicyclicQ 2).map _ = dicyclicQ 2
            conv_lhs => rw [← map_ωu_dicyclicQ_two]
            exact hω _
          · change (cyclicQ (2 * 2)).map _ = dicyclicQ 1
            rw [← map_ωu_dicyclicQ_one]
            exact hω _
        · exact ⟨.dic m .c2m, ⟨hm2, by simp, fun _ => h2⟩, 1, map_conj_one _, map_conj_one _⟩
    · rcases dicyclicQ_H_cases hm hmH hH hHC with rfl | ⟨he, ρ, hρ, hρρ, hiff⟩
      · exact ⟨.dic m .full, ⟨hm2, by simp, by simp⟩, 1, map_conj_one _, map_conj_one _⟩
      · have h4 : 0 < 4 * m := by omega
        have hHρ : H.map (MulAut.conj ρ⁻¹).toMonoidHom = dicyclicQ (m / 2) :=
          map_conj_eq_of_iff fun z => by
            rw [← hiff]; simp [mul_assoc]
        have hDρ : (dicyclicQ m).map (MulAut.conj ρ⁻¹).toMonoidHom = dicyclicQ m :=
          map_conj_eq_of_iff fun z =>
            (conj_mem_dicyclicQ_iff h4 (inv_mem hρ)
              (by rw [← mul_inv_rev]; exact inv_mem hρρ) z).symm
        exact ⟨.dic m .half, ⟨hm2, fun _ => he, by simp⟩, ρ⁻¹, hDρ, hHρ⟩
  | tet =>
    rcases normal_cohenT hH (normal_of_commutator_le hH hc) with rfl | rfl | rfl | rfl
    · exact absurd (hc.trans bot_le) (not_commutator_le_cyclicQ_two cohenT_not_sq_comm)
    · exact absurd hc (not_commutator_le_cyclicQ_two cohenT_not_sq_comm)
    · exact ⟨.tet false, trivial, 1, map_conj_one _, map_conj_one _⟩
    · exact ⟨.tet true, trivial, 1, map_conj_one _, map_conj_one _⟩
  | oct =>
    rcases normal_cohenO hH (normal_of_commutator_le hH hc) with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hc.trans bot_le) (not_commutator_le_cyclicQ_two cohenO_not_sq_comm)
    · exact absurd hc (not_commutator_le_cyclicQ_two cohenO_not_sq_comm)
    · exact absurd hc not_commutator_cohenO_le
    · exact ⟨.oct false, trivial, 1, map_conj_one _, map_conj_one _⟩
    · exact ⟨.oct true, trivial, 1, map_conj_one _, map_conj_one _⟩
  | ico =>
    rcases normal_cohenI hH (normal_of_commutator_le hH hc) with rfl | rfl | rfl
    · exact absurd (hc.trans bot_le) (not_commutator_le_cyclicQ_two cohenI_not_sq_comm)
    · exact absurd hc (not_commutator_le_cyclicQ_two cohenI_not_sq_comm)
    · exact ⟨.ico, trivial, 1, map_conj_one _, map_conj_one _⟩

/-- **Every pair `(K, H)` with `K` finite and `[K, K] ≤ H ≤ K` is conjugate to a pair of the
list.** -/
theorem exists_conj {K H : Subgroup ℍˣ} [Finite K] (hHK : H ≤ K) (hKH : ⁅K, K⁆ ≤ H) :
    ∃ κ : QPair, κ.Valid ∧ ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = κ.K ∧
      H.map (MulAut.conj r).toMonoidHom = κ.H := by
  obtain ⟨q, hq, r, hr⟩ := QGroup.exists_conj K
  have hH : H.map (MulAut.conj r).toMonoidHom ≤ q.sub := hr ▸ Subgroup.map_mono hHK
  have hc : ⁅q.sub, q.sub⁆ ≤ H.map (MulAut.conj r).toMonoidHom := by
    rw [← hr, ← Subgroup.map_commutator]; exact Subgroup.map_mono hKH
  obtain ⟨κ, hκ, s, hs1, hs2⟩ := exists_aux hq hH hc
  exact ⟨κ, hκ, s * r, by rw [map_conj_mul, hr, hs1], by rw [map_conj_mul, hs2]⟩

/-- The order of `H`. -/
def cardH : QPair → ℕ
  | cyc m p => m / p
  | dic m .cm => m
  | dic m .c2m => 2 * m
  | dic m .half => 4 * (m / 2)
  | dic m .full => 4 * m
  | tet false => 8
  | tet true => 24
  | oct false => 24
  | oct true => 48
  | ico => 120

theorem card_H {κ : QPair} (hκ : κ.Valid) : Nat.card κ.H = κ.cardH := by
  cases κ with
  | cyc m p =>
    obtain ⟨hm, hpm⟩ := hκ
    have hp : 0 < p := Nat.pos_of_dvd_of_pos hpm hm
    have : NeZero (m / p) := ⟨(Nat.div_pos (Nat.le_of_dvd hm hpm) hp).ne'⟩
    exact card_cyclicQ _
  | dic m h =>
    have hm : 0 < m := by have := hκ.1; omega
    cases h with
    | cm => have : NeZero m := ⟨hm.ne'⟩; exact card_cyclicQ _
    | c2m => have : NeZero (2 * m) := ⟨by omega⟩; exact card_cyclicQ _
    | half => exact card_dicyclicQ (by obtain ⟨k, hk⟩ := hκ.2.1 rfl; have := hκ.1; omega)
    | full => exact card_dicyclicQ hm
  | tet b => cases b with
    | false => exact card_dicyclicQ_two
    | true => exact card_cohenT
  | oct b => cases b with
    | false => exact card_cohenT
    | true => exact card_cohenO
  | ico => exact card_cohenI

/-- **Distinct pairs of the list are not conjugate.** -/
theorem eq_of_conj {κ κ' : QPair} (hκ : κ.Valid) (hκ' : κ'.Valid) {r : ℍˣ}
    (hK : κ.K.map (MulAut.conj r).toMonoidHom = κ'.K)
    (hH : κ.H.map (MulAut.conj r).toMonoidHom = κ'.H) : κ = κ' := by
  have hq := QGroup.eq_of_conj (qgroup_valid hκ) (qgroup_valid hκ') hK
  have hcard : κ.cardH = κ'.cardH := by
    rw [← card_H hκ, ← card_H hκ', ← hH, card_map_conj]
  have hcomm : (∀ a ∈ κ.H, ∀ b ∈ κ.H, a * b = b * a) ↔ ∀ a ∈ κ'.H, ∀ b ∈ κ'.H, a * b = b * a := by
    rw [← QGroup.comm_map_conj r, hH]
  cases κ <;> cases κ' <;> simp only [qgroup, QGroup.cyc.injEq, QGroup.dic.injEq,
    reduceCtorEq] at hq
  · case cyc.cyc m p m' p' =>
    subst hq
    obtain ⟨hm, hpm⟩ := hκ
    obtain ⟨-, hpm'⟩ := hκ'
    simp only [cardH] at hcard
    have hm0 : m ≠ 0 := by omega
    rw [← Nat.div_div_self hpm hm0, hcard, Nat.div_div_self hpm' hm0]
  · case dic.dic m h m' h' =>
    subst hq
    have hm2 := hκ.1
    cases h <;> cases h' <;> simp only [cardH] at hcard <;> try rfl
    all_goals first
      | omega
      | (obtain ⟨k, hk⟩ := hκ.2.1 rfl; omega)
      | (obtain ⟨k, hk⟩ := hκ'.2.1 rfl; omega)
      | (exfalso
         have h2 := hκ.2.2 rfl
         obtain ⟨k, hk⟩ := hκ'.2.1 rfl
         exact QGroup.not_comm (q := .dic (m / 2)) (by simp [QGroup.Valid]; omega) id
           (hcomm.mp (QGroup.comm_cyclicQ _)))
      | (exfalso
         have h2 := hκ'.2.2 rfl
         obtain ⟨k, hk⟩ := hκ.2.1 rfl
         exact QGroup.not_comm (q := .dic (m / 2)) (by simp [QGroup.Valid]; omega) id
           (hcomm.mpr (QGroup.comm_cyclicQ _)))
  · case tet.tet b b' => cases b <;> cases b' <;> simp_all [cardH]
  · case oct.oct b b' => cases b <;> cases b' <;> simp_all [cardH]
  · rfl

end QPair

end SymplecticReflectionGroup
