/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyMonoPairs

/-!
# The irredundant list of rank-two groups

The list `IsCohenRankTwo` contains conjugate groups:
`G_n(1, n, n) ~ G_{2n}(2, n, 4n)` for odd `n`, `G_2(1, 1, 1) ~ G(D₂, ⟨k⟩)`, and
`G(D_m, ⟨C_m, k⟩) ~ G(D_m, ⟨C_m, ω k⟩)` for even `m`. The list `IsCohenRankTwoCanon` leaves out one
group of each pair (the conjugacies are proved in `CohenConjugacyRankTwoComplete`). Two groups of
this list are conjugate only if they are equal.

This serves the non-conjugacy of the groups of rank two
(`SymplecticReflectionGroup.IsCohenRankTwoCanon.eq_of_conj`) in the classification up to
conjugacy (`SymplecticReflectionGroup.cohen_classification`). The arguments are our own.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

/-- The parameters of the groups `G_m(a, b, r)` in the irredundant list: those of
`IsCohenRankTwo` without `G_2(1, 1, 1)` and `G_{2b}(2, b, 4b)`. -/
def DicCanon (m a b r : ℕ) : Prop :=
  2 ≤ m ∧ 0 < a ∧ a ≤ b ∧ a ∣ m ∧ b ∣ m ∧ Nat.Coprime a b ∧
    (r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) ∧ ¬ (b = m ∧ r = 2 * m) ∧
    ¬ (m = 2 ∧ r = 1) ∧ ¬ (a = 2 ∧ m = 2 * b ∧ r = 2 * m)

/-- **The irredundant list of rank-two groups `G(A)`.** -/
def IsCohenRankTwoCanon (B : Subgroup (ℍˣ × ℍˣ)) : Prop :=
  (∃ m a b r : ℕ, DicCanon m a b r ∧ B = dicPairs m a b r) ∨
  (∃ (m : ℕ) (hn : ∀ t ∈ dicyclicQ m, ∀ h ∈ dicyclicQ m, t * h * t⁻¹ ∈ dicyclicQ m)
    (hc : ∀ x ∈ dicyclicQ m, ∀ y ∈ dicyclicQ m, x * y * x⁻¹ * y⁻¹ ∈ dicyclicQ m),
    2 ≤ m ∧ B = khPairs (dicyclicQ m) (dicyclicQ m) hn hc) ∨
  (∃ (m : ℕ) (hn : ∀ t ∈ dicyclicQ m, ∀ h ∈ dicyclicQ (m / 2), t * h * t⁻¹ ∈ dicyclicQ (m / 2))
    (hc : ∀ x ∈ dicyclicQ m, ∀ y ∈ dicyclicQ m, x * y * x⁻¹ * y⁻¹ ∈ dicyclicQ (m / 2)),
    2 ≤ m ∧ Even m ∧ B = khPairs (dicyclicQ m) (dicyclicQ (m / 2)) hn hc) ∨
  B = signedGraph o₀u ∨ B = tD2Pairs ∨ B = tTPairs ∨
  B = signedGraphK cohenO 1 ∨ B = dPairs ∨
  (∃ hn hc, B = khPairs cohenO cohenT hn hc) ∨ (∃ hn hc, B = khPairs cohenO cohenO hn hc) ∨
  B = galPairs ∨ B = signedGraphK cohenI 1 ∨ B = galPairsC2 ∨
  (∃ hn hc, B = khPairs cohenI cohenI hn hc)

/-! ### Profiles -/

/-- `K` has an element of order `|K|/2`. -/
def HalfK (K : Subgroup ℍˣ) : Prop := ∃ x ∈ K, ∀ n : ℕ, x ^ n = 1 ↔ Nat.card K ∣ 2 * n

theorem halfK_map_conj {K : Subgroup ℍˣ} (r : ℍˣ) :
    HalfK (K.map (MulAut.conj r).toMonoidHom) ↔ HalfK K := by
  rw [HalfK, HalfK, Subgroup.card_map_of_injective (MulAut.conj r).injective]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    refine ⟨x, hx, fun n => ?_⟩
    rw [← h n]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, conj_pow]
    constructor
    · intro h1; rw [h1]; group
    · intro h1
      have : x ^ n = r⁻¹ * (r * x ^ n * r⁻¹) * r := by group
      rw [this, h1]; group
  · rintro ⟨x, hx, h⟩
    refine ⟨_, ⟨x, hx, rfl⟩, fun n => ?_⟩
    rw [← h n]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, conj_pow]
    constructor
    · intro h1
      have : x ^ n = r⁻¹ * (r * x ^ n * r⁻¹) * r := by group
      rw [this, h1]; group
    · intro h1; rw [h1]; group

theorem halfK_dicyclicQ {m : ℕ} (hm : 0 < m) : HalfK (dicyclicQ m) :=
  ⟨ωD m, ωD_mem hm, fun n => by
    rw [ωD_pow_eq_one_iff hm, card_dicyclicQ hm, show 4 * m = 2 * (2 * m) by ring]
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).symm⟩

theorem not_halfK {K : Subgroup ℍˣ} {E : Finset ℕ} (hK : ∀ x ∈ K, ∃ e ∈ E, x ^ e = 1)
    (hE : ∀ e ∈ E, ¬ Nat.card K ∣ 2 * e) : ¬ HalfK K := by
  rintro ⟨x, hx, h⟩
  obtain ⟨e, he, hxe⟩ := hK x hx
  exact hE e he ((h e).mp hxe)

theorem not_halfK_cohenT : ¬ HalfK cohenT :=
  not_halfK (E := {4, 6}) (fun x hx => (pow_of_mem_cohenT hx).elim
    (fun h => ⟨4, by simp, h⟩) (fun h => ⟨6, by simp, h⟩))
    (by rw [card_cohenT]; intro e he; simp at he; rcases he with rfl | rfl <;> norm_num)

theorem not_halfK_cohenO : ¬ HalfK cohenO :=
  not_halfK (E := {4, 6, 8}) (fun x hx => by
    rcases pow_of_mem_cohenO hx with h | h | h
    · exact ⟨4, by simp, h⟩
    · exact ⟨6, by simp, h⟩
    · exact ⟨8, by simp, h⟩)
    (by rw [card_cohenO]; intro e he; simp at he; rcases he with rfl | rfl | rfl <;> norm_num)

theorem not_halfK_cohenI : ¬ HalfK cohenI :=
  not_halfK (E := {4, 6, 10}) (fun x hx => by
    rcases pow_of_mem_cohenI hx with h | h | h
    · exact ⟨4, by simp, h⟩
    · exact ⟨6, by simp, h⟩
    · exact ⟨10, by simp, h⟩)
    (by rw [card_cohenI]; intro e he; simp at he; rcases he with rfl | rfl | rfl <;> norm_num)

theorem comap_inl_khPairs {K H : Subgroup ℍˣ} {hn : ∀ t ∈ K, ∀ h ∈ H, t * h * t⁻¹ ∈ H}
    {hc : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ H} (hHK : H ≤ K) :
    (khPairs K H hn hc).comap (MonoidHom.inl ℍˣ ℍˣ) = H := by
  ext h
  change (h ∈ K ∧ (1 : ℍˣ) ∈ K ∧ h * 1 ∈ H) ↔ h ∈ H
  rw [mul_one]
  exact ⟨fun h => h.2.2, fun hh => ⟨hHK hh, K.one_mem, hh⟩⟩

/-- The profile `(|K|, |H|, K has an element of order |K|/2)` of a group of pairs. -/
def Prof (B : Subgroup (ℍˣ × ℍˣ)) (κ η : ℕ) (half : Prop) : Prop :=
  Nat.card (B.map (MonoidHom.fst ℍˣ ℍˣ)) = κ ∧ Nat.card (B.comap (MonoidHom.inl ℍˣ ℍˣ)) = η ∧
    (HalfK (B.map (MonoidHom.fst ℍˣ ℍˣ)) ↔ half)

theorem prof_of {B : Subgroup (ℍˣ × ℍˣ)} {K H : Subgroup ℍˣ} (hK : B.map (MonoidHom.fst ℍˣ ℍˣ) = K)
    (hH : B.comap (MonoidHom.inl ℍˣ ℍˣ) = H) {half : Prop} (hh : HalfK K ↔ half) :
    Prof B (Nat.card K) (Nat.card H) half := by
  rw [Prof, hK, hH]; exact ⟨rfl, rfl, hh⟩

theorem comap_inl_eq {B : Subgroup (ℍˣ × ℍˣ)} {H : Subgroup ℍˣ} (h : ∀ x, (x, 1) ∈ B ↔ x ∈ H) :
    B.comap (MonoidHom.inl ℍˣ ℍˣ) = H := by
  ext x; exact h x

theorem pm_subgroup_iff (h : ℍˣ) : h ∈ cyclicQ 2 ↔ h = 1 ∨ h = -1 := mem_cyclicQ_two_iff

theorem prof_dicPairs {m a b r : ℕ} (hm : 2 ≤ m) (ham : a ∣ m) (hbm : b ∣ m)
    (hcop : Nat.Coprime a b) (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) :
    Prof (dicPairs m a b r) (4 * m) (2 * m / r) True := by
  have hm0 : 0 < m := by omega
  have habm : a * b ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ham hbm
  have hr' : r = 2 * (a * b) ∨ r = a * b := hr.imp id (·.1)
  have hrpos : 0 < r := by
    have : 0 < a * b := Nat.pos_of_dvd_of_pos habm hm0
    omega
  have hrm : r ∣ 2 * m := by
    rcases hr' with rfl | rfl
    · exact Nat.mul_dvd_mul_left 2 habm
    · exact habm.trans (Nat.dvd_mul_left m 2)
  have := prof_of (map_fst_dicPairs (r := r) hm0 hcop)
    (comap_inl_eq (H := Subgroup.zpowers (ωD m ^ r)) (mem_H_dicPairs hm0 ham hbm hcop hr'))
    (half := True) (by simp [halfK_dicyclicQ hm0])
  rwa [card_dicyclicQ hm0, card_zpowers_ωD_pow hm0 hrpos hrm] at this

theorem prof_khDD {m : ℕ} (hm : 2 ≤ m) {hn hc} :
    Prof (khPairs (dicyclicQ m) (dicyclicQ m) hn hc) (4 * m) (4 * m) True := by
  have hm0 : 0 < m := by omega
  have := prof_of (map_fst_khPairs (hn := hn) (hc := hc)) (comap_inl_khPairs (hn := hn) (hc := hc) le_rfl) (half := True)
    (by simp [halfK_dicyclicQ hm0])
  rwa [card_dicyclicQ hm0] at this

theorem dicyclicQ_half_le {m : ℕ} (hm : Even m) : dicyclicQ (m / 2) ≤ dicyclicQ m := by
  rintro x ⟨c, hc, hx⟩
  refine ⟨c, ?_, hx⟩
  obtain ⟨k, rfl⟩ := hm
  rw [show (k + k) / 2 = k by omega] at hc
  rw [show 2 * (k + k) = 2 * k * 2 by ring, pow_mul, hc, one_pow]

theorem prof_khDQ {m : ℕ} (hm : 2 ≤ m) (he : Even m) {hn hc} :
    Prof (khPairs (dicyclicQ m) (dicyclicQ (m / 2)) hn hc) (4 * m) (2 * m) True := by
  have hm0 : 0 < m := by omega
  have := prof_of (map_fst_khPairs (hn := hn) (hc := hc)) (comap_inl_khPairs (hn := hn) (hc := hc) (dicyclicQ_half_le he)) (half := True)
    (by simp [halfK_dicyclicQ hm0])
  rwa [card_dicyclicQ hm0, card_dicyclicQ (by omega : 0 < m / 2),
    show 4 * (m / 2) = 2 * m by obtain ⟨k, rfl⟩ := he; omega] at this

theorem prof_signedGraph : Prof (signedGraph o₀u) 24 2 False := by
  have := prof_of (map_fst_signedGraph _) (comap_inl_eq (H := cyclicQ 2)
    (fun x => by rw [pm_signedGraph, pm_subgroup_iff])) (half := False)
    (by simp [not_halfK_cohenT])
  rwa [card_cohenT, card_eq_two_of_pm pm_subgroup_iff] at this

theorem prof_tD2Pairs : Prof tD2Pairs 24 8 False := by
  have := prof_of map_fst_tD2Pairs (comap_inl_eq (H := dicyclicQ 2) (fun x => by
    change (x ∈ cohenT ∧ (1 : ℍˣ) ∈ cohenT ∧ x * 1 ∈ dicyclicQ 2) ↔ _
    rw [mul_one]
    exact ⟨fun h => h.2.2, fun h => ⟨dicyclicQ_two_le_cohenT h, cohenT.one_mem, h⟩⟩))
    (half := False) (by simp [not_halfK_cohenT])
  rwa [card_cohenT, card_dicyclicQ_two] at this

theorem prof_tTPairs : Prof tTPairs 24 24 False := by
  have := prof_of map_fst_tTPairs (comap_inl_eq (H := cohenT) (fun x => by
    change (x ∈ cohenT ∧ (1 : ℍˣ) ∈ cohenT) ↔ _
    exact ⟨fun h => h.1, fun h => ⟨h, cohenT.one_mem⟩⟩))
    (half := False) (by simp [not_halfK_cohenT])
  rwa [card_cohenT] at this

theorem prof_signedGraphK_cohenO : Prof (signedGraphK cohenO 1) 48 2 False := by
  have := prof_of (map_fst_signedGraphK _ _) (comap_inl_eq (H := cyclicQ 2)
    (fun x => by rw [pm_signedGraphK neg_one_mem_cohenO, pm_subgroup_iff])) (half := False)
    (by simp [not_halfK_cohenO])
  rwa [card_cohenO, card_eq_two_of_pm pm_subgroup_iff] at this

theorem prof_dPairs : Prof dPairs 48 8 False := by
  have hle : dicyclicQ 2 ≤ cohenO := dicyclicQ_two_le_cohenT.trans cohenT_le_cohenO
  have := prof_of map_fst_dPairs (comap_inl_eq (H := dicyclicQ 2) (fun x => by
    change (x ∈ cohenO ∧ (1 : ℍˣ) ∈ cohenO ∧ x⁻¹ * 1 ∈ dicyclicQ 2) ↔ _
    rw [mul_one, inv_mem_iff]
    exact ⟨fun h => h.2.2, fun h => ⟨hle h, cohenO.one_mem, h⟩⟩))
    (half := False) (by simp [not_halfK_cohenO])
  rwa [card_cohenO, card_dicyclicQ_two] at this

theorem prof_khOT {hn hc} : Prof (khPairs cohenO cohenT hn hc) 48 24 False := by
  have := prof_of (map_fst_khPairs (hn := hn) (hc := hc)) (comap_inl_khPairs (hn := hn) (hc := hc) cohenT_le_cohenO) (half := False)
    (by simp [not_halfK_cohenO])
  rwa [card_cohenO, card_cohenT] at this

theorem prof_khOO {hn hc} : Prof (khPairs cohenO cohenO hn hc) 48 48 False := by
  have := prof_of (map_fst_khPairs (hn := hn) (hc := hc)) (comap_inl_khPairs (hn := hn) (hc := hc) le_rfl) (half := False)
    (by simp [not_halfK_cohenO])
  rwa [card_cohenO] at this

theorem prof_galPairs : Prof galPairs 120 1 False := by
  have := prof_of map_fst_galPairs (comap_inl_eq (H := ⊥)
    (fun x => by rw [pm_galPairs, Subgroup.mem_bot])) (half := False) (by simp [not_halfK_cohenI])
  rwa [card_cohenI, Subgroup.card_bot] at this

theorem prof_signedGraphK_cohenI : Prof (signedGraphK cohenI 1) 120 2 False := by
  have := prof_of (map_fst_signedGraphK _ _) (comap_inl_eq (H := cyclicQ 2)
    (fun x => by rw [pm_signedGraphK neg_one_mem_cohenI, pm_subgroup_iff])) (half := False)
    (by simp [not_halfK_cohenI])
  rwa [card_cohenI, card_eq_two_of_pm pm_subgroup_iff] at this

theorem prof_galPairsC2 : Prof galPairsC2 120 2 False := by
  have := prof_of map_fst_galPairsC2 (comap_inl_eq (H := cyclicQ 2)
    (fun x => by rw [pm_galPairsC2, pm_subgroup_iff])) (half := False)
    (by simp [not_halfK_cohenI])
  rwa [card_cohenI, card_eq_two_of_pm pm_subgroup_iff] at this

theorem prof_khII {hn hc} : Prof (khPairs cohenI cohenI hn hc) 120 120 False := by
  have := prof_of (map_fst_khPairs (hn := hn) (hc := hc)) (comap_inl_khPairs (hn := hn) (hc := hc) le_rfl) (half := False)
    (by simp [not_halfK_cohenI])
  rwa [card_cohenI] at this

/-- The profile is invariant under conjugation respecting the frame. -/
theorem prof_map_conjPair (B : Subgroup (ℍˣ × ℍˣ)) (r s : ℍˣ) :
    Nat.card ((B.map (conjPair r s)).map (MonoidHom.fst ℍˣ ℍˣ)) =
        Nat.card (B.map (MonoidHom.fst ℍˣ ℍˣ)) ∧
      Nat.card ((B.map (conjPair r s)).comap (MonoidHom.inl ℍˣ ℍˣ)) =
        Nat.card (B.comap (MonoidHom.inl ℍˣ ℍˣ)) ∧
      (HalfK ((B.map (conjPair r s)).map (MonoidHom.fst ℍˣ ℍˣ)) ↔
        HalfK (B.map (MonoidHom.fst ℍˣ ℍˣ))) := by
  obtain ⟨h1, h2⟩ := card_map_conjPair B r s
  refine ⟨h1, h2, ?_⟩
  rw [map_fst_map_conjPair, halfK_map_conj]

/-! ### Groups with `H ⊆ {±1}` -/

theorem iu_ne_pm : iu ≠ 1 ∧ iu ≠ -1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · have := congrArg (fun q : ℍˣ => (q : ℍ).imI) h
    simp [val_iu] at this

/-- **The groups of the list with `H ⊆ {±1}`.** -/
theorem IsCohenRankTwoCanon.isCohenPM {B : Subgroup (ℍˣ × ℍˣ)} (hB : IsCohenRankTwoCanon B)
    (hpm : ∀ h : ℍˣ, (h, 1) ∈ B → h = 1 ∨ h = -1) : IsCohenPM B := by
  have hnot : ∀ h : ℍˣ, (h, 1) ∈ B → h ≠ 1 → h ≠ -1 → False := fun h hh h1 h2 =>
    (hpm h hh).elim h1 h2
  rcases hB with ⟨m, a, b, r, ⟨hm, ha, hab, ham, hbm, hcop, hr, hex, -, hex2⟩, rfl⟩ |
    ⟨m, hn, hc, hm, rfl⟩ | ⟨m, hn, hc, hm, he, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
    ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩ | rfl | rfl | rfl | ⟨hn, hc, rfl⟩
  · -- `ω^r = ±1` forces `r ∈ {m, 2m}`
    have hm0 : 0 < m := by omega
    have habm : a * b ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ham hbm
    have hle : a * b ≤ m := Nat.le_of_dvd hm0 habm
    have hpos : 0 < a * b := Nat.pos_of_dvd_of_pos habm hm0
    have hrle : 0 < r ∧ r ≤ 2 * m := by omega
    refine Or.inl ⟨m, a, b, r, ⟨hm, ha, hab, ham, hbm, hcop, hr, hex, hex2, ?_⟩, rfl⟩
    rcases hpm _ (dicGens_mem₄ (m := m) (a := a) (b := b) (r := r) (l := kD)) with h | h
    · rw [ωD_pow_eq_one_iff hm0] at h
      have := Nat.le_of_dvd hrle.1 h
      exact Or.inr (by omega)
    · rw [← ωD_pow_m hm0, ← zpow_natCast, ← zpow_natCast, ωD_zpow_eq_iff hm0] at h
      obtain ⟨t, ht⟩ := h
      have : t = 0 := by
        rcases lt_trichotomy t 0 with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      subst this
      exact Or.inl (by omega)
  · exact (hnot kD ⟨kD_mem m, one_mem _, by simpa using kD_mem m⟩ kD_ne_one.1 kD_ne_one.2).elim
  · exact (hnot kD ⟨kD_mem m, one_mem _, by simpa using kD_mem (m / 2)⟩ kD_ne_one.1
      kD_ne_one.2).elim
  · exact Or.inr (Or.inl rfl)
  · exact (hnot iu ⟨iu_mem_cohenT, cohenT.one_mem, by simpa using iu_mem_dicyclicQ⟩ iu_ne_pm.1
      iu_ne_pm.2).elim
  · exact (hnot iu ⟨iu_mem_cohenT, cohenT.one_mem⟩ iu_ne_pm.1 iu_ne_pm.2).elim
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact (hnot iu ⟨cohenT_le_cohenO iu_mem_cohenT, cohenO.one_mem,
      by simpa using inv_mem iu_mem_dicyclicQ⟩ iu_ne_pm.1 iu_ne_pm.2).elim
  · exact (hnot iu ⟨cohenT_le_cohenO iu_mem_cohenT, cohenO.one_mem, by simpa using iu_mem_cohenT⟩
      iu_ne_pm.1 iu_ne_pm.2).elim
  · exact (hnot iu ⟨cohenT_le_cohenO iu_mem_cohenT, cohenO.one_mem,
      by simpa using cohenT_le_cohenO iu_mem_cohenT⟩ iu_ne_pm.1 iu_ne_pm.2).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact (hnot iu ⟨iu_mem_cohenI, cohenI.one_mem, by simpa using iu_mem_cohenI⟩ iu_ne_pm.1
      iu_ne_pm.2).elim

/-- The first projection of a group of the list is finite. -/
theorem IsCohenRankTwoCanon.isOfFinOrder {B : Subgroup (ℍˣ × ℍˣ)} (hB : IsCohenRankTwoCanon B) :
    ∀ p ∈ B, IsOfFinOrder p := by
  have hsw : ∀ p ∈ B, p.swap ∈ B := by
    rcases hB with ⟨m, a, b, r, -, rfl⟩ | ⟨m, hn, hc, -, rfl⟩ |
      ⟨m, hn, hc, -, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩ | rfl |
      rfl | rfl | ⟨hn, hc, rfl⟩
    · exact swap_mem_dicPairs m a b r
    all_goals first
      | exact swap_mem_khPairs
      | exact swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq
      | exact swap_mem_tD2Pairs
      | exact swap_mem_tTPairs
      | exact swap_mem_signedGraphK_one neg_one_mem_cohenO
      | exact swap_mem_dPairs
      | exact swap_mem_galPairs
      | exact swap_mem_signedGraphK_one neg_one_mem_cohenI
      | exact swap_mem_galPairsC2
  rcases hB with ⟨m, a, b, r, ⟨hm, -, -, -, -, hcop, -, -, -, -⟩, rfl⟩ | ⟨m, hn, hc, hm, rfl⟩ |
    ⟨m, hn, hc, hm, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩ | rfl |
    rfl | rfl | ⟨hn, hc, rfl⟩
  · have := finite_dicyclicQ (by omega : 0 < m)
    exact isOfFinOrder_of_fst hsw (map_fst_dicPairs (by omega) hcop)
  · have := finite_dicyclicQ (by omega : 0 < m)
    exact isOfFinOrder_of_fst hsw map_fst_khPairs
  · have := finite_dicyclicQ (by omega : 0 < m)
    exact isOfFinOrder_of_fst hsw map_fst_khPairs
  · exact isOfFinOrder_of_fst hsw (map_fst_signedGraph _)
  · exact isOfFinOrder_of_fst hsw map_fst_tD2Pairs
  · exact isOfFinOrder_of_fst hsw map_fst_tTPairs
  · exact isOfFinOrder_of_fst hsw (map_fst_signedGraphK _ _)
  · exact isOfFinOrder_of_fst hsw map_fst_dPairs
  · exact isOfFinOrder_of_fst hsw map_fst_khPairs
  · exact isOfFinOrder_of_fst hsw map_fst_khPairs
  · exact isOfFinOrder_of_fst hsw map_fst_galPairs
  · exact isOfFinOrder_of_fst hsw (map_fst_signedGraphK _ _)
  · exact isOfFinOrder_of_fst hsw map_fst_galPairsC2
  · exact isOfFinOrder_of_fst hsw map_fst_khPairs

/-- The list together with the profiles of its members. -/
theorem IsCohenRankTwoCanon.prof_cases {B : Subgroup (ℍˣ × ℍˣ)} (hB : IsCohenRankTwoCanon B) :
    (∃ m a b r : ℕ, DicCanon m a b r ∧ B = dicPairs m a b r ∧ Prof B (4 * m) (2 * m / r) True) ∨
    (∃ (m : ℕ) (hn : ∀ t ∈ dicyclicQ m, ∀ h ∈ dicyclicQ m, t * h * t⁻¹ ∈ dicyclicQ m)
      (hc : ∀ x ∈ dicyclicQ m, ∀ y ∈ dicyclicQ m, x * y * x⁻¹ * y⁻¹ ∈ dicyclicQ m),
      2 ≤ m ∧ B = khPairs (dicyclicQ m) (dicyclicQ m) hn hc ∧ Prof B (4 * m) (4 * m) True) ∨
    (∃ (m : ℕ) (hn : ∀ t ∈ dicyclicQ m, ∀ h ∈ dicyclicQ (m / 2), t * h * t⁻¹ ∈ dicyclicQ (m / 2))
      (hc : ∀ x ∈ dicyclicQ m, ∀ y ∈ dicyclicQ m, x * y * x⁻¹ * y⁻¹ ∈ dicyclicQ (m / 2)),
      2 ≤ m ∧ Even m ∧ B = khPairs (dicyclicQ m) (dicyclicQ (m / 2)) hn hc ∧
        Prof B (4 * m) (2 * m) True) ∨
    (B = signedGraph o₀u ∧ Prof B 24 2 False) ∨ (B = tD2Pairs ∧ Prof B 24 8 False) ∨
    (B = tTPairs ∧ Prof B 24 24 False) ∨ (B = signedGraphK cohenO 1 ∧ Prof B 48 2 False) ∨
    (B = dPairs ∧ Prof B 48 8 False) ∨
    (∃ hn hc, B = khPairs cohenO cohenT hn hc ∧ Prof B 48 24 False) ∨
    (∃ hn hc, B = khPairs cohenO cohenO hn hc ∧ Prof B 48 48 False) ∨
    (B = galPairs ∧ Prof B 120 1 False) ∨ (B = signedGraphK cohenI 1 ∧ Prof B 120 2 False) ∨
    (B = galPairsC2 ∧ Prof B 120 2 False) ∨
    (∃ hn hc, B = khPairs cohenI cohenI hn hc ∧ Prof B 120 120 False) := by
  rcases hB with ⟨m, a, b, r, h, rfl⟩ | ⟨m, hn, hc, hm, rfl⟩ | ⟨m, hn, hc, hm, he, rfl⟩ | rfl |
    rfl | rfl | rfl | rfl | ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩ | rfl | rfl | rfl | ⟨hn, hc, rfl⟩
  · exact Or.inl ⟨m, a, b, r, h, rfl, prof_dicPairs h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨m, hn, hc, hm, rfl, prof_khDD hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, hn, hc, hm, he, rfl, prof_khDQ hm he⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, prof_signedGraph⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, prof_tD2Pairs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, prof_tTPairs⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      prof_signedGraphK_cohenO⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, prof_dPairs⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hn, hc, rfl, prof_khOT⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hn, hc, rfl, prof_khOO⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, prof_galPairs⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨rfl, prof_signedGraphK_cohenI⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨rfl, prof_galPairsC2⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨hn, hc, rfl, prof_khII⟩))))))))))))

/-! ### Conjugation respecting the frame -/

theorem DicCanon.r_dvd {m a b r : ℕ} (h : DicCanon m a b r) : 0 < r ∧ r ∣ 2 * m := by
  obtain ⟨hm, ha, hab, ham, hbm, hcop, hr, -⟩ := h
  have habm : a * b ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ham hbm
  have hpos : 0 < a * b := Nat.pos_of_dvd_of_pos habm (by omega)
  rcases hr with rfl | ⟨rfl, -⟩
  · exact ⟨by omega, Nat.mul_dvd_mul_left 2 habm⟩
  · exact ⟨hpos, habm.trans (Nat.dvd_mul_left m 2)⟩

theorem DicCanon.two {a b r : ℕ} (h : DicCanon 2 a b r) : a = 1 ∧ b = 1 ∧ r = 2 := by
  obtain ⟨-, ha, hab, ham, hbm, hcop, hr, hex, hex1, -⟩ := h
  have ha2 := Nat.le_of_dvd (by norm_num) ham
  have hb2 := Nat.le_of_dvd (by norm_num) hbm
  interval_cases a <;> interval_cases b
  · rcases hr with h | ⟨h, -⟩
    · exact ⟨rfl, rfl, by omega⟩
    · exact (hex1 ⟨rfl, by omega⟩).elim
  · rcases hr with h | ⟨h, ho⟩
    · exact (hex ⟨rfl, by omega⟩).elim
    · exact absurd ho (by norm_num)
  · norm_num at hcop

theorem pow_eq_one_of_conj {q x : ℍˣ} {n : ℕ} (h : (q * x * q⁻¹) ^ n = 1) : x ^ n = 1 := by
  rw [conj_pow] at h
  have e : x ^ n = q⁻¹ * (q * x ^ n * q⁻¹) * q := by group
  rw [e, h]; group

theorem pow_eq_one_of_mem_cyclicQ {x : ℍˣ} {n : ℕ} (hx : x ∈ cyclicQ n) : x ^ n = 1 := by
  obtain ⟨c, hc, hxc⟩ := hx
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, hxc, ← coe_complex_pow, hc]; simp)

/-- `ω` of order `2m` is not conjugate into `D_{m/2}` for even `m ≥ 4`. -/
theorem conj_ωD_not_mem_half {m : ℕ} (hm : 4 ≤ m) (he : Even m) {q : ℍˣ}
    (h : q * ωD m * q⁻¹ ∈ dicyclicQ (m / 2)) : False := by
  have hm0 : 0 < m := by omega
  have h2 : 2 * (m / 2) = m := by obtain ⟨k, rfl⟩ := he; omega
  rcases mem_dicyclicQ_cases h with hc | ⟨t, ht, hx⟩
  · rw [h2] at hc
    have := pow_eq_one_of_conj (pow_eq_one_of_mem_cyclicQ hc)
    rw [ωD_pow_eq_one_iff hm0] at this
    have := Nat.le_of_dvd hm0 this
    omega
  · have h4 : (q * ωD m * q⁻¹) ^ 4 = 1 := by
      rw [hx, show 4 = 2 * 2 by rfl, pow_mul, pow_two (t * kD),
        mul_kD_sq (by omega : 0 < 2 * (m / 2)) ht]
      simp
    have := pow_eq_one_of_conj h4
    rw [ωD_pow_eq_one_iff hm0] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega

theorem dic_eq_of_map {m a b r m' a' b' r' : ℕ} (h : DicCanon m a b r) (h' : DicCanon m' a' b' r')
    {q s : ℍˣ} (hmap : dicPairs m' a' b' r' = (dicPairs m a b r).map (conjPair q s))
    (q1 : 4 * m' = 4 * m) (q2 : 2 * m' / r' = 2 * m / r) :
    dicPairs m a b r = dicPairs m' a' b' r' := by
  obtain rfl : m' = m := by omega
  have hr := h.r_dvd
  have hr' := h'.r_dvd
  obtain rfl : r' = r := by
    rw [← Nat.div_div_self hr.2 (by have := h.1; omega),
      ← Nat.div_div_self hr'.2 (by have := h.1; omega), q2]
  rcases Nat.eq_or_lt_of_le h.1 with h2 | hm3
  · subst h2
    obtain ⟨rfl, rfl, -⟩ := h.two
    obtain ⟨rfl, rfl, -⟩ := h'.two
    rfl
  · obtain ⟨rfl, rfl⟩ := dicPairs_params_of_map hm3 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1 hmap
    rfl

theorem r_eq_one_of_div {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (h : 2 * m / r = 2 * m) : r = 1 := by
  by_contra hne
  have : 2 * m / r ≤ 2 * m / 2 := Nat.div_le_div_left (by omega) (by norm_num)
  omega

theorem dic_not_map_khDQ {m a b r m' : ℕ} (h : DicCanon m a b r) (hm' : 2 ≤ m') (he : Even m')
    {hn hc} {q s : ℍˣ}
    (hmap : khPairs (dicyclicQ m') (dicyclicQ (m' / 2)) hn hc = (dicPairs m a b r).map (conjPair q s))
    (q1 : 4 * m' = 4 * m) (q2 : 2 * m' = 2 * m / r) : False := by
  obtain rfl : m' = m := by omega
  obtain rfl : r = 1 := r_eq_one_of_div (by omega) h.r_dvd.1 q2.symm
  have hm4 : 4 ≤ m' := by
    have := h.2.2.2.2.2.2.2.2.1
    obtain ⟨k, rfl⟩ := he; omega
  have hmem : conjPair q s (ωD m' ^ 1, 1) ∈ khPairs (dicyclicQ m') (dicyclicQ (m' / 2)) hn hc :=
    hmap ▸ ⟨_, dicGens_mem₄ (m := m') (a := a) (b := b) (r := 1) (l := kD), rfl⟩
  obtain ⟨-, -, h3⟩ := hmem
  simp only [conjPair_apply, pow_one, mul_one, mul_inv_cancel] at h3
  exact conj_ωD_not_mem_half hm4 he h3

theorem khDQ_not_map_dic {m a b r m' : ℕ} (h : DicCanon m a b r) (hm' : 2 ≤ m') (he : Even m')
    {hn hc} {q s : ℍˣ}
    (hmap : dicPairs m a b r = (khPairs (dicyclicQ m') (dicyclicQ (m' / 2)) hn hc).map
      (conjPair q s))
    (q1 : 4 * m = 4 * m') (q2 : 2 * m / r = 2 * m') : False := by
  obtain rfl : m' = m := by omega
  obtain rfl : r = 1 := r_eq_one_of_div (by omega) h.r_dvd.1 q2
  have hm4 : 4 ≤ m' := by
    have := h.2.2.2.2.2.2.2.2.1
    obtain ⟨k, rfl⟩ := he; omega
  have hmem := dicGens_mem₄ (m := m') (a := a) (b := b) (r := 1) (l := kD)
  change (ωD m' ^ 1, 1) ∈ dicPairs m' a b 1 at hmem
  rw [hmap, mem_map_conjPair_iff] at hmem
  obtain ⟨-, -, h3⟩ := hmem
  simp only [conjPair_apply, pow_one, mul_one, inv_mul_cancel, inv_inv] at h3
  exact conj_ωD_not_mem_half hm4 he h3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
include hfr

/-- **Uniqueness for conjugation respecting the frame.** -/
theorem canon_eq_of_map [FiniteDimensional ℂ V] {B B' : Subgroup (ℍˣ × ℍˣ)}
    (hB : IsCohenRankTwoCanon B) (hB' : IsCohenRankTwoCanon B') (hA : ∀ p ∈ B, p.swap ∈ B)
    (hA' : ∀ p ∈ B', p.swap ∈ B') {q s : ℍˣ} (hmap : B' = B.map (conjPair q s))
    {w : V ≃ₗᵢ[ℂ] V}
    (hconj : ∀ k, w * k * w⁻¹ ∈ pairGroup J e₁ e₂ B' hA' ↔ k ∈ pairGroup J e₁ e₂ B hA) :
    B = B' := by
  have hq := prof_map_conjPair B q s
  rw [← hmap] at hq
  have hsI : IsCohenPM (signedGraphK cohenI 1) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hgC : IsCohenPM galPairsC2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hB.prof_cases with ⟨m, a, b, r, h, rfl, pB⟩ | ⟨m, hn, hc, hm, rfl, pB⟩ |
    ⟨m, hn, hc, hm, he, rfl, pB⟩ | ⟨rfl, pB⟩ | ⟨rfl, pB⟩ | ⟨rfl, pB⟩ | ⟨rfl, pB⟩ | ⟨rfl, pB⟩ |
    ⟨hn, hc, rfl, pB⟩ | ⟨hn, hc, rfl, pB⟩ | ⟨rfl, pB⟩ | ⟨rfl, pB⟩ | ⟨rfl, pB⟩ | ⟨hn, hc, rfl, pB⟩ <;>
  rcases hB'.prof_cases with ⟨m', a', b', r', h', rfl, pB'⟩ | ⟨m', hn', hc', hm', rfl, pB'⟩ |
    ⟨m', hn', hc', hm', he', rfl, pB'⟩ | ⟨rfl, pB'⟩ | ⟨rfl, pB'⟩ | ⟨rfl, pB'⟩ | ⟨rfl, pB'⟩ |
    ⟨rfl, pB'⟩ | ⟨hn', hc', rfl, pB'⟩ | ⟨hn', hc', rfl, pB'⟩ | ⟨rfl, pB'⟩ | ⟨rfl, pB'⟩ |
    ⟨rfl, pB'⟩ | ⟨hn', hc', rfl, pB'⟩ <;>
  first
  | with_reducible rfl
  | (obtain ⟨k1, e1, f1⟩ := pB; obtain ⟨k2, e2, f2⟩ := pB'
     rw [k1, k2, e1, e2, f1, f2] at hq; obtain ⟨q1, q2, q3⟩ := hq
     first
  | (exfalso; simp at q3; done)
  | (exfalso; omega)
  | (obtain rfl : m' = m := by omega
     rfl)
  | exact dic_eq_of_map h h' hmap q1 q2
  | exact (dic_not_map_khDQ h hm' he' hmap q1 q2).elim
  | exact (khDQ_not_map_dic h' hm he hmap q1 q2).elim
  | exact isCohenPM_eq_of_conj hfr hsI hgC hA hA' hconj
  | exact isCohenPM_eq_of_conj hfr hgC hsI hA hA' hconj
  | (exfalso; have := Nat.div_le_self (2 * m) r; omega)
  | (exfalso; have := Nat.div_le_self (2 * m') r'; omega))

/-- **Irredundancy of the rank-two list** (same frame). If a unitary transformation commuting with
`J` conjugates `G(B)` to `G(B')` for two members `B, B'` of the list, then `B = B'`. -/
theorem IsCohenRankTwoCanon.eq_of_conj [FiniteDimensional ℂ V] {B B' : Subgroup (ℍˣ × ℍˣ)}
    (hB : IsCohenRankTwoCanon B) (hB' : IsCohenRankTwoCanon B') (hA : ∀ p ∈ B, p.swap ∈ B)
    (hA' : ∀ p ∈ B', p.swap ∈ B') {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    (hconj : ∀ k, g * k * g⁻¹ ∈ pairGroup J e₁ e₂ B' hA' ↔ k ∈ pairGroup J e₁ e₂ B hA) :
    B = B' := by
  rcases conj_pairGroup_cases hfr hB.isOfFinOrder hB'.isOfFinOrder hgJ hconj with
    ⟨r, s, hmap⟩ | hpm
  · exact canon_eq_of_map hfr hB hB' hA hA' hmap hconj
  · have hgJ' : ∀ x, J (g⁻¹ x) = g⁻¹ (J x) := fun x => by
      change J (g.symm x) = g.symm (J x)
      apply g.injective
      rw [← hgJ, g.apply_symm_apply, g.apply_symm_apply]
    have hinv := conj_inv_iff hconj
    rcases conj_pairGroup_cases hfr hB'.isOfFinOrder hB.isOfFinOrder hgJ' hinv with
      ⟨r, s, hmap⟩ | hpm'
    · exact (canon_eq_of_map hfr hB' hB hA' hA hmap hinv).symm
    · exact isCohenPM_eq_of_conj hfr (hB.isCohenPM hpm) (hB'.isCohenPM hpm') hA hA' hconj

end SymplecticReflectionGroup
