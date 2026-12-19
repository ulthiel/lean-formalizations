/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyRankTwo

/-!
# Conjugacy of groups of pairs respecting the frame

If `A' = {(r x r⁻¹, s y s⁻¹) : (x, y) ∈ A}`, then the first projections `K, K'` and the groups
`H = {h : (h, 1) ∈ A}`, `H'` are conjugate by `r`. For Waldron's groups `G_m(a, b, r)`
[Wal25, Theorems 5.1, 5.2] with `m ≥ 3` the parameters `a ≤ b` are determined: `a ℤ` is the set of
`i` with `(ω^i, ω^{-i}) ∈ A`, `b ℤ` the set of `i` with `(ω^i, ω^i) ∈ A`, and a unit quaternion
normalizing `D_m` maps `ω` to `ω^{±1}`.

This serves the non-conjugacy of the groups of rank two
(`SymplecticReflectionGroup.IsCohenRankTwoCanon.eq_of_conj`) in the classification up to
conjugacy (`SymplecticReflectionGroup.cohen_classification`). The arguments are our own.

## References

* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

theorem mem_map_conjPair_iff {B : Subgroup (ℍˣ × ℍˣ)} {r s : ℍˣ} {p : ℍˣ × ℍˣ} :
    p ∈ B.map (conjPair r s) ↔ conjPair r⁻¹ s⁻¹ p ∈ B := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : conjPair r⁻¹ s⁻¹ (conjPair r s x) = x := by
      simp only [conjPair_apply]; ext <;> simp [mul_assoc]
    rwa [this]
  · intro h
    refine ⟨_, h, ?_⟩
    simp only [conjPair_apply]
    ext <;> simp [mul_assoc]

theorem map_fst_map_conjPair (B : Subgroup (ℍˣ × ℍˣ)) (r s : ℍˣ) :
    (B.map (conjPair r s)).map (MonoidHom.fst ℍˣ ℍˣ) =
      (B.map (MonoidHom.fst ℍˣ ℍˣ)).map (MulAut.conj r).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

theorem comap_inl_map_conjPair (B : Subgroup (ℍˣ × ℍˣ)) (r s : ℍˣ) :
    (B.map (conjPair r s)).comap (MonoidHom.inl ℍˣ ℍˣ) =
      (B.comap (MonoidHom.inl ℍˣ ℍˣ)).map (MulAut.conj r).toMonoidHom := by
  ext h
  change (h, 1) ∈ B.map (conjPair r s) ↔ h ∈ Subgroup.map _ _
  rw [mem_map_conjPair_iff]
  constructor
  · intro hh
    refine ⟨r⁻¹ * h * r, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    convert hh using 1
    simp [conjPair_apply]
  · rintro ⟨x, hx, rfl⟩
    convert hx using 1
    simp [conjPair_apply, MulAut.conj_apply, mul_assoc]

/-- **`|K|` and `|H|` are invariant under conjugation respecting the frame.** -/
theorem card_map_conjPair (B : Subgroup (ℍˣ × ℍˣ)) (r s : ℍˣ) :
    Nat.card ((B.map (conjPair r s)).map (MonoidHom.fst ℍˣ ℍˣ)) =
        Nat.card (B.map (MonoidHom.fst ℍˣ ℍˣ)) ∧
      Nat.card ((B.map (conjPair r s)).comap (MonoidHom.inl ℍˣ ℍˣ)) =
        Nat.card (B.comap (MonoidHom.inl ℍˣ ℍˣ)) := by
  rw [map_fst_map_conjPair, comap_inl_map_conjPair,
    Subgroup.card_map_of_injective (f := (MulAut.conj r).toMonoidHom) (MulAut.conj r).injective,
    Subgroup.card_map_of_injective (f := (MulAut.conj r).toMonoidHom) (MulAut.conj r).injective]
  exact ⟨rfl, rfl⟩

/-! ### The parameters of `G_m(a, b, r)` -/

variable {m a b r : ℕ}

/-- A unit quaternion normalizing `D_m`, `m ≥ 3`, maps `ω` to `ω^{±1}`. -/
theorem conj_ωD_cases (hm : 3 ≤ m) {q : ℍˣ} (hq : q * ωD m * q⁻¹ ∈ dicyclicQ m) :
    q * ωD m * q⁻¹ = ωD m ∨ q * ωD m * q⁻¹ = (ωD m)⁻¹ := by
  have hm0 : 0 < m := by omega
  rcases mem_dicyclicQ_cases hq with ⟨c, hc, hxc⟩ | ⟨t, ht, hx⟩
  · have hre : c.re = (ωc m).re := by
      have := re_conj (q : ℍ) (ωD m : ℍ) q.ne_zero
      rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← Units.val_mul, hxc, val_ωD] at this
      simpa using this
    have hc1 : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hc (by omega)
    have hω1 : ‖ωc m‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (ωc_pow hm0) (by omega)
    have him : c.im ^ 2 = (ωc m).im ^ 2 := by
      have h1 := Complex.sq_norm c
      have h2 := Complex.sq_norm (ωc m)
      rw [hc1, Complex.normSq_apply] at h1
      rw [hω1, Complex.normSq_apply] at h2
      have : c.re * c.re = (ωc m).re * (ωc m).re := by rw [hre]
      rw [pow_two, pow_two]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
    · left
      have : c = ωc m := Complex.ext hre h
      exact Units.ext (hxc.trans (by rw [this, val_ωD]))
    · right
      have : c = (ωc m)⁻¹ := by
        rw [← conj_eq_inv_of_pow (by omega : 0 < 2 * m) (ωc_pow hm0)]
        exact Complex.ext (by simp [hre]) (by simp [h])
      refine Units.ext (hxc.trans ?_)
      rw [this, coe_inv, Units.val_inv_eq_inv_val, val_ωD]
  · exfalso
    have h4 : (q * ωD m * q⁻¹) ^ 4 = 1 := by
      rw [hx, show 4 = 2 * 2 by rfl, pow_mul, pow_two (t * kD), mul_kD_sq (by omega : 0 < 2 * m) ht]
      simp
    have : ωD m ^ 4 = 1 := by
      rw [conj_pow] at h4
      have e : ωD m ^ 4 = q⁻¹ * (q * ωD m ^ 4 * q⁻¹) * q := by group
      rw [e, h4]; group
    rw [ωD_pow_eq_one_iff hm0] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega

theorem dvd_r_of_hr (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) :
    (a : ℤ) ∣ r ∧ (b : ℤ) ∣ r := by
  rcases hr with rfl | ⟨rfl, -⟩
  · exact ⟨⟨2 * b, by push_cast; ring⟩, ⟨2 * a, by push_cast; ring⟩⟩
  · exact ⟨⟨b, by push_cast; ring⟩, ⟨a, by push_cast; ring⟩⟩

theorem ωD_zpow_ne_mul_kD (hm : 0 < m) (i j : ℤ) : ωD m ^ i ≠ ωD m ^ j * kD := fun h =>
  mul_kD_not_mem (n' := 2 * m) (by omega : 0 < 2 * m) (zpow_mem (ωD_mem_cyclicQ hm) j)
    (h ▸ zpow_mem (ωD_mem_cyclicQ hm) i)

theorem ωD_zpow_eq_iff (hm : 0 < m) {i j : ℤ} : ωD m ^ i = ωD m ^ j ↔ (2 * m : ℤ) ∣ i - j := by
  rw [← ωD_zpow_eq_one_iff hm, zpow_sub, mul_inv_eq_one]

/-- **`a ℤ` from `G_m(a, b, r)`.** `(ω^i, ω^{-i}) ∈ G_m(a, b, r)` if and only if `a ∣ i`. -/
theorem alpha_dicPairs (hm : 0 < m) (ham : a ∣ m) (hbm : b ∣ m) (hab : Nat.Coprime a b)
    (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) (i : ℤ) :
    (ωD m ^ i, ωD m ^ (-i)) ∈ dicPairs m a b r ↔ (a : ℤ) ∣ i := by
  constructor
  · intro h
    obtain ⟨i', j', ⟨x, y, z, w, h1, h2⟩, hp | hp⟩ := mem_dicPairs_cases hm hbm h
    · have e1 := (ωD_zpow_eq_iff hm).mp (congrArg Prod.fst hp)
      have e2 := (ωD_zpow_eq_iff hm).mp (congrArg Prod.snd hp)
      have hay : (a : ℤ) ∣ y := dvd_of_two_mul_dvd ham hab hr (c := z + w)
        (by
          have := dvd_sub e2 (dvd_neg.mpr e1)
          rw [← dvd_neg]
          convert this using 1
          rw [h1, h2]; ring)
      have ha2m : (a : ℤ) ∣ 2 * m := (Int.natCast_dvd_natCast.mpr ham).mul_left 2
      have hai : (a : ℤ) ∣ i' := by
        rw [h1]
        exact dvd_add (dvd_add ⟨x, by ring⟩ (hay.mul_right _)) ((dvd_r_of_hr hr).1.mul_left _)
      have := dvd_add hai (ha2m.trans e1)
      simpa using this
    · exact (ωD_zpow_ne_mul_kD hm _ _ (congrArg Prod.fst hp)).elim
  · rintro ⟨c, rfl⟩
    have := zpow_mem (dicGens_mem₁ (m := m) (a := a) (b := b) (r := r) (l := kD)) c
    have e : ((ωD m ^ a, (ωD m ^ a)⁻¹) : ℍˣ × ℍˣ) ^ c = (ωD m ^ ((a : ℤ) * c),
        ωD m ^ (-((a : ℤ) * c))) := by
      rw [Prod.pow_mk, ← zpow_natCast, inv_zpow', ← zpow_mul, ← zpow_mul, mul_neg]
    rw [← e]; exact this

/-- **`b ℤ` from `G_m(a, b, r)`.** `(ω^i, ω^i) ∈ G_m(a, b, r)` if and only if `b ∣ i`. -/
theorem beta_dicPairs (hm : 0 < m) (hbm : b ∣ m) (hab : Nat.Coprime a b)
    (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) (i : ℤ) :
    (ωD m ^ i, ωD m ^ i) ∈ dicPairs m a b r ↔ (b : ℤ) ∣ i := by
  have hr' : r = 2 * (b * a) ∨ (r = b * a ∧ Odd (b * a)) := by rwa [mul_comm b a]
  constructor
  · intro h
    obtain ⟨i', j', ⟨x, y, z, w, h1, h2⟩, hp | hp⟩ := mem_dicPairs_cases hm hbm h
    · have e1 := (ωD_zpow_eq_iff hm).mp (congrArg Prod.fst hp)
      have e2 := (ωD_zpow_eq_iff hm).mp (congrArg Prod.snd hp)
      have hbx : (b : ℤ) ∣ x := dvd_of_two_mul_dvd hbm hab.symm hr' (c := z - w)
        (by
          have := dvd_sub e2 e1
          convert this using 1
          rw [h1, h2]; ring)
      have hb2m : (b : ℤ) ∣ 2 * m := (Int.natCast_dvd_natCast.mpr hbm).mul_left 2
      have hbi : (b : ℤ) ∣ i' := by
        rw [h1]
        exact dvd_add (dvd_add (hbx.mul_right _) ⟨y, by ring⟩) ((dvd_r_of_hr hr).2.mul_left _)
      have := dvd_add hbi (hb2m.trans e1)
      simpa using this
    · exact (ωD_zpow_ne_mul_kD hm _ _ (congrArg Prod.fst hp)).elim
  · rintro ⟨c, rfl⟩
    have hF := dicGens_mem_F (m := m) (a := a) (b := b) (r := r) hm (one_mem (cyclicQ (2 * m)))
    rw [one_mul] at hF
    have := zpow_mem hF c
    have e : ((ωD m ^ b, ωD m ^ b) : ℍˣ × ℍˣ) ^ c = (ωD m ^ ((b : ℤ) * c),
        ωD m ^ ((b : ℤ) * c)) := by
      rw [Prod.pow_mk, ← zpow_natCast, ← zpow_mul]
    rw [← e]; exact this

theorem eq_of_forall_dvd_iff {x y : ℕ} (h : ∀ i : ℤ, (x : ℤ) ∣ i ↔ (y : ℤ) ∣ i) : x = y :=
  Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp ((h y).mpr dvd_rfl))
    (Int.natCast_dvd_natCast.mp ((h x).mp dvd_rfl))

/-- A unit quaternion normalizing `D_m`, `m ≥ 3`, acts on the powers of `ω` as `i ↦ ε i`,
`ε = ±1`. -/
theorem exists_sign_conj (hm : 3 ≤ m) {q : ℍˣ} (hq : q * ωD m * q⁻¹ ∈ dicyclicQ m) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i : ℤ, q * ωD m ^ i * q⁻¹ = ωD m ^ (ε * i) := by
  have hc : ∀ i : ℤ, q * ωD m ^ i * q⁻¹ = (q * ωD m * q⁻¹) ^ i := fun i => by
    rw [show q * ωD m ^ i * q⁻¹ = MulAut.conj q (ωD m ^ i) from rfl, map_zpow]; rfl
  rcases conj_ωD_cases hm hq with h | h
  · exact ⟨1, Or.inl rfl, fun i => by rw [hc, h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, fun i => by rw [hc, h, ← zpow_neg_one, ← zpow_mul]⟩

/-- **The parameters `a ≤ b` of `G_m(a, b, r)` are determined up to conjugation respecting the
frame** (`m ≥ 3`). -/
theorem dicPairs_params_of_map (hm : 3 ≤ m) {a' b' r' : ℕ} (hab : a ≤ b)
    (ham : a ∣ m) (hbm : b ∣ m) (hcop : Nat.Coprime a b)
    (hr : r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) (hab' : a' ≤ b')
    (ham' : a' ∣ m) (hbm' : b' ∣ m) (hcop' : Nat.Coprime a' b')
    (hr' : r' = 2 * (a' * b') ∨ (r' = a' * b' ∧ Odd (a' * b'))) {q s : ℍˣ}
    (hmap : dicPairs m a' b' r' = (dicPairs m a b r).map (conjPair q s)) : a = a' ∧ b = b' := by
  have hm0 : 0 < m := by omega
  have hmem : ∀ p, p ∈ dicPairs m a' b' r' ↔ conjPair q⁻¹ s⁻¹ p ∈ dicPairs m a b r := fun p => by
    rw [hmap, mem_map_conjPair_iff]
  -- `q⁻¹` and `s⁻¹` normalize `D_m`
  have hfst : ∀ {a b r : ℕ}, Nat.Coprime a b → ∀ x ∈ dicyclicQ m, ∃ y, (x, y) ∈ dicPairs m a b r :=
    fun {a b r} hc x hx => by
      rw [← map_fst_dicPairs (r := r) hm0 hc] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p.2, hp⟩
  obtain ⟨y, hy⟩ := hfst hcop' _ (ωD_mem hm0)
  obtain ⟨y', hy'⟩ := hfst hcop' _ (ωD_mem hm0)
  have hy'' := swap_mem_dicPairs m a' b' r' _ hy'
  have hq : q⁻¹ * ωD m * q⁻¹⁻¹ ∈ dicyclicQ m := by
    have := (hmem _).mp hy
    rw [← map_fst_dicPairs (r := r) hm0 hcop]
    exact ⟨_, this, rfl⟩
  have hs : s⁻¹ * ωD m * s⁻¹⁻¹ ∈ dicyclicQ m := by
    have := swap_mem_dicPairs m a b r _ ((hmem _).mp hy'')
    rw [← map_fst_dicPairs (r := r) hm0 hcop]
    exact ⟨_, this, rfl⟩
  obtain ⟨ε, hε, he⟩ := exists_sign_conj hm hq
  obtain ⟨δ, hδ, hd⟩ := exists_sign_conj hm hs
  have hα : ∀ i : ℤ, (a' : ℤ) ∣ i ↔ (ωD m ^ (ε * i), ωD m ^ (δ * -i)) ∈ dicPairs m a b r :=
    fun i => by
      rw [← alpha_dicPairs hm0 ham' hbm' hcop' hr', hmem, conjPair_apply, he, hd]
  have hβ : ∀ i : ℤ, (b' : ℤ) ∣ i ↔ (ωD m ^ (ε * i), ωD m ^ (δ * i)) ∈ dicPairs m a b r :=
    fun i => by
      rw [← beta_dicPairs hm0 hbm' hcop' hr', hmem, conjPair_apply, he, hd]
  have hA := alpha_dicPairs hm0 ham hbm hcop hr
  have hB := beta_dicPairs hm0 hbm hcop hr
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · refine ⟨eq_of_forall_dvd_iff fun i => ?_, eq_of_forall_dvd_iff fun i => ?_⟩
    · rw [hα, ← hA]; simp
    · rw [hβ, ← hB]; simp
  · have h1 : a' = b := eq_of_forall_dvd_iff fun i => by rw [hα, ← hB]; simp
    have h2 : b' = a := eq_of_forall_dvd_iff fun i => by rw [hβ, ← hA]; simp
    omega
  · have h1 : a' = b := eq_of_forall_dvd_iff fun i => by
      rw [hα, ← dvd_neg, ← hB]; simp
    have h2 : b' = a := eq_of_forall_dvd_iff fun i => by
      rw [hβ, ← dvd_neg, ← hA]; simp
    omega
  · refine ⟨eq_of_forall_dvd_iff fun i => ?_, eq_of_forall_dvd_iff fun i => ?_⟩
    · rw [hα, ← dvd_neg, ← hA]; simp
    · rw [hβ, ← dvd_neg, ← hB]; simp

end SymplecticReflectionGroup
