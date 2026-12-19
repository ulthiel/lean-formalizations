/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacySporadic

/-!
# Conjugacy of the rank-two groups with `H ⊆ {±1}`

A conjugation between two groups `G(A)` and `G(A')` that does not respect the frame forces
`H ⊆ {±1}` (`conj_pairGroup_cases`). The groups of the classification with this property are the
groups `G_m(a, b, r)` with `r = m` or `r = 2m` and five sporadic groups. We separate them by the
order of the group, the largest order of a product of two reflections, the set of these orders, an
element of order `15` and an element `g` with `g + g⁻¹ = ρ`.

This serves the non-conjugacy of the groups of rank two
(`SymplecticReflectionGroup.isCohenPM_eq_of_conj`) in the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`). The arguments are our own.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

/-! ### The groups `G_m(a, b, r)` with `H ⊆ {±1}` -/

/-- The parameters of a group `G_m(a, b, r)` of the classification with `r = m` or `r = 2m`,
leaving out the group `G_{2b}(2, b, 4b)`, which is conjugate to `G_b(1, b, b)`. -/
def DicS (m a b r : ℕ) : Prop :=
  2 ≤ m ∧ 0 < a ∧ a ≤ b ∧ a ∣ m ∧ b ∣ m ∧ Nat.Coprime a b ∧
    (r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) ∧ ¬ (b = m ∧ r = 2 * m) ∧
    ¬ (a = 2 ∧ m = 2 * b ∧ r = 2 * m) ∧ (r = m ∨ r = 2 * m)

/-- The three families: `m = ab, r = 2m`; `m = 2ab, r = m`; `m = ab` odd, `r = m`. -/
theorem DicS.form {m a b r : ℕ} (h : DicS m a b r) :
    (m = a * b ∧ r = 2 * m ∧ 3 ≤ a ∧ a < b) ∨ (m = 2 * (a * b) ∧ r = m) ∨
      (m = a * b ∧ r = m ∧ Odd (a * b) ∧ a < b) := by
  obtain ⟨hm, ha, hab, ham, hbm, hcop, hr, hex, hex2, hrm⟩ := h
  have habm : a * b ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ham hbm
  have hle : a * b ≤ m := Nat.le_of_dvd (by omega) habm
  have hb : 0 < b := by omega
  have hne : a ≠ b ∨ a = 1 := by
    by_cases h : a = b
    · subst h
      right; simpa using hcop
    · exact Or.inl h
  rcases hrm with rfl | hr2
  · rcases hr with h2 | ⟨h1, hodd⟩
    · exact Or.inr (Or.inl ⟨h2, rfl⟩)
    · refine Or.inr (Or.inr ⟨h1, rfl, hodd, ?_⟩)
      rcases hne with h | rfl
      · omega
      · have : r = b := by simpa using h1
        rcases Nat.lt_or_ge 1 b with h | h
        · exact h
        · omega
  · rcases hr with h2 | ⟨h1, hodd⟩
    · have hmab : m = a * b := by omega
      left
      refine ⟨hmab, hr2, ?_, ?_⟩
      · rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with h | h | h
        · exact (hex ⟨by rw [hmab, h, one_mul], hr2⟩).elim
        · exact (hex2 ⟨h, by rw [hmab, h], hr2⟩).elim
        · exact h
      · rcases hne with h | rfl
        · omega
        · exact (hex ⟨by rw [hmab, one_mul], hr2⟩).elim
    · omega

/-! ### Arithmetic -/

/-- The arithmetic core: the order of the group, the largest order `X` of a product of two
reflections, the second order `Y` and the bounds determine the parameters. -/
theorem dicS_arith {m a b r m' a' b' r' X Y X' Y' c c' : ℕ}
    (hf : (m = a * b ∧ r = 2 * m ∧ 3 ≤ a ∧ a < b ∧ X = 2 * b ∧ Y = 2 * a ∧ c = 8 * (a * b)) ∨
      (m = 2 * (a * b) ∧ r = m ∧ X = 4 * b ∧ Y = 4 * a ∧ c = 32 * (a * b)) ∨
      (m = a * b ∧ r = m ∧ Odd (a * b) ∧ a < b ∧ X = 2 * b ∧ Y = 2 * a ∧ c = 16 * (a * b)))
    (hf' : (m' = a' * b' ∧ r' = 2 * m' ∧ 3 ≤ a' ∧ a' < b' ∧ X' = 2 * b' ∧ Y' = 2 * a' ∧
        c' = 8 * (a' * b')) ∨
      (m' = 2 * (a' * b') ∧ r' = m' ∧ X' = 4 * b' ∧ Y' = 4 * a' ∧ c' = 32 * (a' * b')) ∨
      (m' = a' * b' ∧ r' = m' ∧ Odd (a' * b') ∧ a' < b' ∧ X' = 2 * b' ∧ Y' = 2 * a' ∧
        c' = 16 * (a' * b')))
    (ha : 0 < a) (hab : a ≤ b) (hcop : Nat.Coprime a b) (ha' : 0 < a') (hab' : a' ≤ b')
    (hcop' : Nat.Coprime a' b') (hc : c = c')
    (hX : X ∣ X' ∨ X ∣ Y' ∨ X ∣ 4) (hY : Y ∣ X' ∨ Y ∣ Y' ∨ Y ∣ 4)
    (hX' : X' ∣ X ∨ X' ∣ Y ∨ X' ∣ 4) (hY' : Y' ∣ X ∨ Y' ∣ Y ∨ Y' ∣ 4) :
    m = m' ∧ a = a' ∧ b = b' ∧ r = r' := by
  have hb : 0 < b := by omega
  have hb' : 0 < b' := by omega
  -- `Y ≤ X`, `4 ≤ X`, and the same for the primed values
  have hYX : 0 < Y ∧ Y ≤ X ∧ 4 ≤ X := by omega
  have hYX' : 0 < Y' ∧ Y' ≤ X' ∧ 4 ≤ X' := by omega
  have hle : ∀ {Z P Q : ℕ}, (Z ∣ P ∨ Z ∣ Q ∨ Z ∣ 4) → 0 < Q → Q ≤ P → 4 ≤ P → Z ≤ P :=
    fun {Z P Q} h hQ hQP h4P => by
      rcases h with h | h | h
      · exact Nat.le_of_dvd (by omega) h
      · exact (Nat.le_of_dvd hQ h).trans hQP
      · exact (Nat.le_of_dvd (by norm_num) h).trans h4P
  have hXX : X = X' := le_antisymm (hle hX hYX'.1 hYX'.2.1 hYX'.2.2) (hle hX' hYX.1 hYX.2.1 hYX.2.2)
  have hcp2 : ∀ {u v : ℕ}, Nat.Coprime u v → 2 ∣ u → 2 ∣ v → False := fun hc hu hv => by
    have := Nat.dvd_gcd hu hv
    rw [Nat.Coprime] at hc
    rw [hc] at this; omega
  have hcancel : ∀ {u v w : ℕ}, 0 < w → u * w = v * w → u = v := fun hw h =>
    Nat.eq_of_mul_eq_mul_right hw h
  rcases hf with ⟨rfl, rfl, h3, hlt, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, hodd, hlt, rfl, rfl, rfl⟩ <;>
    rcases hf' with ⟨rfl, rfl, h3', hlt', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, hodd', hlt', rfl, rfl, rfl⟩
  -- (i), (i)
  · have hbb : b = b' := by omega
    subst hbb
    have : a = a' := hcancel hb (by linarith)
    subst this; exact ⟨rfl, rfl, rfl, rfl⟩
  -- (i), (ii): `b = 2b'`, `a = 2a'`
  · have hbb : b = 2 * b' := by omega
    subst hbb
    have : a = 2 * a' := hcancel hb' (by linarith)
    subst this
    exact (hcp2 hcop ⟨a', rfl⟩ ⟨b', rfl⟩).elim
  -- (i), (iii): `b = b'`, `a = 2a'`
  · have hbb : b = b' := by omega
    subst hbb
    have : a = 2 * a' := hcancel hb (by linarith)
    subst this
    have hbo : Odd b := (Nat.odd_mul.mp hodd').2
    rcases hY with h | h | h
    · obtain ⟨t, ht⟩ := h
      have : b = 2 * (a' * t) := by linarith
      exact (Nat.not_even_iff_odd.mpr hbo ⟨a' * t, by omega⟩).elim
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  -- (ii), (i)
  · have hbb : b' = 2 * b := by omega
    subst hbb
    have : a' = 2 * a := hcancel hb (by linarith)
    subst this
    exact (hcp2 hcop' ⟨a, rfl⟩ ⟨b, rfl⟩).elim
  -- (ii), (ii)
  · have hbb : b = b' := by omega
    subst hbb
    have : a = a' := hcancel hb (by linarith)
    subst this; exact ⟨rfl, rfl, rfl, rfl⟩
  -- (ii), (iii): `b' = 2b` is even
  · have hbb : b' = 2 * b := by omega
    subst hbb
    exact (Nat.not_even_iff_odd.mpr (Nat.odd_mul.mp hodd').2 ⟨b, by ring⟩).elim
  -- (iii), (i)
  · have hbb : b = b' := by omega
    subst hbb
    have : a' = 2 * a := hcancel hb (by linarith)
    subst this
    have hbo : Odd b := (Nat.odd_mul.mp hodd).2
    rcases hY' with h | h | h
    · obtain ⟨t, ht⟩ := h
      have : b = 2 * (a * t) := by linarith
      exact (Nat.not_even_iff_odd.mpr hbo ⟨a * t, by omega⟩).elim
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  -- (iii), (ii)
  · have hbb : b = 2 * b' := by omega
    subst hbb
    exact (Nat.not_even_iff_odd.mpr (Nat.odd_mul.mp hodd).2 ⟨b', by ring⟩).elim
  -- (iii), (iii)
  · have hbb : b = b' := by omega
    subst hbb
    have : a = a' := hcancel hb (by linarith)
    subst this; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The arithmetic of a group `G_m(a, b, r)` with the order and the reflection-product bound of a
sporadic group: only `G_{15}(3, 5, 15)` with order `240` survives. -/
theorem dicS_spor_arith {m a b r X Y c : ℕ}
    (hf : (m = a * b ∧ r = 2 * m ∧ 3 ≤ a ∧ a < b ∧ X = 2 * b ∧ Y = 2 * a ∧ c = 8 * (a * b)) ∨
      (m = 2 * (a * b) ∧ r = m ∧ X = 4 * b ∧ Y = 4 * a ∧ c = 32 * (a * b)) ∨
      (m = a * b ∧ r = m ∧ Odd (a * b) ∧ a < b ∧ X = 2 * b ∧ Y = 2 * a ∧ c = 16 * (a * b)))
    (ha : 0 < a) (hab : a ≤ b)
    (hc : (c = 96 ∧ (X ∣ 4 ∨ X ∣ 6)) ∨ (c = 192 ∧ (X ∣ 4 ∨ X ∣ 6 ∨ X ∣ 8)) ∨
      ((c = 240 ∨ c = 480) ∧ (X ∣ 4 ∨ X ∣ 6 ∨ X ∣ 10))) :
    c = 240 ∧ m = 15 ∧ a = 3 ∧ b = 5 ∧ r = 15 := by
  have hX : X ≤ 10 := by
    rcases hc with ⟨-, h | h⟩ | ⟨-, h | h | h⟩ | ⟨-, h | h | h⟩ <;>
      exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
  have hb : b ≤ 5 := by omega
  rcases hf with ⟨rfl, rfl, h3, hlt, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, hodd, hlt, rfl, rfl, rfl⟩
  · interval_cases b <;> interval_cases a <;> omega
  · interval_cases b <;> interval_cases a <;> omega
  · rw [Nat.odd_iff] at hodd
    interval_cases b <;> interval_cases a <;> omega

theorem DicS.pm {m a b r : ℕ} (h : DicS m a b r) (x : ℍˣ) (hx : (x, 1) ∈ dicPairs m a b r) :
    x = 1 ∨ x = -1 := by
  obtain ⟨hm, ha, hab, ham, hbm, hcop, hr, -, -, hrm⟩ := h
  rw [mem_H_dicPairs (by omega) ham hbm hcop (hr.imp id (·.1)), Subgroup.mem_zpowers_iff] at hx
  obtain ⟨k, rfl⟩ := hx
  rcases hrm with rfl | rfl
  · rw [ωD_pow_m (by omega)]
    rcases Int.even_or_odd k with he | ho
    · exact Or.inl he.neg_one_zpow
    · exact Or.inr ho.neg_one_zpow
  · left
    rw [(ωD_pow_eq_one_iff (by omega) _).mpr dvd_rfl, one_zpow]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
include hfr

/-- **The invariants of `G_m(a, b, r)` for `r ∈ {m, 2m}`.** -/
theorem DicS.inv [FiniteDimensional ℂ V] {m a b r : ℕ} (h : DicS m a b r) :
    ∃ X Y c : ℕ,
      ((m = a * b ∧ r = 2 * m ∧ 3 ≤ a ∧ a < b ∧ X = 2 * b ∧ Y = 2 * a ∧ c = 8 * (a * b)) ∨
        (m = 2 * (a * b) ∧ r = m ∧ X = 4 * b ∧ Y = 4 * a ∧ c = 32 * (a * b)) ∨
        (m = a * b ∧ r = m ∧ Odd (a * b) ∧ a < b ∧ X = 2 * b ∧ Y = 2 * a ∧
          c = 16 * (a * b))) ∧
      Nat.card (pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r)) = c ∧
      HasReflProdDvd (pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r)) X ∧
      HasReflProdDvd (pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r)) Y ∧
      ReflProdBound (pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r))
        {X, Y, 4} := by
  have hform := h.form
  have hpm := h.pm
  obtain ⟨hm, ha, hab, ham, hbm, hcop, hr, -, -, -⟩ := h
  have hm0 : 0 < m := by omega
  have hb : 0 < b := by omega
  have hcard := card_dicPairs_group hfr hm0 ham hbm hcop hr
  have hY := hasReflProdDvd_dicPairs_b hfr (r := r) hm0 hb hbm hcop
  have hX := hasReflProdDvd_dicPairs_a hfr (r := r) hm0 ha ham hcop
  have hbd := reflProdBound_dicPairs hfr hm0 ham hbm hcop hr hpm
  refine ⟨2 * (m / a), 2 * (m / b), _, ?_, hcard, hX, hY, hbd⟩
  rcases hform with ⟨rfl, rfl, h3, hlt⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hodd, hlt⟩
  · left
    refine ⟨rfl, rfl, h3, hlt, ?_, ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ ha]
    · rw [Nat.mul_div_cancel _ hb]
    · rw [Nat.div_self (by positivity)]; ring
  · right; left
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · rw [show 2 * (a * b) = (2 * b) * a by ring, Nat.mul_div_cancel _ ha]; ring
    · rw [show 2 * (a * b) = (2 * a) * b by ring, Nat.mul_div_cancel _ hb]; ring
    · rw [show 2 * (2 * (a * b)) / (2 * (a * b)) = 2 by
        rw [Nat.mul_div_cancel _ (by positivity)]]; ring
  · right; right
    refine ⟨rfl, rfl, hodd, hlt, ?_, ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ ha]
    · rw [Nat.mul_div_cancel _ hb]
    · rw [show 2 * (a * b) / (a * b) = 2 by rw [Nat.mul_div_cancel _ (by positivity)]]; ring

/-! ### Separation -/

/-- The groups of the classification with `H ⊆ {±1}`. -/
def IsCohenPM (B : Subgroup (ℍˣ × ℍˣ)) : Prop :=
  (∃ m a b r, DicS m a b r ∧ B = dicPairs m a b r) ∨ B = signedGraph o₀u ∨
    B = signedGraphK cohenO 1 ∨ B = galPairs ∨ B = signedGraphK cohenI 1 ∨ B = galPairsC2

omit hfr in
theorem conj_inv_iff {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (hconj : ∀ k, w * k * w⁻¹ ∈ G' ↔ k ∈ G) : ∀ k, w⁻¹ * k * w⁻¹⁻¹ ∈ G ↔ k ∈ G' := fun k => by
  rw [← hconj]; group

/-- The order and the reflection-product bound of a sporadic group of `IsCohenPM`. -/
theorem spor_inv [FiniteDimensional ℂ V] {B : Subgroup (ℍˣ × ℍˣ)} (hB : ∀ p ∈ B, p.swap ∈ B)
    (hs : B = signedGraph o₀u ∨ B = signedGraphK cohenO 1 ∨ B = galPairs ∨
      B = signedGraphK cohenI 1 ∨ B = galPairsC2) :
    (Nat.card (pairGroup J e₁ e₂ B hB) = 96 ∧ ReflProdBound (pairGroup J e₁ e₂ B hB) {4, 6}) ∨
    (Nat.card (pairGroup J e₁ e₂ B hB) = 192 ∧ ReflProdBound (pairGroup J e₁ e₂ B hB) {4, 6, 8}) ∨
    ((Nat.card (pairGroup J e₁ e₂ B hB) = 240 ∨ Nat.card (pairGroup J e₁ e₂ B hB) = 480) ∧
      ReflProdBound (pairGroup J e₁ e₂ B hB) {4, 6, 10}) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨card_signedGraph_group hfr, reflProdBound_signedGraph hfr⟩
  · exact Or.inr (Or.inl ⟨card_signedGraphK_cohenO_group hfr, reflProdBound_signedGraphK_cohenO hfr⟩)
  · exact Or.inr (Or.inr ⟨Or.inl (card_galPairs_group hfr), reflProdBound_galPairs hfr⟩)
  · exact Or.inr (Or.inr ⟨Or.inr (card_signedGraphK_cohenI_group hfr),
      reflProdBound_signedGraphK_cohenI hfr⟩)
  · exact Or.inr (Or.inr ⟨Or.inr (card_galPairsC2_group hfr), reflProdBound_galPairsC2 hfr⟩)

/-- **A group `G_m(a, b, r)` with `H ⊆ {±1}` is not conjugate to a sporadic group.** -/
theorem dicS_not_conj_spor [FiniteDimensional ℂ V] {m a b r : ℕ} (h : DicS m a b r)
    {B : Subgroup (ℍˣ × ℍˣ)} (hB : ∀ p ∈ B, p.swap ∈ B)
    (hs : B = signedGraph o₀u ∨ B = signedGraphK cohenO 1 ∨ B = galPairs ∨
      B = signedGraphK cohenI 1 ∨ B = galPairsC2) {w : V ≃ₗᵢ[ℂ] V}
    (hconj : ∀ k, w * k * w⁻¹ ∈ pairGroup J e₁ e₂ B hB ↔
      k ∈ pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r)) : False := by
  obtain ⟨X, Y, c, hf, hc, hX, -, -⟩ := h.inv hfr
  have hX' := hX.conj hconj
  have hcard := natCard_eq_of_conj hconj
  rw [hc] at hcard
  have key : (c = 96 ∧ (X ∣ 4 ∨ X ∣ 6)) ∨ (c = 192 ∧ (X ∣ 4 ∨ X ∣ 6 ∨ X ∣ 8)) ∨
      ((c = 240 ∨ c = 480) ∧ (X ∣ 4 ∨ X ∣ 6 ∨ X ∣ 10)) := by
    rcases spor_inv hfr hB hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨e, he, hd⟩ := hX'.exists_dvd h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      refine Or.inl ⟨by omega, ?_⟩
      rcases he with rfl | rfl <;> simp [hd]
    · obtain ⟨e, he, hd⟩ := hX'.exists_dvd h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      rcases he with rfl | rfl | rfl <;> simp [hd]
    · obtain ⟨e, he, hd⟩ := hX'.exists_dvd h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rcases he with rfl | rfl | rfl <;> simp [hd]
  obtain ⟨hc240, rfl, rfl, rfl, rfl⟩ := dicS_spor_arith hf h.2.1 h.2.2.1 key
  -- only `G(I, 1, α)` has order `240`; it has no element of order `15`
  have h15 := (hasOrderFifteen_dicPairs hfr).conj hconj
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · rw [card_signedGraph_group hfr] at hcard; omega
  · rw [card_signedGraphK_cohenO_group hfr] at hcard; omega
  · exact not_hasOrderFifteen_galPairs hfr h15
  · rw [card_signedGraphK_cohenI_group hfr] at hcard; omega
  · rw [card_galPairsC2_group hfr] at hcard; omega

/-- **Two groups `G_m(a, b, r)` with `H ⊆ {±1}` are conjugate only if they are equal.** -/
theorem dicS_eq_of_conj [FiniteDimensional ℂ V] {m a b r m' a' b' r' : ℕ} (h : DicS m a b r)
    (h' : DicS m' a' b' r') {w : V ≃ₗᵢ[ℂ] V}
    (hconj : ∀ k, w * k * w⁻¹ ∈ pairGroup J e₁ e₂ (dicPairs m' a' b' r')
      (swap_mem_dicPairs m' a' b' r') ↔
      k ∈ pairGroup J e₁ e₂ (dicPairs m a b r) (swap_mem_dicPairs m a b r)) :
    m = m' ∧ a = a' ∧ b = b' ∧ r = r' := by
  obtain ⟨X, Y, c, hf, hc, hX, hY, hb⟩ := h.inv hfr
  obtain ⟨X', Y', c', hf', hc', hX', hY', hb'⟩ := h'.inv hfr
  have hcard := natCard_eq_of_conj hconj
  rw [hc, hc'] at hcard
  have hinv := conj_inv_iff hconj
  have dv : ∀ {Z : ℕ} {E : Set ℕ} {P Q : ℕ}, E = {P, Q, 4} → (∃ e ∈ E, Z ∣ e) →
      Z ∣ P ∨ Z ∣ Q ∨ Z ∣ 4 := fun {Z E P Q} hE ⟨e, he, hd⟩ => by
    subst hE
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> simp [hd]
  exact dicS_arith hf hf' h.2.1 h.2.2.1 h.2.2.2.2.2.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1 hcard.symm
    (dv rfl ((hX.conj hconj).exists_dvd hb')) (dv rfl ((hY.conj hconj).exists_dvd hb'))
    (dv rfl ((hX'.conj hinv).exists_dvd hb)) (dv rfl ((hY'.conj hinv).exists_dvd hb))

/-- **Separation of the groups with `H ⊆ {±1}`.** -/
theorem isCohenPM_eq_of_conj [FiniteDimensional ℂ V] {B B' : Subgroup (ℍˣ × ℍˣ)}
    (hB : IsCohenPM B) (hB' : IsCohenPM B') (hA : ∀ p ∈ B, p.swap ∈ B)
    (hA' : ∀ p ∈ B', p.swap ∈ B') {w : V ≃ₗᵢ[ℂ] V}
    (hconj : ∀ k, w * k * w⁻¹ ∈ pairGroup J e₁ e₂ B' hA' ↔ k ∈ pairGroup J e₁ e₂ B hA) :
    B = B' := by
  have hinv := conj_inv_iff hconj
  have hcard := natCard_eq_of_conj hconj
  rcases hB with ⟨m, a, b, r, h, rfl⟩ | hs
  · rcases hB' with ⟨m', a', b', r', h', rfl⟩ | hs'
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := dicS_eq_of_conj hfr h h' hconj
      rfl
    · exact (dicS_not_conj_spor hfr h hA' hs' hconj).elim
  · rcases hB' with ⟨m', a', b', r', h', rfl⟩ | hs'
    · exact (dicS_not_conj_spor hfr h' hA hs hinv).elim
    · -- sporadic against sporadic: the orders, and `g + g⁻¹ = ρ` for `G(I, C₂, 1)`
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | (simp only [card_signedGraph_group hfr, card_signedGraphK_cohenO_group hfr,
            card_galPairs_group hfr, card_signedGraphK_cohenI_group hfr,
            card_galPairsC2_group hfr] at hcard; omega)
        | exact (not_hasScalarSum_galPairsC2 hfr ((hasScalarSum_signedGraphK_cohenI hfr).conj
            hconj)).elim
        | exact (not_hasScalarSum_galPairsC2 hfr ((hasScalarSum_signedGraphK_cohenI hfr).conj
            hinv)).elim

end SymplecticReflectionGroup
