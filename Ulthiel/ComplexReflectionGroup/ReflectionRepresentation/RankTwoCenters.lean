/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.RankTwoReflections
public import Ulthiel.ComplexReflectionGroup.InvariantTheory.UnitaryDegrees
public import Ulthiel.ComplexReflectionGroup.Classification.RankTwoExistence

/-!
# The scalars in the primitive groups of rank two

We determine the number `|Z|` of scalars in each of the groups `G₄, …, G₂₂`
(`ComplexReflectionGroup.card_scalars_stGroup`); the values agree with [LT, Tables 6.1–6.3].

Let `G = G_k` be of type `t` with `|G| = N |Z|`. The number of reflections in `G` is
`∑ (N / d) (|F_ℓ| - 1)` over the three orbits of poles (`ComplexReflectionGroup.ncard_reflections_eq`),
where `|F_ℓ|` divides `d`. Whether `|F_ℓ|` is `1` or larger is decided by the existence of
reflections of given order whose root line has a stabilizer of given order, and these are known
for each `k` (`ComplexReflectionGroup.stGroup_invariants`). This gives the number `M` of
reflections. The degrees `d₁, d₂` of `G` satisfy `d₁ d₂ = N |Z|`, `d₁ + d₂ = M + 2` and
`|Z| = gcd(d₁, d₂)` (`ComplexReflectionGroup.exists_degrees_two`), and these equations have a
unique solution for `|Z|`. [LT, Chapter 6] determine the orders and degrees in Tables 6.1–6.3 from
the same three equations.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Cambridge University Press,
  2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

/-- The number of scalars in `G_k`. -/
def stZ : ℕ → ℕ
  | 4 => 2 | 5 => 6 | 6 => 4 | 7 => 12 | 8 => 4 | 9 => 8 | 10 => 12 | 11 => 24 | 12 => 2
  | 13 => 4 | 14 => 6 | 15 => 12 | 16 => 10 | 17 => 20 | 18 => 30 | 19 => 60 | 20 => 6
  | 21 => 12 | 22 => 4 | _ => 0

/-- The number of reflections in `G_k`. -/
def stRefl : ℕ → ℕ
  | 4 => 8 | 5 => 16 | 6 => 14 | 7 => 22 | 8 => 18 | 9 => 30 | 10 => 34 | 11 => 46 | 12 => 12
  | 13 => 18 | 14 => 28 | 15 => 34 | 16 => 48 | 17 => 78 | 18 => 88 | 19 => 118 | 20 => 40
  | 21 => 70 | 22 => 30 | _ => 0

/-! ### Arithmetic -/

theorem eq_ite_of_dvd_prime {P : Prop} [Decidable P] {f d : ℕ} (hd : d.Prime) (hf : f ∣ d)
    (h1 : P → d ∣ f) (h2 : f = d → P) : f = if P then d else 1 := by
  split_ifs with hP
  · exact Nat.dvd_antisymm hf (h1 hP)
  · rcases (Nat.dvd_prime hd).mp hf with h | h
    · exact h
    · exact absurd (h2 h) hP

theorem eq_ite_of_dvd_four {P Q : Prop} [Decidable P] [Decidable Q] {f : ℕ} (hf : f ∣ 4)
    (hP : P → 4 ∣ f) (hQ : Q → 2 ∣ f) (h4 : f = 4 → P) (h2 : f = 2 → Q) :
    f = if P then 4 else if Q then 2 else 1 := by
  have hle := Nat.le_of_dvd (by norm_num) hf
  split_ifs with hp hq
  · exact Nat.dvd_antisymm hf (hP hp)
  · have := hQ hq
    interval_cases f <;> simp_all
  · interval_cases f <;> simp_all

theorem gcd_eq_of_degrees {T M z a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = T * Nat.gcd a b) (hs : (a - 1) + (b - 1) = M)
    (h : ∀ x ∈ Finset.range (M + 3), x * (M + 2 - x) = T * Nat.gcd x (M + 2 - x) →
      Nat.gcd x (M + 2 - x) = z) : Nat.gcd a b = z := by
  have hb' : b = M + 2 - a := by omega
  subst hb'
  exact h a (Finset.mem_range.mpr (by omega)) hab

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Fixers and reflections -/

section General

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]

omit [FiniteDimensional ℂ V] [Finite G] in
theorem card_fixer_of_mem_orbit {ℓ p : poles G} (h : ℓ ∈ MulAction.orbit G p) :
    Nat.card (fixer G ℓ) = Nat.card (fixer G p) := by
  obtain ⟨g, rfl⟩ := h
  rw [coe_smul_poles, card_fixer_map]

/-- A pole whose fixer is non-trivial gives a reflection whose order is the order of the fixer. -/
theorem hasRefl_of_fixer (ℓ : poles G) {d : ℕ}
    (hd : Nat.card (MulAction.stabilizer G ℓ) = d * Nat.card (scalars.subgroupOf G))
    (h1 : 1 < Nat.card (fixer G ℓ)) : HasRefl G (Nat.card (fixer G ℓ)) d := by
  obtain ⟨r, hrG, hr, hrange, hord⟩ := exists_isReflection_orderOf ℓ h1
  have hℓ : LinearMap.range (1 - linMap r) ∈ poles G := hrange ▸ ℓ.2
  refine ⟨r, hrG, hr, hord, hℓ, ?_⟩
  have : (⟨_, hℓ⟩ : poles G) = ℓ := Subtype.ext hrange
  rw [this, hd]

/-- A reflection of order `n` lies in the fixer of its root line. -/
theorem exists_dvd_of_hasRefl {n d : ℕ} (h : HasRefl G n d) :
    ∃ m : poles G, Nat.card (MulAction.stabilizer G m) = d * Nat.card (scalars.subgroupOf G) ∧
      n ∣ Nat.card (fixer G m) := by
  obtain ⟨r, hrG, hr, rfl, hℓ, hc⟩ := h
  exact ⟨⟨_, hℓ⟩, hc, orderOf_dvd_card_fixer hrG hr rfl⟩

end General

/-! ### The groups `G₄, …, G₂₂` -/

/-- **The number of scalars in `G_k`.** -/
theorem card_scalars_stGroup (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (h₁₂ : inner ℂ e₁ e₂ = 0) {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) = stZ k := by
  classical
  obtain ⟨hU, hprim, -⟩ := stGroup_spec hV he₁ he₂ h₁₂ hk4 hk22
  have : Finite (stGroup k e₁ e₂) := hU.1
  obtain ⟨t, ht, hcard, p₂, p₃, pₜ, h₂, h₃, hₜ, hall, hnot, hN⟩ := ncard_reflections_eq hV hprim
  obtain ⟨a, b, ha, hb, hab, hs, hz⟩ := exists_degrees_two hU hV
  obtain ⟨hi22, hi33, hi44, hi24, hi55, hiTO⟩ := stGroup_invariants hV he₁ he₂ h₁₂ hk4 hk22
  have hzpos : 0 < Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := Nat.card_pos
  have hcancel : ∀ {x y : ℕ}, x * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) =
      y * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) → x = y :=
    fun h => Nat.eq_of_mul_eq_mul_right hzpos h
  -- The type of `G_k` is `t`.
  have htk : t = stType k := by
    have h1 := (stGroup_card hV he₁ he₂ h₁₂ hk4 hk22).1
    rw [hcard] at h1
    have h2 := hcancel h1
    unfold typeCard at h2
    rcases ht with rfl | rfl | rfl <;> rcases stType_cases k with h | h | h <;> rw [h] at h2 ⊢ <;>
      simp at h2
  have ht2 : t ≠ 2 := by omega
  -- Orbit sizes.
  have hO₂ := ncard_orbit_mul h₂ hcard
  have hO₃ := ncard_orbit_mul h₃ hcard
  have hOₜ := ncard_orbit_mul hₜ hcard
  -- Classification of poles.
  have hcls : ∀ m : poles (stGroup k e₁ e₂),
      (m ∈ MulAction.orbit (stGroup k e₁ e₂) p₂ ∧ Nat.card (MulAction.stabilizer (stGroup k e₁ e₂) m) =
          2 * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) ∧
        Nat.card (fixer (stGroup k e₁ e₂) m) = Nat.card (fixer (stGroup k e₁ e₂) p₂)) ∨
      (m ∈ MulAction.orbit (stGroup k e₁ e₂) p₃ ∧ Nat.card (MulAction.stabilizer (stGroup k e₁ e₂) m) =
          3 * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) ∧
        Nat.card (fixer (stGroup k e₁ e₂) m) = Nat.card (fixer (stGroup k e₁ e₂) p₃)) ∨
      (m ∈ MulAction.orbit (stGroup k e₁ e₂) pₜ ∧ Nat.card (MulAction.stabilizer (stGroup k e₁ e₂) m) =
          t * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) ∧
        Nat.card (fixer (stGroup k e₁ e₂) m) = Nat.card (fixer (stGroup k e₁ e₂) pₜ)) := by
    intro m
    rcases hall m with h | h | h
    · exact Or.inl ⟨h, (card_stabilizer_of_mem_orbit h).trans h₂, card_fixer_of_mem_orbit h⟩
    · exact Or.inr (Or.inl ⟨h, (card_stabilizer_of_mem_orbit h).trans h₃,
        card_fixer_of_mem_orbit h⟩)
    · exact Or.inr (Or.inr ⟨h, (card_stabilizer_of_mem_orbit h).trans hₜ,
        card_fixer_of_mem_orbit h⟩)
  have hd₂ := card_fixer_dvd hV p₂ h₂
  have hd₃ := card_fixer_dvd hV p₃ h₃
  have hdₜ := card_fixer_dvd hV pₜ hₜ
  -- Reflections of order `n` with root lines of stabilizer order `d |Z|`.
  have hB₂ : ∀ n, HasRefl (stGroup k e₁ e₂) n 2 → n ∣ Nat.card (fixer (stGroup k e₁ e₂) p₂) := by
    intro n h
    obtain ⟨m, hm, hn⟩ := exists_dvd_of_hasRefl h
    rcases hcls m with ⟨-, -, hf⟩ | ⟨-, hs', -⟩ | ⟨-, hs', -⟩
    · rwa [← hf]
    · have := hcancel (hm.symm.trans hs'); omega
    · have := hcancel (hm.symm.trans hs'); omega
  have hB₃ : t ≠ 3 → ∀ n, HasRefl (stGroup k e₁ e₂) n 3 → n ∣ Nat.card (fixer (stGroup k e₁ e₂) p₃) := by
    intro ht3 n h
    obtain ⟨m, hm, hn⟩ := exists_dvd_of_hasRefl h
    rcases hcls m with ⟨-, hs', -⟩ | ⟨-, -, hf⟩ | ⟨-, hs', -⟩
    · have := hcancel (hm.symm.trans hs'); omega
    · rwa [← hf]
    · have := hcancel (hm.symm.trans hs'); omega
  have hBₜ : t ≠ 3 → ∀ n, HasRefl (stGroup k e₁ e₂) n t → n ∣ Nat.card (fixer (stGroup k e₁ e₂) pₜ) := by
    intro ht3 n h
    obtain ⟨m, hm, hn⟩ := exists_dvd_of_hasRefl h
    rcases hcls m with ⟨-, hs', -⟩ | ⟨-, hs', -⟩ | ⟨-, -, hf⟩
    · have := hcancel (hm.symm.trans hs'); omega
    · have := hcancel (hm.symm.trans hs'); omega
    · rwa [← hf]
  have hB₃' : t = 3 → ∀ n, HasRefl (stGroup k e₁ e₂) n 3 →
      n ∣ Nat.card (fixer (stGroup k e₁ e₂) p₃) ∨ n ∣ Nat.card (fixer (stGroup k e₁ e₂) pₜ) := by
    intro ht3 n h
    obtain ⟨m, hm, hn⟩ := exists_dvd_of_hasRefl h
    rcases hcls m with ⟨-, hs', -⟩ | ⟨-, -, hf⟩ | ⟨-, -, hf⟩
    · have := hcancel (hm.symm.trans hs'); omega
    · exact Or.inl (hf ▸ hn)
    · exact Or.inr (hf ▸ hn)
  have hA : ∀ (p : poles (stGroup k e₁ e₂)) {d : ℕ},
      Nat.card (MulAction.stabilizer (stGroup k e₁ e₂) p) = d * Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) →
      ∀ n, Nat.card (fixer (stGroup k e₁ e₂) p) = n → 1 < n → HasRefl (stGroup k e₁ e₂) n d := by
    rintro p d hp n rfl hn
    exact hasRefl_of_fixer p hp hn
  -- The orders of the fixers.
  have hv₂ : Nat.card (fixer (stGroup k e₁ e₂) p₂) =
      if k ∈ ({6, 7, 9, 11, 12, 13, 14, 15, 17, 19, 21, 22} : Finset ℕ) then 2 else 1 :=
    eq_ite_of_dvd_prime Nat.prime_two hd₂ (fun hk => hB₂ 2 (hi22.2 hk))
      (fun h => hi22.1 (hA p₂ h₂ 2 h (by norm_num)))
  have hv₃ : t ≠ 3 → Nat.card (fixer (stGroup k e₁ e₂) p₃) =
      if k ∈ ({4, 5, 6, 7, 10, 11, 14, 15, 18, 19, 20, 21} : Finset ℕ) then 3 else 1 :=
    fun ht3 => eq_ite_of_dvd_prime Nat.prime_three hd₃ (fun hk => hB₃ ht3 3 (hi33.2 hk))
      (fun h => hi33.1 (hA p₃ h₃ 3 h (by norm_num)))
  have hv₄ : t = 4 → Nat.card (fixer (stGroup k e₁ e₂) pₜ) =
      if k ∈ ({8, 9, 10, 11} : Finset ℕ) then 4 else
        if k ∈ ({8, 9, 10, 11, 13, 15} : Finset ℕ) then 2 else 1 := by
    intro ht4
    subst ht4
    exact eq_ite_of_dvd_four hdₜ (fun hk => hBₜ (by norm_num) 4 (hi44.2 hk))
      (fun hk => hBₜ (by norm_num) 2 (hi24.2 hk))
      (fun h => hi44.1 (hA pₜ hₜ 4 h (by norm_num)))
      (fun h => hi24.1 (hA pₜ hₜ 2 h (by norm_num)))
  have hv₅ : t = 5 → Nat.card (fixer (stGroup k e₁ e₂) pₜ) =
      if k ∈ ({16, 17, 18, 19} : Finset ℕ) then 5 else 1 := by
    intro ht5
    subst ht5
    exact eq_ite_of_dvd_prime Nat.prime_five hdₜ (fun hk => hBₜ (by norm_num) 5 (hi55.2 hk))
      (fun h => hi55.1 (hA pₜ hₜ 5 h (by norm_num)))
  have hv₃₃ : t = 3 → (Nat.card (fixer (stGroup k e₁ e₂) p₃) - 1) + (Nat.card (fixer (stGroup k e₁ e₂) pₜ) - 1) =
      if k = 5 ∨ k = 7 then 4 else 2 := by
    intro ht3
    have hk7 : k ≤ 7 := by
      rw [htk] at ht3; unfold stType at ht3; split_ifs at ht3 <;> omega
    rw [ht3] at hdₜ
    have hf₃ := (Nat.dvd_prime Nat.prime_three).mp hd₃
    have hfₜ := (Nat.dvd_prime Nat.prime_three).mp hdₜ
    have hone := hB₃' ht3 3 (hi33.2 (by simp; omega))
    -- Poles carrying reflections of order `3`.
    have hpole : ∀ m : poles (stGroup k e₁ e₂), 3 ∣ Nat.card (fixer (stGroup k e₁ e₂) m) →
        (m ∈ MulAction.orbit (stGroup k e₁ e₂) p₃ ∧ Nat.card (fixer (stGroup k e₁ e₂) p₃) = 3) ∨
        (m ∈ MulAction.orbit (stGroup k e₁ e₂) pₜ ∧ Nat.card (fixer (stGroup k e₁ e₂) pₜ) = 3) := by
      intro m h3
      rcases hcls m with ⟨-, -, hf⟩ | ⟨hm, -, hf⟩ | ⟨hm, -, hf⟩
      · rw [hf] at h3; exact absurd (h3.trans hd₂) (by norm_num)
      · rw [hf] at h3; exact Or.inl ⟨hm, Nat.dvd_antisymm hd₃ h3⟩
      · rw [hf] at h3; exact Or.inr ⟨hm, Nat.dvd_antisymm hdₜ h3⟩
    have hboth : TwoOrbits (stGroup k e₁ e₂) ↔
        Nat.card (fixer (stGroup k e₁ e₂) p₃) = 3 ∧ Nat.card (fixer (stGroup k e₁ e₂) pₜ) = 3 := by
      constructor
      · rintro ⟨r, hrG, r', hr'G, hr, hr', hro, hr'o, hℓ, hℓ', hn⟩
        have h1 := orderOf_dvd_card_fixer hrG hr (ℓ := (⟨_, hℓ⟩ : poles (stGroup k e₁ e₂))) rfl
        have h2 := orderOf_dvd_card_fixer hr'G hr' (ℓ := (⟨_, hℓ'⟩ : poles (stGroup k e₁ e₂))) rfl
        rw [hro] at h1; rw [hr'o] at h2
        rcases hpole _ h1 with ⟨hm, hc⟩ | ⟨hm, hc⟩ <;>
          rcases hpole _ h2 with ⟨hm', hc'⟩ | ⟨hm', hc'⟩
        · exact absurd (by rw [MulAction.orbit_eq_iff.mpr hm]; exact hm') hn
        · exact ⟨hc, hc'⟩
        · exact ⟨hc', hc⟩
        · exact absurd (by rw [MulAction.orbit_eq_iff.mpr hm]; exact hm') hn
      · rintro ⟨h3, h3'⟩
        obtain ⟨r, hrG, hr, hrange, hord⟩ := exists_isReflection_orderOf p₃ (by omega)
        obtain ⟨r', hr'G, hr', hrange', hord'⟩ := exists_isReflection_orderOf pₜ (by omega)
        have hℓ : LinearMap.range (1 - linMap r) ∈ poles (stGroup k e₁ e₂) := hrange ▸ p₃.2
        have hℓ' : LinearMap.range (1 - linMap r') ∈ poles (stGroup k e₁ e₂) := hrange' ▸ pₜ.2
        refine ⟨r, hrG, r', hr'G, hr, hr', hord.trans h3, hord'.trans h3', hℓ, hℓ', ?_⟩
        have e1 : (⟨_, hℓ⟩ : poles (stGroup k e₁ e₂)) = p₃ := Subtype.ext hrange
        have e2 : (⟨_, hℓ'⟩ : poles (stGroup k e₁ e₂)) = pₜ := Subtype.ext hrange'
        rw [e1, e2]; exact hnot
    split_ifs with hk
    · obtain ⟨h3, h3'⟩ := hboth.1 (hiTO.2 hk)
      rw [h3, h3']
    · have hno := mt hboth.2 (mt hiTO.1 hk)
      rcases hf₃ with h' | h' <;> rcases hfₜ with h'' | h'' <;> rw [h', h''] at hone hno ⊢ <;>
        omega
  -- Evaluate.
  have hgcd : a * b = typeCard (stType k) * Nat.gcd a b := by
    rw [hab, hcard, ← hz, htk]; rfl
  have hM : (a - 1) + (b - 1) = stRefl k := by
    rw [hs, hN]
    generalize (MulAction.orbit (stGroup k e₁ e₂) p₂).ncard = o₂ at hO₂ ⊢
    generalize (MulAction.orbit (stGroup k e₁ e₂) p₃).ncard = o₃ at hO₃ ⊢
    generalize (MulAction.orbit (stGroup k e₁ e₂) pₜ).ncard = oₜ at hOₜ ⊢
    generalize Nat.card (fixer (stGroup k e₁ e₂) p₂) = f₂ at hv₂ ⊢
    generalize Nat.card (fixer (stGroup k e₁ e₂) p₃) = f₃ at hv₃ hv₃₃ ⊢
    generalize Nat.card (fixer (stGroup k e₁ e₂) pₜ) = fₜ at hv₄ hv₅ hv₃₃ ⊢
    rcases ht with rfl | rfl | rfl
    · have hk7 : k ≤ 7 := by unfold stType at htk; split_ifs at htk <;> omega
      norm_num at hO₂ hO₃ hOₜ
      obtain rfl : o₂ = 6 := by omega
      obtain rfl : o₃ = 4 := by omega
      obtain rfl : oₜ = 4 := by omega
      have h33 := hv₃₃ rfl
      interval_cases k <;> norm_num [stRefl] at hv₂ h33 ⊢ <;> omega
    · have hk : 8 ≤ k ∧ k ≤ 15 := by unfold stType at htk; split_ifs at htk <;> omega
      norm_num at hO₂ hO₃ hOₜ
      obtain rfl : o₂ = 12 := by omega
      obtain rfl : o₃ = 8 := by omega
      obtain rfl : oₜ = 6 := by omega
      have h3 := hv₃ (by norm_num)
      have h4 := hv₄ rfl
      obtain ⟨hk1, hk2⟩ := hk
      interval_cases k <;> norm_num [stRefl] at hv₂ h3 h4 ⊢ <;> omega
    · have hk : 16 ≤ k := by unfold stType at htk; split_ifs at htk <;> omega
      norm_num at hO₂ hO₃ hOₜ
      obtain rfl : o₂ = 30 := by omega
      obtain rfl : o₃ = 20 := by omega
      obtain rfl : oₜ = 12 := by omega
      have h3 := hv₃ (by norm_num)
      have h5 := hv₅ rfl
      interval_cases k <;> norm_num [stRefl] at hv₂ h3 h5 ⊢ <;> omega
  have hcheck : ∀ x ∈ Finset.range (stRefl k + 3),
      x * (stRefl k + 2 - x) = typeCard (stType k) * Nat.gcd x (stRefl k + 2 - x) →
      Nat.gcd x (stRefl k + 2 - x) = stZ k := by
    interval_cases k <;> decide +kernel
  rw [hz]
  exact gcd_eq_of_degrees ha hb hgcd hM hcheck

end ComplexReflectionGroup
